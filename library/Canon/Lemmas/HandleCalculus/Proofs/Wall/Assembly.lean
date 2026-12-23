/-
From planes to stabilisation by `S² × S²`.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Wall.EqualClasses
import Canon.Lemmas.HandleCalculus.Proofs.Wall.OddSum
import Canon.Lemmas.HandleCalculus.Proofs.Wall.PlaneSums

/-!
# From sums with planes to sums with `S² × S²`

Let two simply connected manifolds be, after stabilisation, sums of planes once summed with
planes, and let their forms be isometric.  By inertia equal numbers of planes make them
equivalent.  On an odd manifold a pair of planes is a copy of `S² × S²`, so one pair suffices
after stabilising; when the forms are odd it is traded as well, and when they are even the two
manifolds are surgeries on circles of one manifold, hence a pair of spheres.

## Main definitions

* `HandleCalculus.Wall.IsPlanesStable`: a stabilisation summed with planes is a sum of planes.

## Main results

* `HandleCalculus.Wall.exists_planesPair`: one pair of planes suffices.
* `HandleCalculus.Wall.isStablyDiffeomorphic_of_planesPair`: equal parity and one sum with a pair
  suffice.
* `HandleCalculus.Wall.isStablyDiffeomorphic_of_planesStable`: the odd case, and the reduction of
  the even one to pairs of spheres.
-/

open Set Function AlgebraicTopology SingularHomology Manifold
open Kirby (ProjectivePlane)
open BordismB (IsInteriorSum IsSphereProductSum IsStabilisation projectivePlaneModel)
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.Wall

/-- The two-sphere. -/
private abbrev S2 : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- The complex orientation of the projective plane. -/
private abbrev oP : Manifold.Orientation (𝓡 4) ProjectivePlane := ProjectivePlane.orientation

/-- Some stabilisation of `X`, summed with planes, is a sum of planes with the sphere. -/
def IsPlanesStable (X : ClosedFour) : Prop :=
  ∃ (a p q p' q' : ℕ) (X₁ V : ClosedFour), IsStabilisation a X X₁ ∧ IsPlanesSum p q X₁ V ∧
    IsPlanesSum p' q' (BordismB.sphere 3) V

/-- The four-sphere is simply connected. -/
theorem simplyConnectedSpace_sphereFour : SimplyConnectedSpace (BordismB.sphere 3).carrier :=
  EuclideanSpace.simplyConnectedSpace_sphere (n := 4) (by norm_num)

/-- The four-sphere has no second homology. -/
theorem subsingleton_homology_sphereFour : Subsingleton (H₂ (BordismB.sphere 3).carrier) :=
  subsingleton_singularHomology_sphere (k := 2) (d := 4) two_ne_zero (by norm_num)

/-- The form of the four-sphere has no squares. -/
theorem hasDiagForm_sphereFour : HasDiagForm (BordismB.sphere 3) 0 0 := by
  have := subsingleton_homology_sphereFour
  obtain ⟨Q, hQ, -⟩ := existsUnique_form (BordismB.sphere 3).orientation
  exact ⟨Q, LinearEquiv.ofSubsingleton _ _, hQ, fun x y => by
    rw [Subsingleton.elim x 0]
    simp⟩

/-- The classes of the four-sphere are spherical. -/
theorem hasSphericalClasses_sphereFour : HasSphericalClasses (BordismB.sphere 3) := fun _ _ y =>
  have := subsingleton_homology_sphereFour
  ⟨ContinuousMap.const S2 (Classical.arbitrary _), Subsingleton.elim _ y⟩

variable {p q n : ℕ} {W Z S U V : ClosedFour}

/-- A sum with a manifold which is not even is not even. -/
theorem not_hasEvenForm_of_sum [SimplyConnectedSpace Z.carrier] [SimplyConnectedSpace S.carrier]
    (hs : IsInteriorSum S Z W) (h : ¬ HasEvenForm Z ∨ ¬ HasEvenForm S) : ¬ HasEvenForm W := by
  obtain ⟨Q, hQ, -⟩ := existsUnique_form Z.orientation
  obtain ⟨P, hP, -⟩ := existsUnique_form S.orientation
  obtain ⟨R, hR, -⟩ := existsUnique_form W.orientation
  obtain ⟨Φ, hΦ⟩ := exists_sum_formEquiv hs hQ hP hR (form_injective hQ) (form_injective hP)
  intro hev
  rcases h with h | h <;> refine h fun Q' hQ' x => ?_
  · obtain rfl : Q' = Q := (existsUnique_form Z.orientation).unique hQ' hQ
    simpa [hΦ] using hev R hR (Φ.symm (x, 0))
  · obtain rfl : Q' = P := (existsUnique_form S.orientation).unique hQ' hP
    simpa [hΦ] using hev R hR (Φ.symm (0, x))

/-- The form of either plane is a square or the negative of one. -/
theorem hasDiagForm_plane (o : Manifold.Orientation (𝓡 4) ProjectivePlane) (ho : o = oP ∨ o = -oP) :
    HasDiagForm (projectivePlaneModel o) 1 0 ∨ HasDiagForm (projectivePlaneModel o) 0 1 := by
  obtain ⟨o₀, ho₀, h₁, h₂⟩ := hasDiagForm_projectivePlane
  rcases ho with rfl | rfl <;> rcases ho₀ with rfl | rfl
  exacts [Or.inl h₁, Or.inr (by rwa [Manifold.Orientation.neg_neg] at h₂), Or.inr h₂, Or.inl h₁]

/-- A plane is not even. -/
theorem not_hasEvenForm_plane : ¬ HasEvenForm (projectivePlaneModel oP) := by
  intro hev
  rcases hasDiagForm_plane oP (Or.inl rfl) with ⟨Q, φ, hQ, hφ⟩ | ⟨Q, φ, hQ, hφ⟩
  · simpa [hφ] using hev Q hQ (φ.symm (1, 0))
  · simpa [hφ] using hev Q hQ (φ.symm (0, 1))

/-- A sum with at least one plane is not even. -/
theorem IsPlanesSum.not_hasEvenForm [SimplyConnectedSpace W.carrier]
    (h : IsPlanesSum (p + 1) q W V) : ¬ HasEvenForm V := by
  obtain ⟨U, ⟨U₀, hU₀, hs⟩, hV⟩ := h
  have := simplyConnectedSpace_projectivePlaneSums hU₀
  have := simplyConnectedSpace_projectivePlaneModel oP
  have hU := not_hasEvenForm_of_sum (isProjectivePlaneSum_iff.1 hs) (Or.inr not_hasEvenForm_plane)
  have := simplyConnectedSpace_interiorSum (isProjectivePlaneSum_iff.1 hs)
  clear hs
  induction q generalizing V with
  | zero => exact fun hev => hU (hev.congr (FormsIsometric.of_equiv hV).symm)
  | succ q ih =>
    obtain ⟨X, hX, ht⟩ := hV
    have := simplyConnectedSpace_projectivePlaneSums hX
    have := simplyConnectedSpace_projectivePlaneModel (-oP)
    exact not_hasEvenForm_of_sum (isProjectivePlaneSum_iff.1 ht) (Or.inl (ih hX))

/-- The two planes together with their tubes: a sum with them is a sum with one plane of each
kind. -/
theorem exists_planesPairModel : ∃ (B : ClosedFour) (Q Q₂ : SphereModel → B.carrier),
    IsTwoTubeModel (fun p => (BordismB.gluckTwist p).1) B.orientation Q Q₂ ∧
    ∀ {W V : ClosedFour} [ConnectedSpace W.carrier], IsInteriorSum B W V →
      IsPlanesSum 1 1 W V := by
  obtain ⟨B, i₁, i₂, j₁, j₂, Q, Q₂, hd, hQ⟩ := BordismB.exists_projectivePlanesTubes
  refine ⟨B, Q, Q₂, hQ, fun {W V} _ hV => ?_⟩
  have := BordismB.connectedSpace_projectivePlaneModel oP
  have := BordismB.connectedSpace_projectivePlaneModel (-oP)
  obtain ⟨o, a₁, a₂, b₁, b₂, hW⟩ := hV.exists_sumData
  obtain ⟨U, hU, hUV⟩ := interiorSum_comm hd.isInteriorSum (sumData_swap hW).isInteriorSum
  obtain ⟨o', c₁, c₂, d₁, d₂, hU'⟩ := hU.exists_sumData
  exact ⟨U, ⟨W, BordismB.Equiv.refl W, isProjectivePlaneSum_iff.2 (sumData_swap hU').isInteriorSum⟩,
    U, BordismB.Equiv.refl U, isProjectivePlaneSum_iff.2 hUV⟩

/-- On an odd manifold with spherical classes a sum with `S² × S²` is one with two planes. -/
theorem planesSum_of_sphereProductSum [SimplyConnectedSpace Z.carrier] (hodd : ¬ HasEvenForm Z)
    (hsph : HasSphericalClasses Z) (hW : IsSphereProductSum Z W) : IsPlanesSum 1 1 Z W := by
  obtain ⟨γ, hγ⟩ := exists_sphereGenerator
  obtain ⟨B, Q, Q₂, hQ, hB⟩ := exists_planesPairModel
  obtain ⟨W', hW', e⟩ := exists_planesSum_of_odd hodd hγ (hsph γ hγ) hW hQ
  exact (hB hW').congr (BordismB.Equiv.refl Z) (BordismB.Equiv.symm e)

/-- On an odd manifold with spherical classes a stabilisation is a sum with pairs of planes. -/
theorem planesSum_of_stabilisation [SimplyConnectedSpace Z.carrier] (hodd : ¬ HasEvenForm Z)
    (hsph : HasSphericalClasses Z) : ∀ {n : ℕ} {W : ClosedFour}, IsStabilisation n Z W →
      IsPlanesSum n n Z W
  | 0, _, h => ⟨Z, BordismB.Equiv.refl Z, h⟩
  | n + 1, _, ⟨X, hX, hs⟩ => by
    have h := planesSum_of_stabilisation hodd hsph hX
    have := h.simplyConnectedSpace
    refine h.add (planesSum_of_sphereProductSum ?_ (h.hasSphericalClasses.1 hsph) hs)
    cases n with
    | zero => exact fun hev => hodd (hev.congr (FormsIsometric.of_equiv hX).symm)
    | succ n => exact h.not_hasEvenForm

/-- Sums of the sphere with planes have diagonal forms. -/
theorem IsPlanesSum.exists_hasDiagForm (h : IsPlanesSum p q (BordismB.sphere 3) V) :
    ∃ o₀ : Manifold.Orientation (𝓡 4) ProjectivePlane, (o₀ = oP ∨ o₀ = -oP) ∧
      HasDiagForm (projectivePlaneModel o₀) 1 0 ∧
      (o₀ = oP → HasDiagForm V p q) ∧ (o₀ = -oP → HasDiagForm V q p) := by
  obtain ⟨o₀, ho₀, h₁, h₂⟩ := hasDiagForm_projectivePlane
  obtain ⟨U, hU, hV⟩ := h
  have := simplyConnectedSpace_sphereFour
  have := simplyConnectedSpace_projectivePlaneSums hU
  refine ⟨o₀, ho₀, h₁, ?_, ?_⟩ <;> rintro rfl
  · simpa using h₂.projectivePlaneSums (h₁.projectivePlaneSums hasDiagForm_sphereFour hU) hV
  · rw [Manifold.Orientation.neg_neg] at h₂
    simpa using h₁.projectivePlaneSums (h₂.projectivePlaneSums hasDiagForm_sphereFour hU) hV

variable {X Y X' Y' : ClosedFour}

/-- Only one of the two planes has a positive square. -/
theorem not_both_planes_positive (h : HasDiagForm (projectivePlaneModel oP) 1 0)
    (h' : HasDiagForm (projectivePlaneModel (-oP)) 1 0) : False := by
  obtain ⟨o, ho, h₁, h₂⟩ := hasDiagForm_projectivePlane
  rcases ho with rfl | rfl
  · exact one_ne_zero (h'.eq_and_eq h₂).1
  · rw [Manifold.Orientation.neg_neg] at h₂
    exact one_ne_zero (h.eq_and_eq h₂).1

/-- A manifold has spherical classes if a stabilisation has. -/
theorem hasSphericalClasses_of_stabilisation : ∀ {n : ℕ} {X X' : ClosedFour},
    IsStabilisation n X X' → HasSphericalClasses X' → HasSphericalClasses X
  | 0, _, _, h, hs => hs.equiv (BordismB.Equiv.symm h)
  | _ + 1, _, _, ⟨_, hU, _, _, _, hi⟩, hs =>
    hasSphericalClasses_of_stabilisation hU (hs.of_sum hi).1

/-- Manifolds are stably diffeomorphic if equally many stabilisations are. -/
theorem stablyDiffeomorphic_of_stabilisation (h : IsStabilisation n X X')
    (h' : IsStabilisation n Y Y') (e : X'.IsStablyDiffeomorphic Y') :
    X.IsStablyDiffeomorphic Y :=
  let ⟨m, V, V', hV, hV', hVV'⟩ := e
  ⟨n + m, V, V', stabilisation_add h hV, stabilisation_add h' hV', hVV'⟩

/-- Sums of planes with the sphere determine their numbers. -/
theorem IsPlanesSum.eq_and_eq {p' q' : ℕ} {V' : ClosedFour}
    (h : IsPlanesSum p q (BordismB.sphere 3) V) (h' : IsPlanesSum p' q' (BordismB.sphere 3) V')
    (e : FormsIsometric V V') : p = p' ∧ q = q' := by
  obtain ⟨o₀, ho₀, h₁, hp, hm⟩ := h.exists_hasDiagForm
  obtain ⟨o₁, ho₁, k₁, hp', hm'⟩ := h'.exists_hasDiagForm
  obtain rfl : o₁ = o₀ := by
    by_contra hne
    rcases ho₀ with rfl | rfl <;> rcases ho₁ with rfl | rfl
    · exact hne rfl
    · exact not_both_planes_positive h₁ k₁
    · exact not_both_planes_positive k₁ h₁
    · exact hne rfl
  rcases ho₀ with rfl | rfl
  · exact ((hp rfl).congr e).eq_and_eq (hp' rfl)
  · exact (((hm rfl).congr e).eq_and_eq (hm' rfl)).symm

/-- A stabilisation summed with more planes than are needed is still a sum of planes, of the
manifold itself. -/
theorem IsPlanesStable.exists_planes [SimplyConnectedSpace X.carrier] (h : IsPlanesStable X) :
    HasSphericalClasses X ∧ ∃ (α β γ δ : ℕ) (V : ClosedFour), IsPlanesSum (α + 1) (β + 1) X V ∧
      IsPlanesSum γ δ (BordismB.sphere 3) V := by
  obtain ⟨a, p, q, p', q', X₁, V, hX₁, hV, hS⟩ := h
  have := simplyConnectedSpace_stabilisation hX₁
  have := simplyConnectedSpace_sphereFour
  have := hV.simplyConnectedSpace
  have hsph : HasSphericalClasses X :=
    hasSphericalClasses_of_stabilisation hX₁
      (hV.hasSphericalClasses.2 (hS.hasSphericalClasses.1 hasSphericalClasses_sphereFour))
  obtain ⟨Xh, hXh⟩ := exists_planesSum (p + 1) (q + 1) X
  have := hXh.simplyConnectedSpace
  obtain ⟨x, hx⟩ := exists_isInteriorPoint Xh
  obtain ⟨Xa, hXa, -⟩ := exists_stabilisation hx a
  obtain ⟨V', hV'⟩ := exists_planesSum 1 1 V
  refine ⟨hsph, p + a, q + a, p' + 1, q' + 1, V', ?_, hS.add hV'⟩
  have h₁ : IsPlanesSum (p + 1) (q + 1) X₁ Xa := hXh.stabilisation hX₁ hXa
  have h₂ := hXh.add
    (planesSum_of_stabilisation hXh.not_hasEvenForm (hXh.hasSphericalClasses.1 hsph) hXa)
  rw [add_right_comm p, add_right_comm q]
  exact h₂.congr (BordismB.Equiv.refl X) (h₁.unique (hV.add hV'))

/-- Stabilisations keep evenness, both ways. -/
theorem hasEvenForm_stabilisation_iff : ∀ {n : ℕ} {X X' : ClosedFour}
    [SimplyConnectedSpace X.carrier],
    IsStabilisation n X X' → (HasEvenForm X' ↔ HasEvenForm X)
  | 0, _, _, _, h =>
    ⟨fun hev => hev.congr (FormsIsometric.of_equiv h).symm, fun hev => hev.equiv h⟩
  | _ + 1, _, _, _, ⟨U, hU, S, ψ, hψ, hi⟩ => by
    have := simplyConnectedSpace_stabilisation hU
    have := EuclideanSpace.simplyConnectedSpace_sphere (n := 2) le_rfl
    have : SimplyConnectedSpace (S2 × S2) := SimplyConnectedSpace.prod
    have : SimplyConnectedSpace S.carrier := ψ.toHomeomorph.toHomotopyEquiv.simplyConnectedSpace
    exact ⟨fun hev => (hasEvenForm_stabilisation_iff hU).1
        (not_not.1 fun h => not_hasEvenForm_of_sum hi (Or.inl h) hev),
      fun hev => ((hasEvenForm_stabilisation_iff hU).2 hev).sphereProductSum ⟨S, ψ, hψ, hi⟩⟩

/-- **One pair of planes suffices** for manifolds with one sum with equally many planes of each
kind: they get one sum with a pair after equally many sums with `S² × S²`. -/
theorem exists_planesPair {W : ClosedFour} [SimplyConnectedSpace X.carrier]
    [SimplyConnectedSpace Y.carrier] (hXs : HasSphericalClasses X) (hYs : HasSphericalClasses Y)
    (hX : IsPlanesSum (1 + n) (1 + n) X W) (hY : IsPlanesSum (1 + n) (1 + n) Y W) :
    ∃ (X' Y' : ClosedFour), IsStabilisation n X X' ∧ IsStabilisation n Y Y' ∧
      IsPlanesSum 1 1 X' W ∧ IsPlanesSum 1 1 Y' W := by
  -- pairs beyond the first are traded
  have key : ∀ {X V₁ : ClosedFour} [SimplyConnectedSpace X.carrier],
      HasSphericalClasses X → IsPlanesSum (1 + n) (1 + n) X V₁ →
        ∃ X', IsStabilisation n X X' ∧ IsPlanesSum 1 1 X' V₁ := fun {X V₁} _ hs h => by
    obtain ⟨A, hA⟩ := exists_planesSum 1 1 X
    have := hA.simplyConnectedSpace
    obtain ⟨x, hx⟩ := exists_isInteriorPoint X
    obtain ⟨y, hy⟩ := exists_isInteriorPoint A
    obtain ⟨X', hX', -⟩ := exists_stabilisation hx n
    obtain ⟨An, hAn, -⟩ := exists_stabilisation hy n
    refine ⟨X', hX', (hA.stabilisation hX' hAn).congr (BordismB.Equiv.refl X') ?_⟩
    exact (hA.add (planesSum_of_stabilisation (IsPlanesSum.not_hasEvenForm (p := 0) hA)
      (hA.hasSphericalClasses.1 hs) hAn)).unique h
  obtain ⟨X', hX', hXV⟩ := key hXs hX
  obtain ⟨Y', hY', hYV⟩ := key hYs hY
  exact ⟨X', Y', hX', hY', hXV, hYV⟩

/-- **The odd case and the reduction of the even one**: simply connected manifolds of one parity
with one sum with a pair of planes are stably diffeomorphic, if the two manifolds of every pair
of spheres are. -/
theorem isStablyDiffeomorphic_of_planesPair [SimplyConnectedSpace X.carrier]
    [SimplyConnectedSpace Y.carrier] (hXs : HasSphericalClasses X)
    (hpar : HasEvenForm X ↔ HasEvenForm Y) (hX' : IsStabilisation n X X')
    (hY' : IsStabilisation n Y Y') (hXV : IsPlanesSum 1 1 X' V) (hYV : IsPlanesSum 1 1 Y' V)
    (hpair : ∀ Z Z' M F F', IsSpherePair Z Z' M F F' → Z.IsStablyDiffeomorphic Z') :
    X.IsStablyDiffeomorphic Y := by
  have := simplyConnectedSpace_stabilisation hX'
  have := simplyConnectedSpace_stabilisation hY'
  have := hXV.simplyConnectedSpace
  have hsV : HasSphericalClasses V := by
    obtain ⟨A, hA⟩ := exists_planesSum 1 1 X
    have := hA.simplyConnectedSpace
    obtain ⟨y, hy⟩ := exists_isInteriorPoint A
    obtain ⟨An, hAn, -⟩ := exists_stabilisation hy n
    have h := hA.add (planesSum_of_stabilisation (IsPlanesSum.not_hasEvenForm (p := 0) hA)
      (hA.hasSphericalClasses.1 hXs) hAn)
    have hAn' := hA.stabilisation hX' hAn
    exact (h.hasSphericalClasses.1 hXs).equiv (hAn'.unique hXV)
  by_cases hev : HasEvenForm X'
  · refine stablyDiffeomorphic_of_stabilisation hX' hY' ?_
    have hev' : HasEvenForm Y' := (hasEvenForm_stabilisation_iff hY').2
      (hpar.1 ((hasEvenForm_stabilisation_iff hX').1 hev))
    obtain ⟨B, Q, Q₂, hQ, hB⟩ := exists_planesPairModel
    have hex : ∀ {Z : ClosedFour} [SimplyConnectedSpace Z.carrier], IsPlanesSum 1 1 Z V →
        ∃ T F h, IsExchange Z V T F h := fun {Z} _ hZ => by
      obtain ⟨x, hx⟩ := exists_isInteriorPoint Z
      obtain ⟨W, hW⟩ := BordismB.exists_isSphereProductSum Z hx
      obtain ⟨T, F, h, W', F', h', -, hW', e'⟩ := exists_smallTube hW hQ
      obtain ⟨φ, hφ, -⟩ := (hB hW').unique hZ
      exact ⟨_, _, _, e'.map (Diffeomorph.refl (𝓡∂ 4) Z.carrier ∞)
        (fun z => Z.orientation.preservesAt_id z) φ hφ⟩
    obtain ⟨T, F, h, ex⟩ := hex hXV
    obtain ⟨T', F', h', ey⟩ := hex hYV
    obtain ⟨U, hU, U', hUU', hs⟩ := hXV
    have := simplyConnectedSpace_projectivePlaneSums hU
    have := simplyConnectedSpace_projectivePlaneSums (n := 0) (o := -oP) hUU'
    obtain ⟨γ, hγ⟩ := exists_sphereGenerator
    obtain ⟨Z₁, Z₁', N, F₁, F₁', hZ₁, hZ₁', hp⟩ := exists_spherePair hev hev' ex ey
      (isProjectivePlaneSum_iff.1 hs) (BordismB.projectivePlaneModelDiffeo (-oP))
      (BordismB.preserves_projectivePlaneModelDiffeo (-oP))
      (hasDiagForm_plane (-oP) (Or.inr rfl)) hγ (hsV γ hγ)
    exact stablyDiffeomorphic_of_stabilisation hZ₁ hZ₁' (hpair _ _ _ _ _ hp)
  · have hev' : ¬ HasEvenForm Y' := fun h => hev ((hasEvenForm_stabilisation_iff hX').2
      (hpar.2 ((hasEvenForm_stabilisation_iff hY').1 h)))
    obtain ⟨x, hx⟩ := exists_isInteriorPoint X'
    obtain ⟨y, hy⟩ := exists_isInteriorPoint Y'
    obtain ⟨X₂, hX₂⟩ := BordismB.exists_isSphereProductSum X' hx
    obtain ⟨Y₂, hY₂⟩ := BordismB.exists_isSphereProductSum Y' hy
    exact ⟨n + 1, X₂, Y₂, ⟨X', hX', hX₂⟩, ⟨Y', hY', hY₂⟩,
      ((planesSum_of_sphereProductSum hev (hXV.hasSphericalClasses.2 hsV) hX₂).unique hXV).trans
        (hYV.unique (planesSum_of_sphereProductSum hev' (hYV.hasSphericalClasses.2 hsV) hY₂))⟩

/-- **Isometric forms suffice**: simply connected manifolds with isometric forms which are stably
sums of planes are stably diffeomorphic, if the two manifolds of every pair of spheres are. -/
theorem isStablyDiffeomorphic_of_planesStable [SimplyConnectedSpace X.carrier]
    [SimplyConnectedSpace Y.carrier] (hX : IsPlanesStable X) (hY : IsPlanesStable Y)
    (e : FormsIsometric X Y)
    (hpair : ∀ Z Z' M F F', IsSpherePair Z Z' M F F' → Z.IsStablyDiffeomorphic Z') :
    X.IsStablyDiffeomorphic Y := by
  obtain ⟨hXs, a, b, c, d, V, hV, hVS⟩ := hX.exists_planes
  obtain ⟨hYs, a', b', c', d', U, hU, hUS⟩ := hY.exists_planes
  have := simplyConnectedSpace_sphereFour
  have := hV.simplyConnectedSpace
  have := hU.simplyConnectedSpace
  set m := a + b + a' + b'
  obtain ⟨V₁, hV₁⟩ := exists_planesSum (m - a) (m - b) V
  obtain ⟨U₁, hU₁⟩ := exists_planesSum (m - a') (m - b') U
  have hVX := hV.add hV₁
  have hUY := hU.add hU₁
  rw [show a + 1 + (m - a) = 1 + m by omega, show b + 1 + (m - b) = 1 + m by omega] at hVX
  rw [show a' + 1 + (m - a') = 1 + m by omega, show b' + 1 + (m - b') = 1 + m by omega] at hUY
  have hVU : V₁.Equiv U₁ := by
    obtain ⟨h₁, h₂⟩ := (hVS.add hV₁).eq_and_eq (hUS.add hU₁) (hVX.formsIsometric e hUY)
    exact (hVS.add hV₁).unique (h₁ ▸ h₂ ▸ hUS.add hU₁)
  obtain ⟨X', Y', hX', hY', hXV, hYV⟩ := exists_planesPair hXs hYs hVX
    (hUY.congr (BordismB.Equiv.refl Y) (BordismB.Equiv.symm hVU))
  exact isStablyDiffeomorphic_of_planesPair hXs
    ⟨fun h => h.congr e, fun h => h.congr e.symm⟩ hX' hY' hXV hYV hpair

end HandleCalculus.Wall
