/-
Homotopy invariance of the cube of a rank two Frobenius system under the Reidemeister moves.
-/
import Canon.Lemmas.Khovanov.RankTwoMatching
import Canon.Lemmas.Khovanov.RankTwoDegree
import Canon.Lemmas.Khovanov.RankTwoSquareRing
import Canon.Lemmas.Khovanov.CurlCube
import Canon.Lemmas.Khovanov.BigonMatching
import Canon.Lemmas.Khovanov.CubeFaceDegree
import Canon.Lemmas.Khovanov.CubeGauge
import Canon.Lemmas.Khovanov.MatchingFiltration
import Canon.Lemmas.Khovanov.CubeIncidenceOver
import Canon.Lemmas.Khovanov.CubeRelabel
import Canon.Lemmas.Khovanov.MoveCubes
import Canon.Lemmas.Khovanov.IsoInvariance
import Canon.Lemmas.Khovanov.MergeSplit
import Canon.Lemmas.Diagram.MoveSigns
import Canon.Lemmas.Diagram.MoveForms
import Canon.Lemmas.Diagram.TriangleWrithe
import Canon.Lemmas.Diagram.PlanarChain
import Canon.Lemmas.KhovanovR3.FlipCube
import Canon.Lemmas.KhovanovR3.Flip

/-!
# The rank two cube under the Reidemeister moves

Over a graded commutative ring with elements `h` of degree two and `t` of degree four the cube
of resolutions of a planar code with the structure constants of `K[X]/(X² - h X - t)` is a
based graded complex.  This file shows that, with the shifts of an oriented code, it changes by
a homotopy equivalence under relabellings and Reidemeister moves.

## Main results

* `KhovanovB.RankTwo.isHomotopyEquivalent_cube_of_curl`,
  `KhovanovB.RankTwo.isHomotopyEquivalent_cube_of_bigon`,
  `KhovanovB.RankTwo.isHomotopyEquivalent_cube_of_isIsoVia`: the cubes.
* `KhovanovB.RankTwo.isHomotopyEquivalent_of_planarChain`: oriented codes joined by a chain of
  moves through planar codes.
-/

universe u w

namespace KhovanovB

namespace RankTwo

open Diagram Diagram.PD CubeCommutes CubeFace ReidemeisterII CubeDegree Function

variable {K : Type u} [CommRing K] {σ : Type w} [SetLike σ K] [AddSubgroupClass σ K]
  {𝒜 : ℤ → σ} [GradedRing 𝒜]

/-- The structure constants `m` and `Δ` are those of `K[X]/(X² - h X - t)` with
`Δ 1 = 1 ⊗ X + X ⊗ 1 - h 1 ⊗ 1` and `Δ X = X ⊗ X + t 1 ⊗ 1`. -/
structure IsTable (h t : K) (m Δ : Bool → Bool → Bool → K) : Prop where
  m_eq : ∀ u v w, m u v w = if u && v then (if w then h else t)
    else if w = (u || v) then 1 else 0
  Δ_eq : ∀ u v w, Δ u v w = if u then (if v && w then 1 else if !v && !w then t else 0)
    else if v != w then 1 else if !v && !w then -h else 0

variable {h t : K} {m Δ : Bool → Bool → Bool → K}

/-- The multiplication is commutative. -/
theorem IsTable.m_comm (hT : IsTable h t m Δ) : ∀ a b c, m a b c = m b a c := by
  intro a b c
  rw [hT.m_eq, hT.m_eq]
  cases a <;> cases b <;> cases c <;> simp

/-- The comultiplication is cocommutative. -/
theorem IsTable.Δ_comm (hT : IsTable h t m Δ) : ∀ a b c, Δ a b c = Δ a c b := by
  intro a b c
  rw [hT.Δ_eq, hT.Δ_eq]
  cases a <;> cases b <;> cases c <;> simp

/-- The structure constants are unital and counital. -/
theorem IsTable.isUnital (hT : IsTable h t m Δ) : IsUnital m Δ := by
  constructor <;> intro l c <;> (first | rw [hT.m_eq] | rw [hT.Δ_eq]) <;>
    cases l <;> cases c <;> simp

/-- The cube of resolutions of a code over the structure constants `m`, `Δ`: its incidence numbers
as a matrix on the labelled states. -/
noncomputable def cubeMatrix (D : PD) (m Δ : Bool → Bool → Bool → K) :
    Matrix (Σ s : D.State, D.Circle s → Bool) (Σ s : D.State, D.Circle s → Bool) K :=
  Matrix.of (cubeIncidenceOver D.circleOf (fun c => D.edgeOf (c, 0)) (fun c => D.edgeOf (c, 2)) m Δ)

/-- The matrix of the cube is an incidence function for the standard signs. -/
theorem isCubeIncidence_cubeMatrix (D : PD) (m Δ : Bool → Bool → Bool → K) :
    IsCubeIncidence D.circleOf (fun c => D.edgeOf (c, 0)) (fun c => D.edgeOf (c, 2)) m Δ
      (fun s c => ((CubeCommutes.edgeSign s c : ℤ) : K)) (cubeMatrix D m Δ) :=
  isCubeIncidence_cubeIncidenceOver _ _ _ m Δ

/-- An entry of the cube, as the signed sum of the edge maps with one condition on each edge. -/
theorem cubeMatrix_apply (D : PD) (m Δ : Bool → Bool → Bool → K)
    (x y : Σ s : D.State, D.Circle s → Bool) :
    cubeMatrix D m Δ x y = ∑ c : D.Crossing,
      if x.1 c = false ∧ y.1 = Function.update x.1 c true ∧
          ∀ z : D.Edge, D.circleOf x.1 z ≠ D.circleOf x.1 (D.edgeOf (c, 0)) →
            D.circleOf x.1 z ≠ D.circleOf x.1 (D.edgeOf (c, 2)) →
            y.2 (D.circleOf y.1 z) = x.2 (D.circleOf x.1 z) then
        (CubeCommutes.edgeSign x.1 c : K) *
          (if D.circleOf x.1 (D.edgeOf (c, 0)) = D.circleOf x.1 (D.edgeOf (c, 2)) then
            Δ (x.2 (D.circleOf x.1 (D.edgeOf (c, 0)))) (y.2 (D.circleOf y.1 (D.edgeOf (c, 0))))
              (y.2 (D.circleOf y.1 (D.edgeOf (c, 2))))
          else
            m (x.2 (D.circleOf x.1 (D.edgeOf (c, 0)))) (x.2 (D.circleOf x.1 (D.edgeOf (c, 2))))
              (y.2 (D.circleOf y.1 (D.edgeOf (c, 0)))))
      else 0 := by
  rw [cubeMatrix, Matrix.of_apply, cubeIncidenceOver]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [KhovanovR3.edgeValue, mul_ite, mul_zero, ← ite_and]
  exact if_congr and_assoc rfl rfl

/-- The heights and degrees of the generators of a cube, shifted by the constants `c` and `d`. -/
noncomputable def cubeGrading (D : PD) (c d : ℤ) (x : Σ s : D.State, D.Circle s → Bool) : ℤ × ℤ :=
  (height x + c, -qDegree x + d)

variable {D D' : PD}

/-- The cube of a planar code is homogeneous of height one, before any shift. -/
theorem isHomogeneous_incidence_zero (hh : h ∈ 𝒜 2) (ht : t ∈ 𝒜 4) (hT : IsTable h t m Δ)
    (hD : D.IsPlanar) :
    GradedMatrix.IsHomogeneous 𝒜 (fun x => (height x, -qDegree x))
      (fun x => (height x, -qDegree x)) 1 (cubeMatrix D m Δ) :=
  isHomogeneous_incidence 𝒜 D.circleOf (fun c => D.edgeOf (c, 0)) (fun c => D.edgeOf (c, 2))
    D.circleOf_surjective
    (mergeOrSplit_of_forall _ _ _ fun s c hs => hD.circleOf_merge_or_split s c hs) m Δ
    (fun u v w => hT.m_eq u v w ▸ mulTable_mem 𝒜 hh ht u v w)
    (fun u v w => hT.Δ_eq u v w ▸ comulTable_mem 𝒜 hh ht u v w)
    CubeCommutes.edgeSign _ fun x y => cubeMatrix_apply D m Δ x y

/-- The cube of a planar code is homogeneous of height one. -/
theorem isHomogeneous_cubeMatrix (hh : h ∈ 𝒜 2) (ht : t ∈ 𝒜 4) (hT : IsTable h t m Δ)
    (hD : D.IsPlanar) (c d : ℤ) :
    GradedMatrix.IsHomogeneous 𝒜 (cubeGrading D c d) (cubeGrading D c d) 1 (cubeMatrix D m Δ) :=
  (isHomogeneous_incidence_zero hh ht hT hD).shift (c, d)

/-- The cube of a planar code squares to zero. -/
theorem cubeMatrix_mul_self (hT : IsTable h t m Δ) (hD : D.IsPlanar) :
    cubeMatrix D m Δ * cubeMatrix D m Δ = 0 := by
  ext x z
  rw [Matrix.mul_apply, Matrix.zero_apply]
  exact sum_incidence_mul_eq_zero D.circleOf (fun c => D.edgeOf (c, 0))
    (fun c => D.edgeOf (c, 2)) D.circleOf_surjective
    (mergeOrSplit_of_forall _ _ _ fun s c hs => hD.circleOf_merge_or_split s c hs) h t m Δ
    hT.m_eq hT.Δ_eq _ (fun x y => cubeMatrix_apply D m Δ x y) x z

/-- **The cube of a diagram with a curl.**  Adding a curl at the dart `d` changes the complex by
a homotopy equivalence, the heights shifted by `-1` and the degrees by `2` if `d` lies on the
over strand, and the degrees by `-1` otherwise. -/
theorem isHomotopyEquivalent_cube_of_curl (hh : h ∈ 𝒜 2) (ht : t ∈ 𝒜 4) (hT : IsTable h t m Δ)
    (hD : D.IsPlanar) (hD' : D'.IsPlanar) {d : D'.Dart} (hd : D'.edge d = D'.rot d)
    {f : D.Crossing → D'.Crossing} {r : D.Crossing → ZMod 4} (hE : D'.ErasesVia [d.1] D f r)
    (a b : ℤ) :
    GradedMatrix.IsHomotopyEquivalent 𝒜
      (cubeGrading D' (a - if D'.isOver d then 1 else 0) (b + if D'.isOver d then 2 else -1))
      (cubeMatrix D' m Δ) (cubeGrading D a b) (cubeMatrix D m Δ) := by
  classical
  obtain ⟨ext, φ, Z, hC⟩ := exists_isCurl_of_erasesVia hd hE
  have hMS := isMergeSplit_of_isPlanar hD
  have hMS' := isMergeSplit_of_isPlanar hD'
  obtain ⟨η, hη, hg⟩ := CubeGauge.exists_gauge_face f hC.face.inj (ext (D'.isOver d))
    (hC.ext_update _) (hC.ext_j _)
  have hI := (isCubeIncidence_cubeMatrix D m Δ).gauge fun s => (η s : K)
  have hI' := isCubeIncidence_cubeMatrix D' m Δ
  have hgK : ∀ s c, s c = false →
      ((CubeCommutes.edgeSign (ext (D'.isOver d) s) (f c) : ℤ) : K) =
        (η s : K) * (CubeCommutes.edgeSign s c : K) * (η (update s c true) : K) := fun s c hc => by
    rw [hg s c hc]
    push_cast
    ring
  have hFO := hC.faceO hMS'
  have hF := hC.face
  have hempty : ¬ (∅ : Set D'.Edge).Nonempty := Set.not_nonempty_empty
  have hne : ({D'.edgeOf d} : Set D'.Edge).Nonempty := hC.nonempty
  generalize hb : D'.isOver d = o at *
  cases o with
  | false =>
    obtain ⟨e, hL1, hL2, hL3, hdd, hod, hw, hx⟩ :=
      hC.exists_matching_false hMS' hMS hI hI' hT.m_comm hT.Δ_comm hT.isUnital hgK
    have key := isHomotopyEquivalent_of_matching (fun x y => cubeMatrix D m Δ x y)
      (fun x y => cubeMatrix D' m Δ x y)
      (isHomogeneous_incidence_zero hh ht hT hD') (cubeMatrix_mul_self hT hD') e
      (fun k => CubeCommutes.edgeSign (ext false k.1) d.1)
      (fun k => CubeRelabel.edgeSign_mul_self _ _) hdd hod η hη hw
      (fun k w w' => by rw [hx k w', mul_zero]) 0 (-1) (fun w => ?_) a b
    · exact key
    · rw [(hL3 w).qDegree hFO, (hL3 w).height hFO, hC.card_off, if_pos hne]
      simp
  | true =>
    obtain ⟨e, hL1, hL2, hL3, hdd, hod, hw, hx⟩ :=
      hC.exists_matching_true hMS' hMS hI hI' hT.m_comm hT.Δ_comm hT.isUnital hgK
    have key := isHomotopyEquivalent_of_matching (fun x y => cubeMatrix D m Δ x y)
      (fun x y => cubeMatrix D' m Δ x y)
      (isHomogeneous_incidence_zero hh ht hT hD') (cubeMatrix_mul_self hT hD') e
      (fun k => CubeCommutes.edgeSign (ext false k.1) d.1)
      (fun k => CubeRelabel.edgeSign_mul_self _ _) hdd hod η hη hw
      (fun k w w' => by rw [hx w k, zero_mul]) 1 2 (fun w => ?_) a b
    · exact key
    · rw [(hL3 w).qDegree hFO, (hL3 w).height hFO, hC.card_off, if_pos hne]
      simp [add_comm]
      omega

/-- **The cube of a diagram with a bigon.**  Pushing one strand over another changes the complex
by a homotopy equivalence, the heights shifted by `-1` and the degrees by `1`. -/
theorem isHomotopyEquivalent_cube_of_bigon (hh : h ∈ 𝒜 2) (ht : t ∈ 𝒜 4) (hT : IsTable h t m Δ)
    (hD : D.IsPlanar) (hD' : D'.IsPlanar) (hA : AddsBigon D D') (c₀ d₀ : ℤ) :
    GradedMatrix.IsHomotopyEquivalent 𝒜 (cubeGrading D' (c₀ - 1) (d₀ + 1)) (cubeMatrix D' m Δ)
      (cubeGrading D c₀ d₀) (cubeMatrix D m Δ) := by
  classical
  obtain ⟨a, b, W, A, B, f, ext, φ, hB, hF, hFa, hFb, hcases⟩ := hA.exists_isBigon_face hD'
  have hMS := isMergeSplit_of_isPlanar hD
  have hMS' := isMergeSplit_of_isPlanar hD'
  obtain ⟨η, hη, hg⟩ := CubeGauge.exists_gauge_face f hF.inj ext hF.ext_update hF.ext_apply
  have hI := (isCubeIncidence_cubeMatrix D m Δ).gauge fun s => (η s : K)
  have hI' := isCubeIncidence_cubeMatrix D' m Δ
  have hgK : ∀ s c, s c = false → ((CubeCommutes.edgeSign (ext s) (f c) : ℤ) : K) =
      (η s : K) * (CubeCommutes.edgeSign s c : K) * (η (update s c true) : K) := fun s c hc => by
    rw [hg s c hc]
    push_cast
    ring
  obtain ⟨e, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ :=
    exists_matching_of_isBigon hB hF hFa hFb hcases hMS hMS' hI hI' hT.m_comm hT.Δ_comm
      hT.isUnital hgK
  have hempty : ¬ (∅ : Set D'.Edge).Nonempty := Set.not_nonempty_empty
  -- the only crossing outside the face that the face resolves by `1` is `b`
  have hfb : ∀ c, f c ≠ b := fun c hc => by
    have h := hFb (fun _ => false)
    rw [← hc, hF.ext_apply] at h
    exact Bool.noConfusion h
  have hoff : ∀ s, (Finset.univ.filter fun c' => (∀ c, f c ≠ c') ∧ ext s c' = true) = {b} := by
    intro s
    ext c'
    rw [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨-, h, h'⟩
      rcases hcases c' with rfl | rfl | ⟨c, rfl⟩
      · rw [hFa] at h'
        exact Bool.noConfusion h'
      · rfl
      · exact absurd rfl (h c)
    · rintro rfl
      exact ⟨Finset.mem_univ _, hfb, hFb s⟩
  refine isHomotopyEquivalent_of_matching (fun x y => cubeMatrix D m Δ x y)
      (fun x y => cubeMatrix D' m Δ x y) (isHomogeneous_incidence_zero hh ht hT hD')
    (cubeMatrix_mul_self hT hD') e
    (Sum.elim (fun T => CubeCommutes.edgeSign T.1.1 a)
      fun T => CubeCommutes.edgeSign (e (Sum.inl (Sum.inr T))).1 b)
    ?_ ?_ h8 η hη h9 ?_ 1 1 ?_ c₀ d₀
  · rintro (T | T) <;> exact CubeRelabel.edgeSign_mul_self _ _
  · rintro (T | T)
    · exact h6 T
    · exact h7 T
  · rintro (T | T) w w'
    · rw [h10 w T, zero_mul]
    · rw [h11 T w', mul_zero]
  · intro w
    rw [(h5 w).qDegree hF, (h5 w).height hF, if_neg hempty, hoff, Finset.card_singleton]
    simp

/-- **The cube of a relabelled diagram.**  A relabelling changes the cube by signs of the states
and keeps heights and degrees. -/
theorem exists_sign_of_isIsoVia (hT : IsTable h t m Δ) (hD : D.IsPlanar) (hD' : D'.IsPlanar)
    {e : D.Crossing ≃ D'.Crossing} {r : D.Crossing → ZMod 4} (hiso : D.IsIsoVia D' e r) :
    ∃ ε : (Σ s : D.State, D.Circle s → Bool) → ℤ, (∀ x, ε x * ε x = 1) ∧
      (∀ c d x, cubeGrading D' c d (PlanarCube.isoEquiv hiso x) = cubeGrading D c d x) ∧
      ∀ x y, cubeMatrix D' m Δ (PlanarCube.isoEquiv hiso x) (PlanarCube.isoEquiv hiso y) *
        (ε y : K) = (ε x : K) * cubeMatrix D m Δ x y := by
  refine ⟨fun x => CubeRelabel.reorderSign e x.1,
    fun x => CubeRelabel.reorderSign_mul_self e x.1, fun c d x => ?_, fun x y => ?_⟩
  · rw [cubeGrading, cubeGrading, PlanarCube.qDegree_isoEquiv, PlanarCube.height_isoEquiv]
  · have key : cubeMatrix D' m Δ (PlanarCube.isoEquiv hiso x) (PlanarCube.isoEquiv hiso y) =
        ((CubeRelabel.reorderSign e x.1 * CubeRelabel.reorderSign e y.1 : ℤ) : K) *
          cubeMatrix D m Δ x y :=
      inc_relabel e hiso.edgeMap hiso.edgeMap_surjective D.circleOf_surjective
        D'.circleOf_surjective hiso.circleOf_edgeMap_eq_iff
        (fun s c => hiso.circleOf_marked_cases s c)
        (isMergeSplit_of_isPlanar hD) (isMergeSplit_of_isPlanar hD')
        hT.m_comm hT.Δ_comm (isCubeIncidence_cubeMatrix D m Δ) (isCubeIncidence_cubeMatrix D' m Δ)
        rfl (CubeRelabel.enhancedEquiv_snd D.circleOf_surjective D'.circleOf_surjective
          hiso.edgeMap_surjective hiso.circleOf_edgeMap_eq_iff x)
        rfl (CubeRelabel.enhancedEquiv_snd D.circleOf_surjective D'.circleOf_surjective
          hiso.edgeMap_surjective hiso.circleOf_edgeMap_eq_iff y)
    have h1 : ((CubeRelabel.reorderSign e y.1 : ℤ) : K) * (CubeRelabel.reorderSign e y.1 : K) =
        1 := by rw [← Int.cast_mul, CubeRelabel.reorderSign_mul_self, Int.cast_one]
    rw [key]
    push_cast
    linear_combination ((CubeRelabel.reorderSign e x.1 : K) * cubeMatrix D m Δ x y) * h1

/-- A relabelling changes the complex of the cube by a homotopy equivalence. -/
theorem isHomotopyEquivalent_cube_of_isIsoVia (hT : IsTable h t m Δ) (hD : D.IsPlanar)
    (hD' : D'.IsPlanar) {e : D.Crossing ≃ D'.Crossing} {r : D.Crossing → ZMod 4}
    (hiso : D.IsIsoVia D' e r) (c d : ℤ) :
    GradedMatrix.IsHomotopyEquivalent 𝒜 (cubeGrading D' c d) (cubeMatrix D' m Δ)
      (cubeGrading D c d) (cubeMatrix D m Δ) := by
  obtain ⟨ε, hε, hgr, hM⟩ := exists_sign_of_isIsoVia hT hD hD' hiso
  exact GradedMatrix.IsHomotopyEquivalent.of_reindex (PlanarCube.isoEquiv hiso)
    (fun x => Cancellation.signUnit K (ε x) (hε x))
    (fun x => (GradedMatrix.signUnit_mem (ε x) (hε x)).1)
    (fun x => (GradedMatrix.signUnit_mem (ε x) (hε x)).2) (hgr c d) hM

/-- **The cubes of the two sides of a triangle.**  Moving a strand across a triangle changes the
complex by a homotopy equivalence, with no shift. -/
theorem isHomotopyEquivalent_cube_of_isFlipVia (hh : h ∈ 𝒜 2) (ht : t ∈ 𝒜 4)
    (hT : IsTable h t m Δ) (hD : D.IsPlanar) (hD' : D'.IsPlanar) {a b c : D.Dart}
    {e : D.Crossing ≃ D'.Crossing} {Φ : D.Dart ≃ D'.Dart} (htri : KhovanovR3.IsTriangle D a b c)
    (hF : KhovanovR3.IsFlipVia D D' a b c e Φ) (hl : D.loops = D'.loops)
    (hov : ¬ (D.isOver a = D.isOver b ∧ D.isOver b = D.isOver c)) (c₀ d₀ : ℤ) :
    GradedMatrix.IsHomotopyEquivalent 𝒜 (cubeGrading D c₀ d₀) (cubeMatrix D m Δ)
      (cubeGrading D' c₀ d₀) (cubeMatrix D' m Δ) := by
  classical
  obtain ⟨κ, κ', W, i₁, i₂, i₃, i₄, i₅, e₁, e₂, ε, ε', η, hε1, hε1', hη, hε, hε', hB, -, -, hW,
    -⟩ := KhovanovR3.exists_matchings_of_isFlipVia_flip htri hF hl hD hD' hov hT.m_comm hT.Δ_comm
      hT.isUnital (isCubeIncidence_cubeMatrix D m Δ) (isCubeIncidence_cubeMatrix D' m Δ)
  refine GradedMatrix.IsHomotopyEquivalent.of_sign_matchings
    (isHomogeneous_cubeMatrix hh ht hT hD c₀ d₀) (cubeMatrix_mul_self hT hD)
    (isHomogeneous_cubeMatrix hh ht hT hD' c₀ d₀) (cubeMatrix_mul_self hT hD')
    e₁ e₂ ε ε' η hε1 hε1' hη hε hε' (fun w => ?_) hB
  simp only [cubeGrading, (hW w).1, (hW w).2]

section Oriented

variable {X Y : Σ D : PD, D.Orientation}

/-- The shift of the heights of an oriented code: minus the number of negative crossings. -/
noncomputable def heightShift (X : Σ D : PD, D.Orientation) : ℤ :=
  -((Finset.univ.filter fun c => X.1.sign X.2 c = -1).card : ℤ)

/-- The shift of the degrees of an oriented code: twice the number of negative crossings minus
the number of positive ones. -/
noncomputable def degreeShift (X : Σ D : PD, D.Orientation) : ℤ :=
  2 * ((Finset.univ.filter fun c => X.1.sign X.2 c = -1).card : ℤ) -
    ((Finset.univ.filter fun c => X.1.sign X.2 c = 1).card : ℤ)

variable (𝒜) in
/-- The normalized cubes of two oriented codes are homotopy equivalent. -/
def CubesEquivalent (m Δ : Bool → Bool → Bool → K) (X Y : Σ D : PD, D.Orientation) : Prop :=
  GradedMatrix.IsHomotopyEquivalent 𝒜 (cubeGrading X.1 (heightShift X) (degreeShift X))
    (cubeMatrix X.1 m Δ) (cubeGrading Y.1 (heightShift Y) (degreeShift Y)) (cubeMatrix Y.1 m Δ)

/-- Relabellings carrying the directions keep the homotopy type. -/
theorem cubesEquivalent_of_isoCarrying (hT : IsTable h t m Δ) (hX : X.1.IsPlanar)
    (hY : Y.1.IsPlanar)
    (hiso : IsoCarrying X.1 Y.1 X.2.out Y.2.out) : CubesEquivalent 𝒜 m Δ Y X := by
  have hp := hiso.card_filter_sign 1
  have hn := hiso.card_filter_sign (-1)
  obtain ⟨e, r, hvia, -⟩ := hiso.exists_isIsoVia
  have key := isHomotopyEquivalent_cube_of_isIsoVia (𝒜 := 𝒜) hT hX hY hvia (heightShift X)
    (degreeShift X)
  have e1 : heightShift Y = heightShift X := by simp only [heightShift, hn]
  have e2 : degreeShift Y = degreeShift X := by simp only [degreeShift, hn, hp]
  rw [CubesEquivalent, e1, e2]
  exact key

/-- The first Reidemeister move keeps the homotopy type. -/
theorem cubesEquivalent_of_addsOrientedCurl (hh : h ∈ 𝒜 2) (ht : t ∈ 𝒜 4) (hT : IsTable h t m Δ)
    (hX : X.1.IsPlanar) (hY : Y.1.IsPlanar) {ccw firstOver : Bool}
    (hmove : AddsOrientedCurl ccw firstOver X Y) : CubesEquivalent 𝒜 m Δ Y X := by
  obtain ⟨d, hd, -, -, hE⟩ := hmove
  have hp := hE.card_filter_sign 1
  have hn := hE.card_filter_sign (-1)
  have hs := Y.1.sign_of_edge_eq_rot Y.2 d hd
  obtain ⟨f, r, hvia, -⟩ := hE
  have key := isHomotopyEquivalent_cube_of_curl hh ht hT hX hY hd hvia (heightShift X)
    (degreeShift X)
  have e1 : heightShift X - (if Y.1.isOver d then 1 else 0) = heightShift Y := by
    simp only [heightShift, hn, List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
      Finset.filter_singleton, hs]
    cases Y.1.isOver d <;> simp
    ring
  have e2 : degreeShift X + (if Y.1.isOver d then 2 else -1) = degreeShift Y := by
    simp only [degreeShift, hn, hp, List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
      Finset.filter_singleton, hs]
    cases Y.1.isOver d <;> simp <;> ring
  rw [e1, e2] at key
  exact key

/-- The second Reidemeister move keeps the homotopy type. -/
theorem cubesEquivalent_of_addsOrientedBigon (hh : h ∈ 𝒜 2) (ht : t ∈ 𝒜 4) (hT : IsTable h t m Δ)
    (hX : X.1.IsPlanar) (hY : Y.1.IsPlanar) {parallel firstPositive : Bool}
    (hmove : AddsOrientedBigon parallel firstPositive X Y) : CubesEquivalent 𝒜 m Δ Y X := by
  obtain ⟨a, b, hne, hab, hba, hoa, hob, -, -, hE⟩ := hmove
  have hover : Y.1.isOver a ≠ Y.1.isOver b := by
    rw [hoa, hob]
    exact Bool.noConfusion
  have hp := hE.card_filter_sign 1
  have hn := hE.card_filter_sign (-1)
  have hs := Y.1.sign_add_sign_of_bigon Y.2 a b hab hba hover
  obtain ⟨f, r, hvia, -⟩ := hE
  have key := isHomotopyEquivalent_cube_of_bigon hh ht hT hX hY
    ⟨a, b, hne, hab, hba, hover, f, r, hvia⟩ (heightShift X) (degreeShift X)
  have hcard : ∀ ε : ℤ, ε = 1 ∨ ε = -1 →
      (([a.1, b.1] : List Y.1.Crossing).toFinset.filter fun c' => Y.1.sign Y.2 c' = ε).card =
        1 := by
    intro ε hε
    rw [List.toFinset_cons, List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
      Finset.filter_insert, Finset.filter_singleton]
    rcases Y.1.sign_eq_one_or Y.2 a.1 with ha | ha <;>
      rcases Y.1.sign_eq_one_or Y.2 b.1 with hb | hb <;>
      rcases hε with rfl | rfl <;> rw [ha, hb] at hs <;> simp [ha, hb] at hs ⊢
  have e1 : heightShift X - 1 = heightShift Y := by
    rw [heightShift, heightShift, hn, hcard (-1) (Or.inr rfl)]
    push_cast
    ring
  have e2 : degreeShift X + 1 = degreeShift Y := by
    rw [degreeShift, degreeShift, hn, hp, hcard 1 (Or.inl rfl), hcard (-1) (Or.inr rfl)]
    push_cast
    ring
  rw [e1, e2] at key
  exact key

/-- The third Reidemeister move keeps the homotopy type. -/
theorem cubesEquivalent_of_flipsOrientedTriangle (hh : h ∈ 𝒜 2) (ht : t ∈ 𝒜 4)
    (hT : IsTable h t m Δ) (hX : X.1.IsPlanar) (hY : Y.1.IsPlanar) {tm tb mb : Bool}
    (hmove : FlipsOrientedTriangle tm tb mb X Y) : CubesEquivalent 𝒜 m Δ X Y := by
  have hp := card_filter_sign_eq_of_isOrientedMove_triangle (τ := (tm, tb, mb)) (X := X)
    (Y := Y) hmove 1
  have hn := card_filter_sign_eq_of_isOrientedMove_triangle (τ := (tm, tb, mb)) (X := X)
    (Y := Y) hmove (-1)
  obtain ⟨a, b, c, hab, hbc, hac, h₁, h₂, h₃, hoa, hoc, -, -, -, hiso⟩ :=
    flipsOrientedTriangle_iff.1 hmove
  have htri : KhovanovR3.IsTriangle X.1 a b c := ⟨hab, hbc, hac, h₁, h₂, h₃⟩
  obtain ⟨e, Φ, hF, hl⟩ := KhovanovR3.exists_isFlipVia htri hiso.iso
  have hov : ¬ (X.1.isOver a = X.1.isOver b ∧ X.1.isOver b = X.1.isOver c) := by
    rintro ⟨e1, e2⟩
    rw [← e1, hoa, hoc] at e2
    exact Bool.noConfusion e2
  have key := isHomotopyEquivalent_cube_of_isFlipVia hh ht hT hX hY htri hF hl hov
    (heightShift X) (degreeShift X)
  have e1 : heightShift Y = heightShift X := by simp only [heightShift, hn]
  have e2 : degreeShift Y = degreeShift X := by simp only [degreeShift, hn, hp]
  rw [CubesEquivalent, e1, e2]
  exact key

/-- **Homotopy invariance along chains of moves.**  Two oriented codes joined by relabellings and
oriented Reidemeister moves through planar codes have homotopy equivalent normalized cubes. -/
theorem isHomotopyEquivalent_of_planarChain (hh : h ∈ 𝒜 2) (ht : t ∈ 𝒜 4)
    (hT : IsTable h t m Δ) (hchain : PlanarChain X Y) : CubesEquivalent 𝒜 m Δ X Y := by
  classical
  refine PlanarChain.rel (R := CubesEquivalent 𝒜 m Δ)
    (fun X => GradedMatrix.IsHomotopyEquivalent.refl _ _) (fun _ _ _ h1 h2 => h1.trans h2)
    (fun X Y => ?_) hchain
  have move : ∀ {X Y : Σ D : PD, D.Orientation}, X.1.IsPlanar → Y.1.IsPlanar →
      ∀ {τ : Bool × Bool ⊕ Bool × Bool ⊕ Bool × Bool × Bool}, IsOrientedMove τ X Y →
        CubesEquivalent 𝒜 m Δ Y X := by
    intro X Y hX hY τ hm
    rcases τ with ⟨ccw, firstOver⟩ | ⟨parallel, firstPositive⟩ | ⟨tm, tb, mb⟩
    · exact cubesEquivalent_of_addsOrientedCurl hh ht hT hX hY hm
    · exact cubesEquivalent_of_addsOrientedBigon hh ht hT hX hY hm.addsOrientedBigon
    · exact GradedMatrix.IsHomotopyEquivalent.symm
        (cubesEquivalent_of_flipsOrientedTriangle hh ht hT hX hY hm)
  rintro ⟨hX, hY, hiso | ⟨τ, hm | hm⟩⟩
  · exact GradedMatrix.IsHomotopyEquivalent.symm (cubesEquivalent_of_isoCarrying hT hX hY hiso)
  · exact GradedMatrix.IsHomotopyEquivalent.symm (move hX hY hm)
  · exact move hY hX hm

end Oriented

end RankTwo

end KhovanovB
