/-
Ambient isotopy of singular oriented knots is an equivalence relation.
-/
import Canon.Knot.SingularOrientedKnot
import Canon.Lemmas.Knot.SingularLink
import Canon.Lemmas.Knot.AmbientIsotopyDet
import Canon.Lemmas.Manifold.OrientationPreserves

/-!
# Ambient isotopy of singular oriented knots

Double points of a singular link, and the relation `Knot.SingularOrientedKnot.AmbientIsotopic`:
it is reflexive, symmetric and transitive, it keeps the number of double points, and two singular
oriented knots have the same class exactly when an ambient isotopy carries one to the other.

## Main results

* `Knot.MarkedSingularLink.exists_doublePoint_eq_of_comp`: a map of the ambient manifold carrying
  one singular knot to another carries double points to double points.
* `Knot.SingularOrientedKnot.ambientIsotopic_equivalence`: ambient isotopy is an equivalence
  relation.
* `Knot.SingularOrientedKnotClass.mk_eq_mk_iff`: equality of classes is ambient isotopy.
* `Knot.SingularOrientedKnot.AmbientIsotopic.numDoublePoints_eq`: ambient isotopic singular knots
  have the same number of double points.
-/

open scoped Manifold ContDiff

open Module

namespace Knot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

namespace MarkedSingularLink

variable {n k k' : ℕ}

/-- The `j`-th double point is the image of either of its two preimages. -/
theorem doublePoint_eq (K : MarkedSingularLink I M n k) (j : Fin k) (b : Bool) :
    K.doublePoint j = K (K.branch j b).1 (K.branch j b).2 := by
  cases b
  · exact K.apply_branch j
  · rfl

/-- Differently numbered double points are different points. -/
theorem doublePoint_injective (K : MarkedSingularLink I M n k) : Function.Injective K.doublePoint :=
  fun _ _ h => K.apply_branch_eq_iff.1 h

/-- A point of a singular link with two different preimages is one of its double points. -/
theorem exists_doublePoint_of_eq (K : MarkedSingularLink I M n k) {p q : Fin n × ℝ}
    (h : K p.1 p.2 = K q.1 q.2) (hne : ¬ SameParam p q) : ∃ j, K p.1 p.2 = K.doublePoint j := by
  obtain ⟨j, b, h1, -⟩ := K.exists_branch_of_eq h hne
  exact ⟨j, (K.apply_eq_of_sameParam h1).trans (K.doublePoint_eq j b).symm⟩

/-- A map `f` of the ambient manifold that carries a singular knot `K` to a singular knot `K'`,
through a map `θ` of the line inducing an injection of the circle, maps every double point of `K`
to a double point of `K'`. -/
theorem exists_doublePoint_eq_of_comp (K : MarkedSingularLink I M 1 k)
    (K' : MarkedSingularLink I M 1 k')
    {f : M → M} {θ : ℝ → ℝ}
    (hθ : ∀ s t, SameParam ((0 : Fin 1), θ s) (0, θ t) ↔ SameParam ((0 : Fin 1), s) (0, t))
    (h : ∀ t, K' 0 (θ t) = f (K 0 t)) (j : Fin k) :
    ∃ j', f (K.doublePoint j) = K'.doublePoint j' := by
  have ha : K.branch j true = (0, (K.branch j true).2) := Prod.ext (Subsingleton.elim _ _) rfl
  have hb : K.branch j false = (0, (K.branch j false).2) := Prod.ext (Subsingleton.elim _ _) rfl
  have hab : K 0 (K.branch j true).2 = K 0 (K.branch j false).2 := by
    have h1 := K.apply_branch j
    rw [ha, hb] at h1
    exact h1
  have hne : ¬ SameParam ((0 : Fin 1), θ (K.branch j true).2) (0, θ (K.branch j false).2) := by
    rw [hθ, ← ha, ← hb]
    exact K.not_sameParam_branch j
  have h2 : K' 0 (θ (K.branch j true).2) = K' 0 (θ (K.branch j false).2) := by
    rw [h, h, hab]
  obtain ⟨j', hj'⟩ := K'.exists_doublePoint_of_eq
    (p := ((0 : Fin 1), θ (K.branch j true).2)) (q := (0, θ (K.branch j false).2)) h2 hne
  refine ⟨j', ?_⟩
  rw [← hj']
  show f (K (K.branch j true).1 (K.branch j true).2) = K' 0 (θ (K.branch j true).2)
  rw [h, ha]

end MarkedSingularLink

/-! ### Differentials of mutually inverse maps -/

/-- A member of a jointly smooth family of maps is smooth. -/
theorem contMDiff_of_contMDiff_uncurry {Φ : ℝ → M → M}
    (hΦ : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M => Φ p.1 p.2)) (u : ℝ) :
    ContMDiff I I ∞ (Φ u) :=
  hΦ.comp (contMDiff_const.prodMk contMDiff_id)

/-- The chain rule for a composite of two self-maps of a manifold, at a point whose image is
named. -/
theorem mfderiv_comp_apply_of_eq {f g : M → M} {x y : M} (hf : MDifferentiableAt I I f x)
    (hg : MDifferentiableAt I I g y) (hxy : f x = y) (v : TangentSpace I x) :
    (mfderiv I I (fun z => g (f z)) x v : E) = mfderiv I I g y (mfderiv I I f x v : E) := by
  subst hxy
  have h := mfderiv_comp x hg hf
  exact congrArg (fun L : E →L[ℝ] E => L v) h

/-- The differential of a left inverse undoes the differential. -/
theorem mfderiv_leftInverse_apply {f g : M → M} {x y : M} (hf : MDifferentiableAt I I f x)
    (hg : MDifferentiableAt I I g y) (hgf : ∀ z, g (f z) = z) (hxy : f x = y)
    (v : TangentSpace I x) : (mfderiv I I g y (mfderiv I I f x v : E) : E) = v := by
  rw [← mfderiv_comp_apply_of_eq hf hg hxy]
  have h : (fun z => g (f z)) = id := funext hgf
  rw [h, mfderiv_id]
  rfl

namespace SingularOrientedKnot

variable [IsManifold I 1 M] {o : Option (Manifold.Orientation I M)}

/-- Every singular oriented knot is ambient isotopic to itself, by the constant isotopy. -/
theorem AmbientIsotopic.refl (K : SingularOrientedKnot I M o) : K.AmbientIsotopic K := by
  refine ⟨fun _ x => x, fun _ x => x, OrderIso.refl ℝ, contMDiff_snd, contMDiff_snd,
    fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ _ => Iff.rfl, fun _ => rfl, ?_⟩
  intro j j' hjj'
  obtain rfl : j = j' := K.toSingularLink.doublePoint_injective hjj'
  refine ⟨LinearEquiv.refl ℝ _, fun v => ?_, ?_⟩
  · have h : (fun x : M => x) = id := rfl
    rw [h, mfderiv_id]
    rfl
  · rw [Orientation.map_refl]
    rfl

/-- Ambient isotopy of singular oriented knots is symmetric: the inverse diffeomorphisms form an
ambient isotopy back. -/
theorem AmbientIsotopic.symm {K K' : SingularOrientedKnot I M o} (h : K.AmbientIsotopic K') :
    K'.AmbientIsotopic K := by
  obtain ⟨Φ, Ψ, θ, hΦ, hΨ, hΨΦ, hΦΨ, h0, hθ, hK, hor⟩ := h
  refine ⟨Ψ, Φ, θ.symm, hΨ, hΦ, hΦΨ, hΨΦ, fun x => ?_, fun s t => ?_, fun t => ?_, ?_⟩
  · have h1 := hΨΦ 0 x
    rwa [h0] at h1
  · have h1 := hθ (θ.symm s) (θ.symm t)
    rw [θ.apply_symm_apply, θ.apply_symm_apply] at h1
    exact h1.symm
  · have h1 := hK (θ.symm t)
    rw [θ.apply_symm_apply] at h1
    rw [h1, hΨΦ]
  · intro j' j hjj'
    have h1 : Φ 1 (K.toSingularLink.doublePoint j) = K'.toSingularLink.doublePoint j' := by
      rw [← hjj', hΦΨ]
    obtain ⟨A, hA, hAo⟩ := hor j j' h1
    refine ⟨A.symm, fun w => ?_, ?_⟩
    · have h2 := mfderiv_leftInverse_apply
        (((contMDiff_of_contMDiff_uncurry hΦ 1).mdifferentiable (by simp)) _)
        (((contMDiff_of_contMDiff_uncurry hΨ 1).mdifferentiable (by simp)) _) (hΨΦ 1) h1
        (A.symm w)
      rw [← hA, A.apply_symm_apply] at h2
      exact h2.symm
    · rw [← hAo, ← Orientation.map_symm, Equiv.symm_apply_apply]

/-- Ambient isotopy of singular oriented knots is transitive: the composites of the
diffeomorphisms of two ambient isotopies form an ambient isotopy. -/
theorem AmbientIsotopic.trans {K K' K'' : SingularOrientedKnot I M o}
    (h : K.AmbientIsotopic K') (h' : K'.AmbientIsotopic K'') : K.AmbientIsotopic K'' := by
  obtain ⟨Φ, Ψ, θ, hΦ, hΨ, hΨΦ, hΦΨ, h0, hθ, hK, hor⟩ := h
  obtain ⟨Φ', Ψ', θ', hΦ', hΨ', hΨΦ', hΦΨ', h0', hθ', hK', hor'⟩ := h'
  refine ⟨fun u x => Φ' u (Φ u x), fun u x => Ψ u (Ψ' u x), θ.trans θ',
    hΦ'.comp (contMDiff_fst.prodMk hΦ), hΨ.comp (contMDiff_fst.prodMk hΨ'),
    fun u x => ?_, fun u x => ?_, fun x => ?_, fun s t => ?_, fun t => ?_, ?_⟩
  · show Ψ u (Ψ' u (Φ' u (Φ u x))) = x
    rw [hΨΦ', hΨΦ]
  · show Φ' u (Φ u (Ψ u (Ψ' u x))) = x
    rw [hΦΨ, hΦΨ']
  · show Φ' 0 (Φ 0 x) = x
    rw [h0, h0']
  · exact (hθ' (θ s) (θ t)).trans (hθ s t)
  · show K''.toSingularLink 0 (θ' (θ t)) = Φ' 1 (Φ 1 (K.toSingularLink 0 t))
    rw [hK', hK]
  · intro j j'' hjj''
    obtain ⟨j', hj'⟩ := K.toSingularLink.exists_doublePoint_eq_of_comp K'.toSingularLink
      hθ hK j
    have hj'' : Φ' 1 (K'.toSingularLink.doublePoint j') = K''.toSingularLink.doublePoint j'' := by
      rw [← hj']
      exact hjj''
    obtain ⟨A, hA, hAo⟩ := hor j j' hj'
    obtain ⟨A', hA', hAo'⟩ := hor' j' j'' hj''
    refine ⟨A.trans A', fun v => ?_, ?_⟩
    · have h2 := mfderiv_comp_apply_of_eq
        (((contMDiff_of_contMDiff_uncurry hΦ 1).mdifferentiable (by simp)) _)
        (((contMDiff_of_contMDiff_uncurry hΦ' 1).mdifferentiable (by simp)) _) hj' v
      rw [← hA, ← hA'] at h2
      exact h2.symm
    · rw [Manifold.Orientation.map_trans_apply, hAo, hAo']

/-- Ambient isotopy of singular oriented knots is an equivalence relation. -/
theorem ambientIsotopic_equivalence :
    Equivalence (AmbientIsotopic (I := I) (M := M) (o := o)) :=
  ⟨AmbientIsotopic.refl, AmbientIsotopic.symm, AmbientIsotopic.trans⟩

/-- Ambient isotopic singular oriented knots have the same number of double points. -/
theorem AmbientIsotopic.numDoublePoints_eq {K K' : SingularOrientedKnot I M o}
    (h : K.AmbientIsotopic K') : K.numDoublePoints = K'.numDoublePoints := by
  have key : ∀ {K K' : SingularOrientedKnot I M o}, K.AmbientIsotopic K' →
      K.numDoublePoints ≤ K'.numDoublePoints := by
    intro K K' h
    obtain ⟨Φ, Ψ, θ, hΦ, hΨ, hΨΦ, hΦΨ, h0, hθ, hK, hor⟩ := h
    have hinj : Function.Injective (Φ 1) := Function.LeftInverse.injective (hΨΦ 1)
    choose g hg using K.toSingularLink.exists_doublePoint_eq_of_comp K'.toSingularLink hθ hK
    have hg' : Function.Injective g := fun j₁ j₂ h12 =>
      K.toSingularLink.doublePoint_injective (hinj ((hg j₁).trans (h12 ▸ (hg j₂).symm)))
    simpa using Fintype.card_le_of_injective g hg'
  exact le_antisymm (key h) (key h.symm)

end SingularOrientedKnot

namespace SingularOrientedKnot

/-! ### Knots with the same oriented curve -/

section SameCurve

/-- At a point named in two ways, the differential of the identity carries an orientation of
the tangent space to itself. -/
theorem exists_linearEquiv_mfderiv_id {x y : M} (hxy : x = y)
    (ρ : Orientation ℝ (TangentSpace I x) (Fin (finrank ℝ E)))
    (ρ' : Orientation ℝ (TangentSpace I y) (Fin (finrank ℝ E))) (hρ : ρ' = ρ) :
    ∃ A : TangentSpace I x ≃ₗ[ℝ] TangentSpace I y,
      (∀ v, A v = mfderiv I I (fun z : M => z) x v) ∧
        Orientation.map (Fin (finrank ℝ E)) A ρ = ρ' := by
  subst hxy
  subst hρ
  refine ⟨LinearEquiv.refl ℝ _, fun v => ?_, ?_⟩
  · have h : (fun z : M => z) = id := rfl
    rw [h, mfderiv_id]
    rfl
  · rw [Orientation.map_refl]
    rfl

variable [IsManifold I 1 M] {o : Option (Manifold.Orientation I M)}

/-- Two singular oriented knots whose curves differ by a shift of the parameter, with the same
orientations at the same double points, are ambient isotopic: the starting point on the circle,
the numbering of the double points and the order of the two preimages of each do not matter. -/
theorem ambientIsotopic_of_shift {K K' : SingularOrientedKnot I M o} (c : ℝ)
    (h : ∀ t, K'.toSingularLink 0 t = K.toSingularLink 0 (t + c))
    (hρ : ∀ j j', K.toSingularLink.doublePoint j = K'.toSingularLink.doublePoint j' →
      K'.ballOrientation j' = K.ballOrientation j) : K.AmbientIsotopic K' := by
  refine ⟨fun _ x => x, fun _ x => x, OrderIso.addRight (-c), contMDiff_snd, contMDiff_snd,
    fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl, fun s t => ?_, fun t => ?_, ?_⟩
  · simp only [SameParam, OrderIso.addRight_apply, add_sub_add_right_eq_sub]
  · show K'.toSingularLink 0 (t + -c) = K.toSingularLink 0 t
    rw [h, neg_add_cancel_right]
  · intro j j' hjj'
    exact exists_linearEquiv_mfderiv_id hjj' _ _ (hρ j j' hjj')

end SameCurve

/-! ### Singular knots with and without an orientation of the manifold -/

section Forget

variable [IsManifold I 1 M]

/-- If the manifold is oriented, the orientation of the ball at each double point of a singular
oriented knot is the orientation of the manifold. -/
theorem compatible {o : Option (Manifold.Orientation I M)} (K : SingularOrientedKnot I M o)
    (o' : Manifold.Orientation I M) (ho : o' ∈ o) (j : Fin K.numDoublePoints) :
    K.ballOrientation j = o'.toFun (K.toSingularLink.doublePoint j) :=
  K.2.2.2 o' ho j

/-- In an oriented manifold a singular oriented knot is its underlying singular knot and nothing
more: the orientations of the balls are those of the manifold. -/
theorem forget_bijective (o' : Manifold.Orientation I M) :
    Function.Bijective fun K : SingularOrientedKnot I M (some o') =>
      (⟨K.numDoublePoints, K.toSingularLink⟩ : Σ k, MarkedSingularLink I M 1 k) := by
  constructor
  · rintro ⟨k, K, ρ, hρ⟩ ⟨k', K', ρ', hρ'⟩ h
    simp only [Sigma.mk.injEq] at h
    obtain ⟨rfl, h2⟩ := h
    obtain rfl := eq_of_heq h2
    have h3 : ρ = ρ' := funext fun j =>
      (hρ o' (Option.mem_some_self o') j).trans (hρ' o' (Option.mem_some_self o') j).symm
    subst h3
    rfl
  · rintro ⟨k, K⟩
    exact ⟨⟨k, K, fun j => o'.toFun _, fun o'' h j => by
      obtain rfl := Option.mem_some_iff.1 h
      rfl⟩, rfl⟩

/-- Every singular knot of a finite-dimensional manifold underlies a singular oriented knot,
whether the manifold has been given an orientation or not. -/
theorem exists_toSingularLink_eq [FiniteDimensional ℝ E] (o : Option (Manifold.Orientation I M))
    {k : ℕ} (K : MarkedSingularLink I M 1 k) :
    ∃ K' : SingularOrientedKnot I M o, ∀ t, K'.toSingularLink 0 t = K 0 t := by
  cases o with
  | none =>
    exact ⟨⟨k, K, fun _ => (Module.finBasis ℝ E).orientation,
      fun _ h => (Option.not_mem_none _ h).elim⟩, fun _ => rfl⟩
  | some o' =>
    exact ⟨⟨k, K, fun j => o'.toFun _, fun o'' h j => by
      obtain rfl := Option.mem_some_iff.1 h
      rfl⟩, fun _ => rfl⟩

end Forget

/-! ### Knots in a vector space -/

section VectorSpace

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {o : Option (Manifold.Orientation 𝓘(ℝ, F) F)}

/-- A family of self-maps of a normed space is jointly smooth in the sense of manifolds exactly
when it is jointly smooth in the sense of calculus. -/
theorem contMDiff_uncurry_iff_contDiff {Φ : ℝ → F → F} :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, F)) 𝓘(ℝ, F) ∞ (fun p : ℝ × F => Φ p.1 p.2) ↔
      ContDiff ℝ ∞ fun p : ℝ × F => Φ p.1 p.2 := by
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
  exact contMDiff_iff_contDiff

/-- A linear equivalence of tangent spaces of a vector space that is the differential of a map
with positive Jacobian determinant carries every orientation to itself. -/
theorem orientation_map_eq_of_det_pos [FiniteDimensional ℝ F] {x y : F} {f : F → F}
    (A : TangentSpace 𝓘(ℝ, F) x ≃ₗ[ℝ] TangentSpace 𝓘(ℝ, F) y)
    (hA : ∀ v, A v = mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) f x v) (hdet : 0 < (fderiv ℝ f x).det)
    (ρ : Orientation ℝ (TangentSpace 𝓘(ℝ, F) x) (Fin (finrank ℝ F))) :
    Orientation.map (Fin (finrank ℝ F)) A ρ = ρ := by
  let A' : F ≃ₗ[ℝ] F := A
  let ρ' : Orientation ℝ F (Fin (finrank ℝ F)) := ρ
  have h2 : (A' : F →ₗ[ℝ] F) = (fderiv ℝ f x : F →ₗ[ℝ] F) :=
    LinearMap.ext fun v => by
      have h3 := hA v
      rw [mfderiv_eq_fderiv] at h3
      exact h3
  have h4 : 0 < LinearMap.det (A' : F →ₗ[ℝ] F) := by
    rw [h2]
    exact hdet
  exact (Orientation.map_eq_iff_det_pos ρ' A' (Fintype.card_fin _)).2 h4

/-- A linear equivalence of tangent spaces of a vector space that is the differential of a map
whose differential is the identity carries every orientation to itself. -/
theorem exists_linearEquiv_of_mfderiv_eq_id {x y : F} {f : F → F}
    (hd : ∀ w : F, mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) f x w = w)
    (ρ : Orientation ℝ (TangentSpace 𝓘(ℝ, F) x) (Fin (finrank ℝ F)))
    (ρ' : Orientation ℝ (TangentSpace 𝓘(ℝ, F) y) (Fin (finrank ℝ F))) (hρ : ρ' = ρ) :
    ∃ A : TangentSpace 𝓘(ℝ, F) x ≃ₗ[ℝ] TangentSpace 𝓘(ℝ, F) y,
      (∀ v, A v = mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) f x v) ∧
        Orientation.map (Fin (finrank ℝ F)) A ρ = ρ' := by
  subst hρ
  exact ⟨LinearEquiv.refl ℝ F, fun w => (hd w).symm,
    DFunLike.congr_fun (Orientation.map_refl (R := ℝ) (M := F) (Fin (finrank ℝ F))) _⟩

/-- In a finite-dimensional vector space an ambient isotopy between two singular oriented knots
matches their double points, and the orientations chosen at matching double points are equal:
the differentials of an isotopy from the identity have positive determinant. -/
theorem AmbientIsotopic.exists_bijective_ballOrientation_eq [FiniteDimensional ℝ F]
    {K K' : SingularOrientedKnot 𝓘(ℝ, F) F o} (h : K.AmbientIsotopic K') :
    ∃ g : Fin K.numDoublePoints → Fin K'.numDoublePoints, Function.Bijective g ∧
      ∀ j, K'.ballOrientation (g j) = K.ballOrientation j := by
  have hcard := h.numDoublePoints_eq
  obtain ⟨Φ, Ψ, θ, hΦ, hΨ, hΨΦ, hΦΨ, h0, hθ, hK, hor⟩ := h
  have hinj : Function.Injective (Φ 1) := Function.LeftInverse.injective (hΨΦ 1)
  choose g hg using K.toSingularLink.exists_doublePoint_eq_of_comp K'.toSingularLink hθ hK
  have hg' : Function.Injective g := fun j₁ j₂ h12 =>
    K.toSingularLink.doublePoint_injective (hinj ((hg j₁).trans (h12 ▸ (hg j₂).symm)))
  refine ⟨g, (Fintype.bijective_iff_injective_and_card g).2 ⟨hg', by simpa using hcard⟩,
    fun j => ?_⟩
  obtain ⟨A, hA, hAo⟩ := hor j (g j) (hg j)
  rw [← hAo]
  exact orientation_map_eq_of_det_pos A hA
    (det_fderiv_pos_of_isotopy (contMDiff_uncurry_iff_contDiff.1 hΦ)
      (contMDiff_uncurry_iff_contDiff.1 hΨ) hΨΦ h0 1 (K.toSingularLink.doublePoint j))
    (K.ballOrientation j)

/-- A translate of a singular oriented knot in a vector space, with the same orientations at the
translated double points, is ambient isotopic to it. -/
theorem ambientIsotopic_of_translate {K K' : SingularOrientedKnot 𝓘(ℝ, F) F o} (v : F)
    (h : ∀ t, K'.toSingularLink 0 t = K.toSingularLink 0 t + v)
    (hρ : ∀ j j', K.toSingularLink.doublePoint j + v = K'.toSingularLink.doublePoint j' →
      K'.ballOrientation j' = K.ballOrientation j) : K.AmbientIsotopic K' := by
  refine ⟨fun u x => x + u • v, fun u x => x - u • v, OrderIso.refl ℝ,
    (contMDiff_uncurry_iff_contDiff (Φ := fun u x => x + u • v)).2
      (contDiff_snd.add (contDiff_fst.smul contDiff_const)),
    (contMDiff_uncurry_iff_contDiff (Φ := fun u x => x - u • v)).2
      (contDiff_snd.sub (contDiff_fst.smul contDiff_const)),
    fun u x => add_sub_cancel_right x _, fun u x => sub_add_cancel x _, fun x => ?_,
    fun _ _ => Iff.rfl, fun t => ?_, ?_⟩
  · show x + (0 : ℝ) • v = x
    rw [zero_smul, add_zero]
  · show K'.toSingularLink 0 t = K.toSingularLink 0 t + (1 : ℝ) • v
    rw [one_smul, h]
  · intro j j' hjj'
    have hjj : K.toSingularLink.doublePoint j + v = K'.toSingularLink.doublePoint j' := by
      rw [← hjj']
      show _ = K.toSingularLink.doublePoint j + (1 : ℝ) • v
      rw [one_smul]
    have hd : ∀ w : F, mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) (fun x : F => x + (1 : ℝ) • v)
        (K.toSingularLink.doublePoint j) w = w := fun w => by
      rw [mfderiv_eq_fderiv, fderiv_add_const, fderiv_fun_id]
      rfl
    exact exists_linearEquiv_of_mfderiv_eq_id hd _ _ (hρ j j' hjj)

end VectorSpace

end SingularOrientedKnot

namespace SingularOrientedKnotClass

variable [IsManifold I 1 M] {o : Option (Manifold.Orientation I M)}

/-- Two singular oriented knots have the same class exactly when an ambient isotopy carries the
one to the other. -/
theorem mk_eq_mk_iff {K K' : SingularOrientedKnot I M o} : mk K = mk K' ↔ K.AmbientIsotopic K' :=
  Quot.eq.trans SingularOrientedKnot.ambientIsotopic_equivalence.eqvGen_iff

/-- Every class is the class of a singular oriented knot. -/
theorem mk_surjective :
    Function.Surjective (mk : SingularOrientedKnot I M o → SingularOrientedKnotClass I M o) :=
  Quot.mk_surjective

end SingularOrientedKnotClass

end Knot
