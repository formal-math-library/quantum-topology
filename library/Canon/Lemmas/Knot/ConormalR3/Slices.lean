/-
Sheaves on space-time along a Legendrian isotopy of the conormal tori of two knots.
-/
import Canon.Lemmas.Knot.ConormalR3.IsotopyExtension
import Canon.Lemmas.Knot.ConormalR3.TimeSlice
import Canon.Lemmas.KnotContact.LegendrianTorus.Basic
import Canon.Lemmas.MicrolocalSheaf.Assembly.FragmentInduction
import Canon.Lemmas.MicrolocalSheaf.Assembly.TimeChange
import Canon.Lemmas.MicrolocalSheaf.Transform.ModelEquivalence

/-!
# The slices of the sheaves along a Legendrian isotopy

A Legendrian isotopy of the unit conormals of two knots extends to a homogeneous Hamiltonian
isotopy, which near the conormals is a composition of chart fragments.  The cones over the tori and
the time covariables form a set of covectors of space-time.  Sheaves with micro-support there are
equivalent, by restriction to the time zero, to the sheaves with micro-support in the conormal of
the first knot.  The isotopy run backwards gives the reflected set, and so restriction to the time
one is an equivalence for the second knot.

See more: Guillermou, Kashiwara and Schapira, *Sheaf quantization of Hamiltonian isotopies and
applications to non-displaceability problems*, Section 3.

## Main results

* `KnotContact.exists_composeFragments_cone`: the isotopy as a composition of fragments.
* `KnotContact.isEquivalenceOn_timeSlice_zero`: the slice at the time zero.
* `KnotContact.restrictCovectors_reflectTime`: the isotopy run backwards.
* `KnotContact.exists_isEquivalenceOn_timeSlice`: the slices at both ends.
-/

universe w w'

open CategoryTheory Set
open TopCat.Sheaf.Microlocal MicrolocalSheaf
open scoped Manifold ContDiff

noncomputable section

namespace KnotContact

/-! ### The isotopy -/

/-- The covector of a non-zero vector is not zero. -/
theorem covector_mem_puncturedCotangent {x : Phase} (hx : x.2 ≠ 0) :
    covector x ∈ puncturedCotangent 𝓘(ℝ, Space) := fun h =>
  hx (by
    have h1 := DFunLike.congr_fun (show (innerSL ℝ x.2 : Space →L[ℝ] ℝ) = 0 from h) x.2
    simpa using h1)

/-- The conormal covectors of a knot are the positive multiples of the unit ones. -/
theorem range_covector_smul {K : SpaceKnot} {φ : Circle × Circle → Phase}
    (h : range φ = unitConormal K) :
    range (fun j : (Circle × Circle) × Ioi (0 : ℝ) =>
      covector ((φ j.1).1, (j.2 : ℝ) • (φ j.1).2)) = conormalCovectors K := by
  ext q
  constructor
  · rintro ⟨⟨u, c, hc⟩, rfl⟩
    obtain ⟨s, hs, hn, ho⟩ : φ u ∈ unitConormal K := h ▸ mem_range_self u
    refine ⟨covector_mem_puncturedCotangent (smul_ne_zero (ne_of_gt hc) (norm_ne_zero_iff.1
      (by rw [hn]; exact one_ne_zero))), s, hs, ?_⟩
    show innerSL ℝ (c • (φ u).2) (deriv (K 0) s) = 0
    simp [ho]
  · rintro ⟨hq, s, hs, ho⟩
    obtain ⟨p, hp⟩ := (InnerProductSpace.toDual ℝ Space).surjective (q.2 : Space →L[ℝ] ℝ)
    have hqp : q = covector (q.proj, p) := cotangent_ext rfl hp.symm
    have hp0 : p ≠ 0 := fun h0 =>
      hq (hp.symm.trans ((congrArg _ h0).trans (map_zero _)))
    obtain ⟨u, hu⟩ : (q.proj, ‖p‖⁻¹ • p) ∈ range φ := by
      rw [h]
      refine ⟨s, hs, norm_smul_inv_norm hp0, ?_⟩
      rw [real_inner_smul_left, mul_eq_zero]
      exact .inr ((DFunLike.congr_fun hp (deriv (K 0) s)).trans ho)
    refine ⟨⟨u, ‖p‖, norm_pos_iff.2 hp0⟩, ?_⟩
    simp only [hu]
    rw [smul_inv_smul₀ (norm_ne_zero_iff.2 hp0)]
    exact hqp.symm

/-- **A Legendrian isotopy is a composition of fragments.**  At all times the composition carries
the cone over the first torus of a family to the cone over a later one. -/
theorem exists_composeFragments_cone {φ : ℝ → Circle × Circle → Phase}
    (hφ : ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡 1).prod (𝓡 1))) 𝓘(ℝ, Phase) ∞ (Function.uncurry φ))
    (hL : ∀ t, IsLegendrianEmbedding (φ t)) :
    ∃ l : List (ChartFragment ℝ Space Space), (∀ f ∈ l, ∀ x w, f.profile (0, x, w) = 0) ∧
      ∀ t u, ∀ c : ℝ, 0 < c → composeFragments l (t, covector ((φ 0 u).1, c • (φ 0 u).2)) =
        covector ((φ (Real.smoothTransition t) u).1, c • (φ (Real.smoothTransition t) u).2) := by
  choose h0 h1 hinj himm hleg using fun t => isLegendrianEmbedding_iff.1 (hL t)
  obtain ⟨Φ, hΦ, hΦφ⟩ := exists_isHomogeneousHamiltonianIsotopy (φ := φ) hφ h1 hinj himm hleg
  obtain ⟨l, hl0, hl⟩ := hΦ.exists_composeFragments_eqOn isOpen_univ le_rfl zero_le_one
    (subset_univ _) (isCompact_range (continuous_fst.comp (h0 0).continuous))
  have hχ : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  refine ⟨l.map (ChartFragment.changeTime hχ), fun f hf x w => ?_, fun t u c hc => ?_⟩
  · obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hf
    change g.profile _ = 0
    simp [hl0 g hg]
  · have hne : covector ((φ 0 u).1, c • (φ 0 u).2) ∈ puncturedCotangent 𝓘(ℝ, Space) :=
      covector_mem_puncturedCotangent
        (smul_ne_zero hc.ne' (norm_ne_zero_iff.1 (by rw [h1]; exact one_ne_zero)))
    have ht : Real.smoothTransition t ∈ Icc (0 : ℝ) 1 :=
      ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩
    rw [composeFragments_changeTime hχ l hne, hl _ ht _ hne ⟨u, rfl⟩, hΦφ _ ht u c hc]

/-! ### The slice at the time zero -/

/-- The inclusion of a space in its product with the point. -/
abbrev pointInclusion : TopCat.of Space ⟶ TopCat.of (Space × PointSpace) :=
  TopCat.ofHom ⟨fun x => (x, 0), by fun_prop⟩

/-- The inclusion in the product with the point is a diffeomorphism. -/
theorem isSmoothOpenEmbedding_pointInclusion :
    IsSmoothOpenEmbedding 𝓘(ℝ, Space) (𝓘(ℝ, Space).prod 𝓘(ℝ, PointSpace)) pointInclusion :=
  .of_inverse (h := Prod.fst) (contMDiff_id.prodMk contMDiff_const) contMDiff_fst (fun _ => rfl)
    fun _ => Prod.ext rfl (Subsingleton.elim _ _)

/-- The covectors of the product with the point are those of the space. -/
theorem restrictCovectors_pointInclusion (A : Set (Manifold.CotangentBundle 𝓘(ℝ, Space) Space)) :
    restrictCovectors 𝓘(ℝ, Space) (𝓘(ℝ, Space).prod 𝓘(ℝ, PointSpace)) pointInclusion
      {q | basePart q ∈ A} = A := by
  have hd : ∀ x, (mfderiv 𝓘(ℝ, Space) (𝓘(ℝ, Space).prod 𝓘(ℝ, PointSpace)) pointInclusion x :
      Space →L[ℝ] Space × PointSpace) = .inl ℝ Space PointSpace := fun x =>
    mfderiv_prod_left
  ext p
  constructor
  · rintro ⟨q, hq, h₁, h₂⟩
    have : p = basePart q := cotangent_ext (congrArg Prod.fst h₁).symm (h₂.trans (by rw [hd]; rfl))
    rwa [this]
  · intro hp
    let q : Manifold.CotangentBundle (𝓘(ℝ, Space).prod 𝓘(ℝ, PointSpace)) (Space × PointSpace) :=
      ⟨(p.proj, 0), (p.2 : Space →L[ℝ] ℝ).coprod (0 : PointSpace →L[ℝ] ℝ)⟩
    have hq : basePart q = p := cotangent_ext rfl (ContinuousLinearMap.coprod_comp_inl _ _)
    refine ⟨q, (congrArg (· ∈ A) hq).mpr hp, rfl, ?_⟩
    exact ((congrArg _ (hd p.proj)).trans (ContinuousLinearMap.coprod_comp_inl _ _)).symm

section Slice

variable (k : Type) [Field k]
  [∀ X : TopCat.{0}, HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{0} k) X)]
  [HasDerivedCategory.{w'} (ModuleCat.{0} k)]

/-- **The slice at the time zero** of the sheaves along a composition of fragments. -/
theorem isEquivalenceOn_timeSlice_zero {A : Set (Manifold.CotangentBundle 𝓘(ℝ, Space) Space)}
    (hA : A ⊆ puncturedCotangent 𝓘(ℝ, Space)) (l : List (ChartFragment ℝ Space Space))
    (h0 : ∀ f ∈ l, ∀ x w, f.profile (0, x, w) = 0) :
    (derivedPullback k (timeSlice 0)).IsEquivalenceOn
      (microClass (𝓘(ℝ, Space).prod (𝓘(ℝ, PointSpace).prod 𝓘(ℝ, ℝ)))
        (familyLift (composeFragments l) {q | basePart q ∈ A}))
      (microClass 𝓘(ℝ, Space) A) := by
  have h₁ := isEquivalenceOn_composeFragments k (E₀ := Space) (P₀ := PointSpace)
    (fun a ha ha0 σ B hB => Transform.isEquivalenceOn_timeGraph_fragment (R := k) (E := Space)
      (P := PointSpace × ℝ) ha ha0 σ hB)
    (fun U σ _ B => isEquivalenceOn_timeGraph_snd k σ B) (LinearIsometryEquiv.refl ℝ Space)
    (Diffeomorph.refl 𝓘(ℝ, PointSpace) PointSpace ∞)
    (C := {q | basePart q ∈ A}) (fun q hq => hA hq) (isEquivalenceOn_timeGraph_snd k 0 _) l h0
  have h₂ := isSmoothOpenEmbedding_pointInclusion.isEquivalenceOn (k := k)
    (fun z => ⟨z.1, Prod.ext rfl (Subsingleton.elim _ _)⟩) {q | basePart q ∈ A}
  rw [restrictCovectors_pointInclusion] at h₂
  exact (h₁.comp h₂).congr (derivedPullbackCompIso _ _)

end Slice

/-! ### The isotopy run backwards -/

/-- The reflection of space-time that exchanges the times zero and one. -/
abbrev reflectTime : TopCat.of (Space × (PointSpace × ℝ)) ⟶ TopCat.of (Space × (PointSpace × ℝ)) :=
  TopCat.ofHom ⟨fun z => (z.1, z.2.1, 1 - z.2.2), by fun_prop⟩

/-- The reflection is an involution. -/
theorem reflectTime_reflectTime (z : Space × (PointSpace × ℝ)) :
    reflectTime (reflectTime z) = z := by
  simp

/-- The reflection is a diffeomorphism. -/
theorem isSmoothOpenEmbedding_reflectTime :
    IsSmoothOpenEmbedding (𝓘(ℝ, Space).prod (𝓘(ℝ, PointSpace).prod 𝓘(ℝ, ℝ)))
      (𝓘(ℝ, Space).prod (𝓘(ℝ, PointSpace).prod 𝓘(ℝ, ℝ))) reflectTime :=
  have h : ContMDiff (𝓘(ℝ, Space).prod (𝓘(ℝ, PointSpace).prod 𝓘(ℝ, ℝ)))
      (𝓘(ℝ, Space).prod (𝓘(ℝ, PointSpace).prod 𝓘(ℝ, ℝ))) 1 reflectTime :=
    contMDiff_fst.prodMk ((contMDiff_fst.comp contMDiff_snd).prodMk
      ((contDiff_const.sub contDiff_id).contMDiff.comp (contMDiff_snd.comp contMDiff_snd)))
  .of_inverse h h reflectTime_reflectTime reflectTime_reflectTime

/-- The differential of the reflection. -/
theorem mfderiv_reflectTime_apply (z : Space × (PointSpace × ℝ)) (v : Space × (PointSpace × ℝ)) :
    (mfderiv (𝓘(ℝ, Space).prod (𝓘(ℝ, PointSpace).prod 𝓘(ℝ, ℝ)))
      (𝓘(ℝ, Space).prod (𝓘(ℝ, PointSpace).prod 𝓘(ℝ, ℝ))) reflectTime z :
        Space × (PointSpace × ℝ) →L[ℝ] Space × (PointSpace × ℝ)) v = (v.1, v.2.1, -v.2.2) := by
  have h₂ : HasMFDerivAt (𝓘(ℝ, Space).prod (𝓘(ℝ, PointSpace).prod 𝓘(ℝ, ℝ))) 𝓘(ℝ, PointSpace)
      (fun z : Space × (PointSpace × ℝ) => z.2.1) z _ :=
    (hasMFDerivAt_fst z.2).comp z (hasMFDerivAt_snd z)
  have h₃ : HasMFDerivAt (𝓘(ℝ, Space).prod (𝓘(ℝ, PointSpace).prod 𝓘(ℝ, ℝ))) 𝓘(ℝ, ℝ)
      (fun z : Space × (PointSpace × ℝ) => 1 - z.2.2) z _ :=
    ((hasFDerivAt_id z.2.2).const_sub 1).hasMFDerivAt.comp z
      ((hasMFDerivAt_snd z.2).comp z (hasMFDerivAt_snd z))
  erw [((hasMFDerivAt_fst z).prodMk (h₂.prodMk h₃)).mfderiv]
  rfl

/-- The covectors of space-time that a family of transformations makes of a family of covectors. -/
theorem mem_familyLift_range_iff {J : Type*}
    {A : ℝ × Manifold.CotangentBundle 𝓘(ℝ, Space) Space →
      Manifold.CotangentBundle 𝓘(ℝ, Space) Space}
    {b : J → Manifold.CotangentBundle 𝓘(ℝ, Space) Space}
    {Q : Manifold.CotangentBundle (𝓘(ℝ, Space).prod (𝓘(ℝ, PointSpace).prod 𝓘(ℝ, ℝ)))
      (Space × (PointSpace × ℝ))} :
    Q ∈ familyLift A {q : Manifold.CotangentBundle (𝓘(ℝ, Space).prod 𝓘(ℝ, PointSpace))
      (Space × PointSpace) | basePart q ∈ range b} ↔ ∃ j t, Q.proj = ((A (t, b j)).proj, 0, t) ∧
        ∀ v : Space × (PointSpace × ℝ), (Q.2 : Space × (PointSpace × ℝ) →L[ℝ] ℝ) v =
          MicrolocalSheaf.covector (A (t, b j)) v.1 + timeCovariable A (t, b j) * v.2.2 := by
  have key : ∀ (α : Space →L[ℝ] ℝ) (c : ℝ) (v : Space × (PointSpace × ℝ)), (α.coprod
      ((0 : PointSpace →L[ℝ] ℝ).coprod (c • ContinuousLinearMap.id ℝ ℝ))) v = α v.1 + c * v.2.2 :=
    fun α c v => by simp
  constructor
  · rintro ⟨q, ⟨j, hj⟩, t, h₁, h₂⟩
    rw [← hj] at h₁ h₂
    rw [Subsingleton.elim (parameterPart q) 0] at h₂
    exact ⟨j, t, h₁.trans (by rw [Subsingleton.elim q.proj.2 0]), fun v =>
      (DFunLike.congr_fun h₂ v).trans (key _ _ v)⟩
  · rintro ⟨j, t, h₁, h₂⟩
    let q : Manifold.CotangentBundle (𝓘(ℝ, Space).prod 𝓘(ℝ, PointSpace)) (Space × PointSpace) :=
      ⟨((b j).proj, 0), (MicrolocalSheaf.covector (b j)).coprod (0 : PointSpace →L[ℝ] ℝ)⟩
    have hq : basePart q = b j := cotangent_ext rfl (ContinuousLinearMap.coprod_comp_inl _ _)
    refine ⟨q, ⟨j, hq.symm⟩, t, ?_, ContinuousLinearMap.ext fun v => ?_⟩
    · rw [hq]
      exact h₁
    · rw [hq, Subsingleton.elim (parameterPart q) 0]
      exact (h₂ v).trans (key _ _ v).symm

/-- **The isotopy run backwards.**  The reflection carries the covectors of space-time of a family
to those of the family run backwards: the time covariable changes its sign. -/
theorem restrictCovectors_reflectTime {J : Type*}
    {A A' : ℝ × Manifold.CotangentBundle 𝓘(ℝ, Space) Space →
      Manifold.CotangentBundle 𝓘(ℝ, Space) Space}
    {b b' : J → Manifold.CotangentBundle 𝓘(ℝ, Space) Space}
    (h : ∀ t j, A' (t, b' j) = A (1 - t, b j)) :
    restrictCovectors (𝓘(ℝ, Space).prod (𝓘(ℝ, PointSpace).prod 𝓘(ℝ, ℝ)))
      (𝓘(ℝ, Space).prod (𝓘(ℝ, PointSpace).prod 𝓘(ℝ, ℝ))) reflectTime
        (familyLift A {q : Manifold.CotangentBundle (𝓘(ℝ, Space).prod 𝓘(ℝ, PointSpace))
          (Space × PointSpace) | basePart q ∈ range b}) =
      familyLift A' {q : Manifold.CotangentBundle (𝓘(ℝ, Space).prod 𝓘(ℝ, PointSpace))
        (Space × PointSpace) | basePart q ∈ range b'} := by
  have hγ : ∀ (γ : ℝ → Space) (t : ℝ),
      fderiv ℝ (fun s => γ (1 - s)) t 1 = -fderiv ℝ γ (1 - t) 1 := fun γ t => by
    rw [fderiv_apply_one_eq_deriv, fderiv_apply_one_eq_deriv, deriv_comp_const_sub]
  have ht : ∀ t j, timeCovariable A' (t, b' j) = -timeCovariable A (1 - t, b j) := fun t j => by
    have h₁ : timeCovariable A' (t, b' j) = -MicrolocalSheaf.covector (A (1 - t, b j))
        (fderiv ℝ (fun s => (A (1 - s, b j)).proj) t 1) := by
      simp only [timeCovariable, h, mfderiv_eq_fderiv]
      rfl
    rw [h₁, hγ fun s => (A (s, b j)).proj, map_neg]
    simp only [timeCovariable, mfderiv_eq_fderiv]
    rfl
  ext Q
  rw [mem_familyLift_range_iff]
  constructor
  · rintro ⟨Q', hQ', h₁, h₂⟩
    obtain ⟨j, t, h₃, h₄⟩ := mem_familyLift_range_iff.1 hQ'
    refine ⟨j, 1 - t, ?_, fun v => ?_⟩
    · rw [h, sub_sub_cancel]
      exact (reflectTime_reflectTime Q.proj).symm.trans (congrArg reflectTime (h₁.symm.trans h₃))
    · rw [ht, h, sub_sub_cancel]
      refine (DFunLike.congr_fun h₂ v).trans ((congrArg (Q'.2 : Space × (PointSpace × ℝ) →L[ℝ] ℝ)
        (mfderiv_reflectTime_apply Q.proj v)).trans ((h₄ _).trans ?_))
      simp
  · rintro ⟨j, t, h₁, h₂⟩
    let α : Space × (PointSpace × ℝ) →L[ℝ] ℝ :=
      (MicrolocalSheaf.covector (A (1 - t, b j))).comp (.fst ℝ Space (PointSpace × ℝ)) +
        timeCovariable A (1 - t, b j) • (ContinuousLinearMap.snd ℝ PointSpace ℝ).comp
          (.snd ℝ Space (PointSpace × ℝ))
    refine ⟨⟨((A (1 - t, b j)).proj, 0, 1 - t), α⟩,
      mem_familyLift_range_iff.2 ⟨j, 1 - t, rfl, fun v => rfl⟩, ?_,
      ContinuousLinearMap.ext fun v => ?_⟩
    · rw [h₁, h]
      rfl
    · refine (h₂ v).trans (Eq.trans ?_ (congrArg α (mfderiv_reflectTime_apply Q.proj v)).symm)
      rw [ht, h]
      simp [α]

/-! ### Both ends -/

/-- **A Legendrian isotopy of conormal tori compares classes of sheaves.**  For a set of covectors
of space-time whose base points stay in a ball, restriction to the time zero and to the time one
are equivalences onto the sheaves with micro-support in the conormals of the two knots. -/
theorem exists_isEquivalenceOn_timeSlice (k : Type) [Field k]
    [∀ X : TopCat.{0}, HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{0} k) X)]
    [HasDerivedCategory.{w'} (ModuleCat.{0} k)] {K K' : SpaceKnot}
    (h : LegendrianIsotopic (unitConormal K) (unitConormal K')) :
    ∃ (Λ : Set (Manifold.CotangentBundle (𝓘(ℝ, Space).prod (𝓘(ℝ, PointSpace).prod 𝓘(ℝ, ℝ)))
        (Space × (PointSpace × ℝ)))) (r : ℝ), (∀ q ∈ Λ, ‖q.proj.1‖ ≤ r) ∧
      (derivedPullback k (timeSlice 0)).IsEquivalenceOn
        (microClass (𝓘(ℝ, Space).prod (𝓘(ℝ, PointSpace).prod 𝓘(ℝ, ℝ))) Λ)
        (microClass 𝓘(ℝ, Space) (conormalCovectors K)) ∧
      (derivedPullback k (timeSlice 1)).IsEquivalenceOn
        (microClass (𝓘(ℝ, Space).prod (𝓘(ℝ, PointSpace).prod 𝓘(ℝ, ℝ))) Λ)
        (microClass 𝓘(ℝ, Space) (conormalCovectors K')) := by
  obtain ⟨φ, hφ, hL, h0, h1⟩ := h
  have hφ' : ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡 1).prod (𝓡 1))) 𝓘(ℝ, Phase) ∞
      (Function.uncurry fun t => φ (1 - t)) :=
    hφ.comp (((contDiff_const.sub contDiff_id).contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)
  obtain ⟨l, hl0, hl⟩ := exists_composeFragments_cone hφ hL
  obtain ⟨l', hl0', hl'⟩ := exists_composeFragments_cone hφ' fun t => hL (1 - t)
  have hχ : ∀ t, Real.smoothTransition (1 - t) = 1 - Real.smoothTransition t := fun t => by
    simp only [Real.smoothTransition, sub_sub_cancel]
    rw [add_comm (expNegInvGlue (1 - t)), eq_sub_iff_add_eq, ← add_div, add_comm,
      div_self (Real.smoothTransition.pos_denom t).ne']
  let b : (Circle × Circle) × Ioi (0 : ℝ) → Manifold.CotangentBundle 𝓘(ℝ, Space) Space :=
    fun j => covector ((φ 0 j.1).1, (j.2 : ℝ) • (φ 0 j.1).2)
  let b' : (Circle × Circle) × Ioi (0 : ℝ) → Manifold.CotangentBundle 𝓘(ℝ, Space) Space :=
    fun j => covector ((φ 1 j.1).1, (j.2 : ℝ) • (φ 1 j.1).2)
  have hb : range b = conormalCovectors K := range_covector_smul h0
  have hb' : range b' = conormalCovectors K' := range_covector_smul h1
  have hrefl := restrictCovectors_reflectTime (A := composeFragments l) (A' := composeFragments l')
    (b := b) (b' := b') fun t j => by
      have h₁ := hl' t j.1 j.2 j.2.2
      have h₂ := hl (1 - t) j.1 j.2 j.2.2
      simp only [sub_zero] at h₁
      rw [hχ] at h₂
      exact h₁.trans h₂.symm
  obtain ⟨r, hr⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
    (isCompact_univ (X := Circle × Circle)) |>.exists_bound_of_continuousOn
      (f := fun p => (φ p.1 p.2).1) (continuous_fst.comp hφ.continuous).continuousOn
  refine ⟨familyLift (composeFragments l) {q | basePart q ∈ range b}, r, fun q hq => ?_, ?_, ?_⟩
  · obtain ⟨j, t, hq, -⟩ := mem_familyLift_range_iff.1 hq
    rw [hq, hl t j.1 j.2 j.2.2]
    exact hr (Real.smoothTransition t, j.1)
      ⟨⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩, trivial⟩
  · rw [← hb]
    exact isEquivalenceOn_timeSlice_zero k (hb ▸ fun q hq => hq.1) l hl0
  · rw [← hb']
    have h₁ := isSmoothOpenEmbedding_reflectTime.isEquivalenceOn (k := k)
      (fun z => ⟨_, reflectTime_reflectTime z⟩)
      (familyLift (composeFragments l) {q | basePart q ∈ range b})
    rw [hrefl] at h₁
    have h₂ := isEquivalenceOn_timeSlice_zero k (hb' ▸ fun q hq => hq.1 :
      range b' ⊆ puncturedCotangent 𝓘(ℝ, Space)) l' hl0'
    have e : timeSlice 0 ≫ reflectTime = timeSlice 1 := by
      ext x : 1
      exact Prod.ext rfl (Prod.ext rfl (sub_zero 1))
    rw [← e]
    exact (h₁.comp h₂).congr (derivedPullbackCompIso _ _)

end KnotContact

end
