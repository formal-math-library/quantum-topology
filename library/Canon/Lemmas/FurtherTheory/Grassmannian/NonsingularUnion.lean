/-
Points, products and disjoint unions of nonsingular varieties.
-/
import Canon.AlgebraicGeometry.Grassmannian.WeightFiltration
import Canon.Lemmas.Grassmannian.NonsingularPair

/-!
# Points, products and disjoint unions of nonsingular varieties

## Main results

* `FurtherTheory.isNonsingularPair_singleton`: a point is nonsingular.
* `FurtherTheory.isNonsingularPair_union`: the union of two disjoint closed nonsingular varieties is
  nonsingular.
* `FurtherTheory.isNonsingularPair_prod`: a product of nonsingular varieties is nonsingular.
-/

open Module MvPolynomial Module.Grassmannian Set Topology

namespace FurtherTheory

variable {n a b : ℕ}

/-- The rows with independent linear forms are the coframes of the points of the Grassmannian. -/
theorem exists_isCoframe_rowForm {c : ℕ} {f : Fin c → Fin n → ℂ}
    (hf : LinearIndependent ℂ (rowForm f)) :
    ∃ W : Grassmannian ℂ (Fin n → ℂ) c, W.IsCoframe (rowForm f) := by
  rw [rowForm_eq_rowForms] at hf ⊢
  exact exists_isCoframe_rowForms hf

/-- The forms of the rows depend linearly on them, and injectively. -/
theorem linearIndependent_rowForm_iff {c : ℕ} {f : Fin c → Fin n → ℂ} :
    LinearIndependent ℂ (rowForm f) ↔ LinearIndependent ℂ f := by
  have h : rowForm f = fun i => (Pi.basisFun ℂ (Fin n)).constr ℂ (f i) := rowForm_eq_rowForms f
  rw [h]
  exact LinearMap.linearIndependent_iff _ (LinearMap.ker_eq_bot.2 (LinearEquiv.injective _))

/-- The pairs of independent families of rows form an open set. -/
theorem isOpen_independentRows : IsOpen {A : Fin a ⊕ Fin b → Fin n → ℂ |
    LinearIndependent ℂ (rowForm (A ∘ Sum.inl)) ∧ LinearIndependent ℂ (rowForm (A ∘ Sum.inr))} := by
  simp only [linearIndependent_rowForm_iff]
  have hl : Continuous fun (B : Fin a ⊕ Fin b → Fin n → ℂ) => B ∘ (Sum.inl : Fin a → _) :=
    continuous_pi fun i => continuous_apply (Sum.inl i)
  have hr : Continuous fun (B : Fin a ⊕ Fin b → Fin n → ℂ) => B ∘ (Sum.inr : Fin b → _) :=
    continuous_pi fun i => continuous_apply (Sum.inr i)
  exact (isOpen_setOfPred_linearIndependent.preimage hl).inter
    (isOpen_setOfPred_linearIndependent.preimage hr)

/-- The coframes of a closed variety stay away from those of a point outside of it. -/
theorem exists_isOpen_disjoint_coframeSpace
    {S : Set (Grassmannian ℂ (Fin n → ℂ) a × Grassmannian ℂ (Fin n → ℂ) b)}
    (hS : IsZariskiClosedPair S) {W : Grassmannian ℂ (Fin n → ℂ) a × Grassmannian ℂ (Fin n → ℂ) b}
    (hW : W ∉ S) {A : Fin a ⊕ Fin b → Fin n → ℂ} (h₁ : W.1.IsCoframe (rowForm (A ∘ Sum.inl)))
    (h₂ : W.2.IsCoframe (rowForm (A ∘ Sum.inr))) :
    ∃ O, IsOpen O ∧ A ∈ O ∧ ∀ B ∈ O, B ∉ coframeSpace S := by
  obtain ⟨P, hP⟩ := hS
  rw [hP W _ _ h₁ h₂] at hW
  push Not at hW
  obtain ⟨p, hp, hpA⟩ := hW
  refine ⟨_, isOpen_ne_fun (differentiable_pairCoord_eval p).continuous continuous_const, hpA, ?_⟩
  rintro B hB ⟨W', hW', h₁', h₂'⟩
  exact hB ((hP W' _ _ h₁' h₂').1 hW' p hp)

/-- A variety is nonsingular when it agrees with a nonsingular one outside of a closed set around
each of its points. -/
theorem isNonsingularPair_of_locally
    {S : Set (Grassmannian ℂ (Fin n → ℂ) a × Grassmannian ℂ (Fin n → ℂ) b)}
    (h : ∀ W ∈ S, ∃ S' T, IsNonsingularPair S' ∧ IsZariskiClosedPair T ∧ W ∉ T ∧
      S' \ T = S \ T) : IsNonsingularPair S := by
  rintro A ⟨W, hW, h₁, h₂⟩
  obtain ⟨S', T, hS', hT, hWT, hST⟩ := h W hW
  have hST' : ∀ {W'}, W' ∉ T → (W' ∈ S' ↔ W' ∈ S) := fun hW' =>
    ⟨fun h => (hST.subset ⟨h, hW'⟩).1, fun h => (hST.symm.subset ⟨h, hW'⟩).1⟩
  obtain ⟨U, r, g, hU, hAU, hg, hsurj, hSU⟩ := hS' A ⟨W, (hST' hWT).2 hW, h₁, h₂⟩
  obtain ⟨O, hO, hAO, hOT⟩ := exists_isOpen_disjoint_coframeSpace hT hWT h₁ h₂
  have hOS : ∀ B ∈ O, B ∈ coframeSpace S' ↔ B ∈ coframeSpace S := fun B hB =>
    exists_congr fun W' => and_congr_left fun h' => hST' fun hT' => hOT B hB ⟨W', hT', h'⟩
  refine ⟨U ∩ O, r, g, hU.inter hO, ⟨hAU, hAO⟩, hg.mono inter_subset_left,
    fun B hB => hsurj B hB.1, ?_⟩
  ext B
  constructor
  · rintro ⟨hB, hBU, hBO⟩
    exact ⟨⟨hBU, hBO⟩, ((Set.ext_iff.1 hSU B).1 ⟨(hOS B hBO).2 hB, hBU⟩).2⟩
  · rintro ⟨⟨hBU, hBO⟩, hB⟩
    exact ⟨(hOS B hBO).1 ((Set.ext_iff.1 hSU B).2 ⟨hBU, hB⟩).1, hBU, hBO⟩

/-- The part of a nonsingular variety outside of a closed set is nonsingular. -/
theorem isNonsingularPair_sdiff
    {S T : Set (Grassmannian ℂ (Fin n → ℂ) a × Grassmannian ℂ (Fin n → ℂ) b)}
    (hS : IsNonsingularPair S) (hT : IsZariskiClosedPair T) : IsNonsingularPair (S \ T) :=
  isNonsingularPair_of_locally fun _ hW => ⟨S, T, hS, hT, hW.2, by rw [sdiff_sdiff, union_self]⟩

/-- The union of two disjoint closed nonsingular varieties is nonsingular. -/
theorem isNonsingularPair_union
    {S T : Set (Grassmannian ℂ (Fin n → ℂ) a × Grassmannian ℂ (Fin n → ℂ) b)}
    (hS : IsNonsingularPair S) (hT : IsNonsingularPair T) (hS' : IsZariskiClosedPair S)
    (hT' : IsZariskiClosedPair T) (h : Disjoint S T) : IsNonsingularPair (S ∪ T) := by
  refine isNonsingularPair_of_locally fun W hW => hW.elim (fun hW => ?_) fun hW => ?_
  · exact ⟨S, T, hS, hT', h.notMem_of_mem_left hW, union_sdiff_right.symm⟩
  · exact ⟨T, S, hT, hS', h.notMem_of_mem_right hW, union_sdiff_left.symm⟩

/-- The equations of a nonsingular variety may have values in any finite-dimensional space. -/
theorem isNonsingularPair_of_equations
    {S : Set (Grassmannian ℂ (Fin n → ℂ) a × Grassmannian ℂ (Fin n → ℂ) b)}
    (h : ∀ A ∈ coframeSpace S, ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℂ E)
      (_ : FiniteDimensional ℂ E) (U : Set (Fin a ⊕ Fin b → Fin n → ℂ))
      (g : (Fin a ⊕ Fin b → Fin n → ℂ) → E), IsOpen U ∧ A ∈ U ∧ ContDiffOn ℂ 1 g U ∧
        (∀ B ∈ U, Function.Surjective (fderiv ℂ g B)) ∧
          coframeSpace S ∩ U = {B ∈ U | g B = 0}) : IsNonsingularPair S := by
  intro A hA
  obtain ⟨E, _, _, _, U, g, hU, hAU, hg, hsurj, hSU⟩ := h A hA
  let e : E ≃L[ℂ] (Fin (finrank ℂ E) → ℂ) :=
    (finBasis ℂ E).equivFun.toContinuousLinearEquiv
  refine ⟨U, finrank ℂ E, e ∘ g, hU, hAU, e.contDiff.comp_contDiffOn hg, fun B hB => ?_, ?_⟩
  · rw [e.comp_fderiv]
    exact e.surjective.comp (hsurj B hB)
  · rw [hSU]
    ext B
    simp

/-- The first factor of a pair of families of rows. -/
noncomputable def fstRows : (Fin a ⊕ Fin b → Fin n → ℂ) →L[ℂ] (Fin a ⊕ Fin 0 → Fin n → ℂ) :=
  ContinuousLinearMap.pi (Sum.elim (fun i => ContinuousLinearMap.proj (Sum.inl i))
    fun i => i.elim0)

/-- The second factor of a pair of families of rows. -/
noncomputable def sndRows : (Fin a ⊕ Fin b → Fin n → ℂ) →L[ℂ] (Fin b ⊕ Fin 0 → Fin n → ℂ) :=
  ContinuousLinearMap.pi (Sum.elim (fun i => ContinuousLinearMap.proj (Sum.inr i))
    fun i => i.elim0)

theorem mem_coframeSpace_prod_univ_iff {S : Set (Grassmannian ℂ (Fin n → ℂ) a)}
    {A : Fin a ⊕ Fin 0 → Fin n → ℂ} :
    A ∈ coframeSpace (S ×ˢ (univ : Set (Grassmannian ℂ (Fin n → ℂ) 0))) ↔
      ∃ W ∈ S, W.IsCoframe (rowForm (A ∘ Sum.inl)) := by
  constructor
  · rintro ⟨W, hW, h, -⟩
    exact ⟨W.1, hW.1, h⟩
  · rintro ⟨W, hW, h⟩
    obtain ⟨W', hW'⟩ := exists_isCoframe_rowForm (f := A ∘ Sum.inr) linearIndependent_empty_type
    exact ⟨(W, W'), ⟨hW, trivial⟩, h, hW'⟩

theorem mem_coframeSpace_prod_iff {S : Set (Grassmannian ℂ (Fin n → ℂ) a)}
    {T : Set (Grassmannian ℂ (Fin n → ℂ) b)} {A : Fin a ⊕ Fin b → Fin n → ℂ} :
    A ∈ coframeSpace (S ×ˢ T) ↔
      fstRows A ∈ coframeSpace (S ×ˢ (univ : Set (Grassmannian ℂ (Fin n → ℂ) 0))) ∧
        sndRows A ∈ coframeSpace (T ×ˢ (univ : Set (Grassmannian ℂ (Fin n → ℂ) 0))) := by
  rw [mem_coframeSpace_prod_univ_iff, mem_coframeSpace_prod_univ_iff]
  constructor
  · rintro ⟨W, hW, h₁, h₂⟩
    exact ⟨⟨W.1, hW.1, h₁⟩, W.2, hW.2, h₂⟩
  · rintro ⟨⟨W, hW, h₁⟩, W', hW', h₂⟩
    exact ⟨(W, W'), ⟨hW, hW'⟩, h₁, h₂⟩

/-- A product of nonsingular varieties is nonsingular. -/
theorem isNonsingularPair_prod {S : Set (Grassmannian ℂ (Fin n → ℂ) a)}
    {T : Set (Grassmannian ℂ (Fin n → ℂ) b)}
    (hS : IsNonsingularPair (S ×ˢ (univ : Set (Grassmannian ℂ (Fin n → ℂ) 0))))
    (hT : IsNonsingularPair (T ×ˢ (univ : Set (Grassmannian ℂ (Fin n → ℂ) 0)))) :
    IsNonsingularPair (S ×ˢ T) := by
  refine isNonsingularPair_of_equations fun A hA => ?_
  rw [mem_coframeSpace_prod_iff] at hA
  obtain ⟨U, r, g, hU, hAU, hg, hsurj, hSU⟩ := hS _ hA.1
  obtain ⟨U', r', g', hU', hAU', hg', hsurj', hSU'⟩ := hT _ hA.2
  refine ⟨(Fin r → ℂ) × (Fin r' → ℂ), inferInstance, inferInstance, inferInstance,
    fstRows ⁻¹' U ∩ sndRows ⁻¹' U', fun B => (g (fstRows B), g' (sndRows B)),
    (hU.preimage fstRows.continuous).inter (hU'.preimage sndRows.continuous), ⟨hAU, hAU'⟩,
    (hg.comp fstRows.contDiff.contDiffOn fun B hB => hB.1).prodMk
      (hg'.comp sndRows.contDiff.contDiffOn fun B hB => hB.2), ?_, ?_⟩
  · rintro B ⟨hB, hB'⟩
    have h1 : HasFDerivAt (fun B => g (fstRows B)) ((fderiv ℂ g (fstRows B)).comp fstRows) B :=
      (((hg.contDiffAt (hU.mem_nhds hB)).differentiableAt one_ne_zero).hasFDerivAt).comp B
        fstRows.hasFDerivAt
    have h2 : HasFDerivAt (fun B => g' (sndRows B)) ((fderiv ℂ g' (sndRows B)).comp sndRows) B :=
      (((hg'.contDiffAt (hU'.mem_nhds hB')).differentiableAt one_ne_zero).hasFDerivAt).comp B
        sndRows.hasFDerivAt
    rw [(h1.prodMk h2).fderiv]
    rintro ⟨x, x'⟩
    obtain ⟨v, rfl⟩ := hsurj _ hB x
    obtain ⟨v', rfl⟩ := hsurj' _ hB' x'
    refine ⟨Sum.elim (v ∘ Sum.inl) (v' ∘ Sum.inl), Prod.ext ?_ ?_⟩
    · refine congrArg (fderiv ℂ g (fstRows B)) (funext fun i => ?_)
      rcases i with i | i
      · rfl
      · exact i.elim0
    · refine congrArg (fderiv ℂ g' (sndRows B)) (funext fun i => ?_)
      rcases i with i | i
      · rfl
      · exact i.elim0
  · ext B
    rw [mem_inter_iff, mem_coframeSpace_prod_iff]
    constructor
    · rintro ⟨⟨h, h'⟩, hB⟩
      exact ⟨hB, Prod.ext ((Set.ext_iff.1 hSU _).1 ⟨h, hB.1⟩).2
        ((Set.ext_iff.1 hSU' _).1 ⟨h', hB.2⟩).2⟩
    · rintro ⟨hB, h⟩
      exact ⟨⟨((Set.ext_iff.1 hSU _).2 ⟨hB.1, congrArg Prod.fst h⟩).1,
        ((Set.ext_iff.1 hSU' _).2 ⟨hB.2, congrArg Prod.snd h⟩).1⟩, hB⟩

/-- Independent forms are a coframe of a point as soon as they vanish on it. -/
theorem isCoframe_rowForm_iff {c : ℕ} {f : Fin c → Fin n → ℂ} (hf : LinearIndependent ℂ (rowForm f))
    {W : Grassmannian ℂ (Fin n → ℂ) c} :
    W.IsCoframe (rowForm f) ↔ ∀ i, (rowForm f i).comp W.toSubmodule.subtype = 0 := by
  refine ⟨fun h i => LinearMap.ext fun x => h.mem_iff.1 x.2 i, fun h => ?_⟩
  obtain ⟨W', hW'⟩ := exists_isCoframe_rowForm hf
  obtain ⟨v, hv⟩ := hW'.exists_pluckerCoord_ne_zero
  exact isCoframe_of_pluckerCoord_ne_zero (fun i x hx => LinearMap.congr_fun (h i) ⟨x, hx⟩) hv

/-- The restriction to a subspace of the forms of some rows. -/
noncomputable def restrictForms {c : ℕ} (W : Submodule ℂ (Fin n → ℂ)) :
    (Fin c → Fin n → ℂ) →ₗ[ℂ] Fin c → Dual ℂ W :=
  LinearMap.pi fun i => (W.dualRestrict ∘ₗ ((Pi.basisFun ℂ (Fin n)).constr ℂ).toLinearMap) ∘ₗ
    LinearMap.proj i

theorem restrictForms_apply {c : ℕ} (W : Submodule ℂ (Fin n → ℂ)) (f : Fin c → Fin n → ℂ)
    (i : Fin c) : restrictForms W f i = (rowForm f i).comp W.subtype := by
  rw [rowForm_eq_rowForms]
  rfl

theorem restrictForms_surjective {c : ℕ} (W : Submodule ℂ (Fin n → ℂ)) :
    Function.Surjective (restrictForms (c := c) W) := fun g => by
  choose f hf using fun i => (Subspace.dualRestrict_surjective.comp
    ((Pi.basisFun ℂ (Fin n)).constr ℂ).surjective) (g i)
  exact ⟨f, funext hf⟩

/-- A point is nonsingular. -/
theorem isNonsingularPair_singleton
    (W : Grassmannian ℂ (Fin n → ℂ) a × Grassmannian ℂ (Fin n → ℂ) b) :
    IsNonsingularPair {W} := by
  intro A hA
  let L : (Fin a ⊕ Fin b → Fin n → ℂ) →ₗ[ℂ]
      (Fin a → Dual ℂ W.1.toSubmodule) × (Fin b → Dual ℂ W.2.toSubmodule) :=
    ((restrictForms W.1.toSubmodule).prodMap (restrictForms W.2.toSubmodule)) ∘ₗ
      (LinearEquiv.sumArrowLequivProdArrow (Fin a) (Fin b) ℂ (Fin n → ℂ)).toLinearMap
  have hL : Function.Surjective L := ((restrictForms_surjective _).prodMap
    (restrictForms_surjective _)).comp (LinearEquiv.surjective _)
  let e := (finBasis ℂ
    ((Fin a → Dual ℂ W.1.toSubmodule) × (Fin b → Dual ℂ W.2.toSubmodule))).equivFun
  let g := (e.toLinearMap ∘ₗ L).toContinuousLinearMap
  refine ⟨_, _, g, isOpen_independentRows, ?_, g.contDiff.contDiffOn, fun B _ => ?_, ?_⟩
  · obtain ⟨W', -, h₁, h₂⟩ := hA
    exact ⟨h₁.linearIndependent, h₂.linearIndependent⟩
  · rw [g.fderiv]
    exact e.surjective.comp hL
  · ext B
    have hg : g B = 0 ↔ L B = 0 := e.map_eq_zero_iff
    have hB : L B = 0 ↔ (∀ i, (rowForm (B ∘ Sum.inl) i).comp W.1.toSubmodule.subtype = 0) ∧
        ∀ i, (rowForm (B ∘ Sum.inr) i).comp W.2.toSubmodule.subtype = 0 := by
      rw [Prod.ext_iff, funext_iff, funext_iff]
      exact and_congr (forall_congr' fun i => by rw [← restrictForms_apply]; rfl)
        (forall_congr' fun i => by rw [← restrictForms_apply]; rfl)
    change _ ∧ _ ↔ _ ∧ g B = 0
    rw [hg, hB]
    constructor
    · rintro ⟨⟨W', rfl, h₁, h₂⟩, hi⟩
      exact ⟨hi, (isCoframe_rowForm_iff hi.1).1 h₁, (isCoframe_rowForm_iff hi.2).1 h₂⟩
    · rintro ⟨hi, h₁, h₂⟩
      exact ⟨⟨W, rfl, (isCoframe_rowForm_iff hi.1).2 h₁, (isCoframe_rowForm_iff hi.2).2 h₂⟩, hi⟩

end FurtherTheory
