import Canon.Lemmas.DefectTQFT.AGS.ClassMonodromy
import Canon.Lemmas.DefectTQFT.AGS.ModuliConjugation
import Canon.Lemmas.FurtherTheory.AGS.MarkedRepresentation

/-!
# The projections of a surface with marked points

In a modular category the invariant elements of the graph algebra are the families of endomorphisms
of the objects `F^g ⊗ X₁ ⊗ ⋯ ⊗ X_m`, for simple `X₁, …, X_m`.  The quantum characters of the loops
around the marked points and of the one around the cilium are central.  The projection `χ^a` of the
loop around the `j`-th point is the identity where `X_j` is of the class `a` and `0` elsewhere, and
`χ⁰` of the loop around the cilium is the projection on the invariant part.  So the part cut out by
`χ⁰` and the projections at the labels `K` is the algebra of endomorphisms of the maps from the unit
object to `F^g ⊗ K₁ ⊗ ⋯ ⊗ K_m`.

## Main definitions

* `FurtherTheory.AGS.labelSpace F g K`: the object `F^g ⊗ K₁ ⊗ ⋯ ⊗ K_m`.
* `FurtherTheory.AGS.labelOperator k act K`: the operators of the invariant elements on it.

## Main results

* `FurtherTheory.AGS.IsMarkedAction.bijective_labelOperator`: the invariant elements are the
  families of operators.
* `FurtherTheory.AGS.IsMarkedAction.central_marked`,
  `FurtherTheory.AGS.IsMarkedAction.central_boundary`: the characters are central.
* `FurtherTheory.AGS.IsMarkedAction.labelOperator_markedProjection`,
  `FurtherTheory.AGS.IsMarkedAction.isCornerAlgebra_markedProjection`: the operators of the
  projection at the labels `K` and the part that it cuts out.
-/

universe w v u v'

open CategoryTheory Limits MonoidalCategory BraidedCategory MonObj TensorCat
open _root_.AGS

namespace FurtherTheory.AGS

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [∀ X : C, (tensorLeft X).IsLeftAdjoint] {θ κ : 𝟭 C ≅ 𝟭 C}
  {F : CoendAlgebra C} {g m : ℕ}
  {act : ∀ X : Fin m → C, (graphAlgebra F g m).X ⊗ markedSpace F g X ⟶ markedSpace F g X}

section Corner

variable [IsAlgClosed k] [IsFusion k C] [Fintype (TensorCat.SimpleClass C)]

omit [∀ X : C, (tensorLeft X).IsLeftAdjoint] in
/-- When the invariant elements of `A` act on `W` by all endomorphisms and `p` acts by the
projection on the invariant part, the part cut out by `p` is the algebra of endomorphisms of the
maps `𝟙 ⟶ W`. -/
theorem exists_isCornerMap {A W : C} [MonObj A] (h : IsModular k θ)
    {T : (𝟙_ C ⟶ A) →ₗ[k] (W ⟶ W)} (hT : Function.Surjective T)
    (hTm : ∀ x y, T (invariantMul x y) = T y ≫ T x) {p : 𝟙_ C ⟶ A}
    (hp : T p = loopProjection k θ W)
    (hker : ∀ x, T (invariantMul p x) = 0 → invariantMul p x = 0) {𝕍 : Type v'}
    [AddCommGroup 𝕍] [Module k 𝕍] (ψ : (𝟙_ C ⟶ W) ≃ₗ[k] 𝕍) :
    ∃ e : (𝟙_ C ⟶ A) →ₗ[k] Module.End k 𝕍, IsCornerMap k p e := by
  obtain ⟨hnat, -, -, hfix, n, r, q, hrq⟩ := exists_loopProjection h W
  let e : (𝟙_ C ⟶ A) →ₗ[k] Module.End k 𝕍 :=
    { toFun := fun x => ψ.conj (Linear.rightComp k (𝟙_ C) (T x))
      map_add' := fun x y => by
        rw [← map_add]
        congr 1
        ext f
        simp
      map_smul' := fun c x => by
        rw [RingHom.id_apply, ← map_smul]
        congr 1
        ext f
        simp }
  have he : ∀ x v, e x v = ψ (ψ.symm v ≫ T x) := fun x v => rfl
  refine ⟨e, fun L => ?_, fun x y => LinearMap.ext fun v => ?_, LinearMap.ext fun v => ?_,
    fun x => ⟨fun hx => hker x ?_, fun hx => LinearMap.ext fun v => ?_⟩⟩
  · let L' : (𝟙_ C ⟶ W) →ₗ[k] (𝟙_ C ⟶ W) := ψ.symm.conj L
    obtain ⟨x, hx⟩ := hT (∑ i, r i ≫ L' (q i))
    refine ⟨x, LinearMap.ext fun v => ?_⟩
    have hv : ∀ f : 𝟙_ C ⟶ W, f ≫ T x = L' f := fun f => by
      choose c hc using fun i => (exists_smul_id_eq (IsTensor.unit_end (k := k) (C := C))
        (f ≫ r i)).imp fun _ h => h.symm
      have hf : f = ∑ i, c i • q i := by
        conv_lhs => rw [← hfix f, hrq, Preadditive.comp_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Category.assoc, hc i, Linear.smul_comp, Category.id_comp]
      rw [hx, Preadditive.comp_sum]
      conv_rhs => rw [hf, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Category.assoc, hc i, Linear.smul_comp, Category.id_comp, map_smul]
    rw [he, hv]
    simp [L', LinearEquiv.conj_apply]
  · simp only [he, Module.End.mul_apply, hTm, LinearEquiv.symm_apply_apply, Category.assoc]
  · rw [he, hp, hfix]
    simp
  · rw [hTm, hp, hnat, hrq, Preadditive.sum_comp]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hq : ψ (q i ≫ T x) = 0 := by
      have h' := LinearMap.congr_fun hx (ψ (q i))
      rwa [he, LinearEquiv.symm_apply_apply, LinearMap.zero_apply] at h'
    rw [Category.assoc, (LinearEquiv.map_eq_zero_iff ψ).1 hq, comp_zero]
  · have h' := congrArg T hx
    rw [hTm, map_zero, hp, hnat] at h'
    rw [he, ← hfix (ψ.symm v), Category.assoc, h', comp_zero, map_zero, LinearMap.zero_apply]

end Corner

/-- The object `F^g ⊗ K₁ ⊗ ⋯ ⊗ K_m` for labels `K`. -/
noncomputable abbrev labelSpace (F : CoendAlgebra C) (g : ℕ) {m : ℕ}
    (K : Fin m → TensorCat.SimpleClass C) : C :=
  markedSpace F g fun j => (K j).out

variable (k act) in
/-- The operators of the invariant elements at the labels `K`. -/
noncomputable def labelOperator (K : Fin m → TensorCat.SimpleClass C) :
    (𝟙_ C ⟶ (graphAlgebra F g m).X) →ₗ[k] (labelSpace F g K ⟶ labelSpace F g K) :=
  IsLinearMap.mk' _ (isLinearMap_invariantOperator (act fun j => (K j).out))

namespace IsMarkedAction

variable (ha : IsMarkedAction k θ F g m act)

include ha

/-- **The invariant elements are the families of endomorphisms** of the objects
`F^g ⊗ X₁ ⊗ ⋯ ⊗ X_m`, for simple `X₁, …, X_m`. -/
theorem bijective_labelOperator : Function.Bijective fun x K => labelOperator k act K x :=
  (Equiv.piCongrRight fun K : Fin m → TensorCat.SimpleClass C =>
    (λ_ (labelSpace F g K)).homFromEquiv).bijective.comp (ha.faithful (𝟙_ C))

/-- A product acts by the composite. -/
theorem labelOperator_mul (K : Fin m → TensorCat.SimpleClass C) (x y) :
    labelOperator k act K (invariantMul x y) = labelOperator k act K y ≫ labelOperator k act K x :=
  invariantOperator_invariantMul _ (ha.mul_comp _) x y

/-- An element is central as soon as its operators commute with all endomorphisms. -/
theorem central_of_labelOperator {x : 𝟙_ C ⟶ (graphAlgebra F g m).X}
    (hx : ∀ K (T : labelSpace F g K ⟶ labelSpace F g K),
      T ≫ labelOperator k act K x = labelOperator k act K x ≫ T) (y) :
    invariantMul x y = invariantMul y x :=
  ha.bijective_labelOperator.1 <| funext fun K => by
    show labelOperator k act K _ = labelOperator k act K _
    rw [ha.labelOperator_mul, ha.labelOperator_mul, hx]

/-- **The characters of the loop around a marked point are central.** -/
theorem central_marked (j : Fin m) (a : TensorCat.SimpleClass C) (y) :
    invariantMul (quantumTrace θ (generator (graphPattern g m) F (Fin.natAdd (2 * g) j)) a.out) y =
      invariantMul y
        (quantumTrace θ (generator (graphPattern g m) F (Fin.natAdd (2 * g) j)) a.out) :=
  ha.central_of_labelOperator (fun K T => by
    rw [show labelOperator k act K _ = _ from ha.marked j K a, Linear.comp_smul, Linear.smul_comp,
      Category.comp_id, Category.id_comp]) y

/-- The characters of the loop around the cilium act by loops. -/
theorem labelOperator_boundary (hκ : κ ≪≫ κ = θ.symm) {M : Monodromy (graphAlgebra F g m).X}
    (hM : IsBoundaryMonodromy κ F g m M) (K : Fin m → TensorCat.SimpleClass C) (a : C) :
    labelOperator k act K (quantumCharacter κ M a) = loopAround θ a (labelSpace F g K) := by
  rw [quantumCharacter_eq_quantumTrace hκ]
  exact invariantOperator_quantumTrace θ _ _ a (ha.boundary hκ hM _ a)

/-- **The characters of the loop around the cilium are central.** -/
theorem central_boundary (hκ : κ ≪≫ κ = θ.symm) {M : Monodromy (graphAlgebra F g m).X}
    (hM : IsBoundaryMonodromy κ F g m M) (a : C) (y) :
    invariantMul (quantumCharacter κ M a) y = invariantMul y (quantumCharacter κ M a) :=
  ha.central_of_labelOperator (fun K T => by
    rw [ha.labelOperator_boundary hκ hM]
    exact @Pivotal.encircle_naturality C _ _ _ a (aᘁ : C) _ (twistedPairing θ a) _ _ T) y

variable [IsAlgClosed k] [IsFusion k C] [Fintype (TensorCat.SimpleClass C)]

/-- **The projection `χ^a` of the loop around the `j`-th marked point** is the identity where the
`j`-th label is `a` and `0` elsewhere. -/
theorem labelOperator_characterProjection [DecidableEq (TensorCat.SimpleClass C)]
    (h : IsModular k θ) (j : Fin m) (a : TensorCat.SimpleClass C)
    (K : Fin m → TensorCat.SimpleClass C) :
    labelOperator k act K (DefectTQFT.characterProjection k θ
        (generator (graphPattern g m) F (Fin.natAdd (2 * g) j)) a) =
      if a = K j then 𝟙 _ else 0 := by
  have hD : premodularDim k θ ≠ 0 := (h.isUnit_premodularDim k).ne_zero
  have hd := ribbonScalarDim_ne_zero k θ (K j).out
  have hm : ∀ b : TensorCat.SimpleClass C, labelOperator k act K (quantumTrace θ
      (generator (graphPattern g m) F (Fin.natAdd (2 * g) j)) b.out) = _ := ha.marked j K
  rw [DefectTQFT.characterProjection, finsum_eq_sum_of_fintype]
  simp only [map_smul, map_sum, hm, smul_smul, ← Finset.sum_smul, mul_div, ← Finset.sum_div,
    DefectTQFT.sum_sPairing_dual_mul_sMatrix h a (K j)]
  split_ifs with e
  · subst e
    convert one_smul k _
    field_simp
  · simp

omit [IsAlgClosed k] [IsFusion k C] in
/-- The projection `χ⁰` of the loop around the cilium is the projection on the invariant part. -/
theorem labelOperator_flatnessProjection (hκ : κ ≪≫ κ = θ.symm)
    {M : Monodromy (graphAlgebra F g m).X} (hM : IsBoundaryMonodromy κ F g m M)
    (K : Fin m → TensorCat.SimpleClass C) :
    labelOperator k act K (flatnessProjection k κ M) = loopProjection k θ (labelSpace F g K) := by
  rw [flatnessProjection_eq_traceProjection k hκ]
  exact DefectTQFT.invariantOperator_traceProjection _ (ha.boundary hκ hM _)

/-- **The projection of the moduli algebra at the labels `K`** is the projection on the invariant
part at the labels `K` and `0` at all others. -/
theorem labelOperator_markedProjection [DecidableEq (Fin m → TensorCat.SimpleClass C)]
    (h : IsModular k θ) (hκ : κ ≪≫ κ = θ.symm)
    {M : Monodromy (graphAlgebra F g m).X} (hM : IsBoundaryMonodromy κ F g m M)
    (K L : Fin m → TensorCat.SimpleClass C) :
    labelOperator k act L (markedProjection k κ F g K M) =
      if K = L then loopProjection k θ (labelSpace F g L) else 0 := by
  classical
  have hθ : (κ ≪≫ κ).symm = θ := by rw [hκ, Iso.symm_symm_eq]
  have key : ∀ (l : List (Fin m)) (p : 𝟙_ C ⟶ (graphAlgebra F g m).X),
      labelOperator k act L ((l.map fun j => DefectTQFT.characterProjection k (κ ≪≫ κ).symm
        (Monodromy.scale κ 1 (loopMonodromy κ (graphPattern g m) F (Fin.natAdd (2 * g) j)))
          (K j)).foldl invariantMul p) =
        if ∀ j ∈ l, K j = L j then labelOperator k act L p else 0 := fun l => by
    induction l with
    | nil => simp
    | cons j l ih =>
      intro p
      rw [List.map_cons, List.foldl_cons, ih, ha.labelOperator_mul,
        loopMonodromy_eq_scale hM.1, Monodromy.scale_scale, add_neg_cancel, Monodromy.scale_zero, hθ,
        ha.labelOperator_characterProjection h]
      by_cases hj : K j = L j <;> simp [hj]
  rw [markedProjection, key, ha.labelOperator_flatnessProjection hκ hM]
  exact if_congr (by simp [funext_iff]) rfl rfl

/-- **The part cut out by `χ⁰` and the projections at the labels `K`** is the algebra of
endomorphisms of the maps from the unit object to `F^g ⊗ K₁ ⊗ ⋯ ⊗ K_m`. -/
theorem isCornerAlgebra_markedProjection (h : IsModular k θ) (hκ : κ ≪≫ κ = θ.symm)
    {M : Monodromy (graphAlgebra F g m).X} (hM : IsBoundaryMonodromy κ F g m M)
    (K : Fin m → TensorCat.SimpleClass C) {𝕍 : Type v'} [AddCommGroup 𝕍] [Module k 𝕍]
    (ψ : (𝟙_ C ⟶ labelSpace F g K) ≃ₗ[k] 𝕍) :
    IsCornerAlgebra k (markedProjection k κ F g K M) (Module.End k 𝕍) := by
  classical
  obtain ⟨hnat, -, hidem, -⟩ := exists_loopProjection h (labelSpace F g K)
  have hp := ha.labelOperator_markedProjection h hκ hM K
  have hpK := (hp K).trans (if_pos rfl)
  refine ⟨ha.bijective_labelOperator.1 (funext fun L => ?_),
    ha.central_of_labelOperator fun L T => ?_,
    exists_isCornerMap h (fun T => ?_) (ha.labelOperator_mul K) hpK
      (fun x hx => ha.bijective_labelOperator.1 (funext fun L => ?_)) ψ⟩
  · show labelOperator k act L _ = labelOperator k act L _
    rw [ha.labelOperator_mul, hp]
    split_ifs with e
    · subst e
      exact hidem
    · exact comp_zero
  · rw [hp]
    split_ifs with e
    · subst e
      exact hnat T
    · rw [comp_zero, zero_comp]
  · obtain ⟨x, hx⟩ := ha.bijective_labelOperator.2 (Function.update (fun _ => 0) K T)
    exact ⟨x, (congrFun hx K).trans (Function.update_self ..)⟩
  · show labelOperator k act L _ = labelOperator k act L 0
    rw [map_zero]
    by_cases e : K = L
    · subst e
      exact hx
    · rw [ha.labelOperator_mul, hp, if_neg e, comp_zero]

end IsMarkedAction

end FurtherTheory.AGS
