import Canon.Lemmas.FurtherTheory.AGS.ConjugateLoop
import Canon.Lemmas.FurtherTheory.AGS.LoopAlgebraAction
import Canon.Lemmas.FurtherTheory.AGS.MarkedAction
import Canon.Lemmas.FurtherTheory.AGS.MarkedTrace

/-!
# Automorphisms of the loop algebra on the moduli algebra

Automorphisms of an algebra that fix an invariant element restrict to the part which this element
cuts out.  The pure elements of the mapping class group without the disc fix the monodromy around
the cilium and the q-traces of the loops around the marked points, so they act on the moduli
algebra.

## Main results

* `FurtherTheory.AGS.existsUnique_restriction`: automorphisms restrict to the part cut out.
* `FurtherTheory.AGS.isBoundaryMonodromy_iff_lift`: the monodromy around the cilium as a product.
* `FurtherTheory.AGS.markedProjection_comp`: the projection of the moduli algebra is fixed.
* `FurtherTheory.AGS.existsUnique_pureAction`: the action on the moduli algebra.
-/

universe w v u

open CategoryTheory MonoidalCategory MonObj
open _root_.AGS

namespace FurtherTheory.AGS

section Corner

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Maps of algebras are multiplicative on the invariant elements. -/
theorem invariantMul_comp {A B : Mon C} (f : A ⟶ B) (x y : 𝟙_ C ⟶ A.X) :
    invariantMul x y ≫ f.hom = invariantMul (x ≫ f.hom) (y ≫ f.hom) := by
  simp only [invariantMul, Category.assoc, IsMonHom.mul_hom, tensorHom_comp_tensorHom_assoc]

variable [Preadditive C] [Linear k C] {A : Mon C} {p : 𝟙_ C ⟶ A.X} {𝔸 : Type*} [Semiring 𝔸]
  [Algebra k 𝔸] {π : (𝟙_ C ⟶ A.X) →ₗ[k] 𝔸}

/-- **Automorphisms that fix the element `p` restrict to the part which it cuts out**, in exactly
one way. -/
theorem existsUnique_restriction (hπ : IsCornerMap k p π) {G : Type*} [Group G] (Φ : G →* Aut A)
    (hp : ∀ ρ, p ≫ (Φ ρ).hom.hom = p) :
    ∃! α : G →* (𝔸 ≃ₐ[k] 𝔸), ∀ ρ x, α ρ (π x) = π (x ≫ (Φ ρ).hom.hom) := by
  obtain ⟨hs, hmul, h1, hker⟩ := hπ
  have hneg : ∀ x, π x + π (-x) = 0 := fun x => by rw [← map_add, add_neg_cancel, map_zero]
  have key : ∀ ρ a b, π a = π b → π (a ≫ (Φ ρ).hom.hom) = π (b ≫ (Φ ρ).hom.hom) := by
    intro ρ a b h
    have h0 : π (a + -b) = 0 := by rw [map_add, h, hneg]
    have h' : π ((a + -b) ≫ (Φ ρ).hom.hom) = 0 := by
      rw [hker, ← hp ρ, ← invariantMul_comp, (hker _).1 h0, Limits.zero_comp]
    have e : a ≫ (Φ ρ).hom.hom = (a + -b) ≫ (Φ ρ).hom.hom + b ≫ (Φ ρ).hom.hom := by
      rw [← Preadditive.add_comp, neg_add_cancel_right]
    rw [e, map_add, h', zero_add]
  let s := Function.surjInv hs
  have hsπ : ∀ ρ x, π (s (π x) ≫ (Φ ρ).hom.hom) = π (x ≫ (Φ ρ).hom.hom) := fun ρ x =>
    key ρ _ _ (Function.surjInv_eq hs _)
  let E : G →* (𝔸 →ₐ[k] 𝔸) :=
    { toFun := fun ρ => AlgHom.ofLinearMap
        { toFun := fun y => π (s y ≫ (Φ ρ).hom.hom)
          map_add' := hs.forall₂.2 fun x y => by
            rw [← map_add, hsπ, hsπ, hsπ, Preadditive.add_comp, map_add]
          map_smul' := fun c => hs.forall.2 fun x => by
            rw [← map_smul, hsπ, hsπ, Linear.smul_comp, map_smul, RingHom.id_apply] }
        (by
          show π (s 1 ≫ _) = 1
          rw [← h1, hsπ, hp])
        (hs.forall₂.2 fun x y => by
          show π (s _ ≫ _) = π (s _ ≫ _) * π (s _ ≫ _)
          rw [← hmul, hsπ, hsπ, hsπ, invariantMul_comp, hmul])
      map_one' := AlgHom.ext <| hs.forall.2 fun x => by
        show π (s _ ≫ _) = π x
        rw [hsπ, map_one]
        exact congrArg π (Category.comp_id x)
      map_mul' := fun ρ ρ' => AlgHom.ext <| hs.forall.2 fun x => by
        refine (hsπ _ x).trans (Eq.trans ?_ ((hsπ ρ _).trans (key ρ _ _ (hsπ ρ' x))).symm)
        rw [Category.assoc]
        exact congrArg (fun f : Aut A => π (x ≫ f.hom.hom)) (map_mul Φ ρ ρ') }
  exact ⟨(AlgEquiv.algHomUnitsEquiv k 𝔸).toMonoidHom.comp E.toHomUnits, hsπ, fun α hα =>
    MonoidHom.ext fun ρ => AlgEquiv.ext <| hs.forall.2 fun x => (hα ρ x).trans (hsπ ρ x).symm⟩

end Corner

section Boundary

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {κ θ : 𝟭 C ≅ 𝟭 C}

/-- Maps of algebras carry q-traces to q-traces. -/
theorem quantumTrace_comp_hom {A B : C} (M : Monodromy A) (f : A ⟶ B) (V : C) :
    quantumTrace θ M V ≫ f = quantumTrace θ (fun W => M W ≫ f) V :=
  Category.assoc _ _ _

variable [∀ X : C, (tensorLeft X).IsLeftAdjoint] {F : BraidedCategory.CoendAlgebra C} {g m : ℕ}

/-- The monodromy around the cilium is a power of `κ` times the product of the matrices of the
loops along the element around it. -/
theorem isBoundaryMonodromy_iff_lift {M : Monodromy (graphAlgebra F g m).X} :
    IsBoundaryMonodromy κ F g m M ↔ TensorCat.IsRibbon (κ ≪≫ κ).symm ∧
      M = Monodromy.scale κ ((4 * g + m : ℤ) - 1)
        (FreeGroup.lift (loopUnit κ (graphPattern g m) F) (partialBoundary g m (Fin.last m))).1 := by
  have hu : ∀ i, (loopUnit κ (graphPattern g m) F i).1 = loopMonodromy κ (graphPattern g m) F i :=
    fun i => IsUnit.unit_spec _
  have e : (FreeGroup.lift (loopUnit κ (graphPattern g m) F)
        (partialBoundary g m (Fin.last m))).1 =
      ((List.finRange g).map fun i : Fin g =>
        loopUnit κ (graphPattern g m) F (Fin.castAdd m ⟨2 * i, by omega⟩) *
        (loopUnit κ (graphPattern g m) F (Fin.castAdd m ⟨2 * i + 1, by omega⟩))⁻¹ *
        (loopUnit κ (graphPattern g m) F (Fin.castAdd m ⟨2 * i, by omega⟩))⁻¹ *
        loopUnit κ (graphPattern g m) F (Fin.castAdd m ⟨2 * i + 1, by omega⟩)).prod.1 *
      ((List.finRange m).map fun j =>
          loopMonodromy κ (graphPattern g m) F (Fin.natAdd (2 * g) j)).prod := by
    rw [partialBoundary_last, map_mul, Units.val_mul, DefectTQFT.AGS.boundaryWord,
      List.ofFn_eq_map]
    congr 1
    · simp only [map_list_prod, List.map_map, Function.comp_def, map_mul, map_inv,
        FreeGroup.map.of, FreeGroup.lift_apply_of]
    · rw [map_list_prod, ← Units.coeHom_apply, map_list_prod, List.map_map, List.map_map]
      simp only [Function.comp_def, FreeGroup.lift_apply_of, Units.coeHom_apply, hu]
  rw [e]
  refine and_congr_right fun _ => ⟨?_, fun h => ⟨_, _, fun i => hu _, fun i => hu _, h⟩⟩
  · rintro ⟨B, A, hB, hA, rfl⟩
    have hB' : ∀ i, B i = loopUnit κ (graphPattern g m) F (Fin.castAdd m ⟨2 * i, by omega⟩) :=
      fun i => Units.ext ((hB i).trans (hu _).symm)
    have hA' : ∀ i, A i = loopUnit κ (graphPattern g m) F (Fin.castAdd m ⟨2 * i + 1, by omega⟩) :=
      fun i => Units.ext ((hA i).trans (hu _).symm)
    simp only [hB', hA']

section Fixed

variable {ρ : MulAut (FreeGroup (Fin (2 * g + m)))}
  (hρ : ρ (partialBoundary g m (Fin.last m)) = partialBoundary g m (Fin.last m))
  {φ : graphAlgebra F g m ⟶ graphAlgebra F g m}
  (h : IsMonodromyEndomorphism θ (graphPattern g m) F ρ.toMonoidHom φ) (hκ : κ ≪≫ κ = θ.symm)
  {M : Monodromy (graphAlgebra F g m).X} (hM : IsBoundaryMonodromy κ F g m M)

include hρ h hκ hM

/-- Automorphisms that fix the element around the cilium fix its monodromy. -/
theorem boundaryMonodromy_comp (V : C) : M V ≫ φ.hom = M V := by
  have hr : TensorCat.IsRibbon (κ ≪≫ κ).symm := by
    obtain ⟨κ', hκ', M', hM', -⟩ := h
    rw [hκ, ← hκ']
    exact (hM' 1).1
  have h' := h.root hκ (fun w => ⟨hr, rfl⟩) (partialBoundary g m (Fin.last m))
  rw [hρ] at h'
  set N := Monodromy.scale κ (DefectTQFT.AGS.turnSum (graphPattern g m)
    (partialBoundary g m (Fin.last m)).toWord)
    (FreeGroup.lift (loopUnit κ (graphPattern g m) F) (partialBoundary g m (Fin.last m))).1
  obtain ⟨n, hn⟩ : ∃ n, M = Monodromy.scale κ n N := by
    refine ⟨(4 * g + m : ℤ) - 1 - DefectTQFT.AGS.turnSum (graphPattern g m)
      (partialBoundary g m (Fin.last m)).toWord, ?_⟩
    rw [(isBoundaryMonodromy_iff_lift.1 hM).2, Monodromy.scale_scale, sub_add_cancel]
  rw [hn, scale_comp]
  exact congrFun (congrArg (Monodromy.scale κ n) (funext h')) V

/-- Automorphisms that fix the element around the cilium fix the projection `χ⁰`. -/
theorem flatnessProjection_comp (k : Type w) [Field k] [Preadditive C] [Linear k C] :
    flatnessProjection k κ M ≫ φ.hom = flatnessProjection k κ M := by
  rw [flatnessProjection, traceProjection, Linear.smul_comp]
  congr 1
  refine finsum_induction (fun x : 𝟙_ C ⟶ (graphAlgebra F g m).X => x ≫ φ.hom = x)
    Limits.zero_comp (fun x y hx hy => by rw [Preadditive.add_comp, hx, hy]) fun a => ?_
  rw [Linear.smul_comp, quantumTrace_comp_hom]
  congr 2
  funext V
  rw [scale_comp]
  exact congrFun (congrArg (Monodromy.scale κ 1) (funext (boundaryMonodromy_comp hρ h hκ hM))) V

end Fixed

end Boundary

section Moduli

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
  [∀ X : C, (tensorLeft X).IsLeftAdjoint] {κ θ : 𝟭 C ≅ 𝟭 C} {F : BraidedCategory.CoendAlgebra C}
  {g m : ℕ}

/-- Automorphisms that fix the element around the cilium and keep every marked point fix the
projection of the moduli algebra. -/
theorem markedProjection_comp (hθ : TensorCat.IsModular k θ)
    {ρ : MulAut (FreeGroup (Fin (2 * g + m)))}
    (hρ : ρ (partialBoundary g m (Fin.last m)) = partialBoundary g m (Fin.last m))
    (hp : ∀ j, IsConj (ρ (.of (Fin.natAdd (2 * g) j))) (.of (Fin.natAdd (2 * g) j)))
    {φ : graphAlgebra F g m ≅ graphAlgebra F g m}
    (h : IsMonodromyEndomorphism θ (graphPattern g m) F ρ.toMonoidHom φ.hom) (hκ : κ ≪≫ κ = θ.symm)
    {M : Monodromy (graphAlgebra F g m).X} (hM : IsBoundaryMonodromy κ F g m M)
    (K : Fin m → TensorCat.SimpleClass C) :
    markedProjection k κ F g K M ≫ φ.hom.hom = markedProjection k κ F g K M := by
  have := hθ.1.1
  have : Finite (TensorCat.SimpleClass C) := hθ.2.1
  have := Fintype.ofFinite (TensorCat.SimpleClass C)
  have := TensorCat.IsLocallyFinite.hasFiniteBiproducts k C
  have := TensorCat.IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := TensorCat.IsMultitensor.monoidalLinear (k := k) (C := C)
  obtain ⟨act, ha⟩ := exists_markedAction hθ F g m
  have hχ : ∀ j a, DefectTQFT.characterProjection k (κ ≪≫ κ).symm (Monodromy.scale κ 1
      (loopMonodromy κ (graphPattern g m) F (Fin.natAdd (2 * g) j))) a ≫ φ.hom.hom =
        DefectTQFT.characterProjection k (κ ≪≫ κ).symm (Monodromy.scale κ 1
          (loopMonodromy κ (graphPattern g m) F (Fin.natAdd (2 * g) j))) a := fun j a => by
    obtain ⟨U, hU⟩ := exists_generator_comp h (hp j)
    rw [loopMonodromy_eq_scale hM.1, hκ, Iso.symm_symm_eq, Monodromy.scale_scale, add_neg_cancel,
      Monodromy.scale_zero, DefectTQFT.characterProjection, Linear.smul_comp, Linear.smul_comp,
      finsum_eq_sum_of_fintype, Preadditive.sum_comp]
    simp only [Linear.smul_comp, ha.quantumTrace_comp φ hθ hU]
  rw [markedProjection]
  generalize List.finRange m = l
  have hf := flatnessProjection_comp hρ h hκ hM k
  generalize flatnessProjection k κ M = p at hf ⊢
  induction l generalizing p with
  | nil => exact hf
  | cons j l ih =>
    rw [List.map_cons, List.foldl_cons]
    exact ih _ (by rw [invariantMul_comp, hf, hχ])

/-- **The pure elements of the mapping class group without the disc act on the moduli algebra** in
exactly one way that the projection onto it makes compatible with their action on the loop
algebra. -/
theorem existsUnique_pureAction (hθ : TensorCat.IsModular k θ)
    {R : ∀ m, FreeGroup (Fin (2 * g + m))} (h₀ : R 0 = DefectTQFT.AGS.boundaryWord g)
    (h₁ : ∀ m, R (m + 1) = FreeGroup.map Fin.castSucc (R m) * .of (Fin.last (2 * g + m)))
    {G : Type*} [Group G] {r : G → MulAut (FreeGroup (Fin (2 * g + m)))} (hr : ∀ ρ, r ρ (R m) = R m)
    (hp : ∀ ρ j, IsConj (r ρ (.of (Fin.natAdd (2 * g) j))) (.of (Fin.natAdd (2 * g) j)))
    {Φ : G →* Aut (graphAlgebra F g m)}
    (hΦ : ∀ ρ, IsMonodromyEndomorphism θ (graphPattern g m) F (r ρ).toMonoidHom (Φ ρ).hom)
    (hκ : κ ≪≫ κ = θ.symm) {M : Monodromy (graphAlgebra F g m).X}
    (hM : IsBoundaryMonodromy κ F g m M) {K : Fin m → TensorCat.SimpleClass C} {𝔸 : Type*}
    [Semiring 𝔸] [Algebra k 𝔸] {π : (𝟙_ C ⟶ (graphAlgebra F g m).X) →ₗ[k] 𝔸}
    (hπ : IsCornerMap k (markedProjection k κ F g K M) π) :
    ∃! α : G →* (𝔸 ≃ₐ[k] 𝔸), ∀ ρ x, α ρ (π x) = π (x ≫ (Φ ρ).hom.hom) :=
  existsUnique_restriction hπ Φ fun ρ => markedProjection_comp hθ
    (eq_partialBoundary h₀ h₁ m ▸ hr ρ) (hp ρ) (hΦ ρ) hκ hM K

end Moduli

end FurtherTheory.AGS
