import Canon.Lemmas.FurtherTheory.AGS.AdjointCharacter
import Canon.Lemmas.FurtherTheory.AGS.MarkedRepresentation

/-!
# The `*` of the invariants of the graph algebra

In a modular category over `ℂ` with a dagger the adjoint of operators on the objects
`F^g ⊗ X₁ ⊗ ⋯ ⊗ X_m` is a `*` of the invariant elements of the graph algebra of genus `g` with `m`
marked points.  For it the quantum characters at dual classes are adjoint, for the loop around the
cilium and for those around the marked points, and the projection that cuts out the moduli algebra
is self-adjoint.

## Main results

* `FurtherTheory.AGS.exists_star_graphAlgebra`: the `*` of the invariant elements.
-/

universe v u

open CategoryTheory Limits MonoidalCategory BraidedCategory TensorCat DaggerCategory MonObj
open _root_.AGS

namespace FurtherTheory.AGS

/-- A map that reverses products fixes a product of elements that it fixes, when all but the first
commute with everything. -/
theorem map_foldl_invariantMul {C : Type*} [Category C] [MonoidalCategory C] {A : C} [MonObj A]
    {s : (𝟙_ C ⟶ A) → (𝟙_ C ⟶ A)}
    (hs : ∀ x y, s (invariantMul x y) = invariantMul (s y) (s x)) :
    ∀ {l : List (𝟙_ C ⟶ A)} {p : 𝟙_ C ⟶ A}, s p = p →
      (∀ q ∈ l, s q = q ∧ ∀ x, invariantMul q x = invariantMul x q) →
      s (l.foldl invariantMul p) = l.foldl invariantMul p
  | [], _, hp, _ => hp
  | q :: l, p, hp, hl => by
    have hq := hl q List.mem_cons_self
    exact map_foldl_invariantMul hs (l := l) (by rw [hs, hp, hq.1, hq.2])
      fun r hr => hl r (List.mem_cons_of_mem q hr)

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [DaggerCategory C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] [IsFusion ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [HasFiniteBiproducts C]
  [Fintype (TensorCat.SimpleClass C)] [∀ X : C, (tensorLeft X).IsLeftAdjoint] {θ κ : 𝟭 C ≅ 𝟭 C}

omit [DaggerCategory C] in
/-- **The element that cuts out the moduli algebra is self-adjoint** for every `*` of the invariant
elements for which the quantum characters at dual classes are adjoint, for the loop around the
cilium and for those around the marked points. -/
theorem star_markedProjection (h : IsModular ℂ (κ ≪≫ κ).symm) (F : CoendAlgebra C) {g m : ℕ}
    {M : Monodromy (graphAlgebra F g m).X}
    {s : (𝟙_ C ⟶ (graphAlgebra F g m).X) → (𝟙_ C ⟶ (graphAlgebra F g m).X)}
    (hs : IsStarOperation ℂ s)
    (h0 : ∀ a : TensorCat.SimpleClass C,
      s (quantumCharacter κ M a.out) = quantumCharacter κ M (SimpleClass.dual ℂ a).out)
    (h1 : ∀ (j : Fin m) (a : TensorCat.SimpleClass C),
      s (quantumCharacter κ (loopMonodromy κ (graphPattern g m) F (Fin.natAdd (2 * g) j)) a.out) =
        quantumCharacter κ (loopMonodromy κ (graphPattern g m) F (Fin.natAdd (2 * g) j))
          (SimpleClass.dual ℂ a).out) (K : Fin m → TensorCat.SimpleClass C) :
    s (markedProjection ℂ κ F g K M) = markedProjection ℂ κ F g K M := by
  obtain ⟨act, hact⟩ := exists_markedAction h F g m
  refine map_foldl_invariantMul hs.2.2.2 (star_traceProjection h.1 _ hs.1 hs.2.1 h0) fun q hq => ?_
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 hq
  refine ⟨star_characterProjection h.1 _ hs.1 hs.2.1 (h1 j) (K j), fun x =>
    hact.faithful.invariantOperator.1 (funext fun K' => ?_)⟩
  rw [loopMonodromy_eq_scale h.1.2, Monodromy.scale_scale, add_neg_cancel, Monodromy.scale_zero]
  let T : (𝟙_ C ⟶ (graphAlgebra F g m).X) →ₗ[ℂ] _ :=
    IsLinearMap.mk' _ (isLinearMap_invariantOperator (act fun j => (K' j).out))
  obtain ⟨c, hc⟩ : ∃ c : ℂ, T (DefectTQFT.characterProjection ℂ (κ ≪≫ κ).symm
      (generator (graphPattern g m) F (Fin.natAdd (2 * g) j)) (K j)) = c • 𝟙 _ := by
    have hT : ∀ a : TensorCat.SimpleClass C, T (quantumTrace (κ ≪≫ κ).symm
        (generator (graphPattern g m) F (Fin.natAdd (2 * g) j)) a.out) = _ :=
      fun a => hact.marked j K' a
    rw [DefectTQFT.characterProjection, finsum_eq_sum_of_fintype, T.map_smul, T.map_smul, map_sum]
    simp only [T.map_smul, hT, smul_smul, ← Finset.sum_smul]
    exact ⟨_, rfl⟩
  have e : ∀ x y, T (invariantMul x y) = T y ≫ T x :=
    invariantOperator_invariantMul _ (hact.mul_comp _)
  show T _ = T _
  rw [e, e, hc, Linear.comp_smul, Linear.smul_comp, Category.comp_id, Category.id_comp]

/-- **The `*` of the invariants of the graph algebra.** The quantum characters of the loop around
the cilium and of those around the marked points satisfy `(c^a)^* = c^ā`, and the projections
`χ⁰ ∏ χ^(K j)` are self-adjoint. -/
theorem exists_star_graphAlgebra (h : IsModular ℂ θ) (hκ : κ ≪≫ κ = θ.symm) (F : CoendAlgebra C)
    {g m : ℕ} {M : Monodromy (graphAlgebra F g m).X} (hM : IsBoundaryMonodromy κ F g m M) :
    ∃ s : (𝟙_ C ⟶ (graphAlgebra F g m).X) → (𝟙_ C ⟶ (graphAlgebra F g m).X),
      IsStarOperation ℂ s ∧
      (∀ a : TensorCat.SimpleClass C, s (quantumTrace θ (Monodromy.scale κ 1 M) a.out) =
        quantumTrace θ (Monodromy.scale κ 1 M) (SimpleClass.dual ℂ a).out) ∧
      (∀ (j : Fin m) (a : TensorCat.SimpleClass C),
        s (quantumTrace θ (generator (graphPattern g m) F (Fin.natAdd (2 * g) j)) a.out) =
          quantumTrace θ (generator (graphPattern g m) F (Fin.natAdd (2 * g) j))
            (SimpleClass.dual ℂ a).out) ∧
      ∀ K, s (markedProjection ℂ κ F g K M) = markedProjection ℂ κ F g K M := by
  obtain ⟨act, hact⟩ := exists_markedAction h F g m
  obtain ⟨s, hs, hadj⟩ := exists_starOperation (fun _ => hact.mul_comp _) hact.faithful
  have h0 : ∀ a : TensorCat.SimpleClass C, s (quantumTrace θ (Monodromy.scale κ 1 M) a.out) =
      quantumTrace θ (Monodromy.scale κ 1 M) (SimpleClass.dual ℂ a).out :=
    fun a => hadj.2 fun K => by
      have e := fun a : C => invariantOperator_quantumTrace θ (act fun j => (K j).out)
        (Monodromy.scale κ 1 M) a (hact.boundary hκ hM _ a)
      rw [e, e]
      exact (dagger_loopAround h.1 a _).symm
  have h1 : ∀ (j : Fin m) (a : TensorCat.SimpleClass C),
      s (quantumTrace θ (generator (graphPattern g m) F (Fin.natAdd (2 * g) j)) a.out) =
        quantumTrace θ (generator (graphPattern g m) F (Fin.natAdd (2 * g) j))
          (SimpleClass.dual ℂ a).out :=
    fun j a => hadj.2 fun K => by
      rw [hact.marked, hact.marked, dagger_smul, dagger_id, map_div₀, h.1.conj_sMatrix,
        h.1.conj_ribbonScalarDim]
  obtain rfl : θ = (κ ≪≫ κ).symm := by rw [hκ, Iso.symm_symm_eq]
  refine ⟨s, hs, h0, h1, star_markedProjection h F hs h0 fun j a => ?_⟩
  rw [quantumCharacter, quantumCharacter, loopMonodromy_eq_scale h.1.2, Monodromy.scale_scale,
    add_neg_cancel, Monodromy.scale_zero, h1]

end FurtherTheory.AGS
