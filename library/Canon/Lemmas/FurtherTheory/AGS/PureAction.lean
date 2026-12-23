import Canon.DefectTQFT.AGS.MappingClassAction.LoopAction
import Canon.Lemmas.FurtherTheory.AGS.Lift

/-!
# The mapping classes act on the moduli algebra in one way

The automorphisms of the moduli algebra that pure elements of the mapping class group without the
disc give are determined by the projection.  The pure mapping classes act in at most one way, and
they act as soon as the pure elements over the identity act trivially.

## Main results

* `DefectTQFT.AGS.moduliAction_apply`, `DefectTQFT.AGS.moduliAction_eq_iff`: the automorphism of a
  pure element.
* `DefectTQFT.AGS.MappingClassAction.unique`: the action on the moduli algebra is unique.
* `DefectTQFT.AGS.nonempty_mappingClassAction_iff`: the mapping classes that act.
-/

universe v u

open CategoryTheory MonoidalCategory
open scoped Manifold ContDiff

namespace DefectTQFT.AGS

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] [Preadditive C] [Linear ℂ C] [∀ X : C, (tensorLeft X).IsLeftAdjoint]
  {θ : 𝟭 C ≅ 𝟭 C} {F : BraidedCategory.CoendAlgebra C} {g m : ℕ} {𝔸 : Type*} [Semiring 𝔸]
  [Algebra ℂ 𝔸] {π : (𝟙_ C ⟶ (_root_.AGS.graphAlgebra F g m).X) →ₗ[ℂ] 𝔸}
  {K : Fin m → TensorCat.SimpleClass C}

/-- The projection onto the moduli algebra carries the action on the loop algebra to the one on the
moduli algebra. -/
theorem moduliAction_apply (hπ : IsModuliProjection ℂ θ F g K π) (ρ : pureBoundaryMod g m) (x) :
    moduliAction hπ ρ (π x) = π (x ≫ (loopAction hπ.1 F g m ρ.1).hom.hom) :=
  (existsUnique_moduliAction hπ).choose_spec.1 ρ x

/-- It determines the action on the moduli algebra. -/
theorem moduliAction_eq_iff (hπ : IsModuliProjection ℂ θ F g K π) (ρ : pureBoundaryMod g m)
    (α : 𝔸 ≃ₐ[ℂ] 𝔸) : moduliAction hπ ρ = α ↔
      ∀ x, α (π x) = π (x ≫ (loopAction hπ.1 F g m ρ.1).hom.hom) := by
  refine ⟨?_, fun hα => AlgEquiv.ext ?_⟩
  · rintro rfl
    exact moduliAction_apply hπ ρ
  · obtain ⟨-, -, κ, M, -, -, ⟨hs, -⟩, -⟩ := id hπ
    exact hs.forall.2 fun x => (moduliAction_apply hπ ρ x).trans (hα x).symm

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [T2Space S] {o : Manifold.Orientation (𝓡 2) S}
  {e : FatGraph (_root_.AGS.graphPattern g m) o} {H : Subgroup (Surface.Mod o (∅ : Set S))}

/-- **The mapping classes act in one way** on the moduli algebra. -/
theorem MappingClassAction.unique (A A' : MappingClassAction θ F g K e π H) : A = A' := by
  have h : A.onModuliAlgebra = A'.onModuliAlgebra := MonoidHom.ext fun ⟨x, hx⟩ => by
    obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨ρ, hρ⟩ := (A.mem_iff f).1 hx
    rw [A.onModuliAlgebra_mk f hx ρ hρ, A'.onModuliAlgebra_mk f hx ρ hρ]
  cases A
  cases A'
  cases h
  rfl

/-- **The pure mapping classes act on the moduli algebra**, and no other group does, as soon as the
pure elements over the identity act trivially. -/
theorem nonempty_mappingClassAction_iff (hπ : IsModuliProjection ℂ θ F g K π) :
    Nonempty (MappingClassAction θ F g K e π H) ↔
      (∀ f, QuotientGroup.mk f ∈ H ↔ ∃ ρ : pureBoundaryMod g m, IsLift g m e f ρ.1.1) ∧
        ∀ τ : pureBoundaryMod g m, IsLift g m e 1 τ.1.1 → moduliAction hπ τ = 1 := by
  refine ⟨fun ⟨A⟩ => ⟨A.mem_iff, fun τ hτ =>
    (A.onModuliAlgebra_mk 1 (one_mem H) τ hτ).symm.trans (map_one A.onModuliAlgebra)⟩,
    fun ⟨hH, hone⟩ => ?_⟩
  -- two elements over one mapping class act alike
  have key : ∀ {f f' : Surface.diffeoGroup o (∅ : Set S)} {ρ ρ' : pureBoundaryMod g m},
      IsLift g m e f ρ.1.1 → IsLift g m e f' ρ'.1.1 →
        (QuotientGroup.mk f : Surface.Mod o (∅ : Set S)) = QuotientGroup.mk f' →
          moduliAction hπ ρ = moduliAction hπ ρ' := fun {f f' ρ ρ'} h h' hf => by
    have e1 := hone (ρ⁻¹ * ρ') ((isLift_iff_of_mk_eq (by
      rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, hf, inv_mul_cancel, QuotientGroup.mk_one])).1
        (h.inv.mul h'))
    rwa [map_mul, map_inv, inv_mul_eq_one] at e1
  have hs : ∀ x : H, ∃ f : Surface.diffeoGroup o (∅ : Set S), ∃ ρ : pureBoundaryMod g m,
      (QuotientGroup.mk f : Surface.Mod o (∅ : Set S)) = x ∧ IsLift g m e f ρ.1.1 := fun x => by
    obtain ⟨f, hf⟩ := QuotientGroup.mk_surjective x.1
    obtain ⟨ρ, hρ⟩ := (hH f).1 (hf ▸ x.2)
    exact ⟨f, ρ, hf, hρ⟩
  choose f r hf hr using hs
  exact ⟨{
    isModuliProjection := hπ
    mem_iff := hH
    onModuliAlgebra :=
      { toFun := fun x => moduliAction hπ (r x)
        map_one' := hone _ ((isLift_iff_of_mk_eq (hf 1)).1 (hr 1))
        map_mul' := fun x y => (key (hr _) ((hr x).mul (hr y)) (by
          rw [QuotientGroup.mk_mul, hf, hf, hf, Subgroup.coe_mul])).trans
            (map_mul (moduliAction hπ) (r x) (r y)) }
    onModuliAlgebra_mk := fun f' hf' ρ hρ => key (hr _) hρ (hf ⟨_, hf'⟩) }⟩

end DefectTQFT.AGS
