import Canon.AlgebraicGeometry.CharacterVariety.Basic
import Canon.Lemmas.Goldman.Symplectic.HandleDuality
import Mathlib.GroupTheory.SemidirectProduct

/-!
# Cocycles of a surface group

A cocycle of a representation of a surface group is determined by its values on the standard
generators, and the values allowed are exactly the kernel of the relator differential. Hence the
cup product on the fundamental chain has only coboundaries in its radical.

## Main results

* `Goldman.surfaceCocycle_ext`: a cocycle is determined by its values on the generators.
* `Goldman.exists_surfaceCocycle`: every solution of the linearised relation extends to a cocycle.
* `Goldman.exists_coboundary_of_forall_cup_eq_zero`: nondegeneracy modulo coboundaries.
-/

open scoped commutatorElement

namespace Goldman

variable {g : ℕ}

/-- The standard generators `a i` of the surface group. -/
def surfaceA (g : ℕ) (i : Fin g) : SurfaceGroup g := PresentedGroup.of (Sum.inl i)

/-- The standard generators `b i` of the surface group. -/
def surfaceB (g : ℕ) (i : Fin g) : SurfaceGroup g := PresentedGroup.of (Sum.inr i)

/-- The product of all the commutators of the standard generators is trivial. -/
theorem commutatorPrefix_surface : commutatorPrefix (surfaceA g) (surfaceB g) g = 1 := by
  have h : PresentedGroup.mk {SurfaceGroup.relator g} (List.ofFn fun i : Fin g =>
      ⁅(FreeGroup.of (Sum.inl i) : FreeGroup (Fin g ⊕ Fin g)), FreeGroup.of (Sum.inr i)⁆).prod =
        1 :=
    PresentedGroup.one_of_mem (Set.mem_singleton _)
  rw [← h, commutatorPrefix_self, map_list_prod, List.map_ofFn]
  simp [surfaceA, surfaceB, PresentedGroup.of, Function.comp_def, map_commutatorElement]

/-- The standard generators generate the surface group. -/
theorem closure_surface_eq_top :
    Subgroup.closure (Set.range (surfaceA g) ∪ Set.range (surfaceB g)) = ⊤ := by
  refine top_le_iff.1 (le_of_eq_of_le (PresentedGroup.closure_range_of _).symm
    (Subgroup.closure_mono ?_))
  rintro _ ⟨i | i, rfl⟩
  · exact Or.inl ⟨i, rfl⟩
  · exact Or.inr ⟨i, rfl⟩

variable {k : Type*} [Field k] {V : Type*} [AddCommGroup V] [Module k V]
  {ρ : Representation k (SurfaceGroup g) V}

/-- A cocycle that vanishes on the generators vanishes. -/
theorem surfaceCocycle_ext {u v : SurfaceGroup g → V} (hu : ∀ x y, u (x * y) = u x + ρ x (u y))
    (hv : ∀ x y, v (x * y) = v x + ρ x (v y))
    (h : ∀ i, u (surfaceA g i) = v (surfaceA g i) ∧ u (surfaceB g i) = v (surfaceB g i)) :
    u = v := by
  funext w
  induction (closure_surface_eq_top ▸ Subgroup.mem_top w :
      w ∈ Subgroup.closure (Set.range (surfaceA g) ∪ Set.range (surfaceB g)))
    using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · exact (h i).1
    · exact (h i).2
  | one => rw [cocycle_one hu, cocycle_one hv]
  | mul x y _ _ hx hy => rw [hu, hv, hx, hy]
  | inv x _ hx => rw [cocycle_inv hu, cocycle_inv hv, hx]

/-- Every solution of the linearised relation extends to a cocycle. -/
theorem exists_surfaceCocycle (ξ : (Fin g → V) × (Fin g → V))
    (hξ : relatorDifferential ρ (surfaceA g) (surfaceB g) ξ = 0) :
    ∃ u : SurfaceGroup g → V, (∀ x y, u (x * y) = u x + ρ x (u y)) ∧
      ∀ i, u (surfaceA g i) = ξ.1 i ∧ u (surfaceB g i) = ξ.2 i := by
  let act : SurfaceGroup g →* MulAut (Multiplicative V) :=
    { toFun := fun w => AddEquiv.toMultiplicative
        { toFun := ρ w
          invFun := ρ w⁻¹
          left_inv := fun z => by simp
          right_inv := fun z => by simp
          map_add' := map_add _ }
      map_one' := by
        ext z
        exact congrArg Multiplicative.ofAdd (by simp)
      map_mul' := fun v w => by
        ext z
        exact congrArg Multiplicative.ofAdd (by simp) }
  let f : Fin g ⊕ Fin g → Multiplicative V ⋊[act] SurfaceGroup g :=
    fun i => ⟨Multiplicative.ofAdd (Sum.elim ξ.1 ξ.2 i), PresentedGroup.of i⟩
  let F := FreeGroup.lift f
  let q : FreeGroup (Fin g ⊕ Fin g) →* SurfaceGroup g := PresentedGroup.mk _
  have hright : ∀ w, (F w).right = q w := fun w => by
    refine DFunLike.congr_fun (?_ : SemidirectProduct.rightHom.comp F = q) w
    ext i
    simp [F, f, q, PresentedGroup.of]
  have hcoc : ∀ v w, Multiplicative.toAdd (F (v * w)).left =
      Multiplicative.toAdd (F v).left + (ρ.comp q) v (Multiplicative.toAdd (F w).left) :=
    fun v w => by
      rw [map_mul, SemidirectProduct.mul_left, toAdd_mul, hright]
      rfl
  have hrel : F (SurfaceGroup.relator g) = 1 := by
    refine SemidirectProduct.ext ?_ ?_
    · refine Multiplicative.toAdd.injective ?_
      have h := relatorDifferential_apply_cocycle
        (ρ := ρ.comp q) (a := fun i => FreeGroup.of (Sum.inl i))
        (b := fun i => FreeGroup.of (Sum.inr i))
        (u := fun w => Multiplicative.toAdd (F w).left) hcoc
      rw [commutatorPrefix_self] at h
      refine h.trans (Eq.trans ?_ hξ)
      simp only [relatorDifferential, LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [F, f, q, Function.comp_def, commutatorPrefix, surfaceA, surfaceB, PresentedGroup.of,
        map_list_prod, List.map_take, List.map_ofFn, map_commutatorElement]
    · rw [hright]
      exact PresentedGroup.one_of_mem (Set.mem_singleton _)
  let Φ : SurfaceGroup g →* Multiplicative V ⋊[act] SurfaceGroup g :=
    PresentedGroup.toGroup (f := f) fun r hr => by rw [Set.mem_singleton_iff.1 hr]; exact hrel
  have hΦ : ∀ w, (Φ w).right = w := fun w => by
    refine DFunLike.congr_fun (?_ : SemidirectProduct.rightHom.comp Φ = MonoidHom.id _) w
    refine PresentedGroup.ext fun i => ?_
    simp [Φ, f]
  refine ⟨fun w => Multiplicative.toAdd (Φ w).left, fun v w => ?_, fun i => ?_⟩
  · show Multiplicative.toAdd (Φ (v * w)).left = _
    rw [map_mul, SemidirectProduct.mul_left, toAdd_mul, hΦ]
    rfl
  · simp [Φ, f, surfaceA, surfaceB]

/-- A cocycle whose cup products with all cocycles vanish on the fundamental chain is a
coboundary. -/
theorem exists_coboundary_of_forall_cup_eq_zero [FiniteDimensional k V]
    {B : LinearMap.BilinForm k V} (hB : ∀ (w : SurfaceGroup g) (x y : V),
      B (ρ w x) (ρ w y) = B x y) (hn : B.Nondegenerate) (hs : ∀ x y, B x y = B y x)
    {u : SurfaceGroup g → V} (hu : ∀ x y, u (x * y) = u x + ρ x (u y))
    (h : ∀ v : SurfaceGroup g → V, (∀ x y, v (x * y) = v x + ρ x (v y)) →
      handleSum (surfaceA g) (surfaceB g) (fun x y => B (u x) (ρ x (v y))) = 0) :
    ∃ z : V, ∀ w, u w = ρ w z - z := by
  obtain ⟨z, hz⟩ := exists_coboundary_of_handleSum_cup_eq_zero hB hn hs hu (a := surfaceA g)
    (b := surfaceB g) fun ξ hξ => by
      obtain ⟨v, hv, hv'⟩ := exists_surfaceCocycle ξ hξ
      rw [← h v hv, handleSum_cup hB hu hv]
      exact Finset.sum_congr rfl fun i _ => by rw [(hv' i).1, (hv' i).2]
  exact ⟨z, congrFun (surfaceCocycle_ext hu (fun x y => by
    simp only [map_mul, Module.End.mul_apply, map_sub]
    abel) hz)⟩

end Goldman
