/-
Forms on a curve with two branches as pairings with values in forms at the other points.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Glueing.Branches
import Canon.Lemmas.FurtherProofs.LevelVacua.Glueing.Leading

/-!
# Independence of vacua at two branches

A vacuum of a curve takes tensors of the modules at two of its points to forms at the other points.
When each of the two points shares its component with another one and the labels at the first
differ, the values of vacua at non-zero tensors are independent.

## Main results

* `LevelVacua.eq_zero_of_sum_branchForm`.
-/

noncomputable section

open scoped TensorProduct
open CFT CFT.Propagation LieAlgebra LieAlgebra.AffineLaurent FarTopology.ConformalBlocks

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LevelVacua

section Bounded

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] {κ : LinearMap.BilinForm ℂ g}
  {hκ : κ.lieInvariant g} {hκs : κ.IsSymm} {ℓ : ℂ} {M M' : Type*} [AddCommGroup M] [Module ℂ M]
  [AddCommGroup M'] [Module ℂ M']

/-- The vectors killed by the loops of order at least `N`. -/
def orderSpace (ρ : LevelModule hκ hκs ℓ M) (N : ℤ) : Submodule ℂ M :=
  ⨅ p : {f // VanishesBelow N f} × g, LinearMap.ker (op ρ p.1.1 p.2)

theorem mem_orderSpace {ρ : LevelModule hκ hκs ℓ M} {N : ℤ} {m : M} :
    m ∈ orderSpace ρ N ↔ ∀ f, VanishesBelow N f → ∀ x, op ρ f x m = 0 := by
  simp [orderSpace]

theorem exists_mem_range_map_orderSpace {ρ : LevelModule hκ hκs ℓ M} (hρ : IsSmoothModule ρ)
    {ρ' : LevelModule hκ hκs ℓ M'} (hρ' : IsSmoothModule ρ') (t : M ⊗[ℂ] M') :
    ∃ N₀, ∀ N, N₀ ≤ N → t ∈ LinearMap.range
      (TensorProduct.map (orderSpace ρ N).subtype (orderSpace ρ' N).subtype) := by
  induction t with
  | zero => exact ⟨0, fun _ _ => zero_mem _⟩
  | add x y hx hy =>
    obtain ⟨N, hN⟩ := hx
    obtain ⟨N', hN'⟩ := hy
    exact ⟨max N N', fun n hn => add_mem (hN n (le_of_max_le_left hn))
      (hN' n (le_of_max_le_right hn))⟩
  | tmul m m' =>
    obtain ⟨N, hN⟩ := hρ m
    obtain ⟨N', hN'⟩ := hρ' m'
    exact ⟨max N N', fun n hn => ⟨
      ⟨m, mem_orderSpace.2 fun f hf x => hN f x fun k hk => hf k (by omega)⟩ ⊗ₜ
        ⟨m', mem_orderSpace.2 fun f hf x => hN' f x fun k hk => hf k (by omega)⟩, rfl⟩⟩

end Bounded

section Operators

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

theorem sum_comp_eq_zero {α : Type*} {s : Finset α} {f : α → Module.Dual ℂ V}
    (h : ∑ a ∈ s, f a = 0) (T : Module.End ℂ V) : ∑ a ∈ s, f a ∘ₗ T = 0 :=
  LinearMap.ext fun v => by simpa [LinearMap.sum_apply] using LinearMap.congr_fun h (T v)

variable {M M' : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup M'] [Module ℂ M']
  {G : M ⊗[ℂ] M' →ₗ[ℂ] Module.Dual ℂ V} {S : Submodule ℂ M} {S' : Submodule ℂ M'}
  {T : Module.End ℂ V} {t : M ⊗[ℂ] M'}
  (ht : t ∈ LinearMap.range (TensorProduct.map S.subtype S'.subtype))

include ht

theorem apply_rTensor_eq_comp {A : Module.End ℂ M}
    (h : ∀ m ∈ S, ∀ m' ∈ S', G (A m ⊗ₜ m') = G (m ⊗ₜ m') ∘ₗ T) :
    G (A.rTensor M' t) = G t ∘ₗ T := by
  obtain ⟨t, rfl⟩ := ht
  induction t with
  | zero => simp
  | add p q hp hq => simp only [map_add, LinearMap.add_comp, hp, hq]
  | tmul m m' => exact h m m.2 m' m'.2

theorem apply_lTensor_eq_comp {A : Module.End ℂ M'}
    (h : ∀ m ∈ S, ∀ m' ∈ S', G (m ⊗ₜ A m') = G (m ⊗ₜ m') ∘ₗ T) :
    G (A.lTensor M t) = G t ∘ₗ T := by
  obtain ⟨t, rfl⟩ := ht
  induction t with
  | zero => simp
  | add p q hp hq => simp only [map_add, LinearMap.add_comp, hp, hq]
  | tmul m m' => exact h m m.2 m' m'.2

end Operators

variable {D : LevelData} {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
  [CompactSpace X] {ι : Type*} [Fintype ι] [DecidableEq ι] {α : Type*}
  {lab : α → Option (Option ι) → D.Label} {W : ι → Type*} [∀ i, AddCommGroup (W i)]
  [∀ i, Module ℂ (W i)] {τ : ∀ i, D.datum.LevelModule (D.level : ℂ) (W i)}
  (Q : InsertionData X (Option (Option ι)))
  (ha : ∃ i, Q.point (some (some i)) ∈ connectedComponent (Q.point (some none)))
  (hb : ∃ i, Q.point (some (some i)) ∈ connectedComponent (Q.point none))
  (e : ∀ a i, D.module (lab a (some (some i))) ≃ₗ[ℂ] W i)
  (he : ∀ a i u w, e a i ((D.rep (lab a (some (some i)))).toLieHom u w) =
    (τ i).toLieHom u (e a i w))
  (φ : ∀ a, Module.Dual ℂ (⨂[ℂ] j, D.module (lab a j)))
  (hφ : ∀ a, φ a ∈ (conformalRelations Q fun j => D.rep (lab a j)).dualAnnihilator)

include ha hb he hφ

/-- The loops at the branches preserve the relations between the values of vacua. -/
theorem preservesRelations_branchForm :
    PreservesRelations fun a => branchForm (φ a) (e a) := fun s c x u hu => by
  choose N hN using fun a => exists_mem_range_map_orderSpace
    (D.isSmoothModule_rep (lab a (some none))) (D.isSmoothModule_rep (lab a none)) (u a)
  obtain ⟨n, hn⟩ := (s.image N).bddAbove
  obtain ⟨T, hT⟩ := exists_branchForm_op τ Q ha hb n c 0 x
  obtain ⟨T', hT'⟩ := exists_branchForm_op τ Q ha hb n 0 c x
  have hmem := fun a has => hN a n (hn (Finset.mem_coe.2 (Finset.mem_image_of_mem N has)))
  refine ⟨(Finset.sum_congr rfl fun a has => apply_rTensor_eq_comp (hmem a has)
      fun m hm m' hm' => ?_).trans (sum_comp_eq_zero hu T),
    (Finset.sum_congr rfl fun a has => apply_lTensor_eq_comp (hmem a has)
      fun m hm m' hm' => ?_).trans (sum_comp_eq_zero hu T')⟩
  · have h := hT (fun j => D.rep (lab a j)) (e a) (he a) (φ a) (hφ a) m m' (mem_orderSpace.1 hm)
      (mem_orderSpace.1 hm')
    simpa only [op, TensorProduct.zero_tmul, map_zero, LinearMap.zero_apply,
      TensorProduct.tmul_zero, add_zero] using h
  · have h := hT' (fun j => D.rep (lab a j)) (e a) (he a) (φ a) (hφ a) m m' (mem_orderSpace.1 hm)
      (mem_orderSpace.1 hm')
    simpa only [op, TensorProduct.zero_tmul, map_zero, LinearMap.zero_apply, zero_add] using h

/-- **Independence of vacua at two branches.**  Let each branch share its component with another
point and let the labels at the first branch differ.  If the sum of the values of vacua at
non-zero tensors of the modules at the branches vanishes, the vacua vanish. -/
theorem eq_zero_of_sum_branchForm (hlab : Function.Injective fun a => lab a (some none))
    (s : Finset α) (z : ∀ a, D.module (lab a (some none)) ⊗[ℂ] D.module (lab a none))
    (hz : ∀ a ∈ s, z a ≠ 0) (h : ∑ a ∈ s, branchForm (φ a) (e a) (z a) = 0) :
    ∀ a ∈ s, φ a = 0 := by
  intro a has
  have h0 := eq_zero_of_sum_pairing (preservesRelations_branchForm Q ha hb e he φ hφ) hlab s z hz h
    a has
  refine ext_insertNone fun m' t => ?_
  suffices h1 : φ a ∘ₗ insertNone m' = 0 from LinearMap.congr_fun h1 t
  refine ext_insertNone (H := fun j => D.module (lab a (some j))) fun m t => ?_
  have h1 := LinearMap.congr_fun (LinearMap.congr_fun h0 (m ⊗ₜ m'))
    (PiTensorProduct.congr (e a) t)
  rw [branchForm_apply, LinearEquiv.symm_apply_apply] at h1
  exact h1

end LevelVacua

end
