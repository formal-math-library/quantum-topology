import Canon.KLR.TensorProductTotal
import Canon.Lemmas.KLR.TensorProductAlgebra
import Mathlib.Data.Finsupp.Multiset
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.LinearAlgebra.Pi

/-!
# Lemmas on the algebra `T^λ` of all blocks and its subalgebras `T^λ_n`, `T^λ_α`

* `T^λ` is the direct sum of its blocks: an element is the sum of its components, and `T^λ` is
  the sum of the images of the blocks.
* The subalgebras `T^λ_n`: membership of an element of one block, products, and their sum.
* The subalgebras `T^λ_α`: the same, the comparison with `T^λ_n`, and the case of linearly
  independent simple roots, where `T^λ_α` is a single block.
-/

universe u v w

namespace KLR

namespace TensorProductAlgebra

variable {I : Type u} {k : Type v} [CommRing k] (Q : I → I → MvPolynomial (Fin 2) k) {l : ℕ}
  (lam : Fin l → I → ℕ)

/-- A family lies in `T^λ` exactly when finitely many of its components are not zero. -/
theorem mem_total_iff {x : ∀ ν : Multiset I, TensorProductAlgebra Q lam ν} :
    x ∈ total Q lam ↔ {ν | x ν ≠ 0}.Finite :=
  Iff.rfl

/-- A family lies in `T^λ_n` exactly when it lies in `T^λ` and its components in the blocks of
the multisets with a number of elements other than `n` vanish. -/
theorem mem_strandPart_iff {x : ∀ ν : Multiset I, TensorProductAlgebra Q lam ν} {n : ℕ} :
    x ∈ strandPart Q lam n ↔
      x ∈ total Q lam ∧ ∀ ν : Multiset I, Multiset.card ν ≠ n → x ν = 0 :=
  Iff.rfl

/-- `T^λ_n` is contained in `T^λ`. -/
theorem strandPart_le_total (n : ℕ) : strandPart Q lam n ≤ total Q lam :=
  fun _ h => h.1

/-- The product of an element of `T^λ_n` and an element of `T^λ_m` is zero for `n ≠ m`. -/
theorem mul_eq_zero_of_mem_strandPart {x y : ∀ ν : Multiset I, TensorProductAlgebra Q lam ν}
    {n m : ℕ} (h : n ≠ m) (hx : x ∈ strandPart Q lam n) (hy : y ∈ strandPart Q lam m) :
    x * y = 0 := by
  funext ν
  rw [Pi.mul_apply, Pi.zero_apply]
  by_cases hν : Multiset.card ν = n
  · rw [hy.2 ν (fun h' => h (hν.symm.trans h')), mul_zero]
  · rw [hx.2 ν hν, zero_mul]

/-- `T^λ_n` is a left ideal of the product of the blocks: it absorbs multiplication from the
left by elements of `T^λ`. -/
theorem mul_mem_strandPart_of_mem_right {x y : ∀ ν : Multiset I, TensorProductAlgebra Q lam ν}
    {n : ℕ} (hx : x ∈ total Q lam) (hy : y ∈ strandPart Q lam n) : x * y ∈ strandPart Q lam n :=
  ⟨mul_mem hx hy.1, fun ν hν => by rw [Pi.mul_apply, hy.2 ν hν, mul_zero]⟩

/-- `T^λ_n` absorbs multiplication from the right by elements of `T^λ`. -/
theorem mul_mem_strandPart_of_mem_left {x y : ∀ ν : Multiset I, TensorProductAlgebra Q lam ν}
    {n : ℕ} (hx : x ∈ strandPart Q lam n) (hy : y ∈ total Q lam) : x * y ∈ strandPart Q lam n :=
  ⟨mul_mem hx.1 hy, fun ν hν => by rw [Pi.mul_apply, hx.2 ν hν, zero_mul]⟩

/-- The subalgebras `T^λ_n` and `T^λ_m` meet in zero for `n ≠ m`. -/
theorem eq_zero_of_mem_strandPart_of_mem_strandPart
    {x : ∀ ν : Multiset I, TensorProductAlgebra Q lam ν} {n m : ℕ} (h : n ≠ m)
    (hx : x ∈ strandPart Q lam n) (hx' : x ∈ strandPart Q lam m) : x = 0 := by
  funext ν
  by_cases hν : Multiset.card ν = n
  · exact hx'.2 ν (fun h' => h (hν.symm.trans h'))
  · exact hx.2 ν hν

section Single

variable [DecidableEq I]

/-- The family with the component `x` in the block of `ν` and zero elsewhere lies in `T^λ`. -/
theorem single_mem_total (ν : Multiset I) (x : TensorProductAlgebra Q lam ν) :
    Pi.single ν x ∈ total Q lam :=
  (Set.finite_singleton ν).subset fun μ hμ => by
    by_contra h
    exact hμ (Pi.single_eq_of_ne h x)

/-- Elements of different blocks have product zero in `T^λ`. -/
theorem single_mul_single_of_ne {ν μ : Multiset I} (h : ν ≠ μ)
    (x : TensorProductAlgebra Q lam ν) (y : TensorProductAlgebra Q lam μ) :
    (Pi.single ν x * Pi.single μ y : ∀ ν : Multiset I, TensorProductAlgebra Q lam ν) = 0 := by
  funext ρ
  rw [Pi.mul_apply, Pi.zero_apply]
  by_cases hρ : ρ = ν
  · rw [Pi.single_eq_of_ne (fun h' => h (hρ.symm.trans h')) y, mul_zero]
  · rw [Pi.single_eq_of_ne hρ x, zero_mul]

/-- An element of `T^λ` is the sum of its components. -/
theorem eq_sum_single {x : ∀ ν : Multiset I, TensorProductAlgebra Q lam ν}
    (hx : x ∈ total Q lam) :
    x = ∑ ν ∈ Set.Finite.toFinset hx, Pi.single ν (x ν) := by
  funext μ
  rw [Finset.sum_apply]
  by_cases hμ : x μ = 0
  · rw [hμ]
    refine (Finset.sum_eq_zero fun ν hν => ?_).symm
    have h : μ ≠ ν := fun h => ((Set.Finite.mem_toFinset hx).1 hν) (h ▸ hμ)
    exact Pi.single_eq_of_ne h _
  · rw [Finset.sum_eq_single μ (fun ν _ hν => Pi.single_eq_of_ne (Ne.symm hν) _)
      (fun h => absurd ((Set.Finite.mem_toFinset hx).2 hμ) h), Pi.single_eq_same]

/-- `T^λ` is the sum of its blocks. -/
theorem toSubmodule_total_eq_iSup :
    (total Q lam).toSubmodule =
      ⨆ ν : Multiset I, LinearMap.range
        (LinearMap.single k (fun ν : Multiset I => TensorProductAlgebra Q lam ν) ν) := by
  refine le_antisymm (fun x hx => ?_) (iSup_le fun ν => ?_)
  · have hx' : x ∈ total Q lam := hx
    rw [eq_sum_single Q lam hx']
    exact Submodule.sum_mem _ fun ν _ =>
      Submodule.mem_iSup_of_mem ν ⟨x ν, rfl⟩
  · rintro _ ⟨x, rfl⟩
    exact single_mem_total Q lam ν x

/-- An element of the block of `ν` lies in `T^λ_n` exactly when `ν` has `n` elements, or the
element is zero. -/
theorem single_mem_strandPart_iff {ν : Multiset I} {x : TensorProductAlgebra Q lam ν} {n : ℕ} :
    Pi.single ν x ∈ strandPart Q lam n ↔ Multiset.card ν = n ∨ x = 0 := by
  constructor
  · intro h
    by_cases hν : Multiset.card ν = n
    · exact Or.inl hν
    · refine Or.inr ?_
      have := h.2 ν hν
      rwa [Pi.single_eq_same] at this
  · rintro (h | h)
    · refine ⟨single_mem_total Q lam ν x, fun μ hμ => Pi.single_eq_of_ne (fun h' => hμ ?_) x⟩
      rw [h', h]
    · rw [h, Pi.single_zero]
      exact zero_mem _

/-- `T^λ_n` is the sum of the blocks of the multisets with `n` elements. -/
theorem toSubmodule_strandPart_eq_iSup (n : ℕ) :
    (strandPart Q lam n).toSubmodule =
      ⨆ (ν : Multiset I) (_ : Multiset.card ν = n), LinearMap.range
        (LinearMap.single k (fun ν : Multiset I => TensorProductAlgebra Q lam ν) ν) := by
  refine le_antisymm (fun x hx => ?_) (iSup₂_le fun ν hν => ?_)
  · have hx' : x ∈ strandPart Q lam n := hx
    rw [eq_sum_single Q lam hx'.1]
    refine Submodule.sum_mem _ fun ν _ => ?_
    by_cases hν : Multiset.card ν = n
    · exact Submodule.mem_iSup_of_mem ν (Submodule.mem_iSup_of_mem hν ⟨x ν, rfl⟩)
    · rw [hx'.2 ν hν, Pi.single_zero]
      exact zero_mem _
  · rintro _ ⟨x, rfl⟩
    exact (single_mem_strandPart_iff Q lam).2 (Or.inl hν)

/-- `T^λ` is the sum of the subalgebras `T^λ_n`. -/
theorem iSup_toSubmodule_strandPart :
    ⨆ n : ℕ, (strandPart Q lam n).toSubmodule = (total Q lam).toSubmodule := by
  refine le_antisymm (iSup_le fun n => fun x hx => (strandPart_le_total Q lam n) hx)
    (fun x hx => ?_)
  have hx' : x ∈ total Q lam := hx
  rw [eq_sum_single Q lam hx']
  exact Submodule.sum_mem _ fun ν _ => Submodule.mem_iSup_of_mem (Multiset.card ν)
    ((single_mem_strandPart_iff Q lam).2 (Or.inl rfl))

end Single

section Weight

variable {X : Type w} [AddCommGroup X] {C : QuantumGroup.CartanDatum I}
  (W : QuantumGroup.WeightLattice C X) (lam : Fin l → X)

/-- A family lies in `T^λ_α` exactly when it lies in `T^λ` and its components in the blocks of
weight other than `α` vanish. -/
theorem mem_weightPart_iff {α : X}
    {x : ∀ ν : Multiset I, TensorProductAlgebra Q (fun m i => (W.coroot i (lam m)).toNat) ν} :
    x ∈ weightPart W Q lam α ↔ x ∈ total Q (fun m i => (W.coroot i (lam m)).toNat) ∧
      ∀ ν : Multiset I, ∑ m, lam m - (ν.map W.root).sum ≠ α → x ν = 0 :=
  Iff.rfl

/-- `T^λ_α` is contained in `T^λ`. -/
theorem weightPart_le_total (α : X) :
    weightPart W Q lam α ≤ total Q (fun m i => (W.coroot i (lam m)).toNat) :=
  fun _ h => h.1

/-- The product of an element of `T^λ_α` and an element of `T^λ_β` is zero for `α ≠ β`. -/
theorem mul_eq_zero_of_mem_weightPart {α β : X} (h : α ≠ β)
    {x y : ∀ ν : Multiset I, TensorProductAlgebra Q (fun m i => (W.coroot i (lam m)).toNat) ν}
    (hx : x ∈ weightPart W Q lam α) (hy : y ∈ weightPart W Q lam β) : x * y = 0 := by
  funext ν
  rw [Pi.mul_apply, Pi.zero_apply]
  by_cases hν : ∑ m, lam m - (ν.map W.root).sum = α
  · rw [hy.2 ν (fun h' => h (hν.symm.trans h')), mul_zero]
  · rw [hx.2 ν hν, zero_mul]

/-- If all blocks of weight `α` have `n` black strands, `T^λ_α` is contained in `T^λ_n`. -/
theorem weightPart_le_strandPart {α : X} {n : ℕ}
    (h : ∀ ν : Multiset I, ∑ m, lam m - (ν.map W.root).sum = α → Multiset.card ν = n) :
    weightPart W Q lam α ≤ strandPart Q (fun m i => (W.coroot i (lam m)).toNat) n :=
  fun _ hx => ⟨hx.1, fun ν hν => hx.2 ν fun h' => hν (h ν h')⟩

/-- If all blocks with `n` black strands have weight `α`, `T^λ_n` is contained in `T^λ_α`. -/
theorem strandPart_le_weightPart {α : X} {n : ℕ}
    (h : ∀ ν : Multiset I, Multiset.card ν = n → ∑ m, lam m - (ν.map W.root).sum = α) :
    strandPart Q (fun m i => (W.coroot i (lam m)).toNat) n ≤ weightPart W Q lam α :=
  fun _ hx => ⟨hx.1, fun ν hν => hx.2 ν fun h' => hν (h ν h')⟩

variable [DecidableEq I]

/-- An element of the block of `ν` lies in `T^λ_α` exactly when the block has weight `α`, that
is `λ₁ + ⋯ + λ_ℓ - ∑_{i ∈ ν} α_i = α`, or the element is zero. -/
theorem single_mem_weightPart_iff {ν : Multiset I} {α : X}
    {x : TensorProductAlgebra Q (fun m i => (W.coroot i (lam m)).toNat) ν} :
    Pi.single ν x ∈ weightPart W Q lam α ↔
      ∑ m, lam m - (ν.map W.root).sum = α ∨ x = 0 := by
  constructor
  · intro h
    by_cases hν : ∑ m, lam m - (ν.map W.root).sum = α
    · exact Or.inl hν
    · refine Or.inr ?_
      have := h.2 ν hν
      rwa [Pi.single_eq_same] at this
  · rintro (h | h)
    · refine ⟨single_mem_total Q _ ν x, fun μ hμ => Pi.single_eq_of_ne (fun h' => hμ ?_) x⟩
      rw [h', h]
    · rw [h, Pi.single_zero]
      exact zero_mem _

/-- `T^λ` is the sum of the subalgebras `T^λ_α`. -/
theorem iSup_toSubmodule_weightPart :
    ⨆ α : X, (weightPart W Q lam α).toSubmodule =
      (total Q (fun m i => (W.coroot i (lam m)).toNat)).toSubmodule := by
  refine le_antisymm (iSup_le fun α => fun x hx => (weightPart_le_total Q W lam α) hx)
    (fun x hx => ?_)
  have hx' : x ∈ total Q (fun m i => (W.coroot i (lam m)).toNat) := hx
  rw [eq_sum_single Q _ hx']
  exact Submodule.sum_mem _ fun ν _ =>
    Submodule.mem_iSup_of_mem (∑ m, lam m - (ν.map W.root).sum)
      ((single_mem_weightPart_iff Q W lam).2 (Or.inl rfl))

/-- `T^λ_α` is the sum of the blocks of weight `α`. -/
theorem toSubmodule_weightPart_eq_iSup (α : X) :
    (weightPart W Q lam α).toSubmodule =
      ⨆ (ν : Multiset I) (_ : ∑ m, lam m - (ν.map W.root).sum = α), LinearMap.range
        (LinearMap.single k
          (fun ν : Multiset I =>
            TensorProductAlgebra Q (fun m i => (W.coroot i (lam m)).toNat) ν) ν) := by
  refine le_antisymm (fun x hx => ?_) (iSup₂_le fun ν hν => ?_)
  · have hx' : x ∈ weightPart W Q lam α := hx
    rw [eq_sum_single Q _ hx'.1]
    refine Submodule.sum_mem _ fun ν _ => ?_
    by_cases hν : ∑ m, lam m - (ν.map W.root).sum = α
    · exact Submodule.mem_iSup_of_mem ν (Submodule.mem_iSup_of_mem hν ⟨x ν, rfl⟩)
    · rw [hx'.2 ν hν, Pi.single_zero]
      exact zero_mem _
  · rintro _ ⟨x, rfl⟩
    exact (single_mem_weightPart_iff Q W lam).2 (Or.inl hν)

/-- For linearly independent simple roots, a multiset of labels is determined by the sum of the
simple roots of its elements. -/
theorem sum_map_root_injective (hW : LinearIndependent ℤ W.root) :
    Function.Injective fun ν : Multiset I => (ν.map W.root).sum := by
  have h1 : ∀ ν : Multiset I, (ν.map W.root).sum =
      Finsupp.linearCombination ℤ W.root
        (Finsupp.mapRange.addMonoidHom (Nat.castAddMonoidHom ℤ) (Multiset.toFinsupp ν)) := by
    intro ν
    have h2 : (Multiset.sumAddMonoidHom.comp (Multiset.mapAddMonoidHom W.root) :
        Multiset I →+ X) =
        ((Finsupp.linearCombination ℤ W.root).toAddMonoidHom.comp
          (Finsupp.mapRange.addMonoidHom (Nat.castAddMonoidHom ℤ))).comp
          (Multiset.toFinsupp : Multiset I ≃+ (I →₀ ℕ)).toAddMonoidHom := by
      refine Multiset.addHom_ext fun i => ?_
      simp
    exact DFunLike.congr_fun h2 ν
  intro ν μ h
  beta_reduce at h
  rw [h1, h1] at h
  have h3 := hW h
  have h4 : Multiset.toFinsupp ν = Multiset.toFinsupp μ := by
    ext i
    have := DFunLike.congr_fun h3 i
    simpa using this
  exact Multiset.toFinsupp.injective h4

/-- For linearly independent simple roots, `T^λ_α` for the weight `α` of the block of `ν` is
that block alone. -/
theorem toSubmodule_weightPart_eq_range_single (hW : LinearIndependent ℤ W.root)
    (ν : Multiset I) :
    (weightPart W Q lam (∑ m, lam m - (ν.map W.root).sum)).toSubmodule =
      LinearMap.range (LinearMap.single k
        (fun ν : Multiset I =>
          TensorProductAlgebra Q (fun m i => (W.coroot i (lam m)).toNat) ν) ν) := by
  rw [toSubmodule_weightPart_eq_iSup]
  refine le_antisymm (iSup₂_le fun μ hμ => ?_) (le_iSup₂_of_le ν rfl le_rfl)
  have h : μ = ν := sum_map_root_injective W hW (sub_right_injective hμ)
  rw [h]

end Weight

end TensorProductAlgebra

end KLR
