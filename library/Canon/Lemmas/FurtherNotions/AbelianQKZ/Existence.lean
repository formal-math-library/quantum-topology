/-
Products of solutions on two factors as solutions on a tensor product of several modules.
-/
import Canon.Lemmas.FurtherNotions.AbelianQKZ.Products
import Canon.Lemmas.FurtherNotions.AbelianQKZ.Uniqueness

/-!
# Solutions on several factors from solutions on two factors

Let `f i j`, for indices `i < j`, be functions of one variable with values in the endomorphisms of
`V i ⊗ V j`, built from commuting operators on the single factors.  The product of the operators
`f i j (s i - s j)` on `⨂ V k` solves the system of difference equations in the variables `s k`
whose coefficients are the products of those of the `f i j`, and its asymptotics are the products of
theirs.

## Main definitions

* `AbelianQKZ.productSolution`: the product over all pairs.

## Main results

* `AbelianQKZ.ae_productSolution_add_single`: the system of equations.
* `AbelianQKZ.tendsto_productSolution`: the asymptotics on tensors of common eigenvectors.
-/

open Filter Finset Function MeasureTheory Module PiTensorProduct Topology TensorProduct
open scoped IsMulCommutative

noncomputable section

namespace FurtherNotions.AbelianQKZ

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {V : ι → Type*} [∀ k, AddCommGroup (V k)]
  [∀ k, Module ℂ (V k)] {S : ∀ k, Set (End ℂ (V k))}

omit [Fintype ι] in
/-- Commuting operators on the factors generate a commutative algebra. -/
theorem isMulCommutative_slotAlgebra (hS : ∀ k, ∀ A ∈ S k, ∀ B ∈ S k, Commute A B) :
    IsMulCommutative (slotAlgebra S) :=
  ⟨⟨fun a b => Subtype.ext (commute_of_mem_slotAlgebra hS a.2 b.2)⟩⟩

open Classical in
variable (S) in
/-- The action on `⨂ V k` of an operator on the factors `i` and `j` that is built from operators on
the single factors (the identity if there is none). -/
def pairElt (i j : ι) (T : End ℂ (V i ⊗[ℂ] V j)) : slotAlgebra S :=
  if h : i ≠ j ∧ T ∈ pairAlgebra S i j then ⟨pairSlot h.1 T, pairSlot_mem_slotAlgebra h.1 h.2⟩
  else 1

omit [Fintype ι] in
/-- An operator built from operators on the single factors acts on the factors `i` and `j`. -/
theorem coe_pairElt {i j : ι} (hij : i ≠ j) {T : End ℂ (V i ⊗[ℂ] V j)}
    (hT : T ∈ pairAlgebra S i j) : (pairElt S i j T : End ℂ (⨂[ℂ] k, V k)) = pairSlot hij T := by
  rw [pairElt, dif_pos ⟨hij, hT⟩]

omit [Fintype ι] in
/-- The action on two factors of a product of operators is the product of their actions. -/
theorem pairElt_mul {i j : ι} (hij : i ≠ j) {T T' : End ℂ (V i ⊗[ℂ] V j)}
    (hT : T ∈ pairAlgebra S i j) (hT' : T' ∈ pairAlgebra S i j) :
    pairElt S i j (T * T') = pairElt S i j T * pairElt S i j T' :=
  Subtype.ext (by
    rw [Subalgebra.coe_mul, coe_pairElt hij hT, coe_pairElt hij hT',
      coe_pairElt hij (mul_mem hT hT'), map_mul])

variable [IsMulCommutative (slotAlgebra S)]

variable (S) in
/-- The product over all pairs `i < j` of the operators `f i j (s i - s j)` on the factors `i` and
`j`. -/
def productSolution (f : ∀ i j, ℂ → End ℂ (V i ⊗[ℂ] V j)) (s : ι → ℂ) : slotAlgebra S :=
  ∏ p ∈ pairs ι, pairElt S p.1 p.2 (f p.1 p.2 (s p.1 - s p.2))

/-- **The product over all pairs solves the system.** If the `f i j` solve the difference equations
with coefficients `r i j` outside discrete sets, then for almost every `s`, when `s k` grows by one,
the product of the `f i j (s i - s j)` is multiplied by the `r k j (s k - s j)`, `k < j`, and
divided by the `r j k (s j - s k - 1)`, `j < k`. -/
theorem ae_productSolution_add_single {f r : ∀ i j, ℂ → End ℂ (V i ⊗[ℂ] V j)}
    (hf : ∀ i j, i < j → ∀ z, f i j z ∈ pairAlgebra S i j)
    (hr : ∀ i j, i < j → ∀ z, r i j z ∈ pairAlgebra S i j)
    (h : ∀ i j, i < j → ∀ᶠ z in codiscrete ℂ, f i j (z + 1) = r i j z * f i j z) (k : ι) :
    ∀ᵐ s, (∏ j with j < k, pairElt S j k (r j k (s j - s k - 1))) *
        productSolution S f (s + Pi.single k 1) =
      (∏ j with k < j, pairElt S k j (r k j (s k - s j))) * productSolution S f s := by
  have h₁ : ∀ᵐ s : ι → ℂ, ∀ i j, i < j → f i j (s i - s j + 1) =
      r i j (s i - s j) * f i j (s i - s j) :=
    ae_all_iff.2 fun i => ae_all_iff.2 fun j => eventually_imp_distrib_left.2 fun hij =>
      ae_sub_of_codiscrete (h i j hij) hij.ne
  have h₂ : ∀ᵐ s : ι → ℂ, ∀ i j, i < j → f i j (s i - s j) =
      r i j (s i - s j - 1) * f i j (s i - s j - 1) := by
    refine ae_all_iff.2 fun i => ae_all_iff.2 fun j => eventually_imp_distrib_left.2 fun hij => ?_
    filter_upwards [(measurePreserving_add_right volume
      (-(Pi.single i 1) : ι → ℂ)).quasiMeasurePreserving.ae h₁] with s hs
    have e : (s + -Pi.single i 1 : ι → ℂ) i - (s + -Pi.single i 1 : ι → ℂ) j = s i - s j - 1 := by
      simp [hij.ne']
      ring
    have := hs i j hij
    rwa [e, sub_add_cancel] at this
  filter_upwards [h₁, h₂] with s h₁ h₂
  refine prod_pairs_add_single (fun i j z => pairElt S i j (f i j z))
    (fun i j z => pairElt S i j (r i j z)) s k (fun j hj => ?_) fun j hj => ?_
  · rw [h₁ k j hj, pairElt_mul hj.ne (hr k j hj _) (hf k j hj _)]
  · rw [h₂ j k hj, pairElt_mul hj.ne (hr j k hj _) (hf j k hj _)]

omit [Fintype ι] [IsMulCommutative (slotAlgebra S)] in
/-- The scalar asymptotics of an operator on two factors of a pure tensor are those on the whole
tensor. -/
theorem tendsto_pairSlot {α : Type*} {l : Filter α} {i j : ι} (hij : i ≠ j)
    {T : α → End ℂ (V i ⊗[ℂ] V j)} {c : α → ℂ} {v : ∀ k, V k}
    (h : ∀ φ : Dual ℂ (V i ⊗[ℂ] V j),
      Tendsto (fun a => c a * φ (T a (v i ⊗ₜ v j))) l (𝓝 (φ (v i ⊗ₜ v j))))
    (φ : Dual ℂ (⨂[ℂ] k, V k)) :
    Tendsto (fun a => c a * φ (pairSlot hij (T a) (tprod ℂ v))) l (𝓝 (φ (tprod ℂ v))) := by
  have := h (φ ∘ₗ replacePair hij v)
  simpa only [LinearMap.comp_apply, replacePair_self, ← pairSlot_tprod] using this

/-- **The asymptotics of the product over all pairs.** Let the `f i j (s i - s j)` be asymptotic to
the numbers `(c i j s)⁻¹` on tensors of common eigenvectors of given eigenvalues.  On the tensors of
such eigenvectors the product of all `f i j (s i - s j)` is asymptotic to the product of these
numbers. -/
theorem tendsto_productSolution {α : Type*} [∀ k, FiniteDimensional ℂ (V k)]
    (hSc : ∀ k, ∀ A ∈ S k, ∀ B ∈ S k, Commute A B) {h : ∀ k, α → End ℂ (V k)}
    (hS : ∀ k a, h k a ∈ S k)
    (htop : ∀ k, ⨆ χ : α → ℂ, ⨅ a, (h k a).eigenspace (χ a) = ⊤)
    {f : ∀ i j, ℂ → End ℂ (V i ⊗[ℂ] V j)} (hf : ∀ i j, i < j → ∀ z, f i j z ∈ pairAlgebra S i j)
    {F : Filter (ι → ℂ)} {c : ι → ι → (ι → ℂ) → ℂ} {μ : ι → α → ℂ}
    (hfc : ∀ i j, i < j → ∀ x y, (∀ a, h i a x = μ i a • x) → (∀ a, h j a y = μ j a • y) →
      ∀ φ : Dual ℂ (V i ⊗[ℂ] V j),
        Tendsto (fun s => c i j s * φ (f i j (s i - s j) (x ⊗ₜ y))) F (𝓝 (φ (x ⊗ₜ y))))
    {v : ∀ k, V k} (hv : ∀ k a, h k a (v k) = μ k a • v k) (φ : Dual ℂ (⨂[ℂ] k, V k)) :
    Tendsto (fun s => (∏ p ∈ pairs ι, c p.1 p.2 s) *
      φ ((productSolution S f s : End ℂ (⨂[ℂ] k, V k)) (tprod ℂ v))) F (𝓝 (φ (tprod ℂ v))) := by
  have hslot : ∀ k a, slot k (h k a) ∈ slotAlgebra S := fun k a => slot_mem_slotAlgebra (hS k a)
  have hcomm : ∀ x y : slotAlgebra S, Commute (x : End ℂ (⨂[ℂ] k, V k)) y := fun x y =>
    congrArg Subtype.val (mul_comm x y)
  have hc : ∀ k a b, Commute (h k a) (h k b) := fun k a b => hSc k _ (hS k a) _ (hS k b)
  refine tendsto_prod_apply (W := weightTensors h μ) (slotAlgebra S).val.toMonoidHom (pairs ι)
    (fun p _ s w hw => apply_mem_weightTensors hc htop (fun k a => hcomm _ ⟨_, hslot k a⟩) hw) ?_
    (Submodule.subset_span ⟨v, hv, rfl⟩) φ
  intro p hp w hw φ
  have hp' : p.1 < p.2 := by simpa [pairs] using hp
  refine tendsto_apply_of_mem_weightTensors (fun v hv φ => ?_) hw φ
  refine (tendsto_pairSlot hp'.ne (hfc p.1 p.2 hp' _ _ (hv p.1) (hv p.2)) φ).congr fun s => ?_
  rw [← coe_pairElt hp'.ne (hf _ _ hp' _)]
  rfl

end FurtherNotions.AbelianQKZ
