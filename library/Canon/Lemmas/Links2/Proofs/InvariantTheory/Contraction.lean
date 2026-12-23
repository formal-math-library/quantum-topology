import Canon.Lemmas.InvariantTheory.PairingInvariants
import Canon.Published2.InvariantTheory.Contraction

/-!
# Complete contractions in coordinates

A basis `b` of a module turns a bilinear form `B` into a matrix `ω` and a multilinear form into an
array.  The official complete contractions of `B` become the pairing tensors of `ω`.  The official
notion takes the smaller point of each pair first, the pairing tensors take the points of a pair in
any order.  So the pairing tensors are the contractions for all orders of the points, and for one
order their spans agree exactly when the transpose of `ω` is a multiple of `ω`, as for a symmetric
and an alternating form.

## Main results

* `Published2.Links.InvariantTheory.exists_contraction_eq_pairTensor`
* `Published2.Links.InvariantTheory.exists_pairTensor_eq_contraction`
* `Published2.Links.InvariantTheory.pairSpan_eq_iSup`
* `Published2.Links.InvariantTheory.pairSpan_eq_iff`
-/

open Published2.InvariantTheory Function

namespace Published2.Links.InvariantTheory

variable {ι : Type} {h : ℕ}

/-- The matching of a division of the points into pairs of a first and a second point. -/
def matching (e : Fin h ⊕ Fin h ≃ ι) : PerfectMatching ι where
  partner x := e (e.symm x).swap
  involutive x := by simp
  partner_ne x hx := by
    rw [← Equiv.eq_symm_apply] at hx
    rcases h' : e.symm x with a | a <;> simp [h'] at hx

@[simp]
theorem matching_partner_apply (e : Fin h ⊕ Fin h ≃ ι) (a : Fin h ⊕ Fin h) :
    (matching e).partner (e a) = e a.swap := by
  simp [matching]

/-- Every matching comes from such a division, with the smaller point of each pair first. -/
theorem exists_matching_eq [LinearOrder ι] [Finite ι] (σ : PerfectMatching ι) :
    ∃ (h : ℕ) (e : Fin h ⊕ Fin h ≃ ι), (∀ a, e (.inl a) < e (.inr a)) ∧ matching e = σ := by
  have hσ := σ.involutive
  obtain ⟨h, ⟨f⟩⟩ := Finite.exists_equiv_fin {x // x < σ.partner x}
  have hf : ∀ a, (f.symm a).1 < σ.partner (f.symm a) := fun a => (f.symm a).2
  have hbij : Bijective (Sum.elim (fun a => (f.symm a).1) fun a => σ.partner (f.symm a)) := by
    constructor
    · rintro (a | a) (a' | a') haa' <;> simp only [Sum.elim_inl, Sum.elim_inr] at haa'
      · rw [f.symm.injective (Subtype.ext haa')]
      · have h1 := hf a
        rw [haa', hσ] at h1
        exact (lt_asymm h1 (hf a')).elim
      · have h1 := hf a'
        rw [← haa', hσ] at h1
        exact (lt_asymm h1 (hf a)).elim
      · rw [f.symm.injective (Subtype.ext (hσ.injective haa'))]
    · intro x
      rcases lt_or_gt_of_ne (σ.partner_ne x) with hx | hx
      · exact ⟨.inr (f ⟨σ.partner x, by rwa [hσ x]⟩), by simp [hσ x]⟩
      · exact ⟨.inl (f ⟨x, hx⟩), by simp⟩
  refine ⟨h, Equiv.ofBijective _ hbij, hf, PerfectMatching.ext (funext fun x => ?_)⟩
  obtain ⟨a | a, rfl⟩ := (Equiv.ofBijective _ hbij).surjective x
  · rw [matching_partner_apply]
    rfl
  · rw [matching_partner_apply]
    exact (hσ _).symm

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {d : Type}

/-- The array of the values of a multilinear form on some vectors. -/
def values (ι : Type) (b : d → M) : MultilinearMap R (fun _ : ι => M) R →ₗ[R] (ι → d) → R where
  toFun f i := f fun x => b (i x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- A multilinear form is known from its values on a basis. -/
theorem values_injective [Finite ι] (b : Module.Basis d R M) : Injective (values (R := R) ι b) :=
  fun _ _ h => Module.Basis.ext_multilinear (fun _ => b) fun i => congrFun h i

variable [Fintype ι] (B : LinearMap.BilinForm R M) (b : d → M)

/-- The value of a contraction on vectors of the family `b`, as a product over the pairs. -/
theorem values_contraction [LinearOrder ι] (e : Fin h ⊕ Fin h ≃ ι) (i : ι → d) :
    values ι b (contraction B (matching e)) i = ∏ a, if e (.inl a) < e (.inr a) then
      B (b (i (e (.inl a)))) (b (i (e (.inr a)))) else
      B (b (i (e (.inr a)))) (b (i (e (.inl a)))) := by
  change ∏ x with x < (matching e).partner x, B (b (i x)) (b (i ((matching e).partner x))) = _
  rw [Finset.prod_filter, ← Equiv.prod_comp e, Fintype.prod_sum_type, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun a _ => ?_
  have hne : e (.inl a) ≠ e (.inr a) := fun h => by simpa using e.injective h
  rcases lt_or_gt_of_ne hne with h | h <;> simp [h, h.not_gt]

variable {B b} {ω : Matrix d d R} (hω : ∀ a c, B (b a) (b c) = ω a c)
include hω

/-- If the first point of each pair is the smaller one, the contraction is the pairing tensor. -/
theorem values_contraction_of_lt [LinearOrder ι] {e : Fin h ⊕ Fin h ≃ ι}
    (he : ∀ a, e (.inl a) < e (.inr a)) :
    values ι b (contraction B (matching e)) = _root_.InvariantTheory.pairTensor ω e := by
  ext i
  rw [values_contraction]
  exact Finset.prod_congr rfl fun a _ => by rw [if_pos (he a), hω]

/-- **Each pairing tensor is a complete contraction** for a suitable order of the points.  Here `ω`
is the matrix of the bilinear form `B` on the vectors `b`. -/
theorem exists_contraction_eq_pairTensor (e : Fin h ⊕ Fin h ≃ ι) :
    ∃ (_ : LinearOrder ι) (σ : PerfectMatching ι),
      values ι b (contraction B σ) = _root_.InvariantTheory.pairTensor ω e := by
  let := LinearOrder.lift' (toLex ∘ e.symm) (toLex.injective.comp e.symm.injective)
  refine ⟨this, matching e, values_contraction_of_lt hω fun a => ?_⟩
  change toLex (e.symm (e _)) < toLex (e.symm (e _))
  simp

/-- **Each complete contraction is a pairing tensor**, for every order of the points. -/
theorem exists_pairTensor_eq_contraction [LinearOrder ι] (σ : PerfectMatching ι) :
    ∃ (h : ℕ) (e : Fin h ⊕ Fin h ≃ ι),
      values ι b (contraction B σ) = _root_.InvariantTheory.pairTensor ω e := by
  obtain ⟨h, e, he, rfl⟩ := exists_matching_eq σ
  exact ⟨h, e, values_contraction_of_lt hω he⟩

/-- **The span of the pairing tensors** is the sum of the official spans of the complete
contractions for all orders of the points. -/
theorem pairSpan_eq_iSup : _root_.InvariantTheory.pairSpan ω ι =
    ⨆ _ : LinearOrder ι, (contractionSpan B ι).map (values ι b) := by
  refine le_antisymm (Submodule.span_le.2 ?_) (iSup_le fun o => ?_)
  · rintro _ ⟨h, e, rfl⟩
    obtain ⟨o, σ, hσ⟩ := exists_contraction_eq_pairTensor hω e
    exact hσ ▸ le_iSup (fun _ : LinearOrder ι => (contractionSpan B ι).map (values ι b)) o
      (Submodule.mem_map_of_mem (Submodule.subset_span ⟨σ, rfl⟩))
  · rw [contractionSpan, Submodule.map_span_le]
    rintro _ ⟨σ, rfl⟩
    obtain ⟨h, e, he⟩ := exists_pairTensor_eq_contraction hω σ
    exact he ▸ _root_.InvariantTheory.pairTensor_mem ω e

omit [Fintype ι] in
/-- **For one order of the points the spans agree** exactly when the transpose of the matrix is a
multiple of the matrix. -/
theorem pairSpan_eq_iff : (∀ n, _root_.InvariantTheory.pairSpan ω (Fin n) =
    (contractionSpan B (Fin n)).map (values (Fin n) b)) ↔ ∃ c : R, ω.transpose = c • ω := by
  constructor
  · intro h
    have h2 : ∀ f ∈ contractionSpan B (Fin 2), ∃ c : R, ∀ i,
        values (Fin 2) b f i = c * ω (i 0) (i 1) := fun f hf => by
      induction hf using Submodule.span_induction with
      | mem f hf =>
        obtain ⟨σ, rfl⟩ := hf
        have h0 : σ.partner 0 = 1 := (Fin.exists_fin_two.1 ⟨_, rfl⟩).resolve_left (σ.partner_ne 0)
        have h1 : σ.partner 1 = 0 := h0 ▸ σ.involutive 0
        refine ⟨1, fun i => ?_⟩
        change ∏ x with x < σ.partner x, B (b (i x)) (b (i (σ.partner x))) = _
        simp [Finset.prod_filter, h0, h1, hω]
      | zero => exact ⟨0, fun i => by simp⟩
      | add f g _ _ hf hg =>
        obtain ⟨c, hc⟩ := hf
        obtain ⟨c', hc'⟩ := hg
        exact ⟨c + c', fun i => by rw [map_add, Pi.add_apply, hc, hc', add_mul]⟩
      | smul r f _ hf =>
        obtain ⟨c, hc⟩ := hf
        exact ⟨r * c, fun i => by rw [map_smul, Pi.smul_apply, hc, smul_eq_mul, mul_assoc]⟩
    let e : Fin 1 ⊕ Fin 1 ≃ Fin 2 := finSumFinEquiv.trans (Equiv.swap 0 1)
    obtain ⟨f, hf, hfe⟩ := (h 2).le (_root_.InvariantTheory.pairTensor_mem ω e)
    obtain ⟨c, hc⟩ := h2 f hf
    refine ⟨c, Matrix.ext fun x y => ?_⟩
    exact ((Fin.prod_univ_one _).symm.trans (congrFun hfe ![x, y]).symm).trans (hc ![x, y])
  · rintro ⟨c, hc⟩ n
    refine le_antisymm (Submodule.span_le.2 ?_)
      ((le_iSup (fun _ : LinearOrder (Fin n) => (contractionSpan B (Fin n)).map
        (values (Fin n) b)) inferInstance).trans_eq (pairSpan_eq_iSup hω).symm)
    rintro _ ⟨h, e, rfl⟩
    have : _root_.InvariantTheory.pairTensor ω e =
        (∏ a, if e (.inl a) < e (.inr a) then 1 else c) •
          values (Fin n) b (contraction B (matching e)) := funext fun i => by
      rw [Pi.smul_apply, values_contraction, smul_eq_mul, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun a _ => ?_
      split_ifs
      · rw [one_mul, hω]
      · rw [hω]
        exact congrFun (congrFun hc _) _
    exact this ▸ Submodule.smul_mem _ _ (Submodule.mem_map_of_mem (Submodule.subset_span ⟨_, rfl⟩))

end Published2.Links.InvariantTheory
