/-
Induction on non-singular symmetric integer matrices by orthogonal summands.
-/
import Canon.Bridge.Proofs.LinearAlgebra.StableDiagonal
import Canon.Lemmas.FloerTheory.UpperBound.Bordered
import Mathlib.LinearAlgebra.Finsupp.Supported

/-!
# Induction by orthogonal summands

A property of symmetric integer matrices that is blind to the order of the rows, and that holds
for a matrix `A` exactly when it holds for `A` bordered by `A p` and `p A p + c`, holds for every
non-singular one.  Such a bordered matrix is the Gram matrix of a basis with one vector more, the
sum of a combination of the others and a vector of norm `c` orthogonal to them.  In a lattice with
orthogonal vectors of each norm, adding and removing such vectors replaces one vector by its sum
with a combination of the others; so the property holds for all bases of a lattice with an
orthogonal basis, and a non-singular matrix becomes the Gram matrix of one when orthogonal vectors
are added.

## Main results

* `FurtherProofs.SurgeryCounts.forall_of_orthogonal`
-/

open Matrix Submodule FloerTheory.UpperBound

noncomputable section

namespace FurtherProofs.SurgeryCounts

/-- The diagonal form with infinitely many orthogonal vectors of each norm. -/
def form : (ℕ × ℤ →₀ ℤ) →ₗ[ℤ] (ℕ × ℤ →₀ ℤ) →ₗ[ℤ] ℤ :=
  Finsupp.lsum ℤ fun k => LinearMap.toSpanSingleton ℤ _ (k.2 • Finsupp.lapply k)

/-- The form with a multiple of a basis vector reads off a coordinate. -/
theorem form_single (k : ℕ × ℤ) (a : ℤ) (x : ℕ × ℤ →₀ ℤ) :
    form (Finsupp.single k a) x = a * (k.2 * x k) := by
  simp [form]

/-- The form is symmetric. -/
theorem form_comm (x y : ℕ × ℤ →₀ ℤ) : form x y = form y x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x x' h h' => simp [h, h']
  | single k a =>
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add y y' h h' => simp [h, h']
    | single l b =>
      rw [form_single, form_single]
      rcases eq_or_ne k l with rfl | h
      · simp
        ring
      · simp [h, h.symm]

/-- A vector orthogonal to a set is orthogonal to its span. -/
theorem form_eq_zero_of_mem_span {S : Set (ℕ × ℤ →₀ ℤ)} {f x : ℕ × ℤ →₀ ℤ}
    (hf : ∀ y ∈ S, form f y = 0) (hx : x ∈ span ℤ S) : form f x = 0 :=
  (span_le (p := LinearMap.ker (form f))).2 (fun y hy => hf y hy) hx

/-- There is a vector of each norm orthogonal to finitely many given ones. -/
theorem exists_orthogonal {S : Set (ℕ × ℤ →₀ ℤ)} (hS : S.Finite) (d : ℤ) :
    ∃ f, form f f = d ∧ ∀ x ∈ S, form f x = 0 := by
  have hfin : (⋃ x ∈ S, (x.support : Set (ℕ × ℤ))).Finite :=
    hS.biUnion fun x _ => x.support.finite_toSet
  obtain ⟨k, ⟨N, rfl⟩, hk⟩ := (Set.infinite_range_of_injective
    fun a b (h : ((a, d) : ℕ × ℤ) = (b, d)) => congrArg Prod.fst h).exists_notMem_finite hfin
  refine ⟨Finsupp.single (N, d) 1, by simp [form_single], fun x hx => ?_⟩
  have : x (N, d) = 0 := by
    by_contra h
    exact hk (Set.mem_biUnion hx (by simpa using h))
  simp [form_single, this]

/-- The matrix of the form on a family of vectors. -/
def gram {m : ℕ} (v : Fin m → ℕ × ℤ →₀ ℤ) : Matrix (Fin m) (Fin m) ℤ :=
  Matrix.of fun i j => form (v i) (v j)

/-- The matrix applied to coefficients pairs the vectors with their combination. -/
theorem gram_mulVec {m : ℕ} (v : Fin m → ℕ × ℤ →₀ ℤ) (p : Fin m → ℤ) (i : Fin m) :
    (gram v *ᵥ p) i = form (v i) (∑ j, p j • v j) := by
  simp [gram, mulVec, dotProduct, mul_comm]

/-- One more vector, the sum of a combination of the others and a vector orthogonal to them. -/
theorem gram_snoc {m : ℕ} (v : Fin m → ℕ × ℤ →₀ ℤ) (p : Fin m → ℤ) {f : ℕ × ℤ →₀ ℤ}
    (hf : ∀ i, form f (v i) = 0) :
    gram (Fin.snoc v (∑ i, p i • v i + f)) =
      bordered (gram v) (gram v *ᵥ p) (p ⬝ᵥ gram v *ᵥ p + form f f) := by
  have hf' : ∀ i, form (v i) f = 0 := fun i => (form_comm _ _).trans (hf i)
  have hp : form (∑ i, p i • v i) f = 0 := by simp [hf']
  have hp' : form f (∑ i, p i • v i) = 0 := by simp [hf]
  ext i j
  induction i using Fin.lastCases with
  | last =>
    induction j using Fin.lastCases with
    | last =>
      rw [bordered_last_last, gram, Matrix.of_apply, Fin.snoc_last, map_add, map_add,
        LinearMap.add_apply, LinearMap.add_apply, hp, hp', add_zero, zero_add]
      rw [map_sum]
      exact congrArg (· + _) (Finset.sum_congr rfl fun i _ => by
        rw [map_smul, form_comm, gram_mulVec, smul_eq_mul])
    | cast j =>
      rw [bordered_last_castSucc, gram_mulVec, gram, Matrix.of_apply, Fin.snoc_last,
        Fin.snoc_castSucc, map_add, LinearMap.add_apply, hf, add_zero, form_comm]
  | cast i =>
    induction j using Fin.lastCases with
    | last =>
      rw [bordered_castSucc_last, gram_mulVec, gram, Matrix.of_apply, Fin.snoc_last,
        Fin.snoc_castSucc, map_add, hf', add_zero]
    | cast j => simp [gram]

/-- Bordering by a combination of the columns multiplies the determinant. -/
theorem det_bordered_mulVec {m : ℕ} (A : Matrix (Fin m) (Fin m) ℤ) (p : Fin m → ℤ) (c : ℤ) :
    (bordered A (A *ᵥ p) (p ⬝ᵥ A *ᵥ p + c)).det = c * A.det := by
  have h := det_bordered_mul (one_smul ℤ (A *ᵥ p)).symm (A *ᵥ p ⬝ᵥ p + c)
  rw [one_mul, one_mul] at h
  rw [dotProduct_comm p, h]
  ring

/-- The matrix of a family is symmetric. -/
theorem isSymm_gram {m : ℕ} (v : Fin m → ℕ × ℤ →₀ ℤ) : (gram v).IsSymm :=
  Matrix.IsSymm.ext fun _ _ => form_comm _ _

variable (R : ∀ m : ℕ, Matrix (Fin m) (Fin m) ℤ → Prop)

/-- The property holds for a set of vectors, whose matrix is non-singular. -/
def Holds (S : Set (ℕ × ℤ →₀ ℤ)) : Prop :=
  ∃ (m : ℕ) (v : Fin m → ℕ × ℤ →₀ ℤ), Set.range v = S ∧ (gram v).det ≠ 0 ∧ R m (gram v)

variable {R}

/-- A family with non-singular matrix has no vector twice. -/
theorem injective_of_det_ne_zero {m : ℕ} {v : Fin m → ℕ × ℤ →₀ ℤ} (h : (gram v).det ≠ 0) :
    Function.Injective v := fun i j hij => by
  by_contra hne
  exact h (det_zero_of_row_eq hne (by ext k; simp [gram, hij]))

variable (hperm : ∀ m A (σ : Equiv.Perm (Fin m)), R m A → R m (A.submatrix σ σ))
  (hsplit : ∀ m A p c, A.IsSymm → A.det ≠ 0 → c ≠ 0 →
    (R m A ↔ R (m + 1) (bordered A (A *ᵥ p) (p ⬝ᵥ A *ᵥ p + c))))

include hperm hsplit in
/-- A vector that is orthogonal to the others up to a combination of them may be left out. -/
theorem holds_insert_iff {S : Set (ℕ × ℤ →₀ ℤ)} {p f : ℕ × ℤ →₀ ℤ} (hp : p ∈ span ℤ S)
    (hf : ∀ x ∈ S, form f x = 0) (hc : form f f ≠ 0) :
    Holds R (insert (p + f) S) ↔ Holds R S := by
  have hpS : ∀ {m : ℕ} {v : Fin m → ℕ × ℤ →₀ ℤ}, Set.range v = S →
      ∃ q : Fin m → ℤ, ∑ i, q i • v i = p := fun {m v} hv =>
    (Submodule.mem_span_range_iff_exists_fun ℤ).1 (hv.symm ▸ hp)
  constructor
  · rintro ⟨m, v, hv, hdet, hR⟩
    have hnot : p + f ∉ S := fun h => hc <| by
      have := hf _ h
      rwa [map_add, form_eq_zero_of_mem_span hf hp, zero_add] at this
    obtain ⟨i, hi⟩ : p + f ∈ Set.range v := hv ▸ Set.mem_insert _ _
    obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by have := i.pos; omega⟩
    let σ : Equiv.Perm (Fin (m + 1)) := Equiv.swap i (Fin.last m)
    let w : Fin m → ℕ × ℤ →₀ ℤ := fun j => v (σ j.castSucc)
    have hinj := injective_of_det_ne_zero hdet
    have hw : Set.range w = S := by
      ext x
      constructor
      · rintro ⟨j, rfl⟩
        have h : v (σ j.castSucc) ∈ insert (p + f) S := hv ▸ Set.mem_range_self _
        refine h.resolve_left fun h => ?_
        have := hinj (h.trans hi.symm)
        rw [← Equiv.swap_apply_right i (Fin.last m)] at this
        exact Fin.castSucc_ne_last j (σ.injective this)
      · intro hx
        obtain ⟨j, hj⟩ : x ∈ Set.range v := hv ▸ Set.mem_insert_of_mem _ hx
        have hji : j ≠ i := fun h => hnot (by rwa [← hi, ← h, hj])
        have hne : σ j ≠ Fin.last m := fun h => hji (σ.injective (h.trans
          (Equiv.swap_apply_left i (Fin.last m)).symm))
        refine ⟨(σ j).castPred hne, ?_⟩
        simp only [w, Fin.castSucc_castPred]
        rw [Equiv.swap_apply_self, hj]
    obtain ⟨q, hq⟩ := hpS hw
    have hvσ : v ∘ σ = Fin.snoc w (∑ i, q i • w i + f) := by
      funext j
      induction j using Fin.lastCases with
      | last =>
        rw [Fin.snoc_last, hq, ← hi]
        exact congrArg v (Equiv.swap_apply_right i (Fin.last m))
      | cast j => rw [Fin.snoc_castSucc]; rfl
    have hg : (gram v).submatrix σ σ =
        bordered (gram w) (gram w *ᵥ q) (q ⬝ᵥ gram w *ᵥ q + form f f) := by
      rw [← gram_snoc w q fun i => hf _ (hw ▸ Set.mem_range_self i), ← hvσ]
      rfl
    have hdet' : (gram w).det ≠ 0 := by
      have := det_submatrix_equiv_self σ (gram v)
      rw [hg, det_bordered_mulVec] at this
      exact right_ne_zero_of_mul (this.trans_ne hdet)
    exact ⟨m, w, hw, hdet', (hsplit m _ q _ (isSymm_gram w) hdet' hc).2
      (hg ▸ hperm _ _ σ hR)⟩
  · rintro ⟨m, v, hv, hdet, hR⟩
    obtain ⟨q, hq⟩ := hpS hv
    have hg := gram_snoc v q fun i => hf _ (hv ▸ Set.mem_range_self i)
    refine ⟨m + 1, Fin.snoc v (∑ i, q i • v i + f), ?_, ?_, ?_⟩
    · rw [hq, ← hv]
      ext x
      constructor
      · rintro ⟨j, rfl⟩
        induction j using Fin.lastCases with
        | last => simp
        | cast j => simp
      · rintro (rfl | ⟨j, rfl⟩)
        exacts [⟨Fin.last m, by simp⟩, ⟨j.castSucc, by simp⟩]
    · rw [hg, det_bordered_mulVec]
      exact mul_ne_zero hc hdet
    · rw [hg]
      exact (hsplit m _ q _ (isSymm_gram v) hdet hc).1 hR

/-- A vector dual to one of the set. -/
theorem Holds.exists_dual {S : Set (ℕ × ℤ →₀ ℤ)} (h : Holds R S) {a : ℕ × ℤ →₀ ℤ} (ha : a ∈ S) :
    ∃ y ∈ span ℤ S, form y a ≠ 0 ∧ ∀ x ∈ S, x ≠ a → form y x = 0 := by
  obtain ⟨m, v, rfl, hdet, -⟩ := h
  obtain ⟨i, rfl⟩ := ha
  have h : ∀ j, form (∑ k, (gram v).adjugate k i • v k) (v j) =
      if j = i then (gram v).det else 0 := fun j => by
    rw [form_comm, ← gram_mulVec]
    refine (congrFun (congrFun (mul_adjugate (gram v)) j) i).trans ?_
    simp [Matrix.one_apply]
  refine ⟨∑ k, (gram v).adjugate k i • v k,
    sum_mem fun k _ => smul_mem _ _ (subset_span (Set.mem_range_self k)), ?_, ?_⟩
  · rwa [h, if_pos rfl]
  · rintro _ ⟨j, rfl⟩ hj
    rw [h, if_neg fun e => hj (congrArg v e)]

include hperm hsplit in
/-- **Slides.**  A vector may be replaced by its sum with a combination of the others. -/
theorem Holds.slide {L : Set (ℕ × ℤ →₀ ℤ)} {a z : ℕ × ℤ →₀ ℤ} (ha : a ∉ L) (hz : z ∈ span ℤ L)
    (h : Holds R (insert a L)) : Holds R (insert (a + z) L) := by
  have hfin : (insert a L).Finite := by
    obtain ⟨m, v, hv, -⟩ := h
    exact hv ▸ Set.finite_range v
  obtain ⟨y, hy, hD, hyL⟩ := h.exists_dual (Set.mem_insert a L)
  replace hyL : ∀ x ∈ L, form y x = 0 := fun x hx =>
    hyL x (Set.mem_insert_of_mem _ hx) fun e => ha (e ▸ hx)
  obtain ⟨C, y', hy', rfl⟩ := mem_span_insert.1 hy
  set y := C • a + y' with hydef
  set D := form y a
  obtain ⟨β, c, hc, h1, h2⟩ : ∃ β c : ℤ, c ≠ 0 ∧ β * c = -(C * D) ∧ β * C = C := by
    by_cases hC : C = 0
    · exact ⟨0, 1, one_ne_zero, by simp [hC], by simp [hC]⟩
    · exact ⟨1, -(C * D), neg_ne_zero.2 (mul_ne_zero hC hD), one_mul _, one_mul _⟩
  obtain ⟨f', hf', hf'T⟩ := exists_orthogonal hfin c
  obtain ⟨f, hf, hfT⟩ := exists_orthogonal (hfin.insert f') D
  have hff' : form f f' = 0 := hfT _ (Set.mem_insert _ _)
  replace hfT : ∀ x ∈ insert a L, form f x = 0 := fun x hx => hfT x (Set.mem_insert_of_mem _ hx)
  have hyf' : form y f' = 0 := (form_comm _ _).trans (form_eq_zero_of_mem_span hf'T hy)
  have hyf : form y f = 0 := (form_comm _ _).trans (form_eq_zero_of_mem_span hfT hy)
  have hyz : form y z = 0 := form_eq_zero_of_mem_span hyL hz
  have hzT : z ∈ span ℤ (insert a L) := span_mono (Set.subset_insert _ _) hz
  have hfz : form f z = 0 := form_eq_zero_of_mem_span hfT hzT
  have hf'z : form f' z = 0 := form_eq_zero_of_mem_span hf'T hzT
  have hfa := hfT a (Set.mem_insert _ _)
  have hf'a := hf'T a (Set.mem_insert _ _)
  have hyy : form y y = C * D := by
    rw [show form y y = form y (C • a + y') from rfl, map_add, map_smul,
      form_eq_zero_of_mem_span hyL hy', add_zero, smul_eq_mul]
  set w' := C • a + f' with hw'
  set w := a + z + f with hw
  set e := y + β • f' - f with he
  have hform : ∀ x, form e x = form y x + β * form f' x - form f x := fun x => by simp [he]
  have hew' : form e w' = 0 := by
    rw [hform, hw']
    simp only [map_add, map_smul, smul_eq_mul, hyf', hf'a, hf', hfa, hff']
    linear_combination h1
  have hew : form e w = 0 := by
    rw [hform, hw]
    simp only [map_add, hyf, hyz, hf'a, hf'z, form_comm f' f, hff', hfa, hfz, hf]
    ring
  have hee : form e e = D := by
    rw [hform, he]
    simp only [map_add, map_sub, map_smul, smul_eq_mul, hyf, hyf', hyy, form_comm f' y,
      form_comm f' f, form_comm f y, hff', hf, hf']
    linear_combination β * h1 - D * h2
  have heL : ∀ x ∈ insert w (insert w' L), form e x = 0 := by
    rintro x (rfl | rfl | hx)
    · exact hew
    · exact hew'
    · rw [hform, hyL x hx, hf'T x (Set.mem_insert_of_mem _ hx), hfT x (Set.mem_insert_of_mem _ hx)]
      ring
  have hs : w - z - β • w' - y' ∈ span ℤ (insert w (insert w' L)) := by
    have hL : L ⊆ insert w (insert w' L) :=
      (Set.subset_insert _ _).trans (Set.subset_insert _ _)
    exact sub_mem (sub_mem (sub_mem (subset_span (Set.mem_insert _ _)) (span_mono hL hz))
      (smul_mem _ _ (subset_span (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))))
      (span_mono hL hy')
  have hae : a = w - z - β • w' - y' + e := by
    have : β • C • a = C • a := by rw [smul_smul, h2]
    rw [he, hw, hw', hydef, smul_add, this]
    abel
  have hDe : form e e ≠ 0 := hee ▸ hD
  have hL : ∀ x, insert w (insert w' (insert x L)) = insert x (insert w (insert w' L)) :=
    fun x => by rw [Set.insert_comm w' x, Set.insert_comm w x]
  -- add two vectors, leave out the old one, bring in the new one, leave out the two vectors
  have s1 : Holds R (insert w' (insert a L)) :=
    (holds_insert_iff hperm hsplit (smul_mem _ _ (subset_span (Set.mem_insert _ _))) hf'T
      (hf' ▸ hc)).2 h
  have s2 : Holds R (insert w (insert w' (insert a L))) := by
    refine (holds_insert_iff hperm hsplit (add_mem (subset_span (Set.mem_insert_of_mem _
      (Set.mem_insert _ _))) (span_mono (Set.subset_insert _ _) hzT)) ?_ (hf ▸ hD)).2 s1
    rintro x (rfl | hx)
    · simp [hw', hfa, hff']
    · exact hfT x hx
  have s3 : Holds R (insert w (insert w' L)) := by
    rw [hL, hae] at s2
    exact (holds_insert_iff hperm hsplit hs heL hDe).1 s2
  have s4 : Holds R (insert w (insert w' (insert (a + z) L))) := by
    rw [hL, show a + z = w - z - β • w' - y' + z + e by nth_rw 1 [hae]; abel]
    exact (holds_insert_iff hperm hsplit (add_mem hs (span_mono ((Set.subset_insert _ _).trans
      (Set.subset_insert _ _)) hz)) heL hDe).2 s3
  have hfL : ∀ x ∈ insert (a + z) L, form f x = 0 := by
    rintro x (rfl | hx)
    · simp [hfa, hfz]
    · exact hfT x (Set.mem_insert_of_mem _ hx)
  have s5 : Holds R (insert w' (insert (a + z) L)) := by
    refine (holds_insert_iff hperm hsplit (subset_span (Set.mem_insert_of_mem _
      (Set.mem_insert _ _))) ?_ (hf ▸ hD)).1 s4
    rintro x (rfl | hx)
    · simp [hw', hfa, hff']
    · exact hfL x hx
  refine (holds_insert_iff hperm hsplit (p := C • a) ?_ ?_ (hf' ▸ hc)).1 s5
  · rw [show C • a = C • (a + z) - C • z by rw [smul_add, add_sub_cancel_right]]
    exact sub_mem (smul_mem _ _ (subset_span (Set.mem_insert _ _)))
      (smul_mem _ _ (span_mono (Set.subset_insert _ _) hz))
  · rintro x (rfl | hx)
    · simp [hf'a, hf'z]
    · exact hf'T x (Set.mem_insert_of_mem _ hx)

/-- A slide does not change the span. -/
theorem span_insert_add {L : Set (ℕ × ℤ →₀ ℤ)} (a : ℕ × ℤ →₀ ℤ) {z : ℕ × ℤ →₀ ℤ}
    (hz : z ∈ span ℤ L) : span ℤ (insert (a + z) L) = span ℤ (insert a L) := by
  have h : ∀ a z, z ∈ span ℤ L → span ℤ (insert (a + z) L) ≤ span ℤ (insert a L) := fun a z hz =>
    span_le.2 (Set.insert_subset (add_mem (subset_span (Set.mem_insert _ _))
      (span_mono (Set.subset_insert _ _) hz)) ((Set.subset_insert _ _).trans subset_span))
  exact (h a z hz).antisymm (by simpa using h (a + z) (-z) (neg_mem hz))

/-- As many vectors as the rank that span are independent. -/
theorem notMem_span {F : Finset (ℕ × ℤ)} {L : Finset (ℕ × ℤ →₀ ℤ)}
    {a : ℕ × ℤ →₀ ℤ} (hT : span ℤ (insert a (L : Set (ℕ × ℤ →₀ ℤ))) = Finsupp.supported ℤ ℤ ↑F)
    (hL : L.card < F.card) : a ∉ span ℤ (L : Set (ℕ × ℤ →₀ ℤ)) := fun ha => by
  rw [span_insert_eq_span ha] at hT
  have h := finrank_span_finset_le_card (R := ℤ) L
  rw [Set.finrank, hT,
    (Finsupp.supportedEquivFinsupp (M := ℤ) (R := ℤ) (F : Set (ℕ × ℤ))).finrank_eq,
    Module.finrank_finsupp_self] at h
  simp at h
  omega

include hperm hsplit in
/-- The property holds for a basis of a lattice with an orthogonal basis. -/
theorem holds_of_span_eq_supported (hzero : ∀ A, R 0 A) {F : Finset (ℕ × ℤ)}
    (hF : ∀ k ∈ F, k.2 ≠ 0) {T : Finset (ℕ × ℤ →₀ ℤ)}
    (hT : span ℤ (T : Set (ℕ × ℤ →₀ ℤ)) = Finsupp.supported ℤ ℤ ↑F) (hcard : T.card ≤ F.card) :
    Holds R (T : Set (ℕ × ℤ →₀ ℤ)) := by
  classical
  induction F using Finset.induction_on generalizing T with
  | empty =>
    obtain rfl : T = ∅ := by simpa using hcard
    exact ⟨0, Fin.elim0, by simp, by simp, hzero _⟩
  | insert k F hk ih =>
    induction hm : ∑ x ∈ T, (x k).natAbs using Nat.strong_induction_on generalizing T with
    | _ m ihm =>
    obtain ⟨a, ha, hak⟩ : ∃ a ∈ T, a k ≠ 0 := by
      by_contra! h
      have : Finsupp.single k 1 ∈ span ℤ (T : Set (ℕ × ℤ →₀ ℤ)) := by
        rw [hT]
        exact Finsupp.single_mem_supported ℤ 1 (by simp)
      have := (span_le (p := LinearMap.ker (Finsupp.lapply (R := ℤ) (M := ℤ) k))).2
        (fun y hy => h y hy) this
      simp at this
    have hnot : ∀ a ∈ T, a ∉ span ℤ ((T.erase a : Finset _) : Set (ℕ × ℤ →₀ ℤ)) := fun a ha =>
      notMem_span (F := insert k F) (by rw [← Finset.coe_insert, Finset.insert_erase ha, hT])
        ((Finset.card_erase_lt_of_mem ha).trans_le hcard)
    -- a vector with a larger entry is changed by one with a smaller
    have key : ∀ a ∈ T, ∀ b ∈ T, b ≠ a → b k ≠ 0 → (b k).natAbs ≤ (a k).natAbs →
        Holds R (T : Set (ℕ × ℤ →₀ ℤ)) := by
      intro a ha b hb hba hbk hle
      obtain ⟨ε, hε⟩ : ∃ ε : ℤ, (a k + ε * b k).natAbs < (a k).natAbs := by
        rcases lt_or_gt_of_ne hbk with h | h <;> rcases le_total (a k) 0 with h' | h'
        exacts [⟨-1, by omega⟩, ⟨1, by omega⟩, ⟨1, by omega⟩, ⟨-1, by omega⟩]
      have hz : ε • b ∈ span ℤ ((T.erase a : Finset _) : Set (ℕ × ℤ →₀ ℤ)) :=
        smul_mem _ _ (subset_span (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨hba, hb⟩)))
      have hnew : a + ε • b ∉ T.erase a := fun h => hnot a ha <| by
        simpa using sub_mem (subset_span (R := ℤ) (Finset.mem_coe.2 h)) hz
      have hins : insert a ((T.erase a : Finset _) : Set (ℕ × ℤ →₀ ℤ)) = T := by
        rw [← Finset.coe_insert, Finset.insert_erase ha]
      have h := ihm _ ?_ (T := insert (a + ε • b) (T.erase a)) ?_ ?_ rfl
      · rw [Finset.coe_insert] at h
        have := h.slide hperm hsplit (fun h => hnew (Finset.mem_coe.1 h)) (neg_mem hz)
        rwa [add_neg_cancel_right, hins] at this
      · rw [← hm, Finset.sum_insert hnew, ← Finset.add_sum_erase _ _ ha]
        simpa using hε
      · rw [← hT, ← hins, Finset.coe_insert, span_insert_add a hz]
      · rw [Finset.card_insert_of_notMem hnew, Finset.card_erase_add_one ha]
        exact hcard
    by_cases hb : ∃ b ∈ T, b ≠ a ∧ b k ≠ 0
    · obtain ⟨b, hb, hba, hbk⟩ := hb
      rcases le_total (b k).natAbs (a k).natAbs with h | h
      exacts [key a ha b hb hba hbk h, key b hb a ha hba.symm hak h]
    push Not at hb
    -- the others span the lattice with one vector less
    have hins : insert a ((T.erase a : Finset _) : Set (ℕ × ℤ →₀ ℤ)) = T := by
      rw [← Finset.coe_insert, Finset.insert_erase ha]
    have hL : ∀ x ∈ T.erase a, x k = 0 := fun x hx =>
      hb x (Finset.mem_of_mem_erase hx) (Finset.ne_of_mem_erase hx)
    have hsup : ∀ x : ℕ × ℤ →₀ ℤ, x ∈ Finsupp.supported ℤ ℤ (F : Set (ℕ × ℤ)) ↔
        x ∈ Finsupp.supported ℤ ℤ ((insert k F : Finset _) : Set (ℕ × ℤ)) ∧ x k = 0 := fun x => by
      simp only [Finsupp.mem_supported', Finset.mem_coe, Finset.mem_insert, not_or]
      refine ⟨fun h => ⟨fun l hl => h l hl.2, h k hk⟩, fun h l hl => ?_⟩
      rcases eq_or_ne l k with rfl | hlk
      exacts [h.2, h.1 l ⟨hlk, hl⟩]
    have hspan : span ℤ ((T.erase a : Finset _) : Set (ℕ × ℤ →₀ ℤ)) =
        Finsupp.supported ℤ ℤ (F : Set (ℕ × ℤ)) := by
      refine le_antisymm (span_le.2 fun x hx => (hsup x).2 ⟨?_, hL x hx⟩) fun x hx => ?_
      · rw [← hT]
        exact subset_span (Finset.mem_of_mem_erase hx)
      · obtain ⟨hx, hxk⟩ := (hsup x).1 hx
        rw [← hT, ← hins, mem_span_insert] at hx
        obtain ⟨α, l, hl, rfl⟩ := hx
        have hlk : l k = 0 := (span_le (p := LinearMap.ker (Finsupp.lapply (R := ℤ) (M := ℤ) k))).2
          (fun y hy => hL y hy) hl
        have : α = 0 := by
          have : α * a k = 0 := by simpa [hlk] using hxk
          exact (mul_eq_zero.1 this).resolve_right hak
        simpa [this] using hl
    have hp : a - Finsupp.single k (a k) ∈ Finsupp.supported ℤ ℤ (F : Set (ℕ × ℤ)) :=
      (hsup _).2 ⟨sub_mem (hT ▸ subset_span (Finset.mem_coe.2 ha))
        (Finsupp.single_mem_supported ℤ _ (by simp)), by simp⟩
    have h := (holds_insert_iff hperm hsplit (f := Finsupp.single k (a k)) (hspan ▸ hp)
      (fun x hx => by rw [form_single, hL x hx, mul_zero, mul_zero]) (by
        rw [form_single, Finsupp.single_eq_same]
        exact mul_ne_zero hak (mul_ne_zero (hF k (Finset.mem_insert_self _ _)) hak))).2
      (ih (fun l hl => hF l (Finset.mem_insert_of_mem hl)) hspan (by
        rw [Finset.card_insert_of_notMem hk] at hcard
        have := Finset.card_erase_lt_of_mem ha
        omega))
    rwa [sub_add_cancel, hins] at h

include hperm in
/-- The property for a set of vectors is the property for their matrix, in any order. -/
theorem Holds.gram {m : ℕ} {v : Fin m → ℕ × ℤ →₀ ℤ} (h : Holds R (Set.range v))
    (hv : Function.Injective v) : R m (gram v) := by
  obtain ⟨k, u, hu, hdet, hR⟩ := h
  let σ : Fin m ≃ Fin k := (Equiv.ofInjective v hv).trans
    ((Equiv.setCongr hu.symm).trans (Equiv.ofInjective u (injective_of_det_ne_zero hdet)).symm)
  have hσ : ∀ i, u (σ i) = v i := fun i => by
    have := (Equiv.ofInjective u (injective_of_det_ne_zero hdet)).apply_symm_apply
      (Equiv.setCongr hu.symm (Equiv.ofInjective v hv i))
    exact congrArg Subtype.val this
  obtain rfl : m = k := by simpa using Fintype.card_congr σ
  convert hperm _ _ σ hR using 1
  ext i j
  simp [SurgeryCounts.gram, hσ]

include hperm hsplit in
/-- **Induction by orthogonal summands.** -/
theorem forall_of_orthogonal (hzero : ∀ A, R 0 A) {m : ℕ} {A : Matrix (Fin m) (Fin m) ℤ}
    (hA : A.IsSymm) (hdet : A.det ≠ 0) : R m A := by
  classical
  obtain ⟨n, e, g, P, he, hg, hP, hPg⟩ :=
    StableDiagonal.exists_stable_diagonal_of_det_ne_zero hA hdet
  let idx : Fin m ⊕ Fin n ↪ ℕ × ℤ := ⟨fun i => (Fintype.equivFin (Fin m ⊕ Fin n) i, g i),
    fun i j h => (Fintype.equivFin _).injective (Fin.ext (congrArg Prod.fst h))⟩
  let v : Fin m ⊕ Fin n → ℕ × ℤ →₀ ℤ := fun j => ∑ i, P⁻¹ i j • Finsupp.single (idx i) 1
  have hvidx : ∀ i j, v j (idx i) = P⁻¹ i j := fun i j => by
    simp [v, Finsupp.single_apply, -Fintype.sum_sum_type]
  have hM : (P⁻¹)ᵀ * diagonal g * P⁻¹ = Matrix.fromBlocks A 0 0 (diagonal e) := by
    rw [← hPg, transpose_nonsing_inv, Matrix.mul_assoc, Matrix.mul_assoc, mul_nonsing_inv _ hP,
      Matrix.mul_one, ← Matrix.mul_assoc, nonsing_inv_mul _ (by rwa [det_transpose]),
      Matrix.one_mul]
  have hform : ∀ j k, form (v j) (v k) = Matrix.fromBlocks A 0 0 (diagonal e) j k := fun j k => by
    rw [← hM, Matrix.mul_apply, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, form_comm, form_single, hvidx, mul_diagonal, transpose_apply, smul_eq_mul]
    change P⁻¹ i k * (1 * (g i * P⁻¹ i j)) = P⁻¹ i j * g i * P⁻¹ i k
    ring
  have hsum : ∀ i, ∑ j, P j i • v j = Finsupp.single (idx i) 1 := fun i => by
    have h : ∀ l, ∑ j, P j i * P⁻¹ l j = if l = i then 1 else 0 := fun l => by
      rw [← Matrix.one_apply, ← nonsing_inv_mul _ hP, Matrix.mul_apply]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    simp only [v, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul, h]
    simp [-Fintype.sum_sum_type]
  have hT : span ℤ ((Finset.univ.image v : Finset _) : Set (ℕ × ℤ →₀ ℤ)) =
      Finsupp.supported ℤ ℤ ((Finset.univ.map idx : Finset _) : Set (ℕ × ℤ)) := by
    refine le_antisymm (span_le.2 fun x hx => ?_) ?_
    · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
      exact sum_mem fun i _ => smul_mem _ _ (Finsupp.single_mem_supported ℤ _ (by simp))
    · rw [Finsupp.supported_eq_span_single, span_le]
      rintro _ ⟨k, hk, rfl⟩
      obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 (Finset.mem_coe.1 hk)
      show Finsupp.single (idx i) 1 ∈ _
      rw [← hsum i]
      exact sum_mem fun j _ => smul_mem _ _ (subset_span (by simp))
  have h := holds_of_span_eq_supported hperm hsplit hzero (F := Finset.univ.map idx)
    (fun k hk => by
      obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hk
      exact hg i) hT (Finset.card_image_le.trans (by simp))
  -- leave out the added vectors
  have hout : ∀ s : Finset (Fin n), Holds R (Set.range (v ∘ Sum.inl) ∪ v ∘ Sum.inr '' s) →
      Holds R (Set.range (v ∘ Sum.inl)) := fun s => by
    induction s using Finset.induction_on with
    | empty => simp
    | insert j s hj ih =>
      intro h
      refine ih ?_
      rw [Finset.coe_insert, Set.image_insert_eq, Set.union_insert,
        ← zero_add ((v ∘ Sum.inr) j)] at h
      refine (holds_insert_iff hperm hsplit (zero_mem _) ?_ ?_).1 h
      · rintro x (⟨i, rfl⟩ | ⟨i, hi, rfl⟩)
        · simp [hform]
        · rw [Function.comp_apply, Function.comp_apply, hform, fromBlocks_apply₂₂,
            diagonal_apply_ne _ (ne_of_mem_of_not_mem (Finset.mem_coe.1 hi) hj).symm]
      · simpa [hform] using he j
  have hA' : gram (v ∘ Sum.inl) = A := Matrix.ext fun i j => by simp [gram, hform]
  have := (hout Finset.univ (by
    convert h using 1
    ext x
    simp)).gram hperm (injective_of_det_ne_zero (hA'.symm ▸ hdet))
  rwa [hA'] at this

end FurtherProofs.SurgeryCounts
