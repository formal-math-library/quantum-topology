/-
Lemmas only: the signed product of the tops in an auxiliary quadruple is symmetric in its label.
-/
import Canon.Lemmas.FloerTheory.SignedRectangles.AnticommutingOperators
import Canon.Lemmas.FloerAnalysis.SURG.Plus.ProductZero
import Mathlib.LinearAlgebra.Pi

/-!
# The signed product of the tops

Signed, labelled sums of the four kinds of triangles of a quadruple `(η, β, γ, δ)` at its tops
satisfy the identity of the two cuts of a rectangle, with a unit `μ` for the second cut.  The
anticommuting operators of the loops pass through the maps of each label up to a sign and
generate the complexes of the standard pairs.  So the labelled product `f` of the tops satisfies
`f (1 - k) = s * f k`, where `s` is the relative sign of the two labels next to the base.  No
assumption on the coefficients is needed.

## Main definitions

* `FloerTheory.SignedRectangles.IsSignedProduct`: what is used of the labelled sums.

## Main results

* `FloerTheory.SignedRectangles.eq_zero_of_anticommute`: such a differential is zero.
* `FloerTheory.SignedRectangles.IsSignedProduct.reflect`: the symmetry up to the sign.
-/

open FloerAnalysis.Surgery.Plus (Generates eq_top_of_single_mem)
open FloerAnalysis.Weighted (coeff_mul_of_axes coeff_mul_of_lines coeff_mul_single_zero)
open Function
open scoped Matrix

noncomputable section

namespace FloerTheory.SignedRectangles

variable {Λ : Type*} [CommRing Λ] {ι : Type*}

/-- A differential that anticommutes with the operators and kills the tops is zero. -/
theorem eq_zero_of_anticommute {G : Type*} [Fintype G] [DecidableEq G] {E : ι → Matrix G G Λ}
    {t : Set G} (h : Generates E t Set.univ) {D : Matrix G G Λ}
    (hD : ∀ i, D * E i = -(E i * D)) (ht : ∀ x ∈ t, ∀ y, D x y = 0) : D = 0 := by
  refine Matrix.ext fun x y => ?_
  have := h (LinearMap.ker D.vecMulLinear) (fun z hz => ?_) (fun i v hv => ?_) x (Set.mem_univ x)
  · rw [LinearMap.mem_ker, Matrix.vecMulLinear_apply, Matrix.single_one_vecMul] at this
    exact congrFun this y
  · rw [LinearMap.mem_ker, Matrix.vecMulLinear_apply, Matrix.single_one_vecMul]
    exact funext (ht z hz)
  · rw [LinearMap.mem_ker, Matrix.vecMulLinear_apply] at hv ⊢
    rw [Matrix.vecMul_vecMul, show E i * D = -(D * E i) by rw [hD, neg_neg], Matrix.vecMul_neg,
      ← Matrix.vecMul_vecMul, hv, Matrix.zero_vecMul, neg_zero]

universe v

variable {N W X : Type v} [Fintype N] [DecidableEq N] [Fintype W] [DecidableEq W] [Fintype X]
  [DecidableEq X] (EN : ι → Matrix N N Λ) (EW : ι → Matrix W W Λ) (EX : ι → Matrix X X Λ)
  (T₁ : X → AddMonoidAlgebra Λ (ℤ × ℤ)) (T₂ : X → W → AddMonoidAlgebra Λ (ℤ × ℤ))
  (T₃ : N → AddMonoidAlgebra Λ (ℤ × ℤ)) (T₄ : N → W → AddMonoidAlgebra Λ (ℤ × ℤ))
  (N₀ : Set N) (W₀ : Set W) (X₀ : Set X) (θN : N) (θW : W) (xe xo : X) (D₁ D₂ : X → ℤ)
  (k₀ l₀ : ℤ) (μ σ₀ : Λˣ) (s : Λ)

/-- What is used of the signed labelled sums: the identity of the two cuts, anticommuting
operators that exchange the parities and pass through the maps up to a sign, tops that generate,
the lines of the labels, the two basic products with signs and generating basic maps. -/
structure IsSignedProduct : Prop where
  /-- The two cuts of a rectangle. -/
  assoc : ∀ v, ∑ p, T₁ p * T₂ p v + (∑ q, T₃ q * T₄ q v) * AddMonoidAlgebra.single 0 (μ : Λ) = 0
  /-- The operators of the first pair anticommute. -/
  anticomm_N : ∀ i j, EN i * EN j = -(EN j * EN i)
  /-- The operators of the second pair anticommute. -/
  anticomm_W : ∀ i j, EW i * EW j = -(EW j * EW i)
  /-- The operators of the third pair anticommute. -/
  anticomm_X : ∀ i j, EX i * EX j = -(EX j * EX i)
  /-- They exchange the parities of the first pair. -/
  odd_N : ∀ i q q', EN i q q' ≠ 0 → (q ∈ N₀ ↔ q' ∉ N₀)
  /-- They exchange the parities of the second pair. -/
  odd_W : ∀ i v v', EW i v v' ≠ 0 → (v ∈ W₀ ↔ v' ∉ W₀)
  /-- They exchange the parities of the third pair. -/
  odd_X : ∀ i p p', EX i p p' ≠ 0 → (p ∈ X₀ ↔ p' ∉ X₀)
  /-- The triangles at the first two tops are even. -/
  even₁ : ∀ p, T₁ p ≠ 0 → p ∈ X₀
  /-- The maps of the second kind keep the parities. -/
  even₂ : ∀ p v, T₂ p v ≠ 0 → (p ∈ X₀ ↔ v ∈ W₀)
  /-- The triangles at the last two tops are even. -/
  even₃ : ∀ q, T₃ q ≠ 0 → q ∈ N₀
  /-- The maps of the fourth kind keep the parities. -/
  even₄ : ∀ q v, T₄ q v ≠ 0 → (q ∈ N₀ ↔ v ∈ W₀)
  /-- The even tops. -/
  mem_N : θN ∈ N₀
  /-- The top of the second pair is even. -/
  mem_W : θW ∈ W₀
  /-- The tops of the two sectors are even. -/
  mem_X : xe ∈ X₀ ∧ xo ∈ X₀
  /-- The operators pass through the maps of each label of the second kind up to a sign. -/
  comm₂ : ∃ ε : Λ, ε * ε = 1 ∧ ∀ i p v lab,
    ∑ p', EX i p p' * (T₂ p' v).coeff lab = ε * ∑ v', (T₂ p v').coeff lab * EW i v' v
  /-- The operators pass through the maps of each label of the fourth kind up to a sign. -/
  comm₄ : ∃ ε : Λ, ε * ε = 1 ∧ ∀ i q v lab,
    ∑ q', EN i q q' * (T₄ q' v).coeff lab = ε * ∑ v', (T₄ q v').coeff lab * EW i v' v
  /-- The operators of the third pair keep the lines of the labels. -/
  lines_X : ∀ i p p', EX i p p' ≠ 0 → D₁ p' = D₁ p ∧ D₂ p' = D₂ p
  /-- The top generates the first pair. -/
  generates_N : Generates EN {θN} Set.univ
  /-- The top generates the second pair. -/
  generates_W : Generates EW {θW} Set.univ
  /-- The even top generates the even sector. -/
  generates_even : Generates EX {xe} {p | Even (D₁ p + D₂ p)}
  /-- The odd top generates the odd sector. -/
  generates_odd : Generates EX {xo} {p | ¬ Even (D₁ p + D₂ p)}
  /-- The line of the first kind. -/
  line₁ : ∀ p e, (T₁ p).coeff e ≠ 0 → e.1 - e.2 = D₁ p
  /-- The line of the second kind. -/
  line₂ : ∀ p v e, (T₂ p v).coeff e ≠ 0 → e.1 + e.2 = D₂ p
  /-- The third kind has no second label. -/
  line₃ : ∀ q e, (T₃ q).coeff e ≠ 0 → e.2 = 0
  /-- The fourth kind has no first label. -/
  line₄ : ∀ q v e, (T₄ q v).coeff e ≠ 0 → e.1 = 0
  /-- The sign of the two labels next to the base. -/
  sign_sq : s * s = 1
  /-- At the base the product is a unit times the top. -/
  product_base : ∀ q, (T₃ q).coeff (k₀, 0) = if q = θN then (σ₀ : Λ) else 0
  /-- Next to the base it is that times the sign. -/
  product_next : ∀ q, (T₃ q).coeff (k₀ + 1, 0) = s * (T₃ q).coeff (k₀, 0)
  /-- At the two labels next to the base the auxiliary map leads to a generating vector. -/
  map_base : ∀ j, j = l₀ ∨ j = l₀ + 1 → ∀ p : Submodule Λ (W → Λ),
    (fun v => (T₄ θN v).coeff (0, j)) ∈ p → (∀ i, ∀ z ∈ p, z ᵥ* EW i ∈ p) → p = ⊤
  /-- The two standard pairs have equally many generators. -/
  card_eq : Fintype.card N = Fintype.card W

variable {EN EW EX T₁ T₂ T₃ T₄ N₀ W₀ X₀ θN θW xe xo D₁ D₂ k₀ l₀ μ σ₀ s}

/-- The vectors supported on a set. -/
private abbrev supportedOn {G : Type*} (A : Set G) : Submodule Λ (G → Λ) :=
  Submodule.pi Aᶜ fun _ => ⊥

omit [Fintype N] [DecidableEq N] in
private theorem mem_supportedOn {A : Set N} {v : N → Λ} :
    v ∈ supportedOn A ↔ ∀ q, q ∉ A → v q = 0 := by
  simp [Submodule.mem_pi]

omit [Fintype N] in
private theorem single_mem_supportedOn {A : Set N} {q : N} (hq : q ∈ A) :
    Pi.single q (1 : Λ) ∈ supportedOn A :=
  mem_supportedOn.2 fun _ h => Pi.single_eq_of_ne (by rintro rfl; exact h hq) _

omit [Fintype N] [DecidableEq N] in
private theorem disjoint_supportedOn (A : Set N) :
    Disjoint (supportedOn (Λ := Λ) A) (supportedOn Aᶜ) :=
  Submodule.disjoint_def.2 fun _ h h' => funext fun q => (em (q ∈ A)).elim
    (fun hq => mem_supportedOn.1 h' q (by simpa using hq)) fun hq => mem_supportedOn.1 h q hq

omit [Fintype W] [DecidableEq W] [DecidableEq N] in
/-- A matrix between sets maps the vectors supported on one to those supported on the other. -/
private theorem vecMul_mem_supportedOn {A : Set N} {B : Set W} {M : Matrix N W Λ}
    (h : ∀ q v, M q v ≠ 0 → q ∈ A → v ∈ B) {z : N → Λ} (hz : z ∈ supportedOn A) :
    z ᵥ* M ∈ supportedOn B := by
  refine mem_supportedOn.2 fun v hv => Finset.sum_eq_zero fun q _ => ?_
  by_cases hq : q ∈ A
  · by_cases hM : M q v = 0
    · simp [hM]
    · exact absurd (h q v hM hq) hv
  · simp [mem_supportedOn.1 hz q hq]

/-- **The labelled product of the tops is symmetric up to the sign.** -/
theorem IsSignedProduct.reflect (h : IsSignedProduct EN EW EX T₁ T₂ T₃ T₄ N₀ W₀ X₀ θN θW xe xo
      D₁ D₂ k₀ l₀ μ σ₀ s) (k : ℤ) (q : N) :
    (T₃ q).coeff (k₀ + (1 - k), 0) = s * (T₃ q).coeff (k₀ + k, 0) := by
  obtain ⟨ε₂, hε₂, comm₂⟩ := h.comm₂
  obtain ⟨ε₄, hε₄, comm₄⟩ := h.comm₄
  set a₀ := k₀ + l₀ with ha₀
  set b₀ := k₀ - l₀ with hb₀
  let c : ℤ → N → Λ := fun k q => (T₃ q).coeff (k₀ + k, 0)
  let G : ℤ → (N → Λ) →ₗ[Λ] W → Λ := fun j =>
    (Matrix.of fun q v => (T₄ q v).coeff (0, l₀ + j)).vecMulLinear
  let A : ℤ → X → Λ := fun n p => if Even (n + a₀ - D₁ p - D₂ p) then
    (T₁ p).coeff ((n + a₀ + D₁ p - D₂ p) / 2, (n + a₀ - D₁ p - D₂ p) / 2) else 0
  let P : ℤ → (X → Λ) →ₗ[Λ] W → Λ := fun j => -((μ⁻¹ : Λˣ) : Λ) • (Matrix.of fun p v =>
    (T₂ p v).coeff ((j + b₀ - D₁ p + D₂ p) / 2, (-(j + b₀) + D₁ p + D₂ p) / 2)).vecMulLinear
  have hassoc : ∀ k j, G j (c k) = P (k - j) (A (k + j)) := fun k j => funext fun v => by
    have key := congrArg (fun z => AddMonoidAlgebra.coeff z (k₀ + k, l₀ + j)) (h.assoc v)
    simp only [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero,
      Pi.zero_apply, Finsupp.add_apply, coeff_mul_single_zero, AddMonoidAlgebra.coeff_sum,
      Finsupp.finsetSum_apply] at key
    have e₄ : G j (c k) v = ∑ q, (T₃ q * T₄ q v).coeff (k₀ + k, l₀ + j) := by
      simp only [G, c, Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct, Matrix.of_apply]
      exact Finset.sum_congr rfl fun q _ =>
        (coeff_mul_of_axes (h.line₃ q) (h.line₄ q v) _ _).symm
    have e₂ : P (k - j) (A (k + j)) v =
        -((μ⁻¹ : Λˣ) : Λ) * ∑ p, (T₁ p * T₂ p v).coeff (k₀ + k, l₀ + j) := by
      simp only [P, A, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct, Matrix.of_apply]
      refine congrArg _ (Finset.sum_congr rfl fun p _ => ?_)
      rw [coeff_mul_of_lines (h.line₁ p) (h.line₂ p v)]
      simp only [ha₀, hb₀, show k₀ + k + (l₀ + j) = k + j + (k₀ + l₀) by ring,
        show k₀ + k - (l₀ + j) = k - j + (k₀ - l₀) by ring,
        show l₀ + j - (k₀ + k) = -(k - j + (k₀ - l₀)) by ring, ite_mul, zero_mul]
    rw [e₄, e₂, eq_neg_of_add_eq_zero_left key, neg_mul_neg, mul_comm _ (μ : Λ),
      Units.inv_mul_cancel_left]
  have hG : ∀ l i z, G l (z ᵥ* EN i) = ε₄ • (G l z ᵥ* EW i) := fun l i z => by
    simp only [G, Matrix.vecMulLinear_apply, Matrix.vecMul_vecMul, ← Matrix.vecMul_smul]
    congr 1
    ext q v
    simpa [Matrix.mul_apply] using comm₄ i q v (0, l₀ + l)
  have hP : ∀ m i z, P m (z ᵥ* EX i) = ε₂ • (P m z ᵥ* EW i) := fun m i z => by
    simp only [P, LinearMap.smul_apply, Matrix.vecMulLinear_apply, Matrix.smul_vecMul,
      Matrix.vecMul_vecMul]
    rw [smul_comm ε₂, ← Matrix.vecMul_smul _ ε₂]
    refine congrArg (fun M => -((μ⁻¹ : Λˣ) : Λ) • (z ᵥ* M)) (Matrix.ext fun p v => ?_)
    simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply]
    rw [← comm₂ i p v]
    refine Finset.sum_congr rfl fun p' _ => ?_
    by_cases hp : EX i p p' = 0
    · simp [hp]
    · rw [(h.lines_X i p p' hp).1, (h.lines_X i p p' hp).2]
  have hsurj : ∀ j, j = 0 ∨ j = 1 → Surjective (G j) := fun j hj => by
    refine LinearMap.range_eq_top.1 (h.map_base (l₀ + j) (by omega) _ ⟨Pi.single θN 1, ?_⟩ ?_)
    · simp only [G, Matrix.vecMulLinear_apply, Matrix.single_one_vecMul]
      rfl
    · rintro i _ ⟨z, rfl⟩
      exact ⟨ε₄ • (z ᵥ* EN i), by rw [map_smul, hG, smul_smul, hε₄, one_smul]⟩
  have hinj : ∀ j, j = 0 ∨ j = 1 → Injective (G j) := fun j hj => by
    set e := Fintype.equivOfCardEq h.card_eq
    have hF : Bijective (G j ∘ₗ LinearMap.funLeft Λ Λ e) :=
      OrzechProperty.bijective_of_surjective_endomorphism _ ((hsurj j hj).comp
        (LinearMap.funLeft_surjective_of_injective _ _ _ e.injective))
    intro z z' hzz
    obtain ⟨u, rfl⟩ := LinearMap.funLeft_surjective_of_injective Λ Λ _ e.injective z
    obtain ⟨u', rfl⟩ := LinearMap.funLeft_surjective_of_injective Λ Λ _ e.injective z'
    rw [hF.1 hzz]
  have h₀ : c 0 = (σ₀ : Λ) • Pi.single θN 1 := funext fun q => by
    simp [c, h.product_base, Pi.single_apply]
  have h₁ : c 1 = s • c 0 := funext fun q => by simp [c, h.product_next]
  have hG₀ : ∀ l, ∀ z ∈ supportedOn N₀, G l z ∈ supportedOn W₀ := fun l z hz =>
    vecMul_mem_supportedOn (fun q v hM => (h.even₄ q v fun h0 => hM (by simp [h0])).1) hz
  refine congrFun (reflect_of_anticommuting (fun i => (EN i).vecMulLinear)
    (fun i => (EW i).vecMulLinear) (fun i => (EX i).vecMulLinear)
    (fun i j => LinearMap.ext fun z => by simp [h.anticomm_N j i, Matrix.vecMul_neg])
    (fun i j => LinearMap.ext fun z => by simp [h.anticomm_W j i, Matrix.vecMul_neg])
    (fun i j => LinearMap.ext fun z => by simp [h.anticomm_X j i, Matrix.vecMul_neg])
    (disjoint_supportedOn N₀) (disjoint_supportedOn W₀) (disjoint_supportedOn X₀)
    (fun i => ⟨fun z => vecMul_mem_supportedOn fun a b hne ha => (h.odd_N i a b hne).1 ha,
      fun z => vecMul_mem_supportedOn (A := N₀ᶜ) (B := N₀) fun a b hne ha =>
        by_contra fun hb => ha ((h.odd_N i a b hne).2 hb)⟩)
    (fun i => ⟨fun z => vecMul_mem_supportedOn fun a b hne ha => (h.odd_W i a b hne).1 ha,
      fun z => vecMul_mem_supportedOn (A := W₀ᶜ) (B := W₀) fun a b hne ha =>
        by_contra fun hb => ha ((h.odd_W i a b hne).2 hb)⟩)
    (fun i => ⟨fun z => vecMul_mem_supportedOn fun a b hne ha => (h.odd_X i a b hne).1 ha,
      fun z => vecMul_mem_supportedOn (A := X₀ᶜ) (B := X₀) fun a b hne ha =>
        by_contra fun hb => ha ((h.odd_X i a b hne).2 hb)⟩)
    (θ := Pi.single θN 1) (w := Pi.single θW 1)
    (if Even a₀ then Pi.single xe 1 else Pi.single xo 1)
    (if Even a₀ then Pi.single xo 1 else Pi.single xe 1)
    (single_mem_supportedOn h.mem_N) (single_mem_supportedOn h.mem_W)
    (by split_ifs <;> exact single_mem_supportedOn (by simp [h.mem_X]))
    (by split_ifs <;> exact single_mem_supportedOn (by simp [h.mem_X]))
    (fun p hp hinv => eq_top_of_single_mem fun y => h.generates_N p
      (fun x hx => by rwa [Set.mem_singleton_iff.1 hx]) hinv y (Set.mem_univ y))
    (fun p hp hinv => eq_top_of_single_mem fun y => h.generates_W p
      (fun x hx => by rwa [Set.mem_singleton_iff.1 hx]) hinv y (Set.mem_univ y))
    c (fun k => mem_supportedOn.2 fun q hq => ?_) G hG₀ (fun _ => ε₄) (fun _ => hε₄) hG
    A (fun n => mem_supportedOn.2 fun p hp => ?_) P (fun m z hz => ?_) (fun _ => ε₂) (fun _ => hε₂)
    hP (fun n p hp hinv => ?_) hassoc σ₀ h.sign_sq h₀ h₁ hinj (fun l hl z hz => ?_) k) q
  · by_contra hne
    exact hq (h.even₃ q fun h0 => hne (by simp [c, h0]))
  · by_contra hne
    exact hp (h.even₁ p fun h0 => hne (by simp [A, h0]))
  · simp only [P, LinearMap.smul_apply]
    exact Submodule.smul_mem _ _ (vecMul_mem_supportedOn
      (fun p v hM => (h.even₂ p v fun h0 => hM (by simp [h0])).1) hz)
  · rw [show A n = ∑ y, A n y • Pi.single (M := fun _ => Λ) y 1 by
      ext z; simp [Finset.sum_apply, Pi.single_apply]]
    refine p.sum_mem fun y _ => ?_
    by_cases hy : Even (n + a₀ - D₁ y - D₂ y)
    · refine p.smul_mem _ ?_
      have hpar : Even (D₁ y + D₂ y) ↔ (Even n ↔ Even a₀) := by
        rw [show n + a₀ - D₁ y - D₂ y = n + a₀ - (D₁ y + D₂ y) by ring, Int.even_sub,
          Int.even_add] at hy
        exact hy.symm
      by_cases hd : Even (D₁ y + D₂ y)
      · exact h.generates_even p (fun x hx => Set.mem_singleton_iff.1 hx ▸ by
          by_cases hs : Even a₀ <;> simpa [hpar.1 hd, hs] using hp) hinv y hd
      · exact h.generates_odd p (fun x hx => Set.mem_singleton_iff.1 hx ▸ by
          have hn : Even n ↔ ¬ Even a₀ := by tauto
          by_cases hs : Even a₀ <;> simpa [hn, hs] using hp) hinv y hd
    · simp [A, hy]
  · classical
    obtain ⟨z', rfl⟩ := hsurj l hl z
    refine ⟨fun q => if q ∈ N₀ then z' q else 0,
      mem_supportedOn.2 fun q hq => if_neg hq, funext fun v => ?_⟩
    simp only [G, Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct, Matrix.of_apply]
    by_cases hv : v ∈ W₀
    · refine Finset.sum_congr rfl fun q _ => ?_
      split_ifs with hq
      · rfl
      · by_cases h0 : T₄ q v = 0
        · simp [h0]
        · exact absurd ((h.even₄ q v h0).2 hv) hq
    · refine (Finset.sum_eq_zero fun q _ => ?_).trans (mem_supportedOn.1 hz v hv).symm
      split_ifs with hq
      · by_cases h0 : T₄ q v = 0
        · simp [h0]
        · exact absurd ((h.even₄ q v h0).1 hq) hv
      · simp

end FloerTheory.SignedRectangles
