/-
Regular maps between closed subvarieties of products of two Grassmannians.
-/
import Canon.Lemmas.Grassmannian.CoframeSection

/-!
# Regular maps

A point outside of a closed subset of a product of two Grassmannians is separated from it by a
bihomogeneous polynomial in the Plücker coordinates.  So being regular is a local property in the
Zariski topology.  Over the complex numbers a regular map is continuous for the classical topology.

## Main results

* `FurtherTheory.exists_bihomogeneous_separating`.
* `FurtherTheory.isRegularPairMap_of_locally`: maps that are locally regular are regular.
* `FurtherTheory.isRegularPairMap_pair`: a map is regular when its two components are.
* `FurtherTheory.continuous_of_isRegularPairMap`: regular maps are continuous.
-/

open Module MvPolynomial Module.Grassmannian Set Topology

namespace FurtherTheory

section Bihomogeneous

variable {K σ τ : Type*} [Field K]

/-- The family `e` with its first part multiplied by `c` and its second part by `d`. -/
def biscale (c d : K) (e : σ ⊕ τ → K) : σ ⊕ τ → K :=
  Sum.elim (fun s => c * e (Sum.inl s)) fun t => d * e (Sum.inr t)

/-- The values of the polynomial `q` are bihomogeneous of bidegree `(N, M)`. -/
def IsBihomogeneous (q : MvPolynomial (σ ⊕ τ) K) (N M : ℕ) : Prop :=
  ∀ (c d : K) (e : σ ⊕ τ → K), eval (biscale c d e) q = c ^ N * d ^ M * eval e q

theorem isBihomogeneous_X_inl (s : σ) :
    IsBihomogeneous (X (Sum.inl s) : MvPolynomial (σ ⊕ τ) K) 1 0 :=
  fun c d e => by simp [biscale]

theorem isBihomogeneous_X_inr (t : τ) :
    IsBihomogeneous (X (Sum.inr t) : MvPolynomial (σ ⊕ τ) K) 0 1 :=
  fun c d e => by simp [biscale]

theorem isBihomogeneous_C (k : K) : IsBihomogeneous (C k : MvPolynomial (σ ⊕ τ) K) 0 0 :=
  fun c d e => by simp

theorem IsBihomogeneous.mul {p q : MvPolynomial (σ ⊕ τ) K} {N M N' M' : ℕ}
    (hp : IsBihomogeneous p N M) (hq : IsBihomogeneous q N' M') :
    IsBihomogeneous (p * q) (N + N') (M + M') := fun c d e => by
  rw [map_mul, map_mul, hp, hq]
  ring

theorem IsBihomogeneous.add {p q : MvPolynomial (σ ⊕ τ) K} {N M : ℕ}
    (hp : IsBihomogeneous p N M) (hq : IsBihomogeneous q N M) :
    IsBihomogeneous (p + q) N M := fun c d e => by
  rw [map_add, map_add, hp, hq]
  ring

theorem IsBihomogeneous.pow {p : MvPolynomial (σ ⊕ τ) K} {N M : ℕ} (hp : IsBihomogeneous p N M)
    (k : ℕ) : IsBihomogeneous (p ^ k) (N * k) (M * k) := fun c d e => by
  rw [map_pow, map_pow, hp]
  ring

/-- A polynomial agrees with a bihomogeneous one where two given variables take the value `1`, and
the latter vanishes where one of them does. -/
theorem exists_isBihomogeneous (s : σ) (t : τ) (p : MvPolynomial (σ ⊕ τ) K) :
    ∃ (q : MvPolynomial (σ ⊕ τ) K) (N M : ℕ), IsBihomogeneous q N M ∧
      (∀ e, e (Sum.inl s) = 1 → e (Sum.inr t) = 1 → eval e q = eval e p) ∧
      ∀ e, e (Sum.inl s) = 0 ∨ e (Sum.inr t) = 0 → eval e q = 0 := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    refine ⟨C c * (X (Sum.inl s) * X (Sum.inr t)), _, _,
      (isBihomogeneous_C c).mul ((isBihomogeneous_X_inl s).mul (isBihomogeneous_X_inr t)),
      fun e hs ht => by simp [hs, ht], fun e he => ?_⟩
    rcases he with he | he <;> simp [he]
  | add p q hp hq =>
    obtain ⟨p', N, M, hp', hp1, hp0⟩ := hp
    obtain ⟨q', N', M', hq', hq1, hq0⟩ := hq
    refine ⟨p' * (X (Sum.inl s) ^ N' * X (Sum.inr t) ^ M') +
      q' * (X (Sum.inl s) ^ N * X (Sum.inr t) ^ M), N + N', M + M', ?_, fun e hs ht => ?_,
      fun e he => ?_⟩
    · refine IsBihomogeneous.add ?_ ?_
      · convert hp'.mul (((isBihomogeneous_X_inl s).pow N').mul ((isBihomogeneous_X_inr t).pow M'))
          using 1 <;> ring
      · convert hq'.mul (((isBihomogeneous_X_inl s).pow N).mul ((isBihomogeneous_X_inr t).pow M))
          using 1 <;> ring
    · simp [hs, ht, hp1 e hs ht, hq1 e hs ht]
    · simp [hp0 e he, hq0 e he]
  | mul_X p i hp =>
    obtain ⟨p', N, M, hp', hp1, hp0⟩ := hp
    rcases i with i | i
    · exact ⟨p' * X (Sum.inl i), _, _, hp'.mul (isBihomogeneous_X_inl i),
        fun e hs ht => by simp [hp1 e hs ht], fun e he => by simp [hp0 e he]⟩
    · exact ⟨p' * X (Sum.inr i), _, _, hp'.mul (isBihomogeneous_X_inr i),
        fun e hs ht => by simp [hp1 e hs ht], fun e he => by simp [hp0 e he]⟩

end Bihomogeneous

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V] {a b l : ℕ}

/-- A point with a non-zero Plücker coordinate at `v` has a coframe at which this coordinate is
`1`. -/
theorem exists_isCoframe_pluckerCoord_eq_one {W : Grassmannian K V l} {φ : Fin l → Dual K V}
    (h : W.IsCoframe φ) {v : Fin l → V} (hv : pluckerCoord φ v ≠ 0) :
    ∃ φ', W.IsCoframe φ' ∧ pluckerCoord φ' v = 1 ∧
      ∀ w, pluckerCoord φ w = pluckerCoord φ v * pluckerCoord φ' w := by
  rcases l with _ | l
  · exact ⟨φ, h, by simp [pluckerCoord], fun w => by simp [pluckerCoord]⟩
  have hscale : ∀ w, pluckerCoord (Function.update φ 0 ((pluckerCoord φ v)⁻¹ • φ 0)) w =
      (pluckerCoord φ v)⁻¹ * pluckerCoord φ w := fun w => by
    have hM : (Matrix.of fun i j =>
        Function.update φ 0 ((pluckerCoord φ v)⁻¹ • φ 0) i (w j)) =
        (Matrix.of fun i j => φ i (w j)).updateRow 0
          ((pluckerCoord φ v)⁻¹ • (Matrix.of fun i j => φ i (w j)) 0) := by
      ext i j
      by_cases hi : i = 0
      · subst hi
        simp
      · simp [hi]
    rw [pluckerCoord, hM, Matrix.det_updateRow_smul, Matrix.updateRow_eq_self]
    rfl
  refine ⟨_, isCoframe_of_pluckerCoord_ne_zero (v := v) (fun i x hx => ?_) ?_,
    (hscale v).trans (inv_mul_cancel₀ hv), fun w => ?_⟩
  · by_cases hi : i = 0
    · subst hi
      simp [h.mem_iff.1 hx 0]
    · simpa [hi] using h.mem_iff.1 hx i
  · rw [hscale, inv_mul_cancel₀ hv]
    exact one_ne_zero
  · rw [hscale, mul_inv_cancel_left₀ hv]

/-- The coordinates of two pairs of coframes of the same points are multiples of each other. -/
theorem exists_pairCoord_eq_biscale {W : Grassmannian K V a × Grassmannian K V b}
    {φ φ' : Fin a → Dual K V} {ψ ψ' : Fin b → Dual K V} (h₁ : W.1.IsCoframe φ)
    (h₂ : W.2.IsCoframe ψ) (h₁' : W.1.IsCoframe φ') (h₂' : W.2.IsCoframe ψ') :
    ∃ c d : K, c ≠ 0 ∧ d ≠ 0 ∧ pairCoord φ' ψ' = biscale c d (pairCoord φ ψ) := by
  obtain ⟨c, hc⟩ := h₁.pluckerCoord_proportional h₁'
  obtain ⟨d, hd⟩ := h₂.pluckerCoord_proportional h₂'
  obtain ⟨v, hv⟩ := h₁'.exists_pluckerCoord_ne_zero
  obtain ⟨w, hw⟩ := h₂'.exists_pluckerCoord_ne_zero
  rw [hc] at hv
  rw [hd] at hw
  refine ⟨c, d, left_ne_zero_of_mul hv, left_ne_zero_of_mul hw, funext fun s => ?_⟩
  rcases s with s | s
  · exact hc s
  · exact hd s

/-- A bihomogeneous polynomial that vanishes where one of two given coordinates does vanishes at a
point when it does so at its coframes for which both coordinates are `1`. -/
theorem eval_pairCoord_eq_zero_of_normalised {q : MvPolynomial ((Fin a → V) ⊕ (Fin b → V)) K}
    {N M : ℕ} (hq : IsBihomogeneous q N M) {v : Fin a → V} {w : Fin b → V}
    (hq0 : ∀ e, e (Sum.inl v) = 0 ∨ e (Sum.inr w) = 0 → eval e q = 0)
    {W : Grassmannian K V a × Grassmannian K V b}
    (hW : ∀ φ ψ, W.1.IsCoframe φ → W.2.IsCoframe ψ → pluckerCoord φ v = 1 → pluckerCoord ψ w = 1 →
      eval (pairCoord φ ψ) q = 0) {φ : Fin a → Dual K V} {ψ : Fin b → Dual K V}
    (hφ : W.1.IsCoframe φ) (hψ : W.2.IsCoframe ψ) : eval (pairCoord φ ψ) q = 0 := by
  by_cases hv : pluckerCoord φ v = 0
  · exact hq0 _ (Or.inl hv)
  by_cases hw : pluckerCoord ψ w = 0
  · exact hq0 _ (Or.inr hw)
  obtain ⟨φ', hφ', hv', h⟩ := exists_isCoframe_pluckerCoord_eq_one hφ hv
  obtain ⟨ψ', hψ', hw', h'⟩ := exists_isCoframe_pluckerCoord_eq_one hψ hw
  have he : pairCoord φ ψ = biscale (pluckerCoord φ v) (pluckerCoord ψ w) (pairCoord φ' ψ') :=
    funext fun s => by
      rcases s with s | s
      · exact h s
      · exact h' s
  rw [he, hq, hW φ' ψ' hφ' hψ' hv' hw', mul_zero]

/-- A point outside of a closed set is separated from it by a bihomogeneous polynomial. -/
theorem exists_bihomogeneous_separating {C : Set (Grassmannian K V a × Grassmannian K V b)}
    (hC : IsZariskiClosedPair C) {W : Grassmannian K V a × Grassmannian K V b} (hW : W ∉ C) :
    ∃ (q : MvPolynomial ((Fin a → V) ⊕ (Fin b → V)) K) (N M : ℕ), IsBihomogeneous q N M ∧
      (∀ φ ψ, W.1.IsCoframe φ → W.2.IsCoframe ψ → eval (pairCoord φ ψ) q ≠ 0) ∧
      ∀ U ∈ C, ∀ φ ψ, U.1.IsCoframe φ → U.2.IsCoframe ψ → eval (pairCoord φ ψ) q = 0 := by
  obtain ⟨P, hP⟩ := hC
  obtain ⟨φ₀, hφ₀⟩ := exists_isCoframe W.1
  obtain ⟨ψ₀, hψ₀⟩ := exists_isCoframe W.2
  obtain ⟨v, hv⟩ := hφ₀.exists_pluckerCoord_ne_zero
  obtain ⟨w, hw⟩ := hψ₀.exists_pluckerCoord_ne_zero
  obtain ⟨φ₁, hφ₁, hv₁, -⟩ := exists_isCoframe_pluckerCoord_eq_one hφ₀ hv
  obtain ⟨ψ₁, hψ₁, hw₁, -⟩ := exists_isCoframe_pluckerCoord_eq_one hψ₀ hw
  rw [hP W φ₁ ψ₁ hφ₁ hψ₁] at hW
  push Not at hW
  obtain ⟨p, hp, hpW⟩ := hW
  obtain ⟨q, N, M, hq, hq1, hq0⟩ := exists_isBihomogeneous v w p
  refine ⟨q, N, M, hq, fun φ ψ hφ hψ => ?_, fun U hU φ ψ hφ hψ => ?_⟩
  · obtain ⟨c, d, hc, hd, h⟩ := exists_pairCoord_eq_biscale hφ₁ hψ₁ hφ hψ
    rw [h, hq, hq1 _ hv₁ hw₁]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hc) (pow_ne_zero _ hd)) hpW
  · exact eval_pairCoord_eq_zero_of_normalised hq hq0 (fun φ' ψ' hφ' hψ' hv' hw' =>
      (hq1 _ hv' hw').trans ((hP U φ' ψ' hφ' hψ').1 hU p hp)) hφ hψ

variable {V' : Type*} [AddCommGroup V'] [Module K V'] {a' b' : ℕ}
  {S : Set (Grassmannian K V a × Grassmannian K V b)}
  {T : Set (Grassmannian K V' a' × Grassmannian K V' b')}

/-- A map is regular when it agrees near each point with a regular map. -/
theorem isRegularPairMap_of_locally {g : S → T}
    (h : ∀ x : S, ∃ (S' C : Set (Grassmannian K V a × Grassmannian K V b)) (g' : S' → T),
      IsZariskiClosedPair C ∧ x.1 ∉ C ∧ S ⊆ S' ∪ C ∧ IsRegularPairMap S' T g' ∧
        ∀ (y : S) (hy : y.1 ∈ S'), y.1 ∉ C → g y = g' ⟨y, hy⟩) : IsRegularPairMap S T g := by
  intro x
  obtain ⟨S', C, g', hC, hx, hS, hg', hgg'⟩ := h x
  obtain ⟨F, G, hne, hprop⟩ := hg' ⟨x, (hS x.2).resolve_right hx⟩
  obtain ⟨q, N, M, -, hqx, hqC⟩ := exists_bihomogeneous_separating hC hx
  refine ⟨fun v => q * F v, fun w => q * G w, fun φ ψ hφ hψ => ?_,
    fun y φ ψ φ' ψ' hφ hψ hφ' hψ' => ?_⟩
  · obtain ⟨⟨v, hv⟩, w, hw⟩ := hne φ ψ hφ hψ
    exact ⟨⟨v, by rw [map_mul]; exact mul_ne_zero (hqx φ ψ hφ hψ) hv⟩,
      w, by rw [map_mul]; exact mul_ne_zero (hqx φ ψ hφ hψ) hw⟩
  · simp only [map_mul]
    by_cases hyC : y.1 ∈ C
    · simp [hqC y hyC φ ψ hφ hψ]
    have hy := (hS y.2).resolve_right hyC
    rw [hgg' y hy hyC] at hφ' hψ'
    obtain ⟨hF, hG⟩ := hprop ⟨y, hy⟩ φ ψ φ' ψ' hφ hψ hφ' hψ'
    exact ⟨fun v v' => by rw [mul_left_comm, hF v v', mul_left_comm],
      fun w w' => by rw [mul_left_comm, hG w w', mul_left_comm]⟩

/-- A map to a product is regular when its two components are. -/
theorem isRegularPairMap_pair {c c' : ℕ} {T₁ : Set (Grassmannian K V' a' × Grassmannian K V' c)}
    {T₂ : Set (Grassmannian K V' c' × Grassmannian K V' b')} {g : S → T} {g₁ : S → T₁} {g₂ : S → T₂}
    (h₁ : IsRegularPairMap S T₁ g₁) (h₂ : IsRegularPairMap S T₂ g₂)
    (hg₁ : ∀ y, (g y).1.1 = (g₁ y).1.1) (hg₂ : ∀ y, (g y).1.2 = (g₂ y).1.2) :
    IsRegularPairMap S T g := by
  intro x
  obtain ⟨F, _, hF, hF'⟩ := h₁ x
  obtain ⟨_, G, hG, hG'⟩ := h₂ x
  refine ⟨F, G, fun φ ψ hφ hψ => ⟨(hF φ ψ hφ hψ).1, (hG φ ψ hφ hψ).2⟩,
    fun y φ ψ φ' ψ' hφ hψ hφ' hψ' => ?_⟩
  obtain ⟨φ'', hφ''⟩ := exists_isCoframe (g₂ y).1.1
  obtain ⟨ψ'', hψ''⟩ := exists_isCoframe (g₁ y).1.2
  exact ⟨(hF' y φ ψ φ' ψ'' hφ hψ (hg₁ y ▸ hφ') hψ'').1,
    (hG' y φ ψ φ'' ψ' hφ hψ hφ'' (hg₂ y ▸ hψ')).2⟩

attribute [local instance] Grassmannian.classicalTopology

section Basis

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {n c : ℕ}

/-- The Plücker coordinates that differ in one vector from one that does not vanish are the entries
of a coframe in a basis. -/
theorem isCoframe_rowForms_pluckerCoord_basis (B : Basis (Fin n) ℂ V) {W : Grassmannian ℂ V c}
    {φ : Fin c → Dual ℂ V} (hφ : W.IsCoframe φ) {w : Fin c → V} (hw : pluckerCoord φ w ≠ 0) :
    W.IsCoframe (rowForms B (Matrix.of fun i j =>
      pluckerCoord φ (Function.update w i (B j)) / pluckerCoord φ w)) := by
  have hrow : ∀ i u, rowForms B (Matrix.of fun i j =>
      pluckerCoord φ (Function.update w i (B j)) / pluckerCoord φ w) i u =
        pluckerCoord φ (Function.update w i u) / pluckerCoord φ w := by
    intro i u
    have hlin : ∀ u, pluckerCoord φ (Function.update w i u) =
        Matrix.cramer (Matrix.of fun i k => φ i (w k)) (LinearMap.pi φ u) i := fun u =>
      pluckerCoord_update φ w i u
    let L : V →ₗ[ℂ] ℂ := (pluckerCoord φ w)⁻¹ •
      (LinearMap.proj i ∘ₗ Matrix.cramer (Matrix.of fun i k => φ i (w k)) ∘ₗ LinearMap.pi φ)
    have hL : rowForms B (Matrix.of fun i j =>
        pluckerCoord φ (Function.update w i (B j)) / pluckerCoord φ w) i = L := by
      refine B.ext fun k => ?_
      rw [Basis.constr_basis, Matrix.of_apply, hlin, div_eq_inv_mul]
      rfl
    rw [hL, hlin, div_eq_inv_mul]
    rfl
  refine isCoframe_of_pluckerCoord_ne_zero (v := w) (fun i u hu => ?_) ?_
  · rw [hrow, pluckerCoord, Matrix.det_eq_zero_of_column_eq_zero i fun k => by
      simp [hφ.mem_iff.1 hu k], zero_div]
  · rw [pluckerCoord, show (Matrix.of fun i j => rowForms B _ i (w j)) =
      (1 : Matrix (Fin c) (Fin c) ℂ) from ?_, Matrix.det_one]
    · exact one_ne_zero
    ext i j
    rw [Matrix.of_apply, hrow]
    by_cases hij : i = j
    · subst hij
      rw [Function.update_eq_self, div_self hw, Matrix.one_apply_eq]
    · rw [Matrix.one_apply_ne hij, pluckerCoord, Matrix.det_zero_of_column_eq hij fun k => by
        simp [Function.update_of_ne (Ne.symm hij)], zero_div]

end Basis

/-- The Plücker coordinates that differ in one vector from one that does not vanish are the entries
of a coframe. -/
theorem isCoframe_rowForms_pluckerCoord {n c : ℕ} {W : Grassmannian ℂ (Fin n → ℂ) c}
    {φ : Fin c → Dual ℂ (Fin n → ℂ)} (hφ : W.IsCoframe φ) {w : Fin c → Fin n → ℂ}
    (hw : pluckerCoord φ w ≠ 0) :
    W.IsCoframe (rowForms (Pi.basisFun ℂ (Fin n)) (Matrix.of fun i j =>
      pluckerCoord φ (Function.update w i (Pi.single j 1)) / pluckerCoord φ w)) := by
  simpa only [Pi.basisFun_apply] using
    isCoframe_rowForms_pluckerCoord_basis (Pi.basisFun ℂ (Fin n)) hφ hw

section FiniteDimensional

variable {V V' : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup V'] [Module ℂ V'] [FiniteDimensional ℂ V']

/-- A point of a Grassmannian depends continuously on its Plücker coordinates. -/
theorem continuousAt_of_pluckerCoord {X : Type*} [TopologicalSpace X] {c : ℕ}
    {π : X → Grassmannian ℂ V c} {x : X} {N : Set X} (hN : IsOpen N) (hx : x ∈ N)
    {f : (Fin c → V) → X → ℂ} (hf : ∀ w, Continuous (f w)) (hfx : ∃ w, f w x ≠ 0)
    (h : ∀ y ∈ N, ∀ φ, (π y).IsCoframe φ → ∀ w w',
      pluckerCoord φ w * f w' y = pluckerCoord φ w' * f w y) : ContinuousAt π x := by
  obtain ⟨w, hw⟩ := hfx
  have hO : IsOpen (N ∩ {y | f w y ≠ 0}) := hN.inter (isOpen_ne_fun (hf w) continuous_const)
  refine ((continuousOn_iff_continuous_domRestrict.2 ?_).continuousAt (hO.mem_nhds ⟨hx, hw⟩))
  refine continuous_of_isCoframe_rowForms (B := finBasis ℂ V)
    (A := fun y : ↥(N ∩ {y | f w y ≠ 0}) =>
      Matrix.of fun i j => f (Function.update w i (finBasis ℂ V j)) y / f w y) ?_ fun y => ?_
  · refine continuous_matrix fun i j => ?_
    exact ((hf _).comp continuous_subtype_val).div ((hf w).comp continuous_subtype_val)
      fun y => y.2.2
  obtain ⟨φ, hφ⟩ := exists_isCoframe (π y)
  have hφw : pluckerCoord φ w ≠ 0 := fun h0 => by
    obtain ⟨v, hv⟩ := hφ.exists_pluckerCoord_ne_zero
    have := h y y.2.1 φ hφ v w
    rw [h0, zero_mul] at this
    exact mul_ne_zero hv y.2.2 this
  have hA : (Matrix.of fun i j => f (Function.update w i (finBasis ℂ V j)) y / f w y) =
      Matrix.of fun i j =>
        pluckerCoord φ (Function.update w i (finBasis ℂ V j)) / pluckerCoord φ w :=
    congrArg Matrix.of (funext₂ fun i j => (div_eq_div_iff y.2.2 hφw).2
      ((mul_comm _ _).trans (h y y.2.1 φ hφ _ _)))
  exact hA ▸ isCoframe_rowForms_pluckerCoord_basis _ hφ hφw

/-- Regular maps are continuous for the classical topology. -/
theorem continuous_of_isRegularPairMap {a b a' b' : ℕ}
    {S : Set (Grassmannian ℂ V a × Grassmannian ℂ V b)}
    {T : Set (Grassmannian ℂ V' a' × Grassmannian ℂ V' b')} {g : S → T}
    (hg : IsRegularPairMap S T g) : Continuous g := by
  refine continuous_induced_rng.2 (continuous_iff_continuousAt.2 fun x => ?_)
  obtain ⟨F, G, hne, hprop⟩ := hg x
  let B := finBasis ℂ V
  obtain ⟨N₁, σ₁, hN₁, hs₁, hσ₁, hco₁⟩ := exists_section_rowForms B x.1.1
  obtain ⟨N₂, σ₂, hN₂, hs₂, hσ₂, hco₂⟩ := exists_section_rowForms B x.1.2
  have hfst : Continuous fun y : S => y.1.1 := continuous_fst.comp continuous_subtype_val
  have hsnd : Continuous fun y : S => y.1.2 := continuous_snd.comp continuous_subtype_val
  have hplucker : ∀ {c : ℕ} (v : Fin c → V), Continuous fun A : Matrix (Fin c) (Fin _) ℂ =>
      pluckerCoord (rowForms B A) v := fun v => by
    refine Continuous.matrix_det (continuous_matrix fun i j => ?_)
    simp only [Matrix.of_apply, rowForms_apply, Matrix.mulVec, dotProduct]
    fun_prop
  have hcoord : Continuous fun y : S => pairCoord (rowForms B (σ₁ y.1.1))
      (rowForms B (σ₂ y.1.2)) := continuous_pi fun s => by
    rcases s with s | s
    · exact (hplucker s).comp (hσ₁.comp hfst)
    · exact (hplucker s).comp (hσ₂.comp hsnd)
  have hN : IsOpen {y : S | y.1.1 ∈ N₁ ∧ y.1.2 ∈ N₂} :=
    (hN₁.preimage hfst).inter (hN₂.preimage hsnd)
  obtain ⟨hF, hG⟩ := hne _ _ (hco₁ _ hs₁) (hco₂ _ hs₂)
  refine ContinuousAt.prodMk (continuousAt_of_pluckerCoord hN ⟨hs₁, hs₂⟩
    (fun v => (MvPolynomial.continuous_eval (F v)).comp hcoord) hF fun y hy φ hφ v v' => ?_)
    (continuousAt_of_pluckerCoord hN ⟨hs₁, hs₂⟩
      (fun v => (MvPolynomial.continuous_eval (G v)).comp hcoord) hG fun y hy ψ hψ w w' => ?_)
  · obtain ⟨ψ, hψ⟩ := exists_isCoframe (g y).1.2
    exact (hprop y _ _ φ ψ (hco₁ _ hy.1) (hco₂ _ hy.2) hφ hψ).1 v v'
  · obtain ⟨φ, hφ⟩ := exists_isCoframe (g y).1.1
    exact (hprop y _ _ φ ψ (hco₁ _ hy.1) (hco₂ _ hy.2) hφ hψ).2 w w'

end FiniteDimensional

end FurtherTheory
