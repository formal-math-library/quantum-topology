/-
The union of two logarithmically trivial compact sets meeting in two points separates the plane
into exactly two components.
-/
import Canon.Lemmas.Jordan.Arc
import Canon.Lemmas.Jordan.Components

/-!
# Two pieces meeting in two points

Let `A₁` and `A₂` be compact subsets of the plane on which every continuous nowhere vanishing
function has a continuous logarithm (for instance two arcs), and suppose that `A₁ ∩ A₂` consists
of exactly two points `p ≠ q`.  Then the complement of `A₁ ∪ A₂` is not connected
(`Jordan.not_isPreconnected_compl_union`, for connected pieces), and among three points of the
complement two lie in the same component (`Jordan.mem_connectedComponentIn_of_three`).  Hence
the inside of `A₁ ∪ A₂` is a nonempty connected open set: the complement has exactly two
components.

The first statement is proved by comparing, for a point `b`, the two branches of the logarithm
of `z - b` along `A₁` and along `A₂`: if they always matched, the function
`b ↦ (b - p) / (b - q)` would have a continuous logarithm on the plane without `p` and `q`.
The second statement is the multiplicative independence of the functions `z - a`, for `a` in
distinct bounded components.
-/

open Set Metric ContinuousLog

namespace Jordan

/-- **Logarithmic variation along a piece.** Let `A` be a compact connected logarithmically
trivial subset of the plane and let `p q ∈ A`.  For `b ∉ A` the difference `φ p - φ q` is the
same for all continuous logarithms `φ` of `z - b` on `A`, and it depends continuously on `b`. -/
theorem exists_continuousOn_logDiff {A : Set ℂ} (hA : IsLogTrivial A) (hc : IsCompact A)
    (hconn : IsPreconnected A) {p q : ℂ} (hp : p ∈ A) (hq : q ∈ A) :
    ∃ D : ℂ → ℂ, ContinuousOn D Aᶜ ∧ (∀ b ∉ A, Complex.exp (D b) = (p - b) / (q - b)) ∧
      ∀ b ∉ A, ∀ φ : ℂ → ℂ, ContinuousOn φ A → (∀ z ∈ A, z - b = Complex.exp (φ z)) →
        φ p - φ q = D b := by
  classical
  have hne : ∀ b ∉ A, ∀ z ∈ A, z - b ≠ 0 := fun b hb z hz h0 =>
    hb (by rwa [sub_eq_zero.1 h0] at hz)
  have hex : ∀ b, b ∉ A → HasLogOn (fun z => z - b) A := fun b hb =>
    hA _ (by fun_prop) (hne b hb)
  -- uniqueness of the variation
  have huniq : ∀ b ∉ A, ∀ φ ψ : ℂ → ℂ, ContinuousOn φ A → (∀ z ∈ A, z - b = Complex.exp (φ z)) →
      ContinuousOn ψ A → (∀ z ∈ A, z - b = Complex.exp (ψ z)) → φ p - φ q = ψ p - ψ q := by
    intro b _ φ ψ hφ hφe hψ hψe
    obtain ⟨n, hn⟩ := exists_int_of_exp_eq hconn hφ hψ
      (fun x hx => (hφe x hx).symm.trans (hψe x hx)) hp
    rw [hn p hp, hn q hq]
    ring
  let D : ℂ → ℂ := fun b => if h : b ∉ A then (hex b h).choose p - (hex b h).choose q else 0
  have hD : ∀ b ∉ A, ∀ φ : ℂ → ℂ, ContinuousOn φ A → (∀ z ∈ A, z - b = Complex.exp (φ z)) →
      φ p - φ q = D b := by
    intro b hb φ hφ hφe
    simp only [D, dif_pos hb]
    exact huniq b hb φ _ hφ hφe (hex b hb).choose_spec.1 (hex b hb).choose_spec.2
  refine ⟨D, ?_, ?_, hD⟩
  · intro b₀ hb₀
    refine ContinuousAt.continuousWithinAt ?_
    obtain ⟨φ₀, hφ₀, hφ₀e⟩ := hex b₀ hb₀
    have hr : 0 < infDist b₀ A := (hc.isClosed.notMem_iff_infDist_pos ⟨p, hp⟩).1 hb₀
    have hdist : ∀ z ∈ A, infDist b₀ A ≤ dist z b₀ := fun z hz => by
      rw [dist_comm]; exact infDist_le_dist_of_mem hz
    -- the explicit local formula
    have hformula : ∀ b ∈ ball b₀ (infDist b₀ A), D b = D b₀
        + (Complex.log ((p - b) / (p - b₀)) - Complex.log ((q - b) / (q - b₀))) := by
      intro b hb
      rw [mem_ball] at hb
      have hbA : b ∉ A := fun hbA => by
        have := hdist b hbA
        linarith
      have hslit : ∀ z ∈ A, (z - b) / (z - b₀) ∈ Complex.slitPlane := fun z hz =>
        div_mem_slitPlane (by rw [dist_comm b₀ b]; linarith [hdist z hz])
      have hψ : ContinuousOn (fun z => φ₀ z + Complex.log ((z - b) / (z - b₀))) A := by
        refine hφ₀.add (ContinuousOn.clog ?_ hslit)
        exact ContinuousOn.div (by fun_prop) (by fun_prop) (hne b₀ hb₀)
      have hψe : ∀ z ∈ A, z - b = Complex.exp (φ₀ z + Complex.log ((z - b) / (z - b₀))) := by
        intro z hz
        rw [Complex.exp_add, ← hφ₀e z hz, Complex.exp_log (Complex.slitPlane_ne_zero (hslit z hz))]
        have := hne b₀ hb₀ z hz
        field_simp
      rw [← hD b hbA _ hψ hψe, ← hD b₀ hb₀ φ₀ hφ₀ hφ₀e]
      ring
    have hcont : ContinuousAt (fun b => D b₀
        + (Complex.log ((p - b) / (p - b₀)) - Complex.log ((q - b) / (q - b₀)))) b₀ := by
      have hp0 : p - b₀ ≠ 0 := by
        have := hne b₀ hb₀ p hp
        exact this
      have hq0 : q - b₀ ≠ 0 := hne b₀ hb₀ q hq
      refine continuousAt_const.add (ContinuousAt.sub ?_ ?_)
      · refine ContinuousAt.clog ?_ ?_
        · exact ContinuousAt.div (by fun_prop) continuousAt_const hp0
        · rw [div_self hp0]; exact Complex.one_mem_slitPlane
      · refine ContinuousAt.clog ?_ ?_
        · exact ContinuousAt.div (by fun_prop) continuousAt_const hq0
        · rw [div_self hq0]; exact Complex.one_mem_slitPlane
    refine hcont.congr ?_
    filter_upwards [ball_mem_nhds b₀ hr] with b hb
    exact (hformula b hb).symm
  · intro b hb
    obtain ⟨φ, hφ, hφe⟩ := hex b hb
    rw [← hD b hb φ hφ hφe, Complex.exp_sub, ← hφe p hp, ← hφe q hq]

/-- **Separation.** If two compact connected logarithmically trivial sets meet in exactly two
points, the complement of their union is not connected. -/
theorem not_isPreconnected_compl_union {A₁ A₂ : Set ℂ} (h₁ : IsLogTrivial A₁)
    (h₂ : IsLogTrivial A₂) (hc₁ : IsCompact A₁) (hc₂ : IsCompact A₂) (hconn₁ : IsPreconnected A₁)
    (hconn₂ : IsPreconnected A₂) {p q : ℂ} (hpq : p ≠ q) (hinter : A₁ ∩ A₂ = {p, q}) :
    ¬ IsPreconnected (A₁ ∪ A₂)ᶜ := by
  intro hpre
  have hp : p ∈ A₁ ∩ A₂ := by rw [hinter]; exact mem_insert _ _
  have hq : q ∈ A₁ ∩ A₂ := by rw [hinter]; exact mem_insert_of_mem _ rfl
  have hJ : IsCompact (A₁ ∪ A₂) := hc₁.union hc₂
  -- step 1: every `z - b` has a logarithm on the union
  have hlogJ : ∀ b ∉ A₁ ∪ A₂, HasLogOn (fun z => z - b) (A₁ ∪ A₂) := by
    intro b hb
    obtain ⟨a₀, ha₀⟩ := outside_nonempty hJ
    obtain ⟨R, hR⟩ := hJ.isBounded.subset_closedBall (0 : ℂ)
    -- a far away point
    set a₁ : ℂ := ((|R| + 1 : ℝ) : ℂ) with ha₁
    have ha₁R : a₁ ∉ closedBall (0 : ℂ) R := by
      simp only [ha₁, mem_closedBall, dist_zero_right, Complex.norm_real, not_le]
      rw [Real.norm_of_nonneg (by positivity)]
      linarith [le_abs_self R]
    have ha₁J : a₁ ∉ A₁ ∪ A₂ := fun h => ha₁R (hR h)
    have hfar : HasLogOn (fun z => z - a₁) (A₁ ∪ A₂) := by
      refine (hasLogOn_of_isCompact_convex (isCompact_closedBall (0 : ℂ) R)
        (convex_closedBall _ _) (f := fun z => z - a₁) (by fun_prop) ?_).mono hR
      intro z hz h0
      exact ha₁R (by rwa [sub_eq_zero.1 h0] at hz)
    have hmem : b ∈ connectedComponentIn (A₁ ∪ A₂)ᶜ a₁ :=
      hpre.subset_connectedComponentIn ha₁J Subset.rfl hb
    have hdiv := hasLogOn_div_of_mem_connectedComponentIn hJ.isClosed hmem
    refine (hfar.div hdiv).congr fun z hz => ?_
    have h1 : z - a₁ ≠ 0 := fun h0 => ha₁J (by rwa [sub_eq_zero.1 h0] at hz)
    have h2 : z - b ≠ 0 := fun h0 => hb (by rwa [sub_eq_zero.1 h0] at hz)
    field_simp
  -- step 2: the two variations
  obtain ⟨D₁, hD₁c, hD₁e, hD₁⟩ := exists_continuousOn_logDiff h₁ hc₁ hconn₁ hp.1 hq.1
  obtain ⟨D₂, hD₂c, hD₂e, hD₂⟩ := exists_continuousOn_logDiff h₂ hc₂ hconn₂ hp.2 hq.2
  have hagree : ∀ b ∉ A₁ ∪ A₂, D₁ b = D₂ b := by
    intro b hb
    obtain ⟨φ, hφ, hφe⟩ := hlogJ b hb
    have hb1 : b ∉ A₁ := fun h => hb (Or.inl h)
    have hb2 : b ∉ A₂ := fun h => hb (Or.inr h)
    rw [← hD₁ b hb1 φ (hφ.mono subset_union_left) fun z hz => hφe z (Or.inl hz),
      ← hD₂ b hb2 φ (hφ.mono subset_union_right) fun z hz => hφe z (Or.inr hz)]
  -- step 3: a logarithm of `(p - b) / (q - b)` on a circle about `p`
  have hr : 0 < dist p q / 2 := by
    have := dist_pos.2 hpq
    positivity
  set r : ℝ := dist p q / 2 with hrdef
  set S₁ : Set ℂ := sphere p r ∩ {b | infDist b A₂ ≤ infDist b A₁} with hS₁
  set S₂ : Set ℂ := sphere p r ∩ {b | infDist b A₁ ≤ infDist b A₂} with hS₂
  have hS₁c : IsClosed S₁ :=
    isClosed_sphere.inter (isClosed_le (continuous_infDist_pt A₂) (continuous_infDist_pt A₁))
  have hS₂c : IsClosed S₂ :=
    isClosed_sphere.inter (isClosed_le (continuous_infDist_pt A₁) (continuous_infDist_pt A₂))
  have hSunion : S₁ ∪ S₂ = sphere p r := by
    ext b
    simp only [hS₁, hS₂, mem_union, mem_inter_iff, mem_ofPred_eq]
    constructor
    · rintro (h | h) <;> exact h.1
    · intro h
      rcases le_total (infDist b A₂) (infDist b A₁) with h' | h'
      · exact Or.inl ⟨h, h'⟩
      · exact Or.inr ⟨h, h'⟩
  have hnotpq : ∀ b ∈ sphere p r, b ∉ ({p, q} : Set ℂ) := by
    intro b hb hbpq
    rw [mem_sphere] at hb
    rcases hbpq with rfl | rfl
    · rw [dist_self] at hb; linarith
    · rw [dist_comm, hrdef] at hb
      linarith [dist_pos.2 hpq]
  have hS₁A : ∀ b ∈ S₁, b ∉ A₁ := by
    intro b hb hbA
    have h0 : infDist b A₁ = 0 := infDist_zero_of_mem hbA
    have h1 : infDist b A₂ = 0 := le_antisymm (h0 ▸ hb.2) infDist_nonneg
    have hbA2 : b ∈ A₂ := (hc₂.isClosed.mem_iff_infDist_zero ⟨p, hp.2⟩).2 h1
    exact hnotpq b hb.1 (hinter ▸ ⟨hbA, hbA2⟩)
  have hS₂A : ∀ b ∈ S₂, b ∉ A₂ := by
    intro b hb hbA
    have h0 : infDist b A₂ = 0 := infDist_zero_of_mem hbA
    have h1 : infDist b A₁ = 0 := le_antisymm (h0 ▸ hb.2) infDist_nonneg
    have hbA1 : b ∈ A₁ := (hc₁.isClosed.mem_iff_infDist_zero ⟨p, hp.1⟩).2 h1
    exact hnotpq b hb.1 (hinter ▸ ⟨hbA1, hbA⟩)
  have hglue : HasLogOn (fun b => (p - b) / (q - b)) (sphere p r) := by
    rw [← hSunion]
    refine HasLogOn.of_eqOn_inter hS₁c hS₂c (φ := D₁) (ψ := D₂) (hD₁c.mono hS₁A) (hD₂c.mono hS₂A)
      (fun b hb => (hD₁e b (hS₁A b hb)).symm) (fun b hb => (hD₂e b (hS₂A b hb)).symm) ?_
    rintro b ⟨hb1, hb2⟩
    exact hagree b fun h => h.elim (hS₁A b hb1) (hS₂A b hb2)
  -- step 4: contradiction with the winding of `b - p` about `p`
  have hqball : q ∉ closedBall p r := by
    rw [mem_closedBall, dist_comm, hrdef]
    linarith [dist_pos.2 hpq]
  have hq' : HasLogOn (fun b => q - b) (sphere p r) := by
    refine (hasLogOn_of_isCompact_convex (isCompact_closedBall p r) (convex_closedBall _ _)
      (f := fun b => q - b) (by fun_prop) ?_).mono sphere_subset_closedBall
    intro b hb h0
    exact hqball (by rwa [← sub_eq_zero.1 h0] at hb)
  have hfin : HasLogOn (fun b => (b - p) ^ (1 : ℤ)) (sphere p r) := by
    refine ((hglue.mul hq').mul (hasLogOn_const (c := (-1 : ℂ)) (by norm_num) _)).congr
      fun b hb => ?_
    have h2 : q - b ≠ 0 := fun h0 => hqball (sphere_subset_closedBall (by
      rwa [← sub_eq_zero.1 h0] at hb))
    rw [zpow_one]
    field_simp
    ring
  exact one_ne_zero (eq_zero_of_hasLogOn_zpow_sphere hr hfin)

/-- Two logarithms on two closed pieces that differ by the same multiple of `2 π i` at the two
common points can be glued. -/
theorem hasLogOn_union_of_eq {A₁ A₂ : Set ℂ} (hc₁ : IsClosed A₁) (hc₂ : IsClosed A₂) {p q : ℂ}
    (hinter : A₁ ∩ A₂ = {p, q}) {f φ₁ φ₂ : ℂ → ℂ} (hφ₁ : ContinuousOn φ₁ A₁)
    (hφ₂ : ContinuousOn φ₂ A₂) (he₁ : ∀ z ∈ A₁, f z = Complex.exp (φ₁ z))
    (he₂ : ∀ z ∈ A₂, f z = Complex.exp (φ₂ z)) {m : ℤ}
    (hp : φ₁ p = φ₂ p + m * (2 * Real.pi * Complex.I))
    (hq : φ₁ q = φ₂ q + m * (2 * Real.pi * Complex.I)) : HasLogOn f (A₁ ∪ A₂) := by
  refine HasLogOn.of_eqOn_inter hc₁ hc₂ (φ := φ₁)
    (ψ := fun z => φ₂ z + m * (2 * Real.pi * Complex.I)) hφ₁ (hφ₂.add continuousOn_const) he₁
    (fun z hz => ?_) ?_
  · rw [he₂ z hz, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  · intro x hx
    rw [hinter] at hx
    rcases hx with rfl | rfl
    · exact hp
    · exact hq

/-- On each of two logarithmically trivial pieces a nowhere vanishing function has a logarithm;
at the two common points the two logarithms differ by integer multiples of `2 π i`. -/
theorem exists_logs_on_pieces {A₁ A₂ : Set ℂ} (h₁ : IsLogTrivial A₁) (h₂ : IsLogTrivial A₂)
    {p q : ℂ} (hp : p ∈ A₁ ∩ A₂) (hq : q ∈ A₁ ∩ A₂) {f : ℂ → ℂ} (hf : ContinuousOn f (A₁ ∪ A₂))
    (hf0 : ∀ z ∈ A₁ ∪ A₂, f z ≠ 0) :
    ∃ (φ₁ φ₂ : ℂ → ℂ) (m n : ℤ), ContinuousOn φ₁ A₁ ∧ ContinuousOn φ₂ A₂ ∧
      (∀ z ∈ A₁, f z = Complex.exp (φ₁ z)) ∧ (∀ z ∈ A₂, f z = Complex.exp (φ₂ z)) ∧
      φ₁ p = φ₂ p + m * (2 * Real.pi * Complex.I) ∧
      φ₁ q = φ₂ q + n * (2 * Real.pi * Complex.I) := by
  obtain ⟨φ₁, hφ₁, he₁⟩ := h₁ f (hf.mono subset_union_left) fun z hz => hf0 z (Or.inl hz)
  obtain ⟨φ₂, hφ₂, he₂⟩ := h₂ f (hf.mono subset_union_right) fun z hz => hf0 z (Or.inr hz)
  obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1 ((he₁ p hp.1).symm.trans (he₂ p hp.2))
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 ((he₁ q hq.1).symm.trans (he₂ q hq.2))
  exact ⟨φ₁, φ₂, m, n, hφ₁, hφ₂, he₁, he₂, hm, hn⟩

/-- An identity between integer powers used to isolate a factor `x ^ β`. -/
theorem zpow_mul_zpow_neg_mul (x y w : ℂ) (β : ℤ) :
    x ^ β * (y ^ (-β) * w) = (x / y) ^ β * w := by
  rw [div_zpow, zpow_neg, div_eq_mul_inv]
  ring

/-- An identity between integer powers used to isolate a factor `y ^ α`. -/
theorem zpow_mul_mul_zpow_neg (x y w : ℂ) (α : ℤ) :
    y ^ α * (w * x ^ (-α)) = w * (x / y) ^ (-α) := by
  rw [div_zpow, zpow_neg y α, div_eq_mul_inv, inv_inv]
  ring

/-- **At most two components.** If two compact logarithmically trivial sets meet in exactly two
points, then among three points of the complement of their union two lie in the same
component. -/
theorem mem_connectedComponentIn_of_three {A₁ A₂ : Set ℂ} (h₁ : IsLogTrivial A₁)
    (h₂ : IsLogTrivial A₂) (hc₁ : IsCompact A₁) (hc₂ : IsCompact A₂) {p q : ℂ}
    (hinter : A₁ ∩ A₂ = {p, q}) {a b c : ℂ} (ha : a ∉ A₁ ∪ A₂) (hb : b ∉ A₁ ∪ A₂)
    (hc : c ∉ A₁ ∪ A₂) (hab : b ∉ connectedComponentIn (A₁ ∪ A₂)ᶜ a)
    (hbc : c ∉ connectedComponentIn (A₁ ∪ A₂)ᶜ b) :
    c ∈ connectedComponentIn (A₁ ∪ A₂)ᶜ a := by
  by_contra hac
  set J : Set ℂ := A₁ ∪ A₂ with hJdef
  have hJ : IsCompact J := hc₁.union hc₂
  have hp : p ∈ A₁ ∩ A₂ := by rw [hinter]; exact mem_insert _ _
  have hq : q ∈ A₁ ∩ A₂ := by rw [hinter]; exact mem_insert_of_mem _ rfl
  have hza : ∀ z ∈ J, z - a ≠ 0 := fun z hz h0 => ha (by rwa [sub_eq_zero.1 h0] at hz)
  have hzb : ∀ z ∈ J, z - b ≠ 0 := fun z hz h0 => hb (by rwa [sub_eq_zero.1 h0] at hz)
  have hzc : ∀ z ∈ J, z - c ≠ 0 := fun z hz h0 => hc (by rwa [sub_eq_zero.1 h0] at hz)
  -- the two quotients and their logarithms on the pieces
  obtain ⟨φ₁, φ₂, m, n, hφ₁, hφ₂, he₁, he₂, hm, hn⟩ :=
    exists_logs_on_pieces h₁ h₂ hp hq (f := fun z => (z - a) / (z - b))
      (ContinuousOn.div (by fun_prop) (by fun_prop) hzb) fun z hz => div_ne_zero (hza z hz) (hzb z hz)
  obtain ⟨ψ₁, ψ₂, m', n', hψ₁, hψ₂, he₁', he₂', hm', hn'⟩ :=
    exists_logs_on_pieces h₁ h₂ hp hq (f := fun z => (z - b) / (z - c))
      (ContinuousOn.div (by fun_prop) (by fun_prop) hzc) fun z hz => div_ne_zero (hzb z hz) (hzc z hz)
  have hα : m - n ≠ 0 := by
    intro h0
    have hmn : m = n := sub_eq_zero.1 h0
    apply hab
    refine mem_connectedComponentIn_of_hasLogOn hJ ha hb ?_
    exact hasLogOn_union_of_eq hc₁.isClosed hc₂.isClosed hinter hφ₁ hφ₂ he₁ he₂ hm (hmn ▸ hn)
  have hβ : m' - n' ≠ 0 := by
    intro h0
    have hmn : m' = n' := sub_eq_zero.1 h0
    apply hbc
    refine mem_connectedComponentIn_of_hasLogOn hJ hb hc ?_
    exact hasLogOn_union_of_eq hc₁.isClosed hc₂.isClosed hinter hψ₁ hψ₂ he₁' he₂' hm' (hmn ▸ hn')
  set α : ℤ := m - n with hαdef
  set β : ℤ := m' - n' with hβdef
  -- the combination with matching logarithms
  have hg : HasLogOn (fun z => ((z - a) / (z - b)) ^ β * ((z - b) / (z - c)) ^ (-α)) J := by
    refine hasLogOn_union_of_eq hc₁.isClosed hc₂.isClosed hinter
      (φ₁ := fun z => β * φ₁ z - α * ψ₁ z) (φ₂ := fun z => β * φ₂ z - α * ψ₂ z)
      (m := β * m - α * m')
      ((continuousOn_const.mul hφ₁).sub (continuousOn_const.mul hψ₁))
      ((continuousOn_const.mul hφ₂).sub (continuousOn_const.mul hψ₂)) ?_ ?_ ?_ ?_
    · intro z hz
      rw [Complex.exp_sub, Complex.exp_int_mul, Complex.exp_int_mul, ← he₁ z hz, ← he₁' z hz,
        zpow_neg, ← div_eq_mul_inv]
    · intro z hz
      rw [Complex.exp_sub, Complex.exp_int_mul, Complex.exp_int_mul, ← he₂ z hz, ← he₂' z hz,
        zpow_neg, ← div_eq_mul_inv]
    · rw [hm, hm']
      push_cast
      ring
    · rw [hn, hn']
      have : (β : ℂ) * n - α * n' = β * m - α * m' := by
        have hint : β * n - α * n' = β * m - α * m' := by
          rw [hαdef, hβdef]; ring
        exact_mod_cast hint
      push_cast
      linear_combination (2 * Real.pi * Complex.I) * this
  -- no bounded component can contain `a` or `c`
  have hcl : ∀ x y : ℂ, y ∉ J → y ∉ connectedComponentIn Jᶜ x →
      ∀ z ∈ closure (connectedComponentIn Jᶜ x), z - y ≠ 0 := by
    intro x y hy hyx z hz h0
    rw [sub_eq_zero.1 h0] at hz
    exact (closure_connectedComponentIn_compl_subset hJ.isClosed x hz).elim hyx hy
  have hba : a ∉ connectedComponentIn Jᶜ b := fun h => hab (by
    rw [← connectedComponentIn_eq h]; exact mem_connectedComponentIn hb)
  have hcb : b ∉ connectedComponentIn Jᶜ c := fun h => hbc (by
    rw [← connectedComponentIn_eq h]; exact mem_connectedComponentIn hc)
  have hca : a ∉ connectedComponentIn Jᶜ c := fun h => hac (by
    rw [← connectedComponentIn_eq h]; exact mem_connectedComponentIn hc)
  have hUa : ¬ Bornology.IsBounded (connectedComponentIn Jᶜ a) := by
    intro hbdd
    have hb0 := hcl a b hb hab
    have hc0 := hcl a c hc hac
    refine hβ (eq_zero_of_hasLogOn_zpow_mul hJ ha hbdd
      (h := fun z => (z - b) ^ (-β) * ((z - b) / (z - c)) ^ (-α)) ?_ ?_ (hg.congr fun z hz => ?_))
    · refine ContinuousOn.mul (ContinuousOn.zpow₀ (by fun_prop) _ fun z hz => Or.inl (hb0 z hz))
        (ContinuousOn.zpow₀ (ContinuousOn.div (by fun_prop) (by fun_prop) hc0) _ fun z hz =>
          Or.inl (div_ne_zero (hb0 z hz) (hc0 z hz)))
    · intro z hz
      exact mul_ne_zero (zpow_ne_zero _ (hb0 z hz))
        (zpow_ne_zero _ (div_ne_zero (hb0 z hz) (hc0 z hz)))
    · exact zpow_mul_zpow_neg_mul _ _ _ _
  have hUc : ¬ Bornology.IsBounded (connectedComponentIn Jᶜ c) := by
    intro hbdd
    have ha0 := hcl c a ha hca
    have hb0 := hcl c b hb hcb
    refine hα (eq_zero_of_hasLogOn_zpow_mul hJ hc hbdd
      (h := fun z => ((z - a) / (z - b)) ^ β * (z - b) ^ (-α)) ?_ ?_ (hg.congr fun z hz => ?_))
    · refine ContinuousOn.mul
        (ContinuousOn.zpow₀ (ContinuousOn.div (by fun_prop) (by fun_prop) hb0) _ fun z hz =>
          Or.inl (div_ne_zero (ha0 z hz) (hb0 z hz)))
        (ContinuousOn.zpow₀ (by fun_prop) _ fun z hz => Or.inl (hb0 z hz))
    · intro z hz
      exact mul_ne_zero (zpow_ne_zero _ (div_ne_zero (ha0 z hz) (hb0 z hz)))
        (zpow_ne_zero _ (hb0 z hz))
    · exact zpow_mul_mul_zpow_neg _ _ _ _
  exact hac (mem_connectedComponentIn_of_not_isBounded hJ hUa hUc)

/-- The inside of the union of two compact logarithmically trivial sets meeting in exactly two
points is preconnected. -/
theorem isPreconnected_inside_union {A₁ A₂ : Set ℂ} (h₁ : IsLogTrivial A₁) (h₂ : IsLogTrivial A₂)
    (hc₁ : IsCompact A₁) (hc₂ : IsCompact A₂) {p q : ℂ} (hinter : A₁ ∩ A₂ = {p, q}) :
    IsPreconnected (inside (A₁ ∪ A₂)) := by
  have hJ : IsCompact (A₁ ∪ A₂) := hc₁.union hc₂
  rcases (inside (A₁ ∪ A₂)).eq_empty_or_nonempty with h | ⟨a, ha⟩
  · rw [h]; exact isPreconnected_empty
  have : inside (A₁ ∪ A₂) = connectedComponentIn (A₁ ∪ A₂)ᶜ a := by
    refine Subset.antisymm (fun b hb => ?_) (connectedComponentIn_subset_inside ha)
    by_contra hab
    obtain ⟨c, hc⟩ := outside_nonempty hJ
    have hbc : c ∉ connectedComponentIn (A₁ ∪ A₂)ᶜ b := fun h =>
      (connectedComponentIn_subset_inside hb h).2 |> hc.2
    have := mem_connectedComponentIn_of_three h₁ h₂ hc₁ hc₂ hinter ha.1 hb.1 hc.1 hab hbc
    exact hc.2 (connectedComponentIn_subset_inside ha this).2
  rw [this]
  exact isPreconnected_connectedComponentIn

/-- **Two components.** If two compact connected logarithmically trivial sets meet in exactly
two points, the inside of their union is a nonempty connected set. -/
theorem isConnected_inside_union {A₁ A₂ : Set ℂ} (h₁ : IsLogTrivial A₁) (h₂ : IsLogTrivial A₂)
    (hc₁ : IsCompact A₁) (hc₂ : IsCompact A₂) (hconn₁ : IsPreconnected A₁)
    (hconn₂ : IsPreconnected A₂) {p q : ℂ} (hpq : p ≠ q) (hinter : A₁ ∩ A₂ = {p, q}) :
    IsConnected (inside (A₁ ∪ A₂)) :=
  ⟨inside_nonempty_of_not_isPreconnected (hc₁.union hc₂)
      (not_isPreconnected_compl_union h₁ h₂ hc₁ hc₂ hconn₁ hconn₂ hpq hinter),
    isPreconnected_inside_union h₁ h₂ hc₁ hc₂ hinter⟩

end Jordan
