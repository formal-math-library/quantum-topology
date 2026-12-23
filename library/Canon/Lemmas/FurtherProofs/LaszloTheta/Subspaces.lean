/-
Subspaces of the vectors of Laurent series given by conditions at points.
-/
import Canon.Lemmas.FurtherProofs.LaszloLoops.Gluings
import Canon.Lemmas.FurtherProofs.LaszloTheta.SectionCovectors
import Canon.Lemmas.FurtherProofs.LaszloTheta.ThetaForm

/-!
# Vectors of functions with conditions at points

The vectors of functions regular off the marked point whose values at the points `x i` are killed by
the covectors `lam i` form a subspace of the vectors of Laurent series, after a shift of the degree.
It is complementary to the vectors of power series if there are as many conditions as functions
with a pole of bounded order and the conditions are independent on these.

## Main definitions

* `LaszloTheta.regularPairs`: vectors of functions with their expansions.
* `LaszloTheta.conditionSpace`: the subspace of the conditions.

## Main results

* `LaszloTheta.exists_section`: functions in the lattice of a gluing give sections of the bundle.
-/

noncomputable section

open Filter Topology
open scoped MatrixGroups
open FlatConnection LaszloLoops Module QuantumRep.SUn UpperHalfPlane

namespace LaszloTheta

variable {g : ℕ} {h : SurfaceGroupExtension g →* SL(2, ℝ)} {N n : ℕ}

/-- The vectors of functions `f` regular off the marked point, with the expansions of `s ^ n * f`
in the coordinate `s = z - i`. -/
def regularPairs (h : SurfaceGroupExtension g →* SL(2, ℝ)) (n : ℕ) (ι : Type*) :
    Submodule ℂ ((ι → ℂ → ℂ) × (ι → LaurentSeries ℂ)) where
  carrier := {p | ∀ i, IsRegularOffOrbit h (p.1 i) ∧
    (p.2 i).IsExpansionAtZero fun s => s ^ n * p.1 i (Complex.I + s)}
  zero_mem' _ := ⟨⟨differentiableOn_const 0, fun _ _ _ => rfl⟩,
    LaurentSeries.IsExpansionAtZero.of_eventuallyEq expansionPairs.zero_mem
      (.of_forall fun _ => (mul_zero _).symm)⟩
  add_mem' hp hp' i := ⟨⟨(hp i).1.1.add (hp' i).1.1, fun x z hz =>
    congrArg₂ (· + ·) ((hp i).1.2 x z hz) ((hp' i).1.2 x z hz)⟩,
      ((hp i).2.add_series (hp' i).2).of_eventuallyEq (.of_forall fun _ => (mul_add _ _ _).symm)⟩
  smul_mem' c _ hp i := ⟨⟨(hp i).1.1.const_smul c, fun x z hz =>
    congrArg (c * ·) ((hp i).1.2 x z hz)⟩,
      ((hp i).2.smul_series c).of_eventuallyEq (.of_forall fun _ => mul_left_comm _ _ _)⟩

/-- The expansions of the vectors of regular functions whose values at the points `x i` are killed
by the covectors `lam i`, multiplied by `s ^ n`. -/
def conditionSpace (h : SurfaceGroupExtension g →* SL(2, ℝ)) (n : ℕ) {q r : ℕ} (x : Fin q → ℍ)
    (lam : Fin q → Fin r → ℂ) : Submodule ℂ (Fin r → LaurentSeries ℂ) where
  carrier := {v | ∃ f, (f, v) ∈ regularPairs h n (Fin r) ∧ ∀ i, ∑ l, lam i l * f l (x i) = 0}
  zero_mem' := ⟨0, zero_mem _, fun i => by simp⟩
  add_mem' := by
    rintro v v' ⟨f, hf, hx⟩ ⟨f', hf', hx'⟩
    exact ⟨f + f', add_mem hf hf', fun i => by
      simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, hx, hx', add_zero]⟩
  smul_mem' := by
    rintro c v ⟨f, hf, hx⟩
    exact ⟨c • f, Submodule.smul_mem _ c hf, fun i => by
      simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm _ c, ← Finset.mul_sum, hx, mul_zero]⟩

/-- The subspace of the conditions is stable under the functions regular off the marked point. -/
theorem smul_mem_conditionSpace {q r : ℕ} {x : Fin q → ℍ} {lam : Fin q → Fin r → ℂ} {f : ℂ → ℂ}
    {c : LaurentSeries ℂ} (hf : IsRegularOffOrbit h f)
    (hc : c.IsExpansionAtZero fun s => f (Complex.I + s)) {v : Fin r → LaurentSeries ℂ}
    (hv : v ∈ conditionSpace h n x lam) : c • v ∈ conditionSpace h n x lam := by
  obtain ⟨u, hu, hx⟩ := hv
  refine ⟨fun l => f * u l, fun l => ⟨⟨hf.1.mul (hu l).1.1, fun y z hz => ?_⟩, ?_⟩, fun i => ?_⟩
  · exact congrArg₂ (· * ·) (hf.2 y z hz) ((hu l).1.2 y z hz)
  · exact (hc.mul_series (hu l).2).of_eventuallyEq (.of_forall fun s => mul_left_comm _ _ _)
  · simp only [Pi.mul_apply, mul_left_comm _ (f _), ← Finset.mul_sum, hx, mul_zero]

/-- **Functions in the lattice of a gluing are sections of the bundle**: the matrices of the gluing
turn them into sections with a pole of order at most `n`. -/
theorem exists_section {M : ℕ} {R : Fin g × Fin 2 → Matrix (Fin M) (Fin M) ℂ}
    {w : List (RootFactor M)} {A B : ℂ → Matrix (Fin M) (Fin M) ℂ}
    (hA : ∀ i j, IsHolomorphicOffOrbit h fun z => A z i j)
    (hR : ∀ (x : Fin g × Fin 2) (z : ℍ), (z : ℂ) ∉ markedOrbit h →
      A ((markedGenerator h x • z : ℍ) : ℂ) = R x * A z)
    (hB : ∀ i j, AnalyticAt ℂ (fun s => B s i j) 0)
    (hAB : ∀ᶠ s in 𝓝[≠] (0 : ℂ), B s = A (Complex.I + s) * loopMatrix w s)
    (hI : ∀ᶠ s in 𝓝[≠] (0 : ℂ), 0 < (Complex.I + s).im ∧ Complex.I + s ∉ markedOrbit h)
    {f : Fin M → ℂ → ℂ} {v : Fin M → LaurentSeries ℂ} (hf : (f, v) ∈ regularPairs h n (Fin M))
    (hv : (seriesMatrix (w.map monomialFactor))⁻¹.1.mulVec v ∈ regularSeries (Fin M) 0) :
    ∃ u ∈ polarSections h R n, ∀ z : ℍ, (z : ℂ) ∉ markedOrbit h →
      u z = (A z).mulVec fun j => f j z := by
  classical
  have hexp := (isMatrixExpansion_loopMatrix w).adjugate
  have hbexp : ∀ i, ((seriesMatrix (w.map monomialFactor))⁻¹.1.mulVec v i).IsExpansionAtZero
      fun s => s ^ n * (loopMatrix w s).adjugate.mulVec (fun j => f j (Complex.I + s)) i :=
    fun i => by
      have h1 := LaurentSeries.isExpansionAtZero_sum_smul Finset.univ (fun _ => 1) _ _ fun j _ =>
        (hexp i j).mul_series (hf j).2
      simp only [one_smul, one_mul] at h1
      refine (h1.of_eventuallyEq (.of_forall fun s => ?_))
      simp only [Pi.mul_apply, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_left_comm (s ^ n)]
  choose b hb hfb hb' using fun i => (hbexp i).exists_eq_zpow_mul (N := 0) (hv i)
  refine ⟨fun z => if 0 < z.im ∧ z ∉ markedOrbit h then (A z).mulVec fun j => f j z else 0,
    ⟨fun i => ?_, fun x z hz => ?_, fun z hz => ?_, fun s => (B s).mulVec fun j => b j s, ?_, ?_⟩,
      fun z hz => if_pos ⟨z.im_pos, hz⟩⟩
  · exact DifferentiableOn.congr (f := fun z => ∑ j, A z i j * f j z)
      (DifferentiableOn.fun_sum fun j _ => (hA i j).mul (hf j).1.1) fun z hz =>
        congrFun (if_pos hz) i
  · have hz' : ((markedGenerator h x • z : ℍ) : ℂ) ∉ markedOrbit h := fun hm =>
      hz ((smul_mem_markedOrbit_iff h (PresentedGroup.of (some x)) z).1 hm)
    beta_reduce
    rw [if_pos ⟨UpperHalfPlane.im_pos _, hz'⟩, if_pos ⟨z.im_pos, hz⟩, hR x z hz,
      Matrix.mulVec_mulVec]
    exact congrArg _ (funext fun j => (hf j).1.2 x z hz)
  · exact if_neg fun hz' => hz.elim (not_le.2 hz'.1) hz'.2
  · refine analyticAt_pi_iff.2 fun i => ?_
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.analyticAt_fun_sum _ fun j _ => (hB i j).mul (hb j)
  · filter_upwards [hAB, hI, eventually_all.2 hfb] with s hs hs' hsb
    have h1 : B s * (loopMatrix w s).adjugate = A (Complex.I + s) := by
      rw [hs, mul_assoc, Matrix.mul_adjugate, det_loopMatrix, one_smul, mul_one]
    have h2 : (fun j => b j s) =
        s ^ n • (loopMatrix w s).adjugate.mulVec fun j => f j (Complex.I + s) :=
      funext fun j => by simpa using (hsb j).symm
    rw [if_pos hs', h2, Matrix.mulVec_smul, Matrix.mulVec_mulVec, h1]

/-- A function whose expansion has a pole of order at most `n` is a section of the trivial line
bundle. -/
theorem exists_polarFunction
    (hI : ∀ᶠ s in 𝓝[≠] (0 : ℂ), 0 < (Complex.I + s).im ∧ Complex.I + s ∉ markedOrbit h)
    {ι : Type*} {f : ι → ℂ → ℂ} {v : ι → LaurentSeries ℂ} (hf : (f, v) ∈ regularPairs h n ι)
    (hv : v ∈ regularSeries ι 0) (l : ι) :
    ∃ u ∈ polarSections h (fun _ => (1 : Matrix (Fin 1) (Fin 1) ℂ)) n,
      ∀ z : ℍ, (z : ℂ) ∉ markedOrbit h → u z = fun _ => f l z := by
  obtain ⟨u, hu, huf⟩ := exists_section (R := fun _ => (1 : Matrix (Fin 1) (Fin 1) ℂ)) (w := [])
    (A := fun _ => 1) (B := fun _ => 1) (f := fun _ => f l) (v := fun _ => v l)
    (fun _ _ => differentiableOn_const _) (fun _ _ _ => (one_mul _).symm)
    (fun _ _ => analyticAt_const) (.of_forall fun s => (one_mul _).symm) hI (fun _ => hf l)
    (fun i k hk => by
      simpa [seriesMatrix] using hv l k hk)
  exact ⟨u, hu, fun z hz => by rw [huf z hz, Matrix.one_mulVec]⟩

/-- A section of the trivial line bundle is a regular function; its expansion. -/
theorem exists_expansion {m : ℕ} {f : ℂ → Fin 1 → ℂ}
    (hf : f ∈ polarSections h (fun _ => (1 : Matrix (Fin 1) (Fin 1) ℂ)) m) (n : ℕ) :
    ∃ c : LaurentSeries ℂ, (∀ k < (n : ℤ) - m, c.coeff k = 0) ∧
      (IsRegularOffOrbit h fun z => f z 0) ∧
        c.IsExpansionAtZero fun s => s ^ n * f (Complex.I + s) 0 := by
  obtain ⟨h1, h2, -, b, hb, hfb⟩ := hf
  obtain ⟨c, hc, hc0⟩ := LaurentSeries.exists_isExpansionAtZero_of_analyticAt
    (analyticAt_pi_iff.1 hb 0)
  refine ⟨HahnSeries.single ((n : ℤ) - m) 1 * c, fun k hk => ?_, ⟨h1 0, fun x z hz => ?_⟩, ?_⟩
  · exact LaurentSeries.mul_mem_orderFrom (LaurentSeries.single_mem_orderFrom 1)
      (LaurentSeries.mem_orderFrom.2 hc0) k (by rwa [add_zero])
  · exact (congrFun (h2 x z hz) 0).trans (by rw [Matrix.one_mulVec])
  · refine ((LaurentSeries.isExpansionAtZero_monomial _ 1).mul_series hc).of_eventuallyEq ?_
    filter_upwards [hfb, self_mem_nhdsWithin] with s hs (hs0 : s ≠ 0)
    rw [Pi.mul_apply, ← hs, Pi.smul_apply, smul_eq_mul, one_mul, ← mul_assoc, ← zpow_natCast s m,
      ← zpow_add₀ hs0, sub_add_cancel, zpow_natCast]

/-- **Functions with a given principal part**, if there are functions with poles of all large
orders. -/
theorem exists_principalPart
    (hpole : ∀ m, n ≤ m → ∃ f ∈ polarSections h (fun _ => (1 : Matrix (Fin 1) (Fin 1) ℂ)) (m + 1),
      f ∉ polarSections h (fun _ => (1 : Matrix (Fin 1) (Fin 1) ℂ)) m) (v : LaurentSeries ℂ) :
    ∃ (f : ℂ → ℂ) (c : LaurentSeries ℂ), IsRegularOffOrbit h f ∧
      (c.IsExpansionAtZero fun s => s ^ n * f (Complex.I + s)) ∧ ∀ k < 0, (v - c).coeff k = 0 := by
  obtain ⟨m, hm⟩ : ∃ m : ℕ, ∀ k < -(m : ℤ), v.coeff k = 0 := by
    obtain ⟨M, hM⟩ := LaurentSeries.exists_mem_orderFrom v
    exact ⟨M.natAbs, fun k hk => hM k (by omega)⟩
  induction m generalizing v with
  | zero =>
    refine ⟨0, 0, ⟨differentiableOn_const 0, fun _ _ _ => rfl⟩,
      LaurentSeries.IsExpansionAtZero.of_eventuallyEq expansionPairs.zero_mem
        (.of_forall fun _ => (mul_zero _).symm), fun k hk => ?_⟩
    rw [sub_zero]
    exact hm k (by simpa using hk)
  | succ m ih =>
    obtain ⟨f, hf, hf'⟩ := hpole (n + m) (Nat.le_add_right _ _)
    obtain ⟨c, hc0, hfreg, hc⟩ := exists_expansion hf n
    have hcm : c.coeff (-(m + 1 : ℕ)) ≠ 0 := fun h0 => hf' <| by
      obtain ⟨b, hb, hfb, -⟩ := hc.exists_eq_zpow_mul (N := -m) fun k hk => by
        rcases lt_or_eq_of_le (show k ≤ -(m + 1 : ℕ) by omega) with hk' | rfl
        · exact hc0 k (by omega)
        · exact h0
      refine ⟨hf.1, hf.2.1, hf.2.2.1, fun s _ => b s, analyticAt_pi_iff.2 fun _ => hb, ?_⟩
      filter_upwards [hfb, self_mem_nhdsWithin] with s hs (hs0 : s ≠ 0)
      funext i
      rw [Subsingleton.elim i 0, Pi.smul_apply, smul_eq_mul, pow_add, mul_comm (s ^ n), mul_assoc,
        hs, zpow_neg, zpow_natCast, mul_inv_cancel_left₀ (pow_ne_zero _ hs0)]
    set a := v.coeff (-(m + 1 : ℕ)) / c.coeff (-(m + 1 : ℕ))
    obtain ⟨f', c', hfreg', hc', hv⟩ := ih (v - a • c) fun k hk => by
      rw [HahnSeries.coeff_sub, HahnSeries.coeff_smul]
      rcases lt_or_eq_of_le (show k ≤ -(m + 1 : ℕ) by omega) with hk' | rfl
      · rw [hm k hk', hc0 k (by omega), smul_zero, sub_zero]
      · rw [smul_eq_mul, div_mul_cancel₀ _ hcm, sub_self]
    refine ⟨fun z => f' z + a * f z 0, c' + a • c, ⟨hfreg'.1.add (hfreg.1.const_mul a),
      fun x z hz => ?_⟩, (hc'.add_series (hc.smul_series a)).of_eventuallyEq
        (.of_forall fun s => ?_), fun k hk => ?_⟩
    · exact congrArg₂ (· + ·) (hfreg'.2 x z hz) (congrArg (a * ·) (hfreg.2 x z hz))
    · rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    · rw [← hv k hk, add_comm, sub_add_eq_sub_sub]

/-- Functions which vanish have no expansion but zero. -/
theorem series_eq_zero
    (hI : ∀ᶠ s in 𝓝[≠] (0 : ℂ), 0 < (Complex.I + s).im ∧ Complex.I + s ∉ markedOrbit h)
    {ι : Type*} {f : ι → ℂ → ℂ} {v : ι → LaurentSeries ℂ} (hf : (f, v) ∈ regularPairs h n ι)
    (h0 : ∀ l (z : ℍ), (z : ℂ) ∉ markedOrbit h → f l z = 0) : v = 0 := by
  funext l
  refine ((hf l).2.of_eventuallyEq (G := fun _ => 0) ?_).eq_zero_series
  filter_upwards [hI] with s hs
  exact mul_eq_zero_of_right _ (h0 l ⟨Complex.I + s, hs.1⟩ hs.2)

/-- Functions with a pole of order at most `n` which satisfy independent conditions vanish. -/
theorem eq_zero_of_conditions
    (hI : ∀ᶠ s in 𝓝[≠] (0 : ℂ), 0 < (Complex.I + s).im ∧ Complex.I + s ∉ markedOrbit h)
    {q r : ℕ} {x : Fin q → ℍ} (hx : ∀ i, (x i : ℂ) ∉ markedOrbit h) {lam : Fin q → Fin r → ℂ}
    (hker : (sectionEquations h (fun _ => (1 : Matrix (Fin 1) (Fin 1) ℂ)) n x lam).ker = ⊥)
    {f : Fin r → ℂ → ℂ} {v : Fin r → LaurentSeries ℂ} (hf : (f, v) ∈ regularPairs h n (Fin r))
    (hv : v ∈ regularSeries (Fin r) 0) (hcond : ∀ i, ∑ l, lam i l * f l (x i) = 0) (l : Fin r)
    (z : ℍ) (hz : (z : ℂ) ∉ markedOrbit h) : f l z = 0 := by
  choose u hu huf using exists_polarFunction hI hf hv
  have hu0 := LinearMap.ker_eq_bot'.1 hker (fun l => ⟨u l, hu l⟩) <| funext fun i => by
    rw [sectionEquations_apply]
    funext j
    simpa [huf _ _ (hx i)] using hcond i
  have h1 := congrFun (huf l z hz) 0
  rw [show u l = 0 from congrArg Subtype.val (congrFun hu0 l)] at h1
  exact h1.symm

/-- If there are as many independent conditions as functions they take all values. -/
theorem IsGoodDegree.surjective_sectionEquations (hn : IsGoodDegree h N n) (hN : 1 ≤ N) {q r : ℕ}
    (hq : q = r * functionCount h n) {x : Fin q → ℍ} {lam : Fin q → Fin r → ℂ}
    (hker : (sectionEquations h (fun _ => (1 : Matrix (Fin 1) (Fin 1) ℂ)) n x lam).ker = ⊥) :
    Function.Surjective
      (sectionEquations h (fun _ => (1 : Matrix (Fin 1) (Fin 1) ℂ)) n x lam) := by
  have := hn.finiteDimensional hN (R := fun _ => (1 : Matrix (Fin 1) (Fin 1) ℂ)) fun _ => one_mem _
  refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).1
    (LinearMap.ker_eq_bot.1 hker)
  simp [Module.finrank_pi_fintype, hq, functionCount]

/-- **The subspace of independent conditions is complementary to the vectors of power series.** -/
theorem IsGoodDegree.isCompl_conditionSpace (hn : IsGoodDegree h N n) (hN : 1 ≤ N)
    (hI : ∀ᶠ s in 𝓝[≠] (0 : ℂ), 0 < (Complex.I + s).im ∧ Complex.I + s ∉ markedOrbit h)
    {q r : ℕ} (hq : q = r * functionCount h n) {x : Fin q → ℍ}
    (hx : ∀ i, (x i : ℂ) ∉ markedOrbit h) {lam : Fin q → Fin r → ℂ}
    (hker : (sectionEquations h (fun _ => (1 : Matrix (Fin 1) (Fin 1) ℂ)) n x lam).ker = ⊥) :
    IsCompl (conditionSpace h n x lam) (regularSeries (Fin r) 0) := by
  have hsurj := hn.surjective_sectionEquations hN hq hker
  refine ⟨Submodule.disjoint_def.2 fun v hv hv0 => ?_, codisjoint_iff.2 <| eq_top_iff.2
    fun v _ => ?_⟩
  · obtain ⟨f, hf, hcond⟩ := hv
    exact series_eq_zero hI hf (eq_zero_of_conditions hI hx hker hf hv0 hcond)
  · choose f c hf hc hvc using fun l => exists_principalPart hn.exists_pole (v l)
    obtain ⟨u, hu⟩ := hsurj fun i _ => ∑ l, lam i l * f l (x i)
    choose c' hc0' hf' hc' using fun l => exists_expansion (u l).2 n
    have h1 : (f, c) ∈ regularPairs h n (Fin r) := fun l => ⟨hf l, hc l⟩
    have h2 : (fun l z => (u l).1 z 0, c') ∈ regularPairs h n (Fin r) := fun l => ⟨hf' l, hc' l⟩
    have h3 := sub_mem h1 h2
    rw [Prod.mk_sub_mk] at h3
    refine Submodule.mem_sup.2 ⟨c - c', ⟨_, h3, fun i => ?_⟩, v - (c - c'), fun l k hk => ?_,
      add_sub_cancel _ _⟩
    · have h1 := congrFun (congrFun hu i) 0
      rw [sectionEquations_apply] at h1
      simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, ← h1]
      simp
    · have h1 := hvc l k hk
      have h2 := hc0' l k (by simpa using hk)
      simp only [Pi.sub_apply, HahnSeries.coeff_sub] at h1 ⊢
      rw [h2, sub_zero, h1]

end LaszloTheta
