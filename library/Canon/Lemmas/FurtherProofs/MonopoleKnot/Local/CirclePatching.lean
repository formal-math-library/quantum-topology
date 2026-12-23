/-
Patching of maps to the unit circle with convergent ratios.
-/
import Canon.Lemmas.Gauge.Patching.Exhaustion
import Canon.Lemmas.Gauge.Patching.LimitCocycle
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Patching maps to the unit circle

Let the ratios of maps to the unit circle which are defined on the sets of an open cover converge
with all derivatives.  If the manifold retracts smoothly to the members of an exhaustion by compact
sets, there are maps on the whole manifold whose ratios with the given ones converge as well.

## Main result

* `FurtherProofs.MonopoleKnot.exists_global_of_ratio`: the maps on the whole manifold.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Filter SmoothConvergence GaugePatching

noncomputable section

namespace FurtherProofs.MonopoleKnot

/-- The unit circle is a smooth retract of the plane without the origin. -/
private theorem isRetractGroup_circle :
    IsRetractGroup {z : ℂ | ‖z‖ = 1} {z | z ≠ 0} fun z => ‖z‖⁻¹ • z where
  isUnit z hz := isUnit_iff_ne_zero.2 (norm_ne_zero_iff.1 (hz.trans_ne one_ne_zero))
  one_mem := norm_one
  mul_mem z hz w hw := (norm_mul z w).trans (by rw [hz, hw, one_mul])
  inverse_mem z hz := by
    show ‖Ring.inverse z‖ = 1
    rw [Ring.inverse_eq_inv', norm_inv, hz, inv_one]
  isOpen := isOpen_ne
  one_mem_nhd := one_ne_zero
  contDiffOn z hz := (((contDiffAt_norm ℝ hz).inv (norm_ne_zero_iff.2 hz)).smul
    contDiffAt_id).contDiffWithinAt
  mapsTo z hz := by
    show ‖‖z‖⁻¹ • z‖ = 1
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hz)]
  eq_self z hz _ := by
    show ‖z‖⁻¹ • z = z
    rw [hz, inv_one, one_smul]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]

variable (I) in
/-- The map `f` to the unit circle is smooth at `x`. -/
private def IsGood (f : M → ℂ) (x : M) : Prop := ContMDiffAt I 𝓘(ℝ, ℂ) ∞ f x ∧ ‖f x‖ = 1

section Good

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]

variable {f f' : M → ℂ} {x : M}

theorem contMDiffAt_div (hf : ContMDiffAt I 𝓘(ℝ, ℂ) ∞ f x) (hf' : ContMDiffAt I 𝓘(ℝ, ℂ) ∞ f' x)
    (h0 : f' x ≠ 0) : ContMDiffAt I 𝓘(ℝ, ℂ) ∞ (fun y => f y / f' y) x := by
  have h1 : ContDiffAt ℝ ∞ (fun p : ℂ × ℂ => p.1 / p.2) (f x, f' x) := by
    simp only [div_eq_mul_inv]
    exact contDiffAt_fst.mul (contDiffAt_snd.inv h0)
  exact ContDiffAt.comp_contMDiffAt (f := fun y => (f y, f' y)) h1 (hf.prodMk_space hf')

private theorem IsGood.ne_zero (h : IsGood I f x) : f x ≠ 0 :=
  norm_ne_zero_iff.1 (h.2.trans_ne one_ne_zero)

private theorem IsGood.mul (h : IsGood I f x) (h' : IsGood I f' x) :
    IsGood I (fun y => f y * f' y) x :=
  ⟨(contDiff_mul (𝕜 := ℝ) (𝔸 := ℂ)).contDiffAt.comp_contMDiffAt (h.1.prodMk_space h'.1), by
    rw [norm_mul, h.2, h'.2, one_mul]⟩

private theorem IsGood.div (h : IsGood I f x) (h' : IsGood I f' x) :
    IsGood I (fun y => f y / f' y) x :=
  ⟨contMDiffAt_div h.1 h'.1 h'.ne_zero, by rw [norm_div, h.2, h'.2, div_one]⟩

private theorem IsGood.congr (h : IsGood I f x) (hf : f' =ᶠ[𝓝 x] f) : IsGood I f' x :=
  ⟨h.1.congr_of_eventuallyEq hf, by rw [hf.eq_of_nhds, h.2]⟩

end Good

/-- **Maps on the whole manifold** whose ratios with local maps to the unit circle converge. -/
theorem exists_global_of_ratio {κ : Type*} [Countable κ] {U : κ → Set M} (hU : ∀ a, IsOpen (U a))
    (hcov : ⋃ a, U a = univ) (hfin : LocallyFinite U) {C : ℕ → Set M} (hC : ∀ m, IsCompact (C m))
    (hC' : ∀ m, C m ⊆ interior (C (m + 1))) (hCU : ⋃ m, C m = univ) {r : ℕ → M → M}
    (hr : ∀ m, ContMDiff I I ∞ (r m)) (hrC : ∀ m, EqOn (r m) id (C m))
    (hrC' : ∀ m x, r m x ∈ C (m + 1)) {g : ℕ → κ → M → ℂ}
    (hg : ∀ n a, ∀ x ∈ U a, ContMDiffAt I 𝓘(ℝ, ℂ) ∞ (g n a) x ∧ ‖g n a x‖ = 1)
    {q : κ → κ → M → ℂ} (hq : ∀ a b, ∀ x ∈ U a ∩ U b,
      TendstoNearM I atTop (fun n y => g n a y / g n b y) (q a b) x) :
    ∃ (G : ℕ → M → ℂ) (w : κ → M → ℂ), (∀ n, ContMDiff I 𝓘(ℝ, ℂ) ∞ (G n) ∧ ∀ x, ‖G n x‖ = 1) ∧
      ∀ a, ∀ x ∈ U a, TendstoNearM I atTop (fun n y => G n y / g n a y) (w a) x ∧ w a x ≠ 0 := by
  classical
  have : SecondCountableTopology H := I.secondCountableTopology
  have : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
  have hgood (n : ℕ) (a : κ) (x : M) (hx : x ∈ U a) : IsGood I (g n a) x := hg n a x hx
  have hmono : Monotone C := monotone_nat_of_le_succ fun m => (hC' m).trans interior_subset
  -- the limits of the ratios are a cocycle
  have hq1 (a b : κ) (x : M) (hx : x ∈ U a ∩ U b) : ‖q a b x‖ = 1 :=
    tendsto_nhds_unique (hq a b x hx).tendsto_apply.norm (tendsto_const_nhds.congr fun n =>
      ((hgood n a x hx.1).div (hgood n b x hx.2)).2.symm)
  have hqc (a b c : κ) (x : M) (hx : x ∈ U a ∩ U b ∩ U c) : q a b x * q b c x = q a c x :=
    tendsto_nhds_unique ((hq a b x hx.1).tendsto_apply.mul (hq b c x ⟨hx.1.2, hx.2⟩).tendsto_apply)
      ((hq a c x ⟨hx.1.1, hx.2⟩).tendsto_apply.congr fun n =>
        (div_mul_div_cancel₀ (hgood n b x hx.1.2).ne_zero).symm)
  obtain ⟨h, hh1, hh2⟩ := exists_conjugation_exhaustion (I := I) isRetractGroup_circle hU hq
    (fun a b => Eventually.of_forall fun n x hx =>
      ((hgood n a x hx.1).div (hgood n b x hx.2)).symm)
    hq1 (fun a b c => Eventually.of_forall fun n x hx =>
      div_mul_div_cancel₀ (hgood n b x hx.1.2).ne_zero) hqc hC hmono
    (fun m => hcov ▸ subset_univ (C m))
  set f : ℕ → κ → M → ℂ := fun n a x => h n a x * g n a x with hf
  let D : ℕ → Set M := fun m => interior (C (m + 2))
  have hCD (m : ℕ) : C (m + 1) ⊆ D m := hC' (m + 1)
  have hDD (m : ℕ) : D m ⊆ D (m + 1) := interior_mono (hmono (Nat.le_succ (m + 2)))
  let P : ℕ → ℕ → Prop := fun m n => ∀ a b, ∀ x ∈ D m ∩ (U a ∩ U b),
    IsGood I (f n a) x ∧ f n a x = q a b x * f n b x
  have hP (m : ℕ) : ∀ᶠ n in atTop, P m n := by
    have hF : {a | (U a ∩ C (m + 2)).Nonempty}.Finite :=
      hfin.finite_nonempty_inter_compact (hC (m + 2))
    filter_upwards [(eventually_all_finite hF).2 fun a _ => (eventually_all_finite hF).2 fun b _ =>
      hh2 a b (m + 2)] with n hn a b x hx
    have hx' := interior_subset hx.1
    obtain ⟨h1, h2, h3⟩ := hn a ⟨x, hx.2.1, hx'⟩ b ⟨x, hx.2.2, hx'⟩ x hx
    refine ⟨IsGood.mul ⟨h2, h1⟩ (hgood n a x hx.2.1), ?_⟩
    have h4 := (hgood n b x hx.2.2).ne_zero
    rw [hf, ← mul_assoc, ← h3, mul_assoc, div_mul_cancel₀ _ h4]
  choose N hN using fun m => eventually_atTop.1 (hP m)
  choose idx hidx using fun x => mem_iUnion.1 (hcov.symm ▸ mem_univ x : x ∈ ⋃ a, U a)
  have hPN (m : ℕ) : P m (N m) := hN m _ le_rfl
  have hPN' (m : ℕ) : P m (N (m + 1)) := fun a b x hx => hPN (m + 1) a b x ⟨hDD m hx.1, hx.2⟩
  -- two families with the same cocycle have a common ratio
  have hratio {m n : ℕ} {t : κ → M → ℂ} (hn : P m n)
      (ht : ∀ a b, ∀ x ∈ D m ∩ (U a ∩ U b), t a x ≠ 0 ∧ t a x = q a b x * t b x) {a : κ} {x : M}
      (hx : x ∈ D m ∩ U a) : f n (idx x) x / t (idx x) x = f n a x / t a x := by
    have h1 : x ∈ D m ∩ (U (idx x) ∩ U a) := ⟨hx.1, hidx x, hx.2⟩
    rw [(hn _ a x h1).2, (ht _ a x h1).2, mul_div_mul_left]
    exact norm_ne_zero_iff.1 ((hq1 _ a x h1.2).trans_ne one_ne_zero)
  -- the corrections which make the trivialisations of the cocycle agree
  let c : ℕ → M → ℂ := fun m x => f (N (m + 1)) (idx x) x / f (N m) (idx x) x
  have hc {m : ℕ} {a : κ} {x : M} (hx : x ∈ D m ∩ U a) :
      c m x = f (N (m + 1)) a x / f (N m) a x :=
    hratio (hPN' m) (fun a b x hx => ⟨(hPN m a b x hx).1.ne_zero, (hPN m a b x hx).2⟩) hx
  have hcg {m : ℕ} {x : M} (hx : x ∈ D m) : IsGood I (c m) x := by
    have h1 : x ∈ D m ∩ (U (idx x) ∩ U (idx x)) := ⟨hx, hidx x, hidx x⟩
    refine ((hPN' m _ _ x h1).1.div (hPN m _ _ x h1).1).congr ?_
    filter_upwards [(isOpen_interior.inter (hU (idx x))).mem_nhds ⟨hx, hidx x⟩] with y hy
    exact hc hy
  let e : ℕ → M → ℂ := fun m x => ∏ j ∈ Finset.range m, c j (r j x)
  have he (m : ℕ) (x : M) : IsGood I (e m) x := by
    induction m with
    | zero => exact ⟨by simpa [e] using contMDiffAt_const, by simp [e]⟩
    | succ m ih =>
      have h1 : IsGood I (fun y => c m (r m y)) x :=
        have h2 := hcg (hCD m (hrC' m x))
        ⟨h2.1.comp x (hr m x), h2.2⟩
      simpa [e, Finset.prod_range_succ] using ih.mul h1
  let t : ℕ → κ → M → ℂ := fun m a x => f (N m) a x / e m x
  have ht {m : ℕ} {a : κ} {x : M} (hx : x ∈ C m) (ha : x ∈ U a) : t (m + 1) a x = t m a x := by
    have hxD : x ∈ D m := hCD m (hmono m.le_succ hx)
    have h1 : e (m + 1) x = e m x * (f (N (m + 1)) a x / f (N m) a x) := by
      rw [← hc ⟨hxD, ha⟩]
      simp [e, Finset.prod_range_succ, hrC m hx]
    have h2 := (hPN' m a a x ⟨hxD, ha, ha⟩).1.ne_zero
    have h3 := (hPN m a a x ⟨hxD, ha, ha⟩).1.ne_zero
    have h4 := (he m x).ne_zero
    simp only [t, h1]
    field_simp
  have hT {m : ℕ} {a : κ} {x : M} (hx : x ∈ C m) (ha : x ∈ U a) (k : ℕ) :
      t (m + k) a x = t m a x := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [← ih]
      exact ht (hmono (Nat.le_add_right m k) hx) ha
  have hex (x : M) : ∃ m, x ∈ C m := mem_iUnion.1 (hCU.symm ▸ mem_univ x)
  let τ : κ → M → ℂ := fun a x => t (Nat.find (hex x)) a x
  have hτ {m : ℕ} {a : κ} {x : M} (hx : x ∈ C m) (ha : x ∈ U a) : τ a x = t m a x := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.find_le (h := hex x) hx)
    exact (hT (Nat.find_spec (hex x)) ha k).symm
  have hτg {a : κ} {x : M} (ha : x ∈ U a) : IsGood I (τ a) x := by
    obtain ⟨m, hm⟩ := hex x
    have hx : x ∈ interior (C (m + 1)) := hC' m hm
    have hxD : x ∈ D (m + 1) := hCD _ (hmono (Nat.le_succ _) (interior_subset hx))
    refine ((hPN (m + 1) a a x ⟨hxD, ha, ha⟩).1.div (he (m + 1) x)).congr ?_
    filter_upwards [(isOpen_interior.inter (hU a)).mem_nhds ⟨hx, ha⟩] with y hy
    exact hτ (interior_subset hy.1) hy.2
  have hτc {a b : κ} {x : M} (hx : x ∈ U a ∩ U b) : τ a x = q a b x * τ b x := by
    obtain ⟨m, hm⟩ := hex x
    rw [hτ hm hx.1, hτ hm hx.2, ← mul_div_assoc,
      ← (hPN m a b x ⟨hCD m (hmono m.le_succ hm), hx⟩).2]
  -- the maps on the whole manifold
  let ψ : ℕ → M → ℂ := fun n x => f n (idx x) x / τ (idx x) x
  have hψ {m n : ℕ} {a : κ} {x : M} (hn : P m n) (hx : x ∈ D m ∩ U a) : ψ n x = f n a x / τ a x :=
    hratio hn (fun a b x hx => ⟨(hτg hx.2.1).ne_zero, hτc hx.2⟩) hx
  have hψg {m n : ℕ} {x : M} (hn : P m n) (hx : x ∈ D m) : IsGood I (ψ n) x := by
    refine ((hn _ _ x ⟨hx, hidx x, hidx x⟩).1.div (hτg (hidx x))).congr ?_
    filter_upwards [(isOpen_interior.inter (hU (idx x))).mem_nhds ⟨hx, hidx x⟩] with y hy
    exact hψ hn hy
  let μ : ℕ → ℕ := fun n => Nat.findGreatest (fun m => N m ≤ n) n
  have hμ (m : ℕ) : ∀ᶠ n in atTop, m ≤ μ n ∧ N (μ n) ≤ n := by
    filter_upwards [eventually_ge_atTop (max m (N m))] with n hn
    exact ⟨Nat.le_findGreatest (le_of_max_le_left hn) (le_of_max_le_right hn),
      Nat.findGreatest_spec (P := fun m => N m ≤ n) (le_of_max_le_left hn) (le_of_max_le_right hn)⟩
  let G : ℕ → M → ℂ := fun n x => if N (μ n) ≤ n then ψ n (r (μ n) x) else 1
  refine ⟨G, fun a x => (τ a x)⁻¹, fun n => ?_, fun a x hx => ⟨?_, inv_ne_zero (hτg hx).ne_zero⟩⟩
  · by_cases hn : N (μ n) ≤ n
    · have h1 (x : M) : IsGood I (fun y => ψ n (r (μ n) y)) x :=
        have h2 := hψg (hN _ n hn) (hCD _ (hrC' (μ n) x))
        ⟨h2.1.comp x (hr _ x), h2.2⟩
      simp only [G, if_pos hn]
      exact ⟨fun x => (h1 x).1, fun x => (h1 x).2⟩
    · simp only [G, if_neg hn]
      exact ⟨contMDiff_const, fun x => norm_one⟩
  · obtain ⟨m, hm⟩ := hex x
    have hx' : x ∈ interior (C (m + 1)) := hC' m hm
    have h1 : TendstoNearM I (atTop : Filter ℕ) (fun _ y => (τ a y)⁻¹) (fun y => (τ a y)⁻¹) x :=
      tendstoNearM_const (hU a) hx fun y hy =>
        ((contDiffAt_inv ℝ (hτg hy).ne_zero).comp_contMDiffAt (hτg hy).1).contMDiffWithinAt
    refine ((hh1 a (m + 1) x ⟨hx', hx⟩).comp₂ h1 (Φ := (· * ·)) contDiff_mul).congr
      ((isOpen_interior.inter (hU a)).mem_nhds ⟨hx', hx⟩) ?_ fun y _ => (one_mul _).symm
    filter_upwards [hμ (m + 1)] with n hn y hy
    have hyC : y ∈ C (μ n) := hmono hn.1 (interior_subset hy.1)
    have h2 := hψ (hN _ n hn.2) ⟨hCD _ (hmono (Nat.le_succ _) hyC), hy.2⟩
    have h3 := (hgood n a y hy.2).ne_zero
    simp only [G, if_pos hn.2]
    rw [hrC _ hyC, id, h2, hf]
    field_simp

end FurtherProofs.MonopoleKnot
