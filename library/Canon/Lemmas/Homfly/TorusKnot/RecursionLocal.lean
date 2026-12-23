/-
The one-variable facts and the local facts at a ramification point that the recursion uses.
-/
import Canon.Lemmas.Homfly.TorusKnot.Curve
import Canon.Lemmas.Homfly.TorusKnot.ExpansionData
import Canon.Lemmas.Homfly.TorusKnot.ExpansionCoordinate
import Canon.Lemmas.TopologicalRecursion.LinearLoopEquation
import Canon.Lemmas.TopologicalRecursion.RegularisedDiagonal

/-!
# Preparations for the recursion

`CurveSetting` lists what the recursion needs of a curve with framing `f` and parameter `λ`; for
the torus knot `f = Q / P`, `λ = l²` and `dx = P (1 - f θ log V) / s`.

## Main results

* `Homfly.TorusKnot.sum_splits`: splittings of a list as subsets.
* `Homfly.TorusKnot.exists_logBranch_valueDiff`: `y - y ∘ σ` is `(L - L ∘ σ) / P` for a branch
  `L` of `log V`.
* `Homfly.TorusKnot.vanishesAt_oneOne`: the diagonal of the bidifferential at conjugate points.
* `Homfly.TorusKnot.CurveSetting.exists_stableFunction`,
  `Homfly.TorusKnot.CurveSetting.exists_annulusFunction`: the
  functions with the coefficients of expansion data.
-/

noncomputable section

namespace Homfly.TorusKnot

open Filter TopologicalRecursion
open scoped Topology

/-! ### Splittings -/

/-- The splittings of an image list are the images of the splittings. -/
theorem splits_map {α β : Type*} (k : α → β) :
    ∀ L : List α, splits (L.map k) = (splits L).map fun S => (S.1.map k, S.2.map k)
  | [] => rfl
  | x :: L => by
    simp only [List.map_cons, splits, splits_map k L, List.flatMap_map, List.map_flatMap]
    exact List.flatMap_congr fun S _ => by simp

/-- A sum over the splittings of a list without repetition is one over its subsets. -/
theorem sum_splits {α M : Type*} [DecidableEq α] [AddCommMonoid M] (L : List α) (hL : L.Nodup)
    (G : List α → List α → M)
    (hG : ∀ A A' B B', List.Perm A A' → List.Perm B B' → G A B = G A' B') :
    ((splits L).map fun S => G S.1 S.2).sum =
      ∑ J ∈ L.toFinset.powerset, G J.toList (L.toFinset \ J).toList := by
  induction L generalizing G with
  | nil => simp [splits]
  | cons x L ih =>
    obtain ⟨hx, hL'⟩ := List.nodup_cons.1 hL
    have h := ih hL' (fun A B => G (x :: A) B + G A (x :: B)) fun A A' B B' hA hB => by
      rw [hG _ _ _ _ (hA.cons x) hB, hG _ _ _ _ hA (hB.cons x)]
    have hl : ∀ (L : List (List α × List α)),
        ((L.flatMap fun S => [(x :: S.1, S.2), (S.1, x :: S.2)]).map fun S => G S.1 S.2).sum =
          (L.map fun S => G (x :: S.1) S.2 + G S.1 (x :: S.2)).sum := fun L => by
      induction L with
      | nil => rfl
      | cons S L ih => simp [ih, add_assoc]
    have hx' : x ∉ L.toFinset := by simpa using hx
    rw [splits, hl, h, List.toFinset_cons, Finset.sum_powerset_insert hx', Finset.sum_add_distrib,
      add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun J hJ => hG _ _ _ _ (List.Perm.refl _) ?_
      have hxJ : x ∉ J := fun e => hx' (Finset.mem_powerset.1 hJ e)
      rw [Finset.insert_sdiff_of_notMem _ hxJ]
      exact (Finset.toList_insert (fun e => hx' (Finset.mem_sdiff.1 e).1)).symm
    · refine Finset.sum_congr rfl fun J hJ => hG _ _ _ _ ?_ ?_
      · exact (Finset.toList_insert fun e => hx' (Finset.mem_powerset.1 hJ e)).symm
      · rw [Finset.insert_sdiff_insert, Finset.sdiff_insert_of_notMem hx']

/-- The sum over the splittings of a tuple as a sum over subsets of its indices. -/
theorem sum_splits_ofFn {α M : Type*} [AddCommMonoid M] {n : ℕ} (K : Fin n → α)
    (G : List α → List α → M)
    (hG : ∀ A A' B B', List.Perm A A' → List.Perm B B' → G A B = G A' B') :
    ((splits (List.ofFn K)).map fun S => G S.1 S.2).sum =
      ∑ J : Finset (Fin n),
        G (List.ofFn (K ∘ J.orderEmbOfFin rfl)) (List.ofFn (K ∘ Jᶜ.orderEmbOfFin rfl)) := by
  classical
  have h := sum_splits (List.finRange n) (List.nodup_finRange n)
    (fun A B => G (A.map K) (B.map K)) fun A A' B B' hA hB => hG _ _ _ _ (hA.map K) (hB.map K)
  rw [List.ofFn_eq_map, splits_map, List.map_map]
  refine h.trans ?_
  have huniv : (List.finRange n).toFinset = Finset.univ := by ext i; simp
  rw [huniv, Finset.powerset_univ]
  have hp : ∀ J : Finset (Fin n),
      List.Perm (J.toList.map K) (List.ofFn (K ∘ J.orderEmbOfFin rfl)) := fun J => by
    rw [← List.map_ofFn]
    refine (List.perm_of_nodup_nodup_toFinset_eq J.nodup_toList
      (List.nodup_ofFn.2 (J.orderEmbOfFin rfl).injective) ?_).map K
    ext i
    rw [Finset.toList_toFinset, List.mem_toFinset, List.mem_ofFn', Finset.range_orderEmbOfFin,
      Finset.mem_coe]
  exact Finset.sum_congr rfl fun J _ => hG _ _ _ _ (hp J)
    ((Finset.compl_eq_univ_sdiff J).symm ▸ hp Jᶜ)

/-! ### At a ramification point -/

variable {P Q : ℕ} {l : ℂˣ} {a : ℂ} {σ : ℂ → ℂ}

/-- **A branch of `log V`**: the difference of `y` at conjugate points is the difference of the
branch over `P`. -/
theorem exists_logBranch_valueDiff {cy dd : ℤ} (hcd : (P : ℤ) * dd + (Q : ℤ) * cy = 1)
    (h0 : a ≠ 0) (h1 : a ≠ 1) (h2 : (l : ℂ) ^ 2 * a ≠ 1)
    (hσ : IsDeckInvolution (spectralDx P Q l) a σ) :
    ∃ L : ℂ → ℂ, AnalyticAt ℂ L a ∧
      (∀ᶠ s in 𝓝 a, s * deriv L s = logDerivV ((l : ℂ) ^ 2) s) ∧
      ∀ᶠ z in 𝓝 a, (P : ℂ) * valueDiff (spectralDy cy dd l) z (σ z) = L z - L (σ z) := by
  obtain ⟨G, hG, hG', hGe⟩ := exists_valueDiff_eq_sub (analyticAt_spectralDy (c := cy) (d := dd)
    h0 h1 h2)
  obtain ⟨X, hX, hX', -⟩ := exists_valueDiff_eq_sub (analyticAt_spectralDx (P := P) (Q := Q)
    h0 h1 h2)
  obtain ⟨hσa, hσan, -, hσe, -⟩ := hσ
  have hlim : Tendsto σ (𝓝 a) (𝓝 a) := by
    have := hσan.continuousAt.tendsto
    rwa [hσa] at this
  have hd : ∀ᶠ z in 𝓝 a, HasDerivAt (fun w => X w - X (σ w)) 0 z := by
    filter_upwards [hX', hlim.eventually hX', hX.eventually_analyticAt,
      hlim.eventually hX.eventually_analyticAt, hσan.eventually_analyticAt, hσe]
      with z e1 e2 a1 a2 a3 e3
    refine (a1.differentiableAt.hasDerivAt.fun_sub
      (a2.differentiableAt.hasDerivAt.comp z a3.differentiableAt.hasDerivAt)).congr_deriv ?_
    rw [e1, e2, e3, sub_self]
  have hXσ : ∀ᶠ z in 𝓝 a, X z = X (σ z) := by
    obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff.1 hd
    filter_upwards [Metric.ball_mem_nhds a hε] with z hz
    have h := Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball a ε).isPreconnected
      (fun w hw => (hb hw).differentiableAt.differentiableWithinAt)
      (fun w hw => (hb hw).deriv) hz (Metric.mem_ball_self hε)
    rwa [hσa, sub_self, sub_eq_zero] at h
  have hcd' : (P : ℂ) * dd + (Q : ℂ) * cy = 1 := by exact_mod_cast hcd
  refine ⟨fun s => (P : ℂ) * G s - (cy : ℂ) * X s,
    (analyticAt_const.fun_mul hG).fun_sub (analyticAt_const.fun_mul hX), ?_, ?_⟩
  · filter_upwards [hG', hX', hG.eventually_analyticAt, hX.eventually_analyticAt,
      eventually_ne_nhds h0, eventually_ne_nhds h1,
      (continuousAt_const.mul continuousAt_id).eventually_ne h2] with s e1 e2 a1 a2 hs hs1 hs2
    rw [((a1.differentiableAt.hasDerivAt.const_mul (P : ℂ)).fun_sub
      (a2.differentiableAt.hasDerivAt.const_mul (cy : ℂ))).deriv, e1, e2,
      spectralDy_eq hs hs1 hs2, spectralDx_eq hs hs1 hs2, logDerivV]
    linear_combination (s * (-1 / (1 - s) + (l : ℂ) ^ 2 / (1 - (l : ℂ) ^ 2 * s))) * hcd'
  · filter_upwards [(tendsto_id.prodMk_nhds hlim).eventually hGe, hXσ] with z e1 e2
    simp only [id_eq] at e1
    rw [e1, e2]
    ring

/-- The Schwarzian derivative of an invariant differential at conjugate points. -/
theorem eventually_schwarzianOf_comp {q : ℂ → ℂ} (hq : AnalyticAt ℂ q a)
    (hσ : IsDeckInvolution q a σ) :
    ∀ᶠ z in 𝓝[≠] a, q (σ z) ≠ 0 →
      schwarzianOf q z =
        schwarzianOf q (σ z) * deriv σ z ^ 2 + schwarzianOf (deriv σ) z := by
  obtain ⟨hσa, hσan, hσd, hσe, -⟩ := hσ
  obtain ⟨G, hG, hG', -⟩ := exists_valueDiff_eq_sub hq
  have hlim : Tendsto σ (𝓝 a) (𝓝 a) := by
    have := hσan.continuousAt.tendsto
    rwa [hσa] at this
  have hne : ∀ᶠ z in 𝓝 a, deriv σ z ≠ 0 :=
    hσan.deriv.continuousAt.eventually_ne (by rw [hσd]; norm_num)
  filter_upwards [mem_nhdsWithin_of_mem_nhds hG'.eventually_nhds,
    mem_nhdsWithin_of_mem_nhds (hlim.eventually hG'.eventually_nhds),
    mem_nhdsWithin_of_mem_nhds (hlim.eventually hG.eventually_analyticAt),
    mem_nhdsWithin_of_mem_nhds hσan.eventually_analyticAt,
    mem_nhdsWithin_of_mem_nhds hσe.eventually_nhds, mem_nhdsWithin_of_mem_nhds hne]
    with z e1 e2 a1 a2 e3 e4 hqz
  obtain ⟨d1, d2, d3⟩ := deriv_three_of_eventuallyEq (h := fun w => G (σ w)) a1 a2 EventuallyEq.rfl
  have f1 : deriv (deriv G) (σ z) = deriv q (σ z) := Filter.EventuallyEq.deriv_eq e2
  have f2 : deriv (deriv (deriv G)) (σ z) = deriv (deriv q) (σ z) :=
    (Filter.EventuallyEq.deriv e2).deriv_eq
  have hcomp : deriv (fun w => G (σ w)) =ᶠ[𝓝 z] q := by
    have hc : Tendsto σ (𝓝 z) (𝓝 (σ z)) := a2.continuousAt.tendsto
    filter_upwards [hc.eventually e2, a2.eventually_analyticAt,
      hc.eventually a1.eventually_analyticAt,
      e3] with w g1 g2 g3 g4
    have hd := (g3.differentiableAt.hasDerivAt.comp w g2.differentiableAt.hasDerivAt).deriv
    rw [Function.comp_def] at hd
    rw [hd, g1, g4]
  have g1 : deriv (fun w => G (σ w)) z = q z := hcomp.self_of_nhds
  have g2 : deriv (deriv (fun w => G (σ w))) z = deriv q z := hcomp.deriv_eq
  have g3 : deriv (deriv (deriv (fun w => G (σ w)))) z = deriv (deriv q) z :=
    hcomp.deriv.deriv_eq
  rw [e2.self_of_nhds, g1] at d1
  rw [f1, e2.self_of_nhds, g2] at d2
  rw [f2, f1, e2.self_of_nhds, g3] at d3
  simp only [schwarzianOf, ← d2, ← d3, ← d1]
  field_simp
  ring

/-- **The diagonal of the bidifferential** at conjugate points. -/
theorem vanishesAt_oneOne {q : ℂ → ℂ} (hq : AnalyticAt ℂ q a) (h0 : q a = 0)
    (h1 : deriv q a ≠ 0) (hσ : IsDeckInvolution q a σ) :
    VanishesAt (fun z => 2 * ((σ z - z) ^ 2)⁻¹ * deriv σ z -
      1 / 6 * (schwarzianOf q z + schwarzianOf q (σ z) * deriv σ z ^ 2)) a := by
  obtain ⟨r, hr, he⟩ := hσ.exists_regularised_eq hq h0 h1
  refine ⟨fun z => 1 / 6 * ((z - a) ^ 2 * r z),
    analyticAt_const.fun_mul (((analyticAt_id.fun_sub analyticAt_const).fun_pow 2).fun_mul hr),
    by simp, ?_⟩
  have hne : ∀ᶠ z in 𝓝[≠] a, q (σ z) ≠ 0 := by
    have h : HasDerivAt q (deriv q a) a := hq.differentiableAt.hasDerivAt
    have := h.eventually_ne (c := 0) h1
    exact hσ.tendsto_nhdsNE.eventually this
  filter_upwards [he, eventually_schwarzianOf_comp hq hσ, hne] with z e1 e2 e3
  rw [← e1, e2 e3, ← neg_sub z (σ z), neg_sq, div_eq_mul_inv]
  ring

/-! ### The functions with the coefficients of expansion data -/

/-- The coefficients of `dζ / ζ`. -/
theorem zetaCoeff_kern_div (f lam : ℂ) (m : ℤ) :
    zetaCoeff f lam (fun s => kern f lam s / s) m = if m = 0 then 1 else 0 := by
  set ρ := zetaCoord f lam with hρdef
  have hρ : AnalyticAt ℂ ρ 0 := analyticAt_zetaCoord f lam
  have he : (fun s => kern f lam s / s) =ᶠ[𝓝[≠] 0] fun s => deriv ρ s / ρ s := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (eventually_deriv_zetaCoord f lam),
      self_mem_nhdsWithin] with s h (hs : s ≠ 0)
    rw [hρdef, h, zetaCoord, mul_comm s, mul_div_mul_left _ _ (show vPow lam (-f) s ≠ 0 from
      Complex.exp_ne_zero _)]
  rw [zetaCoeff_congr he]
  have hd : deriv ρ 0 ≠ 0 := by rw [hρdef, deriv_zetaCoord_zero]; exact one_ne_zero
  rcases lt_or_ge m 0 with hm | hm
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = -((k + 1 : ℕ) : ℤ) := ⟨(-m - 1).toNat, by omega⟩
    rw [if_neg (by omega), show -((k + 1 : ℕ) : ℤ) = 0 - ((k + 1 : ℕ) : ℤ) by ring,
      ← zetaCoeff_mul_pow, zetaCoeff]
    refine (residue_congr (g := fun s => deriv ρ s * ρ s ^ k * vPow lam (f * (0 : ℤ)) s) ?_).trans
      (residue_eq_zero_of_analyticAt
        ((hρ.deriv.fun_mul (hρ.fun_pow k)).fun_mul (analyticAt_vPow _ _)))
    filter_upwards [self_mem_nhdsWithin] with s (hs : s ≠ 0)
    have h2 : ρ s ≠ 0 := mul_ne_zero hs (Complex.exp_ne_zero _)
    rw [← hρdef, pow_succ, zpow_zero, inv_one, mul_one]
    field_simp
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hm
    have hp := residue_pow_inv (0 : ℂ) (n + 1)
    simp only [sub_zero] at hp
    have h := residue_comp_mul_deriv hρ (zetaCoord_zero f lam) hd
      (f := fun x => (x ^ (n + 1))⁻¹) ((MeromorphicAt.id 0).fun_pow _).fun_inv
    rw [hp] at h
    rw [← coordCoeff_zetaCoord, ← hρdef, coordCoeff]
    refine (residue_congr (Eventually.of_forall fun s => ?_)).trans (h.trans (by simp))
    rw [div_div, pow_succ, div_eq_mul_inv, mul_comm (ρ s ^ n), mul_comm (deriv ρ s)]

variable {f lam : ℂ}

/-- `u` times `dζ / ζ` satisfies the linear loop equation when `u + u ∘ σ` is holomorphic. -/
theorem exists_extension_kern_div_mul {u : ℂ → ℂ} (h0 : a ≠ 0) (h1 : a ≠ 1) (h2 : lam * a ≠ 1)
    (hσ : IsDeckInvolution (fun s => kern f lam s / s) a σ)
    (hu : ∃ H, AnalyticAt ℂ H a ∧ (fun z => u z + u (σ z)) =ᶠ[𝓝[≠] a] H) :
    ∃ h, AnalyticAt ℂ h a ∧ ∀ᶠ z in 𝓝[≠] a,
      kern f lam z / z * u z + kern f lam (σ z) / σ z * u (σ z) * deriv σ z = h z := by
  obtain ⟨H, hH, he⟩ := hu
  refine ⟨fun z => kern f lam z / z * H z, (analyticAt_kern_div h0 h1 h2).fun_mul hH, ?_⟩
  filter_upwards [he, mem_nhdsWithin_of_mem_nhds hσ.2.2.2.1] with z e1 e2
  rw [← e1]
  linear_combination u (σ z) * e2

/-! ### The standing hypotheses -/

/-- A curve on which expansion data give the invariants: `R` consists of the zeros of
`dζ / ζ = (1 - f θ log V) ds / s` off `0`, `1`, `1 / λ`, the differentials `dx` and `dζ / ζ` have
the conjugations `σ` there, and `(y - y ∘ σ) dx` is `(L - L ∘ σ) dζ / ζ` for a branch `L` of
`log V`. -/
structure CurveSetting (f lam : ℂ) (dx dy : ℂ → ℂ) (R : Finset ℂ) (σ : ℂ → ℂ → ℂ)
    (c ins : ℕ → ℤ → List ℕ+ → ℂ) : Prop where
  /-- The framing is not zero. -/
  ne_zero : f ≠ 0
  /-- `λ ≠ 1`. -/
  ne_one : lam ≠ 1
  /-- For `λ = 0` the framing is not `1`. -/
  nondegenerate : lam ≠ 0 ∨ f ≠ 1
  /-- `R` consists of the zeros of `1 - f θ log V`. -/
  mem_iff : ∀ s, s ∈ R ↔ s ≠ 0 ∧ s ≠ 1 ∧ lam * s ≠ 1 ∧ kern f lam s = 0
  /-- `σ` gives the conjugations of `dx`. -/
  deck : ∀ a ∈ R, IsDeckInvolution dx a (σ a)
  /-- `σ` gives the conjugations of `dζ / ζ`. -/
  deck_kern : ∀ a ∈ R, IsDeckInvolution (fun s => kern f lam s / s) a (σ a)
  /-- `dy` is analytic at the ramification points. -/
  analyticAt_dy : ∀ a ∈ R, AnalyticAt ℂ dy a
  /-- `dy` does not vanish at the ramification points. -/
  dy_ne_zero : ∀ a ∈ R, dy a ≠ 0
  /-- The branch of `log V`. -/
  logBranch : ∀ a ∈ R, ∃ L : ℂ → ℂ, AnalyticAt ℂ L a ∧
    (∀ᶠ s in 𝓝 a, s * deriv L s = logDerivV lam s) ∧
    ∀ᶠ z in 𝓝[≠] a,
      valueDiff dy z (σ a z) * dx z = (L z - L (σ a z)) * (kern f lam z / z)
  /-- `c` and `ins` are expansion data. -/
  expansion : IsExpansion f lam c ins

namespace CurveSetting

variable {dx dy : ℂ → ℂ} {R : Finset ℂ} {σ : ℂ → ℂ → ℂ} {c ins : ℕ → ℤ → List ℕ+ → ℂ}
  (S : CurveSetting f lam dx dy R σ c ins)
include S

/-- The conditions on the ramification points that the recursion uses. -/
theorem ramification_facts {b : ℂ} (hb : b ∈ R) :
    b ≠ 0 ∧ b ≠ 1 ∧ lam * b ≠ 1 ∧ kern f lam b = 0 ∧
      deriv (fun s => kern f lam s / s) b ≠ 0 ∧
      IsDeckInvolution (fun s => kern f lam s / s) b (σ b) := by
  obtain ⟨h0, h1, h2, h3⟩ := (S.mem_iff b).1 hb
  exact ⟨h0, h1, h2, h3, (S.deck_kern b hb).2.2.2.2.2.2, S.deck_kern b hb⟩

/-- A regular point is not a ramification point. -/
theorem notMem_of_isRegularPoint {s : ℂ} (hs : IsRegularPoint f lam s) : s ∉ R := fun h =>
  hs.2.2.2 ((S.mem_iff s).1 h).2.2.2

/-- **The annulus.**  The derivative of the test function of `ζ^k` has the coefficients of the
annulus and satisfies the linear loop equation. -/
theorem exists_annulusFunction (k : ℕ+) :
    deriv (coordTest (zetaCoord f lam) k) ∈ loopSubmodule σ R ∧
      (∀ s, s ≠ 0 →
        AnalyticAt ℂ (deriv (coordTest (zetaCoord f lam) k)) s) ∧
      MeromorphicAt (deriv (coordTest (zetaCoord f lam) k)) 0 ∧
      ∀ m : ℤ, zetaCoeff f lam
        (deriv (coordTest (zetaCoord f lam) k)) m = c 0 m [k] := by
  have hc := S.expansion
  have hτ := S.deck
  set w := deriv (coordTest (zetaCoord f lam) k)
  have han : ∀ s, s ≠ 0 → AnalyticAt ℂ w s := fun s hs =>
    (analyticAt_coordTest (analyticAt_zetaCoord f lam) _ hs).deriv
  obtain ⟨b, hb⟩ := hc.two_point k
  have hbz : ∀ m, zetaCoeff f lam (fun s => b.eval s⁻¹ / s) m = c 0 m [k] := fun m => by
    rw [hb]
    refine residue_congr ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs : s ≠ 0)
    rw [zpow_add_one₀ hs]
    ring
  have he : ∀ s, s ≠ 0 → w s = b.eval s⁻¹ / s := fun s hs =>
    deriv_coordTest_eq f lam b (fun m hm => (hbz m).trans (hc.two_point_nonpos k m hm)) hs
  have hbm : MeromorphicAt (fun p : ℂ => b.eval p⁻¹ / p) 0 := by
    simp only [Polynomial.eval_eq_sum, Polynomial.sum_def]
    exact (MeromorphicAt.fun_sum fun i _ => (MeromorphicAt.const _ 0).fun_mul
      ((MeromorphicAt.id 0).fun_inv.fun_pow i)).fun_div (MeromorphicAt.id 0)
  have he0 : (fun p : ℂ => b.eval p⁻¹ / p) =ᶠ[𝓝[≠] 0] w := by
    filter_upwards [self_mem_nhdsWithin] with s (hs : s ≠ 0) using (he s hs).symm
  refine ⟨?_, han, hbm.congr he0, fun m => ?_⟩
  · refine mem_loopSubmodule_of_extends hτ fun x hx => ?_
    obtain ⟨h0, h1, h2, hk, hk', hσ⟩ := S.ramification_facts hx
    obtain ⟨h, hh, hhe⟩ := exists_extension_kern_div_mul h0 h1 h2 hσ
      (exists_analyticAt_opT_add_comp h0 h1 h2 hk hk' hσ
        (g := fun s => s * w s) (analyticAt_id.fun_mul (han x h0)))
    refine ⟨h, hh, ?_⟩
    have hreg : ∀ᶠ s in 𝓝[≠] x, IsRegularPoint f lam s := eventually_isRegularPoint f lam x
    filter_upwards [hhe, hreg, hσ.tendsto_nhdsNE.eventually hreg] with z e r1 r2
    rw [← e]
    simp only [opT]
    have := r1.1
    have : kern f lam z ≠ 0 := r1.2.2.2
    have := r2.1
    have : kern f lam (σ x z) ≠ 0 := r2.2.2.2
    field_simp
  · rw [zetaCoeff_congr he0.symm, hbz]

/-- **The stable functions**: a function with poles only at the ramification points, the
coefficients of expansion data and the linear loop equation, together with its insertion. -/
theorem exists_stableFunction (g : ℕ) (K : List ℕ+) (hst : 2 ≤ 2 * g + K.length) :
    ∃ w Φ Rat : ℂ → ℂ, w ∈ loopSubmodule σ R ∧ (∀ s ∉ R, AnalyticAt ℂ w s) ∧
      (∀ b ∈ R, MeromorphicAt w b) ∧ Tendsto w (cocompact ℂ) (𝓝 0) ∧
      (∀ m : ℤ, zetaCoeff f lam w m = c g m K) ∧
      (∀ x, (fun s => kern f lam s / s * Φ s) =ᶠ[𝓝[≠] x] w) ∧
      (∀ s, IsRegularPoint f lam s → AnalyticAt ℂ Rat s) ∧
      MeromorphicAt Φ 0 ∧ MeromorphicAt Rat 0 ∧
      (∀ m : ℤ, zetaCoeff f lam
        (fun s => (Rat s + vLog lam s * Φ s) *
          (kern f lam s / s)) m = ins g m K) ∧
      ∀ b ∈ R, (∃ H, AnalyticAt ℂ H b ∧ (fun z => Φ z + Φ (σ b z)) =ᶠ[𝓝[≠] b] H) ∧
        ∀ L : ℂ → ℂ, AnalyticAt ℂ L b →
          (∀ᶠ s in 𝓝 b, s * deriv L s = logDerivV lam s) →
          ∃ H, AnalyticAt ℂ H b ∧ (fun z => (Rat z + L z * Φ z) +
            (Rat (σ b z) + L (σ b z) * Φ (σ b z))) =ᶠ[𝓝[≠] b] H := by
  have hf := S.ne_zero
  have hc := S.expansion
  have hτ := S.deck
  obtain ⟨N, co, p, q, j, hres1, hresl, hm⟩ := hc.exists_data g K hst
  set Pp := fun i => structurePoly (co i) (p i) (q i)
  set gs := fun i => structureTerm lam (p i) (q i) (j i)
  set Ω := structureDiff f lam Pp gs with hΩ
  set Φ := structureFun f lam Pp gs with hΦ
  have hgm : ∀ b i, MeromorphicAt (gs i) b := fun b i => meromorphicAt_structureTerm _ _ _ _ _
  have hΩm : ∀ b, MeromorphicAt Ω b := fun b => meromorphicAt_structureDiff (hgm b)
  have hΩc : ∀ m, zetaCoeff f lam Ω m = c g m K := fun m =>
    (residue_structureDiff (hgm 0) m).trans (hm m).1.symm
  obtain ⟨W0, hW0, hW0e⟩ := exists_analyticAt_of_zetaCoeff_nonpos (hΩm 0)
    fun m hm0 => (hΩc m).trans (hc.stable_nonpos g K hst m hm0)
  have hRk : ∀ s, s ≠ 0 → s ≠ 1 → lam * s ≠ 1 → kern f lam s = 0 → s ∈ R := fun s h0 h1 h2 h3 =>
    (S.mem_iff s).2 ⟨h0, h1, h2, h3⟩
  set w := fun x => ∑ b ∈ R, principalPart Ω b x with hwdef
  have heq : ∀ x, IsRegularPoint f lam x → w x = Ω x := by
    intro x hx
    have hxR := S.notMem_of_isRegularPoint hx
    have h := structureDiff_eq_sum_residue (c := co) (p := p) (q := q) (j := j) hf S.nondegenerate
      S.ne_one R hRk hres1 hresl hxR hx.1 hx.2.1 hx.2.2.1
    rw [Finset.sum_insert (fun h0 => ((S.mem_iff 0).1 h0).1 rfl)] at h
    have h0 : residue (fun z => Ω z / (x - z)) 0 = 0 := by
      rw [residue_congr (g := fun z => W0 z / (x - z)) (hW0e.mono fun z hz => by simp only [hz])]
      exact residue_eq_zero_of_analyticAt
        (hW0.fun_div (analyticAt_const.fun_sub analyticAt_id) (by simpa using hx.1))
    rw [hΩ, h, ← hΩ, h0, zero_add, hwdef]
    exact Finset.sum_congr rfl fun b hb =>
      (residue_div_sub_eq_principalPart (hΩm b) (ne_of_mem_of_not_mem hb hxR).symm).symm
  have hev : ∀ x, Ω =ᶠ[𝓝[≠] x] w := fun x =>
    (eventually_isRegularPoint f lam x).mono fun s hs => (heq s hs).symm
  have hwan : ∀ s ∉ R, AnalyticAt ℂ w s := fun s hs => Finset.analyticAt_fun_sum _ fun b hb =>
    analyticAt_principalPart (hΩm b) (ne_of_mem_of_not_mem hb hs).symm
  refine ⟨w, Φ, structureRat f lam Pp gs, ?_, hwan, fun b _ => (hΩm b).congr (hev b), ?_,
    fun m => by rw [zetaCoeff_congr (hev 0).symm, hΩc],
    fun x => hev x, fun s hs => analyticAt_structureRat
      (fun i => analyticAt_structureTerm _ _ _ hs.1 hs.2.1 hs.2.2.1) hs,
    meromorphicAt_structureFun (hgm 0), meromorphicAt_structureRat (hgm 0), fun m => ?_,
    fun b hb => ?_⟩
  · refine mem_loopSubmodule_of_extends hτ fun x hx => ?_
    obtain ⟨h0, h1, h2, hk, hk', hσ⟩ := S.ramification_facts hx
    obtain ⟨h, hh, hhe⟩ := exists_extension_kern_div_mul h0 h1 h2 hσ
      (exists_analyticAt_structureFun_add_comp (P := Pp) (gs := gs) h0 h1 h2 hk hk' hσ
        fun i => analyticAt_structureTerm _ _ _ h0 h1 h2)
    refine ⟨h, hh, ?_⟩
    filter_upwards [hhe, hev x, hσ.tendsto_nhdsNE.eventually (hev x)] with z e e1 e2
    rw [← e, ← e1, ← e2]
    rfl
  · rw [hwdef, ← Finset.sum_const_zero (s := R)]
    exact tendsto_finsetSum _ fun b _ => tendsto_principalPart_cocompact (hΩm b)
  · rw [(hm m).2, ← residue_structureRat_add (hgm 0) m]
    rfl
  · obtain ⟨h0, h1, h2, hk, hk', hσ⟩ := S.ramification_facts hb
    exact ⟨exists_analyticAt_structureFun_add_comp h0 h1 h2 hk hk' hσ
      fun i => analyticAt_structureTerm _ _ _ h0 h1 h2, fun L hL hL' =>
      exists_analyticAt_structureRat_add_comp h0 h1 h2 hk hk' hσ
        (fun i => analyticAt_structureTerm _ _ _ h0 h1 h2) hL hL'⟩

end CurveSetting

end Homfly.TorusKnot
