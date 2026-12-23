/-
Moves of space that shrink moving squares and translate a compact set a little.
-/
import Canon.Bridge.Proofs.CGP.Exists.Upright
import Canon.Lemmas.RibbonGraph.Cutoff
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Shrinking moving squares and small translations

Two moves of space that put data in general position: one shrinks finitely many disjoint moving
squares towards their centres inside a given neighbourhood of them, the other translates a compact
set by a small vector and moves nothing outside a given neighbourhood.

## Main results

* `LatticeConjectures.Removal.exists_shrinkMoves`: all squares are shrunk.
* `LatticeConjectures.Removal.exists_pushMove`: small translations.
-/

open Set Function Filter RibbonGraphB.Exists
open RibbonGraphB (unitSquare)
open scoped ContDiff Topology

noncomputable section

namespace LatticeConjectures.Removal

/-- A move that fixes the complement of a set maps the set into itself. -/
theorem mem_of_isMove {G : ℝ → ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hG : IsMove G)
    {V : Set (ℝ × ℝ × ℝ)} {τ s : ℝ} (h : ∀ x ∉ V, G τ s x = x) {x : ℝ × ℝ × ℝ} (hx : x ∈ V) :
    G τ s x ∈ V := by
  by_contra hne
  exact hne ((hG.injective τ s (h _ hne)).symm ▸ hx)

/-- **Shrinking all moving squares.** Finitely many disjoint moving squares are shrunk towards
their centres by one move, which moves nothing outside a given open neighbourhood of them. -/
theorem exists_shrinkMoves {n : ℕ} {κ : Fin n → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hκ : ∀ c, ContDiff ℝ ∞ (κ c))
    (himm : ∀ c, ∀ s ∈ Icc (0 : ℝ) 1, ∀ q ∈ unitSquare,
      Injective (fderiv ℝ (fun q => κ c (s, q)) q))
    (hinj : ∀ s ∈ Icc (0 : ℝ) 1, ∀ c c', ∀ q ∈ unitSquare, ∀ q' ∈ unitSquare,
      κ c (s, q) = κ c' (s, q') → c = c' ∧ q = q')
    {O : Set (ℝ × ℝ × ℝ × ℝ)} (hO : IsOpen O)
    (hκO : ∀ c, ∀ s ∈ Icc (0 : ℝ) 1, ∀ q ∈ unitSquare, (s, κ c (s, q)) ∈ O) {μ : ℝ}
    (hμ : μ ∈ Ioc (0 : ℝ) 1) :
    ∃ G, IsMove G ∧ (∀ τ, ∀ s ∈ Icc (0 : ℝ) 1, ∀ x, (s, x) ∉ O → G τ s x = x) ∧
      ∀ c, ∀ s ∈ Icc (0 : ℝ) 1, ∀ q ∈ unitSquare,
        G 1 s (κ c (s, q)) = κ c (s, mid + μ • (q - mid)) := by
  suffices h : ∀ S : Finset (Fin n), ∃ G, IsMove G ∧
      (∀ τ, ∀ s ∈ Icc (0 : ℝ) 1, ∀ x, (s, x) ∉ O → G τ s x = x) ∧
      (∀ τ, ∀ c ∉ S, ∀ s ∈ Icc (0 : ℝ) 1, ∀ q ∈ unitSquare, G τ s (κ c (s, q)) = κ c (s, q)) ∧
      ∀ c ∈ S, ∀ s ∈ Icc (0 : ℝ) 1, ∀ q ∈ unitSquare,
        G 1 s (κ c (s, q)) = κ c (s, mid + μ • (q - mid)) by
    obtain ⟨G, hG, hfix, -, h1⟩ := h Finset.univ
    exact ⟨G, hG, hfix, fun c => h1 c (Finset.mem_univ c)⟩
  intro S
  induction S using Finset.induction with
  | empty => exact ⟨_, isMove_id, fun _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ => rfl, by simp⟩
  | insert a S ha ih =>
    obtain ⟨G, hG, hfixO, hfix, hdone⟩ := ih
    have hsub : ∀ q ∈ unitSquare, mid + μ • (q - mid) ∈ unitSquare := fun q hq => by
      obtain ⟨⟨a0, a1⟩, b0, b1⟩ := hq
      simp only [unitSquare, mem_prod, mem_Icc, mid, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
        Prod.smul_snd, Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith [hμ.1, hμ.2]
    set K : Set (ℝ × ℝ × ℝ × ℝ) := Oᶜ ∪ ⋃ c ∈ ({a}ᶜ : Set (Fin n)),
      (fun p : ℝ × ℝ × ℝ => (p.1, G 1 p.1 (κ c p))) '' (Icc 0 1 ×ˢ unitSquare) with hK
    have hKc : IsClosed K := hO.isClosed_compl.union <| (toFinite _).isClosed_biUnion fun c _ =>
      ((isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).image (continuous_fst.prodMk
        ((hG.contDiff_time 1).continuous.comp
          (continuous_fst.prodMk (hκ c).continuous)))).isClosed
    obtain ⟨H, hH, hHfix, hHsq⟩ := exists_shrinkMove (hκ a) (himm a)
      (fun s hs q hq q' hq' h => (hinj s hs a a q hq q' hq' h).2) hKc (fun s hs q hq hmem => by
        rcases hmem with hmem | hmem
        · exact hmem (hκO a s hs q hq)
        simp only [mem_iUnion, mem_image] at hmem
        obtain ⟨c, hc, ⟨s', q'⟩, ⟨hs', hq'⟩, heq⟩ := hmem
        simp only [Prod.mk.injEq] at heq
        obtain ⟨rfl, heq⟩ := heq
        rw [← hfix 1 a ha s' hs' q hq] at heq
        exact hc (hinj s' hs' c a q' hq' q hq (hG.injective 1 s' heq)).1) hμ
    have hout : ∀ c ≠ a, ∀ τ, ∀ s ∈ Icc (0 : ℝ) 1, ∀ q ∈ unitSquare,
        H τ s (G 1 s (κ c (s, q))) = G 1 s (κ c (s, q)) := fun c hc τ s hs q hq =>
      hHfix τ s hs _ (.inr (mem_biUnion (show c ∈ ({a}ᶜ : Set (Fin n)) from hc)
        ⟨(s, q), ⟨hs, hq⟩, rfl⟩))
    refine ⟨thenMove G H, hG.then_isMove hH, fun τ s hs x hx => ?_, fun τ c hc s hs q hq => ?_,
      fun c hc s hs q hq => ?_⟩
    · change H _ s (G _ s x) = x
      rw [hfixO _ s hs x hx, hHfix _ s hs x (.inl hx)]
    · simp only [Finset.mem_insert, not_or] at hc
      change H _ s (G _ s (κ c (s, q))) = κ c (s, q)
      rw [hfix _ c hc.2 s hs q hq]
      have := hout c hc.1 (Real.smoothTransition (2 * τ - 1)) s hs q hq
      rwa [hfix 1 c hc.2 s hs q hq] at this
    · rw [thenMove_one]
      rcases Finset.mem_insert.1 hc with rfl | hc
      · rw [hfix 1 c ha s hs q hq, hHsq 1 s hs q hq, Real.smoothTransition.one_of_one_le le_rfl,
          one_mul, sub_sub_cancel]
      · rw [hout c (fun e => ha (e ▸ hc)) 1 s hs q hq, hdone c hc s hs q hq]

/-- **Small translations.** Every small vector translates a given compact set by a move that
moves nothing outside a given open neighbourhood of it. -/
theorem exists_pushMove {K V : Set (ℝ × ℝ × ℝ)} (hK : IsCompact K) (hV : IsOpen V) (hKV : K ⊆ V) :
    ∃ ε > (0 : ℝ), ∀ c : ℝ × ℝ × ℝ, ‖c‖ < ε → ∃ G, IsMove G ∧
      (∀ τ s x, x ∉ V → G τ s x = x) ∧ (∀ τ s x, ‖G τ s x - x‖ ≤ ‖c‖) ∧
      ∀ τ s, ∀ x ∈ K, G τ s x = x + Real.smoothTransition τ • c := by
  obtain ⟨B, hB, hKB, hBV⟩ := exists_compact_between hK hV hKV
  obtain ⟨χ, hχ, hχ01, hone, hzero⟩ := _root_.exists_contDiff_cutoff hK
    (isOpen_interior (s := B)).isClosed_compl
    (disjoint_left.2 fun x hx hx' => hx' (hKB hx))
  have hsupp : HasCompactSupport χ := HasCompactSupport.intro hB fun x hx =>
    hzero.self_of_nhdsSet x fun h => hx (interior_subset h)
  obtain ⟨L, hL⟩ := hχ.lipschitzWith_of_hasCompactSupport hsupp (by simp)
  refine ⟨1 / (L + 1), by positivity, fun c hc => ?_⟩
  have hcL : ‖c‖ * L < 1 := by
    have := mul_lt_mul_of_pos_right hc (show (0 : ℝ) < L + 1 by positivity)
    rw [one_div, inv_mul_cancel₀ (by positivity)] at this
    nlinarith [norm_nonneg c]
  have hθ : ∀ τ, ‖(Real.smoothTransition τ : ℝ)‖ ≤ 1 := fun τ => by
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact Real.smoothTransition.le_one _
  refine ⟨fun τ _ x => x + (Real.smoothTransition τ * χ x) • c, ⟨?_, fun τ hτ s x => ?_,
    fun τ s x y h => ?_, fun τ s x => ?_⟩, fun τ s x hx => ?_, fun τ s x => ?_,
    fun τ s x hx => ?_⟩
  · exact contDiff_snd.snd.add (((Real.smoothTransition.contDiff.comp contDiff_fst).mul
      (hχ.comp contDiff_snd.snd)).smul contDiff_const)
  · simp [Real.smoothTransition.zero_of_nonpos hτ]
  · by_contra hne
    have e : x - y = (Real.smoothTransition τ * (χ y - χ x)) • c := by
      rw [mul_sub, sub_smul, sub_eq_sub_iff_add_eq_add, h, add_comm]
    have hpos : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
    have h1 : ‖χ y - χ x‖ ≤ L * ‖x - y‖ := by
      rw [norm_sub_rev x y]
      exact hL.norm_sub_le y x
    have := congrArg norm e
    rw [norm_smul, norm_mul] at this
    nlinarith [hθ τ, norm_nonneg c, norm_nonneg (χ y - χ x), norm_nonneg (Real.smoothTransition τ),
      mul_le_mul (hθ τ) h1 (norm_nonneg _) zero_le_one]
  · have hd := (hasFDerivAt_id x).add
      (((hχ.differentiable (by simp) x).hasFDerivAt.const_mul
        (Real.smoothTransition τ)).smul_const c)
    have hd' : HasFDerivAt (fun x => x + (Real.smoothTransition τ * χ x) • c) _ x := hd
    rw [hd'.fderiv]
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    by_contra hne
    simp only [add_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply,
      smul_apply, smul_eq_mul] at hv
    have e : v = -((Real.smoothTransition τ * fderiv ℝ χ x v) • c) := eq_neg_of_add_eq_zero_left hv
    have hpos : 0 < ‖v‖ := norm_pos_iff.2 hne
    have h1 : ‖fderiv ℝ χ x v‖ ≤ L * ‖v‖ :=
      ((fderiv ℝ χ x).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hL) (norm_nonneg _))
    have := congrArg norm e
    rw [norm_neg, norm_smul, norm_mul] at this
    nlinarith [hθ τ, norm_nonneg c, norm_nonneg (fderiv ℝ χ x v),
      norm_nonneg (Real.smoothTransition τ), mul_le_mul (hθ τ) h1 (norm_nonneg _) zero_le_one]
  · have : χ x = 0 := hzero.self_of_nhdsSet x fun h => hx (hBV (interior_subset h))
    simp [this]
  · rw [add_sub_cancel_left, norm_smul, norm_mul]
    refine mul_le_of_le_one_left (norm_nonneg c) (mul_le_one₀ (hθ τ) (norm_nonneg _) ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hχ01 x).1]
    exact (hχ01 x).2
  · simp [hone.self_of_nhdsSet x hx]

end LatticeConjectures.Removal
