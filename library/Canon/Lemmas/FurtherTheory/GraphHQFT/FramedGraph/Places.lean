/-
The places of the arcs on the coupons of a framed graph.
-/
import Canon.Lemmas.Checks.ChordDiagram.CircleThrough
import Canon.Lemmas.FurtherTheory.GraphHQFT.FramedGraph.Widening

/-!
# The places of the arcs on the coupons

If the arcs of a framed graph leave the coupons straight, an isotopy of the coupons brings the ends
of the arcs to equally spaced places on their bases.

## Main result

* `FurtherTheory.GraphHQFT.FramedGraph.exists_isNormal`
-/

open Set Filter RibbonGraphB
open FieldTheoryResults.SurgeryHQFT (portPlace)
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherTheory.GraphHQFT

/-- An increasing function takes given increasing values at finitely many points. -/
theorem exists_increasing_of_finite {α : Type*} [Finite α] {a b : α → ℝ}
    (ha : Function.Injective a) (h : ∀ i j, a i < a j → b i < b j) :
    ∃ v : ℝ → ℝ, ContDiff ℝ ∞ v ∧ (∀ t, 0 < deriv v t) ∧ ∀ i, v (a i) = b i := by
  have := Fintype.ofFinite α
  let : LinearOrder α := LinearOrder.lift' a ha
  let e := monoEquivOfFin α rfl
  obtain ⟨v, hv, hv', hve⟩ := Checks.ChordPicture.exists_increasing_through
    (a := fun i => a (e i)) (b := fun i => b (e i)) (fun i j hij => e.strictMono hij)
    (fun i j hij => h _ _ (e.strictMono hij))
  exact ⟨v, hv, hv', fun i => by simpa using hve (e.symm i)⟩

/-- The changes `h₀` near the bottom base and `h₁` near the top base together. -/
def blend (a b : ℝ → ℝ) (h₀ h₁ : ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  q.1 + a q.2 * (h₀ q.1 - q.1) + b q.2 * (h₁ q.1 - q.1)

theorem isWidening_blend {a b h₀ h₁ : ℝ → ℝ} {δ : ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (hab : ∀ t, 0 ≤ a t ∧ 0 ≤ b t ∧ a t + b t ≤ 1) (h : ContDiff ℝ ∞ h₀) (h' : ContDiff ℝ ∞ h₁)
    (hd : ∀ s, 0 < deriv h₀ s) (hd' : ∀ s, 0 < deriv h₁ s) (hδ : 0 ≤ δ)
    (h0 : h₀ 0 = -δ ∧ h₁ 0 = -δ) (h1 : h₀ 1 = 1 + δ ∧ h₁ 1 = 1 + δ) :
    IsWidening δ (blend a b h₀ h₁) := by
  have hc : ContDiff ℝ ∞ (blend a b h₀ h₁) := (contDiff_fst.add ((ha.comp contDiff_snd).mul
    ((h.comp contDiff_fst).sub contDiff_fst))).add ((hb.comp contDiff_snd).mul
      ((h'.comp contDiff_fst).sub contDiff_fst))
  refine ⟨hc, fun q => ?_, fun t => ?_, fun t => ?_⟩
  · have h2 : HasDerivAt (fun s : ℝ => (s, q.2)) (1, 0) q.1 :=
      (hasDerivAt_id _).prodMk (hasDerivAt_const _ _)
    have h3 := (hc.differentiable (by simp) q).hasFDerivAt.comp_hasDerivAt q.1 h2
    have h4 : HasDerivAt (fun s => blend a b h₀ h₁ (s, q.2))
        (1 + a q.2 * (deriv h₀ q.1 - 1) + b q.2 * (deriv h₁ q.1 - 1)) q.1 :=
      show HasDerivAt (fun s => s + a q.2 * (h₀ s - s) + b q.2 * (h₁ s - s)) _ _ from
        ((hasDerivAt_id' _).fun_add (((h.differentiable (by simp) _).hasDerivAt.fun_sub
          (hasDerivAt_id' _)).const_mul _)).fun_add
            (((h'.differentiable (by simp) _).hasDerivAt.fun_sub (hasDerivAt_id' _)).const_mul _)
    rw [h3.unique h4]
    obtain ⟨h5, h6, h7⟩ := hab q.2
    have h8 := mul_nonneg h5 (hd q.1).le
    have h9 := mul_nonneg h6 (hd' q.1).le
    rcases h5.eq_or_lt with h5 | h5
    · rcases h6.eq_or_lt with h6 | h6
      · simp [← h5, ← h6]
      · nlinarith [mul_pos h6 (hd' q.1)]
    · nlinarith [mul_pos h5 (hd q.1)]
  · obtain ⟨h5, h6, h7⟩ := hab t
    simp only [blend, h0.1, h0.2]
    constructor <;> nlinarith
  · obtain ⟨h5, h6, h7⟩ := hab t
    simp only [blend, h1.1, h1.2]
    constructor <;> nlinarith

namespace FramedGraph

variable {W : HQFT.Cobordism.{0} 2} {ι κ : Type} {Ω : FramedGraph W ι κ} {F : κ → ℝ × ℝ × ℝ → W.W}

/-- The end of an arc that leaves a coupon straight. -/
theorem LeavesStraight.apply_zero {r : ι} {e : Bool} {c : κ} {top : Bool} {x : ℝ}
    (h : Ω.LeavesStraight F r e c top x) : Ω.arc r (1 - level e) = F c (x, level top, 0) := by
  have h1 := h.self_of_nhds (by rw [add_zero]; exact RibbonGraph.level_mem e)
  simpa using h1

theorem strictMono_portPlace (n : ℕ) : StrictMono fun i : Fin n => portPlace n i (1 / 2) :=
  fun i j hij => by
    have h1 : ((i : ℕ) : ℝ) < (j : ℕ) := by exact_mod_cast hij
    have h2 : ((j : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast j.isLt
    exact div_lt_div_of_pos_right (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) (j : ℕ)])

theorem portPlace_mem_Ioo {n : ℕ} (i : Fin n) : portPlace n i (1 / 2) ∈ Ioo (0 : ℝ) 1 := by
  have h1 : ((i : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast i.isLt
  have h2 : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
  exact ⟨div_pos (by linarith) (by linarith), (div_lt_one (by linarith)).2 (by linarith)⟩

/-- The ends on a base, from left to right, and a change of the base that brings them to equally
spaced places. -/
theorem exists_legs [Finite ι] (c : κ) (top : Bool) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (l : List (ι × Bool)) (h : ℝ → ℝ), ContDiff ℝ ∞ h ∧ (∀ s, 0 < deriv h s) ∧ h 0 = -δ ∧
      h 1 = 1 + δ ∧ (∀ i : Fin l.length, Ω.LeavesStraight F (l.get i).1 (l.get i).2 c top
        (h (portPlace l.length i (1 / 2)))) ∧
      ∀ r e, ∀ x ∈ Icc (0 : ℝ) 1, Ω.LeavesStraight F r e c top x → (r, e) ∈ l := by
  let E := {a : ι × Bool // ∃ x ∈ Icc (0 : ℝ) 1, Ω.LeavesStraight F a.1 a.2 c top x}
  have := Fintype.ofFinite E
  choose x hx hxs using fun a : E => a.2
  have hinj : Function.Injective x := fun a b hab => by
    have h1 := (hxs a).apply_zero.trans ((congrArg (fun x => F c (x, level top, 0)) hab).trans
      (hxs b).apply_zero.symm)
    have hl (e : Bool) : 1 - level e ∈ Icc (0 : ℝ) 1 := by cases e <;> simp [level]
    obtain ⟨h2, h3⟩ := Ω.arc_injective _ _ _ (hl _) _ (hl _) h1
    refine Subtype.ext (Prod.ext h2 ?_)
    cases h4 : a.1.2 <;> cases h5 : b.1.2 <;> simp [level, h4, h5] at h3 ⊢
  let : LinearOrder E := LinearOrder.lift' x hinj
  let e := monoEquivOfFin E rfl
  obtain ⟨h, hh, hh', hv⟩ := exists_increasing_of_finite (α := Fin (Fintype.card E) ⊕ Bool)
    (a := Sum.elim (fun i => portPlace (Fintype.card E) i (1 / 2)) level)
    (b := Sum.elim (fun i => x (e i)) fun b => if b then 1 + δ else -δ)
    (by
      rintro (i | b) (j | b') h
      · exact congrArg _ ((strictMono_portPlace _).injective h)
      · have h1 := portPlace_mem_Ioo i
        cases b'
        exacts [absurd h h1.1.ne', absurd h h1.2.ne]
      · have h1 := portPlace_mem_Ioo j
        cases b
        exacts [absurd h h1.1.ne, absurd h h1.2.ne']
      · cases b <;> cases b' <;> simp [level] at h ⊢)
    (by
      rintro (i | b) (j | b') h
      · exact e.strictMono ((strictMono_portPlace _).lt_iff_lt.1 h)
      · have h1 := (portPlace_mem_Ioo i).1
        cases b' <;> simp [level] at h ⊢ <;> linarith [(hx (e i)).2]
      · have h1 := (portPlace_mem_Ioo j).2
        cases b <;> simp [level] at h ⊢ <;> linarith [(hx (e j)).1]
      · cases b <;> cases b' <;> simp [level] at h ⊢ <;> linarith)
  refine ⟨List.ofFn fun i => (e i).1, h, hh, hh', ?_, ?_, fun i => ?_, fun r e' y hy h1 => ?_⟩
  · simpa [level] using hv (.inr false)
  · simpa [level] using hv (.inr true)
  · have h1 := hv (.inl (Fin.cast List.length_ofFn i))
    have h2 := hxs (e (Fin.cast List.length_ofFn i))
    simp only [Sum.elim_inl, Fin.val_cast] at h1
    simpa only [List.get_ofFn, List.length_ofFn, h1] using h2
  · exact List.mem_ofFn.2 ⟨e.symm ⟨(r, e'), y, hy, h1⟩, by simp⟩

/-- **The places of the arcs.**  If the arcs leave the coupons straight and are transversal to the
boundary, an isotopy of the coupons brings the framed graph into standard position. -/
theorem exists_isNormal [Finite ι] [Finite κ] (hV : IsTangentField Ω.framing) (hF : Ω.HasBoxes F)
    (hs : ∀ r e c, Ω.arc r (1 - level e) ∈ Ω.coupon c '' couponSquare → ∃ top, ∃ x ∈ Icc (0 : ℝ) 1,
      Ω.LeavesStraight F r e c top x)
    (ht : ∀ r e, Ω.arc r (1 - level e) ∈ (𝓡∂ (2 + 1)).boundary W.W →
      chartCoords (arcDeriv (Ω.arc r) (1 - level e)) 0 ≠ 0) :
    ∃ (Ω' : FramedGraph W ι κ) (F' : κ → ℝ × ℝ × ℝ → W.W) (legs : κ → Bool → List (ι × Bool)),
      Ω.Isotopic Ω' ∧ Ω'.IsNormal F' legs := by
  obtain ⟨δ, hδ, hfit⟩ := exists_pos_couponsFit hF hs
  choose l h hh hd h0 h1 hl hl' using fun c top => exists_legs (Ω := Ω) (F := F) c top hδ
  let a (u t : ℝ) : ℝ := u * (1 - Real.smoothTransition (4 * t - 1))
  let b (u t : ℝ) : ℝ := u * Real.smoothTransition (4 * t - 2)
  let H (u : ℝ) (c : κ) : ℝ × ℝ → ℝ := blend (a u) (b u) (h c false) (h c true)
  have hH (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) (c : κ) : IsWidening δ (H u c) := by
    refine isWidening_blend ?_ ?_ (fun t => ?_) (hh c false) (hh c true) (hd c false) (hd c true)
      hδ.le ⟨h0 c false, h0 c true⟩ ⟨h1 c false, h1 c true⟩
    · exact contDiff_const.mul (contDiff_const.sub (Real.smoothTransition.contDiff.comp
        (by fun_prop)))
    · exact contDiff_const.mul (Real.smoothTransition.contDiff.comp (by fun_prop))
    · have h2 := Real.smoothTransition.le_one (4 * t - 1)
      have h3 := Real.smoothTransition.nonneg (4 * t - 2)
      have h4 : Real.smoothTransition (4 * t - 2) ≤ Real.smoothTransition (4 * t - 1) :=
        Real.smoothTransition.monotone (by linarith)
      refine ⟨mul_nonneg hu.1 (by linarith), mul_nonneg hu.1 h3, ?_⟩
      have h5 := mul_le_mul_of_nonneg_left h4 hu.1
      simp only [a, b]
      linarith [hu.2]
  have hHc (c : κ) : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => H p.1 c p.2 := by
    have h2 (k : ℝ) : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => Real.smoothTransition (4 * p.2.2 - k) :=
      Real.smoothTransition.contDiff.comp (by fun_prop)
    have h3 (top : Bool) : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => h c top p.2.1 - p.2.1 :=
      ((hh c top).comp (by fun_prop)).sub (by fun_prop)
    exact (contDiff_snd.fst.add ((contDiff_fst.mul (contDiff_const.sub (h2 1))).mul
      (h3 false))).add ((contDiff_fst.mul (h2 2)).mul (h3 true))
  have hH1 (c : κ) (top : Bool) (s : ℝ) {y : ℝ} (hy : |y - level top| ≤ 1 / 4) :
      H 1 c (s, y) = h c top s := by
    have h2 := abs_le.1 hy
    cases top <;> simp only [level, Bool.false_eq_true, if_false, if_true] at h2
    · have h3 : Real.smoothTransition (4 * y - 1) = 0 :=
        Real.smoothTransition.zero_of_nonpos (by linarith)
      have h4 : Real.smoothTransition (4 * y - 2) = 0 :=
        Real.smoothTransition.zero_of_nonpos (by linarith)
      simp [H, blend, a, b, h3, h4]
    · have h3 : Real.smoothTransition (4 * y - 1) = 1 :=
        Real.smoothTransition.one_of_one_le (by linarith)
      have h4 : Real.smoothTransition (4 * y - 2) = 1 :=
        Real.smoothTransition.one_of_one_le (by linarith)
      simp [H, blend, a, b, h3, h4]
  have hlevel (e : Bool) : 1 - level e ∈ Icc (0 : ℝ) 1 ∧ (1 - level e = 0 ∨ 1 - level e = 1) := by
    cases e <;> simp [level]
  refine ⟨_, fun c p => F c (H 1 c (p.1, p.2.1), p.2.1, p.2.2), l,
    isotopic_replaceCoupons hV.contMDiff.continuous (a := fun u c q => F c (H u c q, q.2, 0))
      (fun c => ?_) (fun c q hq => ?_) fun u hu => hfit _ (hH u hu), hV, ⟨fun c => ?_,
        fun c s t => hF.isMIntegralCurve c (H 1 c (s, t)) t, fun c q _ => rfl⟩, fun c top i => ?_,
          fun r e hre => ?_⟩
  · exact ((hF.contMDiff c).comp ((hHc c).prodMk (contDiff_snd.snd.prodMk
      contDiff_const)).contMDiff).contMDiffOn
  · simpa [H, blend, a, b] using hF.apply_zero c q hq
  · exact (hF.contMDiff c).comp (((hHc c).comp (contDiff_const.prodMk (contDiff_fst.prodMk
      contDiff_snd.fst))).prodMk contDiff_snd).contMDiff
  · filter_upwards [hl c top i, (continuous_abs.tendsto' (0 : ℝ) 0 abs_zero).eventually_lt_const
      (show (0 : ℝ) < 1 / 12 by norm_num)] with t h2 h3 h4
    refine (h2 h4).trans ?_
    have h5 := abs_lt.1 h3
    unfold joint
    split_ifs
    · simp only [hH1 c top _ (show |level top - 3 * t - level top| ≤ 1 / 4 by
        rw [abs_le]; constructor <;> linarith), show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
    · simp only [hH1 c top _ (show |level top + 3 * t - level top| ≤ 1 / 4 by
        rw [abs_le]; constructor <;> linarith)]
  · have h2 : Ω.arc r (1 - level e) ∈ (𝓡∂ (2 + 1)).boundary W.W :=
      (Ω.arc_mem_boundary_iff r _ (hlevel e).1).2 ⟨(hlevel e).2, fun c hc => by
        obtain ⟨top, x, hx, h2⟩ := hs r e c hc
        exact hre c top (hl' c top r e x hx h2)⟩
    exact ⟨h2, ht r e h2⟩

end FramedGraph

end FurtherTheory.GraphHQFT
