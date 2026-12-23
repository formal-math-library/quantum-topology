/-
Born annuli moved in time.
-/
import Canon.Lemmas.FurtherNotions.Models.Shapes.ExchangeMoves
import Canon.Models.StatementNotions.Shapes.Carried
import Canon.Lemmas.FurtherNotions.Models.Shapes.TimeShift

/-!
# Annuli born earlier

An annulus beside a shape that stays off its arc may be born earlier without changing the map, and
strands beside such a shape may move later or earlier: a radial shift within a window of the disc
around the places of what is to be moved moves it and fixes the rest.

## Main results

* `Lasagna.Theory.totalMap_eq_of_hasShape`: one ball and one shape give one map.
* `Lasagna.Theory.totalMap_eq_of_bornShift`: an annulus may be born earlier.
* `Lasagna.Theory.totalMap_eq_of_strandShift`: strands may move at other times.
-/

open scoped Manifold ContDiff Topology
open Metric Set Filter Function

noncomputable section

namespace Lasagna

universe v w

/-- The space `ℝ⁴` of the diagrams. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : E4) 1) m} {T : Knot.Tube L}
  {R : Type w} [CommRing R] {N : ℕ} {K K' : SphereLink}

/-- Diagrams with the same ball and the same shape give the same map. -/
theorem Theory.totalMap_eq_of_hasShape (A : Theory.{v} R N)
    (D D' : Diagram (fun _ : Unit => K) K') {r : ℝ}
    (hb : ∀ x, (D.ball ()).toFun x = r • x) (hb' : ∀ x, (D'.ball ()).toFun x = r • x)
    {S : Shape m} (hD : D.surface.HasShape T S) (hD' : D'.surface.HasShape T S) :
    A.totalMap D' = A.totalMap D :=
  A.totalMap_eq_of_carried D D' (Diffeomorph.refl (𝓡 4) E4 ∞)
    (Manifold.Orientation.preserves_diffeomorph_refl _) (by simp) (fun _ _ => rfl)
    (fun p _ => by simp [hb, hb']) (by simp [hD.carrier_eq, hD'.carrier_eq])
    (by simp [hD.frames_eq, hD'.frames_eq, tangentMap_id])
    (by simp [hD.normal_eq, hD'.normal_eq, tangentMap_id])

namespace Shape

/-- Moving strands at positive radii pass nowhere tangent to the vector `I`. -/
theorem strands_pos_and_re {k : (Fin m → ℕ) × (Fin m → ℕ)} {w : Strand k → ℝ → ℂ} {J : Set ℝ}
    (hJ : ∀ ρ ∈ J, 0 < ρ) {j : Fin m} {p v : ℝ × ℂ} (h : (j, p, v) ∈ strands k w J) :
    0 < p.1 ∧ (v.1 = 0 → v.2.re ≠ 0) := by
  obtain ⟨a, ρ, hρ, c, hc, e⟩ := h
  simp only [Prod.mk.injEq] at e
  obtain ⟨-, rfl, rfl⟩ := e
  exact ⟨hJ ρ hρ, fun h0 => by simp [hc.ne', a.direction_ne_zero] at h0⟩

/-- A born annulus has positive radii and passes nowhere tangent to the vector `I`. -/
theorem bornShape_pos_and_re {k : (Fin m → ℕ) × (Fin m → ℕ)} {i : Fin m} {ε c : ℝ} (hε : 0 < ε)
    (hε' : ε < 1 / 4) (hc : 0 < c) {j : Fin m} {p v : ℝ × ℂ}
    (h : (j, p, v) ∈ bornShape k i ε c) : 0 < p.1 ∧ (v.1 = 0 → v.2.re ≠ 0) := by
  obtain ⟨u, -, s, hs, e⟩ := h
  simp only [Prod.mk.injEq] at e
  obtain ⟨-, rfl, rfl⟩ := e
  refine ⟨mul_pos hc (by linarith [le_bornHeight (1 - u)]), fun h0 => ?_⟩
  simp only [Prod.smul_fst, smul_eq_mul, mul_eq_zero, hs.ne', false_or] at h0
  rw [Prod.smul_snd, (bornCurve_middle k hε hε' hc.ne' h0).2, Complex.smul_re, Complex.neg_re,
    smul_eq_mul]
  exact mul_ne_zero hs.ne' (neg_ne_zero.2 (deriv_bornArc_half_re k i).ne)

/-- The continued radius at a short end is below `1`. -/
theorem bornHeight_lt_one {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 4) : bornHeight ε < 1 := by
  rw [bornHeight_eq ⟨hε.le, by linarith⟩, bornRadius]
  have := Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hε) (by nlinarith [Real.pi_pos])
  linarith

end Shape

/-- **An annulus may be born earlier.**  Beside a shape whose places on its component lie in a
closed set off the arc, an annulus born at the scale `1` and one born at a smaller scale give one
map. -/
theorem Theory.totalMap_eq_of_bornShift (A : Theory.{v} R N)
    (D D' : Diagram (fun _ : Unit => K) K') {r ε d : ℝ} (hr : 0 < r) (hε : 0 < ε)
    (hε' : ε < 1 / 4) (hrd : r < 3 / 4 * d) (hd1 : d ≤ 1)
    (hb : ∀ x, (D.ball ()).toFun x = r • x) (hb' : ∀ x, (D'.ball ()).toFun x = r • x)
    {S : Shape m} {j : (Fin m → ℕ) × (Fin m → ℕ)} {i : Fin m}
    (hD : D.surface.HasShape T (S ∪ Shape.bornShape j i ε 1))
    (hD' : D'.surface.HasShape T (S ∪ Shape.bornShape j i ε d))
    {C : Set ℂ} (hC : IsClosed C) (hCarc : ∀ t ∈ Icc (0 : ℝ) 1, bornArc j i t ∉ C)
    (hSC : ∀ p v, (i, p, v) ∈ S → p.2 ∈ C)
    (hS : ∀ l p v, (l, p, v) ∈ S → 0 < p.1 ∧ (v.1 = 0 → v.2.re ≠ 0)) :
    A.totalMap D' = A.totalMap D := by
  have hd : 0 < d := by linarith
  set P : Set ℂ := bornArc j i '' Icc 0 1
  have hP : IsCompact P := isCompact_Icc.image (contDiff_bornArc j i).continuous
  obtain ⟨χ, hχ, -, hχ1, B, hB, hBC, hχ0⟩ := Manifold.exists_contDiff_eq_one_near hP
    hC.isOpen_compl (by rintro _ ⟨t, ht, rfl⟩; exact hCarc t ht)
  have hloc1 : ∀ z ∈ P, ∀ᶠ y in 𝓝 z, χ y = 1 := fun z hz =>
    hχ1.filter_mono (nhds_le_nhdsSet hz)
  have hloc0 : ∀ z ∈ C, ∀ᶠ y in 𝓝 z, χ y = 0 := fun z hz => by
    filter_upwards [hB.isClosed.isOpen_compl.mem_nhds fun h => hBC h hz] with y hy
    exact hχ0 y hy
  have hh := Shape.bornHeight_lt_one hε hε'
  have h34 := le_bornHeight ε
  obtain ⟨Φ, hΦ, hz, hval, hzero, hone⟩ := Shape.exists_shift (r := r) (a := 3 / 4)
    (b := bornHeight ε) (c := d) hr.le (by linarith) hh hd (by linarith) (by nlinarith) hχ
    (HasCompactSupport.intro hB hχ0)
  let F : Fin m → ℝ → ℝ × ℂ → ℝ × ℂ := fun l => if l = i then Φ else fun _ p => p
  have hF : ∀ l, Manifold.IsSupportedFamily (Ioo r 1 ×ˢ univ) (F l) := fun l => by
    by_cases hl : l = i
    · simpa [F, hl] using hΦ
    · simpa [F, hl] using Manifold.IsSupportedFamily.refl _
  have hFz : ∀ l τ q, (F l τ q).2 = q.2 := fun l τ q => by
    by_cases hl : l = i <;> simp [F, hl, hz]
  have hFi : F i 1 = Φ 1 := by simp [F]
  have hplace : ∀ l p v, (l, p, v) ∈ Shape.bornShape j i ε 1 → l = i ∧ p.2 ∈ P := by
    rintro l p v ⟨u, -, s, -, e⟩
    simp only [Prod.mk.injEq] at e
    obtain ⟨hl, rfl, -⟩ := e
    exact ⟨hl, _, Shape.bornTime_mem hε hε' _, rfl⟩
  have hpr : ∀ l p v, (l, p, v) ∈ S ∪ Shape.bornShape j i ε 1 →
      0 < p.1 ∧ (v.1 = 0 → v.2.re ≠ 0) := fun l p v h => h.elim (hS l p v)
    (Shape.bornShape_pos_and_re hε hε' one_pos)
  refine A.totalMap_eq_of_timeShift D D' hr hb hb' hD hD' hF hFz ?_ ?_
    (fun l p v h => (hpr l p v h).1) (fun l p v h => (hpr l p v h).2)
  · intro l p v h
    by_cases hl : l = i
    · subst hl
      have hlocal : ∀ᶠ z in 𝓝 p.2, χ z = χ p.2 := by
        rcases h with h | h
        · exact (hloc0 _ (hSC p v h)).mono fun y hy =>
            hy.trans (hloc0 _ (hSC p v h)).self_of_nhds.symm
        · exact (hloc1 _ (hplace _ p v h).2).mono fun y hy =>
            hy.trans (hloc1 _ (hplace _ p v h).2).self_of_nhds.symm
      exact hlocal.mono fun z hz' τ ρ => by simpa [F] using hval τ ρ z p.2 hz'
    · exact Eventually.of_forall fun z τ ρ => by simp [F, hl]
  · rw [Shape.map, image_union]
    refine congrArg₂ (· ∪ ·) (Shape.map_eq_self (Φ := fun l => F l 1) fun l p v h => ?_) ?_
    · by_cases hl : l = i
      · subst hl
        filter_upwards [continuous_snd.continuousAt.eventually
          (show ∀ᶠ y in 𝓝 p.2, χ y = 0 from hloc0 _ (hSC p v h))] with q hq
        simp [F, hzero 1 q hq]
      · exact Eventually.of_forall fun q => by simp [F, hl]
    · refine Shape.map_bornShape_shift hε hε' j (Φ := fun l => F l 1) ((hF i).contDiff 1) hd hd1
        (fun t ht => ?_) (hFz i 1) (fun z => ?_) (fun t ht ρ h0 => ?_)
      · simpa only [hFi] using hone _ (hχ1.self_of_nhdsSet _ ⟨t, ht, rfl⟩)
      · exact (hF i).eq_of_notMem 1 fun h => lt_irrefl (1 : ℝ) h.1.2
      · have hd' : Differentiable ℝ (F i 1) := ((hF i).contDiff 1).differentiable (by simp)
        have hf := Shape.fderiv_shift hd' (hFz i 1) (p := (ρ, bornArc j i t)) (by
          refine (hloc1 _ ⟨t, ht, rfl⟩).mono fun z hz' x => ?_
          simpa only [hFi] using hval 1 x z _ (hz'.trans
            (hχ1.self_of_nhdsSet _ ⟨t, ht, rfl⟩).symm)) (1, 0)
        rw [h0, mul_zero] at hf
        have h2 := ((hF i).bijective_fderiv 1 _).1 (hf.trans (map_zero _).symm)
        simp at h2

/-- **Strands may move at other times.**  Beside a shape of one component whose places lie in a
closed set off their paths, strands that move between the radii `a` and `b` and strands that move
the same way between `c * a` and `c * b` give one map. -/
theorem Theory.totalMap_eq_of_strandShift (A : Theory.{v} R N)
    (D D' : Diagram (fun _ : Unit => K) K') {r a b c : ℝ} (hr : 0 < r) (hra : r < a) (hab : a ≤ b)
    (hb1 : b < 1) (hc : 0 < c) (hca : r < c * a) (hcb : c * b < 1)
    (hb : ∀ x, (D.ball ()).toFun x = r • x) (hb' : ∀ x, (D'.ball ()).toFun x = r • x)
    {k : (Fin m → ℕ) × (Fin m → ℕ)} {w : Strand k → ℝ → ℂ} (hw : ∀ e, ContDiff ℝ ∞ (w e))
    (hlow : ∀ e ρ, ρ ≤ a → w e ρ = w e a) (hhigh : ∀ e ρ, b ≤ ρ → w e ρ = w e b)
    {S : Shape m} (hD : D.surface.HasShape T (Shape.strands k w (Icc r 1) ∪ S))
    (hD' : D'.surface.HasShape T (Shape.strands k (fun e ρ => w e (ρ / c)) (Icc r 1) ∪ S))
    {i : Fin m} {C : Set ℂ} (hC : IsClosed C)
    (hwC : ∀ e, e.1 = i → ∀ ρ ∈ Icc a b, w e ρ ∉ C)
    (hSC : ∀ l p v, (l, p, v) ∈ S → l = i ∧ p.2 ∈ C)
    (hS : ∀ l p v, (l, p, v) ∈ S → 0 < p.1 ∧ (v.1 = 0 → v.2.re ≠ 0)) :
    A.totalMap D' = A.totalMap D := by
  classical
  -- the paths of each component and the window around them
  let P : Fin m → Set ℂ := fun l => ⋃ e ∈ {e : Strand k | e.1 = l}, w e '' Icc a b
  have hP : ∀ l, IsCompact (P l) := fun l =>
    (Set.toFinite _).isCompact_biUnion fun e _ => isCompact_Icc.image (hw e).continuous
  have hmem : ∀ e ρ, w e ρ ∈ P e.1 := fun e ρ => by
    simp only [P, mem_iUnion₂]
    refine ⟨e, rfl, ?_⟩
    rcases le_total ρ a with h | h
    · exact ⟨a, left_mem_Icc.2 hab, (hlow e ρ h).symm⟩
    rcases le_total ρ b with h' | h'
    · exact ⟨ρ, ⟨h, h'⟩, rfl⟩
    · exact ⟨b, right_mem_Icc.2 hab, (hhigh e ρ h').symm⟩
  let O : Fin m → Set ℂ := fun l => if l = i then Cᶜ else univ
  have hwin : ∀ l, ∃ (χ : ℂ → ℝ) (Φ : ℝ → ℝ × ℂ → ℝ × ℂ),
      Manifold.IsSupportedFamily (Ioo r 1 ×ˢ univ) Φ ∧ (∀ τ q, (Φ τ q).2 = q.2) ∧
      (∀ τ ρ z z', χ z = χ z' → (Φ τ (ρ, z)).1 = (Φ τ (ρ, z')).1) ∧
      (∀ τ q, χ q.2 = 0 → Φ τ q = q) ∧
      (∀ z ∈ P l, ∀ᶠ y in 𝓝 z, χ y = 1) ∧ (∀ z ∈ C, l = i → ∀ᶠ y in 𝓝 z, χ y = 0) ∧
      ∀ z ∈ P l, ∀ ρ ∈ Icc a b, Φ 1 (ρ, z) = (c * ρ, z) := fun l => by
    have hO : IsOpen (O l) ∧ P l ⊆ O l := by
      by_cases hl : l = i
      · simp only [O, hl, ↓reduceIte]
        refine ⟨hC.isOpen_compl, fun z hz => ?_⟩
        simp only [P, mem_iUnion₂] at hz
        obtain ⟨e, he, ρ, hρ, rfl⟩ := hz
        exact hwC e he ρ hρ
      · simp [O, hl]
    obtain ⟨χ, hχ, -, hχ1, B, hB, hBO, hχ0⟩ :=
      Manifold.exists_contDiff_eq_one_near (hP l) hO.1 hO.2
    obtain ⟨Φ, hΦ, hz, hval, hzero, hone⟩ := Shape.exists_shift hr.le hra hb1 hc hca hcb hχ
      (HasCompactSupport.intro hB hχ0)
    refine ⟨χ, Φ, hΦ, hz, hval, hzero, fun z h => hχ1.filter_mono (nhds_le_nhdsSet h),
      fun z h hl => ?_, fun z h ρ hρ => (hone z (hχ1.self_of_nhdsSet z h)).self_of_nhdsSet ρ hρ⟩
    filter_upwards [hB.isClosed.isOpen_compl.mem_nhds fun hz' => by
      have := hBO hz'
      simp only [O, hl, ↓reduceIte] at this
      exact this h] with y hy
    exact hχ0 y hy
  choose χ Φ hΦ hz hval hzero hloc1 hloc0 hmul using hwin
  choose G hG hinv using fun l => (hΦ l).exists_inverse
  have hGz : ∀ l q, (G l 1 q).2 = q.2 := fun l q => by
    conv_rhs => rw [← (hinv l 1 q).2, hz]
  have hd : ∀ l, Differentiable ℝ (Φ l 1) := fun l =>
    ((hΦ l).contDiff 1).differentiable (by simp)
  -- the shift along each strand
  let g : Strand k → ℝ → ℝ := fun e x => (Φ e.1 1 (x, w e a)).1
  let g' : Strand k → ℝ → ℝ := fun e x => (G e.1 1 (x, w e a)).1
  have hpair : ∀ e x, Φ e.1 1 (x, w e a) = (g e x, w e a) ∧
      G e.1 1 (x, w e a) = (g' e x, w e a) := fun e x =>
    ⟨Prod.ext rfl (hz _ _ _), Prod.ext rfl (hGz _ _)⟩
  have hgg : ∀ e x, g' e (g e x) = x ∧ g e (g' e x) = x := fun e x => by
    constructor
    · show (G e.1 1 (g e x, _)).1 = x
      rw [← (hpair e x).1, (hinv e.1 1 _).1]
    · show (Φ e.1 1 (g' e x, _)).1 = x
      rw [← (hpair e x).2, (hinv e.1 1 _).2]
  have hgc : ∀ e, Differentiable ℝ (g e) ∧ Differentiable ℝ (g' e) := fun e =>
    ⟨((hd e.1).comp (differentiable_id.prodMk (differentiable_const _))).fst,
      ((((hG e.1).contDiff 1).differentiable (by simp)).comp
        (differentiable_id.prodMk (differentiable_const _))).fst⟩
  have hout : ∀ e x, x ∉ Ioo r 1 → g e x = x := fun e x hx => by
    show (Φ e.1 1 (x, _)).1 = x
    rw [(hΦ e.1).eq_of_notMem 1 fun h => hx h.1]
  have hmono : ∀ e, StrictMono (g e) := fun e => by
    refine ((hgc e).1.continuous.strictMono_of_inj
      (LeftInverse.injective fun x => (hgg e x).1)).resolve_right fun h => ?_
    have := h (show (0 : ℝ) < 2 by norm_num)
    rw [hout e 0 fun h => by linarith [h.1], hout e 2 fun h => by linarith [h.2]] at this
    linarith
  have hJ : ∀ e, g e '' Icc r 1 = Icc r 1 := fun e => by
    have h1 := hout e r fun h => lt_irrefl r h.1
    have h2 := hout e 1 fun h => lt_irrefl (1 : ℝ) h.2
    refine Subset.antisymm ?_ fun y hy => ⟨g' e y, ?_, (hgg e y).2⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨h1 ▸ (hmono e).monotone hx.1, h2 ▸ (hmono e).monotone hx.2⟩
    · rw [← (hgg e y).2] at hy
      exact ⟨(hmono e).le_iff_le.1 (by rw [h1]; exact hy.1),
        (hmono e).le_iff_le.1 (by rw [h2]; exact hy.2)⟩
  have hpath : (fun e ρ => w e (g' e ρ)) = fun e ρ => w e (ρ / c) := by
    funext e x
    obtain ⟨y, rfl⟩ : ∃ y, g e y = x := ⟨_, (hgg e x).2⟩
    rw [(hgg e y).1]
    have hlin : ∀ ρ ∈ Icc a b, g e ρ = c * ρ := fun ρ hρ => by
      simp only [g, hmul e.1 _ (hmem e a) ρ hρ]
    rcases le_total y a with h | h
    · rw [hlow e y h, hlow e _ ((div_le_iff₀ hc).2 ((hmono e).monotone h |>.trans_eq
        ((hlin a (left_mem_Icc.2 hab)).trans (mul_comm c a))))]
    rcases le_total y b with h' | h'
    · rw [hlin y ⟨h, h'⟩, mul_div_cancel_left₀ y hc.ne']
    · rw [hhigh e y h', hhigh e _ ((le_div_iff₀ hc).2 (((mul_comm b c).trans
        (hlin b (right_mem_Icc.2 hab)).symm).trans_le ((hmono e).monotone h')))]
  have hpr : ∀ l p v, (l, p, v) ∈ Shape.strands k w (Icc r 1) ∪ S →
      0 < p.1 ∧ (v.1 = 0 → v.2.re ≠ 0) := fun l p v h => h.elim
    (Shape.strands_pos_and_re fun ρ hρ => hr.trans_le hρ.1) (hS l p v)
  refine A.totalMap_eq_of_timeShift D D' hr hb hb' hD hD' hΦ hz ?_ ?_
    (fun l p v h => (hpr l p v h).1) (fun l p v h => (hpr l p v h).2)
  · rintro l p v (⟨e, ρ, -, s, -, h⟩ | h)
    · simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, -⟩ := h
      exact (hloc1 _ _ (hmem e ρ)).mono fun z hz' τ x =>
        hval _ τ x z _ (hz'.trans (hloc1 _ _ (hmem e ρ)).self_of_nhds.symm)
    · obtain ⟨hl, hp⟩ := hSC l p v h
      exact (hloc0 l _ hp hl).mono fun z hz' τ x =>
        hval _ τ x z _ (hz'.trans (hloc0 l _ hp hl).self_of_nhds.symm)
  · rw [Shape.map, image_union]
    refine congrArg₂ (· ∪ ·) ?_ (Shape.map_eq_self (Φ := fun l => Φ l 1) fun l p v h => ?_)
    · rw [← hpath]
      refine Shape.map_shift_strands (Φ := fun l => Φ l 1) hd (fun l q => hz l 1 q) w
        (fun e => (hw e).differentiable (by simp)) _ g g' (fun e => (hgc e).1)
        (fun e => (hgc e).2) (fun e x => (hgg e x).1) hmono hJ fun e ρ _ => ?_
      exact (hloc1 _ _ (hmem e ρ)).mono fun z hz' x =>
        hval _ 1 x z _ (hz'.trans (hloc1 _ _ (hmem e a)).self_of_nhds.symm)
    · obtain ⟨hl, hp⟩ := hSC l p v h
      filter_upwards [continuous_snd.continuousAt.eventually
        (show ∀ᶠ y in 𝓝 p.2, χ l y = 0 from hloc0 l _ hp hl)] with q hq
      simp [hzero l 1 q hq]

end Lasagna

end
