/-
Every framed tangle in place is the tangle of a relative 2-handlebody in standard form.
-/
import Canon.Lemmas.FurtherNotions.RelativeHandlebody.StandardPieces

/-!
# The framed link of the standard form

The strips along the arcs of a framed tangle and the strands through the 1-handles are joined to
closed bands.

## Main definitions

* `FurtherNotions.RelativeHandlebody.transversals`: the segments across these strips.

## Main results

* `FurtherNotions.RelativeHandlebody.IsPlaced.exists_transversals`: the bands of the standard form.
* `FurtherNotions.RelativeHandlebody.IsPlaced.exists_isBandFamily`: made thinner they sweep out the
  framed links of smaller width.
* `FurtherNotions.RelativeHandlebody.IsPlaced.exists_isBuiltFrom`: every framed tangle in place is the
  tangle of a relative 2-handlebody in standard form.
-/

open Set Function Metric Skein Skein.RibbonSurgery
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody

variable {a c s m t : ℕ} {k : ℕ → ℕ} {h ε δ ρ : ℝ} {S : FramedTangleB a c} {ℓ : Fin a → ℝ}
  {A F : Fin a ⊕ Fin c → ℝ → ℝ × ℝ × ℝ}

/-- The lengths of the components of a tangle: `ℓ i` for the arcs, `1` for the closed ones. -/
def runLength (ℓ : Fin a → ℝ) : Fin a ⊕ Fin c → ℝ :=
  Sum.elim ℓ fun _ => 1

variable (a c s m t k) in
/-- The indices of the strips: the components of the tangle, and the strands. -/
abbrev Piece : Type :=
  (Fin a ⊕ Fin c) ⊕ Strand s m t k

/-- The strips along the curves `A u` with the fields `F u`, and those of the strands. -/
def pieceStrip (hh : 2 < h) (x₀ : (standingBase s m t hh).region.Front) (ε : ℝ)
    (A F : Fin a ⊕ Fin c → ℝ → ℝ × ℝ × ℝ) :
    Piece a c s m t k → ℝ × ℝ → (standingBase s m t hh).region.Front :=
  Sum.elim (fun u => fieldStrip _ x₀ ε (A u) (F u)) (strandStrip hh x₀ ε)

/-- The lengths of the strips. -/
def pieceLength (ℓ : Fin a → ℝ) : Piece a c s m t k → ℝ :=
  Sum.elim (runLength ℓ) fun σ => 2 * σ.1.depth

/-- The joined ends of the strips. -/
def pieceMate (e : Fin a × Bool ≃ Strand s m t k × Bool) :
    Piece a c s m t k × Bool → Piece a c s m t k × Bool
  | (.inl (.inl i), b) => (.inr (e (i, b)).1, (e (i, b)).2)
  | (.inl (.inr j), b) => (.inl (.inr j), !b)
  | (.inr σ, b) => (.inl (.inl (e.symm (σ, b)).1), (e.symm (σ, b)).2)

/-- No end of a strip is joined to itself. -/
theorem pieceMate_ne (e : Fin a × Bool ≃ Strand s m t k × Bool) (x : Piece a c s m t k × Bool) :
    pieceMate e x ≠ x := by
  obtain ⟨(i | j) | σ, b⟩ := x <;> simp [pieceMate]

/-- Joining the ends of the strips is an involution. -/
theorem involutive_pieceMate (e : Fin a × Bool ≃ Strand s m t k × Bool) :
    Involutive (pieceMate (c := c) e) := by
  rintro ⟨(i | j) | σ, b⟩ <;> simp [pieceMate]

/-- Near two joined ends the strips continue each other. -/
theorem endChart_pieceMate (hh : 2 < h) (x₀ : (standingBase s m t hh).region.Front)
    (hA : IsUnitRun S ℓ A F ρ) {e : Fin a × Bool ≃ Strand s m t k × Bool}
    (he : ∀ x, strandEnd h (e x) = S.endPoint x) (y : Piece a c s m t k × Bool) {x : ℝ} (r : ℝ)
    (hx : |x| < ρ) (hx' : |x| ≤ 1 / 20) :
    endChart (pieceStrip hh x₀ ε A F) (pieceLength ℓ) (pieceMate e y) (x, r) =
      endChart (pieceStrip hh x₀ ε A F) (pieceLength ℓ) y (-x, r) := by
  have h1 : ∀ (y : Fin a × Bool) (x : ℝ), |x| < ρ →
      endChart (pieceStrip hh x₀ ε A F) (pieceLength (k := k) ℓ) (.inl (.inl y.1), y.2) (x, r) =
        (standingBase s m t hh).region.point x₀ (boxPoint (S.endPoint y +
          (0, 0, inward (S.endPoint y) * x) + (ε * r) • (0, -1, 0))) := fun y x hx => by
    obtain ⟨h2, h3⟩ := hA.eq_end y x hx
    rw [← h2, ← h3]
    obtain ⟨i, b⟩ := y
    cases b <;> rfl
  have h2 : ∀ (y : Strand s m t k × Bool) (x : ℝ), |x| ≤ 1 / 20 →
      endChart (pieceStrip hh x₀ ε A F) (pieceLength ℓ) (.inr y.1, y.2) (x, r) =
        (standingBase s m t hh).region.point x₀ (boxPoint (strandEnd h y +
          (0, 0, inward (strandEnd h y) * -x) + (ε * r) • (0, -1, 0))) := fun y x hx =>
    endChart_strandStrip hh x₀ y hx r
  obtain ⟨(i | j) | σ, b⟩ := y
  · refine (h2 (e (i, b)) x hx').trans ?_
    rw [he]
    exact (h1 (i, b) (-x) (by rwa [abs_neg])).symm
  · have h3 : ∀ x, fieldStrip (standingBase s m t hh).region x₀ ε (A (.inr j)) (F (.inr j))
        (x + 1, r) = fieldStrip _ x₀ ε (A (.inr j)) (F (.inr j)) (x, r) := fun x => by
      rw [(hA.eq_circle j).1, (hA.eq_circle j).2]
      simp only [fieldStrip, S.circle_periodic j x, S.circleFrame_periodic j x]
    cases b
    · have h4 := h3 (-x)
      rw [neg_add_eq_sub] at h4
      exact h4
    · have h4 := h3 x
      rw [add_comm] at h4
      refine h4.symm.trans ?_
      show _ = fieldStrip _ x₀ ε (A (.inr j)) (F (.inr j)) (1 - -x, r)
      rw [sub_neg_eq_add]
  · refine (h1 (e.symm (σ, b)) x hx).trans ?_
    rw [← he, e.apply_symm_apply]
    refine Eq.trans ?_ (h2 (σ, b) (-x) (by rwa [abs_neg])).symm
    rw [neg_neg]

/-- The velocity of a curve after a change of its parameter. -/
theorem deriv_eq_of_eqOn_Icc {f g : ℝ → ℝ × ℝ × ℝ} {φ : ℝ → ℝ} {l x : ℝ} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (hφ : ContDiff ℝ ∞ φ) (hl : 0 < l) (hx : x ∈ Icc 0 l)
    (h : ∀ x ∈ Icc 0 l, f x = g (φ x)) : deriv f x = deriv φ x • deriv g (φ x) := by
  have h1 : HasDerivAt (fun x => g (φ x)) (deriv φ x • deriv g (φ x)) x :=
    ((hg.differentiable (by simp)) (φ x)).hasDerivAt.scomp x
      (hφ.differentiable (by simp) x).hasDerivAt
  have hu := uniqueDiffOn_Icc hl x hx
  rw [← (hf.differentiable (by simp) x).derivWithin hu, derivWithin_congr h (h x hx),
    h1.hasDerivWithinAt.derivWithin hu]

/-- The points of the ribbon of a thin tangle lie in its box. -/
theorem IsThin.height_mem (hS : IsThin δ S) {q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} (hq : q ∈ S.framing)
    {r : ℝ} (hr : |r| ≤ δ) : 0 ≤ (q.1 + r • q.2).2.2 ∧ (q.1 + r • q.2).2.2 ≤ S.height :=
  (hS.mem_box !₂[(q.1 + r • q.2).1, (q.1 + r • q.2).2.1, (q.1 + r • q.2).2.2]
    ⟨q, hq, r, hr, rfl⟩).2.2.2

namespace IsUnitRun

variable (hA : IsUnitRun S ℓ A F ρ)

include hA

/-- The arcs have positive lengths. -/
theorem length_pos (i : Fin a) : 0 < ℓ i :=
  hA.pos.trans ((lt_mul_left hA.pos one_lt_two).trans (hA.two_mul_lt i))

/-- A parameter of an arc, divided by its length, lies in the unit interval. -/
theorem div_mem {i : Fin a} {x : ℝ} (hx : x ∈ Icc 0 (ℓ i)) : x / ℓ i ∈ Icc (0 : ℝ) 1 :=
  ⟨div_nonneg hx.1 (hA.length_pos i).le, (div_le_one (hA.length_pos i)).2 hx.2⟩

/-- The curves and fields of a run of unit speed are points and vectors of the framing of the
tangle. -/
theorem mem_framing {u : Fin a ⊕ Fin c} {x : ℝ} (hx : x ∈ Icc 0 (runLength ℓ u)) :
    (A u x, F u x) ∈ S.framing := by
  obtain i | j := u
  · obtain ⟨h1, h2⟩ := hA.eq_arc i x hx
    rw [h1, h2]
    exact S.mem_framing_arc i (hA.div_mem hx)
  · rw [(hA.eq_circle j).1, (hA.eq_circle j).2]
    exact S.mem_framing_circle j x

/-- Two parameters of a point of the tangle agree or are the two ends of a closed component. -/
theorem eq_of_curve_eq (e : Fin a × Bool ≃ Strand s m t k × Bool) {u v : Fin a ⊕ Fin c} {x y : ℝ}
    (hx : x ∈ Icc 0 (runLength ℓ u)) (hy : y ∈ Icc 0 (runLength ℓ v)) (h : A u x = A v y) :
    (u = v ∧ x = y) ∨ ∃ β γ, pieceMate e (.inl u, β) = (.inl v, γ) ∧
      x = endPos (runLength ℓ) (u, β) ∧ y = endPos (runLength ℓ) (v, γ) := by
  obtain i | j := u <;> obtain i' | j' := v
  · rw [(hA.eq_arc i x hx).1, (hA.eq_arc i' y hy).1] at h
    obtain ⟨rfl, h1⟩ := S.arc_injective i i' _ (hA.div_mem hx) _ (hA.div_mem hy) h
    exact Or.inl ⟨rfl, (div_left_inj' (hA.length_pos i).ne').1 h1⟩
  · rw [(hA.eq_arc i x hx).1, (hA.eq_circle j').1] at h
    exact absurd h (S.arc_ne_circle i j' _ (hA.div_mem hx) y)
  · rw [(hA.eq_arc i' y hy).1, (hA.eq_circle j).1] at h
    exact absurd h.symm (S.arc_ne_circle i' j _ (hA.div_mem hy) x)
  · rw [(hA.eq_circle j).1, (hA.eq_circle j').1] at h
    obtain ⟨rfl, n, hn⟩ := S.toTangleB.circle_eq_imp h
    have h1 : x ≤ 1 := hx.2
    have h2 : y ≤ 1 := hy.2
    have h3 : (n : ℝ) ≤ 1 := by linarith [hy.1]
    have h4 : (-1 : ℝ) ≤ n := by linarith [hx.1]
    have h5 : n ≤ 1 := by exact_mod_cast h3
    have h6 : -1 ≤ n := by exact_mod_cast h4
    obtain rfl | rfl | rfl : n = -1 ∨ n = 0 ∨ n = 1 := by omega
    · refine Or.inr ⟨false, true, rfl, ?_, ?_⟩
      · show x = 0
        push_cast at hn
        linarith [hx.1]
      · show y = 1
        push_cast at hn
        linarith [hx.1]
    · refine Or.inl ⟨rfl, ?_⟩
      push_cast at hn
      linarith
    · refine Or.inr ⟨true, false, rfl, ?_, ?_⟩
      · show x = 1
        push_cast at hn
        linarith [hy.1]
      · show y = 0
        push_cast at hn
        linarith [hy.1]

/-- A parameter of an end of an arc. -/
theorem eq_end_of_curve_eq {u : Fin a ⊕ Fin c} {x : ℝ} (hx : x ∈ Icc 0 (runLength ℓ u))
    {y : Fin a × Bool} (h : A u x = S.endPoint y) :
    u = .inl y.1 ∧ x = endPos (runLength (c := c) ℓ) (.inl y.1, y.2) := by
  obtain ⟨i, b⟩ := y
  have hb : (if b then (1 : ℝ) else 0) ∈ Icc (0 : ℝ) 1 := by cases b <;> simp
  obtain i' | j := u
  · rw [(hA.eq_arc i' x hx).1] at h
    obtain ⟨rfl, h1⟩ := S.arc_injective i' i _ (hA.div_mem hx) _ hb h
    refine ⟨rfl, ?_⟩
    rw [div_eq_iff (hA.length_pos i').ne'] at h1
    cases b
    · exact h1.trans (zero_mul _)
    · exact h1.trans (one_mul _)
  · rw [(hA.eq_circle j).1] at h
    exact absurd h.symm (S.arc_ne_circle i j _ hb x)

/-- At the ends of the arcs the framing vector is `(0, -1, 0)`. -/
theorem endPoint_mem_framing (y : Fin a × Bool) : (S.endPoint y, (0, -1, 0)) ∈ S.framing := by
  obtain ⟨h1, h2⟩ := hA.eq_end y 0 (by simpa using hA.pos)
  have h3 : (if y.2 then ℓ y.1 - 0 else 0) ∈ Icc 0 (runLength ℓ (.inl y.1 : Fin a ⊕ Fin c)) := by
    have := hA.length_pos y.1
    obtain ⟨i, b⟩ := y
    cases b
    · exact ⟨le_rfl, this.le⟩
    · exact ⟨by simpa using this.le, by simp [runLength]⟩
  have h4 := hA.mem_framing h3
  rwa [h1, h2, mul_zero, Prod.mk_zero_zero, Prod.mk_zero_zero, add_zero] at h4

/-- **The strips are embedded and meet at their ends only.** -/
theorem eq_of_pieceStrip_eq (hSh : S.height + 2 = h) (hh : 2 < h)
    (x₀ : (standingBase s m t hh).region.Front) {e : Fin a × Bool ≃ Strand s m t k × Bool}
    (he : ∀ x, strandEnd h (e x) = S.endPoint x) (hS : IsThin δ S) (hε : ε ≠ 0)
    {p q : Piece a c s m t k} {x y r r' : ℝ} (hx : x ∈ Icc 0 (pieceLength ℓ p))
    (hy : y ∈ Icc 0 (pieceLength ℓ q)) (hr : |ε * r| ≤ δ) (hr' : |ε * r'| ≤ δ)
    (heq : pieceStrip hh x₀ ε A F p (x, r) = pieceStrip hh x₀ ε A F q (y, r')) :
    r = r' ∧ ((p = q ∧ x = y) ∨ ∃ β γ, pieceMate e (p, β) = (q, γ) ∧
      x = endPos (pieceLength ℓ) (p, β) ∧ y = endPos (pieceLength ℓ) (q, γ)) := by
  -- a strip of the tangle and the strip of a strand
  have key : ∀ (u : Fin a ⊕ Fin c) (σ : Strand s m t k) (x y r r' : ℝ),
      x ∈ Icc 0 (runLength ℓ u) → y ∈ Icc 0 (2 * σ.1.depth) → |ε * r| ≤ δ → |ε * r'| ≤ δ →
      fieldStrip _ x₀ ε (A u) (F u) (x, r) = strandStrip hh x₀ ε σ (y, r') →
      r = r' ∧ ∃ β γ, pieceMate e (.inl u, β) = (.inr σ, γ) ∧ x = endPos (runLength ℓ) (u, β) ∧
        y = endPos (fun σ : Strand s m t k => 2 * σ.1.depth) (σ, γ) := by
    intro u σ x y r r' hx hy hr hr' heq
    obtain ⟨h1, h2⟩ := hS.height_mem (hA.mem_framing hx) hr
    obtain ⟨b, hb, h3⟩ := eq_of_point_eq_strandStrip hh x₀ h1 (by linarith) hy heq
    set z := e.symm (σ, b) with hz
    have hz' : e z = (σ, b) := e.apply_symm_apply _
    rw [← hz', he] at h3
    obtain ⟨h4, h5⟩ := hS.injective _ (hA.mem_framing hx) _ (hA.endPoint_mem_framing z) _ _ hr hr'
      h3
    obtain ⟨rfl, h6⟩ := hA.eq_end_of_curve_eq hx (congrArg Prod.fst h4)
    exact ⟨mul_left_cancel₀ hε h5, z.2, b, by
      show (Sum.inr (e z).1, (e z).2) = _
      rw [hz'], h6, hb⟩
  obtain u | σ := p <;> obtain v | σ' := q
  · obtain ⟨h1, h2⟩ := hS.height_mem (hA.mem_framing hx) hr
    obtain ⟨h3, h4⟩ := hS.height_mem (hA.mem_framing hy) hr'
    have hz : ∀ P : ℝ × ℝ × ℝ, boxPoint P 2 = P.2.2 + 1 := fun _ => rfl
    have h5 := (rel_iff_of_between hh (by rw [hz]; linarith) (by rw [hz]; linarith)).1
      ((Region.point_eq_point_iff (mem_outside_of_between hh (by rw [hz]; linarith)
        (by rw [hz]; linarith)) (mem_outside_of_between hh (by rw [hz]; linarith)
          (by rw [hz]; linarith))).1 heq)
    obtain ⟨h6, h7⟩ := hS.injective _ (hA.mem_framing hx) _ (hA.mem_framing hy) _ _ hr hr'
      (boxPoint_injective h5)
    refine ⟨mul_left_cancel₀ hε h7, ?_⟩
    obtain ⟨rfl, rfl⟩ | h8 := hA.eq_of_curve_eq e hx hy (congrArg Prod.fst h6)
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr h8
  · obtain ⟨h1, h2⟩ := key u σ' x y r r' hx hy hr hr' heq
    exact ⟨h1, Or.inr h2⟩
  · obtain ⟨h1, β, γ, h2, h3, h4⟩ := key v σ y x r' r hy hx hr' hr heq.symm
    refine ⟨h1.symm, Or.inr ⟨γ, β, ?_, h4, h3⟩⟩
    rw [← h2, involutive_pieceMate]
  · obtain ⟨rfl, rfl, h1⟩ := eq_of_strandStrip_eq hh x₀ hε hx hy heq
    exact ⟨h1, Or.inl ⟨rfl, rfl⟩⟩

/-- The framing vectors are nonzero. -/
theorem field_ne_zero {u : Fin a ⊕ Fin c} {x : ℝ} (hx : x ∈ Icc 0 (runLength ℓ u)) :
    F u x ≠ 0 := by
  obtain i | j := u
  · rw [(hA.eq_arc i x hx).2]
    simpa using S.arcFrame_not_tangent i _ (hA.div_mem hx) 0
  · rw [(hA.eq_circle j).2]
    simpa using S.circleFrame_not_tangent j x 0

/-- A thin ribbon is immersed. -/
theorem deriv_add_ne (hS : IsThin δ S) {u : Fin a ⊕ Fin c} {x r : ℝ}
    (hx : x ∈ Icc 0 (runLength ℓ u)) (hr : |r| ≤ δ) (y : ℝ) :
    deriv (A u) x + r • deriv (F u) x ≠ y • F u x := by
  obtain i | j := u
  · have hℓ := hA.length_pos i
    have hφ : ContDiff ℝ ∞ fun x => x / ℓ i := contDiff_id.div_const _
    have hφ' : deriv (fun x => x / ℓ i) x = (ℓ i)⁻¹ :=
      ((hasDerivAt_id x).div_const (ℓ i)).deriv.trans (one_div _)
    have h1 := deriv_eq_of_eqOn_Icc (hA.contDiff_curve (.inl i)) (S.arc_contDiff i) hφ hℓ hx
      fun x hx => (hA.eq_arc i x hx).1
    have h2 := deriv_eq_of_eqOn_Icc (hA.contDiff_field (.inl i)) (S.arcFrame_contDiff i) hφ hℓ hx
      fun x hx => (hA.eq_arc i x hx).2
    intro h3
    rw [h1, h2, hφ', (hA.eq_arc i x hx).2, smul_comm, ← smul_add, inv_smul_eq_iff₀ hℓ.ne',
      smul_smul] at h3
    exact hS.arc_immersed i _ (hA.div_mem hx) r hr _ h3
  · rw [(hA.eq_circle j).1, (hA.eq_circle j).2]
    exact hS.circle_immersed j x r hr y

/-- The framing of the tangle consists of the values of the curves and fields. -/
theorem mem_framing_iff {q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} :
    q ∈ S.framing ↔ ∃ u, ∃ x ∈ Icc 0 (runLength ℓ u), q = (A u x, F u x) := by
  refine ⟨?_, fun ⟨u, x, hx, h⟩ => h ▸ hA.mem_framing hx⟩
  rintro (⟨i, t, ht, rfl⟩ | ⟨j, t, rfl⟩)
  · have hℓ := hA.length_pos i
    have hx : ℓ i * t ∈ Icc 0 (ℓ i) :=
      ⟨mul_nonneg hℓ.le ht.1, mul_le_of_le_one_right hℓ.le ht.2⟩
    refine ⟨.inl i, ℓ i * t, hx, ?_⟩
    rw [(hA.eq_arc i _ hx).1, (hA.eq_arc i _ hx).2, mul_div_cancel_left₀ _ hℓ.ne']
  · refine ⟨.inr j, Int.fract t, ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, ?_⟩
    rw [(hA.eq_circle j).1, (hA.eq_circle j).2]
    have h1 := (S.circle_periodic j).sub_int_mul_eq (x := t) ⌊t⌋
    have h2 := (S.circleFrame_periodic j).sub_int_mul_eq (x := t) ⌊t⌋
    rw [mul_one] at h1 h2
    rw [Int.fract, h1, h2]

/-- The parameters of the strips near which they are smooth. -/
theorem mem_outside (hSh : S.height + 2 = h) (hh : 2 < h) (hS : IsThin δ S) {u : Fin a ⊕ Fin c}
    {x r : ℝ} (h1 : -ρ < x) (h1' : -(1 / 20) < x) (h2 : x < runLength ℓ u + ρ)
    (h2' : x < runLength ℓ u + 1 / 20) (hr : |r| ≤ δ) :
    boxPoint (A u x + r • F u x) ∈ (standingBase s m t hh).region.outside := by
  have hz : ∀ P : ℝ × ℝ × ℝ, boxPoint P 2 = P.2.2 + 1 := fun _ => rfl
  have key : -(1 / 20) ≤ (A u x + r • F u x).2.2 ∧ (A u x + r • F u x).2.2 ≤ S.height + 1 / 20 := by
    by_cases hx : x ∈ Icc 0 (runLength ℓ u)
    · have := hS.height_mem (hA.mem_framing hx) hr
      constructor <;> linarith [this.1, this.2]
    obtain i | j := u
    · have hend : ∀ (b : Bool) (y : ℝ), |y| < ρ → |y| ≤ 1 / 20 → x = (if b then ℓ i - y else y) →
          -(1 / 20) ≤ (A (.inl i) x + r • F (.inl i) x).2.2 ∧
            (A (.inl i) x + r • F (.inl i) x).2.2 ≤ S.height + 1 / 20 := by
        intro b y hy hy' hxy
        obtain ⟨h3, h4⟩ := hA.eq_end (i, b) y hy
        rw [hxy, h3, h4]
        have h5 := (S.endPoint_mem_endLines (i, b)).2.2.2
        have h6 := abs_le.1 hy'
        have h7 := S.height_pos
        simp only [Prod.snd_add, Prod.smul_snd, smul_zero, add_zero, inward]
        split_ifs with h8
        · rw [h8]
          constructor <;> linarith
        · rw [h5.resolve_left h8]
          constructor <;> linarith
      rcases not_and_or.1 hx with h3 | h3
      · rw [not_le] at h3
        exact hend false x (abs_lt.2 ⟨h1, by linarith [hA.pos]⟩) (abs_le.2 ⟨h1'.le, by linarith⟩)
          rfl
      · rw [not_le] at h3
        have h3' : ℓ i < x := h3
        have h2a : x < ℓ i + ρ := h2
        have h2b : x < ℓ i + 1 / 20 := h2'
        exact hend true (ℓ i - x) (abs_lt.2 ⟨by linarith, by linarith [hA.pos]⟩)
          (abs_le.2 ⟨by linarith, by linarith⟩) (by simp)
    · have h3 : (A (.inr j) x, F (.inr j) x) ∈ S.framing := by
        rw [(hA.eq_circle j).1, (hA.eq_circle j).2]
        exact S.mem_framing_circle j x
      have := hS.height_mem h3 hr
      constructor <;> linarith [this.1, this.2]
  exact mem_outside_of_between hh (by rw [hz]; linarith [key.1]) (by rw [hz]; linarith [key.2])

/-- **The strips are swept out by a family of bands.** -/
theorem exists_isBandFamily (hSh : S.height + 2 = h) (hh : 2 < h)
    (x₀ : (standingBase s m t hh).region.Front) {e : Fin a × Bool ≃ Strand s m t k × Bool}
    (he : ∀ x, strandEnd h (e x) = S.endPoint x) (hS : IsThin ε S) :
    ∃ (n : ℕ) (b : Fin n → ℝ × ℝ → (standingBase s m t hh).region.Front), IsBandFamily (𝓡 3) b ∧
      bandSet b = ⋃ p : Piece a c s m t k,
        pieceStrip hh x₀ ε A F p '' (Icc 0 (pieceLength ℓ p) ×ˢ Icc (-1) 1) ∧
      ∀ i y, ∃ p : Piece a c s m t k, ∃ x ∈ Icc 0 (pieceLength ℓ p), ∃ w : ℝ, w ≠ 0 ∧
        ∀ r t, |r| < min ρ (1 / 20) → |t| ≤ 1 →
          b i (y + w * r, t) = pieceStrip hh x₀ ε A F p (x + r, t) := by
  have hε := hS.pos
  have hb : ∀ r : ℝ, |r| ≤ 1 → |ε * r| ≤ ε := fun r hr => by
    rw [abs_mul, abs_of_pos hε]
    exact mul_le_of_le_one_right hε.le hr
  let U : Piece a c s m t k → Set (ℝ × ℝ) :=
    Sum.elim (fun u => {q | boxPoint (A u q.1 + (ε * q.2) • F u q.1) ∈
      (standingBase s m t hh).region.outside}) fun σ => {q | |σ.1.depth - q.1| < 2}
  have hbox : ∀ u, ContDiff ℝ ∞ fun q : ℝ × ℝ => boxPoint (A u q.1 + (ε * q.2) • F u q.1) :=
    fun u => contDiff_boxPoint.comp (((hA.contDiff_curve u).comp contDiff_fst).add
      ((contDiff_const.mul contDiff_snd).smul ((hA.contDiff_field u).comp contDiff_fst)))
  have hρ0 : 0 < min ρ (1 / 20) := lt_min hA.pos (by norm_num)
  have hlen : ∀ p : Piece a c s m t k, min ρ (1 / 20) < pieceLength ℓ p := by
    rintro ((i | j) | σ)
    · have h1 := hA.two_mul_lt i
      have h2 := hA.pos
      exact (min_le_left _ _).trans_lt (show ρ < ℓ i by linarith)
    · exact (min_le_right _ _).trans_lt (show (1 / 20 : ℝ) < 1 by norm_num)
    · have := σ.1.depth_mem.1
      exact (min_le_right _ _).trans_lt (show 1 / 20 < 2 * σ.1.depth by linarith)
  have hmem : ∀ (p : Piece a c s m t k) x r, -min ρ (1 / 20) < x →
      x < pieceLength ℓ p + min ρ (1 / 20) → |r| ≤ 1 → (x, r) ∈ U p := by
    intro p x r h1 h2 hr
    have h3 := min_le_left ρ (1 / 20)
    have h4 := min_le_right ρ (1 / 20)
    obtain u | σ := p
    · have h5 : x < runLength ℓ u + min ρ (1 / 20) := h2
      exact hA.mem_outside hSh hh hS (by linarith) (by linarith) (by linarith) (by linarith)
        (hb r hr)
    · have h5 : x < 2 * σ.1.depth + min ρ (1 / 20) := h2
      have h6 : σ.1.depth ≤ 7 / 4 := by
        have := σ.1.reach_mem.2
        rw [Stand.depth]
        linarith
      exact abs_lt.2 ⟨by show -2 < σ.1.depth - x; linarith, by
        show σ.1.depth - x < 2
        linarith⟩
  refine exists_isBandFamily_of_strips (mate := pieceMate e) (U := U) hρ0 hlen (pieceMate_ne e)
    (involutive_pieceMate e) ?_ hmem ?_ (fun y x r hx _ => endChart_pieceMate hh x₀ hA he y r
      (hx.trans_le (min_le_left _ _)) (hx.le.trans (min_le_right _ _))) ?_
    fun p q x hx y hy r r' hr hr' heq =>
      hA.eq_of_pieceStrip_eq hSh hh x₀ he hS hε.ne' hx hy (hb r hr) (hb r' hr') heq
  · rintro (u | σ)
    · exact (standingBase s m t hh).region.outside.isOpen.preimage (hbox u).continuous
    · exact isOpen_lt (by fun_prop) continuous_const
  · rintro (u | σ)
    · exact contMDiffOn_point_comp x₀ (hbox u)
    · exact contMDiffOn_strandStrip hh x₀ σ
  · rintro (u | σ) x hx r hr
    · have hx' : x ∈ Icc 0 (runLength ℓ u) := hx
      exact injective_mfderiv_fieldStrip x₀ (hA.contDiff_curve u) (hA.contDiff_field u) hε.ne'
        (hmem (.inl u) x r (by linarith [hx.1]) (by linarith [hx.2]) hr) (hA.field_ne_zero hx')
        (hA.deriv_add_ne hS hx' (hb r hr))
    · exact injective_mfderiv_strandStrip hh x₀ hε.ne' σ
        (hmem (.inr σ) x r (by linarith [hx.1]) (by linarith [hx.2]) hr)

end IsUnitRun

/-- A change of parametrisation keeps a framed tangle thin. -/
theorem IsThin.of_isReparam {S' : FramedTangleB a c} (hS : IsThin ε S) (h : S.IsReparam S') :
    IsThin ε S' := by
  have hfr := h.framing_eq
  have hrib : ribbon ε S' = ribbon ε S := by
    rw [ribbon, ribbon, hfr]
  obtain ⟨σ, τ, φ, ψ, hv, h1, h2⟩ := h
  refine ⟨hS.pos, ?_, ?_, fun i' => ?_, fun j' => ?_⟩
  · rw [hrib, ← hv.1, ← hv.2.1]
    exact hS.mem_box
  · rw [← hfr]
    exact hS.injective
  · obtain ⟨i, rfl⟩ := σ.surjective i'
    intro t ht r hr x h3
    have hd := (hv.arc_diffeo i).2.1 t
    rw [deriv_eq_of_eqOn_Icc (S'.arc_contDiff _) (S.arc_contDiff i) (hv.arc_diffeo i).1 one_pos ht
        fun t ht => hv.arc_eq i ht,
      deriv_eq_of_eqOn_Icc (S'.arcFrame_contDiff _) (S.arcFrame_contDiff i) (hv.arc_diffeo i).1
        one_pos ht (h1 i), h1 i t ht, smul_comm, ← smul_add, ← eq_inv_smul_iff₀ hd.ne',
      smul_smul] at h3
    exact hS.arc_immersed i _ ((hv.arc_diffeo i).mem_Icc (hv.arc_zero i) (hv.arc_one i) ht) r hr _
      h3
  · obtain ⟨j, rfl⟩ := τ.surjective j'
    intro t r hr x h3
    have hd := (hv.circle_diffeo j).2.1 t
    have hψ := (hv.circle_diffeo j).1.differentiable (by simp) t
    rw [show S'.circle (τ j) = S.circle j ∘ ψ j from funext fun t => hv.circle_eq j t,
      show S'.circleFrame (τ j) = S.circleFrame j ∘ ψ j from funext (h2 j),
      deriv.scomp _ (((S.circle_contDiff j).differentiable (by simp)) _) hψ,
      deriv.scomp _ (((S.circleFrame_contDiff j).differentiable (by simp)) _) hψ, smul_comm,
      ← smul_add, ← eq_inv_smul_iff₀ hd.ne', smul_smul] at h3
    exact hS.circle_immersed j _ r hr _ h3

/-- A change of parametrisation keeps a framed tangle in place. -/
theorem IsPlaced.of_isReparam {S' : FramedTangleB a c} (hS : IsPlaced s t m k S)
    (h : S.IsReparam S') (hv : S'.toTangleB.HasVerticalEnds) (hb : S'.HasBlackboardEnds) :
    IsPlaced s t m k S' := by
  have hc := h.toTangleB.carrier_eq
  have hh := h.toTangleB.height_eq
  refine ⟨hv, hb, ?_, ?_⟩
  · rw [← hc]
    exact hS.bottom
  · rw [← hc, ← hh]
    exact hS.top

/-- A ribbon of smaller half width is contained in one of larger half width. -/
theorem ribbon_mono (h : ε ≤ δ) : ribbon ε S ⊆ ribbon δ S := by
  rintro p ⟨q, hq, r, hr, e⟩
  exact ⟨q, hq, r, hr.trans h, e⟩

/-- Every thinner ribbon is an embedded strip. -/
theorem IsThin.mono (hS : IsThin δ S) (hε : 0 < ε) (h : ε ≤ δ) : IsThin ε S where
  pos := hε
  mem_box p hp := hS.mem_box p (ribbon_mono h hp)
  injective q hq q' hq' r r' hr hr' := hS.injective q hq q' hq' r r' (hr.trans h) (hr'.trans h)
  arc_immersed i t ht r hr := hS.arc_immersed i t ht r (hr.trans h)
  circle_immersed j t r hr := hS.circle_immersed j t r (hr.trans h)

/-- The strips along the framing vectors of the tangle are drawn as its ribbon. -/
theorem exists_point_eq_iff_mem_ribbon (hSh : S.height + 2 = h) (hh : 2 < h)
    (x₀ : (standingBase s m t hh).region.Front) (hS : IsThin ε S) {p : Space}
    (hp : p ∈ (standingBase s m t hh).region.outside) :
    (∃ q ∈ S.framing, ∃ r : ℝ, |r| ≤ 1 ∧ (standingBase s m t hh).region.point x₀
      (boxPoint (q.1 + (ε * r) • q.2)) = (standingBase s m t hh).region.point x₀ p) ↔
        p ∈ raise 1 '' ribbon ε S := by
  have hε := hS.pos
  have hz : ∀ P : ℝ × ℝ × ℝ, boxPoint P 2 = P.2.2 + 1 := fun _ => rfl
  have hbox : ∀ P : ℝ × ℝ × ℝ, boxPoint P = raise 1 !₂[P.1, P.2.1, P.2.2] := fun P => by
    ext j
    fin_cases j <;> simp [boxPoint, raise]
  constructor
  · rintro ⟨q, hq, r, hr, h1⟩
    have hr' : |ε * r| ≤ ε := by
      rw [abs_mul, abs_of_pos hε]
      exact mul_le_of_le_one_right hε.le hr
    obtain ⟨h2, h3⟩ := hS.height_mem hq hr'
    have h4 := (rel_iff_of_between hh (by rw [hz]; linarith) (by rw [hz]; linarith)).1
      ((Region.point_eq_point_iff (mem_outside_of_between hh (by rw [hz]; linarith)
        (by rw [hz]; linarith)) hp).1 h1)
    rw [← h4, hbox]
    exact ⟨_, ⟨_, hq, ε * r, hr', rfl⟩, rfl⟩
  · rintro ⟨p, ⟨q, hq, r, hr, h1⟩, rfl⟩
    refine ⟨q, hq, r / ε, ?_, congrArg _ ?_⟩
    · rw [abs_div, abs_of_pos hε]
      exact (div_le_one hε).2 hr
    · rw [mul_div_cancel₀ _ hε.ne', ← h1, hbox]
      congr 1
      ext j
      fin_cases j <;> rfl

/-- The transversals of the strips of the standard form: the segments along the framing vectors of
the tangle `S`, and those across the strands through the 1-handles. -/
def transversals (hh : 2 < h) (x₀ : (standingBase s m t hh).region.Front) (ε : ℝ) (k : ℕ → ℕ)
    (S : FramedTangleB a c) : Set (ℝ → (standingBase s m t hh).region.Front) :=
  {g | (∃ q ∈ S.framing, g = fun r =>
      (standingBase s m t hh).region.point x₀ (boxPoint (q.1 + (ε * r) • q.2))) ∨
    ∃ σ : Strand s m t k, ∃ x ∈ Icc 0 (2 * σ.1.depth), g = fun r => strandStrip hh x₀ ε σ (x, r)}

/-- The strips of the standard form are swept out by bands with their transversals. -/
theorem IsPlaced.exists_transversals (hS : IsPlaced s t m k S) (hε : IsThin ε S)
    (hSh : S.height + 2 = h) (hh : 2 < h) (x₀ : (standingBase s m t hh).region.Front) :
    ∃ (n : ℕ) (b : Fin n → ℝ × ℝ → (standingBase s m t hh).region.Front), IsBandFamily (𝓡 3) b ∧
      (∀ i y, ∃ g ∈ transversals hh x₀ ε k S, ∀ r, |r| ≤ 1 → b i (y, r) = g r) ∧
      ∀ g ∈ transversals hh x₀ ε k S, ∀ r, |r| ≤ 1 → ∃ i y, b i (y, r) = g r := by
  obtain ⟨S', hSS', hs, hv, hb, -⟩ :=
    S.exists_isReparam_hasStraightEnds hS.hasVerticalEnds hS.hasBlackboardEnds
  have hS' := hS.of_isReparam hSS' hv hb
  have hε' := hε.of_isReparam hSS'
  have hSh' : S'.height + 2 = h := by rw [← hSh, hSS'.toTangleB.height_eq]
  obtain ⟨ℓ, A, F, ρ, hA⟩ := exists_isUnitRun S' hs hv hb
  obtain ⟨e, he⟩ := hS'.exists_equiv hSh'
  obtain ⟨n, b, hb, hset, hstrip⟩ := hA.exists_isBandFamily hSh' hh x₀ he hε'
  have hρ : 0 < min ρ (1 / 20) := lt_min hA.pos (by norm_num)
  have hbi : ∀ i y, ∃ p : Piece a c s m t k, ∃ x ∈ Icc 0 (pieceLength ℓ p), ∀ r, |r| ≤ 1 →
      b i (y, r) = pieceStrip hh x₀ ε A F p (x, r) := fun i y => by
    obtain ⟨p, x, hx, v, -, h1⟩ := hstrip i y
    refine ⟨p, x, hx, fun r hr => ?_⟩
    simpa using h1 0 r (by simpa using hρ) hr
  have hpt : ∀ (p : Piece a c s m t k), ∀ x ∈ Icc 0 (pieceLength ℓ p), ∀ r : ℝ, |r| ≤ 1 →
      ∃ i y, b i (y, r) = pieceStrip hh x₀ ε A F p (x, r) := fun p x hx r hr => by
    have hεr : ∀ r : ℝ, |r| ≤ 1 → |ε * r| ≤ ε := fun r hr => by
      rw [abs_mul, abs_of_pos hε.pos]
      exact mul_le_of_le_one_right hε.pos.le hr
    have h1 : pieceStrip hh x₀ ε A F p (x, r) ∈ bandSet b := by
      rw [hset, mem_iUnion]
      exact ⟨p, (x, r), ⟨hx, abs_le.1 hr⟩, rfl⟩
    obtain ⟨i, y, r', h2, h3⟩ := h1
    obtain ⟨q, x', hx', h4⟩ := hbi i y
    obtain ⟨rfl, -⟩ := hA.eq_of_pieceStrip_eq hSh' hh x₀ he hε' hε.pos.ne' hx' hx (hεr r' h2)
      (hεr r hr) ((h4 r' h2).symm.trans h3)
    exact ⟨i, y, h3⟩
  refine ⟨n, b, hb, fun i y => ?_, ?_⟩
  · obtain ⟨u | σ, x, hx, h1⟩ := hbi i y
    · refine ⟨_, Or.inl ⟨(A u x, F u x), ?_, rfl⟩, h1⟩
      rw [hSS'.framing_eq]
      exact hA.mem_framing hx
    · exact ⟨_, Or.inr ⟨σ, x, hx, rfl⟩, h1⟩
  · rintro g (⟨q, hq, rfl⟩ | ⟨σ, x, hx, rfl⟩) r hr
    · rw [hSS'.framing_eq] at hq
      obtain ⟨u, x, hx, rfl⟩ := hA.mem_framing_iff.1 hq
      exact hpt (.inl u) x hx r hr
    · exact hpt (.inr σ) x hx r hr

/-- Bands with the transversals of the standard form sweep out its framed links, also when they are
made thinner. -/
theorem trace_bandSet_thinBand (hε : IsThin ε S) (hSh : S.height + 2 = h) {hh : 2 < h}
    {x₀ : (standingBase s m t hh).region.Front} {n : ℕ}
    {b : Fin n → ℝ × ℝ → (standingBase s m t hh).region.Front}
    (h1 : ∀ i y, ∃ g ∈ transversals hh x₀ ε k S, ∀ r, |r| ≤ 1 → b i (y, r) = g r)
    (h2 : ∀ g ∈ transversals hh x₀ ε k S, ∀ r, |r| ≤ 1 → ∃ i y, b i (y, r) = g r) {w : ℝ}
    (hw : 0 < w) (hw1 : w ≤ 1) : (standingBase s m t hh).region.trace (bandSet (thinBand w b)) =
      ((standingBase s m t hh).region.outside : Set Space) ∩ (lowerLegs s m k (ε * w) ∪
        raise 1 '' ribbon (ε * w) S ∪ upperLegs t h (ε * w)) := by
  have hεw := hε.mono (mul_pos hε.pos hw) (mul_le_of_le_one_right hε.pos.le hw1)
  have hw' : ∀ r : ℝ, |r| ≤ 1 → |w * r| ≤ 1 := fun r hr => by
    rw [abs_mul, abs_of_pos hw]
    exact mul_le_one₀ hw1 (abs_nonneg r) hr
  have key : ∀ p ∈ (standingBase s m t hh).region.outside,
      p ∈ (standingBase s m t hh).region.trace (bandSet (thinBand w b)) ↔
        p ∈ lowerLegs s m k (ε * w) ∪ raise 1 '' ribbon (ε * w) S ∪ upperLegs t h (ε * w) :=
    fun p hp => by
    rw [Region.mem_trace_iff_point (x₀ := x₀) hp, union_right_comm, mem_union _ _ (raise 1 '' _),
      or_comm, ← exists_point_eq_iff_mem_ribbon hSh hh x₀ hεw hp,
      ← mem_iUnion_strandStrip_iff hh hεw.pos x₀ hp, mem_iUnion]
    constructor
    · rintro ⟨i, y, r, hr, e⟩
      obtain ⟨g, hg, h3⟩ := h1 i y
      rw [thinBand_apply, h3 _ (hw' r hr)] at e
      obtain ⟨q, hq, rfl⟩ | ⟨σ, x, hx, rfl⟩ := hg
      · exact Or.inl ⟨q, hq, r, hr, by rwa [mul_assoc]⟩
      · refine Or.inr ⟨σ, (x, r), ⟨hx, abs_le.1 hr⟩, ?_⟩
        rwa [strandStrip, mul_assoc]
    · rintro (⟨q, hq, r, hr, e⟩ | ⟨σ, ⟨x, r⟩, ⟨hx, hr⟩, e⟩)
      · obtain ⟨i, y, h3⟩ := h2 _ (Or.inl ⟨q, hq, rfl⟩) (w * r) (hw' r hr)
        refine ⟨i, y, r, hr, ?_⟩
        rw [thinBand_apply, h3, ← e, mul_assoc]
      · obtain ⟨i, y, h3⟩ := h2 _ (Or.inr ⟨σ, x, hx, rfl⟩) (w * r) (hw' r (abs_le.2 hr))
        refine ⟨i, y, r, abs_le.2 hr, ?_⟩
        rw [thinBand_apply, h3, ← e, strandStrip, strandStrip, mul_assoc]
  exact Set.ext fun p => ⟨fun hp => ⟨hp.1, (key p hp.1).1 hp⟩, fun hp => (key p hp.1).2 hp.2⟩

/-- The framed link of the standard form is swept out by bands that sweep out the framed links of
smaller width when they are made thinner. -/
theorem IsPlaced.exists_isBandFamily (hS : IsPlaced s t m k S) (hδ : IsThin δ S)
    (hh : 2 < S.height + 2) :
    ∃ (n : ℕ) (b : Fin n → ℝ × ℝ → (standingBase s m t hh).region.Front), IsBandFamily (𝓡 3) b ∧
      ∀ w, 0 < w → w ≤ 1 → (standingBase s m t hh).region.trace (bandSet (thinBand w b)) =
        ((standingBase s m t hh).region.outside : Set Space) ∩ (lowerLegs s m k (δ * w) ∪
          raise 1 '' ribbon (δ * w) S ∪ upperLegs t (S.height + 2) (δ * w)) := by
  have hx₀ : boxPoint 0 ∈ (standingBase s m t hh).region.outside :=
    mem_outside_of_between hh (show 3 / 4 < (0 : ℝ) + 1 by norm_num)
      (show (0 : ℝ) + 1 < S.height + 2 - 1 / 4 by linarith)
  obtain ⟨n, b, hb, h1, h2⟩ := hS.exists_transversals hδ rfl hh
    ((standingBase s m t hh).region.toFront ⟨_, hx₀⟩)
  exact ⟨n, b, hb, fun w hw hw1 => trace_bandSet_thinBand hδ rfl h1 h2 hw hw1⟩

/-- **Every framed tangle in place, with a thin ribbon, is the tangle of a relative 2-handlebody in
standard form.** -/
theorem IsPlaced.exists_isBuiltFrom (hS : IsPlaced s t m k S) (hε : IsThin ε S) :
    ∃ W : Handlebody s t, W.IsBuiltFrom m k S ∧ W.trace = (W.region.outside : Set Space) ∩
      (lowerLegs s m k ε ∪ raise 1 '' ribbon ε S ∪ upperLegs t W.height ε) := by
  have hh : 2 < S.height + 2 := by linarith [S.height_pos]
  obtain ⟨n, b, hb, hw⟩ := hS.exists_isBandFamily hε hh
  have h1 := hw 1 one_pos le_rfl
  rw [thinBand_one, mul_one] at h1
  exact ⟨⟨standingBase s m t hh, ⟨bandSet b, n, b, hb, rfl⟩⟩, ⟨hS, rfl, rfl, ε, hε, h1⟩, h1⟩

end FurtherNotions.RelativeHandlebody

end
