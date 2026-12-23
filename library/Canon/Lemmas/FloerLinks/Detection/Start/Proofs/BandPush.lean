/-
Lemmas only: high up, the region left out by a thin cut is pushed onto either side of it.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.CutEuler.SheetPart
import Mathlib.Topology.Homotopy.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Pushing along the band of a sheet

Above a small height the region left out by a thin cut meets each line of the band of the sheet in
an interval round the sheet, as the cut meets it once on either side.  So along the lines it is
pushed onto the cut on a chosen side of the sheet: seen from the positive side of the sheet this
is the negative part of the cut, seen from the negative side the positive part.

## Main results

* `FloerLinks.Detection.exists_bandPush`
-/

noncomputable section

open Set Function Filter Topology Canon.Sutured Canon.Sutured.Piece
open scoped Manifold ContDiff unitInterval

namespace FloerLinks.Detection

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {P : Piece N} {φ : N → ℂ} {C : CutCollar P φ} {B : C.Bounds} {c ε : ℝ}

/-- A sign change of the height of the cut along a line of the band has a zero between. -/
theorem exists_zero_between (hφ : P.IsSheet φ) (l : {l // l ∈ P.sheet φ ∧ 0 < P.height l})
    {a b : Ioo (-1 : ℝ) 1} (hab : a ≤ b)
    (h : (0 : ℝ) ∈ uIcc (P.cutHeight φ ε (C.sheetBand (l, a)))
      (P.cutHeight φ ε (C.sheetBand (l, b)))) :
    ∃ ρ : Ioo (-1 : ℝ) 1, a ≤ ρ ∧ ρ ≤ b ∧ P.cutHeight φ ε (C.sheetBand (l, ρ)) = 0 := by
  let ι : ℝ → Ioo (-1 : ℝ) 1 := fun u => ⟨(projIcc a.1 b.1 hab u).1,
    a.2.1.trans_le (projIcc a.1 b.1 hab u).2.1, (projIcc a.1 b.1 hab u).2.2.trans_lt b.2.2⟩
  have hι : Continuous ι := (continuous_subtype_val.comp continuous_projIcc).subtype_mk _
  have hc : Continuous fun u => P.cutHeight φ ε (C.sheetBand (l, ι u)) :=
    (P.continuous_cutHeight hφ.contMDiff.continuous ε).comp
      (C.isOpenEmbedding_sheetBand.continuous.comp (continuous_const.prodMk hι))
  have ha : ι a.1 = a := Subtype.ext <| by simp [ι]
  have hb : ι b.1 = b := Subtype.ext <| by simp [ι]
  obtain ⟨u, -, hu⟩ := intermediate_value_uIcc (f := fun u => P.cutHeight φ ε
      (C.sheetBand (l, ι u)))
    (a := a.1) (b := b.1) hc.continuousOn (show (0 : ℝ) ∈ uIcc _ _ by rw [ha, hb]; exact h)
  exact ⟨ι u, (projIcc a.1 b.1 hab u).2.1, (projIcc a.1 b.1 hab u).2.2, hu⟩

/-- On a line of the band the points left out by a thin cut fill intervals round the sheet. -/
theorem cutHeight_sheetBand_nonpos (hB : B.IsThin c ε) (hφ : P.IsSheet φ)
    {l : {l // l ∈ P.sheet φ ∧ 0 < P.height l}} (hl : c / 2 ≤ P.height l.1)
    {s ρ : Ioo (-1 : ℝ) 1} (hs : P.cutHeight φ ε (C.sheetBand (l, s)) ≤ 0)
    (hρ : (0 ≤ ρ.1 ∧ ρ.1 ≤ s.1) ∨ (s.1 ≤ ρ.1 ∧ ρ.1 ≤ 0)) :
    P.cutHeight φ ε (C.sheetBand (l, ρ)) ≤ 0 := by
  set z : Ioo (-1 : ℝ) 1 := ⟨0, by norm_num⟩
  have hz : P.cutHeight φ ε (C.sheetBand (l, z)) < 0 := by
    rw [C.sheetBand_zero, cutHeight, cutGauge, l.2.1.2, sub_self, map_zero, zero_mul, zero_sub]
    exact neg_lt_zero.2 hB.width_pos
  by_contra! hpos
  have h1 : (0 : ℝ) ∈ uIcc (P.cutHeight φ ε (C.sheetBand (l, z)))
      (P.cutHeight φ ε (C.sheetBand (l, ρ))) := mem_uIcc.2 (Or.inl ⟨hz.le, hpos.le⟩)
  have h2 : (0 : ℝ) ∈ uIcc (P.cutHeight φ ε (C.sheetBand (l, s)))
      (P.cutHeight φ ε (C.sheetBand (l, ρ))) := mem_uIcc.2 (Or.inl ⟨hs, hpos.le⟩)
  -- two different zeros on one side
  have key : ∀ (e : Bool) (p q : Ioo (-1 : ℝ) 1), 0 < (bif e then 1 else -1) * p.1 →
      0 < (bif e then 1 else -1) * q.1 → P.cutHeight φ ε (C.sheetBand (l, p)) = 0 →
      P.cutHeight φ ε (C.sheetBand (l, q)) = 0 → p = q := fun e p q hp hq hp0 hq0 =>
    (hB.existsUnique_sheetBand hφ e hl).unique ⟨hp, hp0⟩ ⟨hq, hq0⟩
  rcases hρ with ⟨h0, hsρ⟩ | ⟨hsρ, h0⟩
  · obtain ⟨p, hzp, hpρ, hp⟩ := exists_zero_between hφ l (a := z) (b := ρ) (show z ≤ ρ from h0) h1
    obtain ⟨q, hρq, -, hq⟩ := exists_zero_between hφ l (a := ρ) (b := s) (show ρ ≤ s from hsρ)
      (by rw [uIcc_comm]; exact h2)
    have hp0 : (0 : ℝ) < p.1 := lt_of_le_of_ne hzp fun e => by
      rw [show p = z from Subtype.ext e.symm] at hp
      exact hz.ne hp
    have hpρ' : p.1 < ρ.1 := lt_of_le_of_ne hpρ fun e => by
      rw [show p = ρ from Subtype.ext e] at hp
      exact hpos.ne' hp
    have hρq' : ρ.1 ≤ q.1 := hρq
    have := congrArg Subtype.val
      (key true p q (by simpa using hp0) (by simp only [cond_true]; linarith) hp hq)
    linarith
  · obtain ⟨p, hρp, hpz, hp⟩ := exists_zero_between hφ l (a := ρ) (b := z) (show ρ ≤ z from h0)
      (by rw [uIcc_comm]; exact h1)
    obtain ⟨q, -, hqρ, hq⟩ := exists_zero_between hφ l (a := s) (b := ρ) (show s ≤ ρ from hsρ) h2
    have hp0 : p.1 < (0 : ℝ) := lt_of_le_of_ne hpz fun e => by
      rw [show p = z from Subtype.ext e] at hp
      exact hz.ne hp
    have hpρ' : ρ.1 < p.1 := lt_of_le_of_ne hρp fun e => by
      rw [show p = ρ from Subtype.ext e.symm] at hp
      exact hpos.ne' hp
    have hqρ' : q.1 ≤ ρ.1 := hqρ
    have := congrArg Subtype.val (key false p q (by simp only [cond_false]; linarith)
      (by simp only [cond_false]; linarith) hp hq)
    linarith

/-- **The region left out by a thin cut retracts, above a small height, to a part of the cut
there**, the part on a chosen side of the sheet, by a map homotopic in it to the identity, and each
point of that part is the image of the foot on the sheet of a line of the band through it. -/
theorem exists_bandPush [T2Space N] (hB : B.IsThin c ε) (hφ : P.IsSheet φ) (e : Bool)
    {p : N → Prop} (hp : ∀ z, P.cutHeight φ ε z = 0 → c ≤ P.height z →
      (p z ↔ 0 ≤ (bif e then 1 else -1) * (φ z).im)) :
    ∃ (g : C({x | P.cutHeight φ ε x ≤ 0 ∧ c ≤ P.height x},
        {x | P.cutHeight φ ε x = 0 ∧ c ≤ P.height x ∧ p x}))
      (i : C({x | P.cutHeight φ ε x = 0 ∧ c ≤ P.height x ∧ p x},
        {x | P.cutHeight φ ε x ≤ 0 ∧ c ≤ P.height x})),
      (∀ y, (i y).1 = y.1) ∧ (∀ y, g (i y) = y) ∧ (ContinuousMap.id _).Homotopic (i.comp g) ∧
        ∀ y, ∃ (l : {l // l ∈ P.sheet φ ∧ 0 < P.height l}) (s : Ioo (-1 : ℝ) 1)
          (hl : P.cutHeight φ ε l.1 ≤ 0 ∧ c ≤ P.height l.1),
          C.sheetBand (l, s) = y.1 ∧ g ⟨l.1, hl⟩ = y := by
  classical
  have hc := hB.height_pos
  have hd := hB.height_lt_depth
  have hε := hB.width_pos
  set W := {x | P.cutHeight φ ε x ≤ 0 ∧ c ≤ P.height x}
  have hW : ∀ x : W, ∃ p, C.sheetBand p = x.1 := fun ⟨x, hx, hh⟩ => by
    have hpos : 0 < P.height x := hc.trans_le hh
    have hn := hφ.norm_eq_one x hpos.le
    have hle : cutGauge φ x ≤ ε / c := by
      rw [le_div_iff₀ hc]
      have : cutGauge φ x * P.height x ≤ ε := sub_nonpos.1 hx
      nlinarith [mul_le_mul_of_nonneg_left hh (Complex.normSq_nonneg (φ x - 1))]
    have hw : ε / c < C.width ^ 2 := by
      rw [div_lt_iff₀ hc]
      nlinarith [hB.width_height, mul_pos hc (pow_pos C.width_pos 2)]
    have hw1 : C.width ^ 2 < 1 := pow_lt_one₀ C.width_pos.le C.width_lt_one two_ne_zero
    refine C.mem_range_sheetBand x hpos ?_ ?_
    · refine lt_of_pow_lt_pow_left₀ 2 C.width_pos.le ?_
      rw [sq_abs]
      exact lt_of_le_of_lt ((sq_im_le_normSq_sub_one _).trans hle) hw
    · by_contra hre
      have h2 := normSq_sub_one_eq hn
      rw [cutGauge] at hle
      linarith
  choose q hq using hW
  have hqc : Continuous q :=
    C.isOpenEmbedding_sheetBand.isEmbedding.continuous_iff.2
      (continuous_subtype_val.congr fun x => (hq x).symm)
  have hql : ∀ x : W, c ≤ P.height (q x).1.1 := fun x =>
    ((CutCollar.Bounds.IsThin.le_height_sheetBand_iff (C := C) hd (q x).1 (q x).2).1).1
      (by rw [show C.sheetBand ((q x).1, (q x).2) = x.1 from hq x]; exact x.2.2)
  obtain ⟨G, hG⟩ := hB.exists_sheetGraph hφ e (a := c) (by linarith) hd
  -- the point of the cut over the foot of a point
  let top : W → W := fun x =>
    ⟨(G.symm ⟨(q x).1.1, (q x).1.2.1, hql x⟩).1,
      (G.symm _).2.1.le, (G.symm _).2.2.1⟩
  have htopc : Continuous top := by fun_prop
  have htop : ∀ x, (q (top x)).1 = (q x).1 := fun x => by
    obtain ⟨r, hr, hrl⟩ := hG (G.symm ⟨(q x).1.1, (q x).1.2.1, hql x⟩)
    rw [show q (top x) = r from C.isOpenEmbedding_sheetBand.injective ((hq _).trans hr.symm)]
    refine Subtype.ext ?_
    rw [hrl, G.apply_symm_apply]
  let g : C(W, {x | P.cutHeight φ ε x = 0 ∧ c ≤ P.height x ∧ p x}) :=
    ⟨fun x => ⟨(top x).1, (G.symm _).2.1, (G.symm _).2.2.1,
      (hp _ (G.symm _).2.1 (G.symm _).2.2.1).2
        (G.symm ⟨(q x).1.1, (q x).1.2.1, hql x⟩).2.2.2⟩,
      (continuous_subtype_val.comp htopc).subtype_mk _⟩
  let i : C({x | P.cutHeight φ ε x = 0 ∧ c ≤ P.height x ∧ p x}, W) :=
    ⟨fun y => ⟨y.1, y.2.1.le, y.2.2.1⟩, continuous_subtype_val.subtype_mk _⟩
  have hgi : ∀ y, g (i y) = y := fun y => Subtype.ext <| by
    show (top (i y)).1 = y.1
    have hy := (hp _ y.2.1 y.2.2.1).1 y.2.2.2
    obtain ⟨r, hr, hrl⟩ := hG ⟨y.1, y.2.1, y.2.2.1, hy⟩
    have hfoot : (⟨(q (i y)).1.1, (q (i y)).1.2.1, hql (i y)⟩ :
        {z // z ∈ P.sheet φ ∧ c ≤ P.height z}) = G ⟨y.1, y.2.1, y.2.2.1, hy⟩ := Subtype.ext <| by
      show ((q (i y)).1.1 : N) = _
      rw [show q (i y) = r from C.isOpenEmbedding_sheetBand.injective ((hq _).trans hr.symm)]
      exact hrl
    show (G.symm _).1 = y.1
    rw [hfoot, G.symm_apply_apply]
  have hmem : ∀ (t : I) (x : W),
      (1 - (t : ℝ)) * (q x).2.1 + t * (q (top x)).2.1 ∈ Ioo (-1 : ℝ) 1 := fun t x =>
    (convex_Ioo (-1 : ℝ) 1) (q x).2.2 (q (top x)).2.2 (by linarith [t.2.2]) t.2.1 (by ring)
  let S : I × W → Ioo (-1 : ℝ) 1 := fun p => ⟨_, hmem p.1 p.2⟩
  have hSc : Continuous S := by fun_prop
  have hstay : ∀ p : I × W, C.sheetBand ((q p.2).1, S p) ∈ W := fun ⟨t, x⟩ => by
    have hl : c / 2 ≤ P.height (q x).1.1 := by linarith [hql x]
    have hs : P.cutHeight φ ε (C.sheetBand ((q x).1, (q x).2)) ≤ 0 := by
      rw [show C.sheetBand ((q x).1, (q x).2) = x.1 from hq x]; exact x.2.1
    have ht : P.cutHeight φ ε (C.sheetBand ((q x).1, (q (top x)).2)) ≤ 0 := by
      rw [← htop x, show C.sheetBand ((q (top x)).1, (q (top x)).2) = (top x).1 from hq _]
      exact (top x).2.1
    refine ⟨?_, ((CutCollar.Bounds.IsThin.le_height_sheetBand_iff (C := C) hd (q x).1 _).1).2
      (hql x)⟩
    rcases le_total 0 (S (t, x)).1 with h | h
    · rcases le_total (q x).2.1 (q (top x)).2.1 with h' | h'
      · exact cutHeight_sheetBand_nonpos hB hφ hl ht
          (Or.inl ⟨h, show _ + _ ≤ _ by nlinarith [t.2.1, t.2.2]⟩)
      · exact cutHeight_sheetBand_nonpos hB hφ hl hs
          (Or.inl ⟨h, show _ + _ ≤ _ by nlinarith [t.2.1, t.2.2]⟩)
    · rcases le_total (q x).2.1 (q (top x)).2.1 with h' | h'
      · exact cutHeight_sheetBand_nonpos hB hφ hl hs
          (Or.inr ⟨show _ ≤ _ + _ by nlinarith [t.2.1, t.2.2], h⟩)
      · exact cutHeight_sheetBand_nonpos hB hφ hl ht
          (Or.inr ⟨show _ ≤ _ + _ by nlinarith [t.2.1, t.2.2], h⟩)
  refine ⟨g, i, fun y => rfl, hgi, ⟨?_⟩, fun y => ?_⟩
  swap
  · have hfoot : P.cutHeight φ ε (q (i y)).1.1 ≤ 0 ∧ c ≤ P.height (q (i y)).1.1 := by
      refine ⟨?_, hql (i y)⟩
      rw [cutHeight, cutGauge, (q (i y)).1.2.1.2, sub_self, map_zero, zero_mul, zero_sub]
      exact neg_nonpos.2 hε.le
    refine ⟨(q (i y)).1, (q (i y)).2, hfoot, by rw [Prod.mk.eta]; exact hq (i y),
      (Subtype.ext ?_).trans (hgi y)⟩
    have h0 : C.sheetBand ((q (i y)).1, ⟨0, by norm_num⟩) = (q (i y)).1.1 := C.sheetBand_zero _
    have he' : q ⟨(q (i y)).1.1, hfoot⟩ = ((q (i y)).1, ⟨0, by norm_num⟩) :=
      C.isOpenEmbedding_sheetBand.injective ((hq ⟨(q (i y)).1.1, hfoot⟩).trans h0.symm)
    refine congrArg (fun d => (G.symm d).1) (Subtype.ext ?_)
    show ((q ⟨(q (i y)).1.1, hfoot⟩).1.1 : N) = (q (i y)).1.1
    rw [he']
  exact
    { toFun := fun p => ⟨C.sheetBand ((q p.2).1, S p), hstay p⟩
      continuous_toFun := (C.isOpenEmbedding_sheetBand.continuous.comp
        ((hqc.comp continuous_snd).fst.prodMk hSc)).subtype_mk _
      map_zero_left := fun x => Subtype.ext <| by
        show C.sheetBand ((q x).1, S (0, x)) = x.1
        rw [show S (0, x) = (q x).2 from Subtype.ext (by simp [S]), Prod.mk.eta, hq]
      map_one_left := fun x => Subtype.ext <| by
        show C.sheetBand ((q x).1, S (1, x)) = (top x).1
        rw [show S (1, x) = (q (top x)).2 from Subtype.ext (by simp [S]), ← htop x, Prod.mk.eta,
          hq] }

end FloerLinks.Detection

end
