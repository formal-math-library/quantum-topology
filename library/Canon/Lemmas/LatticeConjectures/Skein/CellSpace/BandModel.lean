import Canon.Lemmas.LatticeConjectures.Skein.CellSpace.ConnectedLinks
import Canon.Lemmas.LatticeConjectures.Skein.CellSpace.Coordinates
import Canon.Lemmas.LatticeConjectures.Skein.CellSpace.MouthDisc
import Canon.Lemmas.LatticeConjectures.Skein.Model.BodyFamily

/-!
# The middle of an edge in the cellulated space

Near the middle of an edge the coordinates of its band are laid on the edge cell by formulas that
depend on the curves and on the tail of the edge only, not on the drawing or on its offsets.

## Main definitions

* `LatticeConjectures.Skein.innerLevel`: the level of the coordinates of two-cell and three-cell
  at which the thickened graph ends.
* `LatticeConjectures.Skein.middleBox`: the middle of a band.
* `LatticeConjectures.PlaquetteCurves.middlePoint`: the band coordinates of points of an edge
  cell near its middle.
* `LatticeConjectures.PlaquetteCurves.bandModel`: the inverse of these coordinates.

## Main results

* `LatticeConjectures.PlaquetteCurves.middlePoint_inj`: the coordinates tell points apart.
* `LatticeConjectures.PlaquetteCurves.exists_middlePoint_eq`: they fill the middle of the band.
* `LatticeConjectures.PlaquetteCurves.bandModel_middlePoint`: the inverse undoes them.
-/

open CombinatorialMapB Set

noncomputable section

namespace LatticeConjectures

namespace Skein

/-- The thickened graph ends where the coordinates of two-cell and three-cell add up to this. -/
def innerLevel : ℝ :=
  2 / 5

/-- The middle of a band. -/
def middleBox : Set (ℝ × ℝ × ℝ) :=
  Ioo (3 / 8) (5 / 8) ×ˢ Ioo (-(1 / 8)) (1 / 8) ×ˢ
    Ioo (bodyHeight (5 / 8) (-(1 / 2))) (bodyHeight (5 / 8) (1 / 2))

/-- The middle of a band is open. -/
theorem isOpen_middleBox : IsOpen middleBox :=
  isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_Ioo)

/-- The middle of a band holds its centre. -/
theorem centre_mem_middleBox : ((1 / 2, 0, 0) : ℝ × ℝ × ℝ) ∈ middleBox := by
  have h0 : bodyHeight (5 / 8) 0 = 0 := by
    simp [bodyHeight, roll, turning_zero, squash_zero]
  have hm := strictMonoOn_bodyHeight (h := 5 / 8) ⟨by norm_num, by norm_num⟩
  refine ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ?_, ?_⟩
  · exact h0 ▸ hm ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num)
  · exact h0 ▸ hm ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num)

/-- The band coordinates at the lowest level keep the coordinate across. -/
theorem bandPoint_low (q : ℝ × ℝ × ℝ) :
    bandPoint (5 / 8) q = ((bandPoint (5 / 8) q).1, q.2.1, bodyHeight (5 / 8) q.2.2) := by
  simp [bandPoint, bodyMargin]

end Skein

namespace PlaquetteCurves

open LatticeConjectures.Skein

universe u

variable {D : Type u} {V E F : Type*} [Finite D] [DecidableEq D] {Γ : CombinatorialMapB D V E F}
  {P : Type*} (L : PlaquetteCurves Γ P)

/-- A point near the middle of the cell of the edge `e`: a flag at the edge with coordinates of
the two-cell and the three-cell up to half the inner level and that of the vertex at most that of
the edge. -/
def IsEdgeMiddle (e : E) (a : L.Flag × stdSimplex ℝ (Fin 4)) : Prop :=
  Γ.edge a.1.1.1.1 = e ∧ a.2.1 0 ≤ a.2.1 1 ∧ a.2.1 2 + a.2.1 3 ≤ innerLevel / 2

/-- The band coordinates of a point near the middle of an edge cell, for the tails `tail`. The
offset of the arcs does not matter there. -/
def middlePoint (tail : E → D) (δ : ℝ) (a : L.Flag × stdSimplex ℝ (Fin 4)) : ℝ × ℝ × ℝ :=
  bandPoint (5 / 8) (L.edgeCellPoint tail δ a.1 (a.2.1 0 / (a.2.1 0 + a.2.1 1))
    (a.2.1 2 / innerLevel, a.2.1 3 / innerLevel))

/-- Some offset suits all edges. -/
theorem exists_offset :
    ∃ δ : ℝ, ∀ d top, 0 < L.mid (Γ.edge d) top → IsRimOffset δ (L.mid (Γ.edge d) top) := by
  obtain ⟨N, hN⟩ :=
    (Set.finite_range fun a : D × Bool => L.mid (Γ.edge a.1) a.2).bddAbove
  refine ⟨1 / (4 * ((N : ℝ) + 1)), fun d top _ => ⟨by positivity, ?_, fun _ => ?_⟩⟩
  · rw [div_lt_one (by positivity)]
    linarith [N.cast_nonneg (α := ℝ)]
  · have h : (L.mid (Γ.edge d) top : ℝ) ≤ N := by exact_mod_cast hN (mem_range_self (d, top))
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith [N.cast_nonneg (α := ℝ)]

variable {L} {e : E} {tail : E → D}

/-- Near the middle of an edge cell its scaled coordinates are small. -/
theorem middleCoord_mem {a : L.Flag × stdSimplex ℝ (Fin 4)} (ha : L.IsEdgeMiddle e a) :
    0 ≤ a.2.1 2 / innerLevel ∧ 0 ≤ a.2.1 3 / innerLevel ∧
      a.2.1 2 / innerLevel + a.2.1 3 / innerLevel ≤ 1 / 2 ∧ 0 < a.2.1 0 + a.2.1 1 ∧
      a.2.1 0 / (a.2.1 0 + a.2.1 1) ∈ Icc (0 : ℝ) (1 / 2) := by
  obtain ⟨-, h01, hs⟩ := ha
  have hsum : a.2.1 0 + a.2.1 1 + a.2.1 2 + a.2.1 3 = 1 := by
    rw [← Fin.sum_univ_four]; exact a.2.2.2
  have h : ∀ i, 0 ≤ a.2.1 i := a.2.2.1
  simp only [innerLevel] at hs ⊢
  have hp : 0 < a.2.1 0 + a.2.1 1 := by linarith
  refine ⟨by linarith [h 2], by linarith [h 3], by linarith, hp, div_nonneg (h 0) hp.le, ?_⟩
  rw [div_le_iff₀ hp]
  linarith

/-- Near the middle the band coordinates do not depend on the offset. -/
theorem middlePoint_offset {a : L.Flag × stdSimplex ℝ (Fin 4)} (ha : L.IsEdgeMiddle e a)
    (δ δ' : ℝ) : L.middlePoint tail δ a = L.middlePoint tail δ' a := by
  obtain ⟨-, -, hs, -⟩ := middleCoord_mem ha
  have h : L.mixedOffset δ (a.2.1 2 / innerLevel + a.2.1 3 / innerLevel) a.1.1.1.1 =
      L.mixedOffset δ' (a.2.1 2 / innerLevel + a.2.1 3 / innerLevel) a.1.1.1.1 :=
    funext fun top => by rw [mixedOffset_of_le hs, mixedOffset_of_le hs]
  simp only [middlePoint, edgeCellPoint, mouthPoint, h]

/-- The coordinates before the band coordinates lie in the box of the band. -/
theorem edgeCellPoint_mem_bandBox {δ : ℝ}
    (hδ : ∀ d top, 0 < L.mid (Γ.edge d) top → IsRimOffset δ (L.mid (Γ.edge d) top))
    {a : L.Flag × stdSimplex ℝ (Fin 4)} (ha : L.IsEdgeMiddle e a) (tail : E → D) :
    L.edgeCellPoint tail δ a.1 (a.2.1 0 / (a.2.1 0 + a.2.1 1))
      (a.2.1 2 / innerLevel, a.2.1 3 / innerLevel) ∈ bandBox := by
  obtain ⟨h2, h3, hs, -, hl⟩ := middleCoord_mem ha
  obtain ⟨hl₀, hl₁⟩ := hl
  have hg := gauge_mouthPoint hδ a.1 (p := (a.2.1 2 / innerLevel, a.2.1 3 / innerLevel)) h2 h3
  simp only at hg
  generalize hm : L.mouthPoint δ a.1 (a.2.1 2 / innerLevel, a.2.1 3 / innerLevel) = m at hg
  obtain ⟨b₁, b₂⟩ := max_le_iff.1 (hg.le.trans hs)
  have hX := abs_le.1 (show |m.1| ≤ 7 / 64 by linarith only [b₁])
  have hZ := abs_le.1 (show |m.2| ≤ 1 by linarith only [b₂])
  simp only [edgeCellPoint, hm]
  split_ifs <;>
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- The band coordinates tell points of an edge cell apart near its middle. -/
theorem middlePoint_inj (htail : ∀ e, Γ.edge (tail e) = e) {δ : ℝ}
    {a b : L.Flag × stdSimplex ℝ (Fin 4)} (ha : L.IsEdgeMiddle e a) (hb : L.IsEdgeMiddle e b)
    (h : L.middlePoint tail δ a = L.middlePoint tail δ b) :
    L.toCellulatedSpace a.1 a.2 = L.toCellulatedSpace b.1 b.2 := by
  obtain ⟨δ', hδ'⟩ := L.exists_offset
  rw [middlePoint_offset ha δ δ', middlePoint_offset hb δ δ'] at h
  have h' := injOn_bandPoint (h := 5 / 8) ⟨le_rfl, by norm_num⟩
    (edgeCellPoint_mem_bandBox hδ' ha tail) (edgeCellPoint_mem_bandBox hδ' hb tail) h
  clear h
  obtain ⟨f, t⟩ := a
  obtain ⟨g, s⟩ := b
  obtain ⟨ht2, ht3, hts, htp, htl⟩ := middleCoord_mem ha
  obtain ⟨hs2, hs3, hss, hsp, hsl⟩ := middleCoord_mem hb
  dsimp only at h' ht2 ht3 hts htp htl hs2 hs3 hss hsp hsl ⊢
  have hsum : ∀ r : stdSimplex ℝ (Fin 4), r.1 0 + r.1 1 + r.1 2 + r.1 3 = 1 := fun r => by
    rw [← Fin.sum_univ_four]; exact r.2.2
  -- the case of flags at one dart
  have key : ∀ g : L.Flag, g.1.1.1 = f.1.1.1 →
      L.edgeCellPoint tail δ' f (t.1 0 / (t.1 0 + t.1 1)) (t.1 2 / innerLevel, t.1 3 / innerLevel) =
        L.edgeCellPoint tail δ' g (s.1 0 / (s.1 0 + s.1 1))
          (s.1 2 / innerLevel, s.1 3 / innerLevel) →
      L.toCellulatedSpace f t = L.toCellulatedSpace g s := by
    intro g hd he
    have hlm : t.1 0 / (t.1 0 + t.1 1) = s.1 0 / (s.1 0 + s.1 1) ∧
        L.mouthPoint δ' f (t.1 2 / innerLevel, t.1 3 / innerLevel) =
          L.mouthPoint δ' g (s.1 2 / innerLevel, s.1 3 / innerLevel) := by
      simp only [edgeCellPoint, hd] at he
      split_ifs at he <;> simp only [Prod.mk.injEq] at he <;>
        exact ⟨by linarith [he.1], Prod.ext (by linarith [he.2.1]) he.2.2⟩
    obtain ⟨hp, hflags⟩ := (mouthPoint_eq_iff hδ' hd ht2 ht3 hs2 hs3).1 hlm.2
    have hi : innerLevel ≠ 0 := by norm_num [innerLevel]
    simp only [Prod.mk.injEq, div_left_inj' hi] at hp
    have e23 : t.1 0 + t.1 1 = s.1 0 + s.1 1 := by linarith [hsum t, hsum s, hp.1, hp.2]
    have e0 : t.1 0 = s.1 0 := by
      have := hlm.1
      rwa [e23, div_left_inj' hsp.ne'] at this
    have ets : t = s := Subtype.ext (funext fun i => by
      fin_cases i
      exacts [e0, (show t.1 1 = s.1 1 by linarith), hp.1, hp.2])
    subst ets
    refine (L.toCellulatedSpace_eq_iff f g t t).2 ⟨rfl, ?_⟩
    rcases hflags with rfl | ⟨h0, rfl⟩ | ⟨h0, rfl⟩ | h0
    · exact Setoid.refl' _ _
    · exact SimplexGluing.changeSetoid_change L.change (i := 3)
        (show t.1 3 = 0 by simpa [hi] using h0) f
    · exact SimplexGluing.changeSetoid_change L.change (i := 2)
        (show t.1 2 = 0 by simpa [hi] using h0) f
    · have := Fintype.ofFinite D
      refine SimplexGluing.changeSetoid_mono _ ?_ (L.changeSetoid_of_dart_eq f g hd.symm)
      have h2 : t.1 2 = 0 := by simpa [hi] using congrArg Prod.fst h0
      have h3 : t.1 3 = 0 := by simpa [hi] using congrArg Prod.snd h0
      rintro i (rfl | rfl)
      exacts [h2, h3]
  by_cases hd : g.1.1.1 = f.1.1.1
  · exact key g hd h'
  have hflip : g.1.1.1 = Γ.flip f.1.1.1 :=
    ((Γ.edge_eq_iff f.1.1.1 g.1.1.1).1 (ha.1.trans hb.1.symm)).resolve_left hd
  have hs0 : s.1 0 / (s.1 0 + s.1 1) = 0 := by
    have h1 := congrArg Prod.fst h'
    have he : Γ.edge g.1.1.1 = Γ.edge f.1.1.1 := hb.1.trans ha.1.symm
    simp only [edgeCellPoint, he] at h1
    rcases (Γ.edge_eq_iff f.1.1.1 (tail (Γ.edge f.1.1.1))).1 (htail _).symm with e₁ | e₁ <;>
      simp only [e₁, hflip, if_true, Γ.flip_ne, (Γ.flip_ne f.1.1.1).symm, if_false] at h1 <;>
      linarith [htl.1, hsl.1]
  have hs00 : s.1 0 = 0 := by simpa [hsp.ne'] using hs0
  rw [hs0, ← L.edgeCellPoint_otherEnd tail htail, ← hs0] at h'
  exact (key _ (by rw [dart_otherEnd, hflip, Γ.flip_flip]) h').trans
    ((L.toCellulatedSpace_eq_iff _ _ _ _).2 ⟨rfl, Setoid.symm' _
      (SimplexGluing.changeSetoid_change L.change (i := 0) hs00 g)⟩)

/-- The band coordinates fill the middle of the band. -/
theorem exists_middlePoint_eq (hmid : ∀ e, ∃ top, L.mid e top ≠ 0)
    (htail : ∀ e, Γ.edge (tail e) = e) (δ : ℝ) (e : E) {q : ℝ × ℝ × ℝ} (hq : q ∈ middleBox) :
    ∃ a, L.IsEdgeMiddle e a ∧ L.middlePoint tail δ a = q := by
  obtain ⟨δ', hδ'⟩ := L.exists_offset
  obtain ⟨t, u, z⟩ := q
  obtain ⟨⟨ht, ht'⟩, ⟨hu, hu'⟩, hz⟩ := hq
  have hc : ContinuousOn (bodyHeight (5 / 8)) (Icc (-(1 / 2)) (1 / 2)) :=
    ContinuousOn.comp (g := fun q : ℝ × ℝ => bodyHeight q.1 q.2) (f := fun ζ => (5 / 8, ζ))
      (t := Ioo 0 1 ×ˢ univ) continuousOn_bodyHeight
      (continuous_const.prodMk continuous_id).continuousOn
      fun ζ _ => ⟨⟨by norm_num, by norm_num⟩, mem_univ _⟩
  obtain ⟨ζ, ⟨hζ, hζ'⟩, rfl⟩ := intermediate_value_Ioo (by norm_num) hc hz
  obtain ⟨-, hr⟩ := bodyRise_mem (h := 5 / 8) ⟨by norm_num, by norm_num⟩
    (show ζ ∈ Icc (-1 : ℝ) 1 from ⟨by linarith, by linarith⟩)
  set c : ℝ := (bodyRise (5 / 8) ζ - 1) / 4 with hcdef
  have hc4 : c < 1 / 4 := by simp only [c]; linarith
  set τ : ℝ := (t - c) / (1 - 2 * c) with hτdef
  have hτ : (1 - τ) * c + τ * (1 - c) = t := by
    rw [hτdef]
    linear_combination div_mul_cancel₀ (t - c) (show (1 : ℝ) - 2 * c ≠ 0 by linarith)
  have hτm : |τ - 1 / 2| ≤ 1 / 2 := by
    rw [hτdef, abs_le]
    constructor
    · rw [le_sub_iff_add_le, le_div_iff₀ (by linarith)]; nlinarith
    · rw [sub_le_iff_le_add, div_le_iff₀ (by linarith)]; nlinarith
  have hne : ∀ d, ∃ top, 0 < L.mid (Γ.edge d) top := fun d =>
    (hmid (Γ.edge d)).imp fun _ => Nat.pos_of_ne_zero
  have main : ∀ (d : D) (X lam : ℝ), Γ.edge d = e → |X| ≤ 1 / 32 → lam ∈ Icc (0 : ℝ) (1 / 2) →
      (∀ f : L.Flag, f.1.1.1 = d → ∀ p, L.mouthPoint δ' f p = (X, ζ) →
        L.edgeCellPoint tail δ' f lam p = (τ, u, ζ)) →
      ∃ a, L.IsEdgeMiddle e a ∧
        L.middlePoint tail δ a = (t, u, bodyHeight (5 / 8) ζ) := by
    intro d X lam hd hX hlam hval
    have hX' := abs_le.1 hX
    obtain ⟨f, p, hf, hp1, hp2, hp, hm⟩ := L.exists_mouthPoint_eq δ' (hne d)
      (X := X) (Z := ζ) (by linarith) (abs_le.2 ⟨by linarith, by linarith⟩)
    have hps : p.1 + p.2 ≤ 1 / 2 := by
      rw [← gauge_mouthPoint hδ' f hp1 hp2, hm]
      exact max_le (by linarith) (abs_le.2 ⟨by linarith, by linarith⟩)
    set σ : ℝ := innerLevel * (p.1 + p.2) with hσdef
    have hσ₀ : 0 ≤ σ := mul_nonneg (by norm_num [innerLevel]) (add_nonneg hp1 hp2)
    have hσ₁ : σ ≤ 1 / 5 := by simp only [σ, innerLevel]; linarith
    let r : stdSimplex ℝ (Fin 4) :=
      ⟨![lam * (1 - σ), (1 - lam) * (1 - σ), innerLevel * p.1, innerLevel * p.2], fun i => by
        fin_cases i
        exacts [mul_nonneg hlam.1 (by linarith), mul_nonneg (by linarith [hlam.2]) (by linarith),
          mul_nonneg (by norm_num [innerLevel]) hp1, mul_nonneg (by norm_num [innerLevel]) hp2],
        by simp [Fin.sum_univ_four, σ]; ring⟩
    have hmem : L.IsEdgeMiddle e (f, r) := by
      refine ⟨hf ▸ hd, ?_, ?_⟩
      · change lam * (1 - σ) ≤ (1 - lam) * (1 - σ)
        nlinarith [hlam.2]
      · change innerLevel * p.1 + innerLevel * p.2 ≤ innerLevel / 2
        simp only [innerLevel]; linarith
    refine ⟨(f, r), hmem, ?_⟩
    have e1 : lam * (1 - σ) / (lam * (1 - σ) + (1 - lam) * (1 - σ)) = lam := by
      rw [← add_mul, add_sub_cancel, one_mul, mul_div_assoc, div_self (by linarith), mul_one]
    have e2 : (innerLevel * p.1 / innerLevel, innerLevel * p.2 / innerLevel) = p := by
      have hi : innerLevel ≠ 0 := by norm_num [innerLevel]
      simp [hi]
    rw [middlePoint_offset hmem δ δ']
    change bandPoint (5 / 8) (L.edgeCellPoint tail δ' f
      (lam * (1 - σ) / (lam * (1 - σ) + (1 - lam) * (1 - σ))) _) = _
    simp only [r, e1]
    rw [show ((![lam * (1 - σ), (1 - lam) * (1 - σ), innerLevel * p.1, innerLevel * p.2] 2 /
      innerLevel, ![lam * (1 - σ), (1 - lam) * (1 - σ), innerLevel * p.1, innerLevel * p.2] 3 /
      innerLevel) : ℝ × ℝ) = p from e2, hval f hf p hm, bandPoint_low]
    simp [bandPoint, ← hcdef, hτ]
  obtain ⟨hτ₀, hτ₁⟩ := abs_le.1 hτm
  rcases le_total τ (1 / 2) with hle | hle
  · refine main (tail e) (-u / 4) (1 / 2 - τ) (htail e) (abs_le.2 ⟨by linarith, by linarith⟩)
      ⟨by linarith, by linarith⟩ fun f hf p hm => ?_
    simp only [edgeCellPoint, hf, htail, if_true, hm]
    ext <;> first | rfl | (dsimp only; ring)
  · refine main (Γ.flip (tail e)) (u / 4) (τ - 1 / 2) (by rw [Γ.edge_flip_apply, htail])
      (abs_le.2 ⟨by linarith, by linarith⟩) ⟨by linarith, by linarith⟩ fun f hf p hm => ?_
    simp only [edgeCellPoint, hf, Γ.edge_flip_apply, htail, (Γ.flip_ne (tail e)).symm, if_false,
      hm]
    ext <;> first | rfl | (dsimp only; ring)

variable (L) in
/-- The point of the cellulated space at band coordinates near the middle of the edge `e`, for
the tails `tail`. -/
def bandModel (hmid : ∀ e, ∃ top, L.mid e top ≠ 0) (tail : E → D) (e : E) (q : ℝ × ℝ × ℝ) :
    L.cellulatedSpace :=
  haveI : Nonempty L.cellulatedSpace := by
    obtain ⟨d, rfl⟩ := Γ.edge_surjective e
    obtain ⟨top, h⟩ := hmid (Γ.edge d)
    exact ⟨L.toCellulatedSpace (⟨⟨d, false, top, ⟨0, Nat.pos_of_ne_zero h⟩⟩, rfl⟩, true)
      ⟨Pi.single 0 1, single_mem_stdSimplex ℝ 0⟩⟩
  Classical.epsilon fun x => ∃ a, L.IsEdgeMiddle e a ∧ L.middlePoint tail 0 a = q ∧
    L.toCellulatedSpace a.1 a.2 = x

/-- The model undoes the band coordinates. -/
theorem bandModel_middlePoint (hmid : ∀ e, ∃ top, L.mid e top ≠ 0)
    (htail : ∀ e, Γ.edge (tail e) = e) {a : L.Flag × stdSimplex ℝ (Fin 4)}
    (ha : L.IsEdgeMiddle e a) (δ : ℝ) :
    L.bandModel hmid tail e (L.middlePoint tail δ a) = L.toCellulatedSpace a.1 a.2 := by
  obtain ⟨b, hb, hba, hx⟩ := Classical.epsilon_spec (p := fun x => ∃ b, L.IsEdgeMiddle e b ∧
    L.middlePoint tail 0 b = L.middlePoint tail δ a ∧ L.toCellulatedSpace b.1 b.2 = x)
    ⟨_, a, ha, middlePoint_offset ha 0 δ, rfl⟩
  rw [← middlePoint_offset ha 0 δ] at hba
  exact hx.symm.trans (middlePoint_inj htail hb ha hba)

end PlaquetteCurves

end LatticeConjectures
