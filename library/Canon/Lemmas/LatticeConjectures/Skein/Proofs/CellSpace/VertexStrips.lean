import Canon.Lemmas.LatticeConjectures.Skein.CellSpace.MouthStrips
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.CellSpace.VertexSurface
import Canon.Lemmas.LatticeConjectures.Skein.Model.Exists
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Model.VisitPath

/-!
# The mouths and strips of the link of a vertex on the box

In the link of a vertex the mouths go to the mouths of the legs on the front of the box, and each
strip to the half of the visit of the curve that starts at its point, on its side of the curve.
On every link this map is continuous and injective.

## Main definitions

* `LatticeConjectures.Skein.ThickGraph.linkPlace`: the map.

## Main results

* `LatticeConjectures.Skein.ThickGraph.continuousOn_linkPlace`: it is continuous.
* `LatticeConjectures.Skein.ThickGraph.linkPlace_mem`: it lands on the boundary of the box.
* `LatticeConjectures.Skein.ThickGraph.linkPlace_injOn`: it is injective on each link.
-/

noncomputable section

namespace LatticeConjectures

open CombinatorialMapB Function Set SimplexGluing

universe u

namespace SimplexGluing

variable {ι : Type*} {Φ : Type*} {c : ι → Φ → Φ} {X : Type*} [TopologicalSpace X] [Fintype ι]

/-- A map is continuous on a closed set of glued simplices when it is on the part in each. -/
theorem continuousOn_of_mk {g : Space c → X} {M : Set (Space c)} (hM : IsClosed M)
    (h : ∀ f, ContinuousOn (g ∘ mk c f) (mk c f ⁻¹' M)) : ContinuousOn g M := by
  refine continuousOn_iff_isClosed.2 fun F hF => ⟨g ⁻¹' F ∩ M, ?_, by rw [inter_assoc, inter_self]⟩
  refine isQuotientMap_quot_mk.isClosed_preimage.1 (isClosed_sigma_iff.2 fun f => ?_)
  change IsClosed (mk c f ⁻¹' (g ⁻¹' F ∩ M))
  rw [preimage_inter, inter_comm, ← preimage_comp]
  exact (h f).preimage_isClosed_of_isClosed (hM.preimage (continuous_mk c f)) hF

end SimplexGluing

variable {D : Type u} {V E F : Type*} [Finite D] [DecidableEq D] {Γ : CombinatorialMapB D V E F}
  {P : Type*}

namespace Skein

variable {L : PlaquetteCurves Γ P}

/-- Turning two sides over as often keeps whether they agree. -/
theorem beq_iterate_not (a b : Bool) : ∀ k, ((not^[k] a) == (not^[k] b)) = (a == b)
  | 0 => rfl
  | k + 1 => by
    rw [iterate_succ_apply', iterate_succ_apply', ← beq_iterate_not a b k]
    cases not^[k] a <;> cases not^[k] b <;> rfl

/-- Along a visit the sheets alternate. -/
theorem sheet_iterate_next (x : Γ.SidePoint L.mid L.corner) :
    ∀ m, m ≤ visitCorners L x → (L.next^[m] x).2.2.1 = not^[m] x.2.2.1
  | 0, _ => rfl
  | m + 1, hm => by
    let := Fintype.ofFinite D
    rw [iterate_succ_apply', PlaquetteCurves.next,
      (joinPoint_corner (chord_visit_corner hm)).2.2, L.chord_sheet,
      sheet_iterate_next x m (by omega), iterate_succ_apply' not m]

/-- The change of the edge goes to the end of the visit. -/
theorem change_one_eq (f : L.Flag) :
    (L.change 1 f).1.1 = L.chord (L.next^[visitCorners L f.1.1] f.1.1) ∧
      (L.change 1 f).2 = not^[visitCorners L f.1.1 + 1] f.2 := by
  obtain ⟨k, hk, hend⟩ := L.exists_next_middle f
  rw [visitCorners_eq hk hend, show L.change 1 = L.otherEdge from rfl, L.otherEdge_eq f hk hend]
  exact ⟨rfl, rfl⟩

namespace ThickGraph

variable (G : ThickGraph Γ) (L)

/-- The offset of a point of a strip across its visit, for its place `q` across the strip. -/
def stripOffset (f : L.Flag) (q : ℝ) : ℝ :=
  (if f.2 == f.1.1.2.2.1 then 1 else -1) * (2 * q)

/-- The place of a point of a mouth. -/
def mouthPlace (f : L.Flag) (u : Fin 3 → ℝ) : ℝ × ℝ × ℝ :=
  (legPosition Γ G.base f.1.1.1 + (L.mouthPoint (G.mouthOffset L) f (2 * u 1, 2 * u 2)).1, 1,
    (L.mouthPoint (G.mouthOffset L) f (2 * u 1, 2 * u 2)).2)

/-- The place of a point of a strip. -/
def stripPlace (f : L.Flag) (u : Fin 3 → ℝ) : ℝ × ℝ × ℝ :=
  G.visitPath L f.1.1 ((1 - 2 * u 0) * (visitCorners L f.1.1 + 1 / 2))
    (stripOffset L f (u 2 / (u 1 + u 2)))

variable {G L}

/-- A mouth does not change at the gaps and at the two sides of a point. -/
theorem mouthPlace_change (i : Fin 3) (f : L.Flag) {u : Fin 3 → ℝ} (hu : u ∈ stdSimplex ℝ (Fin 3))
    (hi : u i = 0) (h0 : 1 / 2 ≤ u 0) :
    G.mouthPlace L (L.change i.succ f) u = G.mouthPlace L f u := by
  have h₁ : (0 : ℝ) ≤ 2 * u 1 := by linarith [hu.1 1]
  have h₂ : (0 : ℝ) ≤ 2 * u 2 := by linarith [hu.1 2]
  fin_cases i
  · change u 0 = 0 at hi
    linarith
  · have hd : (L.change 2 f).1.1.1 = f.1.1.1 := L.otherCell_dart f
    have e := (L.mouthPoint_eq_iff (f := f) (g := L.change 2 f) (p := (2 * u 1, 2 * u 2))
      (p' := (2 * u 1, 2 * u 2)) (G.isRimOffset_mouthOffset L) hd h₁ h₂ h₁ h₂).2
      ⟨rfl, Or.inr (Or.inr (Or.inl ⟨by simp [show u 1 = 0 from hi], rfl⟩))⟩
    change G.mouthPlace L (L.change 2 f) u = _
    simp only [mouthPlace]
    rw [hd, ← e]
  · have hd : (L.change 3 f).1.1.1 = f.1.1.1 := rfl
    have e := (L.mouthPoint_eq_iff (f := f) (g := L.change 3 f) (p := (2 * u 1, 2 * u 2))
      (p' := (2 * u 1, 2 * u 2)) (G.isRimOffset_mouthOffset L) hd h₁ h₂ h₁ h₂).2
      ⟨rfl, Or.inr (Or.inl ⟨by simp [show u 2 = 0 from hi], rfl⟩)⟩
    change G.mouthPlace L (L.change 3 f) u = _
    simp only [mouthPlace]
    rw [hd, ← e]

/-- A strip does not change at its end and at the two sides of its point. -/
theorem stripPlace_change (i : Fin 3) (f : L.Flag) {u : Fin 3 → ℝ} (hu : u ∈ stdSimplex ℝ (Fin 3))
    (hi : u i = 0) (h0 : u 0 < 1 / 2) (h21 : u 2 ≤ u 1) :
    G.stripPlace L (L.change i.succ f) u = G.stripPlace L f u := by
  fin_cases i
  · change u 0 = 0 at hi
    obtain ⟨hy, hs⟩ := change_one_eq f
    have hlen := visitCorners_reverse (L := L) f.1.2
    have hpar : stripOffset L (L.change 1 f) (u 2 / (u 1 + u 2)) =
        -stripOffset L f (u 2 / (u 1 + u 2)) := by
      simp only [stripOffset]
      rw [hs, hy, L.chord_sheet, sheet_iterate_next _ _ le_rfl, iterate_succ_apply not,
        beq_iterate_not]
      cases f.2 <;> cases f.1.1.2.2.1 <;> simp
    simp only [stripPlace]
    change G.visitPath L (L.change 1 f).1.1
      ((1 - 2 * u 0) * (visitCorners L (L.change 1 f).1.1 + 1 / 2))
      (stripOffset L (L.change 1 f) (u 2 / (u 1 + u 2))) = _
    rw [hpar, hy, hlen, hi]
    conv_rhs => rw [← visitPath_reverse (G := G) f.1.2 (θ := (1 - 2 * 0) *
      ((visitCorners L f.1.1 : ℝ) + 1 / 2)) ⟨by positivity, by linarith [
        (Nat.cast_nonneg _ : (0 : ℝ) ≤ visitCorners L f.1.1)]⟩]
    ring_nf
  · change u 1 = 0 at hi
    have := hu.2
    rw [Fin.sum_univ_three] at this
    linarith [hu.1 2]
  · change u 2 = 0 at hi
    simp only [stripPlace, stripOffset, hi, zero_div, mul_zero]
    rfl

/-- The offsets of a strip are at most one. -/
theorem stripOffset_mem (f : L.Flag) {u : Fin 3 → ℝ} (hu : u ∈ stdSimplex ℝ (Fin 3))
    (h21 : u 2 ≤ u 1) : stripOffset L f (u 2 / (u 1 + u 2)) ∈ Icc (-1 : ℝ) 1 := by
  have h₂ := hu.1 2
  have hq : u 2 / (u 1 + u 2) ∈ Icc (0 : ℝ) (1 / 2) := by
    refine ⟨div_nonneg h₂ (by linarith), ?_⟩
    rcases (add_nonneg (h₂.trans h21) h₂).lt_or_eq with h | h
    · rw [div_le_iff₀ h]
      linarith
    · rw [← h, div_zero]
      norm_num
  simp only [stripOffset]
  split_ifs <;> constructor <;> linarith [hq.1, hq.2]

/-- The times of a strip are in the first half of the visit. -/
theorem stripTime_mem (f : L.Flag) {u : Fin 3 → ℝ} (hu : u ∈ stdSimplex ℝ (Fin 3))
    (h0 : u 0 ≤ 1 / 2) :
    (1 - 2 * u 0) * ((visitCorners L f.1.1 : ℝ) + 1 / 2) ∈
      Icc (0 : ℝ) (visitCorners L f.1.1 + 1 / 2) :=
  ⟨mul_nonneg (by linarith) (by positivity), mul_le_of_le_one_left (by positivity)
    (by linarith [hu.1 0])⟩

/-- Where a strip meets its mouth both give the same places. -/
theorem mouthPlace_eq_stripPlace (f : L.Flag) {u : Fin 3 → ℝ} (hu : u ∈ stdSimplex ℝ (Fin 3))
    (h0 : u 0 = 1 / 2) (h21 : u 2 ≤ u 1) : G.mouthPlace L f u = G.stripPlace L f u := by
  have hs := hu.2
  rw [Fin.sum_univ_three] at hs
  obtain ⟨⟨⟨d, c, top, i⟩, hc⟩, s⟩ := f
  obtain rfl : c = false := hc
  have hi : (i : ℕ) < L.mid (Γ.edge d) top := i.isLt
  have hoff := G.isRimOffset_mouthOffset L d top (Nat.zero_lt_of_lt hi)
  have hsum : 2 * u 1 + 2 * u 2 = 1 := by linarith
  have hq : 2 * u 2 ≤ 1 / 2 := by linarith
  have hm : L.mixedOffset (G.mouthOffset L) 1 d top = G.mouthOffset L := L.mixedOffset_one _ _ _
  have hδ : G.mouthOffset L ≤ 1 / 14 := by
    simp only [mouthOffset]
    linarith [(G.collarWidth_pos L).2]
  have hr : rimPos (L.mid (Γ.edge d) top) (i : ℕ) ∈ Icc (-(4 / 7) : ℝ) (4 / 7) := by
    have h₁ : ((i : ℕ) : ℝ) + 1 ≤ (L.mid (Γ.edge d) top : ℝ) + 1 := by
      exact_mod_cast Nat.succ_le_succ hi.le
    have h₂ := (div_le_one (by positivity)).2 h₁
    have h₃ : 0 ≤ (((i : ℕ) : ℝ) + 1) / ((L.mid (Γ.edge d) top : ℝ) + 1) := by positivity
    simp only [rimPos]
    constructor <;> linarith
  have hab : ∀ a : ℝ, |a| ≤ G.mouthOffset L → |rimPos (L.mid (Γ.edge d) top) (i : ℕ) + a| ≤ 1 := by
    intro a ha
    obtain ⟨a₁, a₂⟩ := abs_le.1 ha
    exact abs_le.2 ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hp : G.pointAcross (⟨d, false, top, i⟩ : Γ.SidePoint L.mid L.corner) =
      legPosition Γ G.base d + 1 / 8 -
        (((i : ℕ) : ℝ) + 1) / ((L.mid (Γ.edge d) top : ℝ) + 1) / 4 := rfl
  simp only [mouthPlace, stripPlace, PlaquetteCurves.mouthPoint, hsum, hm, div_one, one_smul,
    PlaquetteCurves.flagRim, PlaquetteCurves.flagArc, rimParam, if_pos hq]
  rw [show (1 - 2 * u 0) * ((visitCorners L (⟨d, false, top, i⟩ : Γ.SidePoint L.mid L.corner) : ℝ)
      + 1 / 2) = 0 by rw [h0]; ring, visitPath_zero,
    show u 2 / (u 1 + u 2) = 2 * u 2 by rw [show u 1 + u 2 = 1 / 2 by linarith]; ring,
    rimPoint_of_abs_le_one _ (hab _ ?_), hp]
  · refine Prod.ext ?_ (Prod.ext rfl ?_)
    · simp only [rimPos, stripOffset, sheetSign, mouthOffset]
      cases s <;> cases top <;> simp <;> ring
    · rfl
  · have h₂ := hu.1 2
    have hsign : |(if s then G.mouthOffset L else -G.mouthOffset L)| = G.mouthOffset L := by
      cases s <;> simp [abs_of_pos hoff.1]
    rw [abs_mul, hsign, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 2 * (2 * u 2))]
    exact mul_le_of_le_one_left hoff.1.le (by linarith)

variable (G L)

/-- The mouths and strips of the links on the box; the other points go to the corner. -/
def linkPlace : L.LinkSpace → ℝ × ℝ × ℝ :=
  Quot.lift (fun a =>
    if 1 / 2 ≤ a.2.1 0 then G.mouthPlace L a.1 a.2.1
    else if a.2.1 2 ≤ a.2.1 1 then G.stripPlace L a.1 a.2.1 else (15 / 8, 0, 0)) <| by
    rintro ⟨f, u⟩ ⟨g, u'⟩ ⟨i, rfl, rfl, hi⟩
    dsimp only at hi ⊢
    split_ifs with h h'
    · exact (mouthPlace_change i f u.2 hi h).symm
    · exact (stripPlace_change i f u.2 hi (not_le.1 h) h').symm
    · rfl

variable {G L}

/-- The place of a point of a mouth. -/
theorem linkPlace_mouth (f : L.Flag) (u : stdSimplex ℝ (Fin 3)) (h : 1 / 2 ≤ u.1 0) :
    G.linkPlace L (SimplexGluing.mk _ f u) = G.mouthPlace L f u.1 :=
  if_pos h

/-- The place of a point of a strip. -/
theorem linkPlace_strip (f : L.Flag) (u : stdSimplex ℝ (Fin 3)) (h : u.1 0 ≤ 1 / 2)
    (h21 : u.1 2 ≤ u.1 1) : G.linkPlace L (SimplexGluing.mk _ f u) = G.stripPlace L f u.1 := by
  rcases h.lt_or_eq with h | h
  · exact (if_neg h.not_ge).trans (if_pos h21)
  · exact (if_pos h.ge).trans (mouthPlace_eq_stripPlace f u.2 h h21)

/-- The map is continuous on mouths and strips. -/
theorem continuousOn_linkPlace :
    ContinuousOn (G.linkPlace L) (mouthStrips fun i : Fin 3 => L.change i.succ) := by
  have hc : ∀ i, Continuous fun u : stdSimplex ℝ (Fin 3) => u.1 i := fun i =>
    (continuous_apply i).comp continuous_subtype_val
  refine continuousOn_of_mk isClosed_mouthStrips fun f => ?_
  have hA : IsClosed {u : stdSimplex ℝ (Fin 3) | 1 / 2 ≤ u.1 0} :=
    isClosed_le continuous_const (hc 0)
  have hB : IsClosed {u : stdSimplex ℝ (Fin 3) | u.1 0 ≤ 1 / 2 ∧ u.1 2 ≤ u.1 1} :=
    (isClosed_le (hc 0) continuous_const).inter (isClosed_le (hc 2) (hc 1))
  refine (ContinuousOn.union_of_isClosed ?_ ?_ hA hB).mono fun u hu => ?_
  · refine ContinuousOn.congr ?_ fun u hu => linkPlace_mouth f u hu
    have hm := (PlaquetteCurves.continuousOn_mouthPoint (L := L) (G.isRimOffset_mouthOffset L)
      f).comp (((hc 1).const_mul 2).prodMk ((hc 2).const_mul 2)).continuousOn
      (s := {u : stdSimplex ℝ (Fin 3) | 1 / 2 ≤ u.1 0})
      fun u _ => ⟨mul_nonneg zero_le_two (u.2.1 1), mul_nonneg zero_le_two (u.2.1 2)⟩
    exact (continuousOn_const.add hm.fst).prodMk (continuousOn_const.prodMk hm.snd)
  · refine ContinuousOn.congr ?_ fun u hu => linkPlace_strip f u hu.1 hu.2
    refine (continuousOn_visitPath (G := G) f.1.1).comp
      (f := fun u : stdSimplex ℝ (Fin 3) =>
        ((1 - 2 * u.1 0) * ((visitCorners L f.1.1 : ℝ) + 1 / 2),
          stripOffset L f (u.1 2 / (u.1 1 + u.1 2)))) ?_ fun u hu => ⟨?_, mem_univ _⟩
    · refine
        (((continuous_const.sub ((hc 0).const_mul 2)).mul continuous_const).continuousOn).prodMk
        (continuousOn_const.mul (continuousOn_const.mul
          ((hc 2).continuousOn.div ((hc 1).add (hc 2)).continuousOn fun u hu => ?_)))
      have hs := u.2.2
      rw [Fin.sum_univ_three] at hs
      linarith [hu.1]
    · exact ⟨(stripTime_mem f u.2 hu.1).1, (stripTime_mem f u.2 hu.1).2.trans (by
        linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ visitCorners L f.1.1)])⟩
  · rcases le_total (1 / 2) (u.1 0) with h | h
    · exact Or.inl h
    · rcases hu with hu | hu
      · exact Or.inl hu
      · exact Or.inr ⟨h, hu⟩

/-- The size of a mouth. -/
theorem abs_mouthPoint_le (f : L.Flag) {u : Fin 3 → ℝ} (hu : u ∈ stdSimplex ℝ (Fin 3))
    (h0 : 1 / 2 ≤ u 0) :
    |(L.mouthPoint (G.mouthOffset L) f (2 * u 1, 2 * u 2)).1| ≤ 7 / 32 ∧
      |(L.mouthPoint (G.mouthOffset L) f (2 * u 1, 2 * u 2)).2| ≤ 1 := by
  have hs := hu.2
  rw [Fin.sum_univ_three] at hs
  have h := (L.gauge_mouthPoint (G.isRimOffset_mouthOffset L) f (p := (2 * u 1, 2 * u 2))
    (by linarith [hu.1 1]) (by linarith [hu.1 2])).le.trans (by linarith : 2 * u 1 + 2 * u 2 ≤ 1)
  exact ⟨by linarith [(le_max_left _ _).trans h], (le_max_right _ _).trans h⟩

/-- Mouths and strips go to the boundary of the box. -/
theorem linkPlace_mem {y : L.LinkSpace} (hy : y ∈ mouthStrips fun i : Fin 3 => L.change i.succ) :
    G.linkPlace L y ∈ bodyBox \ bodyBoxOpen := by
  let := Fintype.ofFinite D
  obtain ⟨f, u, rfl⟩ := exists_mk_eq _ y
  rcases le_or_gt (1 / 2) (u.1 0) with h | h
  · obtain ⟨hX, hZ⟩ := abs_mouthPoint_le (G := G) f u.2 h
    have hl := legPosition_mem (Γ := Γ) G.base f.1.1.1
    have hX' := abs_le.1 hX
    rw [linkPlace_mouth f u h]
    refine ⟨⟨⟨?_, ?_⟩, ⟨zero_le_one, le_rfl⟩, abs_le.1 hZ⟩, fun ho => lt_irrefl _ ho.2.1.2⟩ <;>
      simp only [mouthPlace] <;> linarith [hl.1, hl.2]
  · have h21 : u.1 2 ≤ u.1 1 := hy.resolve_left (by simpa [coordinate_mk] using h.not_ge)
    rw [linkPlace_strip f u h.le h21, stripPlace]
    obtain ⟨hv, hZ, hedge, hX, -⟩ := visitPath_mem_boundary (G := G) (x := f.1.1)
      (θ := (1 - 2 * u.1 0) * ((visitCorners L f.1.1 : ℝ) + 1 / 2))
      (t := stripOffset L f (u.1 2 / (u.1 1 + u.1 2)))
      ⟨(stripTime_mem f u.2 h.le).1, (stripTime_mem f u.2 h.le).2.trans (by
        linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ visitCorners L f.1.1)])⟩
      (stripOffset_mem f u.2 h21)
    have hX' := abs_lt.1 hX
    refine ⟨⟨⟨?_, ?_⟩, ⟨?_, hv.2⟩, abs_le.1 hZ⟩, fun ho => ?_⟩
    · linarith [hX'.1]
    · linarith [hX'.2]
    · linarith [hv.1]
    · rcases hedge with e | e
      · exact absurd e (abs_lt.2 ho.2.2).ne
      · exact absurd e ho.2.1.2.ne

/-- Two points of strips at one point of a curve with one time and one offset are equal. -/
theorem mk_eq_of_stripOffset {f g : L.Flag} {u u' : stdSimplex ℝ (Fin 3)} (hx : g.1 = f.1)
    (h0 : u'.1 0 = u.1 0) (hu : u.1 0 ≤ 1 / 2) (h21 : u.1 2 ≤ u.1 1)
    (ht : stripOffset L g (u'.1 2 / (u'.1 1 + u'.1 2)) =
      stripOffset L f (u.1 2 / (u.1 1 + u.1 2))) :
    SimplexGluing.mk (fun i : Fin 3 => L.change i.succ) g u' =
      SimplexGluing.mk (fun i : Fin 3 => L.change i.succ) f u := by
  obtain ⟨x, b⟩ := g
  obtain rfl : x = f.1 := hx
  have hs := u.2.2
  have hs' := u'.2.2
  rw [Fin.sum_univ_three] at hs hs'
  have hd : u'.1 1 + u'.1 2 = u.1 1 + u.1 2 := by linarith
  have hpos : (0 : ℝ) < u.1 1 + u.1 2 := by linarith
  have hq := u.2.1 2
  have hq' := u'.2.1 2
  rw [hd] at ht
  simp only [stripOffset] at ht
  have hflip : ∀ (a T : Bool) (X : ℝ),
      (if (!a) == T then 1 else -1) * X = (if a == T then (1 : ℝ) else -1) * -X := by
    intro a T X
    cases a <;> cases T <;> simp
  have key : u'.1 2 = u.1 2 ∧ (b = f.2 ∨ u.1 2 = 0) := by
    rcases Bool.eq_or_eq_not b f.2 with e | e
    · rw [e] at ht
      refine ⟨?_, Or.inl e⟩
      split_ifs at ht <;> field_simp at ht <;> linarith
    · have : u'.1 2 = -u.1 2 := by
        rw [e, hflip] at ht
        have := mul_left_cancel₀ (by split_ifs <;> norm_num) ht
        field_simp at this
        linarith
      exact ⟨by linarith, Or.inr (by linarith)⟩
  obtain rfl : u' = u := Subtype.ext <| funext fun i => by
    fin_cases i
    · exact h0
    · change u'.1 1 = u.1 1; linarith [key.1]
    · exact key.1
  rcases key.2 with e | e
  · obtain rfl : b = f.2 := e
    rfl
  · rcases Bool.eq_or_eq_not b f.2 with e' | e'
    · obtain rfl : b = f.2 := e'
      rfl
    · rw [show ((f.1, b) : L.Flag) = L.change 3 f from Prod.ext rfl e']
      exact (Quot.sound ⟨2, rfl, rfl, e⟩).symm

/-- Past the middle a strip does not meet a mouth. -/
theorem mouthPlace_ne_stripPlace {f g : L.Flag} {u u' : stdSimplex ℝ (Fin 3)}
    (hv : Γ.vert g.1.1.1 = Γ.vert f.1.1.1) (hu : 1 / 2 ≤ u.1 0) (hu' : u'.1 0 < 1 / 2)
    (h21 : u'.1 2 ≤ u'.1 1) : G.mouthPlace L f u.1 ≠ G.stripPlace L g u'.1 := by
  have := Fintype.ofFinite D
  intro he
  obtain ⟨hX, -⟩ := abs_mouthPoint_le (G := G) f u.2 hu
  have htime := stripTime_mem g u'.2 hu'.le
  obtain ⟨-, -, -, -, hend⟩ := visitPath_mem_boundary (G := G) (x := g.1.1)
    (θ := (1 - 2 * u'.1 0) * ((visitCorners L g.1.1 : ℝ) + 1 / 2))
    (t := stripOffset L g (u'.1 2 / (u'.1 1 + u'.1 2)))
    ⟨htime.1, htime.2.trans (by linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ visitCorners L g.1.1)])⟩
    (stripOffset_mem g u'.2 h21)
  have e₁ : (G.stripPlace L g u'.1).1 = (G.mouthPlace L f u.1).1 := by rw [he]
  have e₂ : (G.stripPlace L g u'.1).2.1 = 1 := by rw [← he]; rfl
  simp only [stripPlace, mouthPlace] at e₁ e₂
  have hpos : 0 < (1 - 2 * u'.1 0) * ((visitCorners L g.1.1 : ℝ) + 1 / 2) :=
    mul_pos (by linarith) (by positivity)
  rcases hend e₂ ⟨f.1.1.1, hv.symm, by rw [e₁, add_sub_cancel_left]; linarith⟩ with h | h
  · linarith
  · linarith [htime.2, (Nat.cast_nonneg _ : (0 : ℝ) ≤ visitCorners L g.1.1)]

/-- Points of mouths at one vertex with one place are glued. -/
theorem mk_eq_of_mouthPlace {f g : L.Flag} {u u' : stdSimplex ℝ (Fin 3)}
    (hv : Γ.vert f.1.1.1 = Γ.vert g.1.1.1) (hu : 1 / 2 ≤ u.1 0) (hu' : 1 / 2 ≤ u'.1 0)
    (he : G.mouthPlace L f u.1 = G.mouthPlace L g u'.1) :
    SimplexGluing.mk (fun i : Fin 3 => L.change i.succ) f u =
      SimplexGluing.mk (fun i : Fin 3 => L.change i.succ) g u' := by
  have := Fintype.ofFinite D
  simp only [mouthPlace, Prod.mk.injEq, true_and] at he
  obtain ⟨hX, -⟩ := abs_mouthPoint_le (G := G) f u.2 hu
  obtain ⟨hX', -⟩ := abs_mouthPoint_le (G := G) g u'.2 hu'
  have hd : g.1.1.1 = f.1.1.1 := by
    refine legPosition_injective L.trivalent G.vert_base hv.symm ?_
    obtain ⟨a₁, a₂⟩ := abs_le.1 hX
    obtain ⟨b₁, b₂⟩ := abs_le.1 hX'
    rcases legPosition_cases (Γ := Γ) G.base f.1.1.1 with e | e | e <;>
      rcases legPosition_cases (Γ := Γ) G.base g.1.1.1 with e' | e' | e' <;>
      rw [e, e'] at he <;> first | (rw [e, e']; done) | (exfalso; linarith [he.1])
  rw [hd] at he
  obtain ⟨hp, hcases⟩ := (L.mouthPoint_eq_iff (f := f) (g := g) (G.isRimOffset_mouthOffset L) hd
    (p := (2 * u.1 1, 2 * u.1 2)) (p' := (2 * u'.1 1, 2 * u'.1 2)) (by linarith [u.2.1 1])
    (by linarith [u.2.1 2]) (by linarith [u'.2.1 1]) (by linarith [u'.2.1 2])).1
    (Prod.ext (add_left_cancel he.1) he.2)
  simp only [Prod.mk.injEq] at hp
  obtain rfl : u = u' := Subtype.ext <| funext fun i => by
    have hs := u.2.2
    have hs' := u'.2.2
    rw [Fin.sum_univ_three] at hs hs'
    fin_cases i
    · change u.1 0 = u'.1 0; linarith [hp.1, hp.2]
    · change u.1 1 = u'.1 1; linarith [hp.1]
    · change u.1 2 = u'.1 2; linarith [hp.2]
  rcases hcases with rfl | ⟨h, rfl⟩ | ⟨h, rfl⟩ | h
  · rfl
  · exact Quot.sound ⟨2, rfl, rfl, show u.1 2 = 0 by dsimp only at h; linarith⟩
  · exact Quot.sound ⟨1, rfl, rfl, show u.1 1 = 0 by dsimp only at h; linarith⟩
  · refine (mk_eq_iff _ _ _ _ _).2 ⟨rfl, ?_⟩
    simp only [Prod.mk_eq_zero] at h
    have himg : (Fin.succ '' ({1, 2} : Set (Fin 3))) = ({2, 3} : Set (Fin 4)) := by
      rw [image_pair]; rfl
    refine changeSetoid_mono _ (S := {1, 2}) ?_ ?_
    · rintro i (rfl | rfl)
      · change u.1 1 = 0; linarith [h.1]
      · change u.1 2 = 0; linarith [h.2]
    · have key := L.changeSetoid_of_dart_eq f g hd.symm
      rw [← himg, ← changeSetoid_comp] at key
      exact key

/-- The map is injective on the mouths and strips of one link. -/
theorem linkPlace_injOn {y y' : L.LinkSpace}
    (hy : y ∈ mouthStrips fun i : Fin 3 => L.change i.succ)
    (hy' : y' ∈ mouthStrips fun i : Fin 3 => L.change i.succ)
    (hv : L.linkVertex y = L.linkVertex y') (he : G.linkPlace L y = G.linkPlace L y') : y = y' := by
  have := Fintype.ofFinite D
  obtain ⟨f, u, rfl⟩ := exists_mk_eq _ y
  obtain ⟨g, u', rfl⟩ := exists_mk_eq _ y'
  rw [PlaquetteCurves.linkVertex_mk, PlaquetteCurves.linkVertex_mk] at hv
  rcases le_or_gt (1 / 2) (u.1 0) with hu | hu <;> rcases le_or_gt (1 / 2) (u'.1 0) with hu' | hu'
  · rw [linkPlace_mouth f u hu, linkPlace_mouth g u' hu'] at he
    exact mk_eq_of_mouthPlace hv hu hu' he
  · have h21 : u'.1 2 ≤ u'.1 1 := hy'.resolve_left (by simpa [coordinate_mk] using hu'.not_ge)
    rw [linkPlace_mouth f u hu, linkPlace_strip g u' hu'.le h21] at he
    exact absurd he (mouthPlace_ne_stripPlace hv.symm hu hu' h21)
  · have h21 : u.1 2 ≤ u.1 1 := hy.resolve_left (by simpa [coordinate_mk] using hu.not_ge)
    rw [linkPlace_strip f u hu.le h21, linkPlace_mouth g u' hu'] at he
    exact absurd he.symm (mouthPlace_ne_stripPlace hv hu' hu h21)
  · have h21 : u.1 2 ≤ u.1 1 := hy.resolve_left (by simpa [coordinate_mk] using hu.not_ge)
    have h21' : u'.1 2 ≤ u'.1 1 := hy'.resolve_left (by simpa [coordinate_mk] using hu'.not_ge)
    rw [linkPlace_strip f u hu.le h21, linkPlace_strip g u' hu'.le h21'] at he
    have htime := stripTime_mem f u.2 hu.le
    have htime' := stripTime_mem g u'.2 hu'.le
    have hk : (0 : ℝ) ≤ visitCorners L f.1.1 := Nat.cast_nonneg _
    have hk' : (0 : ℝ) ≤ visitCorners L g.1.1 := Nat.cast_nonneg _
    rcases visitPath_eq_cases (G := G) f.1.2 g.1.2 hv.symm ⟨htime.1, by linarith [htime.2]⟩
      ⟨htime'.1, by linarith [htime'.2]⟩ (stripOffset_mem f u.2 h21)
      (stripOffset_mem g u'.2 h21') he with ⟨hx, hθ, ht⟩ | ⟨hx, hθ, ht⟩
    · rw [hx] at hθ
      have h0 : u'.1 0 = u.1 0 := by
        have := mul_right_cancel₀ (show (visitCorners L f.1.1 : ℝ) + 1 / 2 ≠ 0 by positivity) hθ
        linarith
      exact (mk_eq_of_stripOffset (Subtype.ext hx) h0 hu.le h21 ht).symm
    · have hlen := visitCorners_reverse (L := L) f.1.2
      rw [hx, hlen] at hθ htime'
      have e₀ : u.1 0 = 0 := by
        have : (1 - 2 * u.1 0) * ((visitCorners L f.1.1 : ℝ) + 1 / 2) =
            1 * ((visitCorners L f.1.1 : ℝ) + 1 / 2) := by linarith [htime.2, htime'.2]
        linarith [mul_right_cancel₀ (by positivity) this]
      have e₀' : u'.1 0 = 0 := by
        have : (1 - 2 * u'.1 0) * ((visitCorners L f.1.1 : ℝ) + 1 / 2) =
            1 * ((visitCorners L f.1.1 : ℝ) + 1 / 2) := by linarith [htime.2, htime'.2]
        linarith [mul_right_cancel₀ (by positivity) this]
      rw [show SimplexGluing.mk (fun i : Fin 3 => L.change i.succ) f u =
        SimplexGluing.mk (fun i : Fin 3 => L.change i.succ) (L.change 1 f) u from
        Quot.sound ⟨0, rfl, rfl, e₀⟩]
      obtain ⟨hy₁, hs₁⟩ := change_one_eq f
      refine (mk_eq_of_stripOffset (Subtype.ext (hx.trans hy₁.symm)) (e₀'.trans e₀.symm) hu.le
        h21 (ht.trans ?_)).symm
      simp only [stripOffset]
      rw [hs₁, hy₁, L.chord_sheet, sheet_iterate_next _ _ le_rfl, iterate_succ_apply not,
        beq_iterate_not]
      cases f.2 <;> cases f.1.1.2.2.1 <;> simp

end ThickGraph

end Skein

end LatticeConjectures
