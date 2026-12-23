/-
The ends of a cobordism of singular instanton homology as ends of a bifold.
-/
import Canon.TopologicalTheories.Excision.Cobordism
import Canon.Lemmas.FurtherProofs.Orbifold.Official.Classes
import Canon.Lemmas.FurtherProofs.Orbifold.Official.Ends

/-!
# The ends of a cobordism

A cobordism with data of singular instanton homology and the bundle of a marked connection over it
are a bifold of dimension four with two cylindrical ends.

## Main definitions

* `FarTopology.Excision.CobordismData.slices`: marked connections at the ends as slices.
* `FarTopology.Excision.CobordismData.bundleEnds`, `FarTopology.Excision.CobordismData.bifoldEnds`:
  the ends.
-/

open scoped Manifold ContDiff
open Set Function InstantonWeb FurtherProofs.Orbifold.Official

noncomputable section

namespace FarTopology.Excision.CobordismData

/-- The charts of an end are convex when their products with the times are. -/
private theorem convex_domain {W : Type} [TopologicalSpace W]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W] {S₄ : Set W} {A : BifoldAtlas 4 (𝓡 4) W S₄}
    {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {S : Set M}
    {A₃ : BifoldAtlas 3 (𝓡 3) M S} {g : BifoldMetric A} {g₃ : BifoldMetric A₃}
    {collar : ℝ × M → W} {T : Set ℝ} (e : CylindricalEnd g g₃ collar T) {t : ℝ} (ht : t ∈ T)
    (hA : ∀ i, Convex ℝ (A.domain i)) (i : A₃.Index) : Convex ℝ (A₃.domain i) := by
  intro x hx y hy r s hr hs hrs
  have h := hA (e.index i)
  rw [e.domain_index] at h
  exact (h (x := timeCons t x) ⟨ht, hx⟩ (y := timeCons t y) ⟨ht, hy⟩ hr hs hrs).2

/-- Times on an end. -/
private theorem image_neg {M W : Type*} (c : ℝ × M → W) (r : ℝ) :
    c '' {p | r < -1 * p.1} = c '' (Iio (-r) ×ˢ univ) ∧
      c '' {p | r ≤ -1 * p.1} = c '' (Iic (-r) ×ˢ univ) := by
  constructor <;> refine congrArg (c '' ·) (Set.ext fun p => ?_) <;> simp [lt_neg, le_neg]

/-- Times on an end. -/
private theorem image_one {M W : Type*} (c : ℝ × M → W) (r : ℝ) :
    c '' {p | r < 1 * p.1} = c '' (Ioi r ×ˢ univ) ∧
      c '' {p | r ≤ 1 * p.1} = c '' (Ici r ×ˢ univ) := by
  constructor <;> refine congrArg (c '' ·) (Set.ext fun p => ?_) <;> simp

/-- The times before the first end. -/
private theorem setOf_lt_neg (r : ℝ) : {t : ℝ | r < -1 * t} = Iio (-r) := by
  ext t
  rw [mem_ofPred_eq, mem_Iio, neg_one_mul, lt_neg]

/-- The times after the second end. -/
private theorem setOf_lt (r : ℝ) : {t : ℝ | r < 1 * t} = Ioi r := by
  ext t
  rw [mem_ofPred_eq, mem_Ioi, one_mul]

variable {X X' : TwistedLink} {φ : AddSubgroup (signClasses X.Y)}
  {φ' : AddSubgroup (signClasses X'.Y)} {W : Type} [TopologicalSpace W]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W] [T2Space W] [IsManifold (𝓡 4) ∞ W]
  {a : TwistedFloerData X φ} {b : TwistedFloerData X' φ'} {left : ℝ × X.Y → W}
  {right : ℝ × X'.Y → W} {S₄ w₄ : Set W} {φ₄ : AddSubgroup (signClasses W)}
  (E : CobordismData a b left right S₄ w₄ φ₄)

include E in
/-- The charts at the first end are convex. -/
theorem convex_left (i : a.atlas.Index) : Convex ℝ (a.atlas.domain i) :=
  convex_domain E.leftEnd (t := -2) (show (-2 : ℝ) < -1 by norm_num) E.isConvex i

include E in
/-- The charts at the second end are convex. -/
theorem convex_right (i : b.atlas.Index) : Convex ℝ (b.atlas.domain i) :=
  convex_domain E.rightEnd (t := 2) (show (1 : ℝ) < 2 by norm_num) E.isConvex i

variable [Nonempty X.Y] [Nonempty X'.Y]

/-- Marked connections at the two ends as slices. -/
def slices (α : MarkedConnection a.atlas univ X.curve)
    (β : MarkedConnection b.atlas univ X'.curve) : Fin 1 ⊕ Fin 1 → BifoldSlice :=
  Sum.elim (fun _ => markedSlice a.metric a.bifold.isOriented E.convex_left α)
    fun _ => markedSlice b.metric b.bifold.isOriented E.convex_right β

variable {α : MarkedConnection a.atlas univ X.curve} {β : MarkedConnection b.atlas univ X'.curve}
  {c : MarkedConnection E.atlas univ w₄}

/-- **The ends of the cobordism** with a bundle which is a product there. -/
def bundleEnds {P : BifoldBundle E.atlas}
    (hα : IsPullBack P α.bundle (Iio (-1)) E.leftEnd.index)
    (hβ : IsPullBack P β.bundle (Ioi 1) E.rightEnd.index) :
    BifoldEnds E.metric P (E.slices α β) (Sum.elim (fun _ => -1) fun _ => 1) fun _ => 1 where
  collar
    | .inl _ => left
    | .inr _ => right
  index
    | .inl _ => E.leftEnd.index
    | .inr _ => E.rightEnd.index
  isPiece
    | .inl _ => (setOf_lt_neg 1).symm ▸ E.leftEnd.isPiece
    | .inr _ => (setOf_lt 1).symm ▸ E.rightEnd.isPiece
  isPullBack
    | .inl _ => (setOf_lt_neg 1).symm ▸ hα
    | .inr _ => (setOf_lt 1).symm ▸ hβ
  sign_mul_self
    | .inl _ => by simp
    | .inr _ => by simp
  disjoint := by
    have h : Disjoint (left '' {p | 1 < -1 * p.1}) (right '' {p | 1 < 1 * p.1}) := by
      rw [(image_neg left 1).1, (image_one right 1).1]
      exact E.isEndPair.1
    rintro (i | i) (j | j) hij
    exacts [(hij (congrArg _ (Subsingleton.elim i j))).elim, h, h.symm,
      (hij (congrArg _ (Subsingleton.elim i j))).elim]
  isClosed := by
    rintro (i | i) r h
    · exact (image_neg left r).2 ▸ E.isEndPair.2.2.1 _ (neg_lt_neg h)
    · exact (image_one right r).2 ▸ E.isEndPair.2.2.2 _ h
  isCompact {δ} hδ := by
    have h1 : IsOpen (left '' (Iio (-(1 + δ)) ×ˢ univ)) :=
      E.leftEnd.isPiece.map.isOpen_image_of_subset_source (isOpen_Iio.prod isOpen_univ)
        fun p hp => ⟨show p.1 < -1 by linarith [show p.1 < -(1 + δ) from hp.1], trivial⟩
    have h2 : IsOpen (right '' (Ioi (1 + δ) ×ˢ univ)) :=
      E.rightEnd.isPiece.map.isOpen_image_of_subset_source (isOpen_Ioi.prod isOpen_univ)
        fun p hp => ⟨show 1 < p.1 by linarith [show 1 + δ < p.1 from hp.1], trivial⟩
    have hl : ContinuousOn left (Iio (-1) ×ˢ univ) := E.leftEnd.isPiece.map.continuousOn
    have hr : ContinuousOn right (Ioi 1 ×ˢ univ) := E.rightEnd.isPiece.map.continuousOn
    have h3 : IsCompact (left '' (Icc (-(1 + δ)) (-2) ×ˢ univ)) :=
      (isCompact_Icc.prod isCompact_univ).image_of_continuousOn
        (hl.mono (prod_mono (fun t ht => show t < -1 by linarith [ht.2]) subset_rfl))
    have h4 : IsCompact (right '' (Icc 2 (1 + δ) ×ˢ univ)) :=
      (isCompact_Icc.prod isCompact_univ).image_of_continuousOn
        (hr.mono (prod_mono (fun t ht => show 1 < t by linarith [ht.1]) subset_rfl))
    refine ((E.isEndPair.2.1.union h3).union h4).of_isClosed_subset
      (isOpen_iUnion fun e => ?_).isClosed_compl fun x hx => by_contra fun h => ?_
    · rcases e with i | i
      exacts [(image_neg left _).1 ▸ h1, (image_one right _).1 ▸ h2]
    · simp only [mem_union, not_or] at h
      obtain ⟨⟨h5, h6⟩, h7⟩ := h
      rcases not_not.1 h5 with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
      · refine hx (mem_iUnion.2 ⟨.inl 0, p, show 1 + δ < -1 * p.1 from not_le.1 fun h8 => ?_, rfl⟩)
        exact h6 ⟨p, ⟨⟨by linarith, hp.1.le⟩, trivial⟩, rfl⟩
      · refine hx (mem_iUnion.2 ⟨.inr 0, p, show 1 + δ < 1 * p.1 from not_le.1 fun h8 => ?_, rfl⟩)
        exact h7 ⟨p, ⟨⟨hp.1.le, by linarith⟩, trivial⟩, rfl⟩

/-- The ends of the cobordism with the bundle of a marked connection. -/
def bifoldEnds (hα : E.leftEnd.IsAsymptotic c α (Iic (-2)))
    (hβ : E.rightEnd.IsAsymptotic c β (Ici 2)) :
    BifoldEnds E.metric c.bundle (E.slices α β) (Sum.elim (fun _ => -1) fun _ => 1) fun _ => 1 :=
  E.bundleEnds hα.1 hβ.1

end FarTopology.Excision.CobordismData
