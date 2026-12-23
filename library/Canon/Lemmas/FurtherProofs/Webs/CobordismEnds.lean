/-
The ends of the cobordisms of the instanton homology of webs as ends of a bifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Official.Classes
import Canon.Lemmas.FurtherProofs.Orbifold.Official.EndsSolutions
import Canon.Lemmas.FurtherProofs.Orbifold.Official.WithForm
import Canon.Lemmas.FurtherProofs.Webs.Collars

/-!
# Cobordisms of foams as bifolds with ends

A cobordism with data of the instanton homology of webs and the bundle of a marked connection over
it are a bifold of dimension four with two cylindrical ends.  Instantons are solutions of the
equation over it which tend to critical connections.

## Main definitions

* `InstantonWeb.CylinderCobordism.slices`: marked connections at the ends as slices.
* `InstantonWeb.CylinderCobordism.bifoldEnds`: the ends.
* `InstantonWeb.CylinderCobordism.endTerm`: the terms of the equation.
* `InstantonWeb.CylinderCobordism.sliceTerm`: terms on the slices.

## Main result

* `InstantonWeb.CylinderCobordism.isInstanton_withForm_iff`: instantons.
-/

open scoped Manifold ContDiff
open Set Function FurtherProofs.Orbifold.Official

noncomputable section

namespace InstantonWeb.CylinderCobordism

/-- The times before the first end. -/
private theorem setOf_lt_neg : {t : ℝ | 0 < -1 * t} = Iio 0 := by
  ext t
  simp

/-- The times after the second end. -/
private theorem setOf_lt : {t : ℝ | 1 < 1 * t} = Ioi 1 := by
  ext t
  simp

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] [Nonempty M] {S U w S' U' w' : Set M}
  {a : FloerData (𝓡 3) S U w} {b : FloerData (𝓡 3) S' U' w'} {S₄ U₄ w₄ : Set (ℝ × M)}
  (X : CylinderCobordism a.metric a.perturbation b.metric b.perturbation S₄ U₄ w₄)
  (ha : ∀ i, Convex ℝ (a.atlas.domain i)) (hb : ∀ i, Convex ℝ (b.atlas.domain i))

/-- Marked connections at the two ends as slices. -/
def slices (_ : CylinderCobordism a.metric a.perturbation b.metric b.perturbation S₄ U₄ w₄)
    (ha : ∀ i, Convex ℝ (a.atlas.domain i)) (hb : ∀ i, Convex ℝ (b.atlas.domain i))
    (α : MarkedConnection a.atlas U w) (β : MarkedConnection b.atlas U' w') :
    Fin 1 ⊕ Fin 1 → BifoldSlice :=
  Sum.elim (fun _ => markedSlice a.metric a.isOriented ha α)
    fun _ => markedSlice b.metric b.isOriented hb β

variable {α : MarkedConnection a.atlas U w} {β : MarkedConnection b.atlas U' w'}
  {c : MarkedConnection X.atlas U₄ w₄}

/-- **The ends of the cobordism** with the bundle of a marked connection. -/
def bifoldEnds (hα : X.left.IsAsymptotic c α (Iic (-1))) (hβ : X.right.IsAsymptotic c β (Ici 2)) :
    BifoldEnds X.metric c.bundle (X.slices ha hb α β) (Sum.elim (fun _ => -1) fun _ => 1)
      (Sum.elim (fun _ => 0) fun _ => 1) where
  collar
    | .inl _ => id
    | .inr _ => id
  index
    | .inl _ => X.left.index
    | .inr _ => X.right.index
  isPiece
    | .inl _ => setOf_lt_neg.symm ▸ X.left.isPiece isOpen_Iio
    | .inr _ => setOf_lt.symm ▸ X.right.isPiece isOpen_Ioi
  isPullBack
    | .inl _ => setOf_lt_neg.symm ▸ hα.1
    | .inr _ => setOf_lt.symm ▸ hβ.1
  sign_mul_self
    | .inl _ => by simp
    | .inr _ => by simp
  disjoint := by
    have h : Disjoint (id '' {p : ℝ × M | 0 < -1 * p.1}) (id '' {p : ℝ × M | 1 < 1 * p.1}) := by
      rw [image_id, image_id, disjoint_left]
      intro p (hp : 0 < -1 * p.1) (hp' : 1 < 1 * p.1)
      linarith
    rintro (i | i) (j | j) hij
    exacts [(hij (congrArg _ (Subsingleton.elim i j))).elim, h, h.symm,
      (hij (congrArg _ (Subsingleton.elim i j))).elim]
  isClosed := by
    rintro (i | i) r h
    all_goals
      refine (congrArg IsClosed (image_id _)).mpr (isClosed_le continuous_const ?_)
      exact continuous_const.mul continuous_fst
  isCompact {δ} hδ := by
    refine ((isCompact_Icc (a := -δ) (b := 1 + δ)).prod
      (isCompact_univ (X := M))).of_isClosed_subset (isOpen_iUnion fun e => ?_).isClosed_compl
        fun p hp => ⟨⟨not_lt.1 fun h => hp (mem_iUnion.2 ⟨.inl 0, p, ?_, rfl⟩),
          not_lt.1 fun h => hp (mem_iUnion.2 ⟨.inr 0, p, ?_, rfl⟩)⟩, trivial⟩
    · rcases e with i | i
      all_goals
        refine (congrArg IsOpen (image_id _)).mpr (isOpen_lt continuous_const ?_)
        exact continuous_const.mul continuous_fst
    · show 0 + δ < -1 * p.1
      linarith
    · show 1 + δ < 1 * p.1
      linarith

variable (α β)

/-- The terms of the equation on the two ends. -/
def endTerm : ∀ e, ℝ → FrameOneForm (X.slices ha hb α β e).atlas →
    FrameOneForm (X.slices ha hb α β e).atlas
  | .inl _ => fun t => X.leftEnd.term a.metric a.perturbation α.spin (-t)
  | .inr _ => fun t => X.rightEnd.term b.metric b.perturbation β.spin (t - 1)

/-- Two connections at the two ends. -/
def endForm (α₁ : FrameOneForm a.atlas) (β₁ : FrameOneForm b.atlas) :
    ∀ e, FrameOneForm (X.slices ha hb α β e).atlas
  | .inl _ => α₁
  | .inr _ => β₁

variable {α β}

/-- The points between the ends. -/
theorem fst_mem_Icc_iff (hα : X.left.IsAsymptotic c α (Iic (-1)))
    (hβ : X.right.IsAsymptotic c β (Ici 2)) {p : ℝ × M} : p.1 ∈ Icc 0 1 ↔
      ∀ e (q : ℝ × (X.slices ha hb α β e).Space), (Sum.elim (fun _ => 0) fun _ => 1 : _ → ℝ) e <
        (Sum.elim (fun _ => -1) fun _ => 1 : _ → ℝ) e * q.1 →
          p ≠ (X.bifoldEnds ha hb hα hβ).collar e q := by
  refine ⟨fun h => ?_, fun h => ⟨not_lt.1 fun h' => h (.inl 0) p ?_ rfl,
    not_lt.1 fun h' => h (.inr 0) p ?_ rfl⟩⟩
  · rintro (j | j) q hq (rfl : p = q)
    · linarith [h.1, show 0 < -1 * p.1 from hq]
    · linarith [h.2, show 1 < 1 * p.1 from hq]
  · show 0 < -1 * p.1
    linarith
  · show 1 < 1 * p.1
    linarith

/-- The times on the ends. -/
theorem forall_times_iff {p : Fin 1 ⊕ Fin 1 → ℝ → Prop} :
    (∀ e t, (Sum.elim (fun _ => 0) fun _ => 1 : _ → ℝ) e <
      (Sum.elim (fun _ => -1) fun _ => 1 : _ → ℝ) e * t → p e t) ↔
        (∀ t < 0, p (.inl 0) t) ∧ ∀ t > 1, p (.inr 0) t := by
  refine ⟨fun h => ⟨fun t ht => h (.inl 0) t ?_, fun t ht => h (.inr 0) t ?_⟩, ?_⟩
  · show 0 < -1 * t
    linarith
  · show 1 < 1 * t
    linarith
  · rintro ⟨h, h'⟩ (i | i) t ht
    · exact Subsingleton.elim 0 i ▸ h t (by linarith [show 0 < -1 * t from ht])
    · exact Subsingleton.elim 0 i ▸ h' t (by linarith [show 1 < 1 * t from ht])

/-- Exponential decay on both ends. -/
theorem forall_isExpSmall_iff {f : ∀ e, ℝ → FramePair (X.slices ha hb α β e).atlas} :
    (∀ e, IsExpSmall {t | (Sum.elim (fun _ => 0) fun _ => 1 : _ → ℝ) e + 1 ≤
      (Sum.elim (fun _ => -1) fun _ => 1 : _ → ℝ) e * t} (f e)) ↔
        IsExpSmall (Iic (-1)) (f (.inl 0)) ∧ IsExpSmall (Ici 2) (f (.inr 0)) := by
  have h1 : {t : ℝ | 0 + 1 ≤ -1 * t} = Iic (-1) :=
    Set.ext fun t => ⟨fun (h : 0 + 1 ≤ -1 * t) => show t ≤ -1 by linarith,
      fun (h : t ≤ -1) => show 0 + 1 ≤ -1 * t by linarith⟩
  have h2 : {t : ℝ | 1 + 1 ≤ 1 * t} = Ici 2 :=
    Set.ext fun t => ⟨fun (h : 1 + 1 ≤ 1 * t) => show 2 ≤ t by linarith,
      fun (h : 2 ≤ t) => show 1 + 1 ≤ 1 * t by linarith⟩
  rw [← h1, ← h2]
  refine ⟨fun h => ⟨h _, h _⟩, ?_⟩
  rintro ⟨h, h'⟩ (i | i)
  exacts [Subsingleton.elim 0 i ▸ h, Subsingleton.elim 0 i ▸ h']

/-- **Instantons** on the bundle of a marked connection. -/
theorem isInstanton_withForm_iff (hα : X.left.IsAsymptotic c α (Iic (-1)))
    (hβ : X.right.IsAsymptotic c β (Ici 2)) (B : {B // c.bundle.IsConnection B})
    (α₁ : {A // α.bundle.IsConnection A}) (β₁ : {A // β.bundle.IsConnection A}) :
    X.IsInstanton (c.withForm B, α.withForm α₁, β.withForm β₁) ↔
      (α₁.1 ∈ criticalForms a.metric a.perturbation α.spin ∧
        β₁.1 ∈ criticalForms b.metric b.perturbation β.spin) ∧
        (X.bifoldEnds ha hb hα hβ).Solves (X.endTerm ha hb α β) B.1 ∧
          (X.bifoldEnds ha hb hα hβ).TendsTo B.1 (X.endForm ha hb α β α₁.1 β₁.1) 1 := by
  have h1 : (X.bifoldEnds ha hb hα hβ).TendsTo B.1 (X.endForm ha hb α β α₁.1 β₁.1) 1 ↔
      X.left.IsAsymptotic (c.withForm B) (α.withForm α₁) (Iic (-1)) ∧
        X.right.IsAsymptotic (c.withForm B) (β.withForm β₁) (Ici 2) :=
    (X.forall_isExpSmall_iff ha hb).trans ⟨fun h => ⟨⟨hα.1, hα.2.1, hα.2.2.1, h.1⟩, hβ.1, hβ.2.1,
      hβ.2.2.1, h.2⟩, fun h => ⟨h.1.2.2.2, h.2.2.2.2⟩⟩
  have h2 : (X.bifoldEnds ha hb hα hβ).Solves (X.endTerm ha hb α β) B.1 ↔
      (∀ i, ∀ z ∈ X.atlas.domain i, (X.atlas.chart i z).1 ∈ Icc 0 1 → ∀ μ ν,
        selfDualPart X.metric (curvature B.1) i z μ ν = 0) ∧
      X.left.SolvesEquation a.perturbation X.leftPerturbation (fun t => -t - X.leftCollar)
        (c.withForm B) (α.withForm α₁) ∧ X.right.SolvesEquation b.perturbation X.rightPerturbation
          (fun t => t - 1 - X.rightCollar) (c.withForm B) (β.withForm β₁) :=
    and_congr (forall₃_congr fun i z _ => imp_congr_left (X.fst_mem_Icc_iff ha hb hα hβ).symm)
      (forall_times_iff.trans (and_congr ⟨fun h i t ht => h t ht i, fun h t ht i => h i t ht⟩
        ⟨fun h i t ht => h t ht i, fun h t ht i => h i t ht⟩))
  rw [IsInstanton, h1, h2]
  exact ⟨fun ⟨h3, h4, h5, h6, h7⟩ => ⟨⟨h3, h4⟩, h7, h5, h6⟩,
    fun ⟨⟨h3, h4⟩, h7, h5, h6⟩ => ⟨h3, h4, h5, h6, h7⟩⟩

section SliceTerm

open FurtherProofs.Orbifold (SliceTerm)

attribute [local instance] borel

local instance : BorelSpace M := ⟨rfl⟩

/-- Terms on the slices at the two ends. -/
def sliceTerm (T : SliceTerm (markedSlice a.metric a.isOriented ha α).quaternions)
    (T' : SliceTerm (markedSlice b.metric b.isOriented hb β).quaternions) :
    ∀ e, SliceTerm (X.slices ha hb α β e).quaternions
  | .inl _ => T
  | .inr _ => T'

end SliceTerm

end InstantonWeb.CylinderCobordism
