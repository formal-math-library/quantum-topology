/-
Paths of corner data.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.Builder
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.CutPaths

/-!
# Paths of corner data

A corner is a level with a side and an upper cut for one field; a path of them is a smooth family
over the unit interval.  Any two upper cuts over one level and side are joined by paths.

## Main definitions and results

* `HandleCalculus.Trisect.Corner M`, `HandleCalculus.Trisect.IsCornerPath X φ A B`.
* `HandleCalculus.Trisect.eqvGen_isCornerPath_top`: upper cuts over one side are joined.
-/

noncomputable section

open Set Filter Canon
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Trisect

/-- A level, a function cutting out the side in it, and an upper cut. -/
structure Corner (M : Type*) where
  /-- The level is the zero set of this function. -/
  level : M → ℝ
  /-- The side is where this is negative. -/
  side : M → ℝ
  /-- The upper cut. -/
  upper : M → ℝ

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] {X : M → EuclideanSpace ℝ (Fin 4)} {φ : ℝ → M → M}

/-- The corner is one of the field `X` with the flow `φ`. -/
def Corner.IsOf (A : Corner M) (X : M → EuclideanSpace ℝ (Fin 4)) (φ : ℝ → M → M) : Prop :=
  IsCornerFamily (fun _ : Unit => X) (fun _ => φ) (fun _ => A.level) (fun _ => A.side)
    fun _ => A.upper

/-- A smooth family of corners of one field runs from `A` to `B`. -/
def IsCornerPath (X : M → EuclideanSpace ℝ (Fin 4)) (φ : ℝ → M → M) (A B : Corner M) : Prop :=
  ∃ H N V : ℝ → M → ℝ,
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 4)) 𝓘(ℝ, ℝ) ∞ (fun q : ℝ × M => H q.1 q.2) ∧
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 4)) 𝓘(ℝ, ℝ) ∞ (fun q : ℝ × M => N q.1 q.2) ∧
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 4)) 𝓘(ℝ, ℝ) ∞ (fun q : ℝ × M => V q.1 q.2) ∧
    IsCornerFamily (fun _ : Icc (0 : ℝ) 1 => X) (fun _ => φ) (fun p => H p) (fun p => N p)
      (fun p => V p) ∧
    Corner.mk (H 0) (N 0) (V 0) = A ∧ Corner.mk (H 1) (N 1) (V 1) = B

variable [T2Space M] [CompactSpace M]

/-- Two upper cuts over one level and side are joined by paths of corners. -/
theorem eqvGen_isCornerPath_top {h₀ ν₀ v₀ w₀ : M → ℝ} (hv : (Corner.mk h₀ ν₀ v₀).IsOf X φ)
    (hw : (Corner.mk h₀ ν₀ w₀).IsOf X φ) :
    Relation.EqvGen (IsCornerPath X φ) ⟨h₀, ν₀, v₀⟩ ⟨h₀, ν₀, w₀⟩ := by
  have hf := hv.flow ()
  have hh : IsFlowCut X h₀ := hv.cut_level.isFlowCut ()
  have hν : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ ν₀ := hv.rated_side.contMDiff ()
  have hzero : ∀ x, X x = 0 → (w₀ x < 0 ↔ v₀ x < 0) := fun x hx => by
    obtain ⟨i, hi⟩ := hf.isLinearZero x hx
    exact (hw.top_neg_iff () x i hi).trans (hv.top_neg_iff () x i hi).symm
  have hA : IsCompact {x | h₀ x = 0 ∧ 0 ≤ ν₀ x} :=
    ((isClosed_eq hh.contMDiff.continuous continuous_const).inter
      (isClosed_le continuous_const hν.continuous)).isCompact
  have hgen : Relation.EqvGen (IsCutPath X {x | h₀ x = 0 ∧ 0 ≤ ν₀ x}) v₀ w₀ :=
      eqvGen_isCutPath hf (hv.cut_top.isFlowCut ()) (hw.cut_top.isFlowCut ()) hzero hA
      (fun x hx => hv.top_pos () x hx.1 hx.2) fun x hx => hw.top_pos () x hx.1 hx.2
  suffices key : ((∀ q i, IsLinearZero X q i → (v₀ q < 0 ↔ i ≤ 2)) ↔
      ∀ q i, IsLinearZero X q i → (w₀ q < 0 ↔ i ≤ 2)) ∧
      ((∀ q i, IsLinearZero X q i → (v₀ q < 0 ↔ i ≤ 2)) →
        Relation.EqvGen (IsCornerPath X φ) ⟨h₀, ν₀, v₀⟩ ⟨h₀, ν₀, w₀⟩) from
    key.2 (hv.top_neg_iff ())
  have hlevel : ∀ q i, IsLinearZero X q i → (h₀ q < 0 ↔ i ≤ 1) := hv.level_neg_iff ()
  have hindep : ∀ x, h₀ x = 0 → ν₀ x = 0 → LinearIndependent ℝ
      ![differential (𝓡 4) 𝓘(ℝ, ℝ) h₀ x, differential (𝓡 4) 𝓘(ℝ, ℝ) ν₀ x] := hv.indep ()
  clear hv hw hzero
  induction hgen with
  | rel a b hab =>
    obtain ⟨H, hH, hHcut, hHz, hHA, rfl, rfl⟩ := hab
    have hp : ∀ (p : Icc (0 : ℝ) 1) q i, IsLinearZero X q i → (H p q < 0 ↔ H 0 q < 0) :=
      fun p q i hq => hHz p q hq.field_eq_zero
    refine ⟨forall₃_congr fun q i hq => by rw [hp ⟨1, by simp⟩ q i hq], fun hlow => ?_⟩
    exact .rel _ _ ⟨fun _ => h₀, fun _ => ν₀, H, hh.contMDiff.comp contMDiff_snd,
      hν.comp contMDiff_snd, hH,
      { flow := fun _ => hf
        cut_level := isCutFamily_const hf.contMDiff_field hh
        rated_side := isRatedFamily_const hf.contMDiff_field hν
        cut_top := hHcut
        level_neg_iff := fun _ => hlevel
        top_neg_iff := fun p q i hq => (hp p q i hq).trans (hlow q i hq)
        indep := fun _ => hindep
        top_pos := fun p x hx hn => hHA p x ⟨hx, hn⟩ }, rfl, rfl⟩
  | refl a => exact ⟨Iff.rfl, fun _ => .refl _⟩
  | symm a b _ ih => exact ⟨ih.1.symm, fun hb => (ih.2 (ih.1.2 hb)).symm _ _⟩
  | trans a b c _ _ ih ih' =>
    exact ⟨ih.1.trans ih'.1, fun ha => (ih.2 ha).trans _ _ _ (ih'.2 (ih.1.1 ha))⟩

end HandleCalculus.Trisect

end
