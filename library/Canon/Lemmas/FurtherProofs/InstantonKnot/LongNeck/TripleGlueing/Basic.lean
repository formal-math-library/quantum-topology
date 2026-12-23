/-
Operators which are glued in one long neck after the other.
-/
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.Exhausting
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.ThreePieces
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.BorderedCuts
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.CompactBorders

/-!
# Unknowns and equations far from the cut

* `FurtherProofs.InstantonKnot.LongNeck.isFar_together`: further unknowns and equations which live
  before the neck do not see the place of the cut.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter MeasureTheory

attribute [local instance 10000] NormedAddCommGroup.toSeminormedAddCommGroup
  SeminormedAddCommGroup.toAddCommGroup AddCommGroup.toAddCommMonoid
  NormedSpace.toModule DivisionSemiring.toSemiring NormedField.toField
  NontriviallyNormedField.toNormedField NormedShortcuts.continuousAdd
  SeminormedAddCommGroup.toIsTopologicalAddGroup
attribute [local instance 5000] NormedShortcuts.prod NormedShortcuts.pi NormedShortcuts.piLp
  NormedShortcuts.linear
  NormedShortcuts.real NormedShortcuts.complex NormedShortcuts.realComplex

noncomputable section

namespace FurtherProofs.InstantonKnot

section OneNeck

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]
  {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {L : Type} [TopologicalSpace L] [ChartedSpace H' L]
  [IsManifold I' ∞ L] [MeasurableSpace L] [BorelSpace L] [BoundarylessManifold I' L]
  [SigmaCompactSpace L] [T2Space L]
  {E'' : Type} [NormedAddCommGroup E''] [NormedSpace ℝ E''] [FiniteDimensional ℝ E'']
  [MeasurableSpace E''] [BorelSpace E''] {H'' : Type} [TopologicalSpace H'']
  {I'' : ModelWithCorners ℝ E'' H''} {R : Type} [TopologicalSpace R] [ChartedSpace H'' R]
  [IsManifold I'' ∞ R] [MeasurableSpace R] [BorelSpace R] [BoundarylessManifold I'' R]
  [SigmaCompactSpace R] [T2Space R] {n : ℕ}
  {T : MetricFrame I M n} {T' : MetricFrame I' L n} {T'' : MetricFrame I'' R n} {s : L → ℝ}
  {s' : R → ℝ} {r : ℝ}
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {F : MetricBundle T V} {F' : MetricBundle T' V} {F'' : MetricBundle T'' V}
  {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {p q p' q' : ℕ}
  {S' : F'.jets × (Fin p → ℝ) →L[ℝ] Lp W 2 T'.volume × (Fin q → ℝ)}
  {S'' : F''.jets × (Fin p' → ℝ) →L[ℝ] Lp W 2 T''.volume × (Fin q' → ℝ)} {K : Set L} {K' : Set R}

omit [BoundarylessManifold I' L] [SigmaCompactSpace L] [T2Space L] in
/-- The equations do not see what happens elsewhere. -/
private theorem LivesIn.snd_eq (h : LivesIn K S') {U : Set L}
    (hK : ∀ x ∈ K, x ∈ U) {J J' : F'.jets} (hJ : J - J' ∈ F'.supportedJets Uᶜ) :
    (S' (J, 0)).2 = (S' (J', 0)).2 := by
  have h1 := (h.mono hK).apply_eq_zero _ hJ
  rw [← sub_zero (0 : Fin p → ℝ), ← Prod.mk_sub_mk, map_sub, Prod.snd_sub] at h1
  exact sub_eq_zero.1 h1

namespace LongNeck

variable (X : LongNeck T' s T'' s' T r) (hL : F'.IsIdentification F X.left)
  (hR : F''.IsIdentification F X.right)

/-- Functions which live before the neck do not change when they are glued and cut off. -/
private theorem cutF_glueF_eq {w : Lp W 2 T'.volume × Lp W 2 T''.volume}
    (hw : ∀ᵐ x ∂T'.volume, x ∉ {x | s x < r / 2} → w.1 x = 0)
    (hw' : ∀ᵐ x ∂T''.volume, x ∉ {x | s' x < r / 2} → w.2 x = 0) :
    (X.pieces W hL hR).cutF ((X.pieces W hL hR).glueF w) = w := by
  have h1 (x) (hx : s x < r / 2) := (X.eventuallyEq_one hx).self_of_nhds
  have h1' (x) (hx : s' x < r / 2) := (X.swap.eventuallyEq_one hx).self_of_nhds
  refine Prod.ext ?_ ?_
  · refine (map_add (X.isSharedCutoff.cutLp W) _ _).trans (Eq.trans (congrArg₂ (· + ·)
      (X.isSharedCutoff.cutLp_cutLp_symm h1 hw) (X.swap.isSharedCutoff.cutLp_cutLp_symm_eq_zero
        X.isSharedCutoff (fun y => (add_comm _ _).trans (X.neckLeft_sq_add y)) h1' hw')) ?_)
    exact add_zero _
  · refine (map_add (X.swap.isSharedCutoff.cutLp W) _ _).trans (Eq.trans (congrArg₂ (· + ·)
      (X.isSharedCutoff.cutLp_cutLp_symm_eq_zero X.swap.isSharedCutoff X.neckLeft_sq_add h1 hw)
        (X.swap.isSharedCutoff.cutLp_cutLp_symm h1' hw')) ?_)
    exact zero_add _

/-- Glueing and cutting does not change sections before the neck. -/
private theorem cut_glue_fst_sub_mem (v : F'.jets × F''.jets) :
    ((X.pieces W hL hR).cut ((X.pieces W hL hR).glue v)).1 - v.1 ∈
      F'.supportedJets {x | s x < r / 2}ᶜ := by
  have h := X.swap.cut_glue_sub_mem' (W := W) hR hL v.swap
  rwa [X.pieces_swap W] at h

variable (hS' : LivesIn K S') (hS'' : LivesIn K' S'') (hK : ∀ x ∈ K, s x < r / 2)
  (hK' : ∀ x ∈ K', s' x < r / 2)
include hS' hS'' hK hK'

/-- Further unknowns which live before the neck do not see the place of the cut. -/
private theorem cutF_glueF_together (u : Fin (p + p') → ℝ) :
    (X.pieces W hL hR).cutF ((X.pieces W hL hR).glueF (together S' S'' (0, u)).1) =
      (together S' S'' (0, u)).1 := by
  obtain ⟨⟨a, b⟩, rfl⟩ := (append p p').surjective u
  rw [together_apply]
  exact X.cutF_glueF_eq hL hR ((hS'.ae_eq_zero a).mono fun x h hx => h fun hxK => hx (hK x hxK))
    ((hS''.ae_eq_zero b).mono fun x h hx => h fun hxK => hx (hK' x hxK))

/-- Further equations which live before the neck do not see the place of the cut. -/
private theorem together_cut_glue (v : F'.jets × F''.jets) :
    (together S' S'' ((X.pieces W hL hR).cut ((X.pieces W hL hR).glue v), 0)).2 =
      (together S' S'' (v, 0)).2 := by
  rw [together_zero_snd, together_zero_snd]
  exact congrArg (append q q') (Prod.ext (hS'.snd_eq hK (X.cut_glue_fst_sub_mem hL hR v))
    (hS''.snd_eq hK' (X.cut_glue_sub_mem' hL hR v)))

/-- Further unknowns and equations which live before the neck do not see the place of the cut. -/
theorem isFar_together : (X.pieces W hL hR).IsFar (together S' S'') 0 where
  norm_cutF_le u := by
    rw [X.cutF_glueF_together hL hR hS' hS'' hK hK', sub_self, norm_zero, zero_mul]
  norm_cut_le v := by
    rw [X.together_cut_glue hL hR hS' hS'' hK hK', sub_self, norm_zero, zero_mul]

end LongNeck

end OneNeck

end FurtherProofs.InstantonKnot
