/-
Loops round a flat row of strands and links that narrow at a level.
-/
import Canon.Bridge.Proofs.Export.Skein.PlanarNegligible

/-!
# Loops round a row and narrow links

A polynomial threaded along a loop round a flat row of strands in a box of a 3-manifold multiplies
the class of the link by a number, up to links that are narrow: near some level of the box they
consist of two vertical strands less than the row.

## Main definitions and results

* `FurtherNotions.FlatCrossing.IsNarrow φ C k L`
* `FurtherNotions.FlatCrossing.exists_threadEach_sub_smul_mem`
-/

noncomputable section

open Set Function Bundle
open Canon (FramedLink ManifoldOrientation SkeinModule)
open Canon.Skein (IsPositiveEmbedding modelBox)
open Canon.Skein.BoxAlgebra (IsPlanarOver offBox)
open Canon.Skein.Encircling
open Canon.Skein.LineKink (Space framed)
open scoped Manifold ContDiff

namespace FurtherNotions.FlatCrossing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {φ : Space → M} {C : Set (TangentBundle I M)}

/-- Outside the box of the coordinates `φ` the link has the framed points `C`, and near some level
of the box it consists of `k` vertical lines in the middle plane. -/
def IsNarrow (φ : Space → M) (C : Set (TangentBundle I M)) (k : ℕ) (L : FramedLink I M) : Prop :=
  {z ∈ L.support | z.proj ∉ φ '' modelBox} = C ∧
    ∃ (c w : ℝ) (y : Fin k → ℝ), 0 < w ∧ |c| + w < 1 ∧ Injective y ∧ (∀ j, |y j| < 1) ∧
      ∀ p ∈ modelBox, |p 1 - c| < w → (φ p ∈ L.image ↔ p 2 = 0 ∧ ∃ j, p 0 = y j)

variable [T2Space M] [FiniteDimensional ℝ E] {o : ManifoldOrientation I M} {R : Type*} [CommRing R]
  {A : Rˣ} {k : ℕ} {x : Fin (k + 2) → ℝ}

/-- One loop round a row, beside other loops, multiplies the class by its eigenvalue up to narrow
links. -/
theorem mk_loop_sub_smul_mem (hx : StrictMono x) (hxs : ∀ i, |x i| < 1 / 16)
    (hφ : IsPositiveEmbedding o φ) {τ : Finset ℝ} {l : ℝ} (hl : l ∉ τ) (hl1 : |l| < 1)
    {X X₀ : FramedLink I M} (hX : HoldsInBox φ C (loopedRow x (insert l τ)) X)
    (hX₀ : HoldsInBox φ C (loopedRow x τ) X₀) :
    SkeinModule.mk o R A X - loopEigen A (k + 2) • SkeinModule.mk o R A X₀ ∈
      Submodule.span R (SkeinModule.mk o R A '' {L | IsNarrow φ C k L}) := by
  obtain ⟨ι, _, coef, N, hN⟩ := exists_expands (o := o) (R := R) (A := A) x hx hxs
  obtain ⟨w, hw, hlw, hout⟩ : ∃ w, 0 < w ∧ |l| + w ≤ 1 ∧ ∀ t ∈ τ, w ≤ |t - l| := by
    classical
    set S : Finset ℝ := insert (1 - |l|) (τ.image fun t => |t - l|)
    have hS : S.Nonempty := Finset.insert_nonempty _ _
    refine ⟨S.min' hS, (Finset.lt_min'_iff S hS).2 fun u hu => ?_, ?_, fun t ht =>
      S.min'_le _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ ht))⟩
    · rcases Finset.mem_insert.1 hu with rfl | hu
      · linarith
      · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hu
        exact abs_pos.2 (sub_ne_zero.2 fun h => hl (h ▸ ht))
    · linarith [S.min'_le _ (Finset.mem_insert_self (1 - |l|) (τ.image fun t => |t - l|))]
  set Lo : Set (ℝ × ℝ) := {p ∈ rowLines x | p.2 ≤ l - w}
  set Up : Set (ℝ × ℝ) := {p ∈ rowLines x | l + w ≤ p.2}
  have hrow : Lo ∪ windowLines x l w ∪ Up = rowLines x := by
    ext p
    constructor
    · rintro ((h | h) | h) <;> exact h.1
    · intro h
      rcases le_total p.2 (l - w) with h1 | h1
      · exact .inl (.inl ⟨h, h1⟩)
      rcases le_total (l + w) p.2 with h2 | h2
      · exact .inr ⟨h, h2⟩
      · exact .inl (.inr ⟨h, abs_le.2 ⟨by linarith, by linarith⟩⟩)
  have h1 : HoldsInBox (φ ∘ windowMap l w) (windowRest I φ C x l w Lo Up τ) (loopedRow x {0})
      X := by
    refine HoldsInBox.pullback_window hφ hw hlw (fun p hp => hp.2) (fun p hp => hp.2) (by simp)
      hout ?_
    rwa [hrow, ← loopedRow_eq, Finset.image_singleton, mul_zero, add_zero, Finset.union_comm,
      ← Finset.insert_eq]
  have h0 : HoldsInBox (φ ∘ windowMap l w) (windowRest I φ C x l w Lo Up τ) (loopedRow x ∅) X₀ := by
    refine HoldsInBox.pullback_window hφ hw hlw (fun p hp => hp.2) (fun p hp => hp.2) (by simp)
      hout ?_
    rwa [hrow, ← loopedRow_eq, Finset.image_empty, Finset.union_empty]
  have hpos : IsPositiveEmbedding o (φ ∘ windowMap l w) :=
    (isPositiveEmbedding_planeMap (by simpa using hw)).comp hφ.2.1 hφ.1.injective
      hφ.isOrientationPreserving
  obtain ⟨L', hL', heq⟩ := hN (φ ∘ windowMap l w) hpos _ X X₀ h1 h0
  rw [heq]
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span
    (mem_image_of_mem _ ⟨?_, l + w * (N i).level, w * (N i).width, (N i).middle,
      mul_pos hw (N i).width_pos, ?_, (N i).middle_strictMono.injective,
      fun j => ((N i).abs_middle_lt j).trans (by norm_num), fun p hp hpc => ?_⟩))
  · ext z
    rw [mem_ofPred_eq, (hL' i).2, windowRest, boxRest]
    constructor
    · rintro ⟨(hz | ⟨q, hq, rfl⟩) | ⟨q, hq, rfl⟩, hout⟩
      · exact hz
      · exact absurd (mem_image_of_mem φ hq.1.2) hout
      · exact absurd (mem_image_of_mem φ ((mem_image_windowMap hw hlw).1
          (mem_image_of_mem _ hq.2)).1) hout
    · exact fun hz => ⟨.inl (.inl hz), hX.1.notMem_of_mem_left (mem_image_of_mem _ hz)⟩
  · have h2 := (N i).abs_level_lt
    have h3 := abs_add_le l (w * (N i).level)
    rw [abs_mul, abs_of_pos hw] at h3
    nlinarith
  · have h2 := (N i).abs_level_lt
    have h3 := (N i).width_pos
    have h4 : |p 1 - l| < w := by
      have := abs_sub_le (p 1) (l + w * (N i).level) l
      rw [add_sub_cancel_left, abs_mul, abs_of_pos hw] at this
      nlinarith
    obtain ⟨u, hu, rfl⟩ := (mem_image_windowMap hw hlw).2 ⟨hp, h4⟩
    have e0 : (windowMap l w u) 0 = u 0 := by simp [windowMap]
    have e1 : (windowMap l w u) 1 = l + w * u 1 := by simp [windowMap]
    have e2 : (windowMap l w u) 2 = u 2 := by simp [windowMap]
    have h5 : |u 1 - (N i).level| < (N i).width := by
      rw [e1, show l + w * u 1 - (l + w * (N i).level) = w * (u 1 - (N i).level) by ring, abs_mul,
        abs_of_pos hw] at hpc
      exact lt_of_mul_lt_mul_left hpc hw.le
    rw [e0, e2]
    constructor
    · rintro ⟨z, hz, hzp⟩
      obtain ⟨v, ⟨hv, hv2, -⟩, -⟩ := (hL' i).mem_of_proj hpos.1.injective hz hu hzp
      refine ⟨hv2, ?_⟩
      rcases hv with (hv | hv) | hv
      · have := ((N i).isPlanarTangle_lower.level_mem hv).2
        linarith [(abs_lt.1 h5).1]
      · exact hv.2
      · have := ((N i).isPlanarTangle_upper.level_mem hv).1
        linarith [(abs_lt.1 h5).2]
    · rintro ⟨hu2, j, hj⟩
      exact ⟨_, (hL' i).framed_mem (q := (u, Canon.Skein.vertical))
        ⟨.inl (.inr ⟨h5.le, j, hj⟩), hu2, rfl⟩ hu, rfl⟩

/-- Loops round a row at any levels multiply the class by the power of their eigenvalue, up to
narrow links. -/
theorem mk_loops_sub_smul_mem (hx : StrictMono x) (hxs : ∀ i, |x i| < 1 / 16)
    (hφ : IsPositiveEmbedding o φ) {L₀ : FramedLink I M}
    (h₀ : HoldsInBox φ C (planarLift (rowLines x)) L₀) (τ : Finset ℝ) :
    (∀ t ∈ τ, |t| < 1) → ∀ X : FramedLink I M, HoldsInBox φ C (loopedRow x τ) X →
      SkeinModule.mk o R A X - loopEigen A (k + 2) ^ τ.card • SkeinModule.mk o R A L₀ ∈
        Submodule.span R (SkeinModule.mk o R A '' {L | IsNarrow φ C k L}) := by
  classical
  induction τ using Finset.induction_on with
  | empty =>
    intro _ X hX
    rw [loopedRow_eq] at hX
    simp only [Finset.notMem_empty, iUnion_of_empty, iUnion_empty, union_empty] at hX
    rw [SkeinModule.mk_eq_mk_of_isIsotopic (hX.isIsotopic h₀ rfl)]
    simp
  | insert l τ hl ih =>
    intro hτ X hX
    have hτ' : ∀ t ∈ τ, |t| < 1 := fun t ht => hτ t (Finset.mem_insert_of_mem ht)
    obtain ⟨-, Y, -, hY, -⟩ := h₀.exists_loops A hφ (fun i => (hxs i).trans (by norm_num))
      (T := τ) hτ' (o := o) (R := R)
    have h1 := mk_loop_sub_smul_mem (R := R) (A := A) hx hxs hφ hl
      (hτ l (Finset.mem_insert_self l τ)) hX hY
    have h2 := Submodule.smul_mem _ (loopEigen A (k + 2)) (ih hτ' Y hY)
    have h3 := Submodule.add_mem _ h1 h2
    rwa [smul_sub, smul_smul, sub_add_sub_cancel, ← pow_succ',
      ← Finset.card_insert_of_notMem hl] at h3

/-- **A polynomial threaded along a loop round a row** multiplies the class by the value of the
polynomial at the eigenvalue of one loop, up to narrow links. -/
theorem exists_threadEach_sub_smul_mem [I.Boundaryless] [Nontrivial R] (hx : StrictMono x)
    (hxs : ∀ i, |x i| < 1 / 16) (hφ : IsPositiveEmbedding o φ) {L₀ : FramedLink I M}
    (h₀ : HoldsInBox φ C (planarLift (rowLines x)) L₀) (P : Polynomial R) :
    ∃ (G : FramedLink I M) (i : Fin G.numComponents) (Q : Fin G.numComponents → Polynomial R),
      Q i = P ∧ SkeinModule.threadEach o A G Q -
        P.eval (loopEigen A (k + 2)) • SkeinModule.mk o R A L₀ ∈
          Submodule.span R (SkeinModule.mk o R A '' {L | IsNarrow φ C k L}) := by
  have hlines : lineSet (Finset.univ.image x) = planarLift (rowLines x) := by
    ext q
    simp [lineSet, planarLift, rowLines, eq_comm]
  obtain ⟨G, i, Q, T, N, hQ, hN, hsum⟩ := exists_threadEach_eq_sum (o := o) hφ A
    (fun y hy => by
      obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 hy
      exact (hxs l).trans (by norm_num)) (hlines.symm ▸ h₀) P
  refine ⟨G, i, Q, hQ, ?_⟩
  rw [hsum, Polynomial.eval_eq_sum, Polynomial.sum, Finset.sum_smul, ← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun j _ => ?_
  obtain ⟨hc, hT, hj⟩ := hN j
  rw [hlines] at hj
  have hT' : ∀ t ∈ T j, |t| < 1 := fun t ht => (hT t ht).trans (by norm_num)
  obtain ⟨La, Lr, ha, hr, e⟩ := h₀.exists_loops A hφ (fun i => (hxs i).trans (by norm_num))
    (T := T j) hT' (o := o) (R := R)
  rw [SkeinModule.mk_eq_mk_of_isIsotopic (hj.isIsotopic ha rfl), e, mul_smul, ← smul_sub]
  have h := mk_loops_sub_smul_mem (R := R) (A := A) hx hxs hφ h₀ (T j) hT' Lr hr
  rw [hc] at h
  exact Submodule.smul_mem _ _ h

end FurtherNotions.FlatCrossing

end
