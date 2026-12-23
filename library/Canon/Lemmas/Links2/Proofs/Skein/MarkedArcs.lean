/-
Framed arcs of a marked surface and their motions.
-/
import Canon.Bridge.Proofs.Skein.Marked.CurveReparam
import Canon.Bridge.Proofs.Skein.Marked.Parts
import Canon.Bridge.Proofs.Skein.Marked.Reparam
import Canon.Lemmas.Links2.Proofs.Skein.MarkedCurvesIsotopy

/-!
# Framed arcs of a marked surface

The proofs on marked surfaces split a system of framed curves of `F × ℝ` into its closed curves and
its arcs, which have their ends over the set `B` of marked points.  Framed arcs are the framed
curves along the official links of the marked surface without closed components, and the motions of
arcs are the isotopies of these links.

## Main results

* `Published2.Links.MarkedArcs.isArcsIn_iff`: framed arcs inside a set.
* `Published2.Links.MarkedArcs.isotopic_iff_exists_moves`: motions of framed arcs.
-/

noncomputable section

open Set Function Canon Canon.Skein Skein Skein.MarkedBridge
open scoped Manifold ContDiff

namespace Published2.Links.MarkedArcs

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] {B : Set F}
  {K : Set (F × ℝ)} {m m' : ℕ} {A A' : Fin m → ℝ → FramedPoint F}

/-- Framed arcs renumbered by `e`, and run backwards where `r` holds. -/
def turn (e : Fin m' → Fin m) (r : Fin m' → Bool) (A : Fin m → ℝ → FramedPoint F) (i : Fin m')
    (t : ℝ) : FramedPoint F :=
  A (e i) (revTime (r i) t)

/-- Turning twice. -/
theorem turn_turn {l : ℕ} (e : Fin m' → Fin m) (r : Fin m' → Bool) (f : Fin l → Fin m')
    (q : Fin l → Bool) : turn f q (turn e r A) = turn (e ∘ f) (fun i => r (f i) ^^ q i) A := by
  funext i t
  show A _ (revTime (r (f i)) (revTime (q i) t)) = A _ (revTime _ t)
  cases hr : r (f i) <;> cases hq : q i <;> simp [revTime, hr, hq]

variable [IsManifold (𝓡∂ 2) ∞ F]

/-- Turned framed arcs are framed arcs inside the same set. -/
theorem _root_.Skein.MarkedBridge.IsArcsIn.turn (h : IsArcsIn B K A) {e : Fin m' → Fin m}
    (he : Injective e) (r : Fin m' → Bool) : IsArcsIn B K (turn e r A) := by
  have hend : ∀ i b, MarkedArcs.turn e r A i (endTime b) = A (e i) (endTime (r i ^^ b)) :=
    fun i b => congrArg (A (e i)) (revTime_endTime _ _)
  have hvel : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1,
      arcVelocity (fun u => (MarkedArcs.turn e r A i u).proj) t =
        turnSign (r i) • arcVelocity (fun u => (A (e i) u).proj) (revTime (r i) t) := by
    intro i t ht
    have hd : HasDerivAt (revTime (r i)) (turnSign (r i)) t := by
      cases r i
      exacts [hasDerivAt_id t, (hasDerivAt_id t).const_sub 1]
    have hA := (Bundle.contMDiff_proj (n := ∞) (IB := thickeningModel)
      (TangentSpace thickeningModel : F × ℝ → Type _)).comp_contMDiffOn (h.smooth (e i))
    have h1 := ((hA.mdifferentiableOn (by simp) _ (revTime_mem (r i) ht)).hasMFDerivWithinAt.comp t
      hd.hasDerivWithinAt.hasFDerivWithinAt.hasMFDerivWithinAt (revTime_mem (r i))).mfderivWithin
        (uniqueDiffOn_Icc zero_lt_one t ht).uniqueMDiffWithinAt
    let D : ℝ →L[ℝ] Vec3 := mfderivWithin 𝓘(ℝ) thickeningModel (fun u => (A (e i) u).proj)
      (Icc 0 1) (revTime (r i) t)
    refine (DFunLike.congr_fun h1 (1 : ℝ)).trans ?_
    show D ((1 : ℝ) • turnSign (r i)) = turnSign (r i) • D 1
    rw [one_smul, ← map_smul, smul_eq_mul, mul_one]
  refine ⟨fun i => (h.smooth (e i)).comp (contDiff_revTime _).contMDiff.contMDiffOn (revTime_mem _),
    fun i j s hs t ht q => ?_, fun i t ht => h.mem _ _ (revTime_mem _ ht), fun i t ht => ?_,
    fun i b => ?_, fun i b => ?_, fun i b => ?_, fun i t ht => ?_, fun i b => ?_⟩
  · obtain ⟨h1, h2⟩ := h.injective _ _ _ (revTime_mem _ hs) _ (revTime_mem _ ht) q
    obtain rfl := he h1
    refine ⟨rfl, ?_⟩
    cases hr : r i <;> simpa [revTime, hr] using h2
  · refine h.interior _ _ ?_
    cases r i
    exacts [ht, ⟨sub_pos.2 ht.2, sub_lt_self _ ht.1⟩]
  · rw [hend]
    exact h.end_boundary _ _
  · rw [hend]
    exact h.end_mem _ _
  · rw [hvel i _ (endTime_mem b), revTime_endTime]
    exact mul_ne_zero (turnSign_ne_zero _) (h.transverse _ _)
  · rw [hvel i t ht]
    exact linearIndependent_smul_left (h.independent _ _ (revTime_mem _ ht)) (turnSign_ne_zero _)
  · rw [hend]
    exact h.vertical _ _

/-- Turned motions. -/
theorem eqvGen_arcMove_turn (h : Relation.EqvGen (ArcMove B K) A A') {e : Fin m' → Fin m}
    (he : Injective e) (r : Fin m' → Bool) :
    Relation.EqvGen (ArcMove B K) (turn e r A) (turn e r A') := by
  induction h with
  | rel x y h =>
    obtain ⟨Ψ, hΨ, hin, h0, h1⟩ := h
    refine .rel _ _ ⟨fun i p => Ψ (e i) (p.1, revTime (r i) p.2), fun i => ?_,
      fun s hs => (hin s hs).turn he r, fun i t ht => h0 _ _ (revTime_mem _ ht),
      fun i t ht => h1 _ _ (revTime_mem _ ht)⟩
    exact (hΨ (e i)).comp (contDiff_fst.prodMk
      ((contDiff_revTime (r i)).comp contDiff_snd)).contMDiff.contMDiffOn
        fun p hp => ⟨hp.1, revTime_mem _ hp.2⟩
  | refl x => exact .refl _
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih ih' => exact ih.trans _ _ _ ih'

/-- Framed arcs inside a set as a system of framed curves without closed ones. -/
def curves (h : IsArcsIn B K A) : MarkedCurves F B :=
  ⟨0, m, Fin.elim0, A, isMarkedCurves_of_parts (K := ∅) (empty_disjoint K) (fun _ => False.elim)
    ⟨⟨finZeroElim, finZeroElim, finZeroElim, finZeroElim⟩, finZeroElim⟩ h⟩

/-- **Isotopic framed curves have arcs which are joined by motions**, after some of them are
renumbered and run backwards. -/
theorem exists_moves_of_isIsotopic {T T' : MarkedCurves F B} (h : T.IsIsotopic T') :
    ∃ (e : Fin T.numArcs ≃ Fin T'.numArcs) (r : Fin T.numArcs → Bool),
      Relation.EqvGen (ArcMove B univ) T.arc (turn e r T'.arc) := by
  induction h with
  | rel T T' h =>
    obtain ⟨e, r, _, _, Φ, Ψ, -, hΨ, hin, -, h0, -, h1⟩ := h
    refine ⟨e, r, .rel _ _ ⟨Ψ, fun i => (hΨ i).mono (prod_mono_left (subset_univ _)),
      fun s _ => ?_, h0, h1⟩⟩
    have h := hin s
    exact ⟨h.smooth, h.injective, fun _ _ _ => mem_univ _, h.arc_interior, h.end_boundary,
      h.end_mem, h.transverse, h.independent, h.vertical⟩
  | refl T => exact ⟨.refl _, fun _ => false, .refl _⟩
  | symm T T' _ ih =>
    obtain ⟨e, r, h⟩ := ih
    refine ⟨e.symm, r ∘ e.symm, ?_⟩
    have := eqvGen_arcMove_turn h.symm e.symm.injective (r ∘ e.symm)
    simp only [turn_turn, Equiv.self_comp_symm, comp_apply, Bool.xor_self] at this
    exact this
  | trans T T' T'' _ _ ih ih' =>
    obtain ⟨e, r, h⟩ := ih
    obtain ⟨e', r', h'⟩ := ih'
    refine ⟨e.trans e', fun i => r' (e i) ^^ r i, h.trans _ _ _ ?_⟩
    have := eqvGen_arcMove_turn h' e.injective r
    rwa [turn_turn] at this

variable [T2Space F] [CompactSpace F] (o : ManifoldOrientation (𝓡∂ 2) F) (hB : B.Finite)

include o hB

/-- **Framed arcs inside a set** are the framed curves in this set along the official links of the
marked surface which have no closed components. -/
theorem isArcsIn_iff : IsArcsIn B K A ↔
    (∃ (h : IsMarkedCurves B Fin.elim0 A) (L : MarkedLink (𝓡∂ 2) B),
      MarkedCurves.IsAlong ⟨0, m, Fin.elim0, A, h⟩ L) ∧
    ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, (A i t).proj ∈ K := by
  refine ⟨fun h => ⟨⟨(curves h).isMarkedCurves, MarkedCurves.exists_isAlong o hB _⟩, h.mem⟩, ?_⟩
  rintro ⟨⟨h, -⟩, hK⟩
  exact ⟨h.smooth, h.injective, hK, h.arc_interior, h.end_boundary, h.end_mem, h.transverse,
    h.independent, h.vertical⟩

/-- **Motions of framed arcs are isotopies of links.**  The official links along two systems of
framed arcs are isotopic exactly when motions lead from the arcs of the first to those of the
second, renumbered and some of them run backwards. -/
theorem isotopic_iff_exists_moves (hA : IsArcsIn B univ A) (hA' : IsArcsIn B univ A')
    {L L' : MarkedLink (𝓡∂ 2) B} (h : MarkedCurves.IsAlong (curves hA) L)
    (h' : MarkedCurves.IsAlong (curves hA') L') :
    Relation.EqvGen MarkedLink.IsotopicB L L' ↔
      ∃ (e : Equiv.Perm (Fin m)) (r : Fin m → Bool),
        Relation.EqvGen (ArcMove B univ) A (turn e r A') := by
  rw [← MarkedCurves.isIsotopic_iff o hB h h']
  refine ⟨exists_moves_of_isIsotopic, ?_⟩
  rintro ⟨e, r, hm⟩
  have ht := hA'.turn e.injective r
  refine (isIsotopic_of_moves (empty_disjoint univ) (fun _ => False.elim)
    ⟨⟨finZeroElim, finZeroElim, finZeroElim, finZeroElim⟩, finZeroElim⟩ hA
    (curves hA).isMarkedCurves (curves ht).isMarkedCurves (.refl _) hm).trans _ _ _ ?_
  refine .rel _ _ ⟨e, r, .refl _, finZeroElim, fun i p => (curves ht).loop i p.2,
    fun i p => turn e r A' i p.2, finZeroElim, fun i => ?_, fun _ => (curves ht).isMarkedCurves,
    finZeroElim, fun _ _ _ => rfl, finZeroElim, fun _ _ _ => rfl⟩
  exact (ht.smooth i).comp contDiff_snd.contMDiff.contMDiffOn fun p hp => hp.2

end Published2.Links.MarkedArcs
