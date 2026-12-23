/-
Perturbations of the equation of anti-self-duality which are sliced along a long neck.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.ClosedNecks
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.StretchedFamilies
import Canon.Lemmas.FurtherProofs.InstantonKnot.UniqueContinuation.SlicedAlong
import Canon.Lemmas.FurtherProofs.InstantonKnot.UniqueContinuation.TimeChange

/-!
# Terms which are sliced along a long neck

Let the ends of two four-manifolds be joined in a long neck, and let perturbations on both of them
only depend on the slices of products.  Then the perturbation on the whole only depends on the
slices of products, and the components of the neck are among these.

## Main result

* `FurtherProofs.InstantonKnot.LongNeck.JoinsEnds.exists_isSlicedAlong`: the theorem.
-/

open scoped Manifold ContDiff
open Set Manifold
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- The metric of the given frames. -/
private theorem MetricFrame.stretch_one {n : ℕ} (T : MetricFrame I M n) : T.stretch 1 = T := by
  have h1 : (T.stretch 1).frame = T.frame := funext₂ fun i x => by
    show ∑ j, (1 : Matrix (Fin n) (Fin n) ℝ) i j • T.frame j x = T.frame i x
    simp [Matrix.one_apply, ite_smul]
  unfold MetricFrame.stretch at h1 ⊢
  congr 1

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M]
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [MeasurableSpace E₁] [BorelSpace E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} {L : Type*} [TopologicalSpace L] [ChartedSpace H₁ L]
  [IsManifold I₁ ∞ L] [MeasurableSpace L] [BorelSpace L] [SigmaCompactSpace L] [T2Space L]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  [MeasurableSpace E₂] [BorelSpace E₂] {H₂ : Type*} [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂} {R : Type*} [TopologicalSpace R] [ChartedSpace H₂ R]
  [IsManifold I₂ ∞ R] [MeasurableSpace R] [BorelSpace R] [SigmaCompactSpace R] [T2Space R]
  {T : MetricFrame I M 4} {T' : MetricFrame I₁ L 4} {T'' : MetricFrame I₂ R 4} {s s₀ : L → ℝ}
  {s' s₀' : R → ℝ} {r a : ℝ} {F : QuaternionBundle T} {F' : QuaternionBundle T'}
  {F'' : QuaternionBundle T''} {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {η : Type} {κ κ' : Type*} {K : η → SliceDatum J}
  [∀ k, ConnectedSpace (K k).Slice] {N : κ → SliceDatum J} {N' : κ' → SliceDatum J} {ε : κ → ℝ}
  {ε' : κ' → ℝ}

namespace LongNeck

/-- **Glued perturbations are sliced along the neck** if they are sliced on the halves.  The neck
`Y` is the part of `X` from the time `a` on. -/
theorem JoinsEnds.exists_isSlicedAlong {X : LongNeck T' s₀ T'' s₀' T (r + a)}
    {W' : F'.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε)}
    {W'' : F''.Ends (Sum.elim K N') (Sum.elim (fun _ => -1) ε')}
    {W : F.Ends (Sum.elim N N') (Sum.elim ε ε')} (hX : X.JoinsEnds F W' W'')
    (hW : X.HasOuterEnds W' W'' W) (hr : 0 < r) (ha : 0 < a)
    (hs : IsEndTime (fun k => ((W'.late ha.le).toEnd (.inl k)).toEnd) s)
    (hs' : IsEndTime (fun k => ((W''.late ha.le).toEnd (.inl k)).toEnd) s')
    {Y : LongNeck T' s T'' s' T r} (hY : Y = X.later hr ha.le
      (hX.isEndTime_left.isLaterTime ha hs) (hX.isEndTime_right.isLaterTime ha hs')
        hs.toIsNeckTime hs'.toIsNeckTime)
    {P : Perturbation F} {P' : Perturbation F'} {P'' : Perturbation F''}
    (h : Y.IsGluedProblem ((P.family (Unit × Unit)).problem fun _ _ => ((), ()))
      ((P'.family Unit).problem fun _ _ => ()) ((P''.family Unit).problem fun _ _ => ()))
    {R₁ : ℝ} (hR₁ : 0 < R₁) (h' : (P'.family Unit).IsSlicedAfter W' 0 R₁)
    (h'' : (P''.family Unit).IsSlicedAfter W'' 0 R₁) (k : η) :
    ∃ c : OpenPartialHomeomorph (ℝ × (K k).Slice) M,
      (K k).bundle.toMetricBundle.cylinder.IsIdentification F.toMetricBundle c ∧
      c.source = Ioo (-a) (2 * r + a + 6) ×ˢ univ ∧ F.IsSlicedAlong c P.toFun ∧
      ∀ b, EqOn (Y.neck (W'.late ha.le) b k) c (Y.neck (W'.late ha.le) b k).source := by
  subst hY
  obtain ⟨η', Ω', t', N₁, J', h1, -, h2⟩ := h' ()
  obtain ⟨η'', Ω'', t'', N₂, J'', h3, -, h4⟩ := h'' ()
  obtain ⟨κ₀, Ω, t, S, J₀, h5, h6, h7, -⟩ := hX.exists_isProductSystem hW (G := 1)
    (fun _ _ => rfl) (fun _ _ => rfl) h1 h3
  obtain ⟨i, c, hc, hcs, hcX, hSc, htc, hne⟩ := h7 k
  have h8 : F.IsSliced Ω t S P.toFun := by
    have h9 := h6 (agreesOnHalf_of_isLaterTime (hX.isEndTime_left.isLaterTime ha hs) hr
      fun hA hA' hx => h.left.term_eq ((), ()) hA hA' hx)
      (agreesOnHalf_of_isLaterTime (X := X.swap) (hX.isEndTime_right.isLaterTime ha hs') hr
        fun hA hA' hx => h.right.term_eq ((), ()) hA hA' hx) h2 h4
    exact P.family_term ((), ()) ▸ h9
  refine ⟨(translate (K k).Slice a).trans c,
    ((K k).bundle.isIdentification_translate a).trans hc, ?_,
    ⟨κ₀, Ω, fun i x => t i x + -a, S, _, i, (T.stretch_one ▸ h5.toIsProductSystem).congr_time
      fun _ _ _ => rfl, h8.congr_time fun _ _ _ => rfl, ?_, ?_, hne hR₁⟩, fun b p hp => ?_⟩
  · ext p
    refine (and_iff_right (mem_univ p)).trans ?_
    show (p.1 + a, p.2) ∈ c.source ↔ _
    rw [hcs, mem_prod, mem_prod, mem_Ioo, mem_Ioo]
    exact and_congr_left' (and_congr (by constructor <;> intro <;> linarith)
      (by constructor <;> intro <;> linarith))
  · exact hSc.trans (inter_univ _).symm
  · intro p hp
    have hp : (p.1 + a, p.2) ∈ c.source := hp.2
    show t i (c (p.1 + a, p.2)) + -a = p.1
    rw [htc, c.left_inv hp, add_neg_cancel_right]
  · have h9 : (W'.endAt (.inl k)).map (p.1 + 1 * a, p.2) ∈ X.left.source := hp.1.2.1
    have h10 : 0 < 1 * p.1 := (((W'.late ha.le).endAt (.inl k)).mem_source_map p).1 hp.1.1
    have h11 : (p.1 + 1 * a, p.2) ∈ ((W'.endAt (.inl k)).map.trans X.left).source :=
      ⟨((W'.endAt (.inl k)).mem_source_map _).2 (show 0 < 1 * (p.1 + 1 * a) by linarith), h9⟩
    exact (hcX.apply_eq h11).symm.trans (congrArg (fun b => c (p.1 + b, p.2)) (one_mul a))

end LongNeck

end FurtherProofs.InstantonKnot
