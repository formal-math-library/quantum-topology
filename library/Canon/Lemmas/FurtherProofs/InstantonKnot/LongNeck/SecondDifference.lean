/-
Maps of sections of class `L²_2` over two manifolds which differ by a bilinear and a linear map.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.CutSecondJets
import Canon.Lemmas.FurtherProofs.InstantonKnot.SecondOrder.Polynomial

/-!
# Differences of equations on long necks

Two quadratic first order equations near two base points differ by the product with the difference
of the base points and by a linearised equation at this difference.  If they live on two manifolds
which are partly identified, they are close on sections of class `L²_2` which are cut off, if the
base points are.

## Main definition

* `FurtherProofs.InstantonKnot.secondDifference`: the difference of the equations.

## Main results

* `FurtherProofs.InstantonKnot.exists_norm_secondDifference_le`: its norm.
* `FurtherProofs.InstantonKnot.norm_cutJets_sub_le`: the equations on two manifolds.
-/

open scoped Manifold ContDiff NNReal
open MeasureTheory Set Filter Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot

section General

variable {X X' Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup X']
  [NormedSpace ℝ X'] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z]
  [NormedSpace ℝ Z]

/-- The values of a map to a space of functions. -/
private theorem coeFn_map_sub_add {α : Type*} {m : MeasurableSpace α} {μ : Measure α}
    (L : X →L[ℝ] Lp Z 2 μ) (f g k : X) :
    L (f - (g + k)) =ᵐ[μ] fun x => L f x - (L g x + L k x) := by
  rw [map_sub, map_add]
  filter_upwards [Lp.coeFn_sub (L f) (L g + L k), Lp.coeFn_add (L g) (L k)] with x h1 h2
  rw [h1, Pi.sub_apply, h2, Pi.add_apply]

/-- Bounds of a bilinear map and of a linear map. -/
private theorem exists_norm_map_le (L : Y →L[ℝ] Z) (P : X →L[ℝ] X →L[ℝ] Y) (A : X →L[ℝ] Y)
    (A' : X' →L[ℝ] Y) (t : X →L[ℝ] X') : ∃ c, 0 ≤ c ∧ ∀ x,
      ‖L (P x 0 - (A x + A' (t x)))‖ ≤ c * ‖x‖ ∧ ∀ y z,
        ‖L (P x y - (A x + A' (t x))) - L (P x z - (A x + A' (t x)))‖ ≤ c * ‖x‖ * ‖y - z‖ := by
  refine ⟨‖L‖ * (‖P‖ + ‖A + A' ∘L t‖), by positivity, fun x => ⟨?_, fun y z => ?_⟩⟩
  · rw [map_zero, zero_sub, map_neg, norm_neg, mul_assoc]
    refine L.le_opNorm_of_le (((A + A' ∘L t).le_opNorm x).trans ?_)
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (norm_nonneg P)) (norm_nonneg x)
  · rw [← map_sub, sub_sub_sub_cancel_right, ← map_sub, mul_assoc, mul_assoc]
    refine L.le_opNorm_of_le ((P.le_opNorm₂ x (y - z)).trans ?_)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (norm_nonneg _)) (by positivity)

end General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {n : ℕ} {T : MetricFrame I M n} {V : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {W : Type*} [NormedAddCommGroup W]
  [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] {F : MetricBundle T V} {F' : MetricBundle T W}
  {γ : Fin n → V →L[ℝ] W} {B : V →ₗ[ℝ] V →ₗ[ℝ] W} {N : W →L[ℝ] W} {C : ℝ≥0} {a d v : M → V}
  (h : IsParallelSymbol F F' γ) (hB : IsParallelPairing F F F' B) (hN : IsParallel F' F' N)
  (hC : PropertyP.IsSobolevPiece I T.frame univ C) (ha : F.IsBounded a)

/-- A parallel map of the difference of a product and the linearised equation at `a`. -/
def secondDifference (J K : F.secondJets) : F'.jets :=
  MetricBundle.mapJets hN (MetricBundle.secondProduct hC hB J K -
    (h.secondOperator J + MetricBundle.pairJets hB ha (F.toJet J)))

/-- The difference at smooth sections. -/
theorem coeFn_secondDifference {J K : F.secondJets} (hJ : F.IsSecondJet J.1 d)
    (hK : F.IsSecondJet K.1 v) :
    F'.jetValue (secondDifference h hB hN hC ha J K) =ᵐ[T.volume] fun x =>
      N (B (d x) (v x) - (∑ i, γ i (F.deriv i d x) + B (a x) (d x))) := by
  have h1 : F'.jetValue (h.secondOperator J) =ᵐ[T.volume] fun x => ∑ i, γ i (F.deriv i d x) := by
    rw [h.jetValue_secondOperator]
    exact MetricBundle.IsJet.coeFn_diracOperator (J := F.toJet J) hJ.fst γ
  refine (MetricBundle.coeFn_jetValue_mapJets hN _).trans ?_
  filter_upwards [h1, coeFn_map_sub_add F'.jetValue (MetricBundle.secondProduct hC hB J K)
    (h.secondOperator J) (MetricBundle.pairJets hB ha (F.toJet J)),
    MetricBundle.coeFn_jetValue_secondProduct hC hB J K,
    MetricBundle.coeFn_jetValue_pairJets hB ha (F.toJet J), hJ.fst.fst_ae_eq, hK.fst.fst_ae_eq]
    with x h1 h2 h3 h4 h5 h6
  have h7 : F.jetValue (F.toJet J) x = d x := h5
  have h8 : F.jetValue (F.toJet K) x = v x := h6
  exact congrArg N (h2.trans (congrArg₂ (· - ·) (h3.trans (by rw [h7, h8]))
    (congrArg₂ (· + ·) h1 (h4.trans (congrArg _ h7)))))

/-- **The norm of the difference.** -/
theorem exists_norm_secondDifference_le : ∃ c, 0 ≤ c ∧ ∀ J,
    ‖secondDifference h hB hN hC ha J 0‖ ≤ c * ‖J‖ ∧ ∀ K K',
      ‖secondDifference h hB hN hC ha J K - secondDifference h hB hN hC ha J K'‖ ≤
        c * ‖J‖ * ‖K - K'‖ :=
  exists_norm_map_le (X := F.secondJets) (X' := F.jets) (Y := F'.jets) (Z := F'.jets)
    (MetricBundle.mapJets hN) (MetricBundle.secondProduct hC hB) h.secondOperator
    (MetricBundle.pairJets hB ha) F.toJet

private theorem continuous_secondDifference (J : F.secondJets) :
    Continuous (secondDifference h hB hN hC ha J) :=
  (MetricBundle.mapJets hN).continuous.comp
    ((MetricBundle.secondProduct hC hB J).continuous.sub continuous_const)

section Cut

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {L : Type*} [TopologicalSpace L] [ChartedSpace H' L]
  [IsManifold I' ∞ L] [MeasurableSpace L] [BorelSpace L] [BoundarylessManifold I' L]
  [SigmaCompactSpace L] [T2Space L] {T' : MetricFrame I' L n} {Q : MetricBundle T' V}
  {Q' : MetricBundle T' W} {j : OpenPartialHomeomorph L M} {δ δ' c : ℝ} {χ ρ : L → ℝ}
  {χ' ρ' : M → ℝ}

/-- Maps of sections of class `L²_2` which agree on smooth sections, cut off. -/
private theorem cutJets_sub_eq (hχ : T'.IsSharedCutoff T j δ χ χ')
    (hχ' : T'.IsSharedCutoff T' (.refl L) δ χ χ) (hρ : T'.IsSharedCutoff T j δ' ρ ρ')
    (hc : T.HasHessianBound ρ' c) (hQ : Q.IsIdentification F j) (hQ' : Q'.IsIdentification F' j)
    (hQ'' : Q'.IsIdentification Q' (.refl L)) {A : F.secondJets → F'.jets}
    {A' D : Q.secondJets → Q'.jets} (hA : Continuous A) (hA' : Continuous A') (hD : Continuous D)
    (h : ∀ {w : M → V} {J : F.secondJets}, F.IsSecondJet J.1 w → ∀ᵐ x ∂T'.volume, χ x ≠ 0 →
      F'.jetValue (A J) (j x) - Q'.jetValue (A' (hρ.cutSecondJets hc hQ J)) x =
        Q'.jetValue (D (hρ.cutSecondJets hc hQ J)) x) (J : F.secondJets) :
    hχ.cutJets hQ' (A J) - hχ'.cutJets hQ'' (A' (hρ.cutSecondJets hc hQ J)) =
      hχ'.cutJets hQ'' (D (hρ.cutSecondJets hc hQ J)) := by
  refine MetricBundle.secondJets_induction (P := fun J => hχ.cutJets hQ' (A J) -
    hχ'.cutJets hQ'' (A' (hρ.cutSecondJets hc hQ J)) =
      hχ'.cutJets hQ'' (D (hρ.cutSecondJets hc hQ J)))
    (isClosed_eq (((hχ.cutJets hQ').continuous.comp hA).sub ((hχ'.cutJets hQ'').continuous.comp
      (hA'.comp (hρ.cutSecondJets hc hQ).continuous))) ((hχ'.cutJets hQ'').continuous.comp
        (hD.comp (hρ.cutSecondJets hc hQ).continuous))) (fun J w _ hJ => ?_) J
  obtain ⟨K, hK⟩ : ∃ K, K = hρ.cutSecondJets hc hQ J := ⟨_, rfl⟩
  have h := h hJ
  rw [← hK] at h ⊢
  refine Q'.injective_jetValue ?_
  rw [map_sub, hχ.jetValue_cutJets, hχ'.jetValue_cutJets, hχ'.jetValue_cutJets]
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_sub (hχ.cutLp W (F'.jetValue (A J))) (hχ'.cutLp W (Q'.jetValue (A' K))),
    hχ.coeFn_cutLp (F'.jetValue (A J)), hχ'.coeFn_cutLp (Q'.jetValue (A' K)),
    hχ'.coeFn_cutLp (Q'.jetValue (D K)), h] with x h1 h2 h3 h4 h5
  rw [h1, Pi.sub_apply, h2, h3, h4, ← smul_sub]
  by_cases hx : χ x = 0
  · rw [hx, zero_smul, zero_smul]
  · exact congrArg (χ x • ·) (h5 hx)

/-- **Maps on two manifolds which differ by such a difference** on smooth sections, cut off. -/
theorem norm_cutJets_sub_le {Λ : Type*} [Zero Λ] (h : IsParallelSymbol Q Q' γ)
    (hB : IsParallelPairing Q Q Q' B) (hN : IsParallel Q' Q' N)
    (hC : PropertyP.IsSobolevPiece I' T'.frame univ C) {a : L → V} (ha : Q.IsBounded a) {k m : ℝ}
    (hk0 : 0 ≤ k) (hk : ∀ J, ‖secondDifference h hB hN hC ha J 0‖ ≤ k * ‖J‖ ∧ ∀ K K',
      ‖secondDifference h hB hN hC ha J K - secondDifference h hB hN hC ha J K'‖ ≤
        k * ‖J‖ * ‖K - K'‖)
    (hχ : T'.IsSharedCutoff T j δ χ χ') (hχ' : T'.IsSharedCutoff T' (.refl L) δ χ χ)
    (hρ : T'.IsSharedCutoff T j δ' ρ ρ') (hc : T.HasHessianBound ρ' c) (hδm : δ ≤ m) (hδm' : δ' ≤ m)
    (hcm : c ≤ m) (hQ : Q.IsIdentification F j) (hQ' : Q'.IsIdentification F' j)
    (hQ'' : Q'.IsIdentification Q' (.refl L)) {A : Λ → F.secondJets → F'.jets}
    {A' : Λ → Q.secondJets → Q'.jets} (hA : ∀ l, Continuous (A l)) (hA' : ∀ l, Continuous (A' l))
    {b : Q'.jets} (hb : A' 0 0 = b) {e : Q.secondJets} {d : L → V} (he : Q.IsSecondJet e.1 d)
    (hAA' : ∀ l {w : M → V} {J : F.secondJets}, F.IsSecondJet J.1 w → ∀ᵐ x ∂T'.volume, χ x ≠ 0 →
      F'.jetValue (A l J) (j x) - Q'.jetValue (A' l (hρ.cutSecondJets hc hQ J)) x =
        N (B (d x) (ρ x • w (j x)) - (∑ i, γ i (Q.deriv i d x) + B (a x) (d x)))) :
    ‖hχ.cutJets hQ' (A 0 0) - hχ'.cutJets hQ'' b‖ ≤
        (1 + m) * k * (2 * (1 + 2 * m + m)) * ‖e‖ ∧
      ∀ l l' J J', ‖hχ.cutJets hQ' (A l J - A l' J') - hχ'.cutJets hQ''
          (A' l (hρ.cutSecondJets hc hQ J) - A' l' (hρ.cutSecondJets hc hQ J'))‖ ≤
        (1 + m) * k * (2 * (1 + 2 * m + m)) * ‖e‖ * ‖J - J'‖ := by
  have h1 (l : Λ) := cutJets_sub_eq hχ hχ' hρ hc hQ hQ' hQ'' (hA l) (hA' l)
    (continuous_secondDifference h hB hN hC ha e) fun {w J} hJ => by
      filter_upwards [hAA' l hJ, coeFn_secondDifference h hB hN hC ha he
        (hρ.isSecondJet_cutSecondJets hc hQ hJ)] with x h1 h2 hx
      exact (h1 hx).trans h2.symm
  have h0 := hχ.nonneg
  have h0' := hc.nonneg
  have hm : 0 ≤ m := h0.trans hδm
  have h2 : 1 ≤ 2 * (1 + 2 * m + m) := by linarith
  have h5 : 1 + δ ≤ 1 + m := by linarith
  have h3 (l l' : Λ) (J J' : F.secondJets) : hχ.cutJets hQ' (A l J - A l' J') - hχ'.cutJets hQ''
      (A' l (hρ.cutSecondJets hc hQ J) - A' l' (hρ.cutSecondJets hc hQ J')) = hχ'.cutJets hQ''
        (secondDifference h hB hN hC ha e (hρ.cutSecondJets hc hQ J) -
          secondDifference h hB hN hC ha e (hρ.cutSecondJets hc hQ J')) := by
    refine (congrArg₂ (· - ·) (map_sub (hχ.cutJets hQ') _ _) (map_sub (hχ'.cutJets hQ'') _ _)).trans
      ((sub_sub_sub_comm _ _ _ _).trans ((congrArg₂ (· - ·) (h1 l J) (h1 l' J')).trans ?_))
    exact (map_sub (hχ'.cutJets hQ'') _ _).symm
  refine ⟨?_, fun l l' J J' => (congrArg norm (h3 l l' J J')).trans_le ?_⟩
  · have h4 := h1 0 0
    rw [(hρ.cutSecondJets hc hQ).map_zero, hb] at h4
    refine (congrArg norm h4).trans_le ((hχ'.norm_cutJets_le hQ'' _).trans ?_)
    refine (mul_le_mul h5 (hk e).1 (norm_nonneg _) (by linarith)).trans ?_
    exact (le_mul_of_one_le_right (by positivity) h2).trans_eq (by ring)
  · refine (hχ'.norm_cutJets_le hQ'' _).trans ?_
    have h4 : ‖hρ.cutSecondJets hc hQ J - hρ.cutSecondJets hc hQ J'‖ ≤
        2 * (1 + 2 * m + m) * ‖J - J'‖ := by
      refine (congrArg norm ((hρ.cutSecondJets hc hQ).map_sub J J').symm).trans_le
        ((hρ.norm_cutSecondJets_le hc hQ _).trans ?_)
      exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    exact (mul_le_mul h5 (((hk e).2 _ _).trans (mul_le_mul_of_nonneg_left h4
      (by positivity))) (norm_nonneg _) (by linarith)).trans_eq (by ring)

end Cut

end FurtherProofs.InstantonKnot
