/-
No solutions on sums along a circle from which a closed manifold is pinched off.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.ShortArcs.CylinderPart
import Canon.Lemmas.FurtherProofs.InstantonKnot.ShortArcs.NoSolution
import Canon.Lemmas.FurtherProofs.InstantonKnot.ShortArcs.PinchedEnergy
import Canon.Lemmas.FurtherProofs.InstantonKnot.ThinCircle.SumEnergy

/-!
# Pinched sums have no solutions

If a closed manifold is pinched off from a sum along a circle, it takes the energy of solutions with
little energy.  So the rest has none left for discs around which the models on the ends have
holonomy.

## Main results

* `FurtherProofs.InstantonKnot.CircleSum.IsPinched.eventually_not_energy_le`
-/

open scoped Manifold ContDiff Quaternion Topology Real NNReal
open Set Filter Metric Manifold MeasureTheory Module
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot.CircleSum

variable {N : SliceDatum (𝓡 3)} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [SigmaCompactSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {L : Type*}
  [TopologicalSpace L] [ChartedSpace H' L] [IsManifold I' ∞ L]
  {u : ℝ × EuclideanSpace ℝ (Fin 3) → L} {ℓ : ℝ} {S : CircleSum N.Slice L M u ℓ}
  {W : F.Cobordism (fun _ : Fin 1 => N) fun _ : Fin 1 => N}

variable [MeasurableSpace E'] [BorelSpace E'] [I'.Boundaryless] {X : Type*} [TopologicalSpace X]
  [ChartedSpace H' X] [IsManifold I' ∞ X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
  [T2Space X] {T₀ : MetricFrame I' X 4} {F₀ : QuaternionBundle T₀} {ι : Type*} {l : Filter ι}
  {T' : ι → MetricFrame I' L 4} {F' : ∀ i, QuaternionBundle (T' i)} {G : ι → T.Stretch}
  {Q : ι → (M → FormSpace) → M → FormSpace} {Q' : ι → (L → FormSpace) → L → FormSpace}
  {k : T₀.Index} {p : T₀.piece k} {e : ι → OpenPartialHomeomorph X M}

/-- **There are no solutions** whose energy is at most that of `X`, if the models on the ends have
holonomies around discs on the other side of the neck. -/
theorem IsPinched.eventually_not_energy_le (h : S.IsPinched l G F F₀ Q p e)
    (hE : finrank ℝ E = 4) (hE' : finrank ℝ E' = 4)
    (hS : ∀ i, S.IsSplit W (G i) (Q i) (F' i) (Q' i))
    (hp : PropertyP.HasOuterExtension I' (1 : TrivialGroup (T₀.piece k) → ℍ[ℝ]) p)
    (h0 : ∫ x, F₀.chargeDensity 0 x ∂T₀.volume < 2 * π ^ 2) {P : Perturbation F}
    {𝓑 : Set (M → FormSpace)} (hP : P.HasQuietEnds {P} W.time 𝓑)
    (hPQ : ∀ i A, F.IsConnection A → ∀ x, 0 < W.time x → Q i A x = P.toFun A x) {O : Set M}
    (hO : ∀ K ⊆ O, IsCompact K → IsUnpinched l G (p : X) e K)
    (hOQ : ∀ i A, F.IsConnection A → ∀ x ∈ O ∩ S.cylinderPart, Q i A x = 0) {c a : ℝ} (hc : 0 < c)
    (hdisc : ∀ t, ∃ (T₁ : MetricFrame I M 4) (F₁ : QuaternionBundle T₁) (k : T₁.Index)
      (q : ℂ × ℂ → M), F.IsIdentification F₁.toMetricBundle (.refl M) ∧ T₁.IsDiscFamily k q ∧
        MapsTo q (closedBall 0 1) O ∧ ∀ w ∈ closedBall (0 : ℂ) 1,
          (∀ s, t < W.time (rim q w s)) ∧ (∀ s, ∑ i, T₁.coeff i (rim q w s)
            (mfderiv 𝓘(ℝ) I (rim q w) s (1 : ℝ)) ^ 2 ≤ a ^ 2) ∧
          ∀ B ∈ 𝓑, c ≤ ‖PropertyP.transport (F₁.alongCurve k B (rim q w)) 1 - 1‖) :
    ∀ᶠ i in l, ∀ A, F.IsConnection A → (∀ x (m : Fin 3),
      (F.stretch (G i)).selfDualCurvature ((G i).components A) m x + Q i A x m.succ = 0) →
      ¬ ∀ᶠ R in atTop, W.energy A R ≤ ∫ x, F₀.chargeDensity 0 x ∂T₀.volume := by
  rcases isEmpty_or_nonempty ι with _ | ⟨⟨i₀⟩⟩
  · exact .of_forall isEmptyElim
  obtain ⟨K, hKO, hK, η, hη, hlt⟩ := hP.exists_lt_lintegral hE hc hdisc
  obtain ⟨δ, hδ, hδQ⟩ := h.exists_tendsto_zero
  filter_upwards [W.eventually_lintegral_le hE' hp h0 h.exists_isIsometry h.exists_isCovered
    (fun _ hV => h.eventually_compl_subset hV) S.isOpen_cylinderPart
    (fun _ => (hS i₀).mem_cylinderPart) (B := fun _ => ∅) (fun _ => .empty)
    (fun _ => empty_disjoint _) (by simpa using h.disjoint) hδ hK (hO K hKO hK)
    (fun _ => disjoint_empty _) hη] with i hi A hA hsol hAR
  have h1 (x : M) (hx : x ∈ S.cylinderPart) (m : Fin 3) :
      F.selfDualCurvature A m x + Q i A x m.succ = 0 := by
    rw [← (hS i).selfDualCurvature_eq hA hx m, hsol]
  have h2 : ∫ x in S.cylinderPartᶜ, ∑ m : Fin 3, ‖(F.stretch (G i)).selfDualCurvature
      ((G i).components A) m x‖ ^ 2 ∂(T.stretch (G i)).volume ≤ δ i := by
    refine le_of_eq_of_le (congrArg _ (funext fun x => Finset.sum_congr rfl fun m _ => ?_))
      (hδQ i A hA)
    rw [eq_neg_of_add_eq_zero_left (hsol x m), norm_neg]
  have h3 := hi A hA (fun x hx m => ?_) (fun x hx m => ?_) ?_ (by simpa using h2) ?_
  · refine (hlt P rfl A hA (fun x hx => ?_) h3.1).not_ge h3.2
    ext m : 1
    refine Fin.cases ((zero_add _).trans (P.apply_zero x hA)) (fun m => ?_) m
    have h4 := h1 x ((hS i).mem_cylinderPart hx) m
    rwa [hPQ i A hA x hx] at h4
  · have h3 := hsol x m
    rwa [h.term_eq_zero hA hx, PiLp.zero_apply, add_zero] at h3
  · have h3 := h1 x hx.2 m
    rwa [hOQ i A hA x ⟨hKO hx.1, hx.2⟩, PiLp.zero_apply, add_zero] at h3
  · simpa using (integral_nonneg fun x => Finset.sum_nonneg fun _ _ => sq_nonneg _).trans h2
  · filter_upwards [hAR, eventually_gt_atTop 0] with R hR hR0
    rwa [(hS i).energy_eq hA h1 hR0] at hR

end FurtherProofs.InstantonKnot.CircleSum
