/-
No solutions on a manifold with ends from which a closed manifold is pinched off.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.ShortArcs.NoSolution
import Canon.Lemmas.FurtherProofs.InstantonKnot.ShortArcs.PinchedEnergy

/-!
# Closed manifolds which are pinched off

If a closed manifold is pinched off from a manifold with ends, it takes the energy of solutions with
little energy.  So the rest has none left for discs around which the models on the ends have
holonomy.

## Main definition

* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.IsPinchedOff`: metrics for which the closed
  manifold is pinched off.

## Main result

* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.IsPinchedOff.eventually_not_energy_le`
-/

open scoped Manifold ContDiff Quaternion Topology Real NNReal
open Set Filter Metric Manifold MeasureTheory Module
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot.QuaternionBundle.Ends

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ : Type*} {N : κ → SliceDatum J}
  {ε : κ → ℝ} (W : F.Ends N ε)
  {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  [MeasurableSpace E₀] [BorelSpace E₀] {H₀ : Type*} [TopologicalSpace H₀]
  {I₀ : ModelWithCorners ℝ E₀ H₀} {X : Type*} [TopologicalSpace X] [ChartedSpace H₀ X]
  [IsManifold I₀ ∞ X] [MeasurableSpace X] [BorelSpace X] {T₀ : MetricFrame I₀ X 4}
  (F₀ : QuaternionBundle T₀) {ι : Type*} (l : Filter ι) (G : ι → T.Stretch)
  (Q : ι → (M → FormSpace) → M → FormSpace) (e : ι → OpenPartialHomeomorph X M) (B : ι → Set M)

/-- For the metrics `G` the closed manifold `X` without smaller and smaller neighbourhoods of `p`
lies in `M` off the ends, by the maps `e` and up to factors.  The terms `Q` of the equation vanish
there and on the ends.  On the sets `B` solutions have nearly no negative charge, and on the rest
the terms tend to zero. -/
structure IsPinchedOff (p : X) : Prop where
  exists_isIsometry (i : ι) : ∃ (c : ℝ) (C : T₀.Stretch), (∀ x, C.toFun x = c • 1) ∧
    (T₀.stretch C).IsIsometry (T.stretch (G i)) (e i)
  exists_isCovered (i : ι) : ∃ U : X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ],
    (∀ x p q, U x (p * q) = U x p * U x q) ∧ F₀.IsCovered F.toMetricBundle (e i) U
  eventually_compl_subset {V : Set X} : V ∈ 𝓝 p → ∀ᶠ i in l, Vᶜ ⊆ (e i).source
  time_nonpos {i : ι} {x : M} : x ∈ (e i).target → W.time x ≤ 0
  metric_eq_one {i : ι} {x : M} : 0 < W.time x → (G i).toFun x = 1
  term_eq_zero {i : ι} {A : M → FormSpace} {x : M} :
    F.IsConnection A → x ∈ (e i).target ∨ 0 < W.time x → Q i A x = 0
  measurableSet (i : ι) : MeasurableSet (B i)
  time_nonpos_of_mem {i : ι} {x : M} : x ∈ B i → W.time x ≤ 0
  disjoint (i : ι) : Disjoint (e i).target (B i)
  exists_tendsto_zero : ∃ δ : ι → ℝ, Tendsto δ l (𝓝 0) ∧ ∀ i A, F.IsConnection A →
    (∀ x (m : Fin 3),
      (F.stretch (G i)).selfDualCurvature ((G i).components A) m x + Q i A x m.succ = 0) →
    -δ i ≤ ∫ x in B i, F.chargeDensity A x ∂T.volume ∧
      ∫ x in {x | W.time x ≤ 0} \ B i, ∑ m : Fin 3, ‖Q i A x m.succ‖ ^ 2
        ∂(T.stretch (G i)).volume ≤ δ i

variable {W F₀ l G Q e B} [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [I₀.Boundaryless]
  [CompactSpace X] [T2Space X] [Fintype κ]

/-- **There are no solutions** whose energy is at most that of a closed manifold which is pinched
off, if the models on the ends have holonomies around discs in the rest. -/
theorem IsPinchedOff.eventually_not_energy_le {k : T₀.Index} {p : T₀.piece k}
    (h : W.IsPinchedOff F₀ l G Q e B (p : X)) (hE : finrank ℝ E = 4) (hE₀ : finrank ℝ E₀ = 4)
    (hp : PropertyP.HasOuterExtension I₀ (1 : TrivialGroup (T₀.piece k) → ℍ[ℝ]) p)
    (h0 : ∫ x, F₀.chargeDensity 0 x ∂T₀.volume < 2 * π ^ 2)
    (hN : ∀ k A, (N k).term.function A = 0) {P : Perturbation F} {𝓑 : Set (M → FormSpace)}
    (hP : P.HasQuietEnds {P} W.time 𝓑)
    (hP0 : ∀ A, F.IsConnection A → ∀ x, 0 < W.time x → P.toFun A x = 0) {O : Set M}
    (hO : ∀ K ⊆ O, IsCompact K → IsUnpinched l G (p : X) e K) (hOB : ∀ i, Disjoint O (B i))
    {c a : ℝ} (hc : 0 < c)
    (hdisc : ∀ t, ∃ (T₁ : MetricFrame I M 4) (F₁ : QuaternionBundle T₁) (k : T₁.Index)
      (q : ℂ × ℂ → M), F.IsIdentification F₁.toMetricBundle (.refl M) ∧ T₁.IsDiscFamily k q ∧
        MapsTo q (closedBall 0 1) O ∧ ∀ w ∈ closedBall (0 : ℂ) 1,
          (∀ s, t < W.time (rim q w s)) ∧ (∀ s, ∑ i, T₁.coeff i (rim q w s)
            (mfderiv 𝓘(ℝ) I (rim q w) s (1 : ℝ)) ^ 2 ≤ a ^ 2) ∧
          ∀ B ∈ 𝓑, c ≤ ‖PropertyP.transport (F₁.alongCurve k B (rim q w)) 1 - 1‖) :
    ∀ᶠ i in l, ∀ A, F.IsConnection A → (∀ x (m : Fin 3),
      (F.stretch (G i)).selfDualCurvature ((G i).components A) m x + Q i A x m.succ = 0) →
      ¬ ∀ᶠ R in atTop, W.energy A R ≤ ∫ x, F₀.chargeDensity 0 x ∂T₀.volume := by
  obtain ⟨K, hKO, hK, η, hη, hlt⟩ := hP.exists_lt_lintegral hE hc hdisc
  obtain ⟨δ, hδ, hδQ⟩ := h.exists_tendsto_zero
  have hZ : IsOpen {x | 0 < W.time x} :=
    isOpen_lt continuous_const W.isEndSystem.contMDiff.continuous
  have hZc : {x | 0 < W.time x}ᶜ = {x | W.time x ≤ 0} := by
    ext x
    exact not_lt (a := 0) (b := W.time x)
  filter_upwards [W.eventually_lintegral_le hE₀ hp h0 h.exists_isIsometry h.exists_isCovered
    (fun _ hV => h.eventually_compl_subset hV) hZ (fun _ => id) h.measurableSet
    (fun i => disjoint_left.2 fun _ hx => (h.time_nonpos_of_mem hx).not_gt)
    (fun i => disjoint_union_right.2
      ⟨disjoint_left.2 fun _ hx => (h.time_nonpos hx).not_gt, h.disjoint i⟩) hδ hK (hO K hKO hK)
    (fun i => (hOB i).mono_left hKO) hη] with i hi A hA hsol hAR
  have hsd (x : M) (m : Fin 3) (hx : x ∈ (e i).target ∨ 0 < W.time x) :
      (F.stretch (G i)).selfDualCurvature ((G i).components A) m x = 0 := by
    have h1 := hsol x m
    rwa [h.term_eq_zero hA hx, PiLp.zero_apply, add_zero] at h1
  have hsd' (x : M) (hx : 0 < W.time x) (m : Fin 3) : F.selfDualCurvature A m x = 0 := by
    rw [← hsd x m (.inr hx)]
    simp only [selfDualCurvature, PropertyP.selfDual, F.curvature_stretch _ (hA.1.isSmoothAt _),
      h.metric_eq_one hx, PropertyP.rotated_one]
  obtain ⟨hB, hQ⟩ := hδQ i A hA hsol
  have h1 := hi A hA (fun x hx m => hsd x m (.inl hx)) (fun x hx => hsd' x hx.2) hB ?_ ?_
  · refine (hlt P rfl A hA (fun x hx => ?_) h1.1).not_ge h1.2
    ext m : 1
    refine Fin.cases ((zero_add _).trans (P.apply_zero x hA)) (fun m => ?_) m
    exact (congrArg₂ (· + ·) (hsd' x hx m) (congrArg (· m.succ) (hP0 A hA x hx))).trans (add_zero 0)
  · rw [hZc]
    refine le_of_eq_of_le (congrArg _ (funext fun x => Finset.sum_congr rfl fun m _ => ?_)) hQ
    rw [eq_neg_of_add_eq_zero_left (hsol x m), norm_neg]
  filter_upwards [hAR, eventually_ge_atTop 0] with R hR hR0
  refine le_of_eq_of_le ?_ hR
  have hR' (R : ℝ) : IsCompact {x | W.time x ≤ R} := W.isEndSystem.isCompact_le R
  have h1 : ∫ x in {x | W.time x ≤ R} ∩ {x | 0 < W.time x},
      ∑ i : Fin 3, ‖F.curvature A 0 i.succ x‖ ^ 2 ∂T.volume =
        ∫ x in {x | W.time x ≤ R} ∩ {x | 0 < W.time x}, F.chargeDensity A x ∂T.volume := by
    refine setIntegral_congr_fun ((hR' R).measurableSet.inter hZ.measurableSet) fun x hx => ?_
    have h1 (m : Fin 3) : F.curvature A (m + 1).succ (m + 2).succ x = -F.curvature A 0 m.succ x :=
      eq_neg_of_add_eq_zero_right (hsd' x hx.2 m)
    simp [chargeDensity, h1]
  rw [h1, ← compl_compl {x | 0 < W.time x}, ← sdiff_eq, compl_compl, hZc, setIntegral_sdiff
    (hR' 0).measurableSet ((continuous_chargeDensity hA).continuousOn.integrableOn_compact (hR' R))
      fun x hx => le_trans hx hR0, add_sub_cancel]
  exact (sub_eq_self.2 (Finset.sum_eq_zero fun k _ => mul_eq_zero_of_right _ (hN k _))).symm

end FurtherProofs.InstantonKnot.QuaternionBundle.Ends
