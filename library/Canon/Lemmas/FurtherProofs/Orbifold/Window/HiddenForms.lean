/-
Obstructions which the perturbations in a window of the ends of a four-orbifold do not see.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Detection.EndContinuation
import Canon.Lemmas.FurtherProofs.Orbifold.Good.Normalise
import Canon.Lemmas.FurtherProofs.Orbifold.Window.EndWindows
import Canon.Lemmas.FurtherProofs.Orbifold.Window.Terms

/-!
# Hidden forms in a window of the ends

On the ends of a four-orbifold the equation of anti-self-duality is perturbed in a window of the
time, and all twin traces on an end are among the terms.  An obstruction which the terms do not see
is a path of hidden forms on this end, and the energy of the path of connections beneath it is at
most that of the solution.  If the hidden forms are zero on an end of each component, then the terms
detect all obstructions.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.AreWindowTerms.exists_isHidden`
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.AreWindowTerms.isOntoWith_of_forall_exists`
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set MeasureTheory TopologicalSpace
open InstantonFloer.Closed (OrientedFrame)
open FurtherProofs.InstantonKnot (norm_pathForm pathForm pathVelocity translate)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle.Ends

open OrbifoldSpace RegularPart

/-- A weight which is zero up to `u` and one from `β` on. -/
private theorem lt_of_weight {φ : ℝ → ℝ} {u β : ℝ} (h0 : ∀ t ≤ u, φ t = 0)
    (h1 : ∀ t, β ≤ t → φ t = 1) : u < β := by
  by_contra! h
  exact one_ne_zero ((h1 u h).symm.trans (h0 u le_rfl))

/-- The beginning of the window in the coordinate of an end with the sign `ε`. -/
private def start (ε t₀ L : ℝ) : ℝ := ε * (t₀ + L / 2) - L / 2

/-- The time in the window. -/
private theorem mul_add_start {ε : ℝ} (hε : ε * ε = 1) (t₀ L t : ℝ) :
    ε * (t + start ε t₀ L) - t₀ = L / 2 + ε * (t - L / 2) := by
  rw [start]
  linear_combination (t₀ + L / 2) * hε

private theorem mul_add_start_mem {ε : ℝ} (hε : ε * ε = 1) {t₀ L l t : ℝ} :
    ε * (t + start ε t₀ L) - t₀ ∈ Ioo (-l) (L + l) ↔ t ∈ Ioo (-l) (L + l) := by
  rw [mul_add_start hε]
  rcases mul_self_eq_one_iff.1 hε with rfl | rfl <;>
    exact ⟨fun h => ⟨by linarith [h.1, h.2], by linarith [h.1, h.2]⟩,
      fun h => ⟨by linarith [h.1, h.2], by linarith [h.1, h.2]⟩⟩

private theorem mul_add_start_mem_zero {ε : ℝ} (hε : ε * ε = 1) {t₀ L t : ℝ} :
    ε * (t + start ε t₀ L) - t₀ ∈ Ioo 0 L ↔ t ∈ Ioo 0 L := by
  simpa using mul_add_start_mem hε (t₀ := t₀) (L := L) (l := 0) (t := t)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ : Type*}
  {N : κ → SliceDatum (𝓡 3)} {ε : κ → ℝ} {W : F.Ends N ε} {𝒟 : Type*}
  {S : (𝒟 →₀ ℝ) → ∀ k, SliceTerm (N k).bundle} {φ b : ℝ → ℝ} {α β t₀ L r : ℝ} {P : Perturbation F}
  {Q : (𝒟 →₀ ℝ) → Perturbation F} {A ψ : M → FormSpace} {c : 𝒟 →₀ ℝ}

/-- The functions determine the terms of the slices. -/
private theorem HasTerms.of_function_eq {S S' : ∀ k, SliceTerm (N k).bundle} (hP : W.HasTerms φ S P)
    (h : ∀ k a, (N k).bundle.IsConnection a → (S' k).function a = (S k).function a) :
    W.HasTerms φ S' P where
  isWeightedTerm k A hA t ht y := by
    have h1 : (S' k).toFun ((W.toEnd k).slice A t) = (S k).toFun ((W.toEnd k).slice A t) := by
      simpa using SliceTerm.toFun_eq_add_sum (c := 0) (R := fun _ : Fin 0 => S k)
        (fun a ha => by simp [h k a ha]) ((W.toEnd k).isConnection_slice hA ht)
    exact (hP.isWeightedTerm k A hA t ht y).trans (by rw [← h1])
  toFun_eq_zero := hP.toFun_eq_zero

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] in
/-- The curvature of a solution on an end in the direction of the time. -/
private theorem curvature_map_zero (hA : F.IsConnection A) {k : κ} {S : SliceTerm (N k).bundle}
    {s t : ℝ} (ht : 0 < ε k * t) {y : (N k).Slice} (h : ∀ i, F.selfDualCurvature A i
      ((W.endAt k).map (t, y)) + s • S.toFun ((W.toEnd k).slice A t) y i = 0) (i : Fin 3) :
    F.curvature A 0 i.succ ((W.endAt k).map (t, y)) =
      -(s • S).gradient ((W.toEnd k).slice A t) y i := by
  have hp := ((W.endAt k).mem_source_map (t, y)).2 ht
  have h1 := (W.endAt k).isIdentification
  have h2 : F.curvature A (i + 1).succ (i + 2).succ ((W.endAt k).map (t, y)) =
      (N k).bundle.curvature ((W.toEnd k).slice A t) (i + 1) (i + 2) y :=
    (curvature_comp (F' := (N k).bundle.cylinder) h1 hp (hA.1.isDiffAt _) _ _).symm.trans
      (curvature_cylinder_succ ((h1.forms.isDiffAt_comp_iff hp).2 (hA.1.isDiffAt _)) _ _)
  have h3 := h i
  rw [selfDualCurvature, PropertyP.selfDual, h2, add_assoc] at h3
  exact eq_neg_of_add_eq_zero_left h3

/-- The square of a path of one-forms on a strip. -/
private theorem integral_strip {N : SliceDatum (𝓡 3)}
    {a : ℝ → N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (ha : N.bundle.IsConnectionPath a) (r s : ℝ) :
    ∫ p in Ioo r s ×ˢ univ, ‖pathForm a p‖ ^ 2 ∂N.frame.cylinder.volume =
      ∫ s in Ioo r s, ∫ x, ‖a s x‖ ^ 2 ∂N.frame.volume := by
  have : SecondCountableTopology N.Slice :=
    OrbifoldSpace.secondCountableTopology_quotient (𝓡 3) N.Slice
  have h1 : Continuous fun p : ℝ × N.Slice => ‖a p.1 p.2‖ ^ 2 := ha.isSmooth.continuous_norm.pow 2
  have h1 := h1.continuousOn.integrableOn_compact (μ := N.frame.cylinder.volume)
    ((isCompact_Icc (a := r) (b := s)).prod isCompact_univ)
  simp only [norm_pathForm]
  rw [N.frame.volume_cylinder] at h1 ⊢
  rw [setIntegral_prod _ (h1.mono_set (prod_mono_left Ioo_subset_Icc_self)), Measure.restrict_univ]

/-- **The energy of a path** whose forms are bounded by the curvature of a connection on an end. -/
private theorem integral_norm_sq_le (hA : F.IsConnection A) {k : κ}
    {a : ℝ → (N k).Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (ha : (N k).bundle.IsConnectionPath a)
    {K l u s : ℝ} (hK : 0 ≤ K) (h : ∀ t ∈ Ioo l u, 0 < ε k * (t + s) ∧ ε k * (t + s) ≤ β ∧
      ∀ y, ‖a t y‖ ^ 2 ≤ F.energyDensity A ((W.endAt k).map (t + s, y)))
    (hE : ∫⁻ y in {y | W.time y ≤ β}, ENNReal.ofReal (F.energyDensity A y) ∂T.volume ≤
      ENNReal.ofReal K) : ∫ t in Ioo l u, ∫ y, ‖a t y‖ ^ 2 ∂(N k).frame.volume ≤ K := by
  have : SecondCountableTopology (N k).Slice :=
    OrbifoldSpace.secondCountableTopology_quotient (𝓡 3) (N k).Slice
  have hτ : MeasurableSet {y | W.time y ≤ β} :=
    measurableSet_le W.isEndSystem.contMDiff.continuous.measurable measurable_const
  set f : M → ENNReal := {y | W.time y ≤ β}.indicator fun y => ENNReal.ofReal (F.energyDensity A y)
  have hf : Measurable f :=
    (ENNReal.measurable_ofReal.comp (continuous_energyDensity hA).measurable).indicator hτ
  rw [← integral_strip ha, integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => sq_nonneg _)
    (ha.isConnection_pathForm.1.continuous_norm.pow 2).aestronglyMeasurable]
  refine ENNReal.toReal_le_of_le_ofReal hK (le_trans ?_ hE)
  calc _ ≤ ∫⁻ p in Ioo l u ×ˢ univ, ((W.endAt k).map.source.indicator (f ∘ (W.endAt k).map))
        (translate (N k).Slice s p) ∂(N k).frame.cylinder.volume :=
        setLIntegral_mono' (measurableSet_Ioo.prod .univ) fun p hp => ?_
    _ ≤ ∫⁻ p, ((W.endAt k).map.source.indicator (f ∘ (W.endAt k).map))
        (translate (N k).Slice s p) ∂(N k).frame.cylinder.volume := setLIntegral_le_lintegral _ _
    _ = ∫⁻ p in (W.endAt k).map.source, f ((W.endAt k).map p) ∂(N k).frame.cylinder.volume := by
        rw [((N k).frame.measurePreserving_translate s).lintegral_comp_emb
          ((Homeomorph.addRight s).prodCongr (Homeomorph.refl (N k).Slice)).measurableEmbedding,
          lintegral_indicator (W.endAt k).map.open_source.measurableSet]
        rfl
    _ = ∫⁻ y in (W.endAt k).map.target, f y ∂T.volume :=
        (W.endAt k).isIdentification.toIsIdentification.lintegral_comp hf.aemeasurable
    _ ≤ _ := (setLIntegral_le_lintegral _ _).trans_eq (lintegral_indicator hτ _)
  obtain ⟨h1, h2, h3⟩ := h p.1 hp.1
  have h4 : translate (N k).Slice s p ∈ (W.endAt k).map.source :=
    ((W.endAt k).mem_source_map _).2 h1
  have h5 : (W.endAt k).map (translate (N k).Slice s p) ∈ {y | W.time y ≤ β} :=
    (W.isEndSystem.apply_map k _ h4).trans_le h2
  rw [indicator_of_mem h4, norm_pathForm]
  exact (ENNReal.ofReal_le_ofReal (h3 p.2)).trans_eq (indicator_of_mem (f := fun y =>
    ENNReal.ofReal (F.energyDensity A y)) h5).symm

namespace AreWindowTerms

variable (h : W.AreWindowTerms S φ (fun t => b (t - t₀)) α β P Q)
  (hφ0 : ∀ t ≤ t₀ + L + r, φ t = 0) (hφ1 : ∀ t, β ≤ t → φ t = 1) (hb : IsWindow L b) (hr : 0 < r)
  (ht₀ : r + 1 / 4 < t₀)
include h hφ0 hφ1 hb hr ht₀

/-- **Obstructions which the terms do not see** are hidden forms on the end `k`, if all twin traces
are among the terms there.  The energy of the path beneath them is at most that of the solution. -/
theorem exists_isHidden [T2Space M] [Finite κ] {k : κ} {U : Opens (RegularPart (𝓡 3) (N k).Slice)}
    {o : Manifold.Orientation (𝓡 3) U} {e : OrientedFrame o}
    (V : (N k).bundle.Trivialization e) {R : Set (N k).Slice} {χ : (ℝ → U) → ℝ}
    (hχ : IsSign {y : U | y.1.1 ∈ R} χ)
    (hD : ∀ D : TwinData {y : U | y.1.1 ∈ R}, ∃ d, (∀ a, (N k).bundle.IsConnection a →
      (S (Finsupp.single d 1) k).function a = D.eval e χ (V.connection a)) ∧
        ∀ l ≠ k, ∀ a, (N l).bundle.IsConnection a → (S (Finsupp.single d 1) l).function a = 0)
    (hA : F.IsSolution (P + Q c).toFun A) {K : ℝ} (hK : 0 ≤ K)
    (hE : ∫⁻ y in {y | W.time y ≤ β}, ENNReal.ofReal (F.energyDensity A y) ∂T.volume ≤
      ENNReal.ofReal K)
    (hψ : (P + Q c).IsObstruction A ψ) (hψ0 : ∀ y, ψ y 0 = 0)
    (hψQ : ∀ d, ∫ y, ⟪ψ y, (Q (Finsupp.single d 1)).toFun A y⟫ ∂T.volume = 0) :
    ∃ a w, TwinBundle.IsHidden (Y := ⟨(N k).bundle, V, χ, hχ⟩) (S c k) b r L a w ∧
      (∀ t ∈ Ioo 0 L, ∃ s, ε k * s - t₀ ∈ Ioo 0 L ∧
        (N k).bundle.IsGaugeEquivalent ((W.toEnd k).slice A s) (a t)) ∧
      (∀ l u, -r ≤ l → u ≤ L + r →
        ∫ t in Ioo l u, ∫ y, ‖pathVelocity a t y‖ ^ 2 ∂(N k).frame.volume ≤ K) ∧
      ((∀ t ∈ Ioo 0 L, w t = 0) → ∀ s, ε k * s - t₀ ∈ Ioo 0 L →
        ∀ y, ψ ((W.endAt k).map (s, y)) = 0) := by
  classical
  have hβ := lt_of_weight hφ0 hφ1
  have h0 (D : TwinData {y : U | y.1.1 ∈ R}) (S' : SliceTerm (N k).bundle) (Q' : Perturbation F)
      (hS' : ∀ a, (N k).bundle.IsConnection a → S'.function a = D.eval e χ (V.connection a))
      (hQ' : W.HasTerms (fun t => b (t - t₀)) (Pi.single k S') Q') :
      ∫ y, ⟪ψ y, Q'.toFun A y⟫ ∂T.volume = 0 := by
    obtain ⟨d, hd, hd0⟩ := hD D
    have h1 : W.HasTerms (fun t => b (t - t₀)) (S (Finsupp.single d 1)) Q' :=
      hQ'.of_function_eq fun l a ha => by
        by_cases hl : l = k
        · subst hl
          rw [hd a ha, Pi.single_eq_same, hS' a ha]
        · rw [hd0 l hl a ha, Pi.single_eq_of_ne hl]
          rfl
    rw [h1.toFun_eq (h.hasTerms_window _) hA.isConnection]
    exact hψQ d
  obtain ⟨a, w, hw, haw⟩ := W.exists_isHidden hφ0 h.hasTerms hb (h.hasTerms_window c) hr ht₀ hA
    hψ hψ0 V hχ h0
  have hε := W.sign_mul_self k
  set s := start (ε k) t₀ L with hs
  replace hs (t : ℝ) : ε k * (t₀ + L / 2) + t - L / 2 = t + s := by
    rw [hs, start]
    ring
  have hL' : Ioo 0 L ⊆ Ioo (-r) (L + r) := Ioo_subset_Ioo (by linarith) (by linarith)
  refine ⟨a, w, hw, fun t ht => ⟨t + s, (mul_add_start_mem_zero hε).2 ht, ?_⟩,
    fun l u hl hu => ?_, fun hw0 t ht y => ?_⟩
  · obtain ⟨⟨g, hg, h1⟩, -⟩ := haw t (hL' ht)
    exact ⟨g, hg, hs t ▸ h1.symm⟩
  · refine integral_norm_sq_le (W := W) (s := s) hA.isConnection hw.isConnectionPath.velocity hK
      (fun t ht => ?_) hE
    have ht' : t ∈ Ioo (-r) (L + r) := Ioo_subset_Ioo hl hu ht
    have h2 := (mul_add_start_mem hε (t₀ := t₀)).2 ht'
    have h3 : 0 < ε k * (t + s) := by linarith [h2.1]
    refine ⟨h3, by linarith [h2.2], fun y => ?_⟩
    obtain ⟨⟨g, hg, h4⟩, -⟩ := haw t ht'
    rw [hs] at h4
    have h5 : (P + Q c).toFun A ((W.endAt k).map (t + s, y)) =
        b t • liftForm ((S c k).toFun ((W.toEnd k).slice A (t + s)) y) :=
      (congrArg₂ (· + ·) ((h.hasTerms.isWeightedTerm k A hA.isConnection _ h3 y).trans
        ((congrArg (· • _) (hφ0 _ (by linarith [h2.2]))).trans (zero_smul ℝ _)))
          (((h.hasTerms_window c).isWeightedTerm k A hA.isConnection _ h3 y).trans
            (congrArg (· • _) ((congrArg b (mul_add_start hε t₀ L t)).trans
              (hb.apply_sign hε t))))).trans (zero_add _)
    have h6 := curvature_map_zero (W := W) (S := S c k) (s := b t) (y := y) hA.isConnection h3
      fun i => (congrArg (_ + ·) (congrArg (fun v : FormSpace => v i.succ) h5.symm)).trans
        (hA.selfDualCurvature_add i _)
    have h7 : ‖pathVelocity a t y‖ =
        ‖(b t • S c k).gradient ((W.toEnd k).slice A (t + s)) y‖ := by
      rw [hw.velocity_eq t y ht', norm_neg, h4]
      exact (b t • S c k).norm_gradient_gaugeTransform
        ((W.toEnd k).isConnection_slice hA.isConnection h3) hg y
    rw [h7, PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [h6, norm_neg]
    exact le_add_of_nonneg_right (sq_nonneg _)
  · have h1 : t - s ∈ Ioo 0 L := (mul_add_start_mem_zero hε).1 (by rwa [sub_add_cancel])
    have h2 := (haw _ (hL' h1)).2 (hw0 _ h1) y
    rwa [hs, sub_add_cancel] at h2

/-- **The terms detect all obstructions**, if obstructions which they do not see vanish in the
window on an end of each component. -/
theorem isOntoWith_of_forall_exists [T2Space M] [Finite κ] [∀ k, ConnectedSpace (N k).Slice]
    (hL : 0 < L) (hN : ∀ k, (N k).term.IsRegular)
    (hM : ∀ Z : Set M, IsClopen Z → Z.Nonempty → ∃ y ∈ Z, 0 < W.time y)
    (hA : F.IsSolution (P + Q c).toFun A) {x : ∀ k, (N k).CriticalClass} (hx : A ∈ W.withLimits x)
    (h0 : ∀ ψ, (P + Q c).IsObstruction A ψ → (∀ y, ψ y 0 = 0) →
      (∀ d, ∫ y, ⟪ψ y, (Q (Finsupp.single d 1)).toFun A y⟫ ∂T.volume = 0) →
        ∀ Z : Set M, IsClopen Z → Z.Nonempty → ∃ k, (∃ y ∈ Z, y ∈ (W.endAt k).map.target) ∧
          ∀ s, ε k * s - t₀ ∈ Ioo 0 L → ∀ y, ψ ((W.endAt k).map (s, y)) = 0) :
    (P + Q c).IsOntoWith (range fun d => Q (Finsupp.single d 1)) A := by
  have hsym : W.IsSymmetricAfter (P + Q c) t₀ :=
    (h.hasTerms.isSymmetricAfter fun t ht => hφ0 t (by linarith)).add
      ((h.hasTerms_window c).isSymmetricAfter fun t ht => hb.eq_zero _ fun h => by linarith [h.1])
  have ht₀' : 0 < t₀ := by linarith
  refine hsym.isOntoWith ht₀' fun ψ hψ hψQ => ?_
  have hterm (k : κ) : ∃ R, (W.toEnd k).IsSliceTermAfter (P + Q c).toFun R := by
    refine ⟨β, fun B hB t y ht => ?_⟩
    have ht' : β < ε k * t := ht
    have hβ := lt_of_weight hφ0 hφ1
    have h0 : 0 < ε k * t := by linarith
    have h1 : b (ε k * t - t₀) = 0 := hb.eq_zero _ fun h => by linarith [h.2]
    exact (congrArg₂ (· + ·) ((h.hasTerms.isWeightedTerm k B hB t h0 y).trans
      ((congrArg (· • _) (hφ1 _ ht'.le)).trans (one_smul ℝ _)))
        (((h.hasTerms_window c).isWeightedTerm k B hB t h0 y).trans
          ((congrArg (· • _) h1).trans (zero_smul ℝ _)))).trans (add_zero _)
  refine hsym.eq_zero_of_forall_exists hN hx hA hterm hψ ht₀' fun Z hZ hne => ?_
  obtain ⟨k, ⟨y, hyZ, hy⟩, hk⟩ := h0 ψ hψ (apply_zero_eq_zero hN hx hA hterm hψ hM)
    (fun d => hψQ _ (mem_range_self d)) Z hZ hne
  have hZ' : (W.endAt k).map.target ⊆ Z := by
    have h1 : (W.endAt k).map.source = {t | 0 < ε k * t} ×ˢ univ :=
      Set.ext fun p => ((W.endAt k).mem_source_map p).trans (by simp)
    refine IsPreconnected.subset_isClopen ?_ hZ ⟨y, hy, hyZ⟩
    rw [← (W.endAt k).map.image_source_eq_target]
    exact (h1 ▸ ((convex_Ioi (0 : ℝ)).linear_preimage
      (LinearMap.mul ℝ ℝ (ε k))).isPreconnected.prod isPreconnected_univ).image _
        (W.endAt k).map.continuousOn
  refine ⟨k, start (ε k) t₀ L, _, lt_add_of_pos_right _ hL, fun t ht => ?_⟩
  have h3 : ε k * (t - start (ε k) t₀ L + start (ε k) t₀ L) - t₀ ∈ Ioo 0 L :=
    (mul_add_start_mem_zero (W.sign_mul_self k)).2 ⟨sub_pos.2 ht.1, sub_lt_iff_lt_add'.2 ht.2⟩
  rw [sub_add_cancel] at h3
  have h4 : 0 < ε k * t := by linarith [h3.1]
  exact ⟨h4, fun y => ⟨hZ' ((W.endAt k).map.map_source (((W.endAt k).mem_source_map (t, y)).2 h4)),
    hk t h3 y⟩⟩

end AreWindowTerms

end FurtherProofs.Orbifold.QuaternionBundle.Ends
