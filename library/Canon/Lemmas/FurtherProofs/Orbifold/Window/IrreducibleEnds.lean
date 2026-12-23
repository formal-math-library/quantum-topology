/-
Regular perturbations of the equation of anti-self-duality on a four-orbifold with irreducible
connections on one end.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Companion.Energies
import Canon.Lemmas.FurtherProofs.Orbifold.Twin.Combinations
import Canon.Lemmas.FurtherProofs.Orbifold.Window.Families
import Canon.Lemmas.FurtherProofs.Orbifold.Window.FlatBound
import Canon.Lemmas.FurtherProofs.Orbifold.Window.NoFlat
import Canon.Lemmas.FurtherProofs.Orbifold.Window.Periods
import Canon.Lemmas.FurtherProofs.Orbifold.Window.RegularWindows
import Canon.Lemmas.FurtherProofs.Orbifold.Window.ShortWindows

/-!
# Regular perturbations on an end with irreducible connections

On the ends of a connected four-orbifold the perturbations of the slices are switched on between two
given times.  In a short window before, on one of the ends, where all connections are irreducible,
there is a further perturbation by twin traces.  For some coefficients all solutions of dimension at
most one are regular, on finitely many bundles and on all bundles which are the same on the ends.

## Main result

* `FurtherProofs.Orbifold.exists_isRegularBelow_of_isIrreducibleOver`
-/

open scoped Manifold ContDiff NNReal Topology
open Filter Set TopologicalSpace
open InstantonFloer.Closed (OrientedFrame)
open FurtherProofs.InstantonKnot (pathForm pathVelocity)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace RegularPart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M]
  [BorelSpace M] {κ : Type} {ε : κ → ℝ}

section OneBundle

variable {T : MetricFrame I M 4} {F : QuaternionBundle T} {N : κ → SliceDatum (𝓡 3)}
  {W : F.Ends N ε} {P : Perturbation F} {φ b : ℝ → ℝ}

variable [DecidableEq κ] {k₀ : κ} {U : Opens (RegularPart (𝓡 3) (N k₀).Slice)}
  {o : Manifold.Orientation (𝓡 3) U} {e : OrientedFrame o} {R : Set (N k₀).Slice} {χ : (ℝ → U) → ℝ}
  (V : (N k₀).bundle.Trivialization e) {𝒟 : Type*} {D : 𝒟 → TwinData {y : U | y.1.1 ∈ R}}
  {S : (𝒟 →₀ ℝ) → SliceTerm (N k₀).bundle} (hS : ∀ c, (S c).IsSmoothTerm)
  (hS' : ∀ c a, (N k₀).bundle.IsConnection a →
    (S c).function a = c.sum fun d r => r * (D d).eval e χ (V.connection a))
include hS hS'

/-- The terms on one end are linear in the coefficients. -/
private theorem isLinearSystem_single :
    IsLinearSystem fun c => (Pi.single k₀ (S c) : ∀ k, SliceTerm (N k).bundle) := by
  refine ⟨fun c k => ?_, fun c k a ha => ?_⟩
  · rcases eq_or_ne k k₀ with rfl | hk
    · rw [Pi.single_eq_same]
      exact hS c
    · rw [Pi.single_eq_of_ne hk]
      exact SliceTerm.isSmoothTerm_ofField .zero
  · rcases eq_or_ne k k₀ with rfl | hk
    · simp only [Pi.single_eq_same]
      rw [hS' c a ha]
      refine Finsupp.sum_congr fun d _ => ?_
      rw [hS' _ a ha, Finsupp.sum_single_index (by rw [zero_mul]), one_mul]
    · simp [Pi.single_eq_of_ne hk, SliceTerm.zero_function]

variable [T2Space M] [ConnectedSpace M] [Finite κ] [∀ k, ConnectedSpace (N k).Slice]
  {α β t₀ L r : ℝ} {Q : (𝒟 →₀ ℝ) → Perturbation F} {A : M → FormSpace}

/-- **Detection by twin traces** on one end. -/
private theorem isOntoWith_single
    (h : W.AreWindowTerms (fun c => (Pi.single k₀ (S c) : ∀ k, SliceTerm (N k).bundle)) φ
      (fun t => b (t - t₀)) α β P Q)
    (hN : ∀ k, (N k).term.IsRegular) (hφ0 : ∀ t ≤ t₀ + L + r, φ t = 0)
    (hφ1 : ∀ t, β ≤ t → φ t = 1) (hb : IsWindow L b) (hL : 0 < L) (hr : 0 < r)
    (ht₀ : r + 1 / 4 < t₀) (hχ : IsSign {y : U | y.1.1 ∈ R} χ) (hU : IsFull U)
    (hU' : ∃ x, ∀ y : U, y.1.1 ≠ x) (hR : IsOpen R) (hR' : IsPreconnected R) {x₀ : U}
    (hx₀ : x₀.1.1 ∈ R)
    (hirr : ∀ a, (N k₀).bundle.IsConnection a → (N k₀).bundle.IsIrreducibleOver R a)
    (hD : D.Surjective) {c : 𝒟 →₀ ℝ}
    (hc : ∀ a, (0 : SliceTerm (N k₀).bundle).IsCritical a → (S c).toFun a ≠ 0) {K : ℝ}
    (hK0 : 0 ≤ K) (hK : ∀ a, (N k₀).bundle.IsConnectionPath a → (∀ s ∈ Ioo (-r) (L + r), ∀ x,
      pathVelocity a s x = -(0 : SliceTerm (N k₀).bundle).gradient (a s) x) →
        ¬(0 : SliceTerm (N k₀).bundle).IsCritical (a 0) → ∀ t ∈ Icc 0 L, ∀ t' ∈ Icc 0 L, t ≠ t' →
          (N k₀).bundle.IsIrreducibleOver R (a t) →
            IsTwin e {y : U | y.1.1 ∈ R} x₀ 1 (V.connection (a t)) (V.connection (a t')) →
              K < ∫ s in (-r)..0, (N k₀).bundle.sliceEnergy (pathForm a) s)
    (hA : F.IsSolution (P + Q c).toFun A) {x : ∀ k, (N k).CriticalClass} (hx : A ∈ W.withLimits x)
    (hE : ∫⁻ y in {y | W.time y ≤ β}, ENNReal.ofReal (F.energyDensity A y) ∂T.volume ≤
      ENNReal.ofReal K) :
    (P + Q c).IsOntoWith (range fun d => Q (Finsupp.single d 1)) A := by
  have h2 : TwinBundle.IsTerm ⟨(N k₀).bundle, V, χ, hχ⟩ (c.support.toList.map fun d => (c d, D d))
      (S c) := ⟨hS c, fun ha => by
    rw [hS' c _ ha, TwinBundle.eval, List.map_map]
    exact (Finset.sum_map_toList _ _).symm⟩
  refine h.isOntoWith_of_lt_integral (J := Unit) (k := fun _ => k₀) (χ := fun _ => χ)
    (x₀ := fun _ => x₀) hN hφ0 hφ1 hb hL hr ht₀ (fun Z hZ hne => ?_) (fun _ => V) (fun _ => hχ)
      (fun _ => hU) (fun _ => hR) (fun _ => hR') (fun _ => hx₀) (fun _ D' => ?_) (fun _ => ?_)
        (fun _ => ?_) (fun _ => ?_) hK0 (fun _ => hK) hA hx (fun _ t ht => hirr _
          ((W.toEnd k₀).isConnection_slice hA.isConnection
            (show 0 < ε k₀ * t by linarith [ht.1]))) hE
  · have h1 : 0 < ε k₀ * ε k₀ := by rw [W.sign_mul_self]; exact one_pos
    exact ⟨(), _, hZ.eq_univ hne ▸ mem_univ _,
      (W.endAt k₀).map.map_source (((W.endAt k₀).mem_source_map (ε k₀, x₀.1.1)).2 h1)⟩
  · obtain ⟨d, rfl⟩ := hD D'
    refine ⟨d, fun a ha => ?_, fun k hk a _ => ?_⟩
    · rw [Pi.single_eq_same, hS' _ a ha, Finsupp.sum_single_index (zero_mul _), one_mul]
    · rw [Pi.single_eq_of_ne hk, SliceTerm.zero_function]
  · rw [Pi.single_eq_same]
    exact h2.dependsOnTwins
  · rw [Pi.single_eq_same]
    exact hc
  · rw [Pi.single_eq_same]
    obtain ⟨O, hO, hO', hSO⟩ := TwinBundle.exists_isOpen_forall_toFun_eq_zero (T := (N k₀).frame)
      (e := e) hU'.choose_spec (c.support.toList.map fun d => (c d, D d))
    exact ⟨O, hO, hO', hSO ⟨(N k₀).bundle, V, χ, hχ⟩ (S c) h2⟩

end OneBundle

variable [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M] [Finite κ]

variable {η : Type} [Finite η] {N : η → κ → SliceDatum (𝓡 3)} {T : η → MetricFrame I M 4}
  {F : ∀ p, QuaternionBundle (T p)} {W : ∀ p, (F p).Ends (N p) ε} {C : Set M} {k₀ : κ}
  {U : ∀ p, Opens (RegularPart (𝓡 3) (N p k₀).Slice)} {o : ∀ p, Manifold.Orientation (𝓡 3) (U p)}
  {e : ∀ p, OrientedFrame (o p)} {R : ∀ p, Set (N p k₀).Slice} {χ : ∀ p, (ℝ → U p) → ℝ} {𝒟 : Type}

/-- **Regular perturbations** by twin traces between two given times of the end `k₀`, where all
connections are irreducible.  The data `𝒟` of the twin traces are the same for all of the bundles
`F p`. -/
theorem exists_isRegularBelow_of_isIrreducibleOver (hN : ∀ p k, (N p k).IsMorse)
    (hNs : ∀ p k, (N p k).term.IsSmoothTerm)
    (hN' : ∀ p k s t, (((N p k).family Unit).problem fun _ _ => ()).IsRegularTo
      {z | z.2 ∈ (N p k).cylinder.between (fun _ => s) fun _ => t} 1)
    (hC : IsClosed C) (hWC : ∀ p x, 0 < (W p).time x → x ∈ C)
    (hCW : ∀ p U, IsClopenOnStrata I U → (U ∩ C).Nonempty → ∃ y ∈ U, 0 < (W p).time y)
    (hM : IsSharp I M) (hν : HasIndexStep 2 I M) (hI : ∀ x : M, ¬IsClopenOnStrata I {x})
    (hI' : ∀ x : M, HasSignChart 4 I x) (V : ∀ p, (N p k₀).bundle.Trivialization (e p))
    (hχ : ∀ p, IsSign {y : U p | y.1.1 ∈ R p} (χ p)) (hU : ∀ p, IsFull (U p))
    (hU' : ∀ p, ∃ x, ∀ y : U p, y.1.1 ≠ x) (hR : ∀ p, IsOpen (R p))
    (hR' : ∀ p, IsPreconnected (R p)) (hR0 : ∀ p, (R p).Nonempty)
    (hirr : ∀ p a, (N p k₀).bundle.IsConnection a → (N p k₀).bundle.IsIrreducibleOver (R p) a)
    {D : ∀ p, 𝒟 → TwinData {y : U p | y.1.1 ∈ R p}} (hD : ∀ p, (D p).Surjective) {c₀ : 𝒟 →₀ ℝ}
    (hc₀ : ∀ p (S : SliceTerm (N p k₀).bundle), (∀ a, (N p k₀).bundle.IsConnection a →
      S.function a = c₀.sum fun d r => r * (D p d).eval (e p) (χ p) ((V p).connection a)) →
        ∀ a, (0 : SliceTerm (N p k₀).bundle).IsCritical a → S.toFun a ≠ 0) {α β : ℝ}
    (hα : 1 / 4 < α) (hβ : α < β) :
    ∃ (φ b : ℝ → ℝ) (c : 𝒟 →₀ ℝ), ContDiff ℝ ∞ φ ∧ ContDiff ℝ ∞ b ∧
      (∀ t ≤ α, φ t = 0 ∧ b t = 0) ∧ (∀ t, β ≤ t → φ t = 1 ∧ b t = 0) ∧
        ∀ p (S : ∀ k, SliceTerm (N p k).bundle), (∀ a, (N p k₀).bundle.IsConnection a →
          (S k₀).function a = c.sum fun d r => r * (D p d).eval (e p) (χ p) ((V p).connection a)) →
            (∀ k ≠ k₀, ∀ a, (N p k).bundle.IsConnection a → (S k).function a = 0) →
              ∀ P : Family (F p) Unit, (W p).HasWindow φ b S P → P.IsWithin C →
                P.IsRegularBelow (W p) C univ 1 := by
  classical
  -- the times and the weight
  obtain ⟨r, hr, hrα, hrβ⟩ : ∃ r > 0, r + 1 / 4 < α ∧ α + 2 * r < β := by
    have h1 := min_le_left (α - 1 / 4) ((β - α) / 2)
    have h2 := min_le_right (α - 1 / 4) ((β - α) / 2)
    exact ⟨min (α - 1 / 4) ((β - α) / 2) / 2, by positivity, by linarith, by linarith⟩
  set φ : ℝ → ℝ := fun t => Real.smoothTransition ((t - (α + 2 * r)) / (β - (α + 2 * r)))
  have hφ : ContDiff ℝ ∞ φ := Real.smoothTransition.contDiff.comp (by fun_prop)
  have hφ0 (t : ℝ) (ht : t ≤ α + 2 * r) : φ t = 0 :=
    Real.smoothTransition.zero_of_nonpos <|
      div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  have hφ1 (t : ℝ) (ht : β ≤ t) : φ t = 1 :=
    Real.smoothTransition.one_of_one_le ((one_le_div (by linarith)).2 (by linarith))
  rcases isEmpty_or_nonempty η with hη | ⟨⟨p₀⟩⟩
  · exact ⟨φ, 0, 0, hφ, contDiff_const, fun t ht => ⟨hφ0 t (by linarith), rfl⟩,
      fun t ht => ⟨hφ1 t ht, rfl⟩, fun p => isEmptyElim p⟩
  cases nonempty_fintype κ
  cases nonempty_fintype η
  have (p : η) (k : κ) : ConnectedSpace (N p k).Slice := (hN p k).connectedSpace
  have : Infinite 𝒟 :=
    have := infinite_twinData {y : U p₀ | y.1.1 ∈ R p₀}
    .of_surjective (D p₀) (hD p₀)
  -- the terms for all coefficients
  let Y (p : η) : TwinBundle (N p k₀).frame (e p) (R p) := ⟨(N p k₀).bundle, V p, χ p, hχ p⟩
  obtain ⟨S₀, hS₀, hS₁, hS₂⟩ := TwinBundle.exists_combinations Y fun d p => D p d
  let S (p : η) (c : 𝒟 →₀ ℝ) : ∀ k, SliceTerm (N p k).bundle := Pi.single k₀ (S₀ c p)
  have hS (p : η) : IsLinearSystem (S p) :=
    isLinearSystem_single (V p) (fun c => hS₀ c p) fun c => hS₁ c p
  have hx (p : η) : ∃ x : U p, x.1.1 ∈ R p := by
    obtain ⟨_, hx, x, rfl⟩ := (hU p).dense.inter_open_nonempty (R p) (hR p) (hR0 p)
    exact ⟨x, hx⟩
  choose x hx using hx
  -- the energy
  choose v hv using fun p => (W p).isEndSystem.exists_volume_Icc_le
  let C₁ (p : η) : ℝ≥0 := ∑ k, (N p k).term.bound
  choose K j₀ hK using fun p => (W p).exists_forall_lintegral_energyDensity_le (hN p) hC (hWC p)
    (hCW p) hM hI hI' (v p * (β - (α + 2 * r)) * C₁ p ^ 2 + v p * r)
  choose q hq hq' using fun p => TwinBundle.exists_le_integral_sliceEnergy (T := (N p k₀).frame)
    (e := e p) (hU p) (hR p) (hR' p) (hx p)
  have hsmall (f : ℝ → ℝ) (hf : Continuous f) (h0 : f 0 = 0) {r : ℝ} (hr : 0 < r) :
      ∀ᶠ t in 𝓝[>] (0 : ℝ), f t < r :=
    ((hf.tendsto' 0 0 h0).eventually_lt_const hr).filter_mono nhdsWithin_le_nhds
  obtain ⟨L, hL, hLr, hLq⟩ : ∃ L > 0, 2 * L < r ∧ ∀ p, L * max (K p) 0 < q p * r :=
    (eventually_mem_nhdsWithin.and ((hsmall (2 * ·) (by fun_prop) (by simp) hr).and
      (eventually_all.2 fun p => hsmall (· * max (K p) 0) (by fun_prop) (by simp)
        (mul_pos (hq p) hr)))).exists
  obtain ⟨b, hb, hb1⟩ := exists_isWindow_le hL
  have hb' : ContDiff ℝ ∞ fun t => b (t - α) := hb.contDiff.comp (by fun_prop)
  have h0 (t : ℝ) (ht : t ≤ α) : φ t = 0 ∧ b (t - α) = 0 :=
    ⟨hφ0 t (by linarith), hb.eq_zero _ fun h => by linarith [h.1]⟩
  have h1 (t : ℝ) (ht : β ≤ t) : φ t = 1 ∧ b (t - α) = 0 :=
    ⟨hφ1 t ht, hb.eq_zero _ fun h => by linarith [h.2]⟩
  -- small coefficients
  choose m hm hm₁ using fun p => (S₀ c₀ p).exists_forall_le_norm (hc₀ p _ (hS₁ c₀ p))
  obtain ⟨s, ⟨c₁, hs₀⟩, hs, hs'⟩ := hS₂ c₀ hm one_pos
  have hM' (p : η) (O : Set M) (hO : IsClopen O) (hO' : O.Nonempty) :
      ∃ y ∈ O, 0 < (W p).time y := by
    have h1 : 0 < ε k₀ * ε k₀ := by rw [(W p).sign_mul_self]; exact one_pos
    have h2 : (ε k₀, (x p).1.1) ∈ ((W p).endAt k₀).map.source :=
      (((W p).endAt k₀).mem_source_map _).2 h1
    exact ⟨((W p).endAt k₀).map (ε k₀, (x p).1.1), hO.eq_univ hO' ▸ mem_univ _,
      h1.trans_eq ((W p).isEndSystem.apply_map k₀ _ h2).symm⟩
  set j := Finset.univ.inf' ⟨p₀, Finset.mem_univ p₀⟩ j₀
  -- detection on all bundles
  have hd (p : η) {T' : MetricFrame I M 4} {F' : QuaternionBundle T'} (h : F'.IsRelative (F p) C)
      {P : Perturbation F'} {Q : (𝒟 →₀ ℝ) → Perturbation F'}
      (hPQ : (h.ends (W p) (hWC p)).AreWindowTerms (S p) φ (fun t => b (t - α)) α β P Q)
      (c : 𝒟 →₀ ℝ) (hc : s c) : (h.ends (W p) (hWC p)).solutionsUpTo (P + Q c) j = ∅ ∧
        ∀ A ∈ (h.ends (W p) (hWC p)).solutionsUpTo (P + Q c) 1,
          (P + Q c).IsOntoWith (range fun d => Q (Finsupp.single d 1)) A := by
    have h2 (A : M → FormSpace) (hA : F'.IsConnection A) :
        ∫⁻ x in {x | (W p).time x ≤ β}, ‖(P + Q c).toFun A x‖ₑ ^ 2 ∂(T p).volume ≤
          ENNReal.ofReal (v p * (β - (α + 2 * r)) * C₁ p ^ 2 + v p * r) := by
      have h2 (k : κ) : (S p c k).bound ≤ 1 := by
        rcases eq_or_ne k k₀ with rfl | hk
        · exact (show S p c k = S₀ c p from Pi.single_eq_same ..) ▸ (hs' c hc p).1
        · rw [show S p c k = 0 from Pi.single_eq_of_ne hk _]
          exact (add_zero (0 : ℝ≥0)).trans_le zero_le
      refine (hPQ.hasTerms.lintegral_toFun_add_le (hPQ.hasTerms_window c) (hv p) (s := α)
        (t := α + L) (by linarith) (by linarith) hrβ.le (fun t => ?_) (fun t => (hb1 _).1)
          hφ0 (fun t ht => hb.eq_zero _ fun h => ht ⟨by linarith [h.1], by linarith [h.2]⟩)
            (C := C₁ p) (fun k => ?_) h2 hA).trans (ENNReal.ofReal_le_ofReal ?_)
      · exact abs_le.2 ⟨neg_one_lt_zero.le.trans (Real.smoothTransition.nonneg _),
          Real.smoothTransition.le_one _⟩
      · exact Finset.single_le_sum (f := fun k => (N p k).term.bound) (fun _ _ => zero_le)
          (Finset.mem_univ k)
      · rw [add_sub_cancel_left, NNReal.coe_one, one_pow, mul_one]
        gcongr
        linarith
    obtain ⟨h3, h4⟩ := hK p h (P + Q c) (by linarith) (hPQ.hasTerms.isSliceTermAfter_add
      (hPQ.hasTerms_window c) (by linarith) h1) h2
    refine ⟨eq_empty_of_forall_notMem fun A ⟨x, d, hd, hA⟩ => h3.subset ⟨x, d, hd.trans
      (Finset.inf'_le _ (Finset.mem_univ p)), hA⟩, fun A hA => ?_⟩
    have h5 := h4 A hA
    obtain ⟨u, d, -, hz, hu, -⟩ := hA
    have h6 := ((Family.isSolution_problem_iff (fun _ _ => ()) fun _ => rfl).1 hz).1
    rw [Perturbation.family_term] at h6
    refine isOntoWith_single (V p) (fun c => hS₀ c p) (fun c => hS₁ c p) hPQ
      (fun k => (hN p k).isRegular) (r := r) (fun t ht => hφ0 t (by linarith)) hφ1 hb hL hr hrα
        (hχ p) (hU p) (hU' p) (hR p) (hR' p) (hx p) (hirr p) (hD p)
          (fun a ha => (hs' c hc p).2 a ha.1 (hm₁ p a ha)) (le_max_right (K p) 0)
            (fun a ha hv h0 t ht t' ht' hne hi htw => lt_of_mul_lt_mul_left ((hLq p).trans_le
              (hq' p (Y p) hL hLr.le ha hv h0 ht ht' hne hi htw)) hL.le) h6 hu ?_
    rw [h.isIdentification_frame.volume_eq]
    exact h5.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  obtain ⟨c, hc, hreg⟩ := exists_forall_isRegularBelow hS hφ hb' (by linarith) h0 h1 hN hNs hN' hC
    hWC hCW hM' hM hν hI hI' hs₀ hs hd
  refine ⟨φ, _, c, hφ, hb', h0, h1, fun p S' hS' hS'' P hP hPC => ?_⟩
  obtain ⟨P', Q', hPQ⟩ := (hS p).exists_areWindowTerms (W p) (hNs p) hφ hb' (by linarith) h0 h1
  refine hP.isRegularBelow hPQ.hasTerms (hPQ.hasTerms_window c) (fun k a ha => ?_) hPC
    (hreg p P' Q' hPQ)
  rcases eq_or_ne k k₀ with rfl | hk
  · rw [hS' a ha, show S p c k = S₀ c p from Pi.single_eq_same .., hS₁ c p a ha]
  · rw [hS'' k hk a ha, show S p c k = 0 from Pi.single_eq_of_ne hk _, SliceTerm.zero_function]

end FurtherProofs.Orbifold
