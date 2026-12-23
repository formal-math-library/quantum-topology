/-
Regular perturbations of the equation of anti-self-duality on a four-orbifold with groups of
symmetries on the ends.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Companion.Energies
import Canon.Lemmas.FurtherProofs.Orbifold.Twin.Combinations
import Canon.Lemmas.FurtherProofs.Orbifold.Twin.Kept
import Canon.Lemmas.FurtherProofs.Orbifold.Window.Families
import Canon.Lemmas.FurtherProofs.Orbifold.Window.FlatBound
import Canon.Lemmas.FurtherProofs.Orbifold.Window.IrreducibleSlices
import Canon.Lemmas.FurtherProofs.Orbifold.Window.NoFlat
import Canon.Lemmas.FurtherProofs.Orbifold.Window.Periods
import Canon.Lemmas.FurtherProofs.Orbifold.Window.RegularWindows
import Canon.Lemmas.FurtherProofs.Orbifold.Window.ShortWindows

/-!
# Regular perturbations in given windows

On the ends of a four-orbifold the perturbations of the slices are switched on between two given
times.  In a short window before there are further perturbations by twin traces.  If groups of
symmetries of the slices make all solutions irreducible there, then for some coefficients all
solutions of dimension at most one are regular.

## Main result

* `FurtherProofs.Orbifold.exists_isRegularTo_of_isSymmetryGroup`
-/

open scoped Manifold ContDiff NNReal Quaternion Topology
open Filter Set TopologicalSpace
open InstantonFloer.Closed (OrientedFrame)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace RegularPart

section Slices

variable {κ : Type*} {N : κ → SliceDatum (𝓡 3)} {U : ∀ k, Opens (RegularPart (𝓡 3) (N k).Slice)}
  {o : ∀ k, Manifold.Orientation (𝓡 3) (U k)} {e : ∀ k, OrientedFrame (o k)}
  {R : ∀ k, Set (N k).Slice} {χ : ∀ k, (ℝ → U k) → ℝ}
  {V : ∀ k, (N k).bundle.Trivialization (e k)} {𝒟 : Type*}
  {D : 𝒟 → ∀ k, TwinData {y : U k | y.1.1 ∈ R k}} {S : (𝒟 →₀ ℝ) → ∀ k, SliceTerm (N k).bundle}
  (hS : ∀ c k, (S c k).IsSmoothTerm)
  (hS' : ∀ c k a, (N k).bundle.IsConnection a → (S c k).function a =
    c.sum fun d r => r * (D d k).eval (e k) (χ k) ((V k).connection a))
include hS hS'

/-- The terms are linear in the coefficients. -/
private theorem isLinearSystem : IsLinearSystem S :=
  ⟨hS, fun c k a ha => (hS' c k a ha).trans <| Finsupp.sum_congr fun d _ => by
    rw [hS' _ k a ha, Finsupp.sum_single_index (zero_mul _), one_mul]⟩

variable (hχ : ∀ k, IsSign {y : U k | y.1.1 ∈ R k} (χ k))
include hχ

/-- The terms are perturbations by twin traces. -/
private theorem isTerm (c : 𝒟 →₀ ℝ) (k : κ) : TwinBundle.IsTerm ⟨(N k).bundle, V k, χ k, hχ k⟩
    (c.support.toList.map fun d => (c d, D d k)) (S c k) := ⟨hS c k, fun ha => by
  rw [hS' c k _ ha, TwinBundle.eval, List.map_map]
  exact (Finset.sum_map_toList _ _).symm⟩

/-- **A combination which acts on all flat connections** of all slices. -/
private theorem exists_forall_toFun_ne_zero [Finite κ] [∀ k, ConnectedSpace (N k).Slice]
    (hD : ∀ k (D' : TwinData {y : U k | y.1.1 ∈ R k}), ∃ d, D d k = D' ∧
      ∀ l ≠ k, ∀ χ A, (D d l).eval (e l) χ A = 0)
    (hU : ∀ k, IsFull (U k)) (hU' : ∀ k, ∃ x, ∀ y : U k, y.1.1 ≠ x) (hR : ∀ k, IsOpen (R k))
    (hR' : ∀ k, IsPreconnected (R k)) (hR0 : ∀ k, (R k).Nonempty)
    (hirr : ∀ k a, (0 : SliceTerm (N k).bundle).IsCritical a →
      (N k).bundle.IsIrreducibleOver (R k) a) :
    ∃ c, ∀ k a, (0 : SliceTerm (N k).bundle).IsCritical a → (S c k).toFun a ≠ 0 := by
  cases nonempty_fintype κ
  choose x hx using hU'
  choose π hπ using fun k => TwinBundle.exists_forall_toFun_ne_zero (hU k) (hx k) (hR k) (hR' k)
    (hR0 k) (Y := fun _ : Unit => ⟨(N k).bundle, V k, χ k, hχ k⟩) fun _ => hirr k
  choose d hd hd' using hD
  refine ⟨∑ k, ((π k).map fun t => Finsupp.single (d k t.2) t.1).sum, fun k => hπ k () _
    ⟨hS _ k, fun {a} ha => ?_⟩⟩
  have h1 (c : 𝒟 →₀ ℝ) : (S c k).function a = Finsupp.linearCombination ℝ
      (fun d => (D d k).eval (e k) (χ k) ((V k).connection a)) c := hS' c k a ha
  rw [h1, map_sum, Finset.sum_eq_single k]
  · rw [map_list_sum, List.map_map]
    refine congrArg List.sum (List.map_congr_left fun t _ => ?_)
    rw [Function.comp_apply, Finsupp.linearCombination_single, hd, smul_eq_mul]
  · intro l _ hl
    rw [map_list_sum, List.map_map]
    refine List.sum_eq_zero fun r hr => ?_
    obtain ⟨t, -, rfl⟩ := List.mem_map.1 hr
    rw [Function.comp_apply, Finsupp.linearCombination_single, hd' l _ k hl.symm, smul_zero]
  · exact fun h => absurd (Finset.mem_univ k) h

end Slices

/-- There are twin data whose function is zero. -/
private theorem exists_eval_eq_zero {X : Type*} [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X] [IsManifold (𝓡 3) ∞ X]
    {o : Manifold.Orientation (𝓡 3) X} (e : OrientedFrame o) (R : Set X) :
    ∃ D : TwinData R, ∀ χ A, D.eval e χ A = 0 := by
  obtain ⟨D⟩ := (infinite_twinData R).nonempty
  exact ⟨{ D with f := 0, contDiff_f := contDiff_const }, fun χ A => by
    simp [TwinData.eval, TwinData.cylinder, InstantonFloer.Closed.CylinderData.eval]⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type} [TopologicalSpace M] [OrbifoldSpace I M] [T2Space M]
  [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M] {κ : Type} [Finite κ] {ε : κ → ℝ}
  {N : κ → SliceDatum (𝓡 3)} [∀ k, IsNearlyDouble (𝓡 3) (N k).Slice] {T : MetricFrame I M 4}
  {F : QuaternionBundle T} {W : F.Ends N ε} {U : ∀ k, Opens (RegularPart (𝓡 3) (N k).Slice)}
  {o : ∀ k, Manifold.Orientation (𝓡 3) (U k)} {e : ∀ k, OrientedFrame (o k)}
  {R : ∀ k, Set (N k).Slice} {χ : ∀ k, (ℝ → U k) → ℝ}

/-- **Regular perturbations** by twin traces between two given times of the ends. -/
theorem exists_isRegularTo_of_isSymmetryGroup (hN : ∀ k, (N k).IsMorse)
    (hNs : ∀ k, (N k).term.IsSmoothTerm)
    (hN' : ∀ k s t, (((N k).family Unit).problem fun _ _ => ()).IsRegularTo
      {z | z.2 ∈ (N k).cylinder.between (fun _ => s) fun _ => t} 1)
    (hW : ∀ Z : Set M, IsClopenOnStrata I Z → Z.Nonempty → ∃ y ∈ Z, 0 < W.time y)
    (hM : IsSharp I M) (hν : HasIndexStep 2 I M) (hI : ∀ x : M, ¬IsClopenOnStrata I {x})
    (hI' : ∀ x : M, HasSignChart 4 I x) (V : ∀ k, (N k).bundle.Trivialization (e k))
    (hχ : ∀ k, IsSign {y : U k | y.1.1 ∈ R k} (χ k)) (hU : ∀ k, IsFull (U k))
    (hU' : ∀ k, ∃ x, ∀ y : U k, y.1.1 ≠ x) (hR : ∀ k, IsOpen (R k))
    (hR' : ∀ k, IsPreconnected (R k)) (hR0 : ∀ k, (R k).Nonempty)
    (hirr : ∀ k a, (0 : SliceTerm (N k).bundle).IsCritical a →
      (N k).bundle.IsIrreducibleOver (R k) a)
    {G : ∀ k, Subgroup ((N k).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])} (hG : ∀ k, (N k).IsSymmetryGroup (G k))
    (hGR : ∀ k, G k ≤ (N k).bundle.innerOver (R k))
    (hred : ∀ k a, (N k).bundle.IsConnection a → ¬(N k).bundle.IsIrreducibleOver (R k) a →
      ∃ u ∈ G k, u ≠ 1 ∧ ∃ c, ∃ h : (N k).bundle.IsTurn (N k).bundle u c, h.carry a = a)
    {α β : ℝ} (hα : 1 / 4 < α) (hβ : α < β) :
    ∃ (φ b : ℝ → ℝ) (π : ∀ k, List (ℝ × TwinData {y : U k | y.1.1 ∈ R k})), ContDiff ℝ ∞ φ ∧
      ContDiff ℝ ∞ b ∧ (∀ t ≤ α, φ t = 0 ∧ b t = 0) ∧ (∀ t, β ≤ t → φ t = 1 ∧ b t = 0) ∧
        ∀ S : ∀ k, SliceTerm (N k).bundle,
          (∀ k, TwinBundle.IsTerm ⟨(N k).bundle, V k, χ k, hχ k⟩ (π k) (S k)) →
            ∀ P : Family F Unit, W.HasWindow φ b S P →
              ∀ x, (P.problem fun _ _ => ()).IsRegularTo {z | z.2 ∈ W.withLimits x} 1 := by
  classical
  cases nonempty_fintype κ
  have (k : κ) : ConnectedSpace (N k).Slice := (hN k).connectedSpace
  -- the data
  choose Z hZ using fun k => exists_eval_eq_zero (e k) {y : U k | y.1.1 ∈ R k}
  have : Nonempty (∀ k, TwinData {y : U k | y.1.1 ∈ R k}) := ⟨Z⟩
  let 𝒟 := ℕ × ∀ k, TwinData {y : U k | y.1.1 ∈ R k}
  let D (d : 𝒟) := d.2
  have hD (k) (D' : TwinData {y : U k | y.1.1 ∈ R k}) : ∃ d : 𝒟, D d k = D' ∧
      ∀ l ≠ k, ∀ χ A, (D d l).eval (e l) χ A = 0 :=
    ⟨(0, Function.update Z k D'), Function.update_self k D' Z, fun l hl χ A => by
      rw [show D (0, Function.update Z k D') l = Z l from Function.update_of_ne hl ..]
      exact hZ l χ A⟩
  let Y (k : κ) : TwinBundle (N k).frame (e k) (R k) := ⟨(N k).bundle, V k, χ k, hχ k⟩
  obtain ⟨S, hS, hS', hs⟩ := TwinBundle.exists_combinations Y D
  obtain ⟨c₀, hc₀⟩ := exists_forall_toFun_ne_zero hS hS' hχ hD hU hU' hR hR' hR0 hirr
  have hx (k : κ) : ∃ x : U k, x.1.1 ∈ R k := by
    obtain ⟨_, hx, x, rfl⟩ := (hU k).dense.inter_open_nonempty (R k) (hR k) (hR0 k)
    exact ⟨x, hx⟩
  choose x₀ hx₀ using hx
  -- the times
  obtain ⟨r, hr, hrα, hrβ⟩ : ∃ r > 0, r + 1 / 4 < α ∧ α + 2 * r < β := by
    have h1 := min_le_left (α - 1 / 4) ((β - α) / 2)
    have h2 := min_le_right (α - 1 / 4) ((β - α) / 2)
    exact ⟨min (α - 1 / 4) ((β - α) / 2) / 2, by positivity, by linarith, by linarith⟩
  -- the energy
  obtain ⟨v, hv⟩ := W.isEndSystem.exists_volume_Icc_le
  let C₁ : ℝ≥0 := ∑ k, (N k).term.bound
  obtain ⟨K, j₀, hK⟩ := W.exists_forall_lintegral_energyDensity_le hN isClosed_univ
    (fun _ _ => mem_univ _) (fun Z hZ h => hW Z hZ (by simpa using h)) hM hI hI'
      (v * (β - (α + 2 * r)) * C₁ ^ 2 + v * r)
  choose q hq hq' using fun k => TwinBundle.exists_le_integral_sliceEnergy (T := (N k).frame)
    (e := e k) (hU k) (hR k) (hR' k) (hx₀ k)
  have hsmall (f : ℝ → ℝ) (hf : Continuous f) (h0 : f 0 = 0) {r : ℝ} (hr : 0 < r) :
      ∀ᶠ t in 𝓝[>] (0 : ℝ), f t < r :=
    ((hf.tendsto' 0 0 h0).eventually_lt_const hr).filter_mono nhdsWithin_le_nhds
  obtain ⟨L, hL, hLr, hLq⟩ : ∃ L > 0, 2 * L < r ∧ ∀ k, L * max K 0 < q k * r :=
    (eventually_mem_nhdsWithin.and ((hsmall (2 * ·) (by fun_prop) (by simp) hr).and
      (eventually_all.2 fun k => hsmall (· * max K 0) (by fun_prop) (by simp)
        (mul_pos (hq k) hr)))).exists
  obtain ⟨b, hb, hb1⟩ := exists_isWindow_le hL
  -- small coefficients
  choose m hm hm₁ using fun k => (S c₀ k).exists_forall_le_norm (hc₀ k)
  obtain ⟨s, ⟨c₁, hc₁⟩, hs, hs'⟩ := hs c₀ hm one_pos
  -- the weights
  set φ : ℝ → ℝ := fun t => Real.smoothTransition ((t - (α + 2 * r)) / (β - (α + 2 * r)))
  have hφ : ContDiff ℝ ∞ φ := Real.smoothTransition.contDiff.comp (by fun_prop)
  have hφ0 (t : ℝ) (ht : t ≤ α + 2 * r) : φ t = 0 :=
    Real.smoothTransition.zero_of_nonpos <|
      div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  have hφ1 (t : ℝ) (ht : β ≤ t) : φ t = 1 :=
    Real.smoothTransition.one_of_one_le ((one_le_div (by linarith)).2 (by linarith))
  have hb' : ContDiff ℝ ∞ fun t => b (t - α) := hb.contDiff.comp (by fun_prop)
  have h0 (t : ℝ) (ht : t ≤ α) : φ t = 0 ∧ b (t - α) = 0 :=
    ⟨hφ0 t (by linarith), hb.eq_zero _ fun h => by linarith [h.1]⟩
  have h1 (t : ℝ) (ht : β ≤ t) : φ t = 1 ∧ b (t - α) = 0 :=
    ⟨hφ1 t ht, hb.eq_zero _ fun h => by linarith [h.2]⟩
  have hWM (O : Set M) (hO : IsClopen O) (hO' : O.Nonempty) : ∃ y ∈ O, 0 < W.time y :=
    hW O (isClopenOnStrata hO) hO'
  -- detection on all bundles
  have hd {T' : MetricFrame I M 4} {F' : QuaternionBundle T'} (h : F'.IsRelative F univ)
      {P : Perturbation F'} {Q : (𝒟 →₀ ℝ) → Perturbation F'}
      (hPQ : (h.ends W fun _ _ => mem_univ _).AreWindowTerms S φ (fun t => b (t - α)) α β P Q)
      (c : 𝒟 →₀ ℝ) (hc : s c) : (h.ends W fun _ _ => mem_univ _).solutionsUpTo (P + Q c) j₀ = ∅ ∧
        ∀ A ∈ (h.ends W fun _ _ => mem_univ _).solutionsUpTo (P + Q c) 1,
          (P + Q c).IsOntoWith (range fun d => Q (Finsupp.single d 1)) A := by
    have h2 (A : M → FormSpace) (hA : F'.IsConnection A) :
        ∫⁻ x in {x | W.time x ≤ β}, ‖(P + Q c).toFun A x‖ₑ ^ 2 ∂T.volume ≤
          ENNReal.ofReal (v * (β - (α + 2 * r)) * C₁ ^ 2 + v * r) := by
      refine (hPQ.hasTerms.lintegral_toFun_add_le (hPQ.hasTerms_window c) hv (s := α)
        (t := α + L) (by linarith) (by linarith) hrβ.le (fun t => ?_) (fun t => (hb1 _).1)
          hφ0 (fun t ht => hb.eq_zero _ fun h => ht ⟨by linarith [h.1], by linarith [h.2]⟩)
            (C := C₁) (fun k => ?_) (fun k => (hs' c hc k).1) hA).trans
              (ENNReal.ofReal_le_ofReal ?_)
      · exact abs_le.2 ⟨neg_one_lt_zero.le.trans (Real.smoothTransition.nonneg _),
          Real.smoothTransition.le_one _⟩
      · exact Finset.single_le_sum (f := fun k => (N k).term.bound) (fun _ _ => zero_le)
          (Finset.mem_univ k)
      · rw [add_sub_cancel_left, NNReal.coe_one, one_pow, mul_one]
        gcongr
        linarith
    obtain ⟨h3, h4⟩ := hK h (P + Q c) (by linarith) (hPQ.hasTerms.isSliceTermAfter_add
      (hPQ.hasTerms_window c) (by linarith) h1) h2
    refine ⟨h3, fun A hA => ?_⟩
    have h5 := h4 A hA
    obtain ⟨u, d, -, hz, hu, -⟩ := hA
    have h6 := ((Family.isSolution_problem_iff (fun _ _ => ()) fun _ => rfl).1 hz).1
    rw [Perturbation.family_term] at h6
    have hT := isTerm hS hS' hχ c
    refine hPQ.isOntoWith_of_lt_integral (k := fun k => k) (r := r) (fun k => (hN k).isRegular)
      (fun t ht => hφ0 t (by linarith)) hφ1 hb hL hr hrα (fun Z hZ hne => ?_) V hχ hU hR hR' hx₀
        (fun k D' => ?_) (fun k => (hT k).dependsOnTwins)
          (fun k a ha => (hs' c hc k).2 a ha.1 (hm₁ k a ha)) (fun k => ?_) (le_max_right K 0)
            (fun k a ha hv h0 t ht t' ht' hne hi htw => lt_of_mul_lt_mul_left ((hLq k).trans_le
              (hq' k (Y k) hL hLr.le ha hv h0 ht ht' hne hi htw)) hL.le) h6 hu (fun k t ht => ?_) ?_
    · obtain ⟨y, hyZ, hy⟩ := hWM Z hZ hne
      obtain ⟨k, p, hp, rfl⟩ := W.isEndSystem.exists_map_eq hy
      exact ⟨k, _, hyZ, (W.endAt k).map.map_source hp⟩
    · obtain ⟨d, hd, hd'⟩ := hD k D'
      refine ⟨d, fun a ha => ?_, fun l hl a ha => ?_⟩
      · rw [hS' _ k a ha, Finsupp.sum_single_index (zero_mul _), one_mul, hd]
      · rw [hS' _ l a ha, Finsupp.sum_single_index (zero_mul _), hd' l hl, mul_zero]
    · obtain ⟨O, hO, hO', h⟩ := TwinBundle.exists_isOpen_forall_toFun_eq_zero (T := (N k).frame)
        (e := e k) (hU' k).choose_spec (c.support.toList.map fun d => (c d, D d k))
      exact ⟨O, hO, hO', h (Y k) _ (hT k)⟩
    · exact QuaternionBundle.Ends.isIrreducibleOver_slice hφ hb' (fun t ht => h0 t (by linarith)) h1
        hPQ.hasTerms (hPQ.hasTerms_window c) (hN k).isRegular (hG k)
          (fun h hu => (hT k).keeps h (hGR k hu)) (hred k) h6 hu (by linarith [ht.1])
    · rw [h.isIdentification_frame.volume_eq]
      exact h5.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  obtain ⟨c, -, hreg⟩ := exists_forall_isRegularBelow (η := Unit) (N := fun _ => N)
    (F := fun _ => F) (W := fun _ => W) (S := fun _ => S)
    (fun _ => isLinearSystem hS hS') hφ hb' (by linarith) h0 h1 (fun _ => hN) (fun _ => hNs)
      (fun _ => hN') isClosed_univ (fun _ _ _ => mem_univ _)
        (fun _ Z hZ h => hW Z hZ (by simpa using h)) (fun _ => hWM) hM hν hI hI' hc₁ hs
          fun _ => hd
  obtain ⟨P', Q', hPQ⟩ := (isLinearSystem hS hS').exists_areWindowTerms W hNs hφ hb'
    (by linarith) h0 h1
  refine ⟨φ, _, fun k => c.support.toList.map fun d => (c d, D d k), hφ, hb', h0, h1,
    fun S' hS'' P hP x => ?_⟩
  have hu (P : Perturbation F) : P.IsWithin univ :=
    ⟨subset_univ _, fun h _ _ => congrFun (congrArg _ ((eqOn_univ _ _).1 h)) _⟩
  exact ((hP.isRegularBelow hPQ.hasTerms (hPQ.hasTerms_window c) (fun k a ha =>
    ((hS'' k).function_eq ha).trans ((isTerm hS hS' hχ c k).function_eq ha).symm)
      ⟨hu _, fun _ => hu _⟩ (hreg () P' Q' hPQ)).isRegularTo_self x).mono fun z hz => ⟨hz, trivial⟩

end FurtherProofs.Orbifold
