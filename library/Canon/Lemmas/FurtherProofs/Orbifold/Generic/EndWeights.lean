/-
Slice terms with weights on the ends of a four-dimensional orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Generic.LateFamily

/-!
# Slice terms with weights on the ends

On each end of a four-dimensional orbifold the term of a slice is multiplied by a function of the
time.  Together these are a perturbation of the equation of anti-self-duality.

## Main results

* `FurtherProofs.Orbifold.Perturbation.HasSmoothBounds.add`: sums of smooth perturbations.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.exists_isWeightedTerm`: the perturbation.
-/

open scoped Manifold ContDiff Quaternion NNReal Topology
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

/-- **Sums of perturbations with bounded derivatives.** -/
theorem Perturbation.HasSmoothBounds.add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*} [TopologicalSpace M]
    [OrbifoldSpace I M] [MeasurableSpace M] [BorelSpace M] {T : MetricFrame I M 4}
    {F : QuaternionBundle T} {P Q : Perturbation F} (hP : P.HasSmoothBounds)
    (hQ : Q.HasSmoothBounds) : (P + Q).HasSmoothBounds := by
  have hc {R : Perturbation F} (hR : R.HasSmoothBounds) {A a : M → FormSpace}
      (hA : F.IsConnection A) (ha : F.IsConnection a) (x : M) :
      ContDiff ℝ ∞ fun s : ℝ => R.toFun (A + s • a) x := by
    have h1 : F.forms.IsSmoothFamily univ fun c : Fin 1 → ℝ => A + c 0 • a :=
      hA.1.isSmoothFamily.add (ha.1.isSmoothFamily_smul (contDiff_apply ℝ ℝ 0))
    exact (contDiffOn_univ.1 ((hR.isSmoothFamily h1 fun c =>
      hA.add (ha.smul contMDiff_const)).contDiffOn x)).comp
        (contDiff_pi.2 fun _ : Fin 1 => contDiff_id)
  have hd {A a : M → FormSpace} (hA : F.IsConnection A) (ha : F.IsConnection a) (m : ℕ) (x : M) :
      iteratedDeriv m (fun s : ℝ => (P + Q).toFun (A + s • a) x) 0 =
        iteratedDeriv m (fun s : ℝ => P.toFun (A + s • a) x) 0 +
          iteratedDeriv m (fun s : ℝ => Q.toFun (A + s • a) x) 0 :=
    iteratedDeriv_fun_add ((hc hP hA ha x).of_le (mod_cast le_top)).contDiffAt
      ((hc hQ hA ha x).of_le (mod_cast le_top)).contDiffAt
  refine ⟨fun h hA => (hP.isSmoothFamily h hA).add (hQ.isSmoothFamily h hA), fun hK => ?_,
    fun m => ?_, fun m => ?_, ?_⟩
  · obtain ⟨L, hL, h1⟩ := hP.exists_isCompact hK
    obtain ⟨L', hL', h2⟩ := hQ.exists_isCompact hK
    refine ⟨L ∪ L', hL.union hL', fun f hf x hx => ?_⟩
    rw [mem_union, not_or] at hx
    exact (congrArg₂ (· + ·) (h1 f hf x hx.1) (h2 f hf x hx.2)).trans (add_zero _)
  · obtain ⟨C, hC⟩ := hP.exists_iteratedDeriv_le m
    obtain ⟨D, hD⟩ := hQ.exists_iteratedDeriv_le m
    refine ⟨C + D, fun A a x hA ha => ?_⟩
    rw [hd hA ha]
    refine (enorm_add_le _ _).trans ((add_le_add (hC A a x hA ha) (hD A a x hA ha)).trans ?_)
    rw [ENNReal.coe_add, add_mul]
    exact add_le_add (mul_le_mul' le_rfl (pow_le_pow_left' le_self_add _))
      (mul_le_mul' le_rfl (pow_le_pow_left' le_add_self _))
  · obtain ⟨C, hC⟩ := hP.exists_gradient_iteratedDeriv_le m
    obtain ⟨D, hD⟩ := hQ.exists_gradient_iteratedDeriv_le m
    refine ⟨C + D, fun A a x hA ha => ?_⟩
    have h1 := F.values.gradient_add ((hP.isSmooth_iteratedDeriv hA ha (m + 1)).isDiffAt x)
      ((hQ.isSmooth_iteratedDeriv hA ha (m + 1)).isDiffAt x)
    rw [funext fun y => hd hA ha (m + 1) y]
    refine (congrArg enorm h1).trans_le ((enorm_add_le _ _).trans
      ((add_le_add (hC A a x hA ha) (hD A a x hA ha)).trans ?_))
    rw [ENNReal.coe_add, add_mul, add_mul]
    exact add_le_add
      (mul_le_mul' (mul_le_mul' le_rfl (pow_le_pow_left' le_self_add _))
        (add_le_add le_self_add (mul_le_mul' le_self_add le_self_add)))
      (mul_le_mul' (mul_le_mul' le_rfl (pow_le_pow_left' le_add_self _))
        (add_le_add le_add_self (mul_le_mul' le_add_self le_add_self)))
  · obtain ⟨C, hC⟩ := hP.exists_majorant_le
    obtain ⟨D, hD⟩ := hQ.exists_majorant_le
    refine ⟨C + D, fun a x ha => ?_⟩
    rw [ENNReal.coe_add, add_mul]
    exact add_le_add (hC a x ha) (hD a x ha)

namespace QuaternionBundle.Ends

/-- The derivatives of a function which is constant on both sides are bounded. -/
private theorem exists_abs_iteratedDeriv_le {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) {ε R R' c : ℝ}
    (hε : ε * ε = 1) (h0 : ∀ t, ε * t ≤ R → φ t = 0) (h1 : ∀ t, R' ≤ ε * t → φ t = c) (m : ℕ) :
    ∃ C, ∀ t, |iteratedDeriv m φ t| ≤ C := by
  obtain ⟨C, hC⟩ := ((isCompact_Icc (a := R) (b := R')).image
    (continuous_const_mul ε)).exists_bound_of_continuousOn
      (hφ.continuous_iteratedDeriv m (mod_cast le_top)).continuousOn
  have h2 {t a : ℝ} (ha : |a| ≤ |c|) (h : φ =ᶠ[𝓝 t] fun _ => a) : |iteratedDeriv m φ t| ≤ |c| := by
    rw [h.iteratedDeriv_eq, iteratedDeriv_const]
    split_ifs
    exacts [ha, by simp]
  refine ⟨max C |c|, fun t => ?_⟩
  have ht := (continuous_const_mul ε).continuousAt (x := t)
  rcases lt_or_ge (ε * t) R with h | h
  · exact (h2 (by simp) ((ht.eventually_lt_const h).mono fun s hs => h0 s hs.le)).trans
      (le_max_right _ _)
  rcases lt_or_ge R' (ε * t) with h' | h'
  · exact (h2 le_rfl ((ht.eventually_const_lt h').mono fun s hs => h1 s hs.le)).trans
      (le_max_right _ _)
  · exact (hC t ⟨ε * t, ⟨h, h'⟩, (mul_assoc _ _ _).symm.trans
      (by rw [hε, one_mul])⟩).trans (le_max_left _ _)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {E' : Type*}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [MeasurableSpace E']
  [BorelSpace E'] {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ} [I.Boundaryless] [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace M] [BorelSpace M] [J.Boundaryless] [Finite κ]

omit [I.Boundaryless] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [J.Boundaryless] [Finite κ] in
/-- The times at which the terms live are those of the weights. -/
theorem iUnion_image_subset (W : F.Ends N ε) {Z : ∀ k, Set (N k).Slice} {φ : κ → ℝ → ℝ}
    {L : Set ℝ} (hL : IsClosed L) (hL0 : ∀ t ∈ L, 0 < t) (h : ∀ k t, φ k t ≠ 0 → ε k * t ∈ L) :
    ⋃ k, (W.endAt k).map '' tsupport (φ k) ×ˢ Z k ⊆ W.time ⁻¹' L := by
  refine iUnion_subset fun k => image_subset_iff.2 fun p hp => ?_
  have h1 : ε k * p.1 ∈ L :=
    closure_minimal (h k) (hL.preimage (continuous_const_mul (ε k))) hp.1
  rwa [mem_preimage, mem_preimage, W.time_map k (hL0 _ h1)]

/-- **Slice terms with weights on the ends** are a perturbation.  The term on an end lives over each
closed set of the slice over which the slice term lives. -/
theorem exists_isWeightedTerm (W : F.Ends N ε) (S : ∀ k, SliceTerm (N k).bundle)
    {Z : ∀ k, Set (N k).Slice} (hZ : ∀ k, IsClosed (Z k))
    (hSZ : ∀ k, _root_.DependsOn (S k).majorant.toFun (Z k)) {φ : κ → ℝ → ℝ}
    (hφ : ∀ k, ContDiff ℝ ∞ (φ k)) {R R' c : ℝ} (hR : 0 < R)
    (h0 : ∀ k t, ε k * t ≤ R → φ k t = 0) (h1 : ∀ k t, R' ≤ ε k * t → φ k t = c) :
    ∃ P : Perturbation F, P.support = ⋃ k, (W.endAt k).map '' tsupport (φ k) ×ˢ Z k ∧
      _root_.DependsOn P.majorant.toFun P.support ∧ P.IsLocalOver W.time ∧
      (∀ k, (W.toEnd k).IsWeightedTerm (S k) (φ k) {t | 0 < ε k * t} P.toFun) ∧
        ((∀ k, (S k).IsSmoothTerm) → P.HasSmoothBounds) := by
  have := Fintype.ofFinite κ
  have h (s : Finset κ) : ∃ P : Perturbation F,
      P.support = ⋃ k ∈ s, (W.endAt k).map '' tsupport (φ k) ×ˢ Z k ∧
      _root_.DependsOn P.majorant.toFun P.support ∧ P.IsLocalOver W.time ∧
      (∀ k ∉ s, ∀ A, ∀ x ∈ (W.toEnd k).toEnd.map.target, P.toFun A x = 0) ∧
      (∀ k ∈ s, (W.toEnd k).IsWeightedTerm (S k) (φ k) {t | 0 < ε k * t} P.toFun) ∧
        ((∀ k, (S k).IsSmoothTerm) → P.HasSmoothBounds) := by
    induction s using Finset.cons_induction with
    | empty => exact ⟨0, by simp; rfl, fun _ _ _ => rfl, fun _ _ _ _ => rfl,
        fun _ _ _ _ _ => rfl, by simp, fun _ => Perturbation.hasSmoothBounds_zero⟩
    | cons k s hk ih =>
      obtain ⟨P, hPR, hPJ, hPl, hP0, hP, hPs⟩ := ih
      have hφ0 (t : ℝ) (ht : t ∈ tsupport (φ k)) : R ≤ ε k * t :=
        closure_minimal (fun t (ht : φ k t ≠ 0) => not_lt.1 fun h => ht (h0 k t h.le))
          (isClosed_le continuous_const (continuous_const_mul (ε k))) ht
      obtain ⟨Q, hQ, hQs, hQJ, hQl, hQ'⟩ := W.isEndSystem.exists_isWeightedTerm_over
        (Φ := W.toEnd) k (S k) (hZ k) (hSZ k) (hφ k)
          (exists_abs_iteratedDeriv_le (hφ k) (W.sign_mul_self k) (h0 k) (h1 k)) hR hφ0
      have hQt (x) (hx : x ∈ Q.support) : x ∈ (W.toEnd k).toEnd.map.target := by
        obtain ⟨p, hp, rfl⟩ := hQs ▸ hx
        exact (W.toEnd k).toEnd.map.map_source
          (((W.toEnd k).toEnd.mem_source_map p).2 (hR.trans_le (hφ0 _ hp.1)))
      have hd {l m : κ} (hlm : l ≠ m) {x : M} (hx : x ∈ (W.toEnd l).toEnd.map.target) :
          x ∉ (W.toEnd m).toEnd.map.target := (W.isEndSystem.disjoint hlm).notMem_of_mem_left hx
      have hy {l : κ} {t : ℝ} (ht : 0 < ε l * t) (y : (N l).Slice) :
          (W.toEnd l).toEnd.map (t, y) ∈ (W.toEnd l).toEnd.map.target :=
        (W.toEnd l).toEnd.map.map_source (((W.toEnd l).toEnd.mem_source_map (t, y)).2 ht)
      have hQ0 {l : κ} (hl : l ≠ k) (A) {x} (hx : x ∈ (W.toEnd l).toEnd.map.target) :
          Q.toFun A x = 0 := Q.eq_zero fun h => hd hl hx (hQt x h)
      refine ⟨P + Q, ?_, fun f g hfg => congrArg₂ (· + ·) (hPJ fun x hx => hfg x (.inl hx))
        (hQJ fun x hx => hfg x (.inr hx)), hPl.add hQl, fun l hl A x hx => ?_, fun l hl => ?_,
          fun h => (hPs h).add (hQ' (h k))⟩
      · simp only [Finset.mem_cons, iUnion_iUnion_eq_or_left]
        exact (congrArg₂ (· ∪ ·) hPR hQs).trans (union_comm _ _)
      · rw [Finset.mem_cons, not_or] at hl
        exact (congrArg₂ (· + ·) (hP0 l hl.2 A x hx) (hQ0 hl.1 A hx)).trans (add_zero _)
      · rcases Finset.mem_cons.1 hl with rfl | hl
        · exact fun A hA t ht y =>
            (congrArg₂ (· + ·) (hP0 l hk A _ (hy ht y)) (hQ A hA t ht y)).trans (zero_add _)
        · exact fun A hA t ht y => (congrArg₂ (· + ·) (hP l hl A hA t ht y)
            (hQ0 (ne_of_mem_of_not_mem hl hk) A (hy ht y))).trans (add_zero _)
  obtain ⟨P, hPR, hPJ, hPl, -, hP, hPs⟩ := h Finset.univ
  exact ⟨P, by simpa using hPR, hPJ, hPl, fun k => hP k (Finset.mem_univ k), hPs⟩

end QuaternionBundle.Ends

end FurtherProofs.Orbifold
