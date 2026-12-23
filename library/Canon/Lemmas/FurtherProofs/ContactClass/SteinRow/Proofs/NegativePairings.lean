/-
Tips of many-fold fingers make the pairings of a wound diagram negative.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.NegativePairing
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Proofs.FibrePairing
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.TipValues

/-!
# Negative pairings by fingers

One of the lower circles of a Heegaard surface is where a map to the circle takes the value `-1`,
and the map turns once backwards along the meridian.  Let the pairing of a class be negative on its
fibre.  The other lower circles are moved to have tips of `N`-fold fingers beside the longitude, and
the longitude is wound once forth and back over the first one.  With the basepoint in the tip of the
longitude a periodic domain without negative multiplicities is a positive multiple of the fibre, up
to an error that the fingers make small.  So for large `N` its pairing is negative.

## Main results

* `FurtherProofs.ContactClass.eq_zero_of_coefficient_bounds`: the estimate.
* `FurtherProofs.ContactClass.exists_forall_hasNegativePairings`: the theorem.
-/

open scoped Manifold ContDiff Topology Real
open Set Function Filter unitInterval Manifold HeegaardFloer FloerAnalysis FloerAnalysis.Isotopy
open FloerAnalysis.Surgery FloerAnalysis.SpinAdmissible
open Manifold3 (circleSet IsPeriodicDomain)

noncomputable section

namespace FurtherProofs.ContactClass

/-- **The estimate.**  Let all coefficients `v` but one be small against `M`, and `M` be made up by
their sum with the weights `m`.  If the sum with the weights `η` is not positive, while that with
`k m` would be, for a negative `k`, then `M` vanishes. -/
theorem eq_zero_of_coefficient_bounds {J : Type*} [Fintype J] {v : J → ℤ} {m η : J → ℝ} {i₀ : J}
    {k M N : ℝ} (hi₀ : k * m i₀ = η i₀) (hk : k ≤ -1) (hM : 0 ≤ M)
    (hN : 2 * ∑ j, |k * m j - η j| < N) (hround : ∑ j, (v j : ℝ) * m j = -M)
    (hbound : ∀ j, j ≠ i₀ → N * |(v j : ℝ)| ≤ 2 * M) (hpair : ∑ j, (v j : ℝ) * η j ≤ 0) :
    M = 0 := by
  set B := ∑ j, |k * m j - η j| with hB
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun j _ => abs_nonneg _
  have hN0 : 0 < N := (mul_nonneg zero_le_two hB0).trans_lt hN
  have hle : N * ∑ j, (v j : ℝ) * (k * m j - η j) ≤ 2 * M * B := by
    rw [Finset.mul_sum, hB, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    by_cases hj : j = i₀
    · subst hj
      simp [hi₀]
    · calc N * (v j * (k * m j - η j)) ≤ |N * (v j * (k * m j - η j))| := le_abs_self _
        _ = N * |(v j : ℝ)| * |k * m j - η j| := by rw [abs_mul, abs_mul, abs_of_pos hN0, mul_assoc]
        _ ≤ _ := mul_le_mul_of_nonneg_right (hbound j hj) (abs_nonneg _)
  have hsub : ∑ j, (v j : ℝ) * (k * m j - η j) =
      k * ∑ j, (v j : ℝ) * m j - ∑ j, (v j : ℝ) * η j := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [hsub, hround] at hle
  by_contra hne
  have hMp : 0 < M := lt_of_le_of_ne hM (Ne.symm hne)
  nlinarith [mul_pos hMp (sub_pos.2 hN), mul_nonneg (mul_nonneg hN0.le hM)
    (sub_nonneg.2 hk : (0 : ℝ) ≤ -1 - k), mul_nonneg hN0.le (sub_nonneg.2 hpair)]

/-- The coefficient of a map to the circle on a cut, times the crossings of the cut with a loop,
is the number of turns of the map along the loop. -/
theorem mul_crossing_eq_of_hasCoefficient {Y S : Type} [TopologicalSpace S] {ι : S → Y} {d : ℕ}
    {F : CutFamily S (Fin d)} {ρ : Y → ℂ} {i : Fin d} {κ : ℤ}
    (hκ : HasCoefficient ι F ρ (Pi.single i κ)) {y : S} {ℓ : Path y y} {H : ℝ → ℝ}
    (hH : Continuous H) (hℓ : ∀ r : I, ρ (ι (ℓ r)) = Circle.exp (H r)) :
    κ * crossing (F.isCut i) ℓ * (2 * π) = H 1 - H 0 := by
  obtain ⟨g, hg⟩ := hκ
  obtain ⟨l, hl⟩ := exists_lift_cut (F.isCut i) ℓ
  have hπ := Real.two_pi_pos.ne'
  have hint : ∀ r : I, ∃ n : ℤ, H r / (2 * π) - (g (ℓ r) + κ * l r) = n := fun r => by
    have h1 : Circle.exp (H r) = Circle.exp (2 * π * (g (ℓ r) + κ * F.cut i (ℓ r))) :=
      Circle.coe_injective ((hℓ r).symm.trans (by rw [hg, F.combo_single]))
    obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 h1
    have h2 : ((l r - F.cut i (ℓ r) : ℝ) : AddCircle (1 : ℝ)) = 0 := by
      rw [AddCircle.coe_sub, hl, IsCutFunction.circleMap_apply, sub_self]
    obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff 1).1 h2
    refine ⟨n - κ * m, ?_⟩
    have hm' : (m : ℝ) = l r - F.cut i (ℓ r) := by simpa using hm
    rw [hn]
    push_cast
    rw [hm']
    field_simp
    ring
  have h01 := eq_of_forall_exists_int (v := fun r : I => H r / (2 * π) - (g (ℓ r) + κ * l r))
    (by fun_prop) hint 1 0
  have hch : crossing (F.isCut i) ℓ = l 1 - l 0 := by
    rw [crossing, change_eq_sub _ ℓ l hl, sub_self, sub_zero]
  simp only [ℓ.source, ℓ.target, Icc.coe_one, Icc.coe_zero] at h01
  rw [hch]
  field_simp at h01
  linarith

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y} {H₁ H₂ : Set Y} {s : Manifold.VectorFieldClass (𝓡 3) Y}
  {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S]
  [ConnectedSpace S] {ι : S → Y} {d : ℕ}

/-- **Negative pairings.**  For all numbers of fingers from some one on, with the basepoint in the
tip of the wound longitude, the class is negative on periodic domains without negative
multiplicities. -/
theorem exists_forall_hasNegativePairings (hι : Topology.IsEmbedding ι) (hS : H₁ ∩ H₂ = range ι)
    {ρ : Y → ℂ} {F₀ : CutFamily S (Fin d)}
    {h : (Fin d → ℤ) →+ ℝ} (hh : IsPairingFunction o H₁ H₂ ι F₀ s h) {i₀ : Fin d} {κ k : ℤ}
    (hκ : HasCoefficient ι F₀ ρ (Pi.single i₀ κ)) (hk : h (Pi.single i₀ κ) = k) (hk0 : k < 0)
    {μ : ℝ → S} (hμ : Continuous μ) (hμp : Periodic μ (2 * π)) {H : ℝ → ℝ} (hH : Continuous H)
    (hρμ : ∀ r, ρ (ι (μ r)) = Circle.exp (H r)) (hdeg : ∀ r, H (r + 2 * π) = H r - 2 * π) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ (F : WindingFrame S d) (D : AmbientIsotopy 𝓘(ℝ, ℂ) (∅ : Set S)),
      (∀ i, range (F.lower i) = D.map 1 '' F₀.curve i) → (∀ r, F.band F.μ (r, 0) = μ r) →
      HasTipsBeside F i₀ N → ∀ q ∈ F.level F.μ i₀, q < F.s₀ + 2 * π →
      (∀ i, ∀ r ∈ Ico F.s₀ q, r ∉ F.level F.μ i) → ∀ x ∈ Ioo F.s₀ q,
        HasNegativePairings o H₁ H₂ (fun i => ι ∘ F.lower i)
          (fun i => ι ∘ F.wound (bumpShift 1) i) (ι (F.band F.μ (x, 1 / 2))) s := by
  classical
  let ℓ : Path (μ 0) (μ 0) :=
    { toFun := fun r => μ (-(r * (2 * π)))
      continuous_toFun := hμ.comp (by fun_prop)
      source' := by simp
      target' := by rw [← hμp]; simp }
  set m : Fin d → ℝ := fun j => crossing (F₀.isCut j) ℓ with hm
  have hκm : κ * m i₀ = 1 := by
    have := mul_crossing_eq_of_hasCoefficient hκ (ℓ := ℓ) (H := fun r => H (-(r * (2 * π))))
      (hH.comp (by fun_prop)) fun r => hρμ _
    have h1 := hdeg (-(2 * π))
    simp only [one_mul, zero_mul, neg_zero, neg_add_cancel] at this h1
    have hπ := Real.two_pi_pos
    exact mul_right_cancel₀ hπ.ne' (by linarith)
  have hsum : ∀ v : Fin d → ℤ, h v = ∑ j, (v j : ℝ) * h (Pi.single j 1) := fun v => by
    conv_lhs => rw [← Finset.univ_sum_single v]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← zsmul_eq_mul, ← map_zsmul, ← Pi.single_smul', smul_eq_mul, mul_one]
  set B : ℝ := ∑ j, |k * m j - h (Pi.single j 1)| with hB
  refine ⟨⌈2 * B⌉₊ + 1, fun N hN F D hFD hcore htips q hq hq' hfree x hx => ?_⟩
  have hlc : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace ℂ S
  have hπ := Real.two_pi_pos
  have hf := isShift_bumpShift 1
  have ha := F.isCurveFamily_lower
  have hb := F.isCurveFamily_wound hf
  have hab := (F.isWoundProfile_bumpShift 1).crosses_lower
  -- the cuts
  set C := F₀.comap (D.back 1)
  have hC : ∀ i, C.curve i = range (F.lower i) := fun i => by
    rw [hFD]
    ext y
    exact ⟨fun h => ⟨D.back 1 y, h, D.map_back_one y⟩, fun ⟨z, hz, e⟩ => by
      show D.back 1 y ∈ F₀.curve i
      rwa [← e, D.back_one_map]⟩
  obtain ⟨W, hW⟩ := exists_cutFamily_of_circles (F.isSmoothEmbedding_wound hf) hb.disjoint
  have hA : circleSet F.lower = C.union := by simp only [circleSet, CutFamily.union, hC]
  have hB' : circleSet (F.wound (bumpShift 1)) = W.union := by
    simp only [circleSet, CutFamily.union, hW]
  have hhC : IsPairingFunction o H₁ H₂ ι C s h :=
    hh.congr fun v => exists_combo_comap_eq D.continuous_back D.back_zero v
  have hmC : ∀ j, crossing (C.isCut j) ℓ = m j := fun j => by
    let K : C(I × I, S) := ⟨fun p => D.back p.1 (ℓ p.2),
      D.continuous_back.comp (continuous_fst.prodMk (ℓ.continuous.comp continuous_snd))⟩
    refine (crossing_eq_of_family (F₀.isCut j) K ((continuous_const (y := (0 : ℝ))).congr fun t =>
      (sub_eq_zero.2 (congrArg (F₀.cut j) ?_)).symm) (γ := ℓ)
      (γ' := ℓ.map (D.back 1).continuous) (fun r => ?_) fun r => rfl).symm
    · show D.back t (ℓ 1) = D.back t (ℓ 0)
      rw [ℓ.source, ℓ.target]
    · exact (D.back_zero _).symm
  -- the sector about the longitude
  obtain ⟨a, has, hlev, ht⟩ := htips
  have hxa : x < a + 2 * π := by
    by_contra! hle
    refine hlev i₀ (q + (-1 : ℤ) * (2 * π)) ⟨?_, ?_⟩ ((F.level_add_mul (-1)).2 hq) <;> push_cast <;>
      linarith [hx.2]
  have hfree' : ∀ i, ∀ r ∈ Icc a x, r ∉ F.level F.μ i := fun i r hr => by
    rcases le_total r F.s₀ with h | h
    exacts [hlev i r ⟨hr.1, h⟩, hfree i r ⟨h, hr.2.trans_lt hx.2⟩]
  -- the lift of a periodic domain
  intro φ hφ hpos k' hk' hc
  have hset : (H₁ ∩ H₂) \ (circleSet (fun i => ι ∘ F.lower i) ∪
      circleSet fun i => ι ∘ F.wound (bumpShift 1) i) = ι '' (univ \ (C.union ∪ W.union)) := by
    rw [hS, ← image_univ, Manifold3.circleSet_comp, Manifold3.circleSet_comp, hA, hB',
      Manifold3.image_sdiff_union hι.injective]
  rw [hset] at hpos ⊢
  rw [hS, ← image_univ, Manifold3.circleSet_comp, Manifold3.circleSet_comp, hA, hB',
    ← image_singleton] at hφ
  have hlow : ∀ r ∈ Icc a x, ∀ t : ℝ, |t| < 1 → F.band F.μ (r, t) ∉ C.union := fun r hr t ht h => by
    obtain ⟨i, hi⟩ := C.mem_union.1 h
    exact hfree' i r hr (((F.isRadial F.μ).mem_iff i (r, t) ht).1 (hC i ▸ hi))
  have hax : a ≤ x := (has.2.trans hx.1).le
  have hhalf : bumpShift 1 (1 / 2) = -(2 * π) := by
    rw [bumpShift, bumpTurns_half]
    simp
  have htop : bumpShift 1 (15 / 16) = 0 := by
    simp [bumpShift, bumpTurns_of_seven_eighths_le 1 (show (7 / 8 : ℝ) ≤ 15 / 16 by norm_num)]
  have hxq : x < F.s₀ + 2 * π := hx.2.trans hq'
  have hw : F.band F.μ (x, 1 / 2) ∉ C.union ∪ W.union := fun h => h.elim
    (hlow x (right_mem_Icc.2 hax) _ (by norm_num [abs_lt]))
    (band_notMem_wound hW (k := 1) (by norm_num [abs_lt]) (by
      simp only [hhalf]
      push_cast
      linarith [hx.1]) (by
      simp only [hhalf]
      push_cast
      linarith))
  obtain ⟨v, u, L, hL, hval⟩ := exists_periodicLift_of_isPeriodicDomain
    (singleton_subset_iff.2 hw) (hφ.comp hι) (exists_crossingCharts ha hb hab hA.symm hB'.symm)
  have hnn : ∀ p ∉ C.union ∪ W.union, 0 ≤ liftValue C W v u L p := fun p hp => by
    rw [hval p hp]
    exact_mod_cast hpos _ (mem_image_of_mem ι ⟨mem_univ p, hp⟩)
  have hpair := (hhC.eq_of_lift hι hS ha hb hab hA.symm hB'.symm hL hval).1 hc
  -- the value right of the longitude
  set M := liftValue C W v u L (F.band F.μ (x, 15 / 16)) with hM
  have hleft := liftValue_left_eq hC hW has.2 hx.1 hxa hfree' hL
  have hround := sum_mul_crossing_core hC hW has.2 hx.1 hxa hfree' hL (ℓ := ℓ)
    fun r => (hcore _).symm
  simp only [hmC] at hround
  have hbound : ∀ i, i ≠ i₀ → N * |(v i : ℝ)| ≤ 2 * M := fun i hi =>
    (mul_abs_coeff_le hC hW hL hnn (hlow a (left_mem_Icc.2 hax) _ (by norm_num [abs_lt]))
      (ht (15 / 16) (by norm_num)) hi).trans_eq hleft
  have hM0 : 0 ≤ M := hnn _ fun h => h.elim
    (hlow x (right_mem_Icc.2 hax) _ (by norm_num [abs_lt]))
    (band_notMem_wound hW (k := 0) (by norm_num [abs_lt]) (by
      simp only [htop]
      push_cast
      linarith [hx.1]) (by
      simp only [htop]
      push_cast
      linarith))
  have hN1 : (1 : ℝ) ≤ N := by
    have : 1 ≤ N := by omega
    exact_mod_cast this
  have hN2 : 2 * B < N := by
    have h1 : ((⌈2 * B⌉₊ + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast hN
    push_cast at h1
    exact (lt_add_of_le_of_pos (Nat.le_ceil (2 * B)) zero_lt_one).trans_le h1
  have hMz : M = 0 := by
    refine eq_zero_of_coefficient_bounds (η := fun j => h (Pi.single j 1)) (i₀ := i₀) ?_
      (by exact_mod_cast (by omega : k ≤ -1)) hM0 hN2 hround hbound ?_
    · have h1 : h (Pi.single i₀ κ) = κ * h (Pi.single i₀ 1) := by
        rw [← zsmul_eq_mul, ← map_zsmul, ← Pi.single_smul', smul_eq_mul, mul_one]
      rw [← hk, h1]
      linear_combination h (Pi.single i₀ 1) * hκm
    · rw [← hsum, ← neg_nonneg, ← map_neg, ← hpair]
      exact_mod_cast hk'
  -- all coefficients vanish
  have hv : ∀ j, j ≠ i₀ → v j = 0 := fun j hj => by
    have h1 := hbound j hj
    rw [hMz, mul_zero] at h1
    have h2 : |(v j : ℝ)| ≤ 0 := (le_mul_of_one_le_left (abs_nonneg _) hN1).trans h1
    exact_mod_cast abs_nonpos_iff.1 h2
  obtain rfl : v = 0 := by
    funext j
    by_cases hj : j = i₀
    · subst hj
      rw [Finset.sum_eq_single j (fun i _ hi => by rw [hv i hi, Int.cast_zero, zero_mul])
        (fun h => absurd (Finset.mem_univ j) h), ← hM, hMz, neg_zero, mul_eq_zero] at hround
      exact_mod_cast hround.resolve_right fun h0 => by simp [h0] at hκm
    · exact hv j hj
  have hWc : IsPreconnected W.unionᶜ := hB' ▸ F.isPreconnected_wound hf
  obtain rfl : u = 0 := hL.eq_zero_of_joinedIn fun y hy => ⟨_, mem_singleton _, by
    have := ChartedSpace.locallyPathConnectedSpace ℂ S
    exact (W.isClosed_union.isOpen_compl.isConnected_iff_isPathConnected.1
      ⟨⟨y, hy⟩, hWc⟩).joinedIn _ (fun h => hw (Or.inr h)) _ hy⟩
  rintro _ ⟨p, hp, rfl⟩
  have h0 := hL.value_eq_zero (singleton_nonempty _) p
  rw [hval p hp.2] at h0
  exact_mod_cast h0

end FurtherProofs.ContactClass
