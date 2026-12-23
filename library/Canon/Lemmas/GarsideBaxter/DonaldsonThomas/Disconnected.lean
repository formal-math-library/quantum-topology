import Canon.Cluster.Scattering.ClusterDiagram
import Canon.Lemmas.Cluster.Scattering.Mutation.Walls
import Canon.Lemmas.Cluster.Scattering.Unscale
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.OneExchangeable
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Cluster diagrams of seeds with no arrow between exchangeable indices

When the exchangeable block of the matrix is zero the automorphisms of the initial walls
commute, so these walls alone form a cluster diagram, whatever their number.

* `GarsideBaxter.Disconnected.exists_isClusterDiagram`: the diagram.
-/

open Matrix Finset

namespace GarsideBaxter.Disconnected

open Cluster

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ex : Finset ι} {B : Matrix ι ex ℤ}

omit [Fintype ι] [DecidableEq ι] in
/-- The exponents vanish at the exchangeable indices. -/
theorem wallExponent_apply_eq_zero (h0 : ∀ i j : ex, B i j = 0) (p : ex →₀ ℕ) (i : ex) :
    wallExponent B p i = 0 := by
  simp [wallExponent, mulVec, dotProduct, h0]

/-- The automorphism of an initial wall does not see the exponents of degrees. -/
theorem crossing_add_wallExponent {k : Type*} [CommRing k] (h0 : ∀ i j : ex, B i j = 0)
    {W : Wall B k} {i : ex} (hW : W.normal = Finsupp.single i 1) (v : kˣ) (σ : SignType)
    (m : ι → ℤ) (p : ex →₀ ℕ) :
    W.crossing v σ (m + wallExponent B p) = W.crossing v σ m := by
  have h : wallHeight W.normal (m + wallExponent B p) = wallHeight W.normal m := by
    rw [hW, wallHeight_single, wallHeight_single, Pi.add_apply, wallExponent_apply_eq_zero h0,
      add_zero]
  funext ν
  simp only [Wall.crossing, h]

omit [Fintype ι] in
/-- Composing with an automorphism that does not see the exponents of degrees is multiplying. -/
theorem crossingComp_eq_mul {k : Type*} [CommRing k]
    {Θ₂ Θ₁ : (ι → ℤ) → MvPowerSeries ex k}
    (h : ∀ m p, Θ₂ (m + wallExponent B p) = Θ₂ m) :
    crossingComp B Θ₂ Θ₁ = fun m => Θ₂ m * Θ₁ m := by
  funext m
  ext ν
  classical
  rw [coeff_crossingComp, mul_comm, MvPowerSeries.coeff_mul]
  simp only [h]

omit [Fintype ι] [DecidableEq ι] in
/-- Products agree up to a degree when the factors do. -/
theorem agreeTo_prod {k : Type*} [CommRing k] {α : Type*} (s : Finset α) {N : ℕ}
    {f g : α → (ι → ℤ) → MvPowerSeries ex k} (h : ∀ x ∈ s, AgreeTo N (f x) (g x)) :
    AgreeTo N (fun m => ∏ x ∈ s, f x m) fun m => ∏ x ∈ s, g x m := by
  classical
  induction s using Finset.induction_on with
  | empty => exact fun _ _ _ => by simp
  | insert x s hx ih =>
    intro m ν hν
    simp only [Finset.prod_insert hx, MvPowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun q hq => ?_
    rw [mem_antidiagonal] at hq
    have h1 : q.1.degree + q.2.degree = ν.degree := by rw [← map_add, hq]
    rw [h x (Finset.mem_insert_self x s) m q.1 (by omega),
      ih (fun y hy => h y (Finset.mem_insert_of_mem hy)) m q.2 (by omega)]

omit [DecidableEq ι] in
/-- Two coordinate hyperplanes meet in codimension two. -/
theorem finrank_inter {a b : ι} (hab : a ≠ b) :
    Module.finrank ℝ (Submodule.span ℝ ({x : ι → ℝ | x a = 0} ∩ {x | x b = 0})) + 2 =
      Fintype.card ι := by
  classical
  let φ : (ι → ℝ) →ₗ[ℝ] ℝ × ℝ := (LinearMap.proj a).prod (LinearMap.proj b)
  have hs : {x : ι → ℝ | x a = 0} ∩ {x | x b = 0} = (LinearMap.ker φ : Set (ι → ℝ)) := by
    ext x
    simp [φ, LinearMap.mem_ker]
  have hφ : LinearMap.range φ = ⊤ := LinearMap.range_eq_top.2 fun y =>
    ⟨Pi.single a y.1 + Pi.single b y.2, Prod.ext (by simp [φ, hab]) (by simp [φ, hab.symm])⟩
  have h := LinearMap.finrank_range_add_finrank_ker φ
  rw [hφ, finrank_top, Module.finrank_prod, Module.finrank_self, Module.finrank_pi] at h
  rw [hs, Submodule.span_eq]
  omega

/-- Initial walls whose automorphisms commute are consistent. -/
theorem isQuantumConsistent_of_hyperplanes {k : Type*} [CommRing k]
    (h0 : ∀ i j : ex, B i j = 0) {𝔇 : ScatteringDiagram B k} {W : ex → Wall B k}
    (hw : 𝔇.walls = Set.range W) (hn : ∀ j, (W j).normal = Finsupp.single j 1)
    (hs : ∀ j, (W j).support = wallHyperplane (Finsupp.single j 1)) (v : kˣ) :
    𝔇.IsQuantumConsistent v := by
  classical
  have hmem : ∀ (j : ex) (x : ι → ℝ), x ∈ (W j).support ↔ x j = 0 := fun j x => by
    rw [hs]
    simp [wallHyperplane, intPairing_wallNormal_single]
  have hjoint : ∀ i j : ex, i ≠ j → (W i).support ∩ (W j).support ⊆ 𝔇.singularLocus :=
    fun i j hij x hx => by
    refine Or.inr ?_
    simp only [Set.mem_iUnion, hw]
    refine ⟨W i, ⟨i, rfl⟩, W j, ⟨j, rfl⟩, hx, ?_⟩
    rw [show (W i).support = {x : ι → ℝ | x i = 0} from Set.ext fun x => hmem i x,
      show (W j).support = {x : ι → ℝ | x j = 0} from Set.ext fun x => hmem j x]
    exact finrank_inter fun h => hij (Subtype.ext h)
  refine 𝔇.isQuantumConsistent_of_potential v ?_ fun N => ?_
  · intro V hV V' hV' hne
    rw [hw] at hV hV'
    obtain ⟨i, rfl⟩ := hV
    obtain ⟨j, rfl⟩ := hV'
    exact hjoint i j fun h => hne (h ▸ rfl)
  let C : SignType → (ι → ℝ) → ex → (ι → ℤ) → MvPowerSeries ex k := fun σ x j =>
    if 0 < x (j : ι) then (W j).crossing v σ else fun _ => 1
  let G : (ι → ℝ) → (ι → ℤ) → MvPowerSeries ex k := fun x m => ∏ j, C 1 x j m
  have hC : ∀ σ x j m p, C σ x j (m + wallExponent B p) = C σ x j m := fun σ x j m p => by
    simp only [C]
    split_ifs
    exacts [crossing_add_wallExponent h0 (hn j) v σ m p, rfl]
  have hinv : ∀ (j : ex) (σ : SignType), σ ≠ 0 → ∀ m,
      (W j).crossing v (-σ) m * (W j).crossing v σ m = 1 := fun j σ hσ m => by
    have := congrFun ((W j).crossingComp_crossing_neg v hσ) m
    rwa [crossingComp_eq_mul (crossing_add_wallExponent h0 (hn j) v _)] at this
  refine ⟨G, fun x => ⟨fun m => ∏ j, C (-1) x j m, ?_⟩, fun γ hγ => ⟨?_, ?_⟩⟩
  · rw [crossingComp_eq_mul fun m p => Finset.prod_congr rfl fun j _ => hC 1 x j m p]
    funext m
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun j _ => ?_
    simp only [C]
    split_ifs
    · simpa using hinv j (-1) (by decide) m
    · exact one_mul 1
  · intro a b _ hab _ hoff
    refine agreeTo_prod _ fun j _ => ?_
    by_cases hN : (W j).NontrivialAt N
    · have hc : Continuous fun s => γ s (j : ι) := (continuous_apply _).comp hγ.1.continuous
      have hne : ∀ w ∈ Set.uIcc a b, γ w (j : ι) ≠ 0 := fun w hw' h => by
        rw [Set.uIcc_of_le hab] at hw'
        exact hoff w hw' (W j) (by rw [hw]; exact ⟨j, rfl⟩) hN ((hmem j _).2 h)
      have hsign := TransversalZeros.sign_eq_of_forall_ne_zero hc.continuousOn hne
      have hiff : 0 < γ a (j : ι) ↔ 0 < γ b (j : ι) := by
        rw [← sign_eq_one_iff, ← sign_eq_one_iff, hsign]
      simp only [C, hiff]
      exact AgreeTo.refl N _
    · have htriv : ∀ x, AgreeTo N (C 1 x j) fun _ => 1 := fun x => by
        simp only [C]
        split_ifs
        exacts [fun m ν hν => (W j).coeff_crossing_of_not_nontrivialAt v 1 m hN hν,
          AgreeTo.refl N _]
      exact (htriv _).trans (htriv _).symm
  · intro t ht V hV _ hsupp
    rw [hw] at hV
    obtain ⟨j, rfl⟩ := hV
    have hzero : γ t (j : ι) = 0 := (hmem j _).1 hsupp
    have hcoord : ∀ i : ex, ∀ x : ι → ℝ, intPairing (wallNormal (W i).normal) x = x i :=
      fun i x => by rw [hn, intPairing_wallNormal_single]
    have hd : HasDerivAt (fun s => γ s (j : ι)) (deriv γ t j) t :=
      hasDerivAt_pi.1 (hγ.1.differentiable (by simp) t).hasDerivAt j
    have hne : deriv γ t (j : ι) ≠ 0 := by
      have := hγ.2.2.2.2.2 t ⟨ht.1.le, ht.2.le⟩ (W j) (by rw [hw]; exact ⟨j, rfl⟩) hsupp
      rwa [hcoord] at this
    have hother : ∀ᶠ s in nhds t, ∀ i : ex, i ≠ j → (0 < γ s i ↔ 0 < γ t i) := by
      refine Filter.eventually_all.2 fun i => ?_
      by_cases hij : i = j
      · exact Filter.Eventually.of_forall fun s h => absurd hij h
      have hi : γ t (i : ι) ≠ 0 := fun h =>
        hγ.2.2.1 t ⟨ht.1.le, ht.2.le⟩ (hjoint i j hij ⟨(hmem i _).2 h, hsupp⟩)
      have hc : ContinuousAt (fun s => γ s (i : ι)) t :=
        ((continuous_apply _).comp hγ.1.continuous).continuousAt
      rcases lt_or_gt_of_ne hi with h | h
      · filter_upwards [hc.eventually_lt continuousAt_const h] with s hs' _
        simp [not_lt.2 h.le, not_lt.2 hs'.le]
      · filter_upwards [continuousAt_const.eventually_lt hc h] with s hs' _
        simp [h, hs']
    obtain ⟨δ, hδ, hleft, hright⟩ := exists_delta_of_eventually
      ((TransversalZeros.eventually_sign_eq_left hd hzero hne).and
        (hother.filter_mono nhdsWithin_le_nhds))
      ((TransversalZeros.eventually_sign_eq_right hd hzero hne).and
        (hother.filter_mono nhdsWithin_le_nhds))
    refine ⟨δ, hδ, fun s s' hs1 hs2 hs'1 hs'2 => ?_⟩
    obtain ⟨hl, hl'⟩ := hleft s hs1 hs2
    obtain ⟨hr, hr'⟩ := hright s' hs'1 hs'2
    rw [crossingComp_eq_mul (crossing_add_wallExponent h0 (hn j) v _), hcoord]
    suffices h : ∀ m, G (γ s') m =
        (W j).crossing v (SignType.sign (deriv γ t (j : ι))) m * G (γ s) m from
      fun m ν _ => by rw [h]
    intro m
    simp only [G]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
      ← Finset.mul_prod_erase _ (fun i => C 1 (γ s) i m) (Finset.mem_univ j), ← mul_assoc]
    refine congrArg₂ (· * ·) ?_ (Finset.prod_congr rfl fun i hi => ?_)
    · rcases lt_or_gt_of_ne hne with h | h
      · rw [sign_neg h] at hl hr ⊢
        rw [neg_neg, sign_eq_one_iff] at hl
        rw [sign_eq_neg_one_iff] at hr
        simpa [C, hl, not_lt.2 hr.le] using (hinv j 1 (by decide) m).symm
      · rw [sign_pos h] at hl hr ⊢
        rw [sign_eq_neg_one_iff] at hl
        rw [sign_eq_one_iff] at hr
        simp [C, not_lt.2 hl.le, hr]
    · have hij := Finset.ne_of_mem_erase hi
      simp only [C, hr' i hij, hl' i hij]

/-- **Without arrows between exchangeable indices the initial walls are a cluster diagram.** -/
theorem exists_isClusterDiagram_initial (h0 : ∀ i j : ex, B i j = 0)
    (hinj : Function.Injective B.mulVec) :
    ∃ 𝔇 : ScatteringDiagram B ℚ, (∀ V ∈ 𝔇.walls, ∃ j, V.IsInitial j) ∧
      𝔇.IsClusterDiagram fun _ => 1 := by
  have hsupp : ∀ n : ex →₀ ℕ, wallHyperplane n = {x : ι → ℝ |
      (Int.cast ∘ wallNormal n : ι → ℝ) ⬝ᵥ x = 0 ∧
        ∀ a ∈ (∅ : Finset (ι → ℝ)), 0 ≤ a ⬝ᵥ x} := fun n => by
    ext x
    simp [wallHyperplane, intPairing]
  let W : ex → Wall B ℚ := fun e =>
    { support := wallHyperplane (Finsupp.single e 1)
      normal := Finsupp.single e 1
      series := 1 + PowerSeries.X
      skew := fun i j => by rw [h0, h0, neg_zero]
      injective := hinj
      normal_primitive := gcd_single_one e
      series_constantCoeff := by simp
      support_polyhedral := ⟨∅, by simp⟩
      support_dim := by
        rw [hsupp]
        refine finrank_span_polyhedralCone ?_ _ (p := 0) (by simp) (by simp)
        intro h
        have h1 := congrFun h e
        simp [wallNormal_coe] at h1 }
  let 𝔇 : ScatteringDiagram B ℚ :=
    ⟨Set.range W, fun N => (Set.finite_range W).subset fun _ h => h.1⟩
  refine ⟨𝔇, fun _ ⟨j, hj⟩ => ⟨j, hj ▸ ⟨rfl, rfl, rfl⟩⟩,
    OneExchangeable.hasMultipliers_const_one, ?_, fun j => ?_, ?_⟩
  · refine ScatteringDiagram.isConsistent_of_isQuantumConsistent_rescale
      OneExchangeable.hasMultipliers_const_one ?_
    refine isQuantumConsistent_of_hyperplanes h0 (W := fun e => (W e).rescale fun _ => 1) ?_
      (fun _ => rfl) (fun _ => rfl) 1
    exact (Set.range_comp _ W).symm
  · exact ⟨W j, ⟨j, rfl⟩, rfl, rfl, rfl⟩
  · rintro _ ⟨j, rfl⟩ h
    exact absurd ⟨rfl, rfl, rfl⟩ (h j)

/-- Cluster diagrams exist when there is no arrow between exchangeable indices. -/
theorem exists_isClusterDiagram (h0 : ∀ i j : ex, B i j = 0)
    (hinj : Function.Injective B.mulVec) :
    ∃ 𝔇 : ScatteringDiagram B ℚ, 𝔇.IsClusterDiagram fun _ => 1 :=
  let ⟨𝔇, _, h⟩ := exists_isClusterDiagram_initial h0 hinj
  ⟨𝔇, h⟩

end GarsideBaxter.Disconnected
