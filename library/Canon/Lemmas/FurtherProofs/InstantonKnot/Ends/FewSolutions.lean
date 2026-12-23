/-
Few solutions with given loud windows are far from each other.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.NearSolutions
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.FewPoints

/-!
# Few solutions

Solutions of small dimension have local limits, which lie in a space with a countable base, and
solutions with the same limits are close to each other.  So there are few solutions which are far
from each other.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.volume_piece_le`: volumes of pieces of ends.
* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.HasLimitsBefore.exists_card_le`: solutions up
  to later and later times on some ends.
* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.HasRegularLimits.exists_card_le`: solutions
  on one manifold.
-/

open scoped ContDiff Quaternion ENNReal NNReal
open Set MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

section Sections

universe u v

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SecondCountableTopology M] {n : ℕ} {T : MetricFrame I M n}
  {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Smooth sections on a compact set lie in a space with a countable base. -/
private theorem exists_secondCountable (F : MetricBundle T V) {K : Set M} (hK : IsCompact K) :
    ∃ (Z : Type max u v) (_ : PseudoMetricSpace Z) (_ : SecondCountableTopology Z)
      (Φ : (M → V) → Z), ∀ f g, F.IsSmooth f → F.IsSmooth g →
        ∀ x ∈ K, ‖f x - g x‖ ≤ dist (Φ f) (Φ g) := by
  classical
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover T.source T.isOpen_source fun x _ =>
    mem_iUnion.2 (T.exists_mem_source x)
  obtain ⟨S, hS, hS', hKS⟩ := hK.finite_compact_cover t T.source (fun k _ => T.isOpen_source k) ht
  have (k : t) : CompactSpace (S k) := isCompact_iff_compactSpace.1 (hS k)
  let Φ (f : M → V) (k : t) : C(S k, V) :=
    if hf : ContinuousOn (F.read k f) (S k) then ⟨_, hf.domRestrict⟩ else 0
  refine ⟨∀ k : t, C(S k, V), inferInstance, inferInstance, Φ, fun f g hf hg x hx => ?_⟩
  obtain ⟨k, hk, hx⟩ := mem_iUnion₂.1 (hKS ▸ hx)
  have key {f : M → V} (hf : F.IsSmooth f) : Φ f ⟨k, hk⟩ ⟨x, hx⟩ = F.turn k x (f x) := by
    simp only [Φ, dif_pos ((hf k).continuousOn.mono (hS' k))]
    rfl
  have h1 := (ContinuousMap.dist_apply_le_dist (f := Φ f ⟨k, hk⟩) (g := Φ g ⟨k, hk⟩) ⟨x, hx⟩).trans
    (dist_le_pi_dist (Φ f) (Φ g) ⟨k, hk⟩)
  rwa [key hf, key hg, dist_eq_norm, ← map_sub, LinearIsometryEquiv.norm_map] at h1

end Sections

namespace QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T}

/-- Connections with near limits are near each other. -/
private theorem isQuiet_of_near {U : Set M} (hU : MeasurableSet U) {A B a b : M → FormSpace}
    {u v : M → ℍ[ℝ]} {δ η V : ℝ≥0}
    (hu : ∀ x ∈ U, (F.IsSmoothAt u x ∧ ‖u x‖ = 1) ∧ ‖F.gaugeTransform u A x - a x‖ ≤ δ)
    (hv : ∀ x ∈ U, (F.IsSmoothAt v x ∧ ‖v x‖ = 1) ∧ ‖F.gaugeTransform v B x - b x‖ ≤ δ)
    (hab : ∀ x ∈ U, ‖a x - b x‖ ≤ δ) (hV : T.volume U ≤ V) (hη : (1 + V) * (3 * δ) ≤ η) :
    F.IsQuiet {B} A U η := by
  obtain ⟨w, hw, hwB⟩ := IsGaugeEquivalentOn.symm (F := F) (s := U) (A := B)
    (B := F.gaugeTransform v B) ⟨v, fun x hx => (hv x hx).1, fun _ _ => rfl⟩
  have h1 (x : M) (hx : x ∈ U) : ‖F.gaugeTransform (u * w) A x - B x‖ ≤ 3 * δ := by
    rw [gaugeTransform_mul_apply (hu x hx).1.1.isDiffAt (hw x hx).1.isDiffAt
      (norm_ne_zero_iff.1 (by simp [(hu x hx).1.2])), ← hwB x hx,
      norm_gaugeTransform_sub_gaugeTransform (hw x hx).2]
    have h2 := norm_sub_le_norm_sub_add_norm_sub (F.gaugeTransform u A x) (a x)
      (F.gaugeTransform v B x)
    have h3 := norm_sub_le_norm_sub_add_norm_sub (a x) (b x) (F.gaugeTransform v B x)
    rw [norm_sub_rev (b x)] at h3
    linarith [(hu x hx).2, (hv x hx).2, hab x hx]
  have h2 : 3 * δ ≤ η := (le_mul_of_one_le_left (by positivity) (by simp)).trans hη
  refine ⟨B, rfl, u * w, fun x hx => ⟨isSmoothAt_mul (hu x hx).1.1 (hw x hx).1, ?_,
    (h1 x hx).trans (by exact_mod_cast h2)⟩, fun p hp => ?_⟩
  · rw [Pi.mul_apply, norm_mul, (hu x hx).1.2, (hw x hx).2, one_mul]
  · refine (eLpNorm_le_of_ae_nnnorm_bound (C := 3 * δ) ((ae_restrict_iff' hU).2
      (.of_forall h1))).trans ?_
    have h3 : 0 ≤ p.toReal⁻¹ ∧ p.toReal⁻¹ ≤ 1 := by
      rcases hp with rfl | rfl <;> norm_num
    have h4 : (T.volume.restrict U) univ ^ p.toReal⁻¹ ≤ 1 + V := by
      rw [Measure.restrict_apply_univ]
      have h5 : T.volume U ≤ 1 + V := hV.trans le_add_self
      exact (ENNReal.rpow_le_rpow h5 h3.1).trans
        ((ENNReal.rpow_le_rpow_of_exponent_le le_self_add h3.2).trans_eq (ENNReal.rpow_one _))
    rw [ENNReal.smul_def, smul_eq_mul, mul_comm]
    exact (mul_le_mul_left h4 _).trans (by exact_mod_cast hη)

namespace Ends

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ}

/-- The volume of a piece of an end. -/
theorem volume_piece_le (W : F.Ends N ε) (k : κ) (a b : ℝ) :
    T.volume (W.piece k (Ioo a b)) ≤ ENNReal.ofReal (b - a) * (N k).frame.volume univ := by
  have h1 : (N k).frame.cylinder.IsIdentification T (W.endAt k).map :=
    (W.endAt k).isIdentification.toIsIdentification
  have h2 := Measure.map_apply_of_aemeasurable h1.aemeasurable
    (W.isOpen_piece k (isOpen_Ioo (a := a) (b := b))).measurableSet
  have h3 : W.piece k (Ioo a b) ⊆ (W.endAt k).map.target := inter_subset_left
  rw [h1.map_restrict, Measure.restrict_eq_self _ h3,
    Measure.restrict_apply' (W.endAt k).map.open_source.measurableSet] at h2
  rw [h2]
  refine (measure_mono (t := {s | ε k * s ∈ Ioo a b} ×ˢ univ) fun p hp => ⟨?_, trivial⟩).trans_eq ?_
  · have h4 : W.time ((W.endAt k).map p) = ε k * p.1 := W.isEndSystem.apply_map k p hp.2
    rw [mem_ofPred_eq, ← h4]
    exact hp.1.2
  · rw [(N k).frame.volume_cylinder, Measure.prod_prod]
    congr 1
    rcases mul_self_eq_one_iff.1 (W.sign_mul_self k) with hε | hε
    · simp only [hε, one_mul]
      exact Real.volume_Ioo
    · have h3 : {s | ε k * s ∈ Ioo a b} = Ioo (-b) (-a) := by
        ext s
        rw [mem_ofPred_eq, hε, mem_Ioo, mem_Ioo]
        constructor <;> rintro ⟨h3, h4⟩ <;> constructor <;> linarith
      rw [h3, Real.volume_Ioo]
      congr 1
      ring

section Map

/-- The cylinder as the end `k`, where the time zero is the time `t` of the end. -/
private def mapAt (W : F.Ends N ε) (k : κ) (t : ℝ) : OpenPartialHomeomorph (ℝ × (N k).Slice) M :=
  (translate (N k).Slice (ε k * t)).trans (W.endAt k).map

variable {W : F.Ends N ε} {k : κ} {t L : ℝ} {x : M}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [J.Boundaryless] in
private theorem mem_target_mapAt (hx : x ∈ W.piece k (Ioo (t - L) (t + L))) :
    x ∈ (W.mapAt k t).target ∧ |((W.mapAt k t).symm x).1| ≤ L := by
  refine ⟨⟨hx.1, mem_univ _⟩, ?_⟩
  have h1 : W.time ((W.endAt k).map ((W.endAt k).map.symm x)) = ε k * ((W.endAt k).map.symm x).1 :=
    W.isEndSystem.apply_map k _ ((W.endAt k).map.map_target hx.1)
  rw [(W.endAt k).map.right_inv hx.1] at h1
  have h2 : ((W.mapAt k t).symm x).1 = ((W.endAt k).map.symm x).1 + -(ε k * t) := rfl
  have h3 : ((W.mapAt k t).symm x).1 = ε k * (W.time x - t) := by
    rw [h2, h1]
    linear_combination -((W.endAt k).map.symm x).1 * W.sign_mul_self k
  have h4 : |W.time x - t| ≤ L := abs_le.2 ⟨by linarith [hx.2.1], by linarith [hx.2.2]⟩
  have h5 : |ε k| = 1 := by
    rcases mul_self_eq_one_iff.1 (W.sign_mul_self k) with h | h <;> simp [h]
  rwa [h3, abs_mul, h5, one_mul]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [J.Boundaryless] in
private theorem norm_gaugeTransform_mapAt_le {A : M → FormSpace} {D : ℝ × (N k).Slice → FormSpace}
    {g : ℝ × (N k).Slice → ℍ[ℝ]} (hg : g ∈ (N k).bundle.cylinder.gaugeGroup) {δ : ℝ}
    (h : ∀ p, |p.1| ≤ L → ‖(N k).bundle.cylinder.gaugeTransform g
      (fun p => A ((W.endAt k).map (p.1 + ε k * t, p.2))) p - D p‖ ≤ δ)
    (hx : x ∈ W.piece k (Ioo (t - L) (t + L))) :
    (F.IsSmoothAt (g ∘ (W.mapAt k t).symm) x ∧ ‖(g ∘ (W.mapAt k t).symm) x‖ = 1) ∧
      ‖F.gaugeTransform (g ∘ (W.mapAt k t).symm) A x - (D ∘ (W.mapAt k t).symm) x‖ ≤ δ := by
  have h1 := ((N k).bundle.isIdentification_translate (ε k * t)).trans (W.endAt k).isIdentification
  obtain ⟨h2, h3⟩ := mem_target_mapAt hx
  exact ⟨isSmoothAt_comp_symm h1 hg h2, (congrArg (fun a => ‖a - D ((W.mapAt k t).symm x)‖)
    (gaugeTransform_comp h1 hg h2)).trans_le (h _ h3)⟩

end Map

variable [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] [Finite κ] {W : F.Ends N ε}
  {P : Perturbation F} {R : ℝ}

/-- **Few solutions with given loud windows are far from each other**, up to later and later times
on some ends. -/
theorem HasLimitsBefore.exists_card_le {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {Z : Set κ} {b : ι → ℝ} {K : ι → Set (M → FormSpace)}
    (hP : ∀ k, (W.toEnd k).IsSliceTermAfter P.toFun R)
    (hN : ∀ k, (N k).term.IsRegular) (hc : ∀ k, ConnectedSpace (N k).Slice)
    (hK : W.HasLimitsBefore l P Z b K) :
    ∃ e : ℝ≥0∞, 0 < e ∧ ∀ (m : ℕ) (ρ : ℝ≥0), 0 < ρ → ∃ n : ℕ, ∀ᶠ i in l,
      ∀ (S : Finset (κ × ℕ)) (C : Finset (M → FormSpace)), S.card ≤ m → ↑C ⊆ K i →
        (∀ A ∈ C, W.IsQuietBefore Z (b i) A S e) → (C : Set (M → FormSpace)).Pairwise
          (fun A B => ¬F.IsQuiet {B} A (W.beforeOn Z (b i - n)) ρ) → C.card ≤ n := by
  classical
  have : SecondCountableTopology H := I.secondCountableTopology
  have : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
  obtain ⟨e, he, h⟩ := exists_isQuiet_before hP hN hc
  refine ⟨e, he, fun m ρ hρ => ?_⟩
  obtain ⟨L, η, hη, h⟩ := h m ρ hρ
  -- the number of places is fixed
  suffices key : ∀ j ≤ m, ∃ n : ℕ, ∀ᶠ i in l, ∀ (S : Finset (κ × ℕ)) (C : Finset (M → FormSpace)),
      S.card = j → ↑C ⊆ K i → (∀ A ∈ C, W.IsQuietBefore Z (b i) A S e) →
        (C : Set (M → FormSpace)).Pairwise
          (fun A B => ¬F.IsQuiet {B} A (W.beforeOn Z (b i - n)) ρ) → C.card ≤ n by
    choose! n hn using key
    have hle {j : ℕ} (hj : j ≤ m) : n j ≤ ∑ j ∈ Finset.range (m + 1), n j :=
      Finset.single_le_sum (f := n) (fun _ _ => Nat.zero_le _) (Finset.mem_range_succ_iff.2 hj)
    refine ⟨∑ j ∈ Finset.range (m + 1), n j, ?_⟩
    filter_upwards [(Finset.range (m + 1)).eventually_all.2 fun j hj =>
      hn j (Finset.mem_range_succ_iff.1 hj)] with i hi S C hS hCK hCe hCρ
    exact (hi _ (Finset.mem_range_succ_iff.2 hS) S C rfl hCK hCe fun A hA B hB hAB h' =>
      hCρ hA hB hAB (h'.mono (W.beforeOn_mono (sub_le_sub_left (Nat.cast_le.2 (hle hS)) _))
        le_rfl)).trans (hle hS)
  intro j hj
  by_contra! H
  obtain ⟨i, hi, H⟩ := exists_seq_of_frequently fun n => H n
  choose S C hS hCK hCe hCρ hCn using H
  -- the places along the hyperfilter
  set l' := hyperfilter ℕ
  have hnat := (tendsto_natCast_atTop_atTop (R := ℝ)).mono_left Nat.hyperfilter_le_atTop
  have hb : Tendsto (fun n => b (i n)) l' atTop := hK.tendsto.comp hi
  obtain ⟨q, hq⟩ : ∃ q : ℕ → Fin j → κ × ℕ, ∀ n, ∀ p ∈ S n, ∃ a, q n a = p :=
    ⟨fun n a => ((S n).equivFinOfCardEq (hS n)).symm a, fun n p hp =>
      ⟨(S n).equivFinOfCardEq (hS n) ⟨p, hp⟩, congrArg Subtype.val (Equiv.symm_apply_apply _ _)⟩⟩
  have hk (a : Fin j) : ∃ k, ∀ᶠ n in l', (q n a).1 = k :=
    Ultrafilter.eventually_exists_iff.1 (.of_forall fun n => ⟨_, rfl⟩)
  choose k hk using hk
  obtain ⟨R', hLR, hR'⟩ : ∃ R', L ≤ R' ∧ ∀ a, ∀ᶠ n in l',
      Tendsto (fun n => ((q n a).2 : ℝ)) l' atTop ∨ (q n a).2 + L ≤ R' := by
    refine ((eventually_ge_atTop L).and (eventually_all.2 fun a => ?_)).exists
    by_cases ha : Tendsto (fun n => ((q n a).2 : ℝ)) l' atTop
    · exact .of_forall fun _ => .of_forall fun _ => .inl ha
    · obtain ⟨c, hc⟩ := not_forall.1 (mt tendsto_atTop.2 ha)
      refine (eventually_ge_atTop (c + L)).mono fun R' hR' =>
        (Ultrafilter.eventually_not.2 hc).mono fun n hn => .inr ?_
      linarith
  -- the places which are far from the last times
  obtain ⟨c, hc0, hc⟩ : ∃ c : ℝ, 0 ≤ c ∧ ∀ a, ∀ᶠ n in l',
      Tendsto (fun n => b (i n) - (q n a).2) l' atTop ∨ b (i n) - c < (q n a).2 + L := by
    refine ((eventually_ge_atTop 0).and (eventually_all.2 fun a => ?_)).exists
    by_cases ha : Tendsto (fun n => b (i n) - (q n a).2) l' atTop
    · exact .of_forall fun _ => .of_forall fun _ => .inl ha
    · obtain ⟨c, hc⟩ := not_forall.1 (mt tendsto_atTop.2 ha)
      refine (eventually_gt_atTop (c - L)).mono fun c' hc' =>
        (Ultrafilter.eventually_not.2 hc).mono fun n hn => .inr ?_
      linarith
  -- the limits
  have hd (n : ℕ) : ∃ A, A ∈ C n := Finset.card_pos.1 ((Nat.zero_le n).trans_lt (hCn n))
  choose d hd using hd
  let f (x : ℕ → M → FormSpace) (n : ℕ) : M → FormSpace := if x n ∈ C n then x n else d n
  have hfC (x n) : f x n ∈ C n := by
    simp only [f]
    split_ifs with h1
    exacts [h1, hd n]
  have hf (x n) : f x n ∈ K (i n) := hCK n (hfC x n)
  let σ := {a : Fin j // Tendsto (fun n => ((q n a).2 : ℝ)) l' atTop ∧
    (k a ∈ Z → Tendsto (fun n => b (i n) - (q n a).2) l' atTop)}
  choose B hB hB' using fun x : ℕ → M → FormSpace => hK.exists_limit hi (hf x)
  choose D hD hD' using fun (a : σ) (x : ℕ → M → FormSpace) => hK.exists_limit_far (k := k a)
    (t := fun n => (q n a).2) hi (hf x) a.2.1 a.2.2
  obtain ⟨Y, _, _, Φ, hΦ⟩ := exists_secondCountable F.forms (W.isEndSystem.isCompact_le R')
  choose Y' hY hY' Φ' hΦ' using fun a : σ => exists_secondCountable (N (k a)).bundle.cylinder.forms
    ((isCompact_Icc (a := -L) (b := L)).prod (isCompact_univ (X := (N (k a)).Slice)))
  -- the volume
  obtain ⟨V, hV, hV'⟩ : ∃ V : ℝ≥0, T.volume {x | W.time x ≤ R'} ≤ V ∧
      ∀ k t, T.volume (W.piece k (Ioo (t - L) (t + L))) ≤ V := by
    have h1 (k : κ) : ENNReal.ofReal (2 * L) * (N k).frame.volume univ ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top isCompact_univ.measure_ne_top
    obtain ⟨V, hV⟩ := (finite_range fun k => (ENNReal.ofReal (2 * L) *
      (N k).frame.volume univ).toNNReal).bddAbove
    refine ⟨(T.volume {x | W.time x ≤ R'}).toNNReal + V, ?_, fun k t => ?_⟩
    · rw [ENNReal.coe_add, ENNReal.coe_toNNReal (W.isEndSystem.isCompact_le R').measure_ne_top]
      exact le_self_add
    · refine (volume_piece_le W k _ _).trans ?_
      rw [show t + L - (t - L) = 2 * L by ring, ← ENNReal.coe_toNNReal (h1 k), ENNReal.coe_le_coe]
      exact (hV (mem_range_self k)).trans le_add_self
  obtain ⟨δ, hδ, hδη⟩ : ∃ δ : ℝ≥0, 0 < δ ∧ (1 + V) * (3 * δ) ≤ η := by
    refine ⟨η / (3 * (1 + V)), by positivity, le_of_eq ?_⟩
    field_simp
  have hnear (x y : ℕ → M → FormSpace) (hx : ∀ᶠ n in l', x n ∈ C n) (hy : ∀ᶠ n in l', y n ∈ C n)
      (hxy : dist (Φ (B x), fun a => Φ' a (D a x)) (Φ (B y), fun a => Φ' a (D a y)) < δ) :
      ∀ᶠ n in l', F.IsQuiet {y n} (x n) (W.beforeOn Z (b (i n) - n)) ρ := by
    have hΦ₀ : dist (Φ (B x)) (Φ (B y)) ≤ δ := (le_max_left _ _).trans hxy.le
    have hΦ₁ (a : σ) : dist (Φ' a (D a x)) (Φ' a (D a y)) ≤ δ :=
      (dist_le_pi_dist (fun a => Φ' a (D a x)) (fun a => Φ' a (D a y)) a).trans
        ((le_max_right _ _).trans hxy.le)
    have hBs (x) : F.forms.IsSmooth (B x) := (hB x).choose.1
    have hDs (a : σ) (x) : (N (k a)).bundle.cylinder.forms.IsSmooth (D a x) := (hD a x).choose.1
    filter_upwards [hx, hy, hB' x R' δ hδ, hB' y R' δ hδ, eventually_all.2 fun a => hD' a x L δ hδ,
      eventually_all.2 fun a => hD' a y L δ hδ, eventually_all.2 hk, eventually_all.2 hR',
      eventually_all.2 hc, hnat.eventually_ge_atTop (c + 2 * L), hb.eventually_ge_atTop (3 * L + c)]
      with n h1 h2 ⟨g, hg, hgx⟩ ⟨g', hg', hgy⟩ h3 h4 h5 h6 h7 h8 h9
    have hx' : f x n = x n := if_pos h1
    have hy' : f y n = y n := if_pos h2
    rw [hx'] at hgx
    rw [hy'] at hgy
    have hcore {U : Set M} (hU : IsOpen U) (hUR : ∀ z ∈ U, W.time z ≤ R') :
        F.IsQuiet {y n} (x n) U η :=
      isQuiet_of_near hU.measurableSet
        (fun z hz => ⟨⟨hg.1.isSmoothAt z, hg.2 z⟩, hgx z (hUR z hz)⟩)
        (fun z hz => ⟨⟨hg'.1.isSmoothAt z, hg'.2 z⟩, hgy z (hUR z hz)⟩)
        (fun z hz => (hΦ _ _ (hBs x) (hBs y) z (hUR z hz)).trans hΦ₀)
        ((measure_mono hUR).trans hV) hδη
    refine (h Z (b (i n) - c) (S n) (x n) (y n) (by linarith) ((hS n).trans_le hj) ?_
      (hcore (isOpen_lt W.isEndSystem.contMDiff.continuous continuous_const)
        fun z hz => hz.le.trans hLR) fun p hp hpZ => ?_).mono (W.beforeOn_mono (by linarith)) le_rfl
    · have h10 {A : M → FormSpace} (hA : A ∈ C n) := hCK n hA
      rintro A (rfl | rfl)
      all_goals
        exact ⟨hK.isConnection (h10 ‹_›), fun x hx => hK.equation_eq_zero (h10 ‹_›) x
          (W.beforeOn_mono (by linarith) hx), (hCe n _ ‹_›).mono (by linarith)⟩
    · obtain ⟨a, rfl⟩ := hq n p hp
      rw [h5 a] at hpZ ⊢
      obtain ha | ha := h6 a
      · have ha' (haZ : k a ∈ Z) : Tendsto (fun n => b (i n) - (q n a).2) l' atTop :=
          (h7 a).resolve_right (hpZ haZ).not_gt
        obtain ⟨g, hg, hgx⟩ := h3 ⟨a, ha, ha'⟩
        obtain ⟨g', hg', hgy⟩ := h4 ⟨a, ha, ha'⟩
        rw [hx'] at hgx
        rw [hy'] at hgy
        exact isQuiet_of_near (W.isOpen_piece _ isOpen_Ioo).measurableSet
          (fun z hz => norm_gaugeTransform_mapAt_le hg hgx hz)
          (fun z hz => norm_gaugeTransform_mapAt_le hg' hgy hz)
          (fun z hz => (hΦ' ⟨a, ha, ha'⟩ _ _ (hDs _ x) (hDs _ y) _
            ⟨abs_le.1 (mem_target_mapAt hz).2, mem_univ _⟩).trans (hΦ₁ ⟨a, ha, ha'⟩)) (hV' _ _) hδη
      · exact hcore (W.isOpen_piece _ isOpen_Ioo) fun z hz => hz.2.2.le.trans ha
  obtain ⟨n₀, hn₀⟩ := exists_eventually_card_le (l := l')
    (near := fun n A B => F.IsQuiet {B} A (W.beforeOn Z (b (i n) - n)) ρ) hCρ
    (fun x => (Φ (B x), fun a => Φ' a (D a x))) (δ := δ) (by exact_mod_cast hδ)
    fun x y hx hy hxy => (hnear x y hx hy (by
      rwa [edist_nndist, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe, coe_nndist] at hxy)).frequently
  obtain ⟨n, hn, hn'⟩ := (hn₀.and (Nat.hyperfilter_le_atTop (eventually_ge_atTop n₀))).exists
  exact (hn'.trans_lt (hCn n)).not_ge hn

/-- **Few solutions with given loud windows are far from each other.** -/
theorem HasRegularLimits.exists_card_le {K : Set (M → FormSpace)}
    (hP : ∀ k, (W.toEnd k).IsSliceTermAfter P.toFun R)
    (hN : ∀ k, (N k).term.IsRegular) (hc : ∀ k, ConnectedSpace (N k).Slice)
    (hK : W.HasRegularLimits P K) :
    ∃ e : ℝ≥0∞, 0 < e ∧ ∀ (m : ℕ) (ρ : ℝ≥0), 0 < ρ → ∃ n : ℕ,
      ∀ (S : Finset (κ × ℕ)) (C : Finset (M → FormSpace)), S.card ≤ m → ↑C ⊆ K →
        (∀ A ∈ C, W.IsQuietOff A S e) →
          (C : Set (M → FormSpace)).Pairwise (fun A B => ¬F.IsQuiet {B} A univ ρ) → C.card ≤ n := by
  obtain ⟨e, he, h⟩ := hK.hasLimitsBefore.exists_card_le hP hN hc
  refine ⟨e, he, fun m ρ hρ => ?_⟩
  obtain ⟨n, hn⟩ := h m ρ hρ
  obtain ⟨i, hi⟩ := hn.exists
  exact ⟨n, fun S C hS hCK hCe hCρ => hi S C hS hCK (fun A hA => (hCe A hA).isQuietBefore) (by
    simpa using hCρ)⟩

end Ends

end QuaternionBundle

end FurtherProofs.InstantonKnot
