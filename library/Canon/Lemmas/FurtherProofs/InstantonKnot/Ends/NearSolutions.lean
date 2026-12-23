/-
Solutions on a four-manifold with ends which are near each other where they are loud.
-/
import Canon.Lemmas.FloerAnalysis.CR.ModelSection
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.CalmPieces
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.NearOn
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.IdentificationIntegral
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.QuietUnion
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.Sweep

/-!
# Solutions near each other

Two solutions on a four-manifold with cylindrical ends have much energy in a bounded number of
windows of the ends only.  If they are near each other there and on the core, up to gauge
transformations, then they are near each other everywhere.  For where they have little energy they
are close to constant connections, and these are isolated.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.exists_isQuiet_before`: solutions up to a
  time on some ends.
* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.exists_isQuiet_univ`: solutions on the whole
  manifold.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal Topology
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot.QuaternionBundle.Ends

/-- Exponential functions of the time on a cylinder have bounded norms. -/
private theorem exists_eLpNorm_exp_le {N : Type*} [MeasurableSpace N] (ν : Measure N)
    [IsFiniteMeasure ν] {δ : ℝ} (hδ : 0 < δ) : ∃ K : ℝ≥0, ∀ p ∈ ({2, 4} : Set ℝ≥0∞), ∀ a : ℝ,
      eLpNorm (fun q : ℝ × N => Real.exp (-δ * |q.1 - a|)) p (volume.prod ν) ≤ K := by
  set f : ℝ × N → ℝ := fun q => Real.exp (-δ * |q.1|)
  have hf (p : ℝ≥0∞) (hp : p ∈ ({2, 4} : Set ℝ≥0∞)) : MemLp f p (volume.prod ν) := by
    have h0 : p ≠ 0 ∧ p ≠ ⊤ := by rcases hp with rfl | rfl <;> simp
    refine MemLp.comp_fst (f := fun t : ℝ => Real.exp (-δ * |t|))
      ((integrable_norm_rpow_iff (by fun_prop) h0.1 h0.2).1 ?_) ν
    refine (FloerAnalysis.integrable_exp_neg_const_mul_abs
      (mul_pos hδ (ENNReal.toReal_pos h0.1 h0.2))).congr (.of_forall fun t => ?_)
    beta_reduce
    rw [Real.norm_eq_abs, Real.abs_exp, ← Real.exp_mul]
    ring_nf
  refine ⟨(eLpNorm f 2 (volume.prod ν)).toNNReal + (eLpNorm f 4 (volume.prod ν)).toNNReal,
    fun p hp a => ?_⟩
  refine (eLpNorm_comp_measurePreserving (hf p hp).1
    ((measurePreserving_sub_right volume a).prod (.id ν))).trans_le ?_
  rw [ENNReal.coe_add, ENNReal.coe_toNNReal (hf 2 (by simp)).2.ne,
    ENNReal.coe_toNNReal (hf 4 (by simp)).2.ne]
  rcases hp with rfl | rfl
  exacts [le_self_add, le_add_self]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  {κ : Type*} [Finite κ] {N : κ → SliceDatum J} {ε : κ → ℝ} {W : F.Ends N ε}
  {P : Perturbation F} {R : ℝ}

/-- Distances of times of an end. -/
private theorem abs_sub_mul {σ : ℝ} (hσ : σ * σ = 1) (s t : ℝ) : |s - σ * t| = |σ * s - t| := by
  rcases mul_self_eq_one_iff.1 hσ with rfl | rfl
  · simp
  · rw [← abs_neg]
    ring_nf

/-- **Calm pieces** of an end, which may be infinite. -/
private theorem exists_isNearOn (hP : ∀ k, (W.toEnd k).IsSliceTermAfter P.toFun R)
    (hN : ∀ k, (N k).term.IsRegular) (hc : ∀ k, ConnectedSpace (N k).Slice) :
    ∃ e : ℝ≥0∞, 0 < e ∧ ∃ δ > 0, ∀ c > 0, ∃ ℓ : ℝ, 1 ≤ ℓ ∧ ∀ (Z : Set κ) (u : ℝ) A S,
      F.IsConnection A → (∀ x ∈ W.beforeOn Z u, P.equation A x = 0) → W.IsQuietBefore Z u A S e →
      ∀ k a (b : EReal), ℓ ≤ a → ((a + ℓ : ℝ) : EReal) ≤ b → (k ∈ Z → b + ℓ ≤ (u : EReal)) →
        (∀ j : ℕ, (k, j) ∈ S → j + 1 ≤ a ∨ b + ℓ < (j : ℝ)) →
          ∃ (x : (N k).CriticalClass) (s t : ℝ), (N k).bundle.cylinder.IsNearOn
            {p | a + ℓ ≤ ε k * p.1 ∧ ((ε k * p.1 : ℝ) : EReal) ≤ b} (A ∘ (W.endAt k).map)
              (fun p => liftForm (x.out.1 p.2))
                fun p => c * (Real.exp (-δ * |p.1 - s|) + Real.exp (-δ * |p.1 - t|)) := by
  obtain ⟨e, he, δ, hδ, C, hC, r, h⟩ := exists_norm_sub_le_of_isQuietBefore hP hN hc
  refine ⟨e, he, δ / 2, half_pos hδ, fun c hc => ?_⟩
  obtain ⟨ℓ, hℓ, hℓr, hℓ1⟩ : ∃ ℓ, C * Real.exp (-(δ / 2 * ℓ)) ≤ c ∧ r ≤ ℓ ∧ 1 ≤ ℓ := by
    have h1 : Tendsto (fun ℓ => C * Real.exp (-(δ / 2 * ℓ))) atTop (𝓝 (C * 0)) :=
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_id.const_mul_atTop (half_pos hδ))).const_mul C
    rw [mul_zero] at h1
    exact ((h1.eventually_le_const hc).and
      ((eventually_ge_atTop r).and (eventually_ge_atTop 1))).exists
  have key {m : ℝ} (hm : ℓ ≤ m) : C * Real.exp (-δ * m) ≤ c * Real.exp (-(δ / 2) * |m|) := by
    have h1 : Real.exp (-δ * m) = Real.exp (-(δ / 2 * m)) * Real.exp (-(δ / 2) * |m|) := by
      rw [← Real.exp_add, abs_of_nonneg (by linarith)]
      ring_nf
    rw [h1, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right (le_trans ?_ hℓ) (Real.exp_pos _).le
    gcongr
  refine ⟨ℓ, hℓ1, fun Z u A S hA hA0 hS k a b ha hab hbu hj => ?_⟩
  have hσ := abs_sub_mul (W.sign_mul_self k)
  induction b with
  | bot => exact absurd hab (by simp)
  | coe b =>
    norm_cast at hab
    obtain ⟨x, g, hg, hx⟩ := (h Z u A S hA hA0 hS k a (hℓr.trans ha)).1 (b + ℓ) (by linarith)
      (fun hk => by exact_mod_cast hbu hk)
      fun j hjS => (hj j hjS).imp_right fun h => by exact_mod_cast h
    refine ⟨x, ε k * a, ε k * (b + ℓ), g, fun p hp => ⟨⟨hg.1.isSmoothAt p, hg.2 p⟩, ?_⟩⟩
    norm_cast at hp
    refine (hx p ⟨by linarith [hp.1], by linarith [hp.2]⟩).trans ?_
    beta_reduce
    rw [hσ, hσ, mul_add, abs_sub_comm _ (b + ℓ)]
    rcases min_choice (ε k * p.1 - a) (b + ℓ - ε k * p.1) with h1 | h1 <;> rw [h1]
    · exact (key (by linarith [hp.1])).trans (le_add_of_nonneg_right (by positivity))
    · exact (key (by linarith [hp.2])).trans (le_add_of_nonneg_left (by positivity))
  | top =>
    obtain ⟨x, g, hg, hx⟩ := (h Z u A S hA hA0 hS k a (hℓr.trans ha)).2
      (fun hk => by simpa using hbu hk) fun j hjS => (hj j hjS).resolve_right (by simp)
    refine ⟨x, ε k * a, ε k * a, g, fun p hp => ⟨⟨hg.1.isSmoothAt p, hg.2 p⟩, ?_⟩⟩
    refine (hx p (by linarith [hp.1])).trans ((key (by linarith [hp.1])).trans ?_)
    beta_reduce
    rw [hσ, mul_add]
    exact le_add_of_nonneg_right (by positivity)

omit [BoundarylessManifold I M] [Finite κ] in
/-- Connections which are near each other on a piece of an end, as connections on the cylinder. -/
private theorem isQuiet_piece {k : κ} {s : Set ℝ} (hs : MeasurableSet s) (h0 : s ⊆ Ioi 0)
    {A B : M → FormSpace} {φ : ℝ × (N k).Slice → ℝ} {η : ℝ≥0}
    (h : (N k).bundle.cylinder.IsNearOn {p | ε k * p.1 ∈ s} (A ∘ (W.endAt k).map)
      (B ∘ (W.endAt k).map) φ) (hφ : ∀ p, φ p ≤ η)
    (hφ' : ∀ q ∈ ({2, 4} : Set ℝ≥0∞), eLpNorm φ q (N k).frame.cylinder.volume ≤ η) :
    F.IsQuiet {B} A (W.piece k s) η := by
  have := J.secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact H' (N k).Slice
  set e := W.endAt k
  have himg : W.piece k s = e.map '' {p | ε k * p.1 ∈ s} := ext fun x => mem_piece_iff h0
  have hsub : {p : ℝ × (N k).Slice | ε k * p.1 ∈ s} ⊆ e.map.source := fun p hp =>
    (e.mem_source_map p).2 (h0 hp)
  have hm : MeasurableSet {p : ℝ × (N k).Slice | ε k * p.1 ∈ s} :=
    (measurable_fst.const_mul (ε k)) hs
  refine (h.comp (S' := W.piece k s) (A' := A) (B' := B) e.isIdentification.symm fun x hx =>
    ?_).isQuiet ?_ (fun x _ => hφ _) fun q hq => ?_
  · obtain ⟨p, hp, rfl⟩ := himg ▸ hx
    have h1 := e.map.left_inv (hsub hp)
    refine ⟨hx.1, ?_, ?_, ?_⟩
    · rwa [h1]
    · rw [h1]; rfl
    · rw [h1]; rfl
  · exact e.map.open_target.measurableSet.inter (W.isEndSystem.contMDiff.continuous.measurable hs)
  · rw [himg, e.isIdentification.toIsIdentification.eLpNorm_image hsub]
    refine (eLpNorm_congr_ae ((ae_restrict_mem hm).mono fun p hp => ?_)).trans_le
      ((eLpNorm_restrict_le _ _ _ _).trans (hφ' q hq))
    exact congrArg φ (e.map.left_inv (hsub hp))

omit [Finite κ] in
/-- The last place before the time `a`, or else the time `b`. -/
private theorem exists_last (S : Finset (κ × ℕ)) (k : κ) (a b : ℝ) : ∃ t, b ≤ t ∧
    (∀ j : ℕ, (k, j) ∈ S → j < a → j + 1 ≤ t) ∧
      (t = b ∨ ∃ j : ℕ, (k, j) ∈ S ∧ j < a ∧ t = j + 1) := by
  classical
  obtain ⟨t, ht, h⟩ := (insert b ((S.filter fun p => p.1 = k ∧ p.2 < a).image
    fun p => (p.2 : ℝ) + 1)).exists_max_image id ⟨b, Finset.mem_insert_self _ _⟩
  simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_filter, id] at ht h
  refine ⟨t, h b (.inl rfl), fun j hj hja => h _ (.inr ⟨(k, j), ⟨hj, rfl, hja⟩, rfl⟩), ?_⟩
  exact ht.imp_right fun ⟨⟨_, j⟩, ⟨hj, rfl, hja⟩, h⟩ => ⟨j, hj, hja, h.symm⟩

/-- **Solutions up to later and later times** on some ends which are near each other on the core and
where they are loud are near each other, except near these times. -/
theorem exists_isQuiet_before [T2Space M] (hP : ∀ k, (W.toEnd k).IsSliceTermAfter P.toFun R)
    (hN : ∀ k, (N k).term.IsRegular) (hc : ∀ k, ConnectedSpace (N k).Slice) :
    ∃ e : ℝ≥0∞, 0 < e ∧ ∀ (m : ℕ) (ρ : ℝ≥0), 0 < ρ → ∃ (L : ℝ) (η : ℝ≥0), 0 < η ∧
      ∀ (Z : Set κ) (u : ℝ) (S : Finset (κ × ℕ)) (A B : M → FormSpace), 3 * L ≤ u → S.card ≤ m →
        (∀ D ∈ ({A, B} : Set (M → FormSpace)), F.IsConnection D ∧
          (∀ x ∈ W.beforeOn Z u, P.equation D x = 0) ∧ W.IsQuietBefore Z u D S e) →
            F.IsQuiet {B} A {x | W.time x < L} η →
              (∀ p ∈ S, (p.1 ∈ Z → p.2 + L ≤ u) →
                F.IsQuiet {B} A (W.piece p.1 (Ioo (p.2 - L) (p.2 + L))) η) →
                  F.IsQuiet {B} A (W.beforeOn Z (u - 2 * L)) ρ := by
  obtain ⟨e, he, δ, hδ, hcalm⟩ := exists_isNearOn hP hN hc
  choose d hd hiso using fun k => (N k).term.exists_isGaugeEquivalent_of_norm_le (hN k)
  choose K hK using fun k => exists_eLpNorm_exp_le (N k).frame.volume hδ
  have := fun k => (N k).term.finite_criticalClass (hN k)
  choose C₀ hC₀ using fun x : Σ k, (N k).CriticalClass => (hN x.1).exists_hasGap x.2.out.2
  choose C₁ η₁ hη₁ hjoin using fun x : Σ k, (N k).CriticalClass =>
    W.exists_isQuiet_union x.1 (hC₀ x) x.2.out.2.1
  obtain ⟨C, hC, hC1⟩ : ∃ C, (∀ x, C₁ x ≤ C) ∧ 1 ≤ C :=
    ((eventually_all.2 fun x => eventually_ge_atTop (C₁ x)).and (eventually_ge_atTop 1)).exists
  refine ⟨e, he, fun m ρ hρ => ?_⟩
  obtain ⟨r, hr⟩ := W.exists_forall_sweep m
  have hsmall {a b : ℝ≥0} (hb : 0 < b) : ∀ᶠ c in 𝓝[>] (0 : ℝ≥0), c * a ≤ b := nhdsWithin_le_nhds
    (((continuous_mul_const a).tendsto' 0 0 (zero_mul _)).eventually_le_const hb)
  obtain ⟨η, ⟨hηρ, hη⟩, hη0⟩ := (((hsmall (a := C ^ r) hρ).and
    (eventually_all.2 fun x => hsmall (a := C ^ r) (hη₁ x))).and self_mem_nhdsWithin).exists
  obtain ⟨c, ⟨hcη, hc'⟩, hc0⟩ := (((hsmall (a := 1) hη0).and (eventually_all.2 fun k =>
    (hsmall (a := 4 * (1 + K k)) hη0).and (hsmall (a := 5) (Real.toNNReal_pos.2 (hd k))))).and
      self_mem_nhdsWithin).exists
  rw [mul_one] at hcη
  obtain ⟨ℓ, hℓ1, hℓ⟩ := hcalm c hc0
  obtain ⟨L, hL⟩ := hr (2 * ℓ + 6)
  have hL0 := abs_nonneg L
  have hL1 := le_abs_self L
  have hL2 := neg_abs_le L
  obtain ⟨D, hD⟩ : ∃ D, D = |L| + 3 * ℓ + 10 := ⟨_, rfl⟩
  refine ⟨D, c, hc0, fun Z u S A B hu hS hAB hcore hloud => ?_⟩
  obtain ⟨hA, hA0, hAS⟩ := hAB A (.inl rfl)
  obtain ⟨hB, hB0, hBS⟩ := hAB B (.inr rfl)
  obtain ⟨v, hv⟩ : ∃ v, v = u - 2 * D := ⟨_, rfl⟩
  have h1q {q : ℝ≥0∞} (hq : q ∈ ({2, 4} : Set ℝ≥0∞)) : 1 ≤ q := by
    rcases hq with rfl | rfl <;> norm_num
  -- the distances
  have h4 (k : κ) : 4 * c ≤ η ∧ 2 * c * K k + 2 * c * K k ≤ η := by
    have h : c * (4 * (1 + K k)) = 4 * c + (2 * c * K k + 2 * c * K k) := by ring
    exact ⟨le_self_add.trans (h ▸ (hc' k).1), le_add_self.trans (h ▸ (hc' k).1)⟩
  have hexp (t s u : ℝ) : c * (Real.exp (-δ * |t - s|) + Real.exp (-δ * |t - u|)) ≤ 2 * c := by
    have h (s : ℝ) : Real.exp (-δ * |t - s|) ≤ 1 :=
      Real.exp_le_one_iff.2 (by nlinarith [abs_nonneg (t - s)])
    nlinarith [h s, h u, c.coe_nonneg]
  have hexp' (k : κ) {q : ℝ≥0∞} (hq : q ∈ ({2, 4} : Set ℝ≥0∞)) (s u : ℝ) :
      eLpNorm (fun p : ℝ × (N k).Slice => c * (Real.exp (-δ * |p.1 - s|) +
        Real.exp (-δ * |p.1 - u|))) q (N k).frame.cylinder.volume ≤ (2 * c * K k : ℝ≥0) := by
    rw [MetricFrame.volume_cylinder]
    refine (eLpNorm_const_smul (c : ℝ) (fun p : ℝ × (N k).Slice => Real.exp (-δ * |p.1 - s|) +
      Real.exp (-δ * |p.1 - u|)) q _).trans_le ?_
    rw [mul_comm 2 c, mul_assoc, two_mul, ENNReal.coe_mul, ENNReal.coe_add,
      Real.enorm_of_nonneg c.coe_nonneg, ENNReal.ofReal_coe_nnreal]
    refine mul_le_mul_right ((eLpNorm_add_le (by fun_prop) (by fun_prop) (h1q hq)).trans
      (add_le_add (hK k q hq s) (hK k q hq u))) _
  -- pieces of the ends which are far from the places
  have hnear (k : κ) (a : ℝ) (b : EReal) (ha : 2 * ℓ + 6 ≤ a) (hb : k ∈ Z → b ≤ (v : EReal))
      (hj : ∀ j : ℕ, (k, j) ∈ S → j < a - (2 * ℓ + 6) ∨ b + (2 * ℓ + 6 : ℝ) < (j : ℝ)) :
      F.IsQuiet {B} A (W.piece k {t | a < t ∧ (t : EReal) < b}) η := by
    by_cases hab : (a : EReal) < b
    swap
    · exact hcore.mono (fun x hx => absurd ((EReal.coe_lt_coe hx.2.1).trans hx.2.2) hab) hcη
    obtain ⟨t, ht, hjt, ht'⟩ := exists_last S k a ℓ
    have hjb {j : ℕ} (hjS : (k, j) ∈ S) (hja : j < a) : j < a - (2 * ℓ + 6) := by
      refine (hj j hjS).resolve_right fun h => hja.not_gt (EReal.coe_lt_coe_iff.1 (hab.trans
        (lt_of_le_of_lt (le_add_of_nonneg_right (EReal.coe_nonneg.2 (by linarith))) h)))
    have hta : t + ℓ ≤ a := by
      rcases ht' with rfl | ⟨j, hjS, hja, rfl⟩
      · linarith
      · linarith [hjb hjS hja]
    have hfar (j : ℕ) (h : (k, j) ∈ S) : j + 1 ≤ t ∨ b + ℓ < (j : ℝ) :=
      (hj j h).imp (fun h' => hjt j h (by linarith)) fun h' =>
        lt_of_le_of_lt (add_le_add le_rfl (EReal.coe_le_coe (by linarith))) h'
    have htb : ((t + ℓ : ℝ) : EReal) ≤ b := (EReal.coe_le_coe hta).trans hab.le
    have hbu (hk : k ∈ Z) : b + ℓ ≤ (u : EReal) :=
      (add_le_add (hb hk) le_rfl).trans (EReal.coe_le_coe (show v + ℓ ≤ u by linarith))
    obtain ⟨x, s₁, s₂, hx⟩ := hℓ Z u A S hA hA0 hAS k t b ht htb hbu hfar
    obtain ⟨y, s₃, s₄, hy⟩ := hℓ Z u B S hB hB0 hBS k t b ht htb hbu hfar
    have hAB : (N k).bundle.cylinder.IsNearOn {p | ε k * p.1 = t + ℓ} (A ∘ (W.endAt k).map)
        (B ∘ (W.endAt k).map) fun _ => c := by
      have h1 {p : ℝ × (N k).Slice} (hp : ε k * p.1 = t + ℓ) : p ∈ (W.endAt k).map.source :=
        ((W.endAt k).mem_source_map p).2 (by linarith)
      have h2 {p : ℝ × (N k).Slice} (hp : ε k * p.1 = t + ℓ) :
          W.time ((W.endAt k).map p) = t + ℓ := (W.isEndSystem.apply_map k p (h1 hp)).trans hp
      obtain ⟨U, hU, hpU⟩ : ∃ U, F.IsQuiet {B} A U c ∧
          ∀ p : ℝ × (N k).Slice, ε k * p.1 = t + ℓ → (W.endAt k).map p ∈ U := by
        rcases ht' with rfl | ⟨j, hjS, hja, rfl⟩
        · exact ⟨_, hcore, fun p hp => (h2 hp).trans_lt (by linarith)⟩
        · refine ⟨_, hloud (k, j) hjS fun hk => ?_, fun p hp =>
            ⟨(W.endAt k).map.map_source (h1 hp), ?_⟩⟩
          · have h3 : a < v := EReal.coe_lt_coe_iff.1 (hab.trans_le (hb hk))
            show (j : ℝ) + D ≤ u
            linarith
          · rw [mem_preimage, h2 hp]
            constructor <;> linarith
      exact hU.isNearOn.comp (W.endAt k).isIdentification fun p hp => ⟨h1 hp, hpU p hp, rfl, rfl⟩
    have hsub : {p : ℝ × (N k).Slice | ε k * p.1 = t + ℓ} ⊆
        {p | t + ℓ ≤ ε k * p.1 ∧ ((ε k * p.1 : ℝ) : EReal) ≤ b} := fun p hp =>
      ⟨hp.ge, (congrArg Real.toEReal hp).trans_le htb⟩
    obtain rfl : x = y := by
      obtain ⟨g, hg, h⟩ := ((hx.mono hsub fun _ _ => le_rfl).symm.trans
        (hAB.trans (hy.mono hsub fun _ _ => le_rfl))).exists_slice (t := ε k * (t + ℓ)) fun _ => by
          rw [mem_ofPred_eq, ← mul_assoc, W.sign_mul_self, one_mul]
      refine Quotient.out_equiv_out.1 (hiso k _ _ x.out.2 y.out.2 ⟨g, hg, fun z => (h z).trans ?_⟩)
      have h5 := NNReal.coe_le_coe.2 (hc' k).2
      rw [Real.coe_toNNReal _ (hd k).le] at h5
      push_cast at h5
      linarith [hexp (ε k * (t + ℓ)) s₁ s₂, hexp (ε k * (t + ℓ)) s₃ s₄]
    refine isQuiet_piece (measurableSet_Ioi.inter (measurable_coe_real_ereal measurableSet_Iio))
      (fun s hs => ?_) ((hx.of_common hy).mono (fun p hp => ⟨hta.trans hp.1.le, hp.2.le⟩)
        fun _ _ => le_rfl) (fun p => ?_) fun q hq => ?_
    · exact (show 0 < a by linarith).trans hs.1
    · have h5 : 4 * (c : ℝ) ≤ η := (h4 k).1
      linarith [hexp p.1 s₁ s₂, hexp p.1 s₃ s₄]
    · refine (eLpNorm_add_le (by fun_prop) (by fun_prop) (h1q hq)).trans
        ((add_le_add (hexp' k hq s₁ s₂) (hexp' k hq s₃ s₄)).trans ?_)
      exact_mod_cast (h4 k).2
  have hlt {k : κ} {s : Set ℝ} {x : M} (hk : k ∈ Z) (hx : x ∈ W.piece k s ∩ W.beforeOn Z v) :
      W.time x < v := not_le.1 fun h => hx.2 k hk ⟨hx.1.1, h⟩
  have hnear' (k : κ) (a : ℝ) (b : EReal) (ha : 2 * ℓ + 6 ≤ a) (hj : ∀ j : ℕ, (k, j) ∈ S →
      j < a - (2 * ℓ + 6) ∨ b + (2 * ℓ + 6 : ℝ) < (j : ℝ)) :
      F.IsQuiet {B} A (W.piece k {t | a < t ∧ (t : EReal) < b} ∩ W.beforeOn Z v) η := by
    by_cases hk : k ∈ Z
    · refine (hnear k a (min b v) ha (fun _ => min_le_right _ _) fun j h => (hj j h).imp_right
        fun h => lt_of_le_of_lt (add_le_add (min_le_left _ _) le_rfl) h).mono (fun x hx => ?_)
          le_rfl
      exact ⟨hx.1.1, hx.1.2.1, lt_min hx.1.2.2 (EReal.coe_lt_coe (hlt hk hx))⟩
    · exact (hnear k a b ha (fun h => absurd h hk) hj).mono inter_subset_left le_rfl
  have h0 {U : Set M} (h : F.IsQuiet {B} A (U ∩ W.beforeOn Z v) η) :
      0 ≤ r → F.IsQuiet {B} A (U ∩ W.beforeOn Z v) (η * C ^ 0) :=
    fun _ => by rwa [pow_zero, mul_one]
  have key := hL S (fun i U => i ≤ r → F.IsQuiet {B} A (U ∩ W.beforeOn Z v) (η * C ^ i)) hS
    (fun i j U V hij hUV h hj => (h (hij.trans hj)).mono (inter_subset_inter_left _ hUV)
      (mul_le_mul_right (pow_le_pow_right₀ hC1 hij) η))
    (h0 (hcore.mono (fun x hx => ?_) hcη)) (fun k a ha => h0 ?_) (fun k a b ha hj => h0 ?_)
    (fun k a ha hj => h0 ?_) (fun i k t U ht hj hU hU' h₁ h₂ hi => ?_) le_rfl
  · exact hv ▸ key.mono (fun x hx => ⟨trivial, hx⟩) hηρ
  · exact lt_of_lt_of_le (show W.time x < L from hx.1) (by linarith)
  · by_cases h : ∃ j : ℕ, (k, j) ∈ S ∧ a - (2 * ℓ + 6) ≤ j ∧ j ≤ a + L + (2 * ℓ + 6)
    · obtain ⟨j, hjS, h1, h2⟩ := h
      by_cases hk : k ∈ Z ∧ v ≤ a
      · exact hcore.mono (fun x hx => absurd (hk.2.trans hx.1.2.1.le) (not_le.2 (hlt hk.1 hx))) hcη
      · refine (hloud (k, j) hjS fun hkZ => ?_).mono (fun x hx => ⟨hx.1.1, by linarith [hx.1.2.1],
          by linarith [hx.1.2.2]⟩) hcη
        have h3 : a < v := not_le.1 fun h => hk ⟨hkZ, h⟩
        show (j : ℝ) + D ≤ u
        linarith
    · push Not at h
      refine (hnear' k a (a + L : ℝ) ha fun j hjS => ?_).mono
        (fun x hx => ⟨⟨hx.1.1, hx.1.2.1, EReal.coe_lt_coe hx.1.2.2⟩, hx.2⟩) le_rfl
      exact (lt_or_ge (j : ℝ) (a - (2 * ℓ + 6))).imp_right fun h' => by
        exact_mod_cast h j hjS h'
  · exact (hnear' k a b ha fun j h => (hj j h).imp_right fun h => by exact_mod_cast h).mono
      (fun x hx => ⟨⟨hx.1.1, hx.1.2.1, EReal.coe_lt_coe hx.1.2.2⟩, hx.2⟩) le_rfl
  · exact (hnear' k a ⊤ ha fun j h => .inl (hj j h)).mono
      (fun x hx => ⟨⟨hx.1.1, hx.1.2, EReal.coe_lt_top _⟩, hx.2⟩) le_rfl
  · have hi' : i ≤ r := by omega
    have h3 : η * C ^ i ≤ η * C ^ r := mul_le_mul_right (pow_le_pow_right₀ hC1 hi') η
    have h5 : η ≤ η * C ^ i := le_mul_of_one_le_right' (one_le_pow₀ hC1)
    by_cases hk : k ∈ Z ∧ v < t + 2
    · exact (h₁ hi').mono (fun x hx => ⟨⟨hx.1, fun h => hx.2 k hk.1 ⟨h.1, hk.2.le.trans h.2⟩⟩,
        hx.2⟩) (mul_le_mul_right (pow_le_pow_right₀ hC1 i.le_succ) η)
    have htv (hkZ : k ∈ Z) : t + 2 ≤ v := not_lt.1 fun h => hk ⟨hkZ, h⟩
    obtain ⟨x, s, w, hx⟩ := hℓ Z u B S hB hB0 hBS k (t - 2 - ℓ) (t + 2 : ℝ) (by linarith)
      (EReal.coe_le_coe (by linarith)) (fun hkZ => EReal.coe_le_coe (show t + 2 + ℓ ≤ u by
        linarith [htv hkZ])) fun j h => (hj j h).imp (fun h => by linarith) fun h => by
          exact_mod_cast (show t + 2 + ℓ < j by linarith)
    refine (hjoin ⟨k, x⟩ t (U ∩ W.beforeOn Z v) A B (η * C ^ i) (by linarith) (h3.trans (hη _))
      (hU.inter (W.isOpen_beforeOn (by linarith))) (subset_inter hU' (W.piece_subset_beforeOn
        fun hkZ s hs => hs.2.trans_le (htv hkZ))) hA hB ?_
      ((h₁ hi').mono (fun x hx => ⟨⟨hx.1.1, hx.2⟩, hx.1.2⟩) le_rfl)
      ((h₂ hi').mono (fun x hx => ⟨⟨hx.1.1, hx.2⟩, hx.1.2⟩) le_rfl)).mono subset_rfl ?_
    · refine (hx.mono (fun p hp => ?_) fun _ _ => le_rfl).isQuiet
        ((measurable_fst.const_mul (ε k)) measurableSet_Ioo) (fun p _ => ?_) fun q hq => ?_
      · exact ⟨by linarith [hp.1], EReal.coe_le_coe hp.2.le⟩
      · have h6 : 4 * (c : ℝ) ≤ (η * C ^ i : ℝ≥0) := (h4 k).1.trans h5
        linarith [hexp p.1 s w, c.coe_nonneg]
      · exact (eLpNorm_restrict_le _ _ _ _).trans ((hexp' k hq s w).trans
          (ENNReal.coe_le_coe.2 ((le_self_add.trans (h4 k).2).trans h5)))
    · rw [pow_succ, mul_comm (C ^ i), mul_left_comm]
      gcongr
      exact hC _

/-- **Solutions which are near each other** on the core and where they are loud are near each other
everywhere. -/
theorem exists_isQuiet_univ [T2Space M] (hP : ∀ k, (W.toEnd k).IsSliceTermAfter P.toFun R)
    (hN : ∀ k, (N k).term.IsRegular) (hc : ∀ k, ConnectedSpace (N k).Slice) :
    ∃ e : ℝ≥0∞, 0 < e ∧ ∀ (m : ℕ) (ρ : ℝ≥0), 0 < ρ → ∃ (L : ℝ) (η : ℝ≥0), 0 < η ∧
      ∀ (S : Finset (κ × ℕ)) (A B : M → FormSpace), S.card ≤ m → F.IsSolution P.toFun A →
        F.IsSolution P.toFun B → W.IsQuietOff A S e → W.IsQuietOff B S e →
          F.IsQuiet {B} A {x | W.time x < L} η →
            (∀ p ∈ S, F.IsQuiet {B} A (W.piece p.1 (Ioo (p.2 - L) (p.2 + L))) η) →
              F.IsQuiet {B} A univ ρ := by
  obtain ⟨e, he, h⟩ := exists_isQuiet_before hP hN hc
  refine ⟨e, he, fun m ρ hρ => ?_⟩
  obtain ⟨L, η, hη, h⟩ := h m ρ hρ
  refine ⟨L, η, hη, fun S A B hS hA hB hAS hBS hcore hloud => ?_⟩
  have h1 {D : M → FormSpace} (hD : F.IsSolution P.toFun D) (hDS : W.IsQuietOff D S e) :
      F.IsConnection D ∧ (∀ x ∈ W.beforeOn ∅ (3 * L), P.equation D x = 0) ∧
        W.IsQuietBefore ∅ (3 * L) D S e :=
    ⟨hD.isConnection, fun x _ => congrFun (Perturbation.isSolution_iff.1 hD).2 x,
      hDS.isQuietBefore⟩
  exact W.beforeOn_empty ▸ h ∅ (3 * L) S A B le_rfl hS (by
    rintro D (rfl | rfl)
    exacts [h1 hA hAS, h1 hB hBS]) hcore fun p hp _ => hloud p hp

end FurtherProofs.InstantonKnot.QuaternionBundle.Ends
