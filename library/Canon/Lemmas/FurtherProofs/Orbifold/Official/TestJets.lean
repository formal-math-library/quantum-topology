/-
The norms of smooth sections with compact support over the cylinder on a closed bifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.SobolevSpaces.Spaces
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.SlicePath
import Canon.Lemmas.FurtherProofs.Orbifold.Official.PairComponents
import Canon.Lemmas.FurtherProofs.Orbifold.Regularity.CylinderComponents
import Canon.Lemmas.FurtherProofs.Orbifold.Sobolev.JetNorms

/-!
# The norms over the cylinder on a closed bifold

The norms in the charts of a smooth path of pairs with compact support are comparable to the norms
of the section over the cylinder that it gives, and these sections are dense in those of class
`L²_1`.

## Main results

* `FurtherProofs.Orbifold.Official.isSmooth_toPair_iff`: smooth paths of pairs.
* `FurtherProofs.Orbifold.Official.exists_normSq_le`,
  `FurtherProofs.Orbifold.Official.exists_lintegral_le`: the norms of all orders.
* `FurtherProofs.Orbifold.Official.exists_testJet`: the norms of the sections of class `L²_1`.
-/

open scoped Manifold ContDiff ENNReal NNReal
open Set MeasureTheory InstantonWeb GaugeAnalysis
open InstantonFloer.Admissible (exists_compactParts normSq normSq_mono_set valueAt)
open FurtherProofs.InstantonKnot.Official (testSubmodule)

noncomputable section

namespace FurtherProofs.Orbifold.Official

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (Coord 3) H} {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] {S : Set M} {A : BifoldAtlas 3 I M S}
  {P : BifoldBundle A} [CompactSpace M] [T2Space M] (g : BifoldMetric A) (ho : A.IsOriented)
  (hA : ∀ i, Convex ℝ (A.domain i)) {B : FrameOneForm A} (hB : P.IsConnection B)

/-- **Smooth paths of pairs** are the smooth sections over the cylinder. -/
theorem isSmooth_toPair_iff {u : ℝ → pairForms P} :
    (quaternionBundle g ho hA hB).imaginaryPairs.cylinder.IsSmooth
      (fun q : ℝ × Bifold A => toPair g hA (u q.1).1 q.2) ↔
        ∀ i, ContDiffOn ℝ ∞ (valueAt (fun t => (u t).1) i) (univ ×ˢ A.domain i) := by
  have h {i : A.Index} {p : ℝ × Coord 3} (hp : p.2 ∈ A.domain i) :=
    ((isReadAt_toPair g ho hA hB (P := P) hp).cylinder (fun _ : Unit => u) p.1).isSmoothAt_iff ()
  refine MetricBundle.isSmooth_iff.trans ⟨fun hu i p hp => ?_, fun hu q => ?_⟩
  · exact ((h hp.2).1 (hu _)).contDiffWithinAt
  · obtain ⟨i, x, hx, hq⟩ := A.exists_chart q.2
    have h1 := (h (p := (q.1, x)) hx).2
      ((hu i).contDiffAt ((isOpen_univ.prod (A.isOpen_domain i)).mem_nhds ⟨mem_univ _, hx⟩))
    have h2 : Prod.map id (fun x => (A.chart i x : Bifold A)) (q.1, x) = q := Prod.ext rfl hq
    exact h2 ▸ h1

variable (P) in
/-- A smooth section with compact support as a path of pairs. -/
private def testPath (φ : testSubmodule P) (t : ℝ) : pairForms P := ⟨φ.1 t, φ.2.1 t⟩

/-- The section over the cylinder of a smooth section with compact support. -/
private theorem isSmooth_testPath (φ : testSubmodule P) :
    (quaternionBundle g ho hA hB).imaginaryPairs.cylinder.IsSmooth
      fun q : ℝ × Bifold A => toPair g hA (testPath P φ q.1).1 q.2 :=
  (isSmooth_toPair_iff g ho hA hB).2 φ.2.2.1

omit [CompactSpace M] [T2Space M] in
private theorem normSq_zero_weight (m : ℕ) (i : A.Index) (C : Set (Coord 3)) (u : ℝ → FramePair A) :
    normSq 0 m i C u = ∑ l ∈ Finset.range (m + 1), ∫⁻ p in univ ×ˢ C,
      ‖iteratedFDeriv ℝ l (valueAt u i) p‖ₑ ^ 2 ∂(volume : Measure ℝ).prod volume := by
  simp only [normSq, zero_mul, Real.exp_zero, one_smul]
  rfl

variable [MeasurableSpace M] [BorelSpace M]

/-- The norms in a chart are bounded by those over the cylinder. -/
theorem exists_normSq_le (m : ℕ) {i : A.Index} {C : Set (Coord 3)} (hC : IsCompact C)
    (hCi : C ⊆ A.domain i) : ∃ K : ℝ≥0, ∀ φ : testSubmodule P, normSq 0 m i C φ.1 ≤
      K * ∫⁻ q, (quaternionBundle g ho hA hB).imaginaryPairs.cylinder.orderSize m
        (fun q => toPair g hA (φ.1 q.1) q.2) q ^ 2 ∂(metricFrame g ho hA).cylinder.volume := by
  simp only [normSq_zero_weight]
  exact (quaternionBundle g ho hA hB).imaginaryPairs.exists_lintegral_slices_le hC
    (fun z hz => isReadAt_toPair g ho hA hB (hCi hz)) (testPath P) (isSmooth_testPath g ho hA hB) m

/-- The norms over the cylinder are bounded by those in finitely many charts. -/
theorem exists_lintegral_le {s : Finset A.Index} {C : A.Index → Set (Coord 3)}
    (hC : ∀ i, IsCompact (C i) ∧ C i ⊆ A.domain i) (h : ∀ p, ∃ i ∈ s, ∃ x ∈ C i, A.chart i x = p)
    (m : ℕ) : ∃ (C' : A.Index → Set (Coord 3)) (K : ℝ≥0),
      (∀ i, IsCompact (C' i) ∧ C' i ⊆ A.domain i) ∧ ∀ φ : testSubmodule P,
        ∫⁻ q, (quaternionBundle g ho hA hB).imaginaryPairs.cylinder.orderSize m
          (fun q => toPair g hA (φ.1 q.1) q.2) q ^ 2 ∂(metricFrame g ho hA).cylinder.volume ≤
            K * ∑ i ∈ s, normSq 0 m i (C' i) φ.1 := by
  choose C' hC' hc K hK using fun i => (quaternionBundle g ho hA
    hB).imaginaryPairs.exists_lintegral_cylinder_le (μ := volume) (A.isOpen_domain i) (hC i).1
      (hC i).2 (fun z hz => isReadAt_toPair g ho hA hB hz) (testPath P)
        (isSmooth_testPath g ho hA hB) m
  refine ⟨C', ∑ i ∈ s, K i, fun i => ⟨hc i, hC' i⟩, fun φ => ?_⟩
  have h' : (univ : Set (ℝ × Bifold A)) ⊆ ⋃ i : s, univ ×ˢ (A.chart i '' C i) := fun q _ => by
    obtain ⟨i, hi, x, hx, hq⟩ := h q.2
    exact mem_iUnion.2 ⟨⟨i, hi⟩, mem_univ _, x, hx, hq⟩
  rw [← setLIntegral_univ, ← Finset.sum_coe_sort s fun i => normSq 0 m i (C' i) φ.1, Finset.mul_sum]
  refine (lintegral_mono_set h').trans ((lintegral_iUnion_le _ _).trans ?_)
  rw [tsum_fintype]
  refine Finset.sum_le_sum fun i _ => (hK i φ).trans ?_
  rw [normSq_zero_weight]
  exact mul_le_mul' (mod_cast Finset.single_le_sum (f := K) (fun _ _ => zero_le) i.2) le_rfl

/-- Smooth sections with compact support as sections over the cylinder of class `L²_1`. -/
private theorem exists_linearMap_isJet :
    ∃ J : testSubmodule P →ₗ[ℝ] (quaternionBundle g ho hA hB).imaginaryPairs.cylinder.jets,
      DenseRange J ∧ ∀ φ : testSubmodule P,
        (quaternionBundle g ho hA hB).imaginaryPairs.cylinder.IsJet (J φ).1
          fun q => toPair g hA (φ.1 q.1) q.2 := by
  set F := (quaternionBundle g ho hA hB).imaginaryPairs
  have hc (φ : testSubmodule P) :
      HasCompactSupport fun q : ℝ × Bifold A => toPair g hA (φ.1 q.1) q.2 := by
    obtain ⟨R, hR⟩ := φ.2.2.2
    refine .intro ((isCompact_Icc (a := -R) (b := R)).prod isCompact_univ) fun q hq => ?_
    have h : R < |q.1| := not_le.1 fun h => hq ⟨abs_le.1 h, mem_univ _⟩
    exact (congrArg (fun u => toPair g hA u q.2) (hR _ h)).trans
      (congrArg (fun v : SmoothSection F => v q.2) (map_zero (pairEquiv g ho hA hB)))
  choose J hJ using fun φ => (isSmooth_testPath g ho hA hB φ).exists_isJet (hc φ)
  refine ⟨{ toFun := J, map_add' := fun φ ψ => ?_, map_smul' := fun c φ => ?_ }, fun K => ?_, hJ⟩
  · have h : (fun q : ℝ × Bifold A => toPair g hA ((φ + ψ).1 q.1) q.2) =
        fun q => toPair g hA (φ.1 q.1) q.2 + toPair g hA (ψ.1 q.1) q.2 := funext fun q =>
      congrArg (fun v : SmoothSection F => v q.2)
        (map_add (pairEquiv g ho hA hB) (testPath P φ q.1) (testPath P ψ q.1))
    exact Subtype.ext ((hJ (φ + ψ)).eq
      ((congrArg (F.cylinder.IsJet (J φ + J ψ).1) h).mpr ((hJ φ).add (hJ ψ))))
  · have h : (fun q : ℝ × Bifold A => toPair g hA ((c • φ).1 q.1) q.2) =
        fun q => c • toPair g hA (φ.1 q.1) q.2 := funext fun q =>
      congrArg (fun v : SmoothSection F => v q.2)
        (map_smul (pairEquiv g ho hA hB) c (testPath P φ q.1))
    exact Subtype.ext ((hJ (c • φ)).eq
      ((congrArg (F.cylinder.IsJet (c • J φ).1) h).mpr ((hJ φ).smul c)))
  · refine MetricBundle.jets_induction (P := fun K => K ∈ closure (range J)) isClosed_closure
      (fun K w hw hK => ?_) K
    obtain ⟨R, hR⟩ := (hw.isCompact.image continuous_fst).isBounded.exists_norm_le
    let u (t : ℝ) : pairForms P := (pairEquiv g ho hA hB).symm (hK.isSmooth.path t)
    have h : (fun q : ℝ × Bifold A => toPair g hA (u q.1).1 q.2) = w := funext fun q =>
      congrArg (fun v : SmoothSection F => v q.2)
        ((pairEquiv g ho hA hB).apply_symm_apply (hK.isSmooth.path q.1))
    have hu (t : ℝ) (ht : R < |t|) : u t = 0 := by
      have h' : hK.isSmooth.path t = 0 := DFunLike.ext _ _ fun x => by_contra fun hx =>
        (hR t ⟨(t, x), subset_tsupport _ hx, rfl⟩).not_gt ht
      exact (congrArg (pairEquiv g ho hA hB).symm h').trans (map_zero _)
    let φ : testSubmodule P := ⟨fun t => (u t).1, fun t => (u t).2,
      (isSmooth_toPair_iff g ho hA hB).1 ((congrArg F.cylinder.IsSmooth h).mpr hK.isSmooth), R,
        fun t ht => congrArg Subtype.val (hu t ht)⟩
    exact subset_closure ⟨φ, Subtype.ext ((hJ φ).eq ((congrArg (F.cylinder.IsJet K.1) h).mpr hK))⟩

/-- The norms in a chart are bounded by those of the section of class `L²_1`. -/
private theorem exists_normSq_le_enorm {i : A.Index} {C : Set (Coord 3)} (hC : IsCompact C)
    (hCi : C ⊆ A.domain i) : ∃ K : ℝ≥0, ∀ (φ : testSubmodule P)
      (J : (quaternionBundle g ho hA hB).imaginaryPairs.cylinder.jets),
        (quaternionBundle g ho hA hB).imaginaryPairs.cylinder.IsJet J.1
          (fun q => toPair g hA (φ.1 q.1) q.2) → normSq 0 1 i C φ.1 ≤ K * ‖J‖ₑ ^ 2 ∧
            normSq 0 0 i C φ.1 ≤ K *
              ‖(quaternionBundle g ho hA hB).imaginaryPairs.cylinder.jetValue J‖ₑ ^ 2 := by
  obtain ⟨K, hK⟩ := exists_normSq_le g ho hA hB (P := P) 1 hC hCi
  obtain ⟨K', hK'⟩ := exists_normSq_le g ho hA hB (P := P) 0 hC hCi
  refine ⟨K * 2 + K', fun φ J h => ⟨((hK φ).trans (mul_le_mul' le_rfl h.lintegral_le)).trans ?_,
    (hK' φ).trans (mul_le_mul' (by push_cast; exact le_add_self) h.enorm_jetValue_sq.ge)⟩⟩
  rw [← mul_assoc]
  exact mul_le_mul' (by push_cast; exact le_self_add) le_rfl

/-- The norms of the section of class `L²_1` are bounded by those in finitely many charts. -/
private theorem exists_enorm_le_sum : ∃ (s : Finset A.Index) (C : A.Index → Set (Coord 3))
    (K : ℝ≥0), (∀ i ∈ s, IsCompact (C i) ∧ C i ⊆ A.domain i) ∧ ∀ (φ : testSubmodule P)
      (J : (quaternionBundle g ho hA hB).imaginaryPairs.cylinder.jets),
        (quaternionBundle g ho hA hB).imaginaryPairs.cylinder.IsJet J.1
          (fun q => toPair g hA (φ.1 q.1) q.2) →
            ‖J‖ₑ ^ 2 ≤ K * ∑ i ∈ s, normSq 0 1 i (C i) φ.1 ∧
              ‖(quaternionBundle g ho hA hB).imaginaryPairs.cylinder.jetValue J‖ₑ ^ 2 ≤
                K * ∑ i ∈ s, normSq 0 0 i (C i) φ.1 := by
  refine (exists_compactParts A).elim fun s h => h.elim fun C h =>
    (exists_lintegral_le g ho hA hB (P := P) h.1 h.2 1).elim fun D h1 => h1.elim fun K h1 =>
    (exists_lintegral_le g ho hA hB (P := P) h.1 h.2 0).elim fun D' h2 => h2.elim fun K' h2 =>
      ⟨s, fun i => D i ∪ D' i, K + K', fun i _ => ⟨(h1.1 i).1.union (h2.1 i).1,
        union_subset (h1.1 i).2 (h2.1 i).2⟩, fun φ J h => ⟨?_, ?_⟩⟩
  · exact (h.enorm_sq_le.trans (h1.2 φ)).trans (mul_le_mul' (by push_cast; exact le_self_add)
      (Finset.sum_le_sum fun i _ => normSq_mono_set subset_union_left _))
  · exact (h.enorm_jetValue_sq.trans_le (h2.2 φ)).trans (mul_le_mul'
      (by push_cast; exact le_add_self)
        (Finset.sum_le_sum fun i _ => normSq_mono_set subset_union_right _))

/-- **The norms in the charts** of smooth sections with compact support are those over the
cylinder. -/
theorem exists_testJet :
    ∃ J : testSubmodule P →ₗ[ℝ] (quaternionBundle g ho hA hB).imaginaryPairs.cylinder.jets,
      DenseRange J ∧ (∀ φ : testSubmodule P,
        (quaternionBundle g ho hA hB).imaginaryPairs.cylinder.IsJet (J φ).1
          fun q => toPair g hA (φ.1 q.1) q.2) ∧
      (∀ i C, IsCompact C → C ⊆ A.domain i → ∃ K : ℝ≥0, ∀ φ : testSubmodule P,
        normSq 0 1 i C φ.1 ≤ K * ‖J φ‖ₑ ^ 2 ∧ normSq 0 0 i C φ.1 ≤ K *
          ‖(quaternionBundle g ho hA hB).imaginaryPairs.cylinder.jetValue (J φ)‖ₑ ^ 2) ∧
      ∃ (s : Finset A.Index) (C : A.Index → Set (Coord 3)) (K : ℝ≥0),
        (∀ i ∈ s, IsCompact (C i) ∧ C i ⊆ A.domain i) ∧ ∀ φ : testSubmodule P,
          ‖J φ‖ₑ ^ 2 ≤ K * ∑ i ∈ s, normSq 0 1 i (C i) φ.1 ∧
          ‖(quaternionBundle g ho hA hB).imaginaryPairs.cylinder.jetValue (J φ)‖ₑ ^ 2 ≤
            K * ∑ i ∈ s, normSq 0 0 i (C i) φ.1 := by
  refine (exists_linearMap_isJet g ho hA hB (P := P)).imp fun J h => ⟨h.1, h.2,
    fun i C hC hCi => (exists_normSq_le_enorm g ho hA hB hC hCi).imp fun K hK φ =>
      hK φ _ (h.2 φ), ?_⟩
  exact (exists_enorm_le_sum g ho hA hB).imp fun s hs => hs.imp fun C hC => hC.imp
    fun K hK => ⟨hK.1, fun φ => hK.2 φ _ (h.2 φ)⟩

end FurtherProofs.Orbifold.Official
