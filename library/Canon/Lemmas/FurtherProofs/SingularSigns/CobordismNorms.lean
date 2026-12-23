/-
The norms of the weighted spaces of a cobordism over its orbifold.
-/
import Canon.Lemmas.TopologicalTheories.Excision.SobolevEnds
import Canon.Lemmas.TopologicalTheories.Excision.WeightedSections
import Canon.Lemmas.FurtherProofs.Excision.CobordismEnds
import Canon.Lemmas.FurtherProofs.Orbifold.Official.FamilyNorms
import Canon.Lemmas.FurtherProofs.Orbifold.Official.FunctionCharts
import Canon.Lemmas.FurtherProofs.SingularSigns.CobordismTime

/-!
# The norms of the weighted spaces

The norms of the weighted Sobolev spaces of a cobordism with data of singular instanton homology are
taken over the charts and over half cylinders.  They are the norms over the orbifold with its ends,
after multiplication with the weight.

## Main definition

* `FarTopology.Excision.CobordismData.AreEnds`: the ends of the cobordism as ends of a bifold.

## Main results

* `FarTopology.Excision.CobordismData.areEnds_bifoldEnds`: two ends which are not empty.
* `FarTopology.Excision.CobordismData.AreEnds.tendsto_normSq_iff`: **the norms.**
-/

open scoped Manifold ContDiff Topology
open Set Filter MeasureTheory InstantonWeb
open FurtherProofs.Orbifold FurtherProofs.Orbifold.Official

noncomputable section

namespace FarTopology.Excision

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The norm of a section which is multiplied with the weight. -/
private theorem normSq_eq {Ω C : Set (Coord 4)} (hΩ : IsOpen Ω) {T : Set ℝ} (hT : IsOpen T)
    (hC : MeasurableSet C) (hCΩ : C ⊆ Ω) (hCT : ∀ z ∈ C, z 0 ∈ closure T) {η : ℝ} (k : ℕ)
    {u v : Coord 4 → G} (hu : ContDiffOn ℝ ∞ u Ω) (hv : ContDiffOn ℝ ∞ v Ω)
    (h : ∀ z ∈ Ω, z 0 ∈ T → v z = Real.exp (η * z 0) • u z) :
    normSq η k C u = ∑ j ∈ Finset.range (k + 1), ∫⁻ z in C, ‖iteratedFDeriv ℝ j v z‖ₑ ^ 2 := by
  have hc {w : Coord 4 → G} (hw : ContDiffOn ℝ ∞ w Ω) (j : ℕ) :
      ContinuousOn (iteratedFDeriv ℝ j w) Ω := (hw.continuousOn_iteratedFDerivWithin
    (mod_cast le_top) hΩ.uniqueDiffOn).congr (iteratedFDerivWithin_of_isOpen j hΩ).symm
  have hp : IsOpenMap fun z : Coord 4 => z 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).isOpenMap fun r => ⟨.single 0 r, by simp⟩
  have hp' : Continuous fun z : Coord 4 => z 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous
  refine Finset.sum_congr rfl fun j _ => setLIntegral_congr_fun hC fun z hz => ?_
  have h1 : EqOn (iteratedFDeriv ℝ j fun y => Real.exp (η * y 0) • u y) (iteratedFDeriv ℝ j v)
      (Ω ∩ (fun z => z 0) ⁻¹' closure T) := by
    refine EqOn.of_subset_closure (s := Ω ∩ (fun z => z 0) ⁻¹' T) (fun y hy => ?_)
      ((hc (contDiffOn_weight η hu) j).mono inter_subset_left) ((hc hv j).mono inter_subset_left)
      (inter_subset_inter_right _ (preimage_mono subset_closure)) ?_
    · have h2 : (fun y => Real.exp (η * y 0) • u y) =ᶠ[𝓝 y] v := by
        filter_upwards [(hΩ.inter (hT.preimage hp')).mem_nhds hy] with x hx
        exact (h x hx.1 hx.2).symm
      exact (h2.iteratedFDeriv ℝ j).eq_of_nhds
    · rw [hp.preimage_closure_eq_closure_preimage hp']
      exact hΩ.inter_closure
  rw [h1 ⟨hCΩ hz, hCT z hz⟩]

/-- The norm over a half cylinder. -/
private theorem normSq_halfCylinder {M W : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [TopologicalSpace W]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W] {S₄ : Set W} {A : BifoldAtlas 4 (𝓡 4) W S₄}
    {g : BifoldMetric A} {S : Set M} {A₃ : BifoldAtlas 3 (𝓡 3) M S} {g₃ : BifoldMetric A₃}
    {collar : ℝ × M → W} {T T' : Set ℝ} (e : CylindricalEnd g g₃ collar T') (hT : IsOpen T)
    (hT' : closure T ⊆ T') {i : A₃.Index} {C : Set (Coord 3)} (hC : IsCompact C)
    (hCi : C ⊆ A₃.domain i) {τ : W → ℝ} (hτ : ∀ t ∈ T, ∀ y, τ (collar (t, y)) = t) {η : ℝ} (k : ℕ)
    {u v : Coord 4 → G} (hu : ContDiffOn ℝ ∞ u (A.domain (e.index i)))
    (hv : ContDiffOn ℝ ∞ v (A.domain (e.index i)))
    (h : ∀ z ∈ A.domain (e.index i), v z = Real.exp (η * τ (A.chart (e.index i) z)) • u z) :
    normSq η k {z | z 0 ∈ closure T ∧ spacePart z ∈ C} u = ∑ j ∈ Finset.range (k + 1),
      ∫⁻ z in {z | z 0 ∈ closure T ∧ spacePart z ∈ C}, ‖iteratedFDeriv ℝ j v z‖ₑ ^ 2 := by
  refine normSq_eq (A.isOpen_domain _) hT (measurableSet_halfCylinder isClosed_closure hC)
    (halfCylinder_subset e hT' hCi) (fun z hz => hz.1) k hu hv fun z hz ht => (h z hz).trans ?_
  rw [e.domain_index] at hz
  have h1 := e.chart_index i _ hz.1 _ hz.2
  rw [timeCons_spacePart] at h1
  rw [h1, hτ _ ht]

/-- Products with smooth functions. -/
private theorem exists_normSq_mul_le {Ω C : Set (Coord 4)} (hΩ : IsOpen Ω) (hC : IsCompact C)
    (hCΩ : C ⊆ Ω) {w : Coord 4 → ℝ} (hw : ContDiffOn ℝ ∞ w Ω) (k : ℕ) : ∃ K : NNReal,
      ∀ u : Coord 4 → G, ContDiffOn ℝ ∞ u Ω →
        normSq 0 k C (fun z => w z • u z) ≤ K * normSq 0 k C u := by
  have h : ContDiffOn ℝ ∞ (fun z => w z • ContinuousLinearMap.id ℝ G) Ω := hw.smul contDiffOn_const
  obtain ⟨K, hK⟩ := exists_normSq_apply_le hΩ hCΩ hC.measurableSet 0 k h
    fun j _ => exists_bound_of_isCompact hΩ hCΩ hC h j
  exact ⟨K, fun u hu => hK u hu⟩

/-- Sizes which are bounded by multiples of small sizes. -/
private theorem tendsto_zero_of_le {κ : Type*} {l : Filter κ} {f g : κ → ENNReal} {K : NNReal}
    (h : ∀ n, f n ≤ K * g n) (hg : Tendsto g l (𝓝 0)) : Tendsto f l (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using ENNReal.Tendsto.const_mul hg (.inr ENNReal.coe_ne_top)) (fun _ => zero_le) h

namespace CobordismData

variable {X X' : TwistedLink} {φ : AddSubgroup (signClasses X.Y)}
  {φ' : AddSubgroup (signClasses X'.Y)} {W : Type} [TopologicalSpace W]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W] [T2Space W] [IsManifold (𝓡 4) ∞ W]
  {a : TwistedFloerData X φ} {b : TwistedFloerData X' φ'} {left : ℝ × X.Y → W}
  {right : ℝ × X'.Y → W} {S₄ w₄ : Set W} {φ₄ : AddSubgroup (signClasses W)}
  {E : CobordismData a b left right S₄ w₄ φ₄} {P : BifoldBundle E.atlas} {κ : Type*}
  {N : κ → BifoldSlice} {ε ρ : κ → ℝ} {D : BifoldEnds E.metric P N ε ρ}

/-- The ends `D` of the bifold are the ends of the cobordism which are not empty: they begin before
the time `2`, and what is true for the half cylinders over the charts of the one is true for those
of the other. -/
structure AreEnds (D : BifoldEnds E.metric P N ε ρ) : Prop where
  lt_two (e : κ) : ρ e < 2
  forall_iff {Q : E.atlas.Index → Set (Coord 4) → Prop} : (∀ i, Q i ∅) →
    (((∀ i, ∀ C ⊆ a.atlas.domain i, IsCompact C →
        Q (E.leftEnd.index i) {z | z 0 ≤ -2 ∧ spacePart z ∈ C}) ∧
      ∀ i, ∀ C ⊆ b.atlas.domain i, IsCompact C →
        Q (E.rightEnd.index i) {z | 2 ≤ z 0 ∧ spacePart z ∈ C}) ↔
      ∀ e i, ∀ C ⊆ (N e).atlas.domain i, IsCompact C →
        Q (D.index e i) {z | 2 ≤ ε e * z 0 ∧ spacePart z ∈ C})

/-- The two ends of a cobordism between manifolds which are not empty. -/
theorem areEnds_bifoldEnds [Nonempty X.Y] [Nonempty X'.Y]
    {α : MarkedConnection a.atlas univ X.curve} {β : MarkedConnection b.atlas univ X'.curve}
    {c : MarkedConnection E.atlas univ w₄} (hα : E.leftEnd.IsAsymptotic c α (Iic (-2)))
    (hβ : E.rightEnd.IsAsymptotic c β (Ici 2)) : AreEnds (E.bifoldEnds hα hβ) where
  lt_two _ := one_lt_two
  forall_iff {Q} _ := by
    rw [Sum.forall, Fin.forall_fin_one, Fin.forall_fin_one]
    have h1 (C : Set (Coord 3)) : {z : Coord 4 | 2 ≤ (-1 : ℝ) * z 0 ∧ spacePart z ∈ C} =
        {z | z 0 ≤ -2 ∧ spacePart z ∈ C} := Set.ext fun z => by simp [le_neg]
    simp only [Sum.elim_inl, Sum.elim_inr, one_mul, h1]
    rfl

variable [MeasurableSpace W] [BorelSpace W] [LindelofSpace W] [Finite κ]
  {S : ∀ e, SliceTerm (N e).quaternions} {δ : ℝ} {m : D.Model E.isOriented E.isConvex S δ}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {F : MetricBundle m.frame V} {ι : Type*} {s : ι → Bifold E.atlas → V}
  {f : E.atlas.Index → ι → Coord 4 → G}

/-- **The norms with the weight `η`** over the charts and the half cylinders are those over the
orbifold of the sections which are multiplied with the weight. -/
theorem AreEnds.tendsto_normSq_iff (hD : AreEnds D) (h : m.IsFamily F s f) (hδ : 0 ≤ δ)
    (hτ : IsSmoothFunction 𝓘(ℝ, Coord 4) (X := Bifold E.atlas) (time left right)) (η : ℝ) (k : ℕ)
    {τ : Type*} {l : Filter τ} {v : τ → ι} {ψ : τ → E.atlas.Index → Coord 4 → G}
    (hψ : ∀ n i, ContDiffOn ℝ ∞ (ψ n i) (E.atlas.domain i))
    (hv : ∀ n i, ∀ z ∈ E.atlas.domain i,
      f i (v n) z = Real.exp (η * time left right (E.atlas.chart i z)) • ψ n i z) :
    ((∀ i, ∀ C ⊆ E.atlas.domain i, IsCompact C →
        Tendsto (fun n => normSq 0 k C (ψ n i)) l (𝓝 0)) ∧
      (∀ i, ∀ C ⊆ a.atlas.domain i, IsCompact C → Tendsto (fun n =>
        normSq η k {z | z 0 ≤ -2 ∧ spacePart z ∈ C} (ψ n (E.leftEnd.index i))) l (𝓝 0)) ∧
      ∀ i, ∀ C ⊆ b.atlas.domain i, IsCompact C → Tendsto (fun n =>
        normSq η k {z | 2 ≤ z 0 ∧ spacePart z ∈ C} (ψ n (E.rightEnd.index i))) l (𝓝 0)) ↔
    Tendsto (fun n => ∫⁻ x, F.orderSize k (s (v n)) x ^ 2 ∂m.frame.volume) l (𝓝 0) := by
  have hw (r : ℝ) (i : E.atlas.Index) : ContDiffOn ℝ ∞
      (fun z => Real.exp (r * time left right (E.atlas.chart i z))) (E.atlas.domain i) :=
    (contDiffOn_const.mul (contDiffOn_comp_chart hτ i)).exp
  have hf (n : τ) (i : E.atlas.Index) : ContDiffOn ℝ ∞ (f i (v n)) (E.atlas.domain i) :=
    ((hw η i).smul (hψ n i)).congr (hv n i)
  rw [h.tendsto_iff hδ k hD.lt_two]
  have hA (i : E.atlas.Index) : IsOpen (E.atlas.domain i) := E.atlas.isOpen_domain i
  refine and_congr (forall_congr' fun i => forall₃_congr fun C hC hCc => ?_) ?_
  · obtain ⟨K, hK⟩ := exists_normSq_mul_le (G := G) (hA i) hCc hC (hw η i) k
    obtain ⟨K', hK'⟩ := exists_normSq_mul_le (G := G) (hA i) hCc hC (hw (-η) i) k
    have h1 (n : τ) : ∑ j ∈ Finset.range (k + 1),
        ∫⁻ z in C, ‖iteratedFDeriv ℝ j (f i (v n)) z‖ₑ ^ 2 =
          normSq 0 k C fun z => Real.exp (η * time left right (E.atlas.chart i z)) • ψ n i z :=
      (normSq_eq (hA i) isOpen_univ hCc.measurableSet hC (by simp) k ((hw η i).smul (hψ n i))
        (hf n i) fun z hz _ => by simp [hv n i z hz]).symm
    simp only [h1]
    refine ⟨tendsto_zero_of_le fun n => hK _ (hψ n i), tendsto_zero_of_le (K := K') fun n => ?_⟩
    refine (congrArg (normSq 0 k C) (funext fun z => ?_)).trans_le (hK' _ ((hw η i).smul (hψ n i)))
    rw [smul_smul, ← Real.exp_add]
    simp
  · refine Iff.trans (and_congr (forall_congr' fun i => forall₃_congr fun C hC hCc => ?_)
      (forall_congr' fun i => forall₃_congr fun C hC hCc => ?_)) (hD.forall_iff (Q := fun i K =>
        Tendsto (fun n => ∑ j ∈ Finset.range (k + 1),
          ∫⁻ z in K, ‖iteratedFDeriv ℝ j (f i (v n)) z‖ₑ ^ 2) l (𝓝 0))
            fun i => by simpa using tendsto_const_nhds)
    · have h1 (n : τ) := normSq_halfCylinder E.leftEnd (isOpen_Iio (a := -2))
        (closure_Iio (-2 : ℝ) ▸ fun t ht => (mem_Iic.1 ht).trans_lt (by norm_num)) hCc hC
          (fun t ht => time_left E.isEndPair.1 E.leftEnd.injOn (le_of_lt ht)) k (hψ n _) (hf n _)
            (hv n _)
      simp only [closure_Iio, mem_Iic] at h1
      simp only [h1]
    · have h1 (n : τ) := normSq_halfCylinder E.rightEnd (isOpen_Ioi (a := 2))
        (closure_Ioi (2 : ℝ) ▸ fun t ht => one_lt_two.trans_le (mem_Ici.1 ht)) hCc hC
          (fun t ht => time_right E.isEndPair.1 E.rightEnd.injOn (le_of_lt ht)) k (hψ n _) (hf n _)
            (hv n _)
      simp only [closure_Ioi, mem_Ici] at h1
      simp only [h1]

end CobordismData

end FarTopology.Excision
