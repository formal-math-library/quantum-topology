/-
The linearisation at two pairs of fields with the same pole.
-/
import Canon.Lemmas.Gauge.NahmPole.IteratedEdge.ExtensionChange
import Canon.Lemmas.FurtherNotions.NahmPole.GlobalGaugeCloseness
import Canon.FurtherTheorems.NahmPole.EllipticWeight

/-!
# The linearisation at fields with the same pole

The operator `y L` is affine in the fields.  So at two pairs of fields that differ by less than the
pole both operators differ by a term of order zero that is continuous up to the boundary and
vanishes there, and they have the same normal operators.

## Main result

* `KapustinWitten.scaledLinearization_comparison`: the comparison of both operators.
-/

open Set Filter FurtherTheorems.NahmPole FurtherNotions.NahmPole
open scoped Manifold ContDiff Bundle Topology

set_option maxSynthPendingDepth 3

noncomputable section

universe w

namespace KapustinWitten

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]

/-- **The linearisation is affine in the fields**: its difference at two pairs of fields is of order
zero. -/
theorem jetLinearization_eq_add (g : Matrix (Fin 4) (Fin 4) ℝ) (c : Fin 4 → ℝ)
    (A A₁ Φ Φ₁ : Fin 4 → 𝔸) (j : OneJet 𝔸 × OneJet 𝔸) :
    jetLinearization g c A Φ j = jetLinearization g c A₁ Φ₁ j +
      jetLinearization g 0 (A - A₁) (Φ - Φ₁) ((j.1.1, 0), (j.2.1, 0)) := by
  refine Prod.ext (funext₂ fun μ ν => ?_) (Prod.ext ?_ ?_)
  · simp only [jetLinearization, Prod.fst_add, Pi.add_apply, Pi.sub_apply, Pi.zero_apply]
    rw [add_add_add_comm, ← Pi.add_apply (f := starTwo g _ μ), ← Pi.add_apply (f := starTwo g _),
      ← starTwo_add]
    exact congrArg₂ (· + ·) (by simp only [sub_mul, mul_sub]; abel)
      (congrArg (fun s => starTwo g s μ ν) (funext₂ fun κ l => by
        simp only [Pi.add_apply, sub_mul, mul_sub]; abel))
  · simp only [jetLinearization, divergence, Prod.fst_add, Prod.snd_add, Pi.sub_apply,
      Pi.zero_apply, zero_smul, mul_sub, sub_mul, smul_sub, smul_add, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, Finset.sum_const_zero, zero_add]
    abel
  · simp only [jetLinearization, divergence, Prod.snd_add, Pi.sub_apply, Pi.zero_apply, zero_smul,
      mul_sub, sub_mul, smul_sub, smul_add, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_const_zero, zero_add]
    abel

variable {W : Type*} [TopologicalSpace W] {φ : OpenPartialHomeomorph W (EuclideanHalfSpace 4)}

/-- A term of order zero that vanishes at the boundary does not change the normal operator. -/
theorem isNormalOperator_iff_of_eq_add {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {L₀ L₁ : (Coord → V) → Coord → E}
    {c : Coord → V →L[ℝ] E} {z₀ : Coord} (hc : ContinuousOn c (domain φ))
    (hc₀ : ∀ z ∈ domain φ, z 3 = 0 → c z = 0)
    (h : ∀ u : Coord → V, ∀ z ∈ domain φ, 0 < z 3 → DifferentiableAt ℝ u z →
      L₀ u z = L₁ u z + c z (u z)) (a : Fin 4 → V →L[ℝ] E) (b : V →L[ℝ] E) :
    IsNormalOperator φ L₀ z₀ a b ↔ IsNormalOperator φ L₁ z₀ a b := by
  refine and_congr_right fun hz₀ => ?_
  have hlim : Tendsto c (𝓝[domain φ ∩ {z | 0 < z 3}] z₀) (𝓝 0) :=
    hc₀ z₀ hz₀.1 hz₀.2 ▸ ((hc z₀ hz₀.1).mono_left (nhdsWithin_mono _ inter_subset_left))
  constructor
  · rintro ⟨A, B, hA, hB, hL⟩
    refine ⟨A, fun z => B z - c z, hA, by simpa using hB.sub hlim, fun u z hz hy hu => ?_⟩
    rw [sub_apply, ← add_sub_assoc, ← hL u z hz hy hu, h u z hz hy hu, add_sub_cancel_right]
  · rintro ⟨A, B, hA, hB, hL⟩
    refine ⟨A, fun z => B z + c z, hA, by simpa using hB.add hlim, fun u z hz hy hu => ?_⟩
    rw [add_apply, ← add_assoc, ← hL u z hz hy hu, h u z hz hy hu]

variable [ChartedSpace (EuclideanHalfSpace 4) W] [IsManifold (𝓡∂ 4) ∞ W] [FiniteDimensional ℝ 𝔸]
  {G : Submonoid 𝔸} {P : Gauge.MatrixBundle.{w} (𝓡∂ 4) W G}

omit [FiniteDimensional ℝ 𝔸] in
/-- The difference of close fields, times `y`, tends to zero at the boundary. -/
theorem tendsto_smul_sub_of_isClose {F F₁ : Fields P} {ε : ℝ} (hε : 0 < ε) (h : IsClose ε F F₁)
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W) {i : P.ι} (hi : φ.source ⊆ P.baseSet i)
    {z : Coord} (hz : z ∈ domain φ) (hz0 : z 3 = 0) (μ : Fin 4) :
    Tendsto (fun w => w 3 • (F.connectionIn φ i w μ - F₁.connectionIn φ i w μ))
        (𝓝[domain φ ∩ {w | 0 < w 3}] z) (𝓝 0) ∧
      Tendsto (fun w => w 3 • (F.higgsIn φ i w μ - F₁.higgsIn φ i w μ))
        (𝓝[domain φ ∩ {w | 0 < w 3}] z) (𝓝 0) := by
  obtain ⟨U, hU, hUe⟩ := exists_isOpen_domain_eq φ
  obtain ⟨r, hr, hrU⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds (hUe ▸ hz).1)
  obtain ⟨C, hC⟩ := h φ hφ i hi (Metric.closedBall z r ∩ {w | 0 ≤ w 3})
    ((isCompact_closedBall z r).inter_right (isClosed_le continuous_const (continuous_apply 3)))
    fun w hw => hUe ▸ ⟨hrU hw.1, hw.2⟩
  have hy : Tendsto (fun w : Coord => C * w 3 ^ ε) (𝓝[domain φ ∩ {w | 0 < w 3}] z) (𝓝 0) := by
    have h3 := ((continuous_apply (3 : Fin 4)).tendsto z).mono_left
      (nhdsWithin_le_nhds (s := domain φ ∩ {w : Coord | 0 < w 3}))
    rw [hz0] at h3
    simpa [Real.zero_rpow hε.ne'] using (h3.rpow_const (.inr hε.le)).const_mul C
  have key : ∀ {f f₁ : Coord → 𝔸}, (∀ w ∈ Metric.closedBall z r ∩ {w | 0 ≤ w 3}, 0 < w 3 →
      ‖f₁ w - f w‖ ≤ C * w 3 ^ (ε - 1)) →
        Tendsto (fun w => w 3 • (f w - f₁ w)) (𝓝[domain φ ∩ {w | 0 < w 3}] z) (𝓝 0) := by
    intro f f₁ hf
    refine squeeze_zero_norm' ?_ hy
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Metric.closedBall_mem_nhds z hr)]
      with w ⟨_, (hw3 : 0 < w 3)⟩ hwr
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hw3, norm_sub_rev]
    refine (mul_le_mul_of_nonneg_left (hf w ⟨hwr, hw3.le⟩ hw3) hw3.le).trans_eq ?_
    rw [Real.rpow_sub_one hw3.ne']
    field_simp
  exact ⟨key fun w hw hw3 => (hC w hw hw3 μ).1, key fun w hw hw3 => (hC w hw hw3 μ).2⟩

/-- **Fields with the same pole.**  If `y (A - A₁)` and `y (Φ - Φ₁)` tend to zero at the boundary,
then the operators `y L` at both pairs of fields differ by a term of order zero that is continuous
up to the boundary and vanishes there. -/
theorem exists_scaledLinearization_eq_add {g : Bundle.ContMDiffRiemannianMetric (𝓡∂ 4) ∞
      (EuclideanSpace ℝ (Fin 4)) (fun x : W => TangentSpace (𝓡∂ 4) x)} {F F₁ : Fields P}
    (hlie : ∀ X ∈ Submodule.span ℝ (Gauge.lieAlgebra G),
      ∀ Y ∈ Submodule.span ℝ (Gauge.lieAlgebra G),
        X * Y - Y * X ∈ Submodule.span ℝ (Gauge.lieAlgebra G))
    {o : Manifold.Orientation (𝓡∂ 4) W} (hφ : IsOrientedChart o φ) {i : P.ι}
    (hi : φ.source ⊆ P.baseSet i)
    (h : ∀ z ∈ domain φ, z 3 = 0 → ∀ μ,
      Tendsto (fun w => w 3 • (F.connectionIn φ i w μ - F₁.connectionIn φ i w μ))
        (𝓝[domain φ ∩ {w | 0 < w 3}] z) (𝓝 0) ∧
      Tendsto (fun w => w 3 • (F.higgsIn φ i w μ - F₁.higgsIn φ i w μ))
        (𝓝[domain φ ∩ {w | 0 < w 3}] z) (𝓝 0)) :
    ∃ c : Coord → fieldValues G →L[ℝ] equationValues G, ContinuousOn c (domain φ) ∧
      (∀ z ∈ domain φ, z 3 = 0 → c z = 0) ∧
      ∀ u : Coord → fieldValues G, ∀ z ∈ domain φ, 0 < z 3 → scaledLinearization g F φ i u z =
        scaledLinearization g F₁ φ i u z + c z (u z) := by
  classical
  set V := Submodule.span ℝ (Gauge.lieAlgebra G)
  let A : Coord → Fin 4 → 𝔸 := fun z => z 3 • (F.connectionIn φ i z - F₁.connectionIn φ i z)
  let Φ : Coord → Fin 4 → 𝔸 := fun z => z 3 • (F.higgsIn φ i z - F₁.higgsIn φ i z)
  have hAV : ∀ z μ, A z μ ∈ V ∧ Φ z μ ∈ V := fun z μ =>
    ⟨V.smul_mem _ (sub_mem (connectionIn_higgsIn_mem F φ i z μ).1
      (connectionIn_higgsIn_mem F₁ φ i z μ).1), V.smul_mem _
      (sub_mem (connectionIn_higgsIn_mem F φ i z μ).2 (connectionIn_higgsIn_mem F₁ φ i z μ).2)⟩
  let c₀ : Coord → fieldValues G →ₗ[ℝ] Target 𝔸 := fun z =>
    { toFun := fun v => jetLinearization (gram g φ z) 0 (A z) (Φ z) ((v.1.1, 0), (v.1.2, 0))
      map_add' := fun v v' => by rw [← linearization_add]; simp
      map_smul' := fun r v => by rw [RingHom.id_apply, ← linearization_smul]; simp }
  let c : Coord → fieldValues G →L[ℝ] equationValues G := fun z =>
    LinearMap.toContinuousLinearMap ((c₀ z).codRestrict (equationValues G) fun v =>
      linearization_mem V hlie _ _ (fun μ => (hAV z μ).1) (fun μ => (hAV z μ).2) v.2
        fun _ _ => ⟨zero_mem _, zero_mem _⟩)
  have hcont : ∀ {f : Coord → 𝔸}, (∀ z ∈ domain φ, 0 < z 3 → ContinuousAt f z) →
      (∀ z ∈ domain φ, z 3 = 0 → Tendsto (fun w => w 3 • f w) (𝓝[domain φ ∩ {w | 0 < w 3}] z)
        (𝓝 0)) → ContinuousOn (fun z => z 3 • f z) (domain φ) := by
    intro f hf hf0 z hz
    rcases (nonneg_of_mem_domain hz).lt_or_eq with h3 | h3
    · exact ((continuous_apply 3).continuousAt.smul (hf z hz h3)).continuousWithinAt
    · have h1 : ContinuousWithinAt (fun z => z 3 • f z) (domain φ ∩ {w | 0 < w 3}) z := by
        simpa [ContinuousWithinAt, ← h3] using hf0 z hz h3.symm
      have h2 : ContinuousWithinAt (fun z => z 3 • f z) {w | w 3 = 0} z :=
        (continuousWithinAt_const (b := (0 : 𝔸))).congr
          (fun w hw => by simp [show w 3 = 0 from hw]) (by simp [← h3])
      exact (h1.union h2).mono fun w hw => (nonneg_of_mem_domain hw).lt_or_eq.imp
        (fun h => ⟨hw, h⟩) Eq.symm
  refine ⟨c, contDiffOn_zero.1 (contDiffOn_equationValues fun v => contDiffOn_jetLinearization
    ((contDiffOn_sqrt_det g hφ).of_le (by simp)) (fun μ ν => (contDiffOn_gram_inv g hφ μ ν).of_le
      (by simp)) (fun _ => contDiffOn_const) (fun μ => contDiffOn_zero.2 (hcont (fun z hz hy =>
        ((contDiffAt_connectionIn_higgsIn F hφ.1 hi hz hy μ).1.sub
          (contDiffAt_connectionIn_higgsIn F₁ hφ.1 hi hz hy μ).1).continuousAt)
          fun z hz hz0 => (h z hz hz0 μ).1))
      (fun μ => contDiffOn_zero.2 (hcont (fun z hz hy =>
        ((contDiffAt_connectionIn_higgsIn F hφ.1 hi hz hy μ).2.sub
          (contDiffAt_connectionIn_higgsIn F₁ hφ.1 hi hz hy μ).2).continuousAt)
          fun z hz hz0 => (h z hz hz0 μ).2)) _),
    fun z hz hz0 => ?_, fun u z hz hy => ?_⟩
  · refine ContinuousLinearMap.ext fun v => Subtype.ext ?_
    show jetLinearization (gram g φ z) 0 (A z) (Φ z) ((v.1.1, 0), (v.1.2, 0)) = 0
    simp [A, Φ, hz0, jetLinearization, starTwo, divergence]
    rfl
  · show _ = _ + jetLinearization (gram g φ z) 0 (A z) (Φ z)
      ((((u z : fieldValues G) : (Fin 4 → 𝔸) × (Fin 4 → 𝔸)).1, 0),
        (((u z : fieldValues G) : (Fin 4 → 𝔸) × (Fin 4 → 𝔸)).2, 0))
    rw [scaledLinearization, scaledLinearization, if_pos hy, if_pos hy, linearization,
      jetLinearization_eq_add _ _ _ (F₁.connectionIn φ i z) _ (F₁.higgsIn φ i z), smul_add,
      linearization]
    refine congrArg₂ (· + ·) rfl ?_
    have key := smul_linearization (gram g φ z) 0 (F.connectionIn φ i z - F₁.connectionIn φ i z)
      (F.higgsIn φ i z - F₁.higgsIn φ i z) (z 3) (u z : (Fin 4 → 𝔸) × (Fin 4 → 𝔸)) 0
    have h0 : ∀ ξ : Fin 4 → ℝ, linearisationSymbol (𝔸 := 𝔸) (gram g φ z) ξ 0 = 0 := fun ξ => by
      simpa using linearisationSymbol_smul (𝔸 := 𝔸) (gram g φ z) ξ (0 : ℝ) 0
    simp only [Pi.zero_apply, smul_zero, h0, Finset.sum_const_zero, zero_add] at key
    exact key

omit [FiniteDimensional ℝ 𝔸] in
/-- Operators with the same normal operators have the same indicial roots and elliptic weights. -/
theorem isIndicialRoot_and_isEllipticWeight_iff {o : Manifold.Orientation (𝓡∂ 4) W}
    {L₀ L₁ : OpenPartialHomeomorph W (EuclideanHalfSpace 4) → P.ι →
      (Coord → fieldValues G) → Coord → Target 𝔸}
    (h : ∀ φ, IsOrientedChart o φ → ∀ i : P.ι, φ.source ⊆ P.baseSet i → ∀ z₀ a b,
      IsNormalOperator φ (L₀ φ i) z₀ a b ↔ IsNormalOperator φ (L₁ φ i) z₀ a b) :
    (∀ x lam, IsIndicialRoot P o L₀ x lam ↔ IsIndicialRoot P o L₁ x lam) ∧
      ∀ lam, IsEllipticWeight P o L₀ lam ↔ IsEllipticWeight P o L₁ lam := by
  refine ⟨fun x lam => exists_congr fun φ => exists_congr fun i => exists_congr fun a =>
    exists_congr fun b => and_congr_right fun hφ => and_congr_left fun _ =>
      h φ hφ.1 i hφ.2.2 _ a b, fun lam => forall₂_congr fun x _ => forall_congr' fun φ =>
    forall₂_congr fun hφ _ => forall₂_congr fun i hi => exists_congr fun a => exists_congr fun b =>
      and_congr_left fun _ => h φ hφ i hi _ a b⟩

/-- **The comparison of `y L` at two pairs of fields with the same pole.**  If the fields `F` and
`F₁` differ by `O(y^(ε-1))`, then `y L` at `F` is that at `F₁` plus a term of order zero that is
continuous up to the boundary and vanishes there, and both operators have the same indicial roots
and elliptic weights. -/
theorem scaledLinearization_comparison {g : Bundle.ContMDiffRiemannianMetric (𝓡∂ 4) ∞
      (EuclideanSpace ℝ (Fin 4)) (fun x : W => TangentSpace (𝓡∂ 4) x)} {F F₁ : Fields P}
    (hlie : ∀ X ∈ Submodule.span ℝ (Gauge.lieAlgebra G),
      ∀ Y ∈ Submodule.span ℝ (Gauge.lieAlgebra G),
        X * Y - Y * X ∈ Submodule.span ℝ (Gauge.lieAlgebra G))
    {o : Manifold.Orientation (𝓡∂ 4) W} {ε : ℝ} (hε : 0 < ε) (h : IsClose ε F F₁) :
    (∀ φ, IsOrientedChart o φ → ∀ i : P.ι, φ.source ⊆ P.baseSet i →
      ∃ c : Coord → fieldValues G →L[ℝ] equationValues G, ContinuousOn c (domain φ) ∧
        (∀ z ∈ domain φ, z 3 = 0 → c z = 0) ∧
        ∀ u : Coord → fieldValues G, ∀ z ∈ domain φ, 0 < z 3 → scaledLinearization g F φ i u z =
          scaledLinearization g F₁ φ i u z + c z (u z)) ∧
    (∀ x lam, IsIndicialRoot P o (scaledLinearization g F) x lam ↔
      IsIndicialRoot P o (scaledLinearization g F₁) x lam) ∧
    ∀ lam, IsEllipticWeight P o (scaledLinearization g F) lam ↔
      IsEllipticWeight P o (scaledLinearization g F₁) lam := by
  have key := fun φ hφ i hi => exists_scaledLinearization_eq_add (g := g) (o := o) hlie
    (φ := φ) hφ (i := i) hi fun z hz hz0 μ => tendsto_smul_sub_of_isClose hε h hφ.1 hi hz hz0 μ
  refine ⟨key, isIndicialRoot_and_isEllipticWeight_iff fun φ hφ i hi z₀ a b => ?_⟩
  obtain ⟨c, hc, hc₀, hL⟩ := key φ hφ i hi
  exact isNormalOperator_iff_of_eq_add (c := fun z => (equationValues G).subtypeL.comp (c z))
    (continuousOn_const.clm_comp hc) (fun z hz hz0 => by rw [hc₀ z hz hz0]; simp)
    (fun u z hz hy _ => hL u z hz hy) a b

end KapustinWitten

end
