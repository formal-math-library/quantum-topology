/-
Functions that are smooth up to the signs of a path transport, and their zeros.
-/
import Canon.Lemmas.Covering.TransportPotential
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.DualSurface.GenericZeros
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Twisted functions

Let `ρ` be a path transport with values in the signs.  Near each point it has a potential, a
function to the signs.  A function on the manifold is twisted by `ρ` if its products with the local
potentials are smooth: it is a section of the real line bundle of `ρ`.  Where it is regular, its
zeros are a surface dual to `ρ`.

## Main definitions

* `InstantonKnot.IsTwisted ρ f`: the function `f` is twisted by `ρ`.
* `InstantonKnot.IsRegularAlong ρ f κ z`: the zero `z` of `f ∘ κ` is regular.

## Main results

* `InstantonKnot.exists_isPotentialOn_nhds`: local potentials.
* `InstantonKnot.exists_isTwisted`: a twisted function all of whose zeros are regular, on the
  manifold and along countably many lines.
-/

open Filter MeasureTheory Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- Two potentials differ by a constant sign near a common point. -/
theorem exists_eventually_eq_const_mul {X : Type*} [TopologicalSpace X]
    [LocallyPathConnectedSpace X] {ρ : PathTransport X ℤˣ} {P P' : Set X} {u u' : X → ℤˣ}
    (hP : IsOpen P) (hP' : IsOpen P') (h : ρ.IsPotentialOn P u) (h' : ρ.IsPotentialOn P' u') {x : X}
    (hx : x ∈ P) (hx' : x ∈ P') : ∃ c : ℤˣ, ∀ᶠ y in 𝓝 x, u' y = c * u y := by
  have h0 : x ∈ P ∩ P' := ⟨hx, hx'⟩
  have hsub : pathComponentIn (P ∩ P') x ⊆ P ∩ P' := pathComponentIn_subset
  obtain ⟨c, hc⟩ := (h.mono (hsub.trans inter_subset_left)).exists_const_mul
    (h'.mono (hsub.trans inter_subset_right)) (isPathConnected_pathComponentIn h0)
  exact ⟨c, mem_of_superset
    (((hP.inter hP').pathComponentIn x).mem_nhds (mem_pathComponentIn_self h0)) hc⟩

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {ρ : PathTransport Y ℤˣ} {f : Y → ℝ}

/-- Near each point of a manifold a path transport has a potential. -/
theorem exists_isPotentialOn_nhds (ρ : PathTransport Y ℤˣ) (x : Y) :
    ∃ (P : Set Y) (u : Y → ℤˣ), IsOpen P ∧ x ∈ P ∧ ρ.IsPotentialOn P u := by
  set e := chartAt (EuclideanSpace ℝ (Fin 3)) x
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 e.open_target (e x) (mem_chart_target _ x)
  have : ContractibleSpace (Metric.ball (e x) r) := Metric.contractibleSpace_ball hr
  have : ContractibleSpace (e.symm '' Metric.ball (e x) r) :=
    (e.symm.homeomorphOfImageSubsetSource hb rfl).symm.contractibleSpace
  obtain ⟨u, hu⟩ := ρ.exists_isPotentialOn (e.symm '' Metric.ball (e x) r)
  exact ⟨_, u, e.symm.isOpen_image_of_subset_source Metric.isOpen_ball hb,
    ⟨e x, Metric.mem_ball_self hr, e.left_inv (mem_chart_source _ x)⟩, hu⟩

/-- The function `f` is smooth up to the signs of the transport `ρ`: its product with each local
potential is smooth. -/
def IsTwisted (ρ : PathTransport Y ℤˣ) (f : Y → ℝ) : Prop :=
  ∀ ⦃P : Set Y⦄ ⦃u : Y → ℤˣ⦄, IsOpen P → ρ.IsPotentialOn P u →
    ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ (fun y => ((u y : ℤ) : ℝ) * f y) P

/-- One potential near each point is enough. -/
theorem IsTwisted.of_forall_exists (h : ∀ x, ∃ (P : Set Y) (u : Y → ℤˣ), IsOpen P ∧ x ∈ P ∧
    ρ.IsPotentialOn P u ∧ ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ (fun y => ((u y : ℤ) : ℝ) * f y) x) :
    IsTwisted ρ f := by
  have : LocallyPathConnectedSpace Y :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) Y
  intro P' u' hP' hu' x hx'
  obtain ⟨P, u, hP, hx, hu, hf⟩ := h x
  obtain ⟨c, hc⟩ := exists_eventually_eq_const_mul hP hP' hu hu' hx hx'
  refine ((contMDiffAt_const (c := ((c : ℤ) : ℝ))).mul hf).congr_of_eventuallyEq ?_
    |>.contMDiffWithinAt
  filter_upwards [hc] with y hy
  simp [hy, mul_assoc]

/-- A smooth function that vanishes near the complement of an open set, times a potential on this
set, is twisted. -/
theorem isTwisted_mul_potential {O : Set Y} {s : Y → ℤˣ} (hO : IsOpen O)
    (hs : ρ.IsPotentialOn O s) {χ : Y → ℝ} (hχ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ χ)
    (h0 : ∀ᶠ y in 𝓝ˢ Oᶜ, χ y = 0) : IsTwisted ρ fun y => χ y * ((s y : ℤ) : ℝ) := by
  refine IsTwisted.of_forall_exists fun x => ?_
  by_cases hx : x ∈ O
  · refine ⟨O, s, hO, hx, hs, (hχ x).congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)⟩
    have : ((s y : ℤ) : ℝ) * ((s y : ℤ) : ℝ) = 1 := by
      rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]
      simp
    linear_combination χ y * this
  · obtain ⟨P, u, hP, hxP, hu⟩ := exists_isPotentialOn_nhds ρ x
    refine ⟨P, u, hP, hxP, hu, (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_⟩
    filter_upwards [eventually_nhdsSet_iff_forall.1 h0 x hx] with y hy
    simp [hy]

/-- A combination of twisted functions is twisted. -/
theorem IsTwisted.add_sum {ι : Type*} [Fintype ι] (hf : IsTwisted ρ f) {ψ : ι → Y → ℝ}
    (hψ : ∀ i, IsTwisted ρ (ψ i)) (a : ι → ℝ) : IsTwisted ρ fun y => f y + ∑ i, a i * ψ i y := by
  intro P u hP hu
  refine ((hf hP hu).add (contMDiffOn_finsetSum (t := Finset.univ) fun i _ =>
    (contMDiffOn_const (c := a i)).mul (hψ i hP hu))).congr fun y _ => ?_
  simp only [mul_add, Finset.mul_sum]
  exact congrArg _ (Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _)

/-- A zero `z` of the twisted function `f` along the map `κ` is regular: in a local potential the
differential does not vanish there. -/
def IsRegularAlong {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (ρ : PathTransport Y ℤˣ)
    (f : Y → ℝ) (κ : F → Y) (z : F) : Prop :=
  f (κ z) = 0 → ∀ ⦃P : Set Y⦄ ⦃u : Y → ℤˣ⦄, IsOpen P → ρ.IsPotentialOn P u → κ z ∈ P →
    fderiv ℝ (fun x => ((u (κ x) : ℤ) : ℝ) * f (κ x)) z ≠ 0

/-- One potential is enough. -/
theorem IsRegularAlong.of_exists {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {κ : F → Y}
    {z : F} (hκ : ContinuousAt κ z) {P : Set Y} {u : Y → ℤˣ} (hP : IsOpen P)
    (hu : ρ.IsPotentialOn P u) (hz : κ z ∈ P)
    (h : f (κ z) = 0 → fderiv ℝ (fun x => ((u (κ x) : ℤ) : ℝ) * f (κ x)) z ≠ 0) :
    IsRegularAlong ρ f κ z := by
  have : LocallyPathConnectedSpace Y :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) Y
  intro h0 P' u' hP' hu' hz' hd
  obtain ⟨c, hc⟩ := exists_eventually_eq_const_mul hP' hP hu' hu hz' hz
  refine h h0 ?_
  have e : (fun x => ((u (κ x) : ℤ) : ℝ) * f (κ x)) =ᶠ[𝓝 z]
      ((c : ℤ) : ℝ) • fun x => ((u' (κ x) : ℤ) : ℝ) * f (κ x) := by
    filter_upwards [hκ.eventually hc] with x hx
    simp [hx, mul_assoc]
  rw [e.fderiv_eq, fderiv_const_smul_field, Pi.smul_apply, hd, smul_zero]

/-- **Almost all combinations are regular.**  If at each point one of the twisted functions `ψ i`
does not vanish, then for almost all coefficients the sum of a twisted function and their
combination has regular zeros along a given smooth map. -/
theorem ae_forall_isRegularAlong [IsManifold (𝓡 3) ∞ Y] {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] {W : Set F} (hW : IsOpen W) {κ : F → Y}
    (hκ : ContMDiffOn 𝓘(ℝ, F) (𝓡 3) ∞ κ W) (hf : IsTwisted ρ f) {ι : Type*} [Fintype ι]
    {ψ : ι → Y → ℝ} (hψ : ∀ i, IsTwisted ρ (ψ i)) (hne : ∀ y, ∃ i, ψ i y ≠ 0) :
    ∀ᵐ a : ι → ℝ, ∀ z ∈ W, IsRegularAlong ρ (fun y => f y + ∑ i, a i * ψ i y) κ z := by
  have key : ∀ z ∈ W, ∃ Q ∈ 𝓝 z, ∀ᵐ a : ι → ℝ, ∀ x ∈ Q,
      IsRegularAlong ρ (fun y => f y + ∑ i, a i * ψ i y) κ x := fun z hz => by
    obtain ⟨P, u, hP, hzP, hu⟩ := exists_isPotentialOn_nhds ρ (κ z)
    obtain ⟨i, hi⟩ := hne (κ z)
    have hV : IsOpen (W ∩ κ ⁻¹' P) := hκ.continuousOn.isOpen_inter_preimage hW hP
    have hs : ∀ {g : Y → ℝ}, IsTwisted ρ g →
        ContDiffOn ℝ ∞ (fun x => ((u (κ x) : ℤ) : ℝ) * g (κ x)) (W ∩ κ ⁻¹' P) := fun hg =>
      ((hg hP hu).comp (hκ.mono inter_subset_left) fun x hx => hx.2).contDiffOn
    have hu0 : ∀ y, ((u y : ℤ) : ℝ) ≠ 0 := fun y => by simp
    have hV' := (hs (hψ i)).continuousOn.isOpen_inter_preimage hV
      (isOpen_compl_singleton (x := (0 : ℝ)))
    obtain ⟨Q, hQ, hQV, hQc⟩ := local_compact_nhds
      (hV'.mem_nhds (x := z) ⟨⟨hz, hzP⟩, mul_ne_zero (hu0 _) hi⟩)
    refine ⟨Q, hQ, ?_⟩
    filter_upwards [ae_forall_fderiv_ne_zero hV hQc (fun x hx => (hQV hx).1) (hs hf)
      (fun i => hs (hψ i)) fun x hx => (hQV hx).2] with a ha x hx
    have e : ∀ x, ((u (κ x) : ℤ) : ℝ) * (f (κ x) + ∑ i, a i * ψ i (κ x)) =
        ((u (κ x) : ℤ) : ℝ) * f (κ x) + ∑ i, a i * (((u (κ x) : ℤ) : ℝ) * ψ i (κ x)) := fun x => by
      rw [mul_add, Finset.mul_sum]
      exact congrArg _ (Finset.sum_congr rfl fun i _ => by ring)
    refine IsRegularAlong.of_exists ((hκ.continuousOn).continuousAt
      (hW.mem_nhds (hQV hx).1.1)) hP hu (hQV hx).1.2 fun h0 => ?_
    simp only [e]
    exact ha x hx (by rw [← e, h0, mul_zero])
  choose! Q hQ hQa using key
  obtain ⟨t, htW, ht, hcov⟩ := TopologicalSpace.countable_cover_nhdsWithin
    fun z hz => mem_nhdsWithin_of_mem_nhds (hQ z hz)
  filter_upwards [(ae_ball_iff ht).2 fun z hz => hQa z (htW hz)] with a ha z hz
  obtain ⟨z', hz', hzQ⟩ := mem_iUnion₂.1 (hcov hz)
  exact ha z' hz' z hzQ

/-- A zero of a twisted function is regular if it is regular in a chart. -/
theorem mfderiv_ne_zero_of_isRegularAlong [IsManifold (𝓡 3) ∞ Y] (hf : IsTwisted ρ f) {x y : Y}
    (hy : y ∈ (chartAt (EuclideanSpace ℝ (Fin 3)) x).source)
    (h : IsRegularAlong ρ f (chartAt (EuclideanSpace ℝ (Fin 3)) x).symm
      (chartAt (EuclideanSpace ℝ (Fin 3)) x y)) (h0 : f y = 0) {P : Set Y} {u : Y → ℤˣ}
    (hP : IsOpen P) (hu : ρ.IsPotentialOn P u) (hyP : y ∈ P) :
    mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => ((u y : ℤ) : ℝ) * f y) y ≠ 0 := by
  set e := chartAt (EuclideanSpace ℝ (Fin 3)) x
  have hz : e.symm (e y) = y := e.left_inv hy
  intro hd
  refine h (by rw [hz, h0]) hP hu (hz.symm ▸ hyP) ?_
  have h1 : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun y => ((u y : ℤ) : ℝ) * f y) (e.symm (e y)) := by
    rw [hz]
    exact ((hf hP hu).contMDiffAt (hP.mem_nhds hyP)).mdifferentiableAt (by simp)
  have h2 : MDifferentiableAt (𝓡 3) (𝓡 3) e.symm (e y) :=
    ((contMDiffOn_chart_symm (I := 𝓡 3) (n := ∞) (x := x)).contMDiffAt
      (e.open_target.mem_nhds (e.map_source hy))).mdifferentiableAt (by simp)
  have h3 := mfderiv_comp (e y) h1 h2
  rw [mfderiv_eq_fderiv, hz, hd] at h3
  exact h3.trans (ContinuousLinearMap.zero_comp _)

/-- **Twisted functions with regular zeros.**  A path transport on a closed 3-manifold that has a
potential near a closed set has a twisted function that does not vanish there, all zeros of which
are regular, on the manifold and along given arcs. -/
theorem exists_isTwisted [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
    (ρ : PathTransport Y ℤˣ) {K O : Set Y} (hK : IsClosed K) (hO : IsOpen O) (hKO : K ⊆ O)
    {s : Y → ℤˣ} (hs : ρ.IsPotentialOn O s) {ι : Type*} [Countable ι] {c : ι → ℝ → Y}
    {W : ι → Set ℝ} (hW : ∀ j, IsOpen (W j)) (hc : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 3) ∞ (c j) (W j)) :
    ∃ f : Y → ℝ, IsTwisted ρ f ∧ (∀ y ∈ K, f y ≠ 0) ∧
      (∀ y, f y = 0 → ∀ ⦃P : Set Y⦄ ⦃u : Y → ℤˣ⦄, IsOpen P → ρ.IsPotentialOn P u → y ∈ P →
        mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => ((u y : ℤ) : ℝ) * f y) y ≠ 0) ∧
      ∀ j, ∀ t ∈ W j, IsRegularAlong ρ f (c j) t := by
  have habs : ∀ ε : ℤˣ, |((ε : ℤ) : ℝ)| = 1 := fun ε => by
    rcases Int.units_eq_one_or ε with rfl | rfl <;> simp
  obtain ⟨χ, hχ0, hχ1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (𝓡 3) (n := (⊤ : ℕ∞))
    hO.isClosed_compl hK (disjoint_compl_left_iff_subset.2 hKO)
  choose P u hP hxP hu using exists_isPotentialOn_nhds ρ
  choose χ' hχ'0 hχ'1 hχ' using fun x => exists_contMDiffMap_zero_one_nhds_of_isClosed (𝓡 3)
    (n := (⊤ : ℕ∞)) (hP x).isClosed_compl (isClosed_singleton (x := x))
    (disjoint_compl_left_iff_subset.2 (singleton_subset_iff.2 (hxP x)))
  obtain ⟨t, ht⟩ := isCompact_univ.elim_nhds_subcover (fun x => {y | χ' x y = 1})
    fun x _ => by
      have h := hχ'1 x
      rwa [nhdsSet_singleton] at h
  obtain ⟨t', ht'⟩ := isCompact_univ.elim_nhds_subcover
    (fun x : Y => (chartAt (EuclideanSpace ℝ (Fin 3)) x).source)
    fun x _ => (chartAt _ x).open_source.mem_nhds (mem_chart_source _ x)
  have hf := isTwisted_mul_potential hO hs χ.contMDiff hχ0
  have hψ : ∀ x : t, IsTwisted ρ fun y => χ' x y * ((u x y : ℤ) : ℝ) := fun x =>
    isTwisted_mul_potential (hP x) (hu x) (χ' x).contMDiff (hχ'0 x)
  have hne : ∀ y, ∃ x : t, χ' x y * ((u x y : ℤ) : ℝ) ≠ 0 := fun y => by
    obtain ⟨x, hx, hxy⟩ := mem_iUnion₂.1 (ht.2 (mem_univ y))
    refine ⟨⟨x, hx⟩, ?_⟩
    show χ' x y * ((u x y : ℤ) : ℝ) ≠ 0
    rw [show χ' x y = 1 from hxy]
    simp
  have hall := ((ae_ball_iff t'.countable_toSet).2 fun x _ => ae_forall_isRegularAlong
    (chartAt (EuclideanSpace ℝ (Fin 3)) x).open_target (contMDiffOn_chart_symm (I := 𝓡 3)) hf hψ
    hne).and (ae_all_iff.2 fun j => ae_forall_isRegularAlong (hW j) (hc j) hf hψ hne)
  obtain ⟨a, ⟨ha1, ha2⟩, ha⟩ := (Measure.dense_of_ae hall).exists_mem_open
    (Metric.isOpen_ball (x := (0 : t → ℝ)) (ε := 1 / (t.card + 1)))
    ⟨0, Metric.mem_ball_self (by positivity)⟩
  refine ⟨_, hf.add_sum hψ a, fun y hy h0 => ?_, fun y h0 P u hP hu hyP => ?_, fun j t ht => ?_⟩
  · have h1 : ∀ x ∈ (Finset.univ : Finset t), |a x * (χ' x y * ((u x y : ℤ) : ℝ))| ≤
        1 / (t.card + 1) := fun x _ => by
      have h2 : |a x| ≤ ‖a‖ := norm_le_pi_norm a x
      rw [abs_mul, abs_mul, habs, mul_one, abs_of_nonneg (hχ' x y).1]
      exact (mul_le_of_le_one_right (abs_nonneg _) (hχ' x y).2).trans
        (h2.trans (mem_ball_zero_iff.1 ha).le)
    have h3 := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_card_nsmul _ _ _ h1)
    have h4 : |χ y * ((s y : ℤ) : ℝ)| = 1 := by
      rw [hχ1.self_of_nhdsSet y hy, one_mul, habs]
    rw [eq_neg_of_add_eq_zero_left h0, abs_neg] at h4
    rw [h4, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, mul_one_div,
      le_div_iff₀ (by positivity)] at h3
    linarith
  · obtain ⟨x, hx, hxy⟩ := mem_iUnion₂.1 (ht'.2 (mem_univ y))
    exact mfderiv_ne_zero_of_isRegularAlong (hf.add_sum hψ a) hxy
      (ha1 x hx _ ((chartAt _ x).map_source hxy)) h0 hP hu hyP
  · exact ha2 j t ht

end FurtherProofs.InstantonKnot
