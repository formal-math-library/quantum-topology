/-
Finitely many linear coordinates on a smooth vector bundle over a manifold.
-/
import Canon.Lemmas.Manifold.DenseComplImage
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Geometry.Manifold.VectorBundle.Basic

/-!
# Linear coordinates on a vector bundle

A smooth vector bundle of rank `r` on a σ-compact `n`-manifold has a smooth map to a finite
dimensional vector space that is linear and injective on every fibre.  Near a compact set finitely
many cut-off trivialisations give one; a generic projection brings the dimension down to `n + r`,
and three colours of annuli of an exhaustion put the pieces together.

## Main results

* `FurtherTheory.exists_fibrewiseInjective`: the coordinates.
-/

open Set Bundle Module
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherTheory

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

variable (n) in
/-- A family of linear maps on the fibres that is smooth as a map on the total space. -/
def IsSmoothFibreMap (Φ : ∀ x, V x →ₗ[ℝ] W) : Prop :=
  ContMDiff ((𝓡 n).prod 𝓘(ℝ, F)) 𝓘(ℝ, W) ∞ fun p : TotalSpace F V => Φ p.proj p.2

omit [VectorBundle ℝ F V] in
/-- A linear map after a smooth family is a smooth family. -/
theorem IsSmoothFibreMap.linear_comp {W' : Type*} [NormedAddCommGroup W'] [NormedSpace ℝ W']
    {Φ : ∀ x, V x →ₗ[ℝ] W} (h : IsSmoothFibreMap (F := F) n Φ) (L : W →L[ℝ] W') :
    IsSmoothFibreMap (F := F) n fun x => L.toLinearMap ∘ₗ Φ x :=
  L.contMDiff.comp h

variable [ContMDiffVectorBundle ∞ F V (𝓡 n)]

/-- A trivialisation cut off inside its domain. -/
theorem isSmoothFibreMap_cutoff (e : Trivialization F (π F V)) [MemTrivializationAtlas e]
    {θ : M → ℝ} (hθ : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ θ) (hs : tsupport θ ⊆ e.baseSet) :
    IsSmoothFibreMap (F := F) n fun x => θ x • e.linearMapAt ℝ x := by
  intro p
  by_cases hp : p.proj ∈ e.baseSet
  · have h := ((Trivialization.contMDiffOn (IB := 𝓡 n) (n := ∞) e).contMDiffAt
      (e.open_source.mem_nhds (e.mem_source.2 hp))).snd
    refine (((hθ.comp (contMDiff_proj V)).contMDiffAt (x := p)).smul h).congr_of_eventuallyEq ?_
    filter_upwards [((FiberBundle.continuous_proj F V).tendsto p).eventually
      (e.open_baseSet.mem_nhds hp)] with q hq
    simp [Trivialization.coe_linearMapAt_of_mem _ hq]
  · refine (contMDiffAt_const (c := (0 : F))).congr_of_eventuallyEq ?_
    filter_upwards [((FiberBundle.continuous_proj F V).tendsto p).eventually
      ((isClosed_tsupport θ).isOpen_compl.mem_nhds fun h => hp (hs h))] with q hq
    simp [image_eq_zero_of_notMem_tsupport hq]

variable [FiniteDimensional ℝ F] [IsManifold (𝓡 n) ∞ M] [T2Space M]

/-- Over a compact set finitely many cut-off trivialisations are injective on the fibres. -/
theorem exists_injective_on_compact {K : Set M} (hK : IsCompact K) :
    ∃ (N : ℕ) (Φ : ∀ x, V x →ₗ[ℝ] Fin N → ℝ),
      IsSmoothFibreMap (F := F) n Φ ∧ ∀ x ∈ K, Function.Injective (Φ x) := by
  classical
  have hb : ∀ x : M, ∃ f : SmoothBumpFunction (𝓡 n) x,
      tsupport f ⊆ (trivializationAt F V x).baseSet := fun x => by
    obtain ⟨f, -, hf⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡 n) x).mem_iff.1
      ((trivializationAt F V x).open_baseSet.mem_nhds (mem_baseSet_trivializationAt F V x))
    exact ⟨f, hf⟩
  choose f hf using hb
  obtain ⟨t, -, ht⟩ := hK.elim_nhds_subcover (fun x => Function.support (f x))
    fun x _ => (f x).support_mem_nhds
  set b := Module.finBasis ℝ F
  let L : F →L[ℝ] Fin (finrank ℝ F) → ℝ := b.equivFun.toContinuousLinearEquiv.toContinuousLinearMap
  let Ψ : ∀ x, V x →ₗ[ℝ] (t × Fin (finrank ℝ F)) → ℝ := fun x => LinearMap.pi fun ja =>
    (LinearMap.proj ja.2 ∘ₗ L.toLinearMap) ∘ₗ
      (f ja.1.1 x • (trivializationAt F V ja.1.1).linearMapAt ℝ x)
  let e := Fintype.equivFin (t × Fin (finrank ℝ F))
  refine ⟨_, fun x => (LinearEquiv.funCongrLeft ℝ ℝ e.symm).toLinearMap ∘ₗ Ψ x, ?_, fun x hx => ?_⟩
  · refine contMDiff_pi_space.2 fun i => ?_
    exact (((ContinuousLinearMap.proj (R := ℝ) (e.symm i).2).comp L).contMDiff.comp
      (isSmoothFibreMap_cutoff (trivializationAt F V (e.symm i).1.1) (f (e.symm i).1.1).contMDiff
        (hf _)))
  · obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.1 (ht hx)
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have hv' : Ψ x v = 0 := (LinearEquiv.funCongrLeft ℝ ℝ e.symm).map_eq_zero_iff.1 hv
    have hxe : x ∈ (trivializationAt F V j).baseSet := hf j (subset_tsupport _ hxj)
    have h0 : (trivializationAt F V j).linearMapAt ℝ x v = 0 := by
      refine b.equivFun.injective (funext fun a => ?_)
      have := congrFun hv' (⟨j, hj⟩, a)
      simpa [Ψ, L, Function.mem_support.1 hxj] using this
    rw [← Trivialization.symm_linearMapAt (R := ℝ) (trivializationAt F V j) hxe v, h0]
    exact map_zero ((trivializationAt F V j).symmₗ ℝ x) ▸
      (Trivialization.symmₗ_apply (R := ℝ) _ hxe 0).symm

variable [SigmaCompactSpace M]

variable (n F V) in
omit [IsManifold (𝓡 n) ∞ M] [T2Space M] [ContMDiffVectorBundle ∞ F V (𝓡 n)]
  [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [VectorBundle ℝ F V] in
include n in
/-- The total space is second countable. -/
theorem secondCountableTopology_totalSpace : SecondCountableTopology (TotalSpace F V) := by
  have : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin n)) M
  have : ProperSpace F := FiniteDimensional.proper ℝ F
  obtain ⟨s, hs, hU⟩ := TopologicalSpace.countable_cover_nhds
    (f := fun x : M => (trivializationAt F V x).baseSet) fun x =>
      (trivializationAt F V x).open_baseSet.mem_nhds (mem_baseSet_trivializationAt F V x)
  have : Countable s := hs.to_subtype
  have : ∀ i : s, SecondCountableTopology (π F V ⁻¹' (trivializationAt F V i.1).baseSet) := fun i =>
    ((trivializationAt F V i.1).preimageHomeomorph subset_rfl).isInducing.secondCountableTopology
  refine TopologicalSpace.secondCountableTopology_of_countable_cover
    (fun i : s =>
      (trivializationAt F V i.1).open_baseSet.preimage (FiberBundle.continuous_proj F V))
    (eq_univ_of_forall fun p => ?_)
  have := hU.symm ▸ mem_univ p.proj
  obtain ⟨j, hj, hjp⟩ := mem_iUnion₂.1 this
  exact mem_iUnion.2 ⟨⟨j, hj⟩, hjp⟩

/-- A space embeds linearly in a coordinate space of at least its dimension. -/
theorem exists_injective_pi {P : Type*} [AddCommGroup P] [Module ℝ P] [FiniteDimensional ℝ P]
    {N : ℕ} (h : finrank ℝ P ≤ N) : ∃ J : P →ₗ[ℝ] Fin N → ℝ, Function.Injective J := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  refine ⟨LinearMap.pi (fun i : Fin (finrank ℝ P + k) => Fin.addCases
    (fun a => LinearMap.proj a) (fun _ => 0) i) ∘ₗ (Module.finBasis ℝ P).equivFun.toLinearMap,
    (injective_iff_map_eq_zero _).2 fun v hv => (Module.finBasis ℝ P).equivFun.injective ?_⟩
  rw [map_zero]
  funext a
  simpa using congrFun hv (Fin.castAdd k a)

omit [T2Space M] in
/-- A generic projection keeps coordinates injective on the fibres down to dimension `n + r`. -/
theorem exists_injective_of_injective {S : Set M} {N : ℕ} {Φ : ∀ x, V x →ₗ[ℝ] Fin N → ℝ}
    (hΦ : IsSmoothFibreMap (F := F) n Φ) (hinj : ∀ x ∈ S, Function.Injective (Φ x)) :
    ∃ Φ' : ∀ x, V x →ₗ[ℝ] Fin (n + finrank ℝ F) → ℝ,
      IsSmoothFibreMap (F := F) n Φ' ∧ ∀ x ∈ S, Function.Injective (Φ' x) := by
  induction N with
  | zero =>
    refine ⟨fun x => 0, contMDiff_const, fun x hx v w _ => hinj x hx (funext fun i => i.elim0)⟩
  | succ N ih =>
    rcases Nat.lt_or_ge (n + finrank ℝ F) (N + 1) with hN | hN
    · have := secondCountableTopology_totalSpace n F V
      have : IsManifold ((𝓡 n).prod 𝓘(ℝ, F)) 1 (TotalSpace F V) := IsManifold.of_le (n := ∞)
        (mod_cast le_top)
      obtain ⟨c, hc, -⟩ := (Manifold.dense_compl_image_of_contMDiffOn (I := (𝓡 n).prod 𝓘(ℝ, F))
        isOpen_univ (hΦ.contMDiffOn.of_le (mod_cast le_top))
        (by simpa using hN)).inter_open_nonempty univ isOpen_univ univ_nonempty |>
          fun ⟨c, _, hc⟩ => (⟨c, hc, trivial⟩ : ∃ c, c ∈ _ ∧ True)
      rcases S.eq_empty_or_nonempty with rfl | ⟨y, -⟩
      · exact ⟨fun x => 0, contMDiff_const, fun x hx => hx.elim⟩
      have hc0 : c ≠ 0 := fun h => hc ⟨⟨y, 0⟩, trivial, by simp [h]⟩
      let P := (Fin (N + 1) → ℝ) ⧸ (ℝ ∙ c)
      have hP : finrank ℝ P ≤ N := by
        show finrank ℝ ((Fin (N + 1) → ℝ) ⧸ (ℝ ∙ c)) ≤ N
        have h1 := Submodule.finrank_quotient_add_finrank (ℝ ∙ c)
        rw [finrank_span_singleton hc0, Module.finrank_fin_fun] at h1
        omega
      obtain ⟨J, hJ⟩ : ∃ J : P →ₗ[ℝ] Fin N → ℝ, Function.Injective J := exists_injective_pi hP
      let L : (Fin (N + 1) → ℝ) →L[ℝ] Fin N → ℝ :=
        LinearMap.toContinuousLinearMap (J ∘ₗ (ℝ ∙ c).mkQ)
      refine ih (hΦ.linear_comp L) fun x hx => (injective_iff_map_eq_zero _).2 fun v hv => ?_
      have hq : Φ x v ∈ ℝ ∙ c := (Submodule.Quotient.mk_eq_zero _).1
        (hJ (hv.trans (map_zero J).symm))
      obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 hq
      rcases eq_or_ne a 0 with rfl | ha0
      · exact hinj x hx (by simpa using ha.symm)
      · refine absurd ⟨⟨x, a⁻¹ • v⟩, trivial, ?_⟩ hc
        simp [map_smul, ← ha, smul_smul, inv_mul_cancel₀ ha0]
    · obtain ⟨J, hJ⟩ : ∃ J : (Fin (N + 1) → ℝ) →ₗ[ℝ] Fin (n + finrank ℝ F) → ℝ,
          Function.Injective J :=
        exists_injective_pi (by simpa using hN)
      exact ⟨fun x => J ∘ₗ Φ x, hΦ.linear_comp (LinearMap.toContinuousLinearMap J),
        fun x hx => hJ.comp (hinj x hx)⟩

variable (n F V) in
/-- **Linear coordinates.**  A smooth vector bundle on a σ-compact manifold has a smooth map to a
finite dimensional space that is linear and injective on every fibre. -/
theorem exists_fibrewiseInjective :
    ∃ (N : ℕ) (Φ : ∀ x, V x →ₗ[ℝ] Fin N → ℝ),
      IsSmoothFibreMap (F := F) n Φ ∧ ∀ x, Function.Injective (Φ x) := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) M
  let K : CompactExhaustion M := (CompactExhaustion.choice M).shiftr.shiftr
  have hW : ∀ i, ∃ (η : M → ℝ) (Φ : ∀ x, V x →ₗ[ℝ] Fin (n + finrank ℝ F) → ℝ),
      ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ η ∧ IsSmoothFibreMap (F := F) n Φ ∧
      Function.support η ⊆ interior (K (i + 3)) \ K i ∧
      ∀ x ∈ K (i + 2) \ interior (K (i + 1)), η x = 1 ∧ Function.Injective (Φ x) := by
    intro i
    have hA : IsCompact (K (i + 2) \ interior (K (i + 1))) :=
      IsCompact.diff (K.isCompact _) isOpen_interior
    obtain ⟨N, Φ, hΦ, hinj⟩ := exists_injective_on_compact (n := n) (F := F) (V := V) hA
    obtain ⟨Φ', hΦ', hinj'⟩ := exists_injective_of_injective hΦ hinj
    obtain ⟨η, hη0, hη1, -⟩ := exists_contMDiffMap_zero_one_of_isClosed (n := (⊤ : ℕ∞)) (𝓡 n)
      (isOpen_interior.sdiff (K.isCompact i).isClosed).isClosed_compl hA.isClosed
      (disjoint_compl_left_iff_subset.2 (show K (i + 2) \ interior (K (i + 1)) ⊆
          interior (K (i + 3)) \ K i from fun x hx =>
        ⟨K.subset_interior_succ _ hx.1, fun h => hx.2 (K.subset_interior_succ _ h)⟩))
    exact ⟨η, Φ', η.contMDiff, hΦ', fun x hx => by_contra fun h => hx (hη0 h),
      fun x hx => ⟨hη1 hx, hinj' x hx⟩⟩
  choose η Φ hη hΦ hsupp hA using hW
  have hlf : LocallyFinite fun i => Function.support (η i) := fun x => by
    obtain ⟨m, hm⟩ := K.exists_mem_nhds x
    refine ⟨K m, hm, (Set.finite_Iio m).subset fun i hi => ?_⟩
    obtain ⟨y, hy, hym⟩ := hi
    exact Set.mem_Iio.2 (not_le.1 fun h => (hsupp i hy).2 (K.subset h hym))
  have hfin : ∀ x, (Function.support fun i => η i x).Finite := fun x => hlf.point_finite x
  classical
  let Ψ : ∀ x, V x →ₗ[ℝ] (Fin 3 × Fin (n + finrank ℝ F)) → ℝ := fun x =>
    LinearMap.pi fun ca => ∑ i ∈ (hfin x).toFinset.filter (fun i => i % 3 = (ca.1 : ℕ)),
      η i x • (LinearMap.proj ca.2 ∘ₗ Φ i x)
  have hΨ : ∀ x v c a, Ψ x v (c, a) =
      ∑ᶠ i : ℕ, if i % 3 = (c : ℕ) then η i x * Φ i x v a else 0 := fun x v c a => by
    rw [finsum_eq_sum_of_support_subset _ (s := (hfin x).toFinset)]
    · simp only [Ψ, Finset.sum_filter, LinearMap.pi_apply, LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs <;> simp
    · intro i hi
      simp only [Set.Finite.coe_toFinset, Function.mem_support] at hi ⊢
      exact fun h => hi (by simp [h])
  let e := Fintype.equivFin (Fin 3 × Fin (n + finrank ℝ F))
  refine ⟨_, fun x => (LinearEquiv.funCongrLeft ℝ ℝ e.symm).toLinearMap ∘ₗ Ψ x, ?_, fun x => ?_⟩
  · refine contMDiff_pi_space.2 fun j => ?_
    have : (fun p : TotalSpace F V => Ψ p.proj p.2 ((e.symm j).1, (e.symm j).2)) = fun p =>
        ∑ᶠ i : ℕ, if i % 3 = ((e.symm j).1 : ℕ) then η i p.proj * Φ i p.proj p.2 (e.symm j).2
          else 0 := funext fun p => hΨ _ _ _ _
    refine (this ▸ contMDiff_finsum (fun i => ?_) ?_ :
      ContMDiff ((𝓡 n).prod 𝓘(ℝ, F)) 𝓘(ℝ, ℝ) ∞ fun p : TotalSpace F V =>
        Ψ p.proj p.2 ((e.symm j).1, (e.symm j).2))
    · split_ifs
      · exact ((hη i).comp (contMDiff_proj V)).mul (contMDiff_pi_space.1 (hΦ i) _)
      · exact contMDiff_const
    · refine (hlf.preimage_continuous (FiberBundle.continuous_proj F V)).subset fun i p hp => ?_
      simp only [Function.mem_support] at hp
      exact fun h => hp (by simp [h])
  · refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have hv' : Ψ x v = 0 := (LinearEquiv.funCongrLeft ℝ ℝ e.symm).map_eq_zero_iff.1 hv
    set k := K.find x
    have hk : x ∈ K k := K.mem_find x
    have hempty : ∀ i < 2, x ∉ K i := fun i hi => by
      interval_cases i
      · exact notMem_empty x
      · exact notMem_empty x
    have hk2 : 2 ≤ k := not_lt.1 fun h => hempty k h hk
    obtain ⟨i, hi⟩ : ∃ i, k = i + 2 := ⟨k - 2, by omega⟩
    have hx : x ∈ K (i + 2) \ interior (K (i + 1)) := ⟨hi ▸ hk, fun h =>
      absurd (K.mem_iff_find_le.1 (interior_subset h)) (by omega)⟩
    refine (hA i x hx).2 (funext fun a => ?_) |>.trans rfl
    have := congrFun hv' (⟨i % 3, Nat.mod_lt _ (by norm_num)⟩, a)
    rw [hΨ, finsum_eq_single _ i] at this
    · simpa [(hA i x hx).1] using this
    · intro j hj
      split_ifs with hji
      · have : η j x = 0 := by_contra fun h => by
          have hm := hsupp j h
          rcases lt_or_gt_of_ne hj with hlt | hlt
          · exact hx.2 (interior_mono (K.subset (by simp only at hji; omega)) hm.1)
          · exact hm.2 (K.subset (by simp only at hji; omega) hx.1)
        rw [this, zero_mul]
      · rfl

end FurtherTheory
