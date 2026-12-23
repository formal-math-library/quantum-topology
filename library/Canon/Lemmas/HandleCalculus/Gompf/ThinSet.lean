/-
Sets covered by countably many smooth curves, and connected sets off them.
-/
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.MovePoints
import Canon.Lemmas.Manifold.SubmersiveLevelSet
import Canon.Lemmas.Skein.TwoCores.Generic

/-!
# Thin sets

A subset of a manifold is thin if it is covered by countably many smooth curves.  In a connected
open set of a manifold of dimension at least three, finitely many points are joined by a compact
connected thin set that meets a given thin set in these points at most: a diffeomorphism moves the
points into a coordinate ball, where the cone over them with a generic top will do.

## Main definitions

* `HandleCalculus.Gompf.IsThin`: thin sets.

## Main results

* `HandleCalculus.Gompf.exists_isPreconnected_thin`: the connected set.
-/

open Set Function Module Metric Topology
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.Gompf

/-- A surjective linear map `G'` from a space of dimension `n + dim F` onto `F` can be completed
by a linear map `π` to `ℝⁿ` to a linear isomorphism `v ↦ (π v, G' v)` onto `ℝⁿ × F`. -/
private theorem exists_continuousLinearEquiv_prod_of_surjective
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {n : ℕ}
    (hE : Module.finrank ℝ E = n + Module.finrank ℝ F)
    {G' : E →L[ℝ] F} (hG' : Function.Surjective G') :
    ∃ (π : E →L[ℝ] EuclideanSpace ℝ (Fin n)) (T : E ≃L[ℝ] EuclideanSpace ℝ (Fin n) × F),
      (T : E →L[ℝ] EuclideanSpace ℝ (Fin n) × F) = π.prod G' := by
  set K : Submodule ℝ E := LinearMap.ker (G' : E →ₗ[ℝ] F) with hK
  have hKn : Module.finrank ℝ K = n := by
    have h1 := LinearMap.finrank_range_add_finrank_ker (G' : E →ₗ[ℝ] F)
    rw [LinearMap.range_eq_top.2 hG', finrank_top, ← hK, hE] at h1
    exact Nat.add_left_cancel (h1.trans (Nat.add_comm _ _))
  let ψ : K ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    LinearEquiv.ofFinrankEq K (EuclideanSpace ℝ (Fin n)) (by rw [hKn, finrank_euclideanSpace_fin])
  obtain ⟨P, hP⟩ := LinearMap.exists_leftInverse_of_injective K.subtype K.ker_subtype
  let π₀ : E →ₗ[ℝ] EuclideanSpace ℝ (Fin n) := (ψ : K →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) ∘ₗ P
  let T₀ : E →ₗ[ℝ] EuclideanSpace ℝ (Fin n) × F := π₀.prod (G' : E →ₗ[ℝ] F)
  have hinj : Function.Injective T₀ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    have h1 : π₀ v = 0 := congrArg Prod.fst hv
    have h2 : G' v = 0 := congrArg Prod.snd hv
    have hvK : v ∈ K := h2
    have h3 : P v = ⟨v, hvK⟩ := by
      have := congrArg (fun f : K →ₗ[ℝ] K => f ⟨v, hvK⟩) hP
      exact this
    have h4 : ψ (P v) = 0 := h1
    rw [h3] at h4
    have h5 : (⟨v, hvK⟩ : K) = 0 := ψ.map_eq_zero_iff.1 h4
    exact congrArg Subtype.val h5
  have hfin : Module.finrank ℝ E = Module.finrank ℝ (EuclideanSpace ℝ (Fin n) × F) := by
    rw [hE, Module.finrank_prod, finrank_euclideanSpace_fin]
  let T : E ≃L[ℝ] EuclideanSpace ℝ (Fin n) × F :=
    (LinearMap.linearEquivOfInjective T₀ hinj hfin).toContinuousLinearEquiv
  refine ⟨LinearMap.toContinuousLinearMap π₀, T, ?_⟩
  ext v
  · rfl
  · rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]

variable (I) in
/-- A thin set is covered by countably many smooth curves. -/
def IsThin (S : Set M) : Prop :=
  ∃ C : Set (ℝ → M), C.Countable ∧ (∀ c ∈ C, ContMDiff 𝓘(ℝ, ℝ) I ∞ c) ∧ S ⊆ ⋃ c ∈ C, range c

namespace IsThin

variable {S T : Set M}

/-- A subset of a thin set is thin. -/
theorem mono (hT : IsThin I T) (h : S ⊆ T) : IsThin I S :=
  let ⟨C, hC, hCs, hT⟩ := hT
  ⟨C, hC, hCs, h.trans hT⟩

/-- A countable union of thin sets is thin. -/
theorem iUnion {ι : Sort*} [Countable ι] {S : ι → Set M} (h : ∀ i, IsThin I (S i)) :
    IsThin I (⋃ i, S i) := by
  choose C hC hCs hS using h
  refine ⟨⋃ i, C i, countable_iUnion hC, fun c hc => ?_, iUnion_subset fun i => (hS i).trans ?_⟩
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hc
    exact hCs i c hi
  · exact biUnion_subset_biUnion_left (subset_iUnion C i)

/-- The union of two thin sets is thin. -/
theorem union (hS : IsThin I S) (hT : IsThin I T) : IsThin I (S ∪ T) := by
  rw [union_eq_iUnion]
  exact iUnion fun b => by cases b <;> assumption

/-- The range of a smooth curve is thin. -/
theorem range {c : ℝ → M} (hc : ContMDiff 𝓘(ℝ, ℝ) I ∞ c) : IsThin I (range c) :=
  ⟨{c}, countable_singleton c, fun _ h => h ▸ hc, by simp⟩

/-- The image of a thin set under a smooth map is thin. -/
theorem image (hS : IsThin I S) {f : M → N} (hf : ContMDiff I J ∞ f) : IsThin J (f '' S) := by
  obtain ⟨C, hC, hCs, hS⟩ := hS
  refine ⟨(f ∘ ·) '' C, hC.image _, ?_, ?_⟩
  · rintro _ ⟨c, hc, rfl⟩
    exact hf.comp (hCs c hc)
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨c, hc, t, rfl⟩ := mem_iUnion₂.1 (hS hx)
    exact mem_iUnion₂.2 ⟨f ∘ c, ⟨c, hc, rfl⟩, t, rfl⟩

end IsThin

/-- **Fibres of dimension one are covered by smooth curves.**  Near a point where a map to a vector
space has surjective differential, with kernel of dimension one, its fibre is the range of a smooth
curve. -/
theorem exists_curve_of_surjective_mfderiv [FiniteDimensional ℝ E] [IsManifold I ∞ M]
    [FiniteDimensional ℝ E'] {n : M → E'} {p : M} (hp : I.IsInteriorPoint p)
    (hn : ∀ᶠ y in 𝓝 p, ContMDiffAt I 𝓘(ℝ, E') ∞ n y) (hs : Surjective (mfderiv I 𝓘(ℝ, E') n p))
    (hd : finrank ℝ E = 1 + finrank ℝ E') {U : Set M} (hU : U ∈ 𝓝 p) :
    ∃ c : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) I ∞ c ∧ c 0 = p ∧ (∀ t, c t ∈ U ∧ n (c t) = n p) ∧
      ∀ᶠ y in 𝓝 p, n y = n p → y ∈ range c := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have : CompleteSpace E' := FiniteDimensional.complete ℝ E'
  let D : E →L[ℝ] E' := mfderiv I 𝓘(ℝ, E') n p
  obtain ⟨π, T, hT⟩ := exists_continuousLinearEquiv_prod_of_surjective hd (G' := D) hs
  let P := EuclideanSpace ℝ (Fin 1)
  let F : M → E' × P := fun y => (n y, π (extChartAt I p y))
  have hF : ∀ᶠ y in 𝓝 p, ContMDiffAt I 𝓘(ℝ, E' × P) ∞ F y := by
    filter_upwards [hn, chart_source_mem_nhds H p] with y hy hy'
    exact hy.prodMk_space (π.contMDiff.contMDiffAt.comp y (contMDiffAt_extChartAt' hy'))
  have hFd : Bijective (mfderiv I 𝓘(ℝ, E' × P) F p) := by
    have h1 := π.hasMFDerivAt.comp p ((contMDiffAt_extChartAt (I := I) (n := ∞)
      (x := p)).mdifferentiableAt (by simp)).hasMFDerivAt
    have h2 := (hn.self_of_nhds.mdifferentiableAt (by simp)).hasMFDerivAt
    have h3 : HasMFDerivAt I 𝓘(ℝ, E' × P) F p
      (D.prod (π.comp (mfderiv I 𝓘(ℝ, E) (extChartAt I p) p))) :=
      ⟨h2.1.prodMk h1.1, h2.2.prodMk h1.2⟩
    rw [h3.mfderiv]
    have heq : ⇑(D.prod (π.comp (mfderiv I 𝓘(ℝ, E) (extChartAt I p) p))) =
        fun v : E => Prod.swap (T v) := funext fun v => by
      rw [show T v = π.prod D v from congrArg (fun L : E →L[ℝ] _ => L v) hT]
      refine Prod.ext rfl (congrArg π ?_)
      show mfderiv I 𝓘(ℝ, E) (extChartAt I p) p v = v
      rw [mfderiv_extChartAt_self]
      rfl
    exact heq ▸ Prod.swap_bijective.comp T.bijective
  obtain ⟨Φ, hpΦ, hΦ⟩ := Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (n := ∞) (by simp) hp
    hF hFd
  have hFp : F p ∈ Φ.target := hΦ hpΦ ▸ Φ.map_source hpΦ
  have hΦp : Φ.symm (F p) = p := by rw [hΦ hpΦ]; exact Φ.left_inv hpΦ
  obtain ⟨ε, hε, hball⟩ : ∃ ε > 0, ∀ u ∈ ball (F p).2 ε, (n p, u) ∈ Φ.target ∩ Φ.symm ⁻¹' U := by
    have h1 : Φ.target ∩ Φ.symm ⁻¹' U ∈ 𝓝 (F p) := by
      have h2 := Φ.contMDiffOn_invFun.continuousOn.continuousAt (Φ.open_target.mem_nhds hFp)
      exact Filter.inter_mem (Φ.open_target.mem_nhds hFp)
        (h2.preimage_mem_nhds (by rwa [show Φ.invFun (F p) = p from hΦp]))
    exact Metric.mem_nhds_iff.1 ((Continuous.prodMk_right (n p)).continuousAt.preimage_mem_nhds h1)
  let ρ : ℝ → P := fun t => OpenPartialHomeomorph.univBall (F p).2 ε (EuclideanSpace.single 0 t)
  have hρ : ∀ t, ρ t ∈ ball (F p).2 ε := fun t => by
    rw [← OpenPartialHomeomorph.univBall_target _ hε]
    exact OpenPartialHomeomorph.map_source _ (by simp)
  have hρs : ContDiff ℝ ∞ ρ := by
    refine OpenPartialHomeomorph.contDiff_univBall.comp (contDiff_euclidean.2 fun i => ?_)
    simp only [Subsingleton.elim i 0, PiLp.single_apply, if_true]
    fun_prop
  refine ⟨fun t => Φ.symm (n p, ρ t), ?_, ?_, fun t => ⟨(hball _ (hρ t)).2, ?_⟩, ?_⟩
  · exact Φ.contMDiffOn_invFun.comp_contMDiff (contDiff_const.prodMk hρs).contMDiff
      fun t => (hball _ (hρ t)).1
  · have h0 : ρ 0 = (F p).2 := by
      have h1 : EuclideanSpace.single (0 : Fin 1) (0 : ℝ) = 0 := by ext i; simp
      simp only [ρ, h1, OpenPartialHomeomorph.univBall_apply_zero]
    simp only [h0]
    exact hΦp
  · have h1 := (hball _ (hρ t)).1
    exact congrArg Prod.fst ((hΦ (Φ.map_target h1)).trans (Φ.right_inv h1))
  · have h1 : ContinuousAt (fun y => (F y).2) p :=
      continuousAt_snd.comp hF.self_of_nhds.continuousAt
    filter_upwards [Φ.open_source.mem_nhds hpΦ, h1.eventually_mem (ball_mem_nhds _ hε)]
      with y hy hyb hyn
    obtain ⟨v, hv⟩ : ∃ v, OpenPartialHomeomorph.univBall (F p).2 ε v = (F y).2 := by
      rw [← OpenPartialHomeomorph.univBall_target _ hε] at hyb
      exact ⟨_, (OpenPartialHomeomorph.univBall _ _).right_inv hyb⟩
    refine ⟨v 0, ?_⟩
    have h2 : EuclideanSpace.single (0 : Fin 1) (v 0) = v := by
      ext i
      simp [Subsingleton.elim i 0]
    show Φ.symm (n p, ρ (v 0)) = y
    rw [show ρ (v 0) = (F y).2 by simp only [ρ, h2, hv], ← hyn]
    exact (congrArg Φ.symm (hΦ hy)).trans (Φ.left_inv hy)

/-- **Joining points off a thin set.**  Finitely many points of a connected open set of a manifold
of dimension at least three lie in a compact connected thin subset which meets a given thin set in
these points at most. -/
theorem exists_isPreconnected_thin [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M]
    (hE : 2 < finrank ℝ E) {V B S : Set M} (hV : IsOpen V) (hVc : IsPreconnected V)
    (hVi : ∀ x ∈ V, I.IsInteriorPoint x) (hB : IsThin I B) (hS : S.Finite) (hSV : S ⊆ V) :
    ∃ X : Set M, IsCompact X ∧ IsPreconnected X ∧ IsThin I X ∧ S ⊆ X ∧ X ⊆ V ∧ X ∩ B ⊆ S := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨p, hpS⟩
  · exact ⟨∅, isCompact_empty, isPreconnected_empty, ⟨∅, by simp⟩, subset_rfl, empty_subset V,
      by simp⟩
  have : Finite S := hS
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨C, hC, hCs, hBC⟩ := hB
  -- a coordinate ball
  set e := extChartAt I p with he
  have h1 : e.target ∩ e.symm ⁻¹' V ∈ 𝓝 (e p) := by
    have h := extChartAt_target_mem_nhdsWithin (I := I) p
    rw [nhdsWithin_eq_nhds.2 (range_mem_nhds_isInteriorPoint (hVi p (hSV hpS)))] at h
    exact Filter.inter_mem h (extChartAt_preimage_mem_nhds (hV.mem_nhds (hSV hpS)))
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 h1
  -- the points are moved into it
  have hinf : Infinite (ball (e p) r) :=
    (infinite_of_mem_nhds (e p) (ball_mem_nhds _ hr)).to_subtype
  obtain ⟨a, ha⟩ : ∃ a : S → ball (e p) r, Injective a :=
    ⟨_, (Infinite.natEmbedding _).injective.comp
      (Fin.val_injective.comp (Finite.equivFin S).injective)⟩
  have hat : ∀ s, (a s : E) ∈ e.target := fun s => (hball (a s).2).1
  obtain ⟨ψ, hψ, hψV, -, -⟩ := Manifold.exists_diffeomorph_forall_apply_eq_of_isPreconnected
    (I := I) (show 1 < finrank ℝ E by omega) hV hVc hVi (x := fun s : S => (s : M))
    (y := fun s : S => e.symm (a s)) Subtype.val_injective
    (fun s t h => ha (Subtype.ext (e.symm.injOn (hat s) (hat t) h))) (fun s => hSV s.2)
    fun s => (hball (a s).2).2
  have hψV' : ∀ x, ψ x ∈ V → x ∈ V := fun x hx => by_contra fun h => h (hψV x h ▸ hx)
  -- a top from which they are seen past the thin set
  have hD : ∀ k : S × C, IsOpen ((univ : Set ℝ) ×ˢ ((ψ ∘ k.2.1) ⁻¹' e.source)) := fun k =>
    isOpen_univ.prod ((isOpen_extChartAt_source p).preimage
      (ψ.continuous.comp (hCs _ k.2.2).continuous))
  have hf : ∀ k : S × C, ContDiffOn ℝ 1
      (fun u : ℝ × ℝ => (a k.1 : E) + u.1 • (e (ψ (k.2.1 u.2)) - a k.1))
      (univ ×ˢ ((ψ ∘ k.2.1) ⁻¹' e.source)) := fun k => by
    have h2 : ContDiffOn ℝ 1 (fun t => e (ψ (k.2.1 t))) ((ψ ∘ k.2.1) ⁻¹' e.source) := by
      refine contMDiffOn_iff_contDiffOn.1 ((contMDiffOn_extChartAt.comp
        ((ψ.contMDiff.comp (hCs _ k.2.2)).of_le (by simp)).contMDiffOn fun t ht => ?_))
      rwa [← extChartAt_source I]
    exact contDiffOn_const.add (contDiff_fst.contDiffOn.smul
      ((h2.comp contDiff_snd.contDiffOn fun u hu => hu.2).sub contDiffOn_const))
  have : Countable C := hC
  obtain ⟨z, hzr, hz⟩ := (Skein.dense_compl_iUnion_image_of_contDiffOn hD hf
    (by simpa using hE)).inter_open_nonempty _ isOpen_ball ⟨e p, mem_ball_self hr⟩
  -- the cone
  let q (s : S) (t : ℝ) : E := a s + Real.sin t ^ 2 • (z - a s)
  have hq : ∀ s t, q s t ∈ ball (e p) r := fun s t => by
    have := (convex_ball (e p) r).lineMap_mem (a s).2 hzr
      ⟨sq_nonneg (Real.sin t), Real.sin_sq_le_one t⟩
    rwa [AffineMap.lineMap_apply_module', add_comm] at this
  have hqs : ∀ s, ContMDiff 𝓘(ℝ, ℝ) I ∞ fun t => ψ.symm (e.symm (q s t)) := fun s =>
    ψ.symm.contMDiff.comp ((contMDiffOn_extChartAt_symm p).comp_contMDiff
      (show ContDiff ℝ ∞ (q s) by fun_prop).contMDiff fun t => (hball (hq s t)).1)
  have h0 : ∀ s, ψ.symm (e.symm (q s 0)) = s := fun s => by
    rw [show q s 0 = a s by simp [q], ← hψ, Diffeomorph.symm_apply_apply]
  have hz1 : ∀ s, q s (Real.pi / 2) = z := fun s => by simp [q]
  have hc : ∀ s, Continuous fun t => ψ.symm (e.symm (q s t)) := fun s => (hqs s).continuous
  have hpi : 0 ≤ Real.pi / 2 := by positivity
  refine ⟨⋃ s, (fun t => ψ.symm (e.symm (q s t))) '' Icc 0 (Real.pi / 2),
    isCompact_iUnion fun s => isCompact_Icc.image (hc s), ?_,
    .iUnion fun s => (IsThin.range (hqs s)).mono (image_subset_range _ _),
    fun s hs => mem_iUnion.2 ⟨⟨s, hs⟩, 0, ⟨le_rfl, hpi⟩, h0 _⟩, iUnion_subset fun s => ?_, ?_⟩
  · refine isPreconnected_iUnion ⟨ψ.symm (e.symm z), mem_iInter.2 fun s =>
      ⟨Real.pi / 2, ⟨hpi, le_rfl⟩, ?_⟩⟩ fun s => isPreconnected_Icc.image _ (hc s).continuousOn
    simp only [hz1]
  · rintro _ ⟨t, -, rfl⟩
    refine hψV' _ ?_
    rw [Diffeomorph.apply_symm_apply]
    exact (hball (hq s t)).2
  · rintro x ⟨hx, hxB⟩
    obtain ⟨s, t, -, rfl⟩ := mem_iUnion.1 hx
    obtain ⟨c, hc, u, hu⟩ := mem_iUnion₂.1 (hBC hxB)
    have h3 : ψ (c u) = e.symm (q s t) := by
      rw [hu]
      exact Diffeomorph.apply_symm_apply _ _
    have h4 : e (ψ (c u)) = q s t := by rw [h3, e.right_inv (hball (hq s t)).1]
    rcases eq_or_ne (Real.sin t) 0 with h5 | h5
    · have : q s t = q s 0 := by simp [q, h5]
      simp only [this, h0]
      exact s.2
    · refine (hz (mem_iUnion.2 ⟨(s, ⟨c, hc⟩), ((Real.sin t ^ 2)⁻¹, u), ⟨mem_univ _, ?_⟩, ?_⟩)).elim
      · show ψ (c u) ∈ e.source
        rw [h3]
        exact e.map_target (hball (hq s t)).1
      · show (a s : E) + (Real.sin t ^ 2)⁻¹ • (e (ψ (c u)) - a s) = z
        rw [h4, add_sub_cancel_left, inv_smul_smul₀ (pow_ne_zero 2 h5), add_sub_cancel]

end HandleCalculus.Gompf
