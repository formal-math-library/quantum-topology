import Canon.Bordism.Higher.Stable
import Canon.Lemmas.Bordism.Higher.SimplexTangent
import Canon.Lemmas.CobordismProgram.LongManifold.Projection
import Canon.Lemmas.Manifold.PolarLocalDiffeomorph
import Canon.Lemmas.TangleGeneral.SmoothGraph
import Canon.Published2.FramedFunction.Family

/-!
# Local parametrisations of bordisms

Every member of a family of bordisms has local parametrisations, and two of them differ by a smooth
change of coordinates.  A family embedded in `ℝ^r × ℝ^d` and in `ℝ^r' × ℝ^d` has corresponding
parametrisations.
-/

open CobordismProgram.LongManifold Filter HigherBord
open scoped ContDiff Manifold Topology

namespace Published2.FramedFunction

variable {r r' n d l : ℕ}

section Member

variable {M : Set (Total r d l)} {x : Total r d l}
  {c : EuclideanSpace ℝ (Fin n) → (Fin r → ℝ) × (Fin d → ℝ)}

/-- A parametrisation is smooth near `0`. -/
theorem IsParametrization.contDiffAt (h : IsParametrization M x c) :
    ∀ᶠ y in 𝓝 0, ContDiffAt ℝ ∞ c y :=
  h.1

/-- A parametrisation takes `0` to the point. -/
theorem IsParametrization.apply_zero (h : IsParametrization M x c) : c 0 = (x.1, x.2.1) :=
  h.2.1

/-- The differential of a parametrisation is injective. -/
theorem IsParametrization.injective (h : IsParametrization M x c) :
    Function.Injective (fderiv ℝ c 0) :=
  h.2.2.1

/-- Near `0` the values of a parametrisation lie in the member. -/
theorem IsParametrization.eventually_mem (h : IsParametrization M x c) :
    ∀ᶠ y in 𝓝 0, ((c y).1, (c y).2, x.2.2) ∈ M :=
  h.2.2.2

/-- The point of a parametrisation belongs to the family. -/
theorem IsParametrization.mem (h : IsParametrization M x c) : x ∈ M := by
  have h1 := h.eventually_mem.self_of_nhds
  rw [h.apply_zero] at h1
  exact h1

/-- A parametrisation of a member of a smaller family. -/
theorem IsParametrization.mono {N : Set (Total r d l)} (h : IsParametrization M x c) (hN : M ⊆ N) :
    IsParametrization N x c :=
  ⟨h.contDiffAt, h.apply_zero, h.injective, h.eventually_mem.mono fun _ hy => hN hy⟩

/-- The points of the member near `x`, in a parametrisation. -/
theorem IsParametrization.tendsto (h : IsParametrization M x c) :
    Tendsto (fun y => (((c y).1, (c y).2, x.2.2) : Total r d l)) (𝓝 0) (𝓝[M] x) := by
  have h1 : ContinuousAt (fun y => (((c y).1, (c y).2, x.2.2) : Total r d l)) 0 := by
    have := h.contDiffAt.self_of_nhds.continuousAt
    fun_prop
  rw [ContinuousAt, h.apply_zero] at h1
  exact tendsto_nhdsWithin_iff.2 ⟨h1, h.eventually_mem⟩

/-- A parametrisation of a member of an open part of the family. -/
theorem IsParametrization.inter {W : Set (Total r d l)} (h : IsParametrization M x c)
    (hW : W ∈ 𝓝 x) : IsParametrization (M ∩ W) x c :=
  ⟨h.contDiffAt, h.apply_zero, h.injective, h.eventually_mem.and
    (h.tendsto.mono_right nhdsWithin_le_nhds hW)⟩

/-- The differential of a parametrisation takes its values in the vertical tangent space. -/
theorem IsParametrization.fderiv_mem (h : IsParametrization M x c) (u : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ c 0 u ∈ verticalSpace M x := by
  have hd : HasDerivAt (fun t : ℝ => c (t • u)) (fderiv ℝ c 0 u) 0 := by
    have h1 := (h.contDiffAt.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
    rw [← zero_smul ℝ u] at h1
    simpa [Function.comp_def] using
      h1.comp_hasDerivAt (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).smul_const u)
  have hc : Tendsto (fun t : ℝ => t • u) (𝓝 0) (𝓝 0) :=
    Continuous.tendsto' (by fun_prop) _ _ (zero_smul ℝ u)
  refine mem_tangentSpace_of_hasDerivAt
    (γ := fun t : ℝ => ((c (t • u)).1, (c (t • u)).2, x.2.2.1)) ?_ ?_ ?_
  · have h1 : HasDerivAt (fun t : ℝ => (c (t • u)).1) (fderiv ℝ c 0 u).1 0 :=
      (ContinuousLinearMap.fst ℝ (Fin r → ℝ) (Fin d → ℝ)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hd
    have h2 : HasDerivAt (fun t : ℝ => (c (t • u)).2) (fderiv ℝ c 0 u).2 0 :=
      (ContinuousLinearMap.snd ℝ (Fin r → ℝ) (Fin d → ℝ)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hd
    exact h1.prodMk (h2.prodMk (hasDerivAt_const _ _))
  · simp [h.apply_zero, Total.toAmbient]
  · filter_upwards [hc h.eventually_mem] with t ht
    exact ⟨_, ht, rfl⟩

/-- The tangent vectors of a member are the values of the differential of a parametrisation. -/
theorem IsParametrization.exists_fderiv_eq (hM : IsSubmersed n M)
    (h : IsParametrization M x c) {v : (Fin r → ℝ) × (Fin d → ℝ)} (hv : v ∈ verticalSpace M x) :
    ∃ u, fderiv ℝ c 0 u = v := by
  have hr : LinearMap.range
      (fderiv ℝ c 0 : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] (Fin r → ℝ) × (Fin d → ℝ)) =
      verticalSpace M x := by
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · rintro _ ⟨u, rfl⟩
      exact h.fderiv_mem u
    · rw [finrank_verticalSpace hM h.mem, LinearMap.finrank_range_of_inj h.injective,
        finrank_euclideanSpace_fin]
  rw [← hr] at hv
  exact hv

/-- Near each of its points, a member of a family of bordisms is the graph of a smooth map, for some
linear coordinates. -/
theorem exists_graph (hM : IsSubmersed n M) (hx : x ∈ M) :
    ∃ (p : (Fin r → ℝ) × (Fin d → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n))
      (W : Set ((Fin r → ℝ) × (Fin d → ℝ))) (B : Set (EuclideanSpace ℝ (Fin n)))
      (g : EuclideanSpace ℝ (Fin n) → (Fin r → ℝ) × (Fin d → ℝ)),
      IsOpen W ∧ (x.1, x.2.1) ∈ W ∧ IsOpen B ∧ ContDiffOn ℝ ∞ g B ∧
        (∀ b ∈ B, ((g b).1, (g b).2, x.2.2) ∈ M ∧ p (g b) = b) ∧
          ∀ z ∈ W, (z.1, z.2, x.2.2) ∈ M → p z ∈ B ∧ g (p z) = z := by
  have hx' : x.toAmbient ∈ Total.toAmbient '' M := ⟨x, hx, rfl⟩
  obtain ⟨-, e, F, he, hF, -, -⟩ := hM x hx
  let V := verticalSpace M x
  have hV : Module.finrank ℝ V = n := finrank_verticalSpace hM hx
  let A : V ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    ContinuousLinearEquiv.ofFinrankEq (hV.trans finrank_euclideanSpace_fin.symm)
  obtain ⟨p, hp⟩ := (A.toLinearMap).exists_extend
  obtain ⟨q, hq⟩ := (LinearMap.id (R := ℝ) (M := simplexDirection l)).exists_extend
  replace hp (v : V) : p v = A v := LinearMap.congr_fun hp v
  replace hq (v : simplexDirection l) : q v = v := LinearMap.congr_fun hq v
  let P : Ambient r d l →ₗ[ℝ] EuclideanSpace ℝ (Fin n) × simplexDirection l :=
    (p ∘ₗ LinearMap.prodMap LinearMap.id (LinearMap.fst ℝ _ _)).prod (q ∘ₗ simplexProj r d l)
  have hbij : Function.Bijective ((fderiv ℝ F x.toAmbient).prod P.toContinuousLinearMap) := by
    have hinj : Function.Injective ((fderiv ℝ F x.toAmbient).prod P.toContinuousLinearMap) := by
      refine (injective_iff_map_eq_zero _).2 fun a ha => ?_
      have h1 : fderiv ℝ F x.toAmbient a = 0 := congrArg Prod.fst ha
      have h2 : P a = 0 := congrArg Prod.snd ha
      have h3 : a.2.2 = 0 := by
        have h := hF.mem_simplexDirection (fun _ => sum_eq_one_of_mem_toAmbient_image) hx' h1
        have h' := hq ⟨_, h⟩
        rw [show q a.2.2 = 0 from congrArg Prod.snd h2] at h'
        exact (congrArg Subtype.val h').symm
      have h4 : (a.1, a.2.1) ∈ V := by
        change (a.1, a.2.1, (0 : Fin (l + 1) → ℝ)) ∈ tangentSpace _ _
        rw [tangentSpace_eq_ker hF hx', ← h3]
        exact h1
      have h5 := hp ⟨_, h4⟩
      rw [show p (a.1, a.2.1) = 0 from congrArg Prod.fst h2, eq_comm, map_eq_zero_iff _ A.injective,
        Submodule.mk_eq_zero] at h5
      have h6 : a.1 = 0 ∧ a.2.1 = 0 := Prod.ext_iff.1 h5
      exact Prod.ext h6.1 (Prod.ext h6.2 h3)
    refine ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := ((fderiv ℝ F x.toAmbient).prod P.toContinuousLinearMap).toLinearMap) ?_).1 hinj⟩
    simp [← he, finrank_simplexDirection_eq]
  obtain ⟨W, B, g, hW, hxW, hB, -, hg, -, hgB, hgW⟩ :=
    TangleGeneral.exists_smoothGraph hF hx' _ hbij
  let ι (z : (Fin r → ℝ) × (Fin d → ℝ)) : Ambient r d l := (z.1, z.2, x.2.2.1)
  have hι : Continuous ι := by fun_prop
  let κ (b : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) × simplexDirection l :=
    (b, q x.2.2.1)
  have hκ : ContDiff ℝ ∞ κ := contDiff_id.prodMk contDiff_const
  refine ⟨p.toContinuousLinearMap, ι ⁻¹' W, κ ⁻¹' B, fun b => ((g (κ b)).1, (g (κ b)).2.1),
    hW.preimage hι, hxW, hB.preimage hκ.continuous, ?_, fun b hb => ?_, fun z hz hzM => ?_⟩
  · have h := hg.comp hκ.contDiffOn fun b hb => hb
    exact (contDiff_fst.comp_contDiffOn h).prodMk
      (contDiff_fst.comp_contDiffOn (contDiff_snd.comp_contDiffOn h))
  · obtain ⟨⟨⟨y, hy, hyg⟩, -⟩, hb'⟩ := hgB _ hb
    change (((g (κ b)).1, (g (κ b)).2.1, x.2.2) : Total r d l) ∈ M ∧
      p ((g (κ b)).1, (g (κ b)).2.1) = b
    rw [← hyg] at hb' ⊢
    refine ⟨?_, congrArg Prod.fst hb'⟩
    have h1 : y.2.2.1 - x.2.2.1 ∈ simplexDirection l := by
      simp [simplexDirection, y.2.2.2, x.2.2.2]
    have h2 := hq ⟨_, h1⟩
    rw [map_sub, show q y.2.2.1 = q x.2.2.1 from congrArg Prod.snd hb', sub_self, eq_comm,
      Submodule.mk_eq_zero, sub_eq_zero] at h2
    rw [← (Subtype.ext h2 : y.2.2 = x.2.2)]
    exact hy
  · obtain ⟨h1, h2⟩ := hgW (ι z) ⟨⟨_, hzM, rfl⟩, hz⟩
    refine ⟨h1, ?_⟩
    change ((g (κ (p z))).1, (g (κ (p z))).2.1) = z
    rw [show g (κ (p z)) = ι z from h2]

/-- Every member of a family of bordisms has a local parametrisation at each of its points, which
reaches the points of the member nearby. -/
theorem exists_isParametrization_onto (hM : IsSubmersed n M) (hx : x ∈ M) :
    ∃ c : EuclideanSpace ℝ (Fin n) → (Fin r → ℝ) × (Fin d → ℝ), IsParametrization M x c ∧
      ∀ S ∈ 𝓝 0, ∀ᶠ z in 𝓝 (x.1, x.2.1), (z.1, z.2, x.2.2) ∈ M → z ∈ c '' S := by
  obtain ⟨p, W, B, g, hW, hxW, hB, hg, hgB, hgW⟩ := exists_graph hM hx
  obtain ⟨hxB, hgx⟩ := hgW _ hxW hx
  have ht : Tendsto (fun y => p (x.1, x.2.1) + y) (𝓝 0) (𝓝 (p (x.1, x.2.1))) :=
    Continuous.tendsto' (by fun_prop) _ _ (add_zero _)
  have hd : ContDiff ℝ ∞ fun y => p (x.1, x.2.1) + y := contDiff_const.add contDiff_id
  have hsm : ∀ᶠ y in 𝓝 0, ContDiffAt ℝ ∞ (fun y => g (p (x.1, x.2.1) + y)) y := by
    filter_upwards [ht (hB.mem_nhds hxB)] with y hy
    exact (hg.contDiffAt (hB.mem_nhds hy)).comp y hd.contDiffAt
  refine ⟨fun y => g (p (x.1, x.2.1) + y), ⟨hsm, by simpa using hgx, ?_, ?_⟩, fun S hS => ?_⟩
  · have h1 := p.hasFDerivAt.comp 0
      (hsm.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
    have h2 : HasFDerivAt (p ∘ fun y => g (p (x.1, x.2.1) + y))
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) 0 := by
      refine ((hasFDerivAt_id _).const_add (p (x.1, x.2.1))).congr_of_eventuallyEq ?_
      filter_upwards [ht (hB.mem_nhds hxB)] with y hy
      exact (hgB _ hy).2
    have h3 := h1.unique h2
    exact Function.LeftInverse.injective (g := p) fun v => DFunLike.congr_fun h3 v
  · filter_upwards [ht (hB.mem_nhds hxB)] with y hy
    exact (hgB _ hy).1
  · have h1 : Tendsto (fun z => p z - p (x.1, x.2.1)) (𝓝 (x.1, x.2.1)) (𝓝 0) :=
      Continuous.tendsto' (by fun_prop) _ _ (sub_self _)
    filter_upwards [h1 hS, hW.mem_nhds hxW] with z hzS hzW hz
    exact ⟨_, hzS, (congrArg g (add_sub_cancel _ _)).trans (hgW z hzW hz).2⟩

/-- Every member of a family of bordisms has a local parametrisation at each of its points. -/
theorem exists_isParametrization (hM : IsSubmersed n M) (hx : x ∈ M) :
    ∃ c : EuclideanSpace ℝ (Fin n) → (Fin r → ℝ) × (Fin d → ℝ), IsParametrization M x c :=
  (exists_isParametrization_onto hM hx).imp fun _ h => h.1

/-- Two local parametrisations at a point differ by a smooth change of coordinates. -/
theorem IsParametrization.exists_change (hM : IsSubmersed n M)
    {c' : EuclideanSpace ℝ (Fin n) → (Fin r → ℝ) × (Fin d → ℝ)} (h : IsParametrization M x c)
    (h' : IsParametrization M x c') :
    ∃ φ : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
      (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) ∞,
      0 ∈ φ.source ∧ φ 0 = 0 ∧ ∀ y ∈ φ.source, c (φ y) = c' y := by
  have hx := h.mem
  obtain ⟨p, W, B, g, hW, hxW, hB, hg, hgB, hgW⟩ := exists_graph hM hx
  obtain ⟨hxB, hgx⟩ := hgW _ hxW hx
  have hcW {c : EuclideanSpace ℝ (Fin n) → (Fin r → ℝ) × (Fin d → ℝ)}
      (h : IsParametrization M x c) : ∀ᶠ y in 𝓝 0, g (p (c y)) = c y := by
    filter_upwards [h.eventually_mem, h.contDiffAt.self_of_nhds.continuousAt.preimage_mem_nhds
      (hW.mem_nhds (h.apply_zero ▸ hxW))] with y hy hyW
    exact (hgW _ hyW hy).2
  have hinj {c : EuclideanSpace ℝ (Fin n) → (Fin r → ℝ) × (Fin d → ℝ)}
      (h : IsParametrization M x c) : Function.Bijective (fderiv ℝ (p ∘ c) 0) := by
    have hi : Function.Injective (fderiv ℝ (p ∘ c) 0) := by
      have h1 : HasFDerivAt (g ∘ p ∘ c) ((fderiv ℝ g (p (x.1, x.2.1))).comp
          (fderiv ℝ (p ∘ c) 0)) 0 := by
        refine HasFDerivAt.comp 0 ?_ ?_
        · rw [Function.comp_apply, h.apply_zero]
          exact ((hg.contDiffAt (hB.mem_nhds hxB)).differentiableAt (by simp)).hasFDerivAt
        · exact ((p.contDiff.contDiffAt.comp 0 h.contDiffAt.self_of_nhds).differentiableAt
            (by simp)).hasFDerivAt
      have h2 := (h.contDiffAt.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
      have h3 := h1.unique (h2.congr_of_eventuallyEq (hcW h))
      have h4 := h.injective
      rw [← h3] at h4
      exact Function.Injective.of_comp h4
    exact ⟨hi, LinearMap.injective_iff_surjective.1 hi⟩
  obtain ⟨U, hUc, hU, h0U⟩ := mem_nhds_iff.1 h.contDiffAt
  obtain ⟨V, W', q, hV, h0V, -, hW', hpW', hq, hqV, hqW'⟩ :=
    TangleGeneral.exists_smoothLocalInverse hU (f := p ∘ c)
      (fun y hy => (p.contDiff.contDiffAt.comp y
        (show ContDiffAt ℝ ∞ c y from hUc hy)).contDiffWithinAt) h0U (hinj h)
  have hpc' : ContinuousAt (p ∘ c') 0 :=
    p.continuous.continuousAt.comp h'.contDiffAt.self_of_nhds.continuousAt
  have h0 : (p ∘ c') 0 = (p ∘ c) 0 := by
    rw [Function.comp_apply, Function.comp_apply, h.apply_zero, h'.apply_zero]
  have hW'0 : ∀ᶠ y in 𝓝 0, (p ∘ c') y ∈ W' := hpc' (hW'.mem_nhds (h0 ▸ hpW'))
  have hφ : ∀ᶠ y in 𝓝 0, ContDiffAt ℝ ∞ (q ∘ p ∘ c') y := by
    filter_upwards [hW'0, h'.contDiffAt] with y hy hc'
    exact (hq.contDiffAt (hW'.mem_nhds hy)).comp y (p.contDiff.contDiffAt.comp y hc')
  have hφ0 : (q ∘ p ∘ c') 0 = 0 := (congrArg q h0).trans (hqV 0 h0V).2
  have hcc' : ∀ᶠ y in 𝓝 0, c ((q ∘ p ∘ c') y) = c' y := by
    have ht : Tendsto (q ∘ p ∘ c') (𝓝 0) (𝓝 0) := by
      simpa only [hφ0] using hφ.self_of_nhds.continuousAt.tendsto
    filter_upwards [hW'0, ht (hcW h), hcW h'] with y hy h1 h2
    exact h1.symm.trans ((congrArg g (hqW' _ hy).2).trans h2)
  have h1 : HasFDerivAt (c ∘ q ∘ p ∘ c') ((fderiv ℝ c 0).comp (fderiv ℝ (q ∘ p ∘ c') 0)) 0 := by
    refine HasFDerivAt.comp 0 ?_ (hφ.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
    rw [hφ0]
    exact (h.contDiffAt.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
  have h2 := (h'.contDiffAt.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
  have h3 := h1.unique (h2.congr_of_eventuallyEq hcc')
  have h4 := h'.injective
  rw [← h3] at h4
  have h5 : Function.Injective (fderiv ℝ (q ∘ p ∘ c') 0) := Function.Injective.of_comp h4
  obtain ⟨φ, h0φ, hφq⟩ := Manifold.isLocalDiffeomorphAt_of_hasFDerivAt_bijective hφ
    (hφ.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
    ⟨h5, LinearMap.injective_iff_surjective.1 h5⟩
  obtain ⟨S, hS, hSo, h0S⟩ := mem_nhds_iff.1 hcc'
  refine ⟨{ toPartialEquiv := φ.toPartialEquiv.restr S
            open_source := ?_
            open_target := ?_
            contMDiffOn_toFun := ?_
            contMDiffOn_invFun := ?_ }, ?_, (hφq h0φ).symm.trans hφ0, fun y hy => ?_⟩
  · exact φ.open_source.inter hSo
  · exact φ.contMDiffOn_invFun.continuousOn.isOpen_inter_preimage φ.open_target hSo
  · exact φ.contMDiffOn_toFun.mono Set.inter_subset_left
  · exact φ.contMDiffOn_invFun.mono Set.inter_subset_left
  · exact ⟨h0φ, h0S⟩
  · exact (congrArg c (hφq hy.1).symm).trans (hS hy.2)

/-- A parametrisation reaches the points of the member nearby. -/
theorem IsParametrization.eventually_mem_image (hM : IsSubmersed n M) (h : IsParametrization M x c)
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS : S ∈ 𝓝 0) :
    ∀ᶠ z in 𝓝 (x.1, x.2.1), (z.1, z.2, x.2.2) ∈ M → z ∈ c '' S := by
  obtain ⟨c', h', hc'⟩ := exists_isParametrization_onto hM h.mem
  obtain ⟨φ, h0, hφ0, hφ⟩ := h.exists_change hM h'
  have h1 : ContinuousAt φ 0 := (φ.contMDiffOn_toFun.continuousOn).continuousAt
    (φ.open_source.mem_nhds h0)
  filter_upwards [hc' _ (inter_mem (φ.open_source.mem_nhds h0) (h1 (hφ0.symm ▸ hS)))] with z hz hzM
  obtain ⟨y, ⟨hy, hyS⟩, rfl⟩ := hz hzM
  exact ⟨φ y, hyS, hφ y hy⟩

end Member

/-- The map from `ℝ^r × ℝ^d` to `ℝ^r' × ℝ^d` that drops coordinates or adds zeros. -/
noncomputable def room (r r' d : ℕ) : (Fin r → ℝ) × (Fin d → ℝ) →L[ℝ] (Fin r' → ℝ) × (Fin d → ℝ) :=
  (ContinuousLinearMap.pi fun j : Fin r' =>
    if h : j < r then ContinuousLinearMap.proj (⟨j, h⟩ : Fin r) else 0).prodMap
    (ContinuousLinearMap.id ℝ _)

/-- Points with the same image in `ℝ^∞ × ℝ^d` correspond. -/
theorem room_eq {z : (Fin r → ℝ) × (Fin d → ℝ)} {z' : (Fin r' → ℝ) × (Fin d → ℝ)}
    (h : extendZero r z.1 = extendZero r' z'.1) (h' : z.2 = z'.2) : room r r' d z = z' := by
  refine Prod.ext (funext fun j => ?_) h'
  have h1 := congrFun h j
  simp only [extendZero, j.2, dif_pos] at h1
  rw [← h1]
  change (if h : (j : ℕ) < r then ContinuousLinearMap.proj (⟨j, h⟩ : Fin r) else 0 :
    (Fin r → ℝ) →L[ℝ] ℝ) z.1 = _
  split_ifs <;> rfl

variable {M : Set (Total r d l)} {M' : Set (Total r' d l)} {x : Total r d l} {x' : Total r' d l}
  {c : EuclideanSpace ℝ (Fin n) → (Fin r → ℝ) × (Fin d → ℝ)}

/-- A parametrisation in other room. -/
theorem IsParametrization.room (hc : IsParametrization M x c)
    (hM : Total.toInf '' M ⊆ Total.toInf '' M') (hx : x.toInf = x'.toInf) :
    IsParametrization M' x' (room r r' d ∘ c) := by
  have hs : x.2.2 = x'.2.2 := congrArg (fun z => z.2.2) hx
  have hmem : ∀ᶠ y in 𝓝 0, ∃ z : (Fin r' → ℝ) × (Fin d → ℝ), (z.1, z.2, x'.2.2) ∈ M' ∧
      extendZero r (c y).1 = extendZero r' z.1 ∧ (c y).2 = z.2 := by
    filter_upwards [hc.eventually_mem] with y hy
    obtain ⟨z, hz, hzy⟩ := hM ⟨_, hy, rfl⟩
    have h1 : z.2.2 = x'.2.2 := (congrArg (fun z => z.2.2) hzy).trans hs
    exact ⟨(z.1, z.2.1), h1 ▸ hz, (congrArg Prod.fst hzy).symm,
      (congrArg (fun z => z.2.1) hzy).symm⟩
  have hd := (hc.contDiffAt.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
  refine ⟨?_, ?_, ?_, ?_⟩
  · filter_upwards [hc.contDiffAt] with y hy
    exact (FramedFunction.room r r' d).contDiff.contDiffAt.comp y hy
  · exact room_eq (by rw [hc.apply_zero]; exact congrArg Prod.fst hx)
      (by rw [hc.apply_zero]; exact congrArg (fun z => z.2.1) hx)
  · have h1 := (FramedFunction.room r r' d).hasFDerivAt.comp 0 hd
    have h2 := (FramedFunction.room r' r d).hasFDerivAt.comp 0 h1
    have h3 := h2.unique (hd.congr_of_eventuallyEq (by
      filter_upwards [hmem] with y hy
      obtain ⟨z, -, hz, hz'⟩ := hy
      rw [Function.comp_apply, Function.comp_apply, room_eq hz hz']
      exact room_eq hz.symm hz'.symm))
    have h4 := hc.injective
    rw [← h3] at h4
    rw [h1.fderiv]
    exact Function.Injective.of_comp (f := FramedFunction.room r' r d) h4
  · filter_upwards [hmem] with y hy
    obtain ⟨z, hz, h1, h2⟩ := hy
    rw [Function.comp_apply, room_eq h1 h2]
    exact hz

end Published2.FramedFunction
