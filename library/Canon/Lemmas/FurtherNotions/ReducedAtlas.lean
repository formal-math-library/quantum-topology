/-
Orbifold atlases of reduced spaces with the induced two-form, non-degenerate or not.
-/
import Canon.Geometry.Manifold.QuasiHamiltonian.Moduli
import Canon.Geometry.Manifold.RegularValueOn
import Canon.Lemmas.Geometry.Manifold.QuasiHamiltonian.ConjugationOrbit
import Canon.Lemmas.Geometry.Manifold.QuasiHamiltonian.OrbifoldChartForm
import Canon.Lemmas.Geometry.Manifold.QuasiHamiltonian.OrbifoldReduction
import Canon.Lemmas.Geometry.Manifold.QuasiHamiltonian.Product
import Canon.Lemmas.Geometry.Manifold.Slice.ChartSymmetry
import Canon.Lemmas.FurtherNotions.SmoothProjection

/-!
# Reduction at a regular value without non-degeneracy

At a regular value of an equivariant map to a compact Lie group `G`, on whose level set the action
is locally free, a smooth invariant two-form that kills the orbit directions induces two-forms on
the charts of an orbifold atlas of the reduced space. The two-form need not be closed or
non-degenerate: of the conditions on a quasi-Hamiltonian space the one on the moment map is enough.

## Main results

* `FurtherNotions.ReducedAtlas.injective_mfderiv_of_chart_proj`: the maps of a chart over the space are
  immersions.
* `FurtherNotions.ReducedAtlas.exists_isReducedAtlas`: the atlas with the induced forms.
* `FurtherNotions.ReducedAtlas.exists_isReducedAtlas_of_moment`: the case of a moment map.
-/

open Set Function Filter Module
open scoped Manifold ContDiff Topology

universe u v w

noncomputable section

namespace FurtherNotions.ReducedAtlas

open LieGroup

variable {E H G : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [T2Space G] [CompactSpace G]
  {F K : Type w} {M : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace K] {J : ModelWithCorners ℝ F K} [J.Boundaryless] [TopologicalSpace M]
  [T2Space M] [ChartedSpace K M] [IsManifold J ∞ M] [MulAction G M] [ContMDiffSMul I J ∞ G M]
  {ν : (x : M) → TangentSpace J x [⋀^Fin 2]→L[ℝ] ℝ} {Φ : M → G} {μ : G}

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space G] [CompactSpace G] [FiniteDimensional ℝ F]
  [J.Boundaryless] [T2Space M] [IsManifold J ∞ M] [LieGroup I ∞ G] [ContMDiffSMul I J ∞ G M]
  [MulAction G M] [ChartedSpace H G] [TopologicalSpace G] [Group G] in
/-- The pullback to an open set of parameters is the restriction of the pullback. -/
theorem pullback_opens {n : ℕ} {U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    {p : EuclideanSpace ℝ (Fin n) → M} {v : U}
    (hp : MDifferentiableAt (𝓡 n) J p (v : EuclideanSpace ℝ (Fin n))) :
    (Manifold.pullback (𝓡 n) J (fun w : U => p w) ν v : EuclideanSpace ℝ (Fin n) [⋀^Fin 2]→L[ℝ] ℝ) =
      Manifold.pullback (𝓡 n) J p ν v.1 :=
  ContinuousAlternatingMap.ext fun u => congrArg (ν (p v)) (funext fun i =>
    Manifold.mfderiv_comp_opens_val hp (u i))

/-- Two points of the cover of a chart over one point differ by an element of its group. -/
theorem exists_smul_eq_of_proj_eq {X : Type*} [TopologicalSpace X] {n : ℕ}
    {c : TopologicalOrbifold.Chart n X} {w w' : c.cover} (h : c.proj w = c.proj w') :
    ∃ γ : c.Γ, γ • w = w' :=
  Quotient.exact (c.φ.symm.injective (Subtype.ext h)).symm

/-- If a map agrees near a point with one of finitely many at a time, then in each direction its
derivative there is that of one of them. -/
theorem exists_fderiv_eq {ι A B : Type*} [Finite ι] [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] {g : A → B} {k : ι → A → B} {x : A}
    (hg : DifferentiableAt ℝ g x) (hk : ∀ i, DifferentiableAt ℝ (k i) x)
    (h : ∀ᶠ z in 𝓝 x, ∃ i, k i z = g z) (v : A) : ∃ i, fderiv ℝ (k i) x v = fderiv ℝ g x v := by
  by_contra! hne
  have hline : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have hx : x + (0 : ℝ) • v = x := by rw [zero_smul, add_zero]
  have h1 : ∀ᶠ t in 𝓝[≠] (0 : ℝ), ∀ i, k i (x + t • v) - g (x + t • v) ≠ 0 := by
    refine eventually_all.2 fun i => ?_
    have h2 : HasFDerivAt (fun z => k i z - g z) (fderiv ℝ (k i) x - fderiv ℝ g x)
        (x + (0 : ℝ) • v) := hx.symm ▸ (hk i).hasFDerivAt.sub hg.hasFDerivAt
    exact (h2.comp_hasDerivAt 0 hline).eventually_ne (sub_ne_zero.2 (hne i))
  have h2 : ∀ᶠ t in 𝓝[≠] (0 : ℝ), ∃ i, k i (x + t • v) = g (x + t • v) :=
    (hline.continuousAt.eventually (hx.symm ▸ h)).filter_mono nhdsWithin_le_nhds
  obtain ⟨t, ht, i, hi⟩ := (h1.and h2).exists
  exact ht i (sub_eq_zero.2 hi)

/-- The same on an open set of parameters. -/
theorem exists_mfderiv_eq {ι : Type*} [Finite ι] {n : ℕ}
    {U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))} {g : U → EuclideanSpace ℝ (Fin n)}
    {k : ι → U → EuclideanSpace ℝ (Fin n)} {w : U} (hg : ContMDiffAt (𝓡 n) (𝓡 n) ∞ g w)
    (hk : ∀ i, ContMDiffAt (𝓡 n) (𝓡 n) ∞ (k i) w) (h : ∀ᶠ u in 𝓝 w, ∃ i, k i u = g u)
    (v : EuclideanSpace ℝ (Fin n)) :
    ∃ i, @id (EuclideanSpace ℝ (Fin n)) (mfderiv (𝓡 n) (𝓡 n) (k i) w v) =
      @id (EuclideanSpace ℝ (Fin n)) (mfderiv (𝓡 n) (𝓡 n) g w v) := by
  classical
  let e (k : U → EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin n)) :
      EuclideanSpace ℝ (Fin n) := if hz : z ∈ U then k ⟨z, hz⟩ else 0
  have he : ∀ k, (fun u : U => e k u) = k := fun k => funext fun u => dif_pos u.2
  have hs : ∀ k, ContMDiffAt (𝓡 n) (𝓡 n) ∞ k w → ContMDiffAt (𝓡 n) (𝓡 n) ∞ (e k) w.1 :=
    fun k hk => contMDiffAt_subtype_iff.1 ((he k).symm ▸ hk)
  have hd : ∀ k, ContMDiffAt (𝓡 n) (𝓡 n) ∞ k w →
      @id (EuclideanSpace ℝ (Fin n)) (mfderiv (𝓡 n) (𝓡 n) k w v) = fderiv ℝ (e k) w.1 v :=
    fun k hk => by
      have h1 := Manifold.mfderiv_comp_opens_val ((hs k hk).mdifferentiableAt (by simp)) v
      rw [he, mfderiv_eq_fderiv] at h1
      exact h1
  obtain ⟨i, hi⟩ := exists_fderiv_eq (g := e g) (k := fun i => e (k i)) (x := w.1)
    ((hs g hg).contDiffAt.differentiableAt (by simp))
    (fun i => (hs _ (hk i)).contDiffAt.differentiableAt (by simp)) (by
      rw [← U.isOpen.isOpenEmbedding_subtypeVal.map_nhds_eq w, eventually_map]
      filter_upwards [h] with u ⟨i, hi⟩
      exact ⟨i, (congrFun (he (k i)) u).trans (hi.trans (congrFun (he g) u).symm)⟩) v
  exact ⟨i, (hd _ (hk i)).trans (hi.trans (hd g hg).symm)⟩

/-- A smooth map of the cover of a chart that keeps the projection has injective differentials. -/
theorem injective_mfderiv_of_chart_proj {X : Type*} [TopologicalSpace X] {n : ℕ}
    {c : TopologicalOrbifold.Chart n X}
    (hc : ∀ γ : c.Γ, ContMDiff (𝓡 n) (𝓡 n) ∞ fun w : c.cover => γ • w) {h : c.cover → c.cover}
    {w : c.cover} (hh : ContMDiffAt (𝓡 n) (𝓡 n) ∞ h w) (hp : ∀ᶠ u in 𝓝 w, c.proj (h u) = c.proj u) :
    Injective (mfderiv (𝓡 n) (𝓡 n) h w) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  have hval : ∀ {g : c.cover → c.cover}, ContMDiffAt (𝓡 n) (𝓡 n) ∞ g w →
      @id (EuclideanSpace ℝ (Fin n)) (mfderiv (𝓡 n) (𝓡 n) (fun u => (g u).1) w v) =
        @id (EuclideanSpace ℝ (Fin n)) (mfderiv (𝓡 n) (𝓡 n) g w v) := fun {g} hg => by
    have h1 := mfderiv_comp_apply (g := (Subtype.val : c.cover → EuclideanSpace ℝ (Fin n))) w
      ((contMDiff_subtype_val (n := ∞) _).mdifferentiableAt (by simp))
      (hg.mdifferentiableAt (by simp)) v
    rw [Manifold.mfderiv_opens_subtype_val] at h1
    exact h1
  obtain ⟨γ, hγ⟩ := exists_mfderiv_eq (g := fun u => (h u).1)
    (k := fun (γ : c.Γ) (u : c.cover) => (γ • u).1) (w := w)
    ((contMDiff_subtype_val _).comp w hh) (fun γ => (contMDiff_subtype_val _).comp w (hc γ w))
    (hp.mono fun u hu => (exists_smul_eq_of_proj_eq hu.symm).imp fun γ h => congrArg Subtype.val h)
    v
  rw [hval (hc γ w), hval hh] at hγ
  have h1 := mfderiv_comp_apply (g := fun u : c.cover => γ⁻¹ • u) w
    ((hc γ⁻¹).mdifferentiableAt (by simp)) ((hc γ w).mdifferentiableAt (by simp)) v
  rw [show (fun u : c.cover => γ⁻¹ • u) ∘ (fun u => γ • u) = id from
    funext fun u => inv_smul_smul γ u, mfderiv_id] at h1
  exact h1.trans ((congrArg _ (hγ.trans hv)).trans (map_zero _))

omit [T2Space G] [CompactSpace G] [FiniteDimensional ℝ F] [J.Boundaryless] [T2Space M] in
/-- **Transversality.** A vector along a smooth lift of a chart is tangent to an orbit of the
centraliser only if it is zero. -/
theorem eq_zero_of_mfderiv_eq_generatingVectorField
    (hΦs : ∀ (g : G) (x : M), Φ (g • x) = g * Φ x * g⁻¹) {n : ℕ}
    {𝒜 : Set (TopologicalOrbifold.Chart n (reducedSpace Φ μ))}
    {τ : (c : 𝒜) → (w : c.1.cover) → TangentSpace (𝓡 n) w [⋀^Fin 2]→L[ℝ] ℝ}
    (h : IsReducedAtlas J Φ μ ν τ) {c : TopologicalOrbifold.Chart n (reducedSpace Φ μ)}
    (hc : c ∈ 𝒜) {f : c.cover → {x : M // Φ x = μ}} (hf : ContMDiff (𝓡 n) J ∞ fun w => (f w).1)
    (hπ : ∀ w, Quotient.mk _ (f w) = c.proj w) {w : c.cover} {v : TangentSpace (𝓡 n) w}
    {ξ : GroupLieAlgebra I G} (hξ : adjointRep I μ ξ = ξ)
    (hv : mfderiv (𝓡 n) J (fun w => (f w).1) w v = generatingVectorField I J ξ (f w).1) :
    v = 0 := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have : ContinuousSMul G M :=
    ⟨(ContMDiffSMul.contMDiff_smul (I := I) (I' := J) (n := ∞)).continuous⟩
  obtain ⟨U, hU, s, hsU, hsp⟩ := h.exists_proj c hc (f w) (by rw [hπ]; exact (c.φ.symm _).2)
  replace hsp : ∀ᶠ p : {x : M // Φ x = μ} in 𝓝 (f w), Quotient.mk _ p = c.proj (s p) :=
    (continuous_subtype_val.continuousAt.eventually_mem hU).mono hsp
  have hs := hsU.contMDiffAt hU
  have hsmul := h.contMDiff_smul c hc
  -- the projection kills the direction of the orbit
  have hzero : mfderiv J (𝓡 n) s (f w).1 (generatingVectorField I J ξ (f w).1) = 0 := by
    obtain ⟨a⟩ := nonempty_sliceAt_centralizer (I := I) μ rfl
      (one_mem (Subgroup.centralizer ({μ} : Set G)))
    obtain ⟨u, rfl⟩ := (SetLike.ext_iff.1 (range_mfderiv_param_centralizer μ
      (finrank_euclideanSpace_fin (𝕜 := ℝ)).symm a) ξ).2 (sub_eq_zero.2 hξ)
    obtain ⟨haV, ha1⟩ := a.param_proj 1 ⟨one_mem _, a.mem_U⟩
    have had := a.contMDiffOn_param.contMDiffAt (a.isOpen_V.mem_nhds haV)
    let o (b) : M := a.param b • (f w).1
    have hod : ContMDiffAt _ J ∞ o (a.proj 1) := had.smul (I := I) contMDiffAt_const
    have ho : o (a.proj 1) = (f w).1 := (congrArg (· • (f w).1) ha1).trans (one_smul G _)
    have hfin : ∀ᶠ y in 𝓝 (s (f w).1), (∃ γ : c.Γ, γ • w = y) → y = s (f w).1 := by
      have h1 : (Set.range (fun γ : c.Γ => γ • w) \ {s (f w).1}).Finite :=
        (Set.finite_range _).subset sdiff_subset
      filter_upwards [h1.isClosed.isOpen_compl.mem_nhds fun hy => hy.2 rfl] with y hy hγ
      by_contra hne
      exact hy ⟨hγ, hne⟩
    have hconst : s ∘ o =ᶠ[𝓝 (a.proj 1)] fun _ => s (f w).1 := by
      rw [nhds_subtype_eq_comap, eventually_comap] at hsp
      have hso : Tendsto (s ∘ o) (𝓝 (a.proj 1)) (𝓝 (s (f w).1)) := by
        rw [← ho] at hs ⊢
        exact hs.continuousAt.comp hod.continuousAt
      have h1 : ∀ᶠ b in 𝓝 (a.proj 1), ∀ p : {x : M // Φ x = μ}, p.1 = o b →
          Quotient.mk _ p = c.proj (s p) := hod.continuousAt.eventually (ho.symm ▸ hsp)
      filter_upwards [h1, hso.eventually hfin, a.isOpen_V.eventually_mem haV] with b h1 h2 hb
      have hbΓ := (a.proj_param b hb).1.1
      have hbμ : Φ (o b) = μ := by
        rw [hΦs, (f w).2, Subgroup.mem_centralizer_singleton_iff.1 hbΓ, mul_inv_cancel_right]
      refine h2 (exists_smul_eq_of_proj_eq ((hπ w).symm.trans (Eq.trans ?_ (h1 ⟨_, hbμ⟩ rfl))))
      exact (Quotient.sound ⟨⟨_, hbΓ⟩, rfl⟩ : (Quotient.mk _ ⟨_, hbμ⟩ : reducedSpace Φ μ) = _).symm
    have h1 := mfderiv_comp_apply_of_eq (g := s) (a.proj 1) (hs.mdifferentiableAt (by simp))
      (hod.mdifferentiableAt (by simp)) ho u
    rw [hconst.mfderiv_eq, mfderiv_const] at h1
    exact (congrArg (mfderiv J (𝓡 n) s (f w).1) (mfderiv_smul_const_of_eq_one _
      (had.mdifferentiableAt (by simp)) ha1 u)).symm.trans h1.symm
  -- along the lift the projection has an injective differential
  have hfc : Continuous f := continuous_induced_rng.2 hf.continuous
  refine (injective_iff_map_eq_zero _).1 (injective_mfderiv_of_chart_proj (h := fun u => s (f u).1)
    hsmul (hs.comp w (hf w)) ?_) v ?_
  · filter_upwards [hfc.continuousAt.eventually hsp] with u hu
    exact hu.symm.trans (hπ u)
  · exact (mfderiv_comp_apply (g := s) w (hs.mdifferentiableAt (by simp))
      ((hf w).mdifferentiableAt (by simp)) v).trans ((congrArg _ hv).trans hzero)

/-- Through every point of a regular level set on which the action is locally free goes an orbifold
section of the orbits of the centraliser. -/
theorem exists_orbifoldSection (hΦ : ContMDiff J I ∞ Φ)
    (hΦs : ∀ (g : G) (x : M), Φ (g • x) = g * Φ x * g⁻¹)
    (hreg : ∀ x, Φ x = μ → Surjective (mfderiv J I Φ x))
    (hfree : ∀ x, Φ x = μ → Injective (infinitesimalAt (G := G) I J x)) :
    ∃ n : ℕ, (∀ x, Φ x = μ → finrank ℝ F = finrank ℝ E +
        finrank ℝ (LinearMap.ker ((adjointEquiv I μ).toLinearMap - LinearMap.id)) + n) ∧
      ∀ x, Φ x = μ → ∃ c : Manifold.OrbifoldSection I J (EuclideanSpace ℝ (Fin n))
        (Subgroup.centralizer ({μ} : Set G)) (Φ ⁻¹' {μ}), ∃ v ∈ c.V, c.param v = x := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  set Γ : Subgroup G := Subgroup.centralizer ({μ} : Set G) with hΓ
  have hS : ∀ g ∈ Γ, ∀ x ∈ Φ ⁻¹' {μ}, g • x ∈ Φ ⁻¹' {μ} := fun g hg x hx => by
    show Φ (g • x) = μ
    rw [hΦs, show Φ x = μ from hx, Subgroup.mem_centralizer_singleton_iff.1 hg,
      mul_inv_cancel_right]
  obtain ⟨j, hj, ⟨s⟩⟩ : ∃ j : ℕ,
      finrank ℝ (LinearMap.ker ((adjointEquiv I μ).toLinearMap - (LinearMap.id : E →ₗ[ℝ] E))) = j ∧
        Nonempty (Manifold.SliceAt I (EuclideanSpace ℝ (Fin j)) (Γ : Set G) 1) :=
    ⟨_, rfl, nonempty_sliceAt_centralizer (I := I) μ rfl (one_mem Γ)⟩
  obtain ⟨haV, ha1⟩ := s.param_proj 1 ⟨one_mem Γ, s.mem_U⟩
  have hsd : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin j)) I s.param (s.proj 1) :=
    (s.contMDiffOn_param.contMDiffAt (s.isOpen_V.mem_nhds haV)).mdifferentiableAt (by simp)
  -- the orbit maps of the centraliser are immersions
  have hinj : ∀ z, Φ z = μ → Injective
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin j)) J (fun a => s.param a • z) (s.proj 1)) := by
    intro z hz u u' huu
    have h2 := hfree z hz ((mfderiv_smul_const_of_eq_one z hsd ha1 u).symm.trans
      (Eq.trans huu (mfderiv_smul_const_of_eq_one z hsd ha1 u')))
    have hpd : MDifferentiableAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin j)) s.proj (1 : G) :=
      (s.contMDiffOn_proj.contMDiffAt (s.isOpen_U.mem_nhds s.mem_U)).mdifferentiableAt (by simp)
    have hid : s.proj ∘ s.param =ᶠ[𝓝 (s.proj 1)] id :=
      eventually_of_mem (s.isOpen_V.mem_nhds haV) fun a ha => (s.proj_param a ha).2
    have h3 : ∀ w, mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin j)) s.proj 1
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin j)) I s.param (s.proj 1) w) = w := fun w => by
      have h4 := mfderiv_comp_apply_of_eq (s.proj 1) hpd hsd ha1 w
      rw [hid.mfderiv_eq, mfderiv_id] at h4
      exact h4.symm
    rw [← h3 u, h2, h3 u']
  have hn : ∀ z : M, Φ z = μ → finrank ℝ F = finrank ℝ E + j + (finrank ℝ F - finrank ℝ E - j) := by
    intro z hz
    let L : F →ₗ[ℝ] E := momentDeriv I J Φ z
    let O : EuclideanSpace ℝ (Fin j) →ₗ[ℝ] F :=
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin j)) J (fun a => s.param a • z) (s.proj 1) :
        EuclideanSpace ℝ (Fin j) →L[ℝ] F).toLinearMap
    have hLs : Surjective L := (bijective_mfderiv_inv_mul (Φ z)).2.comp (hreg z hz)
    have hle : LinearMap.range O ≤ LinearMap.ker L := by
      rintro _ ⟨u, rfl⟩
      have h1 := momentDeriv_velocity (μ := μ) (B := EuclideanSpace ℝ (Fin j)) hΦ
        (((s.contMDiffOn_param.contMDiffAt (s.isOpen_V.mem_nhds haV)).smul (I := I)
          contMDiffAt_const).mdifferentiableAt (n := ∞) (by simp) :
            MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin j)) J (fun a => s.param a • z) (s.proj 1))
        (eventually_of_mem (s.isOpen_V.mem_nhds haV) fun a ha =>
          hS _ (s.proj_param a ha).1.1 z hz) u
      rw [ha1, one_smul] at h1
      exact h1
    have h2 := LinearMap.finrank_range_add_finrank_ker L
    rw [LinearMap.range_eq_top.2 hLs, finrank_top] at h2
    have h3 := Submodule.finrank_mono hle
    rw [LinearMap.finrank_range_of_inj (f := O) (hinj z hz), finrank_euclideanSpace_fin] at h3
    omega
  refine ⟨finrank ℝ F - finrank ℝ E - j, hj ▸ hn, fun z hz => ?_⟩
  obtain ⟨d⟩ := Manifold.nonempty_sliceAt_fibre (k := j + (finrank ℝ F - finrank ℝ E - j))
    (by have := hn z hz; omega) hz hΦ (hreg z hz)
  obtain ⟨c, -, -, h0, hc0⟩ := Manifold.exists_orbitSlice_finite_stabiliser
    (m := finrank ℝ F - finrank ℝ E - j) (Set.isClosed_centralizer ({μ} : Set G)).isCompact
    hS s d hz (by simp only [finrank_euclideanSpace_fin]) (hinj z hz)
  exact ⟨c, 0, h0, hc0⟩

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space G] [CompactSpace G] [FiniteDimensional ℝ F]
  [J.Boundaryless] [T2Space M] [IsManifold J ∞ M] [LieGroup I ∞ G] in
/-- A two-form that vanishes on the orbit directions of a level set kills the orbits there. -/
theorem killsOrbits_of_level {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    (hΦ : ContMDiff J I ∞ Φ)
    (horb : ∀ x, Φ x = μ → ∀ (ξ : E) (v : TangentSpace J x), momentDeriv I J Φ x v = 0 →
      (ν x).toBilin (infinitesimalAt (G := G) I J x ξ) v = 0) :
    Manifold.KillsOrbits I J B (Subgroup.centralizer ({μ} : Set G)) (Φ ⁻¹' {μ}) ν := by
  intro a p w y ha hp hev ha1 hpy u v
  have hv := momentDeriv_velocity hΦ hp (hev.mono fun z hz => hz.2) v
  subst hpy
  exact (congrArg (fun t : F => (ν (p w) : F [⋀^Fin 2]→L[ℝ] ℝ)
    ![t, (mfderiv 𝓘(ℝ, B) J p w v : F)]) (mfderiv_smul_const_of_eq_one (p w) ha ha1 u)).trans
      (horb _ hev.self_of_nhds.2 _ _ hv)

/-- A smooth invariant two-form that vanishes on the orbit directions of a regular, locally free
level set induces the two-forms of an orbifold atlas of the reduced space. -/
theorem exists_isReducedAtlas (hν : Manifold.IsSmoothForm J ν)
    (hinv : ∀ g : G, Manifold.pullback J J (fun x : M => g • x) ν = ν)
    (hΦ : ContMDiff J I ∞ Φ) (hΦs : ∀ (g : G) (x : M), Φ (g • x) = g * Φ x * g⁻¹)
    (hreg : ∀ x, Φ x = μ → Surjective (mfderiv J I Φ x))
    (hfree : ∀ x, Φ x = μ → Injective (infinitesimalAt (G := G) I J x))
    (horb : ∀ x, Φ x = μ → ∀ (ξ : E) (v : TangentSpace J x), momentDeriv I J Φ x v = 0 →
      (ν x).toBilin (infinitesimalAt (G := G) I J x ξ) v = 0) :
    ∃ (n : ℕ) (𝒜 : Set (TopologicalOrbifold.Chart n (reducedSpace Φ μ)))
      (τ : (c : 𝒜) → (w : c.1.cover) → TangentSpace (𝓡 n) w [⋀^Fin 2]→L[ℝ] ℝ),
      IsReducedAtlas J Φ μ ν τ ∧ ((∃ x, Φ x = μ) → finrank ℝ F = finrank ℝ E +
        finrank ℝ (LinearMap.ker ((adjointEquiv I μ).toLinearMap - LinearMap.id)) + n) := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have : ContinuousSMul G M :=
    ⟨(ContMDiffSMul.contMDiff_smul (I := I) (I' := J) (n := ∞)).continuous⟩
  set Γ : Subgroup G := Subgroup.centralizer ({μ} : Set G) with hΓ
  have hΓc : IsCompact (Γ : Set G) := (Set.isClosed_centralizer _).isCompact
  let π : {x : M // Φ x = μ} → reducedSpace Φ μ := Quotient.mk _
  have hq : Manifold.IsOrbitMap J Γ (Φ ⁻¹' {μ}) π := isOrbitMap_reducedSpace (I := I) hΦs
  obtain ⟨n, hn, hsec⟩ := exists_orbifoldSection hΦ hΦs hreg hfree
  have hkill : Manifold.KillsOrbits I J (EuclideanSpace ℝ (Fin n)) Γ (Φ ⁻¹' {μ}) ν :=
    killsOrbits_of_level hΦ horb
  let f₀ : ∀ c : Manifold.OrbifoldSection I J (EuclideanSpace ℝ (Fin n)) Γ (Φ ⁻¹' {μ}),
      (c.chart hq).cover → {x : M // Φ x = μ} := fun c v =>
    ⟨c.param v, (c.proj_param v v.2).1.1⟩
  let 𝒜 : Set (TopologicalOrbifold.Chart n (reducedSpace Φ μ)) :=
    Set.range fun c : Manifold.OrbifoldSection I J (EuclideanSpace ℝ (Fin n))
      Γ (Φ ⁻¹' {μ}) => c.chart hq
  have hpc : ∀ (c : Manifold.OrbifoldSection I J (EuclideanSpace ℝ (Fin n)) Γ (Φ ⁻¹' {μ}))
      (v : c.cover), ContMDiffAt (𝓡 n) J ∞ c.param (v : EuclideanSpace ℝ (Fin n)) :=
    fun c v => c.contMDiffOn_param.contMDiffAt (c.isOpen_V.mem_nhds v.2)
  have hf₀ : ∀ c, ContMDiff (𝓡 n) J ∞ fun v => (f₀ c v).1 :=
    fun c v => contMDiffAt_subtype_iff.2 (hpc c v)
  have hcont : ∀ (p : EuclideanSpace ℝ (Fin n) → M) (V : Set (EuclideanSpace ℝ (Fin n))),
      IsOpen V → (∀ z ∈ V, ContMDiffAt (𝓡 n) J ∞ p z) →
      ContinuousOn (X := EuclideanSpace ℝ (Fin n))
        (Y := EuclideanSpace ℝ (Fin n) [⋀^Fin 2]→L[ℝ] ℝ)
        (Manifold.pullback (𝓡 n) J p ν) V := fun p V hV hp z hz =>
    ((contDiffAt_pullback hν (eventually_of_mem (hV.mem_nhds hz)
      fun y hy => hp y hy)).continuousAt).continuousWithinAt
  have hex : ∀ c ∈ 𝒜, ∃ τ : (w : c.cover) → TangentSpace (𝓡 n) w [⋀^Fin 2]→L[ℝ] ℝ,
      (∀ f : c.cover → {x : M // Φ x = μ}, ContMDiff (𝓡 n) J ∞ (fun v => (f v).1) →
        (∀ v, Quotient.mk _ (f v) = c.proj v) →
        τ = Manifold.pullback (𝓡 n) J (fun v => (f v).1) ν) ∧
      ∃ f : c.cover → {x : M // Φ x = μ}, ContMDiff (𝓡 n) J ∞ (fun v => (f v).1) ∧
        (∀ v, Quotient.mk _ (f v) = c.proj v) ∧ ∃ ρ : c.Γ →* Γ, Injective ρ ∧
          ∀ w w' g, g • (f w).1 = (f w').1 ↔ ∃ γ, ρ γ = g ∧ γ • w = w' := by
    rintro _ ⟨c, rfl⟩
    refine ⟨Manifold.pullback (𝓡 n) J (fun v => (f₀ c v).1) ν, fun f hf hfπ => ?_, f₀ c, hf₀ c,
      fun v => rfl, AdditionalLemmas.exists_chart_hom hq c⟩
    classical
    set p : EuclideanSpace ℝ (Fin n) → M :=
      fun z => if hz : z ∈ c.V then (f ⟨z, hz⟩).1 else c.param z with hp
    have hpf : (fun v : c.cover => p v) = fun v : c.cover => (f v).1 := by
      funext v
      rw [hp]
      exact dif_pos v.2
    have hps : ∀ v : c.cover, ContMDiffAt (𝓡 n) J ∞ p (v : EuclideanSpace ℝ (Fin n)) := fun v =>
      contMDiffAt_subtype_iff.1 (by rw [hpf]; exact hf v)
    refine funext fun v : c.cover => ?_
    have heq := c.pullback_eq_of_lift hkill (fun k _ => hinv k) hq.smul_mem
      c.isOpen_V subset_rfl (fun z hz => (hps ⟨z, hz⟩).contMDiffWithinAt)
      (fun z hz => by
        rw [congrFun hpf ⟨z, hz⟩]
        exact ⟨(f ⟨z, hz⟩).2, (hq.apply_eq_iff _ _).1 (hfπ ⟨z, hz⟩).symm⟩)
      (hcont p _ c.isOpen_V fun z hz => hps ⟨z, hz⟩)
      (hcont c.param _ c.isOpen_V fun z hz => hpc c ⟨z, hz⟩) v.2
    exact (pullback_opens ((hpc c v).mdifferentiableAt (by simp))).trans (heq.symm.trans
      ((pullback_opens ((hps v).mdifferentiableAt (by simp))).symm.trans
        (congrFun (congrArg (fun q : c.cover → M => Manifold.pullback (𝓡 n) J q ν) hpf) v)))
  have key : ∀ c (hc : c ∈ 𝒜) e (he : e ∈ 𝒜) (t : e.Transition c),
      ContMDiff (𝓡 n) (𝓡 n) ∞ t.lift →
      Manifold.pullback (𝓡 n) (𝓡 n) t.lift (hex c hc).choose = (hex e he).choose := by
    intro c hc e he t ht
    obtain ⟨hall, f, hf, hfπ, -⟩ := (hex c hc).choose_spec
    rw [hall f hf hfπ, pullback_pullback_opens hf ht]
    exact ((hex e he).choose_spec.1 (fun v => f (t.lift v)) (hf.comp ht) fun v =>
      (hfπ _).trans (t.proj_lift v)).symm
  refine ⟨n, 𝒜, fun c => (hex c c.2).choose, ⟨hq.t2Space hΓc, fun x => ?_, ?_, ?_, ?_,
    fun c hc => (hex c hc).choose_spec.2, fun c => (hex c c.2).choose_spec.1⟩,
    fun ⟨z, hz⟩ => hn z hz⟩
  · obtain ⟨z, rfl⟩ := hq.isQuotientMap.surjective x
    obtain ⟨c, v, hv, hcv⟩ := hsec z z.2
    exact ⟨_, ⟨c, rfl⟩, ⟨v, hv⟩, congrArg π (Subtype.ext hcv)⟩
  · rintro _ ⟨c, rfl⟩
    exact c.contMDiff_chart_smul hq
  · rintro _ hc _ hd _ hxc hxd
    obtain ⟨c, rfl⟩ := id hc
    obtain ⟨d, rfl⟩ := id hd
    obtain ⟨⟨v, hv⟩, rfl⟩ := hxc
    obtain ⟨⟨v', hv'⟩, hx⟩ := hxd
    obtain ⟨k, hk, hkv⟩ := (hq.apply_eq_iff _ _).1 hx.symm
    obtain ⟨N₁, hN₁, h₁⟩ := Manifold.OrbifoldSection.exists_transition hq c (one_mem Γ) hv hv
      (one_smul G _)
    obtain ⟨N₂, hN₂, h₂⟩ := Manifold.OrbifoldSection.exists_transition hq d hk hv hv' hkv
    obtain ⟨e, he, hve, heV, le, hle⟩ := c.exists_restrict hv (inter_mem hN₁ hN₂)
    obtain ⟨t₁, ht₁, ht₁'⟩ := h₁ e he hve (fun w hw => ⟨(heV hw).1, (heV hw).2.1⟩) le hle
    obtain ⟨t₂, ht₂, ht₂'⟩ := h₂ e he hve (fun w hw => ⟨(heV hw).1, (heV hw).2.2⟩) le hle
    exact ⟨_, ⟨e, rfl⟩, ⟨⟨v, hve⟩, congrArg π (Subtype.ext (congrFun he v))⟩, t₁, t₂,
      ⟨ht₁, ht₁', key _ hc _ ⟨e, rfl⟩ t₁ ht₁⟩, ht₂, ht₂', key _ hd _ ⟨e, rfl⟩ t₂ ht₂⟩
  · rintro _ ⟨c, rfl⟩ z hz
    exact exists_contMDiffOn_proj hq c hz

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space G] [CompactSpace G] [FiniteDimensional ℝ F]
  [J.Boundaryless] [T2Space M] [IsManifold J ∞ M] in
/-- The moment map condition for a positive form makes the action locally free at the regular
points of the moment map. -/
theorem injective_infinitesimalAt_of_moment (m : OrthogonalStructure I G)
    (hm : ∀ X, X ≠ 0 → 0 < m.form X X) {x : M} (hΦ : MDifferentiableAt J I Φ x)
    (hΦs : ∀ g : G, Φ (g • x) = g * Φ x * g⁻¹)
    (hmom : ∀ (ξ : E) (v : TangentSpace J x),
      (ν x).toBilin (infinitesimalAt (G := G) I J x ξ) v =
        2⁻¹ * m.bilin ξ (momentDeriv I J Φ x v + adjointEquiv I (Φ x) (momentDeriv I J Φ x v)))
    (hs : Surjective (mfderiv J I Φ x)) : Injective (infinitesimalAt (G := G) I J x) := by
  rw [injective_iff_map_eq_zero]
  intro ξ hξ
  have hfix : (adjointEquiv I (Φ x)).symm ξ - ξ = 0 := by
    rw [← momentDeriv_infinitesimalAt hΦ hΦs, hξ, map_zero]
  have hA : adjointEquiv I (Φ x) ξ = ξ :=
    ((adjointEquiv I (Φ x)).symm_apply_eq.1 (sub_eq_zero.1 hfix)).symm
  refine m.bilin_eq_zero hm ξ ?_
  obtain ⟨w, hw⟩ : ∃ w, momentDeriv I J Φ x w = ξ := (bijective_mfderiv_inv_mul (Φ x)).2.comp hs ξ
  have h1 := hmom ξ w
  rw [hξ, hw, hA, map_add, map_zero, LinearMap.zero_apply] at h1
  linarith

/-- With the moment map condition for a positive form, a regular value of the moment map has a
reduced atlas; neither the differential nor the kernel of the two-form matters. -/
theorem exists_isReducedAtlas_of_moment (m : OrthogonalStructure I G)
    (hm : ∀ X, X ≠ 0 → 0 < m.form X X) (hν : Manifold.IsSmoothForm J ν)
    (hinv : ∀ g : G, Manifold.pullback J J (fun x : M => g • x) ν = ν)
    (hΦ : ContMDiff J I ∞ Φ) (hΦs : ∀ (g : G) (x : M), Φ (g • x) = g * Φ x * g⁻¹)
    (hmom : ∀ (x : M) (ξ : E) (v : TangentSpace J x),
      (ν x).toBilin (infinitesimalAt (G := G) I J x ξ) v =
        2⁻¹ * m.bilin ξ (momentDeriv I J Φ x v + adjointEquiv I (Φ x) (momentDeriv I J Φ x v)))
    (hreg : Manifold.IsRegularValueOn J I Φ μ univ) :
    ∃ (n : ℕ) (𝒜 : Set (TopologicalOrbifold.Chart n (reducedSpace Φ μ)))
      (τ : (c : 𝒜) → (w : c.1.cover) → TangentSpace (𝓡 n) w [⋀^Fin 2]→L[ℝ] ℝ),
      IsReducedAtlas J Φ μ ν τ ∧ ((∃ x, Φ x = μ) → finrank ℝ F = finrank ℝ E +
        finrank ℝ (LinearMap.ker ((adjointEquiv I μ).toLinearMap - LinearMap.id)) + n) :=
  exists_isReducedAtlas hν hinv hΦ hΦs (fun x hx => (hreg x trivial hx).2)
    (fun x hx => injective_infinitesimalAt_of_moment m hm ((hΦ x).mdifferentiableAt (by simp))
      (fun g => hΦs g x) (hmom x) (hreg x trivial hx).2)
    fun x _ ξ v hv => by rw [hmom, hv, map_zero, add_zero, map_zero, mul_zero]

end FurtherNotions.ReducedAtlas

end
