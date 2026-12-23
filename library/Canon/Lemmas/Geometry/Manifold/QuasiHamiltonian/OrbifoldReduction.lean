/-
Reduction of quasi-Hamiltonian spaces at a regular value: a symplectic orbifold.
-/
import Canon.Geometry.Manifold.RegularValueOn
import Canon.Geometry.Orbifold.SymplecticAtlas
import Canon.Lemmas.Geometry.Manifold.QuasiHamiltonian.ConjugationOrbit
import Canon.Lemmas.Geometry.Manifold.QuasiHamiltonian.OrbifoldChartForm
import Canon.Lemmas.Geometry.Manifold.Slice.ChartSymmetry
import Canon.Lemmas.Geometry.Orbifold.SectionIsotropy
import Canon.Lemmas.Manifold.SubmersionDescent
import Canon.Lemmas.FurtherNotions.SmoothProjection

/-!
# Orbifold reduction

At a regular value of the moment map the action of the centraliser on the level set is locally
free, and the reduced space is a symplectic orbifold: the charts are the sections, and every
smooth lift of a chart to the level set pulls the two-form back to the form of the chart.

## Main results

* `LieGroup.isOrbitMap_reducedSpace`: the reduced space is a space of orbits.
* `LieGroup.IsQuasiHamiltonian.exists_symplecticForm_chart`: the form of a chart.
* `LieGroup.IsQuasiHamiltonian.exists_symplecticOrbifoldAtlas`: the reduced symplectic orbifold.
-/

open Set Function Filter Module
open scoped Manifold ContDiff Topology

universe u v w

noncomputable section

namespace LieGroup

variable {E H G : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [T2Space G] [CompactSpace G]
  {F K : Type w} {M : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace K] {J : ModelWithCorners ℝ F K} [J.Boundaryless] [TopologicalSpace M]
  [T2Space M] [ChartedSpace K M] [IsManifold J ∞ M] [MulAction G M]
  {m : OrthogonalStructure I G}
  {σ : (x : M) → TangentSpace J x [⋀^Fin 2]→L[ℝ] ℝ} {Φ : M → G} {μ : G}

omit [I.Boundaryless] [T2Space G] [CompactSpace G] [FiniteDimensional ℝ F] [J.Boundaryless]
  [T2Space M] [FiniteDimensional ℝ E] [LieGroup I ∞ G] [MulAction G M] [IsManifold J ∞ M] in
/-- Composing a family with a map of open sets of parameters pulls the pullback back. -/
theorem pullback_pullback_opens {n : ℕ} {U U' : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    {f : U → M} {t : U' → U} (hf : ContMDiff (𝓡 n) J ∞ f) (ht : ContMDiff (𝓡 n) (𝓡 n) ∞ t) :
    Manifold.pullback (𝓡 n) (𝓡 n) t (Manifold.pullback (𝓡 n) J f σ) =
      Manifold.pullback (𝓡 n) J (fun v => f (t v)) σ := by
  funext v
  refine ContinuousAlternatingMap.ext fun u => ?_
  rw [Manifold.pullback_apply, Manifold.pullback_apply, Manifold.pullback_apply]
  exact congrArg (σ _) (funext fun i => (mfderiv_comp_apply (g := f) v
    (hf.mdifferentiableAt (by simp)) (ht.mdifferentiableAt (by simp)) (u i)).symm)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [LieGroup I ∞ G] [T2Space G] [CompactSpace G]
  [FiniteDimensional ℝ F] [J.Boundaryless] [T2Space M] [IsManifold J ∞ M] in
/-- The reduced space at `μ` of a map that is equivariant for conjugation is the space of orbits of
the centraliser of `μ` on the level set. -/
theorem isOrbitMap_reducedSpace [ContMDiffSMul I J ∞ G M]
    (hΦ : ∀ (g : G) (x : M), Φ (g • x) = g * Φ x * g⁻¹) :
    Manifold.IsOrbitMap J (Subgroup.centralizer ({μ} : Set G)) (Φ ⁻¹' {μ})
      (Quotient.mk _ : {x : M // Φ x = μ} → reducedSpace Φ μ) := by
  refine ⟨fun g hg x hx => ?_, fun g _ => ContMDiffSMul.contMDiff_const_smul (I := I) g,
    isQuotientMap_quot_mk, fun z w => ?_⟩
  · show Φ (g • x) = μ
    rw [hΦ, show Φ x = μ from hx, Subgroup.mem_centralizer_singleton_iff.1 hg, mul_inv_cancel_right]
  · refine ⟨fun he => ?_, fun ⟨g, hg, hgw⟩ => (Quotient.sound
      (s := (MulAction.orbitRel (Subgroup.centralizer ({μ} : Set G)) M).comap
        (Subtype.val : {x : M // Φ x = μ} → M)) (a := w) (b := z) ⟨⟨g, hg⟩, hgw⟩).symm⟩
    obtain ⟨g, hg⟩ := Quotient.exact he.symm
    exact ⟨g.1, g.2, hg⟩

omit [I.Boundaryless] [CompactSpace G] [T2Space M] in
/-- The chart of a section of a regular level set carries one symplectic form, the pullback of
the two-form along every smooth lift; it has a lift that is a slice for the centraliser, transverse
to the orbits, and spans, with them, the level. -/
theorem IsQuasiHamiltonian.exists_symplecticForm_chart [ContMDiffSMul I J ∞ G M]
    (h : IsQuasiHamiltonian J m σ Φ) (hm : ∀ X, X ≠ 0 → 0 < m.form X X)
    (hq : Manifold.IsOrbitMap J (Subgroup.centralizer ({μ} : Set G)) (Φ ⁻¹' {μ})
      (Quotient.mk _ : {x : M // Φ x = μ} → reducedSpace Φ μ))
    (hreg : ∀ z : M, Φ z = μ → Surjective (mfderiv J I Φ z)) {j n : ℕ}
    (s : Manifold.SliceAt I (EuclideanSpace ℝ (Fin j))
      (Subgroup.centralizer ({μ} : Set G) : Set G) 1)
    (hn : ∀ z : M, Φ z = μ → finrank ℝ F = finrank ℝ E + j + n)
    (hker : ∀ ξ : E, adjointRep I μ ξ = ξ → ∃ u : EuclideanSpace ℝ (Fin j),
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin j)) I s.param (s.proj 1) u : E) = ξ)
    (c : Manifold.OrbifoldSection I J (EuclideanSpace ℝ (Fin n))
      (Subgroup.centralizer ({μ} : Set G)) (Φ ⁻¹' {μ})) :
    ∃ τ : SymplecticForm (𝓡 n) (c.chart hq).cover,
      (∀ f : (c.chart hq).cover → {x : M // Φ x = μ}, ContMDiff (𝓡 n) J ∞ (fun v => (f v).1) →
        (∀ v, Quotient.mk _ (f v) = (c.chart hq).proj v) →
        τ.toFun = Manifold.pullback (𝓡 n) J (fun v => (f v).1) σ) ∧
      ∃ f : (c.chart hq).cover → {x : M // Φ x = μ}, ContMDiff (𝓡 n) J ∞ (fun v => (f v).1) ∧
        (∀ v, Quotient.mk _ (f v) = (c.chart hq).proj v) ∧
        (∃ ρ : (c.chart hq).Γ →* Subgroup.centralizer ({μ} : Set G), Injective ρ ∧
          ∀ w w' g, g • (f w).1 = (f w').1 ↔ ∃ γ, ρ γ = g ∧ γ • w = w') ∧
        ∀ v, (∀ (b : EuclideanSpace ℝ (Fin n)) (ξ : E), adjointRep I μ ξ = ξ →
            infinitesimalAt (G := G) I J (f v).1 ξ =
              mfderiv (𝓡 n) J (fun v => (f v).1) v b → b = 0) ∧
          ∀ t : F, momentDeriv I J Φ (f v).1 t = 0 → ∃ (ξ : E) (b : EuclideanSpace ℝ (Fin n)),
            t = @id F (infinitesimalAt (G := G) I J (f v).1 ξ) +
              @id F (mfderiv (𝓡 n) J (fun v => (f v).1) v b) := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  let f₀ : c.cover → {x : M // Φ x = μ} := fun v => ⟨c.param v, (c.proj_param v v.2).1.1⟩
  have hpc : ∀ v : c.cover, ContMDiffAt (𝓡 n) J ∞ c.param (v : EuclideanSpace ℝ (Fin n)) :=
    fun v => c.contMDiffOn_param.contMDiffAt (c.isOpen_V.mem_nhds v.2)
  have hf₀ : ContMDiff (𝓡 n) J ∞ fun v : c.cover => (f₀ v).1 :=
    fun v => contMDiffAt_subtype_iff.2 (hpc v)
  have hd : ∀ (v : c.cover) (b : EuclideanSpace ℝ (Fin n)),
      (mfderiv (𝓡 n) J (fun v : c.cover => (f₀ v).1) v b : F) =
        mfderiv (𝓡 n) J c.param v.1 b := fun v b =>
    Manifold.mfderiv_comp_opens_val ((hpc v).mdifferentiableAt (by simp)) b
  obtain ⟨τ, hτ⟩ := Manifold.exists_symplecticForm
    (η := Manifold.pullback (𝓡 n) J (fun v : c.cover => (f₀ v).1) σ)
    (h.isSmoothForm.pullback hf₀) (by
      rw [Manifold.extDeriv_pullback h.isSmoothForm hf₀, h.extDeriv_eq]
      funext v
      refine ContinuousAlternatingMap.ext fun u => ?_
      rw [Manifold.pullback_apply]
      show -(Manifold.pullback J I Φ m.cartanThreeForm (c.param v.1)
        fun i => mfderiv (𝓡 n) J (fun v : c.cover => (f₀ v).1) v (u i)) = 0
      rw [neg_eq_zero, Manifold.pullback_apply]
      refine ContinuousAlternatingMap.map_coord_zero _ 0 ?_
      have hconst : (Φ ∘ fun v : c.cover => (f₀ v).1) = fun _ => μ := funext fun z => (f₀ z).2
      have h1 := mfderiv_comp_apply (g := Φ) v (h.contMDiff_momentMap.mdifferentiableAt (by simp))
        (hf₀.mdifferentiableAt (by simp)) (u 0)
      rw [hconst, mfderiv_const] at h1
      exact h1.symm)
    (by
      intro v b hb
      refine h.eq_zero_of_pullback_section s hm (hn _ (c.proj_param _ v.2).1.1) hker c v.2
        (hreg _ (c.proj_param _ v.2).1.1) fun b' => ?_
      refine Eq.trans ?_ (hb b')
      rw [Manifold.pullback_apply, Manifold.pullback_apply]
      exact congrArg (σ (c.param v.1)) (funext fun i => (hd v _).symm))
  refine ⟨τ, fun f hf hfπ => ?_, f₀, hf₀, fun v => rfl, AdditionalLemmas.exists_chart_hom hq c,
    fun v => ⟨fun b ξ hξ hξb => ?_, fun t ht => ?_⟩⟩
  · -- every lift gives the same form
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
    rw [hτ]
    have hcont : ∀ (p' : EuclideanSpace ℝ (Fin n) → M),
        (∀ v : c.cover, ContMDiffAt (𝓡 n) J ∞ p' (v : EuclideanSpace ℝ (Fin n))) →
        ContinuousOn (X := EuclideanSpace ℝ (Fin n)) 
          (Y := EuclideanSpace ℝ (Fin n) [⋀^Fin 2]→L[ℝ] ℝ)
          (Manifold.pullback (𝓡 n) J p' σ) c.V := fun p' hp' z hz =>
      ((contDiffAt_pullback h.isSmoothForm (eventually_of_mem (c.isOpen_V.mem_nhds hz)
        fun y hy => hp' ⟨y, hy⟩)).continuousAt).continuousWithinAt
    have heq := c.pullback_eq_of_lift (h.killsOrbits μ) (fun k _ => h.pullback_smul k) hq.smul_mem
      c.isOpen_V subset_rfl (fun z hz => (hps ⟨z, hz⟩).contMDiffWithinAt)
      (fun z hz => by
        rw [congrFun hpf ⟨z, hz⟩]
        exact ⟨(f ⟨z, hz⟩).2, (hq.apply_eq_iff _ _).1 (hfπ ⟨z, hz⟩).symm⟩)
      (hcont p hps) (hcont c.param hpc) v.2
    refine ContinuousAlternatingMap.ext fun u => ?_
    have heu := congrArg (fun L : EuclideanSpace ℝ (Fin n) [⋀^Fin 2]→L[ℝ] ℝ => L fun i => u i) heq
    rw [Manifold.pullback_apply]
    refine Eq.trans ?_ (heu.symm.trans ?_)
    · exact congrArg (σ (c.param v.1)) (funext fun i => hd v (u i))
    · have hdp : ∀ b : EuclideanSpace ℝ (Fin n), (mfderiv (𝓡 n) J (fun v : c.cover => (f v).1) v b
        : F) =
          mfderiv (𝓡 n) J p v.1 b := fun b => by
        rw [← hpf]
        exact Manifold.mfderiv_comp_opens_val ((hps v).mdifferentiableAt (by simp)) b
      show (σ (p v.1) : F [⋀^Fin 2]→L[ℝ] ℝ) (fun i => (mfderiv (𝓡 n) J p v.1 (u i) : F)) =
        (σ (f v).1 : F [⋀^Fin 2]→L[ℝ] ℝ)
          (fun i => (mfderiv (𝓡 n) J (fun v : c.cover => (f v).1) v (u i) : F))
      rw [congrFun hpf v]
      exact congrArg (σ (f v).1) (funext fun i => (hdp (u i)).symm)
  · exact h.eq_zero_of_eq_infinitesimalAt s hker c v.2 hξ (hξb.trans (hd v b))
  · obtain ⟨ξ, b, hsum⟩ :=
      h.exists_eq_add_of_momentDeriv_eq_zero (hn _ (c.proj_param _ v.2).1.1) c v.2
        (hreg _ (c.proj_param _ v.2).1.1) ht
    exact ⟨ξ, b, hsum.trans (congrArg (fun z : F => _ + z) (hd v b).symm)⟩

/-- At a regular value of the moment map, with a positive form, the reduced space is a symplectic
orbifold. The level set projects smoothly to the covers of the charts. Every smooth lift of a chart
pulls the two-form back to the form of the chart, and some lift is a slice for the centraliser,
transverse to the orbits, and spans, with them, the level. -/
theorem IsQuasiHamiltonian.exists_symplecticOrbifoldAtlas (h : IsQuasiHamiltonian J m σ Φ)
    (hm : ∀ X, X ≠ 0 → 0 < m.form X X) (hreg : Manifold.IsRegularValueOn J I Φ μ Set.univ) :
    ∃ (n : ℕ) (A : SymplecticOrbifoldAtlas n (reducedSpace Φ μ)), ∀ c (hc : c ∈ A.charts),
      (∀ z : {x : M // Φ x = μ}, Quotient.mk _ z ∈ c.domain →
        ∃ U ∈ 𝓝 z.1, ∃ s : M → c.cover, ContMDiffOn J (𝓡 n) ∞ s U ∧
          ∀ p : {x : M // Φ x = μ}, p.1 ∈ U → Quotient.mk _ p = c.proj (s p)) ∧
      (∀ f : c.cover → {x : M // Φ x = μ}, ContMDiff (𝓡 n) J ∞ (fun v => (f v).1) →
        (∀ v, Quotient.mk _ (f v) = c.proj v) →
        (A.form c hc).toFun = Manifold.pullback (𝓡 n) J (fun v => (f v).1) σ) ∧
      ∃ f : c.cover → {x : M // Φ x = μ}, ContMDiff (𝓡 n) J ∞ (fun v => (f v).1) ∧
        (∀ v, Quotient.mk _ (f v) = c.proj v) ∧
        (∃ ρ : c.Γ →* Subgroup.centralizer ({μ} : Set G), Injective ρ ∧
          ∀ w w' g, g • (f w).1 = (f w').1 ↔ ∃ γ, ρ γ = g ∧ γ • w = w') ∧
        ∀ v, (∀ (b : EuclideanSpace ℝ (Fin n)) (ξ : E), adjointRep I μ ξ = ξ →
            infinitesimalAt (G := G) I J (f v).1 ξ =
              mfderiv (𝓡 n) J (fun v => (f v).1) v b → b = 0) ∧
          ∀ t : F, momentDeriv I J Φ (f v).1 t = 0 → ∃ (ξ : E) (b : EuclideanSpace ℝ (Fin n)),
            t = @id F (infinitesimalAt (G := G) I J (f v).1 ξ) +
              @id F (mfderiv (𝓡 n) J (fun v => (f v).1) v b) := by
  classical
  have := h.contMDiffSMul
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have : ContinuousSMul G M :=
    ⟨(ContMDiffSMul.contMDiff_smul (I := I) (I' := J) (n := ∞)).continuous⟩
  set Γ : Subgroup G := Subgroup.centralizer ({μ} : Set G) with hΓ
  have hΓc : IsCompact (Γ : Set G) := (Set.isClosed_centralizer _).isCompact
  let π : {x : M // Φ x = μ} → reducedSpace Φ μ := Quotient.mk _
  have hq : Manifold.IsOrbitMap J Γ (Φ ⁻¹' {μ}) π :=
    isOrbitMap_reducedSpace (I := I) h.momentMap_smul
  have hsur : ∀ z : M, Φ z = μ → Surjective (mfderiv J I Φ z) := fun z hz =>
    (hreg z trivial hz).2
  obtain ⟨j, s, hker⟩ : ∃ (j : ℕ) (s : Manifold.SliceAt I (EuclideanSpace ℝ (Fin j)) (Γ : Set G) 1),
      ∀ ξ : E, (∃ u : EuclideanSpace ℝ (Fin j),
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin j)) I s.param (s.proj 1) u : E) = ξ) ↔
        adjointRep I μ ξ = ξ := by
    obtain ⟨s⟩ := nonempty_sliceAt_centralizer (I := I) μ rfl (one_mem Γ)
    refine ⟨_, s, fun ξ => ?_⟩
    exact (SetLike.ext_iff.1 (range_mfderiv_param_centralizer μ
      (finrank_euclideanSpace_fin (𝕜 := ℝ)).symm s) ξ).trans sub_eq_zero
  set n := finrank ℝ F - finrank ℝ E - j with hndef
  have hn : ∀ z : M, Φ z = μ → finrank ℝ F = finrank ℝ E + j + n := by
    intro z hz
    let L : F →ₗ[ℝ] E := momentDeriv I J Φ z
    let O : EuclideanSpace ℝ (Fin j) →ₗ[ℝ] F :=
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin j)) J (fun a => s.param a • z) (s.proj 1) :
        EuclideanSpace ℝ (Fin j) →L[ℝ] F).toLinearMap
    have hLs : Surjective L := (bijective_mfderiv_inv_mul (Φ z)).2.comp (hsur z hz)
    obtain ⟨haV, ha1⟩ := s.param_proj 1 ⟨one_mem Γ, s.mem_U⟩
    have hle : LinearMap.range O ≤ LinearMap.ker L := by
      rintro _ ⟨u, rfl⟩
      have h1 := momentDeriv_velocity (μ := μ) (B := EuclideanSpace ℝ (Fin j)) h.contMDiff_momentMap
        (((s.contMDiffOn_param.contMDiffAt (s.isOpen_V.mem_nhds haV)).smul (I := I)
          contMDiffAt_const).mdifferentiableAt (n := ∞) (by simp) :
            MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin j)) J (fun a => s.param a • z) (s.proj 1))
        (eventually_of_mem (s.isOpen_V.mem_nhds haV) fun a ha =>
          hq.smul_mem _ (s.proj_param a ha).1.1 z hz) u
      rw [ha1, one_smul] at h1
      exact h1
    have h2 := LinearMap.finrank_range_add_finrank_ker L
    rw [LinearMap.range_eq_top.2 hLs, finrank_top] at h2
    have h3 := Submodule.finrank_mono hle
    rw [LinearMap.finrank_range_of_inj (f := O) (h.injective_mfderiv_orbit s hm (hsur z hz)),
      finrank_euclideanSpace_fin] at h3
    omega
  have hex : ∀ c ∈ Set.range (fun c : Manifold.OrbifoldSection I J (EuclideanSpace ℝ (Fin n))
      Γ (Φ ⁻¹' {μ}) => c.chart hq), ∃ τ : SymplecticForm (𝓡 n) c.cover,
      (∀ f : c.cover → {x : M // Φ x = μ}, ContMDiff (𝓡 n) J ∞ (fun v => (f v).1) →
        (∀ v, Quotient.mk _ (f v) = c.proj v) →
        τ.toFun = Manifold.pullback (𝓡 n) J (fun v => (f v).1) σ) ∧
      ∃ f : c.cover → {x : M // Φ x = μ}, ContMDiff (𝓡 n) J ∞ (fun v => (f v).1) ∧
        (∀ v, Quotient.mk _ (f v) = c.proj v) ∧
        (∃ ρ : c.Γ →* Subgroup.centralizer ({μ} : Set G), Injective ρ ∧
          ∀ w w' g, g • (f w).1 = (f w').1 ↔ ∃ γ, ρ γ = g ∧ γ • w = w') ∧
        ∀ v, (∀ (b : EuclideanSpace ℝ (Fin n)) (ξ : E), adjointRep I μ ξ = ξ →
            infinitesimalAt (G := G) I J (f v).1 ξ =
              mfderiv (𝓡 n) J (fun v => (f v).1) v b → b = 0) ∧
          ∀ t : F, momentDeriv I J Φ (f v).1 t = 0 → ∃ (ξ : E) (b : EuclideanSpace ℝ (Fin n)),
            t = @id F (infinitesimalAt (G := G) I J (f v).1 ξ) +
              @id F (mfderiv (𝓡 n) J (fun v => (f v).1) v b) := by
    rintro _ ⟨c, rfl⟩
    exact h.exists_symplecticForm_chart hm hq hsur s hn (fun ξ hξ => (hker ξ).2 hξ) c
  have hsmul : ∀ c ∈ Set.range (fun c : Manifold.OrbifoldSection I J (EuclideanSpace ℝ (Fin n))
      Γ (Φ ⁻¹' {μ}) => c.chart hq), ∀ γ : c.Γ,
      ContMDiff (𝓡 n) (𝓡 n) ∞ fun v : c.cover => γ • v := by
    rintro _ ⟨c, rfl⟩
    exact c.contMDiff_chart_smul hq
  have hproj : ∀ c ∈ Set.range (fun c : Manifold.OrbifoldSection I J (EuclideanSpace ℝ (Fin n))
      Γ (Φ ⁻¹' {μ}) => c.chart hq), ∀ z : {x : M // Φ x = μ}, π z ∈ c.domain →
      ∃ U ∈ 𝓝 z.1, ∃ s : M → c.cover, ContMDiffOn J (𝓡 n) ∞ s U ∧
        ∀ p : {x : M // Φ x = μ}, p.1 ∈ U → π p = c.proj (s p) := by
    rintro _ ⟨c, rfl⟩ z hz
    exact FurtherNotions.ReducedAtlas.exists_contMDiffOn_proj hq c hz
  refine ⟨n, {
    t2Space := hq.t2Space hΓc
    charts := Set.range fun c : Manifold.OrbifoldSection I J (EuclideanSpace ℝ (Fin n))
      Γ (Φ ⁻¹' {μ}) => c.chart hq
    exists_mem_domain := fun x => by
      obtain ⟨z, rfl⟩ := hq.isQuotientMap.surjective x
      obtain ⟨c, v, hv, hvz⟩ := h.exists_orbifoldSection hm s (hn _ z.2) z.2 (hsur _ z.2)
      exact ⟨_, ⟨c, rfl⟩, ⟨v, hv⟩, congrArg π (Subtype.ext hvz)⟩
    form := fun c hc => (hex c hc).choose
    contMDiff_smul := hsmul
    pullback_smul := ?_
    compatible := ?_
    isotropy := by
      rintro _ ⟨c, rfl⟩ _ ⟨d, rfl⟩ v w h
      exact AdditionalLemmas.Orbifold.nonempty_stabilizer_chart_mulEquiv_chart hq c d v w h },
    fun c hc => ⟨hproj c hc, (hex c hc).choose_spec⟩⟩
  · intro c hc γ
    obtain ⟨hall, f, hf, hfπ, -⟩ := (hex c hc).choose_spec
    rw [hall f hf hfπ, pullback_pullback_opens hf (hsmul c hc γ)]
    refine (hall (fun v => f (γ • v)) (hf.comp (hsmul c hc γ)) fun v => ?_).symm.trans
      (hall f hf hfπ)
    rw [hfπ]
    show (c.φ.symm _).1 = (c.φ.symm _).1
    rw [Quotient.sound (show MulAction.orbitRel c.Γ c.cover (γ • v) v from ⟨γ, rfl⟩)]
  · rintro _ hc _ hd x hxc hxd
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
    have key : ∀ (d : TopologicalOrbifold.Chart n (reducedSpace Φ μ)) (hd)
        (t : (e.chart hq).Transition d),
        ContMDiff (𝓡 n) (𝓡 n) ∞ t.lift →
        Manifold.pullback (𝓡 n) (𝓡 n) t.lift (hex d hd).choose.toFun =
          (hex _ ⟨e, rfl⟩).choose.toFun := by
      intro d hd t ht
      obtain ⟨hall, f, hf, hfπ, -⟩ := (hex d hd).choose_spec
      rw [hall f hf hfπ, pullback_pullback_opens hf ht]
      exact ((hex _ ⟨e, rfl⟩).choose_spec.1 (fun v => f (t.lift v)) (hf.comp ht) fun v =>
        (hfπ _).trans (t.proj_lift v)).symm
    exact ⟨_, ⟨e, rfl⟩, ⟨⟨v, hve⟩, congrArg π (Subtype.ext (congrFun he v))⟩, t₁, t₂,
      ⟨ht₁, ht₁', key _ hc t₁ ht₁⟩, ht₂, ht₂', key _ hd t₂ ht₂⟩

end LieGroup
