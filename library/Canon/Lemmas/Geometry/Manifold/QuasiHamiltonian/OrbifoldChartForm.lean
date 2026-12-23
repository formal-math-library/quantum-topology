/-
The two-form of a quasi-Hamiltonian space on orbifold sections of a regular level set.
-/
import Canon.Lemmas.Geometry.Manifold.QuasiHamiltonian.LocallyFree
import Canon.Lemmas.Geometry.Manifold.Slice.FiniteStabiliser
import Canon.Lemmas.Geometry.Manifold.Slice.OrbifoldForm
import Canon.Lemmas.Geometry.Manifold.Slice.RegularFibre
import Canon.Lemmas.Manifold.DifferentialForm.Basic
import Canon.Lemmas.Manifold.DifferentialForm.Linear

/-!
# The reduced form at points with finite stabiliser

On a level set of the moment map of a quasi-Hamiltonian space the two-form pairs orbit directions
with tangent vectors to zero. At the regular
points there are orbifold sections of the orbits of the centraliser, and the two-form pulls back
to them as a symplectic form.

## Main results

* `LieGroup.IsQuasiHamiltonian.killsOrbits`: orbit directions pair to zero with level tangents.
* `LieGroup.IsQuasiHamiltonian.exists_orbifoldSection`: sections through regular points.
* `LieGroup.IsQuasiHamiltonian.contDiffAt_pullback`: pullbacks to families are smooth.
* `LieGroup.IsQuasiHamiltonian.exists_eq_add_of_momentDeriv_eq_zero`,
  `LieGroup.IsQuasiHamiltonian.eq_zero_of_eq_infinitesimalAt`: a section and the orbit directions
  are complementary in the level.
* `LieGroup.IsQuasiHamiltonian.eq_zero_of_pullback_section`: non-degeneracy on a section.
-/

open Set Function Filter Module
open scoped Manifold ContDiff Topology

universe u v w

noncomputable section

namespace LieGroup

variable {E H G : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {F K : Type w} {M : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace K]
  {J : ModelWithCorners ℝ F K} [TopologicalSpace M]
  [ChartedSpace K M] [IsManifold J ∞ M] [MulAction G M] [ContMDiffSMul I J ∞ G M]
  {m : OrthogonalStructure I G}
  {σ : (x : M) → TangentSpace J x [⋀^Fin 2]→L[ℝ] ℝ} {Φ : M → G} {μ : G}
  {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]

omit [IsManifold J ∞ M] [MulAction G M] [ContMDiffSMul I J ∞ G M] [FiniteDimensional ℝ E]
  [LieGroup I ∞ G] in
/-- The velocity of a family in a level set of `Φ` is killed by `θ ∘ dΦ`. -/
theorem momentDeriv_velocity (hΦ : ContMDiff J I ∞ Φ) {p : B → M} {w : B}
    (hp : MDifferentiableAt 𝓘(ℝ, B) J p w) (hev : ∀ᶠ z in 𝓝 w, Φ (p z) = μ) (u : B) :
    momentDeriv I J Φ (p w) (mfderiv 𝓘(ℝ, B) J p w u) = 0 := by
  have hev' : (Φ ∘ p) =ᶠ[𝓝 w] fun _ => μ := hev
  have h1 := mfderiv_comp_apply (g := Φ) w (hΦ.mdifferentiableAt (by simp)) hp u
  rw [hev'.mfderiv_eq, mfderiv_const] at h1
  exact (congrArg (mfderiv I I (fun h : G => (Φ (p w))⁻¹ * h) (Φ (p w))) h1.symm).trans
    (map_zero _)

omit [ContMDiffSMul I J ∞ G M] in
/-- Generating fields pair to zero with the kernel of `θ ∘ dΦ`. -/
theorem IsQuasiHamiltonian.toBilin_infinitesimalAt_eq_zero (h : IsQuasiHamiltonian J m σ Φ)
    {x : M} (ξ : E) {v : TangentSpace J x} (hv : momentDeriv I J Φ x v = 0) :
    (σ x).toBilin (infinitesimalAt (G := G) I J x ξ) v = 0 := by
  rw [h.moment x ξ v, hv, map_zero, add_zero, map_zero, mul_zero]

omit [IsManifold J ∞ M] [FiniteDimensional ℝ E] [LieGroup I ∞ G] in
/-- The velocity of a family of translates of a point at the identity is a generating field. -/
theorem mfderiv_smul_const_of_eq_one {a : B → G} {w : B} (y : M)
    (ha : MDifferentiableAt 𝓘(ℝ, B) I a w) (ha1 : a w = 1) (u : B) :
    (mfderiv 𝓘(ℝ, B) J (fun z => a z • y) w u : F) =
      infinitesimalAt (G := G) I J y (mfderiv 𝓘(ℝ, B) I a w u) :=
  mfderiv_comp_apply_of_eq (g := fun g : G => g • y) (f := a) w
    ((contMDiff_id.smul (I := I) contMDiff_const).mdifferentiableAt (n := ∞) (by simp)) ha ha1 u

variable (μ) in
/-- The two-form pairs orbit directions with tangents of a level set to zero. -/
theorem IsQuasiHamiltonian.killsOrbits (h : IsQuasiHamiltonian J m σ Φ) :
    Manifold.KillsOrbits I J B (Subgroup.centralizer ({μ} : Set G)) (Φ ⁻¹' {μ}) σ := by
  intro a p w y ha hp hev ha1 hpy u v
  have hv := momentDeriv_velocity h.contMDiff_momentMap hp (hev.mono fun z hz => hz.2) v
  subst hpy
  exact (congrArg (fun t : F => (σ (p w) : F [⋀^Fin 2]→L[ℝ] ℝ)
    ![t, (mfderiv 𝓘(ℝ, B) J p w v : F)]) (mfderiv_smul_const_of_eq_one (p w) ha ha1 u)).trans
      (h.toBilin_infinitesimalAt_eq_zero _ hv)

omit [FiniteDimensional ℝ E] [MulAction G M] [ContMDiffSMul I J ∞ G M] in
/-- The pullback of a smooth form to a smooth family is smooth. -/
theorem contDiffAt_pullback {k : ℕ} {η : (x : M) → TangentSpace J x [⋀^Fin k]→L[ℝ] ℝ}
    (hη : Manifold.IsSmoothForm J η) {p : B → M} {w : B}
    (hp : ∀ᶠ z in 𝓝 w, ContMDiffAt 𝓘(ℝ, B) J ∞ p z) :
    ContDiffAt ℝ ∞ (show B → B [⋀^Fin k]→L[ℝ] ℝ from Manifold.pullback 𝓘(ℝ, B) J p η) w := by
  have h1 := Manifold.contDiffWithinAt_formInChart_pullback hp (hη.contDiffWithinAt (p w))
  rw [Manifold.formInChart_modelSpace, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
    id_eq, modelWithCornersSelf_coe, range_id, contDiffWithinAt_univ] at h1
  exact h1

variable [FiniteDimensional ℝ F] [I.Boundaryless] [J.Boundaryless] [T2Space M]
  {j : ℕ} (s : Manifold.SliceAt I (EuclideanSpace ℝ (Fin j))
    (Subgroup.centralizer ({μ} : Set G) : Set G) 1)

omit [FiniteDimensional ℝ F] [J.Boundaryless] [T2Space M] [I.Boundaryless] in
/-- At a regular point the orbit map of the centraliser is an immersion. -/
theorem IsQuasiHamiltonian.injective_mfderiv_orbit (h : IsQuasiHamiltonian J m σ Φ)
    (hm : ∀ X, X ≠ 0 → 0 < m.form X X) {y : M} (hs : Surjective (mfderiv J I Φ y)) :
    Injective
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin j)) J (fun a => s.param a • y) (s.proj 1)) := by
  obtain ⟨haV, ha1⟩ := s.param_proj 1 ⟨one_mem _, s.mem_U⟩
  set a₀ := s.proj 1 with ha₀
  have hcd : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin j)) I s.param a₀ :=
    (s.contMDiffOn_param.contMDiffAt (s.isOpen_V.mem_nhds haV)).mdifferentiableAt (by simp)
  intro u u' huu
  have h2 := h.injective_infinitesimalAt hm hs
    ((mfderiv_smul_const_of_eq_one y hcd ha1 u).symm.trans
      (Eq.trans huu (mfderiv_smul_const_of_eq_one y hcd ha1 u')))
  have hpd : MDifferentiableAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin j)) s.proj (1 : G) :=
    (s.contMDiffOn_proj.contMDiffAt (s.isOpen_U.mem_nhds s.mem_U)).mdifferentiableAt (by simp)
  have hid : s.proj ∘ s.param =ᶠ[𝓝 a₀] id :=
    eventually_of_mem (s.isOpen_V.mem_nhds haV) fun a ha => (s.proj_param a ha).2
  have h3 : ∀ w, mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin j)) s.proj 1
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin j)) I s.param a₀ w) = w := fun w => by
    have h4 := mfderiv_comp_apply_of_eq a₀ hpd hcd ha1 w
    rw [hid.mfderiv_eq, mfderiv_id] at h4
    exact h4.symm
  rw [← h3 u, h2, h3 u']

omit [I.Boundaryless] in
/-- Through every regular point of a level set goes an orbifold section of the orbits of the
centraliser. -/
theorem IsQuasiHamiltonian.exists_orbifoldSection [T2Space G] [CompactSpace G]
    (h : IsQuasiHamiltonian J m σ Φ) (hm : ∀ X, X ≠ 0 → 0 < m.form X X) {n : ℕ}
    (s : Manifold.SliceAt I (EuclideanSpace ℝ (Fin j))
      (Subgroup.centralizer ({μ} : Set G) : Set G) 1)
    (hn : finrank ℝ F = finrank ℝ E + j + n) {y : M} (hy : Φ y = μ)
    (hs : Surjective (mfderiv J I Φ y)) :
    ∃ c : Manifold.OrbifoldSection I J (EuclideanSpace ℝ (Fin n))
        (Subgroup.centralizer ({μ} : Set G)) (Φ ⁻¹' {μ}),
      ∃ v ∈ c.V, c.param v = y := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have hc : IsCompact (Subgroup.centralizer ({μ} : Set G) : Set G) :=
    (Set.isClosed_centralizer _).isCompact
  have hS : ∀ g ∈ Subgroup.centralizer ({μ} : Set G), ∀ x ∈ Φ ⁻¹' {μ}, g • x ∈ Φ ⁻¹' {μ} := by
    intro g hg x hx
    show Φ (g • x) = μ
    rw [h.momentMap_smul, show Φ x = μ from hx, Subgroup.mem_centralizer_singleton_iff.1 hg,
      mul_inv_cancel_right]
  obtain ⟨d⟩ := Manifold.nonempty_sliceAt_fibre (k := j + n) (by omega) hy h.contMDiff_momentMap hs
  obtain ⟨c, -, -, h0, hc0⟩ := Manifold.exists_orbitSlice_finite_stabiliser (m := n) hc hS s d hy
    (by simp only [finrank_euclideanSpace_fin]) (h.injective_mfderiv_orbit s hm hs)
  exact ⟨c, 0, h0, hc0⟩

omit [I.Boundaryless] [T2Space M] in
/-- At a regular point of a section, a vector killed by `θ ∘ dΦ` is the sum of an orbit direction
and a velocity of the section. -/
theorem IsQuasiHamiltonian.exists_eq_add_of_momentDeriv_eq_zero (h : IsQuasiHamiltonian J m σ Φ)
    {n : ℕ} (hn : finrank ℝ F = finrank ℝ E + j + n)
    (c : Manifold.OrbifoldSection I J B (Subgroup.centralizer ({μ} : Set G)) (Φ ⁻¹' {μ}))
    {w : B} (hw : w ∈ c.V) (hs : Surjective (mfderiv J I Φ (c.param w))) {t : F}
    (ht : momentDeriv I J Φ (c.param w) t = 0) :
    ∃ (ξ : E) (v : B), t = @id F (infinitesimalAt (G := G) I J (c.param w) ξ) +
      @id F (mfderiv 𝓘(ℝ, B) J c.param w v) := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  set y := c.param w with hy
  obtain ⟨⟨hyS, hyU⟩, hpy, hshift⟩ := c.proj_param w hw
  have hpd : MDifferentiableAt 𝓘(ℝ, B) J c.param w :=
    (c.contMDiffOn_param.contMDiffAt (c.isOpen_V.mem_nhds hw)).mdifferentiableAt (by simp)
  let P : B → F := fun v => (mfderiv 𝓘(ℝ, B) J c.param w v : F)
  -- the tangent space of the level set: orbit directions and the section
  obtain ⟨e⟩ := Manifold.nonempty_sliceAt_fibre (k := j + n) (by omega) hyS h.contMDiff_momentMap hs
  obtain ⟨heV, hey⟩ := e.param_proj y ⟨hyS, e.mem_U⟩
  set a₀ := e.proj y with ha₀
  have hed : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (j + n))) J e.param a₀ :=
    (e.contMDiffOn_param.contMDiffAt (e.isOpen_V.mem_nhds heV)).mdifferentiableAt (by simp)
  have hrange : ∀ t : F, momentDeriv I J Φ y t = 0 → ∃ u : EuclideanSpace ℝ (Fin (j + n)),
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (j + n))) J e.param a₀ u : F) = t := by
    let D : EuclideanSpace ℝ (Fin (j + n)) →ₗ[ℝ] F :=
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (j + n))) J e.param a₀ :
        EuclideanSpace ℝ (Fin (j + n)) →L[ℝ] F).toLinearMap
    let L : F →ₗ[ℝ] E := momentDeriv I J Φ y
    have hLs : Surjective L := (bijective_mfderiv_inv_mul (Φ y)).2.comp hs
    have hDi : Injective D := by
      have hed' : MDifferentiableAt J 𝓘(ℝ, EuclideanSpace ℝ (Fin (j + n))) e.proj (e.param a₀) :=
        (e.contMDiffOn_proj.contMDiffAt
          (e.isOpen_U.mem_nhds (by rw [hey]; exact e.mem_U))).mdifferentiableAt (by simp)
      have hid : e.proj ∘ e.param =ᶠ[𝓝 a₀] id :=
        eventually_of_mem (e.isOpen_V.mem_nhds heV) fun z hz => (e.proj_param z hz).2
      refine fun u u' huu => ?_
      have h1 := mfderiv_comp a₀ hed' hed
      rw [hid.mfderiv_eq, mfderiv_id] at h1
      exact (DFunLike.congr_fun h1 u).trans
        ((congrArg (mfderiv J 𝓘(ℝ, EuclideanSpace ℝ (Fin (j + n))) e.proj (e.param a₀)) huu).trans
          (DFunLike.congr_fun h1 u').symm)
    have hle : LinearMap.range D ≤ LinearMap.ker L := by
      rintro _ ⟨u, rfl⟩
      have h1 := momentDeriv_velocity h.contMDiff_momentMap hed
        (eventually_of_mem (e.isOpen_V.mem_nhds heV) fun z hz => (e.proj_param z hz).1.1) u
      rw [hey] at h1
      exact h1
    have h2 := LinearMap.finrank_range_add_finrank_ker L
    rw [LinearMap.range_eq_top.2 hLs, finrank_top] at h2
    have heq := Submodule.eq_of_le_of_finrank_eq hle (by
      rw [LinearMap.finrank_range_of_inj hDi, finrank_euclideanSpace_fin]; omega)
    intro t ht
    exact heq.ge (LinearMap.mem_ker.2 ht)
  obtain ⟨u, rfl⟩ := hrange t ht
  set p := fun z => c.param (c.proj (e.param z)) with hp
  set g := fun z => c.shift (e.param z) with hg
  have hnear : ∀ᶠ z in 𝓝 a₀, z ∈ e.V ∧ e.param z ∈ c.U :=
    (e.isOpen_V.eventually_mem heV).and (hed.continuousAt.preimage_mem_nhds
      (c.isOpen_U.mem_nhds (by rw [hey]; exact hyU)))
  have hev : e.param =ᶠ[𝓝 a₀] fun z => g z • p z := hnear.mono fun z hz =>
    (c.shift_smul_param _ ⟨(e.proj_param z hz.1).1.1, hz.2⟩).2.2.symm
  have hgd : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (j + n))) I g a₀ :=
    ((c.contMDiffOn_shift.contMDiffAt (c.isOpen_U.mem_nhds (by rw [hey]; exact hyU))).comp a₀
      (e.contMDiffOn_param.contMDiffAt (e.isOpen_V.mem_nhds heV))).mdifferentiableAt (by simp)
  have hqd : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (j + n))) 𝓘(ℝ, B)
      (fun z => c.proj (e.param z)) a₀ :=
    ((c.contMDiffOn_proj.contMDiffAt (c.isOpen_U.mem_nhds (by rw [hey]; exact hyU))).comp a₀
      (e.contMDiffOn_param.contMDiffAt (e.isOpen_V.mem_nhds heV))).mdifferentiableAt (by simp)
  have hq₀ : c.proj (e.param a₀) = w := by rw [hey, hpy]
  have hpd' : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (j + n))) J p a₀ :=
    MDifferentiableAt.comp (g := c.param) a₀ (by rw [hq₀]; exact hpd) hqd
  have hg1 : g a₀ = 1 := by rw [hg]; exact (congrArg c.shift hey).trans hshift
  have hp₀ : p a₀ = y := by rw [hp]; exact congrArg c.param hq₀
  obtain ⟨ξ, v, hsum⟩ : ∃ (ξ : E) (v : B),
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (j + n))) J e.param a₀ u : F) =
        @id F (infinitesimalAt (G := G) I J y ξ) + P v := by
    refine ⟨mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (j + n))) I (fun z => g z * (g a₀)⁻¹) a₀ u,
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (j + n))) 𝓘(ℝ, B) (fun z => c.proj (e.param z)) a₀ u,
      ?_⟩
    rw [hev.mfderiv_eq]
    refine (Manifold.mfderiv_smul_eq_add (I := I) hgd hpd' u).trans
      (congrArg₂ (fun s t : F => s + t) ?_ ?_)
    · have had : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (j + n))) I
          (fun z => g z * (g a₀)⁻¹) a₀ :=
        ((contMDiff_id.mul (contMDiff_const (c := (g a₀)⁻¹))).mdifferentiableAt (n := ∞)
          (by simp)).comp a₀ hgd
      rw [show g a₀ • p a₀ = y by rw [hg1, hp₀, one_smul]]
      exact mfderiv_smul_const_of_eq_one y had (mul_inv_cancel _) u
    · rw [show (fun z => g a₀ • p z) = c.param ∘ fun z => c.proj (e.param z) from
        funext fun z => (congrArg (· • p z) hg1).trans (one_smul G _)]
      exact mfderiv_comp_apply_of_eq (g := c.param) a₀ hpd hqd hq₀ u
  exact ⟨ξ, v, hsum⟩

omit [I.Boundaryless] [T2Space M] [FiniteDimensional ℝ F] [J.Boundaryless] in
/-- A section is transverse to the orbits of the centraliser. -/
theorem IsQuasiHamiltonian.eq_zero_of_eq_infinitesimalAt (h : IsQuasiHamiltonian J m σ Φ)
    (hker : ∀ ξ : E, adjointRep I μ ξ = ξ → ∃ u : EuclideanSpace ℝ (Fin j),
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin j)) I s.param (s.proj 1) u : E) = ξ)
    (c : Manifold.OrbifoldSection I J B (Subgroup.centralizer ({μ} : Set G)) (Φ ⁻¹' {μ}))
    {w : B} (hw : w ∈ c.V) {b : B} {ξ : E} (hξ : adjointRep I μ ξ = ξ)
    (hξb : infinitesimalAt (G := G) I J (c.param w) ξ = mfderiv 𝓘(ℝ, B) J c.param w b) :
    b = 0 := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  set y := c.param w with hy
  obtain ⟨⟨hyS, hyU⟩, hpy, hshift⟩ := c.proj_param w hw
  have hpd : MDifferentiableAt 𝓘(ℝ, B) J c.param w :=
    (c.contMDiffOn_param.contMDiffAt (c.isOpen_V.mem_nhds hw)).mdifferentiableAt (by simp)
  have : ContinuousSMul G M :=
    ⟨(ContMDiffSMul.contMDiff_smul (I := I) (I' := J) (n := ∞)).continuous⟩
  have hprd : MDifferentiableAt J 𝓘(ℝ, B) c.proj y :=
    (c.contMDiffOn_proj.contMDiffAt (c.isOpen_U.mem_nhds hyU)).mdifferentiableAt (by simp)
  let P : B → F := fun v => (mfderiv 𝓘(ℝ, B) J c.param w v : F)
  have hP : ∀ v, mfderiv J 𝓘(ℝ, B) c.proj y (P v) = v := fun v => by
    have hid : c.proj ∘ c.param =ᶠ[𝓝 w] id :=
      eventually_of_mem (c.isOpen_V.mem_nhds hw) fun z hz => (c.proj_param z hz).2.1
    have h1 := mfderiv_comp_apply (g := c.proj) w hprd hpd v
    rw [hid.mfderiv_eq, mfderiv_id] at h1
    exact h1.symm
  obtain ⟨u, hu⟩ := hker ξ hξ
  obtain ⟨hsV, hs1⟩ := s.param_proj 1 ⟨one_mem _, s.mem_U⟩
  have hsd : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin j)) I s.param (s.proj 1) :=
    (s.contMDiffOn_param.contMDiffAt (s.isOpen_V.mem_nhds hsV)).mdifferentiableAt (by simp)
  have hconst : (c.proj ∘ fun a => s.param a • y) =ᶠ[𝓝 (s.proj 1)] fun _ => w := by
    have h1 : ∀ᶠ a in 𝓝 (s.proj 1), s.param a ∈ Subgroup.centralizer ({μ} : Set G) →
        c.proj (s.param a • y) = w :=
      hsd.continuousAt.eventually (hs1.symm ▸ c.apply_proj_orbit (fun g hg x hx => by
        show Φ (g • x) = μ
        rw [h.momentMap_smul, show Φ x = μ from hx, Subgroup.mem_centralizer_singleton_iff.1 hg,
          mul_inv_cancel_right]) hw)
    filter_upwards [h1, s.isOpen_V.eventually_mem hsV] with a ha hav
    exact ha (s.proj_param a hav).1.1
  have hod : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin j)) J (fun a => s.param a • y)
      (s.proj 1) :=
    ((s.contMDiffOn_param.contMDiffAt (s.isOpen_V.mem_nhds hsV)).smul (I := I)
      contMDiffAt_const).mdifferentiableAt (by simp)
  have h4 := mfderiv_comp_apply_of_eq (g := c.proj) (s.proj 1) hprd hod
    (by simp only [hs1, one_smul]) u
  rw [hconst.mfderiv_eq, mfderiv_const] at h4
  rw [← hP b, show P b = _ from hξb.symm, ← hu]
  refine Eq.trans ?_ h4.symm
  exact congrArg (mfderiv J 𝓘(ℝ, B) c.proj y) (mfderiv_smul_const_of_eq_one y hsd hs1 u).symm


omit [I.Boundaryless] [T2Space M] in
/-- The pullback of the two-form to a section of a regular level set is non-degenerate. -/
theorem IsQuasiHamiltonian.eq_zero_of_pullback_section (h : IsQuasiHamiltonian J m σ Φ)
    (hm : ∀ X, X ≠ 0 → 0 < m.form X X) {n : ℕ}
    (hn : finrank ℝ F = finrank ℝ E + j + n)
    (hker : ∀ ξ : E, adjointRep I μ ξ = ξ → ∃ u : EuclideanSpace ℝ (Fin j),
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin j)) I s.param (s.proj 1) u : E) = ξ)
    (c : Manifold.OrbifoldSection I J B (Subgroup.centralizer ({μ} : Set G)) (Φ ⁻¹' {μ}))
    {w : B} (hw : w ∈ c.V) (hs : Surjective (mfderiv J I Φ (c.param w))) {b : B}
    (hb : ∀ b', Manifold.pullback 𝓘(ℝ, B) J c.param σ w ![b, b'] = 0) : b = 0 := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  set y := c.param w with hy
  obtain ⟨⟨hyS, -⟩, -, -⟩ := c.proj_param w hw
  have hpd : MDifferentiableAt 𝓘(ℝ, B) J c.param w :=
    (c.contMDiffOn_param.contMDiffAt (c.isOpen_V.mem_nhds hw)).mdifferentiableAt (by simp)
  let P : B → F := fun v => (mfderiv 𝓘(ℝ, B) J c.param w v : F)
  have hPmom : ∀ v, momentDeriv I J Φ y (P v) = 0 := momentDeriv_velocity h.contMDiff_momentMap
    hpd (eventually_of_mem (c.isOpen_V.mem_nhds hw) fun z hz => (c.proj_param z hz).1.1)
  have hlevel : ∀ t : F, momentDeriv I J Φ y t = 0 → (σ y).toBilin (P b) t = 0 := by
    intro t ht
    obtain ⟨ξ, v, hsum⟩ := h.exists_eq_add_of_momentDeriv_eq_zero hn c hw hs ht
    refine ((congrArg ((σ y).toBilin (P b)) hsum).trans (map_add _ _ _)).trans ?_
    have h1 : (σ y).toBilin (P b) (P v) = 0 := by
      have h2 := hb v
      rw [Manifold.pullback_apply] at h2
      refine Eq.trans ?_ h2
      exact congrArg (σ y) (funext fun i => by fin_cases i <;> rfl)
    have h3 : (σ y).toBilin (P b) (infinitesimalAt (G := G) I J y ξ) = 0 := by
      rw [← (σ y).isAlt_toBilin.neg]
      exact neg_eq_zero.2 (h.toBilin_infinitesimalAt_eq_zero ξ (hPmom b))
    exact (congrArg₂ (· + ·) h3 h1).trans (add_zero 0)
  -- a level vector killed by the form is an orbit direction of the centraliser
  obtain ⟨ξ, hξ, hξb⟩ := (QuasiHamiltonian.levelKer_iff (m.bilin_eq_zero hm)
    (m.bilin_adjointEquiv (Φ y)) (σ y).isAlt_toBilin (h.moment y)
    (momentDeriv_infinitesimalAt ((h.contMDiff_momentMap _).mdifferentiableAt (by simp))
      fun g => h.momentMap_smul g y)
    (fun u hu => (h.kernel y u).1 hu) _).1 ⟨hPmom b, hlevel⟩
  rw [adjointEquiv_apply, show Φ y = μ from hyS] at hξ
  exact h.eq_zero_of_eq_infinitesimalAt s hker c hw hξ hξb

end LieGroup
