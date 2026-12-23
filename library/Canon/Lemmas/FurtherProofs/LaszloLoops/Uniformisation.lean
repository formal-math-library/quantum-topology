/-
Riemann surfaces covered by the upper half-plane with the orbits of a marking as fibres.
-/
import Canon.Lemmas.ConformalBlock.Finiteness.GlobalTails
import Canon.Lemmas.RiemannSurface.InverseHolomorphic
import Canon.Lemmas.RiemannSurface.OpenMapping
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.Analytic
import Canon.QuantumRep.SUn.Vacua

/-!
# Uniformised surfaces

A map from the upper half-plane onto a Riemann surface, holomorphic and locally injective, with
the orbits of a marking as fibres, carries the coordinate `z - i` to a coordinate of the surface,
and the functions regular off the orbit of `i` to the functions holomorphic off one point.  So the
vacua of the marking are the forms killed by the functions on the surface.

## Main definitions

* `LaszloLoops.IsUniformisation`: such maps.

## Main results

* `LaszloLoops.IsUniformisation.exists_insertionData`: the point with the coordinate `z - i`.
* `LaszloLoops.IsUniformisation.exists_function`: functions on the half-plane as functions on the
  surface.
* `LaszloLoops.IsUniformisation.mem_vacuaFibre_iff`: the vacua.
-/

noncomputable section

open Set Filter Function
open scoped TensorProduct MatrixGroups Manifold ContDiff Topology
open CFT FlatConnection LieAlgebra QuantumRep.SUn UpperHalfPlane

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LaszloLoops

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]

/-- A holomorphic map that is injective on an open set of the plane is the inverse of a
coordinate there. -/
theorem exists_coordinate_of_injOn {P : ℂ → X} {V : Set ℂ} (hV : IsOpen V)
    (hP : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) P V) (hinj : InjOn P V) :
    ∃ e ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω X, e.target = V ∧ ∀ z, e.symm z = P z := by
  have hopen : ∀ W ⊆ V, IsOpen W → IsOpen (P '' W) := fun W hW hWo =>
    RiemannSurfaceOpenMapping.isOpen_image_of_mdifferentiableOn_of_injOn hWo (hP.mono hW)
      (hinj.mono hW)
  have hinv : InvOn (invFunOn P V) P V (P '' V) := hinj.bijOn_image.invOn_invFunOn
  have hmem : ∀ p ∈ P '' V, invFunOn P V p ∈ V := by
    rintro _ ⟨z, hz, rfl⟩
    rwa [hinv.1 hz]
  have hcont : ContinuousOn (invFunOn P V) (P '' V) := by
    refine (continuousOn_open_iff (hopen V le_rfl hV)).2 fun t ht => ?_
    rw [show P '' V ∩ invFunOn P V ⁻¹' t = P '' (V ∩ t) from ?_]
    · exact hopen _ inter_subset_left (hV.inter ht)
    ext p
    constructor
    · rintro ⟨hp, hpt⟩
      exact ⟨_, ⟨hmem p hp, hpt⟩, hinv.2 hp⟩
    · rintro ⟨z, ⟨hz, hzt⟩, rfl⟩
      exact ⟨mem_image_of_mem P hz, by rwa [mem_preimage, hinv.1 hz]⟩
  let e : OpenPartialHomeomorph X ℂ :=
    { toFun := invFunOn P V
      invFun := P
      source := P '' V
      target := V
      map_source' := hmem
      map_target' := fun z hz => mem_image_of_mem P hz
      left_inv' := hinv.2
      right_inv' := hinv.1
      open_source := hopen V le_rfl hV
      open_target := hV
      continuousOn_toFun := hcont
      continuousOn_invFun := hP.continuousOn }
  refine ⟨e, e.mem_maximalAtlas_of_contMDiffOn ?_ ?_, rfl, fun _ => rfl⟩
  · exact StableMappingClass.Moduli.contMDiffOn_omega_of_mdifferentiableOn e.open_source
      (RiemannSurfaceInverse.mdifferentiableOn_of_bijOn_of_invOn hV e.open_source hP
        hinj.bijOn_image hinv hcont)
  · exact StableMappingClass.Moduli.contMDiffOn_omega_of_mdifferentiableOn hV hP

variable {g : ℕ}

/-- The image of the marking keeps the orbit of `i`. -/
theorem smul_mem_markedOrbit_iff (h : SurfaceGroupExtension g →* SL(2, ℝ))
    (y : SurfaceGroupExtension g) (z : ℍ) :
    ((h y • z : ℍ) : ℂ) ∈ markedOrbit h ↔ (z : ℂ) ∈ markedOrbit h := by
  constructor
  · rintro ⟨y', hy'⟩
    exact ⟨y⁻¹ * y', by
      simp only [map_mul, map_inv, mul_smul, UpperHalfPlane.ext hy', inv_smul_smul]⟩
  · rintro ⟨y', hy'⟩
    exact ⟨y * y', by simp only [map_mul, mul_smul, UpperHalfPlane.ext hy']⟩

/-- On the upper half-plane `P` is a holomorphic and locally injective map onto the surface whose
fibres are the orbits of the image of `h`. -/
structure IsUniformisation (h : SurfaceGroupExtension g →* SL(2, ℝ)) (P : ℂ → X) : Prop where
  mdifferentiableAt : ∀ z : ℍ, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) P z
  injOn : ∀ z : ℍ, ∃ U ∈ 𝓝 (z : ℂ), InjOn P U
  surjective : ∀ p, ∃ z : ℍ, P z = p
  eq_iff : ∀ z z' : ℍ, P z = P z' ↔ ∃ y, h y • z = z'

namespace IsUniformisation

variable {h : SurfaceGroupExtension g →* SL(2, ℝ)} {P : ℂ → X}

/-- Round every point of the half-plane the map is the inverse of a coordinate. -/
theorem exists_coordinate (hP : IsUniformisation h P) (z : ℍ) :
    ∃ e ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω X, (0 : ℂ) ∈ e.target ∧
      (∀ s ∈ e.target, 0 < (z + s).im) ∧ ∀ s, e.symm s = P (z + s) := by
  obtain ⟨U, hU, hinj⟩ := hP.injOn z
  obtain ⟨V, hVU, hV, hzV⟩ := mem_nhds_iff.1 hU
  have hc : Continuous fun s : ℂ => (z : ℂ) + s := by fun_prop
  have hW : IsOpen ((fun s : ℂ => (z : ℂ) + s) ⁻¹' (V ∩ {w | 0 < w.im})) :=
    (hV.inter (isOpen_lt continuous_const Complex.continuous_im)).preimage hc
  obtain ⟨e, he, ht, hs⟩ := exists_coordinate_of_injOn (P := fun s => P (z + s)) hW
    (fun s hs => ((hP.mdifferentiableAt ⟨z + s, hs.2⟩).comp s
      ((differentiableAt_id.const_add (z : ℂ)).mdifferentiableAt)).mdifferentiableWithinAt)
    fun s hs t ht hst => add_left_cancel (hinj (hVU hs.1) (hVU ht.1) hst)
  refine ⟨e, he, ?_, fun s hs' => (ht ▸ hs').2, hs⟩
  rw [ht]
  exact ⟨by simpa using hzV, by simpa using z.im_pos⟩

/-- **The marked point of the surface with the coordinate `z - i`.** -/
theorem exists_insertionData (hP : IsUniformisation h P) (ι : Type*) [Unique ι] :
    ∃ Q : InsertionData X ι, Q.point default = P Complex.I ∧
      ∀ s, (Q.coord default).symm s = P (Complex.I + s) := by
  obtain ⟨e, he, h0, -, hs⟩ := hP.exists_coordinate UpperHalfPlane.I
  have hI : e.symm 0 = P Complex.I := by rw [hs, add_zero]; rfl
  refine ⟨⟨(⟨fun _ => P Complex.I, fun _ _ _ => Subsingleton.elim _ _⟩, fun _ => e),
    fun _ => ⟨he, ?_, ?_⟩⟩, rfl, hs⟩
  · change P Complex.I ∈ e.source
    rw [← hI]
    exact e.map_target h0
  · change e (P Complex.I) = 0
    rw [← hI, e.right_inv h0]

omit [RiemannSurface X] in
/-- The points over the marked point are those of the orbit of `i`. -/
theorem eq_iff_mem_markedOrbit (hP : IsUniformisation h P) (z : ℍ) :
    P z = P Complex.I ↔ (z : ℂ) ∈ markedOrbit h := by
  rw [show Complex.I = ((UpperHalfPlane.I : ℍ) : ℂ) from rfl, eq_comm, hP.eq_iff]
  exact ⟨fun ⟨y, hy⟩ => ⟨y, congrArg UpperHalfPlane.coe hy⟩,
    fun ⟨y, hy⟩ => ⟨y, UpperHalfPlane.ext hy⟩⟩

/-- A function regular off the orbit of `i` is invariant under the image of the marking. -/
theorem apply_smul (hc : h (SurfaceGroupExtension.centre g) = 1) {f : ℂ → ℂ}
    (hf : IsRegularOffOrbit h f) (y : SurfaceGroupExtension g) :
    ∀ z : ℍ, (z : ℂ) ∉ markedOrbit h → f ((h y • z : ℍ) : ℂ) = f z := by
  let S : Subgroup (SurfaceGroupExtension g) :=
    { carrier := {y | ∀ z : ℍ, (z : ℂ) ∉ markedOrbit h → f ((h y • z : ℍ) : ℂ) = f z}
      one_mem' := fun z _ => by simp
      mul_mem' := fun {a b} ha hb z hz => by
        rw [map_mul, mul_smul, ha _ fun hm => hz ((smul_mem_markedOrbit_iff h b z).1 hm), hb z hz]
      inv_mem' := fun {a} ha z hz => by
        simpa [map_inv] using
          (ha ((h a)⁻¹ • z) fun hm => hz ((smul_mem_markedOrbit_iff h a⁻¹ z).1
            (by simpa [map_inv] using hm))).symm }
  suffices S = ⊤ from (this ▸ Subgroup.mem_top y : y ∈ S)
  rw [eq_top_iff, ← PresentedGroup.closure_range_of, Subgroup.closure_le]
  rintro _ ⟨x | x, rfl⟩
  · intro z _
    rw [show h (PresentedGroup.of none) = 1 from hc, one_smul]
  · exact hf.2 x

/-- **Functions regular off the orbit of `i`** are functions on the surface, holomorphic off the
marked point. -/
theorem exists_function (hP : IsUniformisation h P)
    (hc : h (SurfaceGroupExtension.centre g) = 1) {f : ℂ → ℂ} (hf : IsRegularOffOrbit h f) :
    ∃ F : X → ℂ, (∀ p ≠ P Complex.I, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) F p) ∧
      ∀ z : ℍ, (z : ℂ) ∉ markedOrbit h → F (P z) = f z := by
  choose σ hσ using hP.surjective
  have hF : ∀ z : ℍ, (z : ℂ) ∉ markedOrbit h → f (σ (P z)) = f z := fun z hz => by
    obtain ⟨y, hy⟩ := (hP.eq_iff z (σ (P z))).1 (hσ (P z)).symm
    rw [← hy]
    exact apply_smul hc hf y z hz
  refine ⟨fun p => f (σ p), fun p hp => ?_, hF⟩
  obtain ⟨z, rfl⟩ := hP.surjective p
  obtain ⟨e, he, h0, him, hs⟩ := hP.exists_coordinate z
  have hez : e.symm 0 = P z := by rw [hs, add_zero]
  have hsrc : P z ∈ e.source := hez ▸ e.map_target h0
  have hz : (z : ℂ) ∉ markedOrbit h := fun hm => hp ((hP.eq_iff_mem_markedOrbit z).2 hm)
  have hd : DifferentiableAt ℂ f z := hf.1.differentiableAt <| by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).mem_nhds z.im_pos,
      (hP.mdifferentiableAt z).continuousAt.eventually_ne hp] with w hw hw'
    exact ⟨hw, fun hm => hw' ((hP.eq_iff_mem_markedOrbit ⟨w, hw⟩).2 hm)⟩
  have hep : e (P z) = 0 := by rw [← hez, e.right_inv h0]
  have hmd : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun q => f (z + e q)) (P z) := by
    refine MDifferentiableAt.comp (I' := 𝓘(ℂ)) (P z) (g := fun s => f (z + s)) ?_
      ((contMDiffOn_of_mem_maximalAtlas he).contMDiffAt
        (e.open_source.mem_nhds hsrc) |>.mdifferentiableAt (by simp))
    rw [hep]
    refine DifferentiableAt.mdifferentiableAt ?_
    exact DifferentiableAt.comp (0 : ℂ) (by rwa [add_zero]) (differentiableAt_id.const_add _)
  refine hmd.congr_of_eventuallyEq ?_
  filter_upwards [e.open_source.mem_nhds hsrc, eventually_ne_nhds hp] with q hq hqp
  have hq' : P (z + e q) = q := by rw [← hs, e.left_inv hq]
  have h1 := hF ⟨z + e q, him _ (e.map_source hq)⟩ fun hm =>
    hqp (hq'.symm.trans ((hP.eq_iff_mem_markedOrbit ⟨_, him _ (e.map_source hq)⟩).2 hm))
  change f (σ (P (z + e q))) = _ at h1
  rwa [hq'] at h1

omit [RiemannSurface X] in
/-- Near `i` only `i` lies in its orbit. -/
theorem eventually_notMem_markedOrbit (hP : IsUniformisation h P) :
    ∀ᶠ s in 𝓝[≠] (0 : ℂ), 0 < (Complex.I + s).im ∧ Complex.I + s ∉ markedOrbit h := by
  obtain ⟨U, hU, hinj⟩ := hP.injOn UpperHalfPlane.I
  have hcont : Continuous fun s : ℂ => Complex.I + s := by fun_prop
  have hc : Tendsto (fun s : ℂ => Complex.I + s) (𝓝 0) (𝓝 Complex.I) := by
    simpa using hcont.tendsto 0
  have him : ∀ᶠ w in 𝓝 Complex.I, 0 < w.im :=
    (isOpen_lt continuous_const Complex.continuous_im).mem_nhds (by simp)
  filter_upwards [self_mem_nhdsWithin, (hc.eventually him).filter_mono nhdsWithin_le_nhds,
    (hc.eventually hU).filter_mono nhdsWithin_le_nhds] with s hs hsi hsU
  refine ⟨hsi, fun hm => hs ?_⟩
  have h1 := (hP.eq_iff_mem_markedOrbit ⟨_, hsi⟩).2 hm
  simpa using hinj hsU (mem_of_mem_nhds hU) h1

variable {ι : Type*} [Unique ι] {Q : InsertionData X ι}

/-- **The expansions at the marked point**: those of the functions on the surface are those of the
functions regular off the orbit of `i`. -/
theorem mem_expansions_iff (hP : IsUniformisation h P)
    (hc : h (SurfaceGroupExtension.centre g) = 1) (hpt : Q.point default = P Complex.I)
    (hco : ∀ᶠ s in 𝓝 (0 : ℂ), (Q.coord default).symm s = P (Complex.I + s))
    (c : ι → LaurentSeries ℂ) :
    c ∈ Q.expansions ↔ ∃ f, IsRegularOffOrbit h f ∧
      (c default).IsExpansionAtZero fun s => f (Complex.I + s) := by
  constructor
  · rintro ⟨F, hF, hexp⟩
    refine ⟨F ∘ P, ⟨fun z hz => ?_, fun x z _ => ?_⟩, ?_⟩
    · have hne : P z ∉ range Q.point := by
        rintro ⟨i, hi⟩
        rw [Unique.eq_default i, hpt] at hi
        exact hz.2 ((hP.eq_iff_mem_markedOrbit ⟨z, hz.1⟩).1 hi.symm)
      exact ((hF _ hne).comp z
        (hP.mdifferentiableAt ⟨z, hz.1⟩)).differentiableAt.differentiableWithinAt
    · exact congrArg F ((hP.eq_iff _ _).2 ⟨PresentedGroup.of (some x), rfl⟩).symm
    · exact (hexp default).of_eventuallyEq (mem_nhdsWithin_of_mem_nhds (hco.mono fun s hs =>
        congrArg F hs))
  · rintro ⟨f, hf, hexp⟩
    obtain ⟨F, hF, hFf⟩ := hP.exists_function hc hf
    refine ⟨F, fun p hp => hF p fun hpI => hp ⟨default, hpt.trans hpI.symm⟩, fun i => ?_⟩
    rw [Unique.eq_default i]
    refine hexp.of_eventuallyEq ?_
    filter_upwards [hP.eventually_notMem_markedOrbit, hco.filter_mono nhdsWithin_le_nhds]
      with s hs hs'
    exact (hFf ⟨_, hs.1⟩ hs.2).symm.trans (congrArg F hs'.symm)

/-- **The vacua of the marking are the conformal blocks of the surface** with one point of
weight zero. -/
theorem mem_vacuaFibre_iff [Fintype ι] [DecidableEq ι] (hP : IsUniformisation h P)
    (hc : h (SurfaceGroupExtension.centre g) = 1) (hpt : Q.point default = P Complex.I)
    (hco : ∀ᶠ s in 𝓝 (0 : ℂ), (Q.coord default).symm s = P (Complex.I + s))
    {N : ℕ} (hN : 2 ≤ N) (K : ℕ) (φ : Module.Dual ℂ (vacuumModule hN K)) :
    φ ∈ vacuaFibre hN K h ↔
      φ ∘ₗ (PiTensorProduct.subsingletonEquiv (R := ℂ) (default : ι)).toLinearMap ∈
        (conformalRelations Q fun _ => vacuumRep hN K).dualAnnihilator := by
  set e := PiTensorProduct.subsingletonEquiv (R := ℂ) (s := fun _ : ι => vacuumModule hN K) default
  have hmap : ∀ (a : Module.End ℂ (vacuumModule hN K)) (v : ⨂[ℂ] _i : ι, vacuumModule hN K),
      e (PiTensorProduct.map (Function.update (fun _ => LinearMap.id) default a) v) = a (e v) := by
    intro a v
    induction v using PiTensorProduct.induction_on with
    | smul_tprod r u =>
      simp only [e, map_smul, PiTensorProduct.map_tprod,
        PiTensorProduct.subsingletonEquiv_apply_tprod, Function.update_self]
    | add x y hx hy => simp only [map_add, hx, hy]
  rw [Submodule.mem_dualAnnihilator, vacuaFibre, Submodule.mem_dualAnnihilator]
  have h1 : (∀ w ∈ vacuumRelations hN K h, φ w = 0) ↔ _ :=
    Submodule.span_le (p := LinearMap.ker φ)
  have h2 : (∀ w ∈ conformalRelations Q fun _ => vacuumRep hN K, (φ ∘ₗ e.toLinearMap) w = 0) ↔ _ :=
    Submodule.span_le (p := LinearMap.ker (φ ∘ₗ e.toLinearMap))
  rw [h1, h2]
  constructor
  · rintro hφ _ ⟨x, F, c, v, hF, hexp, rfl⟩
    obtain ⟨f, hf, hfc⟩ := (hP.mem_expansions_iff hc hpt hco c).1 ⟨F, hF, hexp⟩
    change φ (e _) = 0
    rw [Fintype.sum_unique, hmap]
    exact hφ ⟨x, f, c default, _, hf, hfc, rfl⟩
  · rintro hφ _ ⟨x, f, c, u, hf, hexp, rfl⟩
    obtain ⟨F, hF, hFc⟩ := (hP.mem_expansions_iff hc hpt hco fun _ => c).2 ⟨f, hf, hexp⟩
    have h3 : φ (e _) = 0 := hφ ⟨x, F, fun _ => c, e.symm u, hF, hFc, rfl⟩
    rwa [Fintype.sum_unique, hmap, e.apply_symm_apply] at h3

end IsUniformisation

end LaszloLoops
