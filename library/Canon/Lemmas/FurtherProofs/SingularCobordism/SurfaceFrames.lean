/-
Parallel frames of the adjoint bundle of a model connection near the surface and the sheet.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Atlas.CoverRoots
import Canon.Lemmas.FurtherProofs.SingularCobordism.Holonomy
import Canon.Lemmas.FurtherProofs.SingularCobordism.LocalFrames

/-!
# Parallel frames near the surface and the sheet of a cobordism

A model connection over `ℝ × S³` is flat near the surface and the sheet.  On the double cover which
is branched along the surface its adjoint bundle has parallel frames near all points over them.

## Main results

* `FurtherProofs.Orbifold.exists_isDiscChart_of_mem_sheet`: discs across the sheet.
* `FurtherProofs.Orbifold.exists_isDiscChart_of_mem_surface`: discs across the surface.
* `FurtherProofs.Orbifold.hasAdjointFrames_of_mem_sheet`: frames near the sheet.
* `FurtherProofs.Orbifold.hasAdjointFrames_of_mem_surface`: frames near the surface.
-/

open scoped ContDiff Quaternion Topology
open Set Filter Function SingularInstanton Manifold
open Metric (sphere)
open FurtherProofs.InstantonKnot (HasAdjointFrames IsDiscChart cylinderForm
  hasAdjointFrames_of_codimension_two)

noncomputable section

namespace FurtherProofs.Orbifold

attribute [local instance] fact_finrank_four

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  {π : N → ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
  {D : Set (ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} {y : N} {A : PairPath}
  {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]
  {Φ : PartialDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, T))
    (ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (ℂ × T) ∞}
  {f : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℂ}
  {t : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → T} {w : N → ℂ} {m : ℕ}

/-- Discs in coordinates are smooth. -/
private theorem contMDiffAt_disc {z : ℂ} {s : T} (h : (z, s) ∈ Φ.target) :
    ContMDiffAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ (fun z : ℂ => Φ.symm (z, s)) z :=
  (Φ.contMDiffOn_invFun.contMDiffAt (Φ.open_target.mem_nhds h)).comp z
    (contMDiffAt_id.prodMk contMDiffAt_const)

private theorem eventually_mem_target {s : T} (h : (0, s) ∈ Φ.target) :
    ∀ᶠ z : ℂ in 𝓝 0, (z, s) ∈ Φ.target :=
  (Continuous.prodMk_left s).continuousAt.eventually (Φ.open_target.mem_nhds h)

private theorem eventually_contDiffAt_disc {s : T} (h : (0, s) ∈ Φ.target) :
    ∀ᶠ z in 𝓝 (0 : ℂ), ContDiffAt ℝ ∞ (fun z => cylinderPoint (Φ.symm (z, s))) z :=
  (eventually_mem_target h).mono fun z hz =>
    (contMDiff_cylinderPoint.contMDiffAt.comp z (contMDiffAt_disc hz)).contDiffAt

/-- **Discs across the zeros of a function** on a cover on which the function has a root `w` of the
degree `m`, from discs in the coordinates `Φ`. -/
private theorem exists_isDiscChart (hm : m ≠ 0) (hπ : Continuous π)
    (hΦ : EqOn (fun z => (f z, t z)) Φ Φ.source) (hy : π y ∈ Φ.source) (h0 : f (π y) = 0)
    (hw : ∀ᶠ u in 𝓝 y, w u ^ m = f (π u))
    (hl : IsLocalDiffeomorphAt I (𝓘(ℝ, ℂ).prod 𝓘(ℝ, T)) ∞ (fun u => (w u, t (π u))) y)
    {Q : N → Prop} (hQ : ∀ᶠ u in 𝓝 y, Q u) {l : Filter ℍ[ℝ]}
    (hol : ∀ ε > 0, ∃ s, ‖s - t (π y)‖ < ε ∧ (∀ᶠ z in 𝓝[≠] (0 : ℂ), Φ.symm (z, s) ∈ D) ∧
      Tendsto (fun ρ : ℝ => holonomyCylinder A fun τ => cylinderPoint
        (Φ.symm (ρ * Complex.exp (τ * Complex.I), s))) (𝓝[>] 0) l) :
    ∃ e : OpenPartialHomeomorph N (T × ℂ), IsDiscChart A (cylinderPoint ∘ π) (π ⁻¹' D) m l e
      (fun s z => cylinderPoint (Φ.symm (z, s))) y ∧
        (ContMDiffOn I 𝓘(ℝ, T × ℂ) ∞ e e.source ∧ ContMDiffOn 𝓘(ℝ, T × ℂ) I ∞ e.symm e.target) ∧
          ∀ u ∈ e.source, ((e u).2 = 0 ↔ f (π u) = 0) ∧ Q u := by
  obtain ⟨Ψ, hyΨ, hΨ⟩ := hl
  obtain ⟨O, hO, hOo, hyO⟩ := eventually_nhds_iff.1 ((hw.and hQ).and (hπ.continuousAt.eventually
    (Φ.open_source.mem_nhds hy)))
  let e : OpenPartialHomeomorph N (T × ℂ) := (Ψ.toOpenPartialHomeomorph.trans
    (Homeomorph.prodComm ℂ T).toOpenPartialHomeomorph).restrOpen O hOo
  have hes {u : N} : u ∈ e.source ↔ u ∈ Ψ.source ∧ u ∈ O := by simp [e]
  have he {u : N} (hu : u ∈ e.source) : e u = (t (π u), w u) :=
    congrArg Prod.swap (hΨ (hes.1 hu).1).symm
  have hye : y ∈ e.source := hes.2 ⟨hyΨ, hyO⟩
  have hw0 : w y = 0 := (pow_eq_zero_iff hm).1 (hw.self_of_nhds.trans h0)
  have hf {q : T × ℂ} (hq : q ∈ e.target) : π (e.symm q) = Φ.symm (q.2 ^ m, q.1) := by
    have h1 := e.map_target hq
    have h2 := hO _ (hes.1 h1).2
    have h3 := (he h1).symm.trans (e.right_inv hq)
    have h4 : Φ (π (e.symm q)) = (q.2 ^ m, q.1) := (hΦ h2.2).symm.trans
      (Prod.ext (h2.1.1.symm.trans (congrArg (·.2 ^ m) h3)) (congrArg Prod.fst h3))
    rw [← h4]
    exact (Φ.left_inv h2.2).symm
  have hy0 : e y = (t (π y), 0) := (he hye).trans (Prod.ext rfl hw0)
  refine ⟨e, ⟨hm, hye, congrArg Prod.snd hy0, fun {q} hq => congrArg cylinderPoint (hf hq),
    fun {ε} hε => ?_⟩, ⟨?_, ?_⟩, fun u hu => ⟨?_, (hO u (hes.1 hu).2).1.2⟩⟩
  · have h1 : Φ (π y) = (0, t (π y)) := (hΦ hy).symm.trans (Prod.ext h0 rfl)
    obtain ⟨ε₁, hε₁, h2⟩ := Metric.isOpen_iff.1 Φ.open_target _ (h1 ▸ Φ.map_source hy)
    obtain ⟨ε₂, hε₂, h3⟩ := Metric.isOpen_iff.1 e.open_target _ (hy0 ▸ e.map_source hye)
    obtain ⟨s, hs, hsD, hsh⟩ := hol (min ε (min ε₁ ε₂)) (lt_min hε (lt_min hε₁ hε₂))
    rw [lt_min_iff, lt_min_iff] at hs
    have h4 : (0, s) ∈ Φ.target := h2 (by
      rw [← ball_prod_same]
      exact ⟨Metric.mem_ball_self hε₁, mem_ball_iff_norm.2 hs.2.1⟩)
    refine ⟨s, hy0 ▸ hs.1, ?_, (eventually_contDiffAt_disc h4).mono fun z hz =>
      ⟨hz, norm_toQuaternion_coe _⟩, hsh⟩
    have h5 : Tendsto (fun z : ℂ => z ^ m) (𝓝[≠] 0) (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨((continuous_pow m).tendsto' _ _ (zero_pow hm)).mono_left
        nhdsWithin_le_nhds, eventually_nhdsWithin_of_forall fun z hz => pow_ne_zero m hz⟩
    filter_upwards [h5.eventually hsD, nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 hε₂)]
      with z hz hz'
    refine (congrArg (· ∈ D) (hf (h3 ?_))).mpr hz
    rw [← ball_prod_same]
    exact ⟨mem_ball_iff_norm.2 hs.2.2, hz'⟩
  · have h1 : ContMDiffOn I (𝓘(ℝ, ℂ).prod 𝓘(ℝ, T)) ∞ Ψ e.source :=
      Ψ.contMDiffOn_toFun.mono fun u hu => (hes.1 hu).1
    exact (contMDiff_snd.comp_contMDiffOn h1).prodMk_space (contMDiff_fst.comp_contMDiffOn h1)
  · refine Ψ.contMDiffOn_invFun.comp (contDiff_snd.contMDiff.prodMk
      contDiff_fst.contMDiff).contMDiffOn fun q hq => ?_
    simpa [e] using And.left hq
  · rw [he hu, ← (hO u (hes.1 hu).2).1.1, pow_eq_zero_iff hm]

/-- Discs in the coordinates `Φ` are transverse to the zeros of the first one. -/
private theorem injective_fderiv_disc (hΦ : EqOn (fun z => (f z, t z)) Φ Φ.source) {s : T}
    (hs : (0, s) ∈ Φ.target)
    (hf : ∀ᶠ z in 𝓝 (Φ.symm (0, s)), ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ f z)
    {Z V : Set (ℝ × ℍ[ℝ])} {ζ : ℝ → ℍ[ℝ] → ℂ} (hζ : IsSurfaceFunctionOn Z V ζ)
    (hV : cylinderPoint (Φ.symm (0, s)) ∈ V) (hZ : cylinderPoint (Φ.symm (0, s)) ∈ Z)
    (h0 : ∀ᶠ z in 𝓝 (Φ.symm (0, s)), cylinderPoint z ∈ Z → f z = 0) :
    Injective (fderiv ℝ (fun z : ℂ => ζ (cylinderPoint (Φ.symm (z, s))).1
      (‖(cylinderPoint (Φ.symm (z, s))).2‖⁻¹ • (cylinderPoint (Φ.symm (z, s))).2)) 0) := by
  have h1 : (fun z : ℂ => ζ (cylinderPoint (Φ.symm (z, s))).1
      (‖(cylinderPoint (Φ.symm (z, s))).2‖⁻¹ • (cylinderPoint (Φ.symm (z, s))).2)) =
        onCylinder ζ ∘ fun z : ℂ => Φ.symm (z, s) :=
    (congrArg (· ∘ fun z : ℂ => Φ.symm (z, s)) (onCylinder_eq ζ)).symm
  have hg := (contMDiffAt_disc hs).mdifferentiableAt (by simp)
  have hζs := eventually_cylinderPoint_mem hζ.1 hV
  rw [h1, ← mfderiv_eq_fderiv, mfderiv_comp (0 : ℂ)
    ((contMDiffAt_onCylinder hζ hV).mdifferentiableAt (by simp)) hg]
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  have h3 := mfderiv_eq_zero (hζs.mono fun z hz => contMDiffAt_onCylinder hζ hz)
    ((hζ.2.2.1 _ _ (norm_toQuaternion_coe _) hV).2 hZ) (surjective_mfderiv_onCylinder hζ hV hZ) hf
    (by
      filter_upwards [h0, hζs] with z hz hz' h3
      exact hz ((hζ.2.2.1 _ _ (norm_toQuaternion_coe _) hz').1 h3)) hv
  have h4 : f ∘ (fun z : ℂ => Φ.symm (z, s)) =ᶠ[𝓝 0] id := by
    filter_upwards [eventually_mem_target hs] with z hz
    exact congrArg Prod.fst ((hΦ (Φ.map_target hz)).trans (Φ.right_inv hz))
  have h5 := mfderiv_comp (0 : ℂ) (hf.self_of_nhds.mdifferentiableAt (by simp)) hg
  rw [h4.mfderiv_eq, mfderiv_id] at h5
  exact (congrArg (fun L : ℂ →L[ℝ] ℂ => L v) h5).trans h3

/-- **Linear coordinates** along the zeros of a function. -/
private theorem exists_linear_coordinates [FiniteDimensional ℝ T] (hT : Module.finrank ℝ T = 2)
    {x : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hf : Surjective (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) f x)) :
    ∃ L : ℝ × ℍ[ℝ] →L[ℝ] T, ∀ v : TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) x,
      mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) f x v = 0 →
        L (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ × ℍ[ℝ]) cylinderPoint x v) = 0 → v = 0 := by
  let K : ℝ × EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℂ :=
    (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) f x).toLinearMap
  let c : ℝ × EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ × ℍ[ℝ] :=
    (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ × ℍ[ℝ]) cylinderPoint x).toLinearMap
  have h1 : Module.finrank ℝ (LinearMap.ker K) = Module.finrank ℝ T := by
    have h2 := K.finrank_range_add_finrank_ker
    have h3 : LinearMap.range K = ⊤ := LinearMap.range_eq_top.2 hf
    rw [h3, finrank_top, Complex.finrank_real_complex] at h2
    simp at h2
    omega
  obtain ⟨q, hq⟩ := (c.comp (LinearMap.ker K).subtype).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot'.2 fun v hv => Subtype.ext (eq_zero_of_mfderiv_cylinderPoint hv))
  refine ⟨((LinearEquiv.ofFinrankEq _ _ h1).toLinearMap.comp q).toContinuousLinearMap,
    fun v hv hv' => ?_⟩
  have h2 : q (c v) = 0 := (LinearEquiv.ofFinrankEq _ _ h1).injective (hv'.trans (map_zero _).symm)
  exact congrArg Subtype.val ((LinearMap.congr_fun hq ⟨v, hv⟩).symm.trans h2)

variable {S P : Set (ℝ × ℍ[ℝ])}

/-- The surface does not lie in the sheet near any point. -/
private theorem exists_notMem_sheet (hP : IsSheet S P) {L : ℝ × ℍ[ℝ] →L[ℝ] T}
    [FiniteDimensional ℝ T] (hT : 1 < Module.finrank ℝ T)
    (hΦ : EqOn (fun z => (f z, L (cylinderPoint z))) Φ Φ.source)
    {x : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hx : x ∈ Φ.source) (h0 : f x = 0)
    (hS : ∀ᶠ z in 𝓝 x, f z = 0 → cylinderPoint z ∈ S) {ε : ℝ} (hε : 0 < ε) :
    ∃ s, ‖s - L (cylinderPoint x)‖ < ε ∧ cylinderPoint (Φ.symm (0, s)) ∉ P := by
  by_contra! h
  have h1 : Φ x = (0, L (cylinderPoint x)) := (hΦ hx).symm.trans (Prod.ext h0 rfl)
  have h2 : Φ.symm (0, L (cylinderPoint x)) = x := h1 ▸ Φ.left_inv hx
  have hxP : cylinderPoint x ∈ P := h2 ▸ h _ (by simpa using hε)
  obtain ⟨φ, U, κ, hκ, hU, hxU, hφ, -, -, -, hφP⟩ := hP.2.2 _ hxP
  -- the points of the surface near `x`
  have h3 : ∀ᶠ s in 𝓝 (L (cylinderPoint x)), L (cylinderPoint (Φ.symm (0, s))) = s ∧
      cylinderPoint (Φ.symm (0, s)) ∈ S ∩ P ∩ U := by
    have h4 : ContinuousAt (fun s : T => ((0 : ℂ), s)) (L (cylinderPoint x)) := by fun_prop
    have h5 := h1 ▸ Φ.map_source hx
    have h6 : ContinuousAt (fun s : T => Φ.symm (0, s)) (L (cylinderPoint x)) :=
      ((Φ.contMDiffOn_invFun.contMDiffAt (Φ.open_target.mem_nhds h5)).continuousAt).comp h4
    filter_upwards [h4.preimage_mem_nhds (Φ.open_target.mem_nhds h5),
      h6.eventually (h2.symm ▸ hS.and (eventually_cylinderPoint_mem hU hxU)),
      Metric.ball_mem_nhds _ hε] with s h7 h8 h9
    have h10 := (hΦ (Φ.map_target h7)).trans (Φ.right_inv h7)
    exact ⟨congrArg Prod.snd h10, ⟨h8.1 (congrArg Prod.fst h10), h _ (mem_ball_iff_norm.1 h9)⟩,
      h8.2⟩
  have h4 := h3.self_of_nhds
  rw [h2] at h4
  obtain ⟨-, h5⟩ | ⟨h5, h6, -⟩ := hφP
  · have : Nontrivial T := Module.nontrivial_of_finrank_pos (zero_lt_one.trans hT)
    have := Module.punctured_nhds_neBot ℝ T (L (cylinderPoint x))
    obtain ⟨s, ⟨hs, hs'⟩, hs0⟩ := ((h3.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := {L (cylinderPoint x)}ᶜ))).exists
    rw [(h5 h4.2.1.1).1, mem_singleton_iff] at hs'
    exact hs0 (hs.symm.trans (congrArg L hs'))
  · have h7 : ContDiff ℝ 1 fun r : ℝ => L (φ (0, r)) :=
      L.contDiff.comp ((hφ.of_le (by simp)).comp (contDiff_const.prodMk contDiff_id))
    obtain ⟨s, hs, hs', h8⟩ := (h7.dense_compl_range_of_finrank_lt_finrank
      (by simpa using hT)).inter_nhds_nonempty h3
    obtain ⟨⟨v, hv, hvs⟩, -⟩ := h5.subset ⟨h8.1.2, h8.2⟩
    refine hs ⟨v.2, ?_⟩
    rw [← hs', ← hvs, ← (h6 v hv).1 (hvs ▸ h8.1.1)]

/-- The unit quaternions whose real parts are near zero have squares near `-1`. -/
theorem tendsto_sq_comap_re : Tendsto (fun v : ℍ[ℝ] => v ^ 2)
    (comap (fun v : ℍ[ℝ] => v.re) (𝓝 0) ⊓ 𝓟 {v | ‖v‖ = 1}) (𝓝 (-1)) := by
  have h1 : Tendsto (fun v : ℍ[ℝ] => 2 * ‖v.re‖)
      (comap (fun v : ℍ[ℝ] => v.re) (𝓝 0) ⊓ 𝓟 {v | ‖v‖ = 1}) (𝓝 0) := by
    simpa using ((tendsto_comap (f := fun v : ℍ[ℝ] => v.re) (x := 𝓝 0)).norm.const_mul 2).mono_left
      inf_le_left
  refine tendsto_iff_norm_sub_tendsto_zero.2 (h1.congr' ?_)
  filter_upwards [eventually_inf_principal.2 (.of_forall fun v hv => hv)] with v (hv : ‖v‖ = 1)
  have h2 : v * star v = 1 := mul_star_of_norm_eq_one hv
  have h3 : v ^ 2 - -1 = v * ((2 * v.re : ℝ) : ℍ[ℝ]) := by
    rw [← Quaternion.self_add_star', mul_add, h2, sq, sub_neg_eq_add]
  rw [h3, norm_mul, hv, one_mul, Quaternion.norm_coe, norm_mul, Real.norm_two]

variable (hA : IsSingularModelAlong S P A) (hS : IsClosed (cylinderPoint ⁻¹' S)) (hP : IsSheet S P)
  (hπ : Continuous π) {V : Set (ℝ × ℍ[ℝ])} {ζ : ℝ → ℍ[ℝ] → ℂ} {Q : N → Prop}
include hA hS hP hπ

/-- **Discs across the sheet** in smooth coordinates. -/
theorem exists_isDiscChart_of_mem_sheet (hζ : IsSurfaceFunctionOn P V ζ)
    (hV : cylinderPoint (π y) ∈ V) (hyP : cylinderPoint (π y) ∈ P) (hyS : cylinderPoint (π y) ∉ S)
    (hy : IsLocalDiffeomorphAt I (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ π y) (hQ : ∀ᶠ u in 𝓝 y, Q u) :
    ∃ (e : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin 2) × ℂ)) (f : _ → _),
      IsDiscChart A (cylinderPoint ∘ π) (π ⁻¹' (cylinderPoint ⁻¹' (S ∪ P))ᶜ) 1 (𝓝 (-1)) e f y ∧
        (ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℂ) ∞ e e.source ∧
          ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℂ) I ∞ e.symm e.target) ∧
            ∀ u ∈ e.source, ((e u).2 = 0 ↔ cylinderPoint (π u) ∈ S ∪ P) ∧ Q u := by
  have hT : Module.finrank ℝ (ℝ × EuclideanSpace ℝ (Fin 3)) =
    Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) + 2 := by simp
  have hζs := eventually_cylinderPoint_mem hζ.1 hV
  have hf := hζs.mono fun z hz => contMDiffAt_onCylinder hζ hz
  have h0 : onCylinder ζ (π y) = 0 := (hζ.2.2.1 _ _ (norm_toQuaternion_coe _) hV).2 hyP
  obtain ⟨t, ht, ht0⟩ := exists_coordinates hT (surjective_mfderiv_onCylinder hζ hV hyP)
  obtain ⟨Φ, hΦy, hΦ⟩ := isLocalDiffeomorphAt_prodMk hT hf ht ht0
  have h1 : ∀ᶠ z in 𝓝 (π y), cylinderPoint z ∉ S ∧ (onCylinder ζ z = 0 ↔ cylinderPoint z ∈ P) := by
    filter_upwards [hS.isOpen_compl.mem_nhds hyS, hζs] with z h1 h2
    exact ⟨h1, hζ.2.2.1 _ _ (norm_toQuaternion_coe _) h2⟩
  have hs : Φ (π y) = (0, t (π y)) := (hΦ hΦy).symm.trans (Prod.ext h0 rfl)
  have hsy : Φ.symm (0, t (π y)) = π y := hs ▸ Φ.left_inv hΦy
  have hst := hs ▸ Φ.map_source hΦy
  -- the disc through the point
  have h2 : ∀ᶠ z : ℂ in 𝓝 0, (z, t (π y)) ∈ Φ.target ∧ (z ≠ 0 →
      cylinderPoint (Φ.symm (z, t (π y))) ∉ S ∪ P) := by
    filter_upwards [eventually_mem_target hst, (contMDiffAt_disc hst).continuousAt.eventually
      (hsy.symm ▸ h1)] with z h5 h6
    refine ⟨h5, fun hz h7 => hz ?_⟩
    have h8 := (hΦ (Φ.map_target h5)).trans (Φ.right_inv h5)
    exact (congrArg Prod.fst h8).symm.trans (h6.2.2 (h7.resolve_left h6.1))
  obtain ⟨e, he, hes, he'⟩ := exists_isDiscChart (I := I) (w := onCylinder ζ ∘ π)
    (D := (cylinderPoint ⁻¹' (S ∪ P))ᶜ) one_ne_zero hπ hΦ hΦy h0
    (.of_forall fun u => pow_one _) (hy.comp (hg := ⟨Φ, hΦy, hΦ⟩))
    (hQ.and (hπ.continuousAt.eventually h1)) fun ε hε => ⟨t (π y), by simpa using hε,
      eventually_nhdsWithin_iff.2 (h2.mono fun z hz => hz.2),
      tendsto_holonomyCylinder hA (f := fun z => cylinderPoint (Φ.symm (z, t (π y))))
        (eventually_contDiffAt_disc hst) (h2.mono fun z hz => ⟨norm_toQuaternion_coe _, hz.2⟩)
        hP.2.1 (hsy.symm ▸ hyP) (hsy.symm ▸ hyS) (hsy.symm ▸ hV) hζ (injective_fderiv_disc hΦ hst
          (hsy.symm ▸ hf) hζ (hsy.symm ▸ hV) (hsy.symm ▸ hyP)
            (hsy.symm ▸ h1.mono fun z hz => hz.2.2))⟩
  refine ⟨e, _, he, hes, fun u hu => ⟨?_, (he' u hu).2.1⟩⟩
  obtain ⟨h3, -, h4, h5⟩ := he' u hu
  exact h3.trans (h5.trans ⟨.inr, fun h => h.resolve_left h4⟩)

omit hS in
/-- **Discs across the surface** in smooth coordinates of the branched double cover. -/
theorem exists_isDiscChart_of_mem_surface [FiniteDimensional ℝ E] [I.Boundaryless]
    [IsManifold I ∞ N] (hE : Module.finrank ℝ E = 4) (hζ : IsSurfaceFunctionOn S V ζ)
    (hV : cylinderPoint (π y) ∈ V) (hyS : cylinderPoint (π y) ∈ S)
    (hy : IsRootAt I (𝓘(ℝ, ℝ).prod (𝓡 3)) π (onCylinder ζ) w y) (hQ : ∀ᶠ u in 𝓝 y, Q u) :
    ∃ (e : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin 2) × ℂ)) (f : _ → _),
      IsDiscChart A (cylinderPoint ∘ π) (π ⁻¹' (cylinderPoint ⁻¹' (S ∪ P))ᶜ) 2
        (comap (fun v : ℍ[ℝ] => v.re) (𝓝 0)) e f y ∧
          (ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℂ) ∞ e e.source ∧
            ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℂ) I ∞ e.symm e.target) ∧
              ∀ u ∈ e.source, ((e u).2 = 0 ↔ cylinderPoint (π u) ∈ S) ∧ Q u := by
  have hT : Module.finrank ℝ (ℝ × EuclideanSpace ℝ (Fin 3)) =
    Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) + 2 := by simp
  have hPc : IsClosed (cylinderPoint ⁻¹' P) :=
    hP.1.preimage contMDiff_cylinderPoint.continuous
  have hζs := eventually_cylinderPoint_mem hζ.1 hV
  have hf := hζs.mono fun z hz => contMDiffAt_onCylinder hζ hz
  have hf0 {z : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hz : cylinderPoint z ∈ V) :
      onCylinder ζ z = 0 ↔ cylinderPoint z ∈ S := hζ.2.2.1 _ _ (norm_toQuaternion_coe _) hz
  obtain ⟨L, hL⟩ := exists_linear_coordinates (T := EuclideanSpace ℝ (Fin 2)) (by simp)
    (surjective_mfderiv_onCylinder hζ hV hyS)
  have ht : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞
    fun z => L (cylinderPoint z) := L.contMDiff.comp contMDiff_cylinderPoint
  have ht0 (v : TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) (π y)) :
      mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) (onCylinder ζ) (π y) v = 0 →
        mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
          (fun z => L (cylinderPoint z)) (π y) v = 0 → v = 0 := fun h1 h2 => hL v h1 (by
    have h3 := (L.hasMFDerivAt.comp (π y)
      (contMDiff_cylinderPoint.mdifferentiable (by simp) (π y)).hasMFDerivAt).mfderiv
    exact (congrArg (fun D : ℝ × EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 2) => D v)
      h3).symm.trans h2)
  obtain ⟨Φ, hΦy, hΦ⟩ := isLocalDiffeomorphAt_prodMk hT hf (.of_forall fun z => ht z) ht0
  have h1 : Φ (π y) = (0, L (cylinderPoint (π y))) :=
    (hΦ hΦy).symm.trans (Prod.ext ((hf0 hV).2 hyS) rfl)
  have h2 : ∀ᶠ s in 𝓝 (L (cylinderPoint (π y))), (0, s) ∈ Φ.target ∧
      cylinderPoint (Φ.symm (0, s)) ∈ V := by
    have h3 := h1 ▸ Φ.map_source hΦy
    have h4 : ContinuousAt (fun s => ((0 : ℂ), s)) (L (cylinderPoint (π y))) := by fun_prop
    have h5 : ContinuousAt (fun s => Φ.symm ((0 : ℂ), s)) (L (cylinderPoint (π y))) :=
      (Φ.contMDiffOn_invFun.contMDiffAt (Φ.open_target.mem_nhds h3)).continuousAt.comp h4
    have h6 : Φ.symm (0, L (cylinderPoint (π y))) = π y := h1 ▸ Φ.left_inv hΦy
    exact (h4.eventually (Φ.open_target.mem_nhds h3)).and (h5.eventually (h6.symm ▸ hζs))
  obtain ⟨κ, hκ, h3⟩ := Metric.eventually_nhds_iff.1 h2
  refine (exists_isDiscChart (I := I) (D := (cylinderPoint ⁻¹' (S ∪ P))ᶜ) (A := A)
    (l := comap (fun v : ℍ[ℝ] => v.re) (𝓝 0)) two_ne_zero hπ hΦ hΦy ((hf0 hV).2 hyS)
    hy.eventually_sq (hy.isLocalDiffeomorphAt (hE.trans (by simp))
      (hf.self_of_nhds.mdifferentiableAt (by simp)) (.of_forall fun z => ht z) ht0)
    (hQ.and (hπ.continuousAt.eventually hζs)) fun ε hε => ?_).imp fun e he => ⟨_, he.1, he.2.1,
      fun u hu => ⟨(he.2.2 u hu).1.trans (hf0 (he.2.2 u hu).2.2), (he.2.2 u hu).2.1⟩⟩
  obtain ⟨s, hs, hsP⟩ := exists_notMem_sheet hP (by simp) hΦ hΦy ((hf0 hV).2 hyS)
    (hζs.mono fun z hz => (hf0 hz).1) (lt_min hε hκ)
  rw [lt_min_iff] at hs
  obtain ⟨hst, hsV⟩ := h3 (by rw [dist_eq_norm]; exact hs.2)
  have hs0 := (hΦ (Φ.map_target hst)).trans (Φ.right_inv hst)
  have hsS : cylinderPoint (Φ.symm (0, s)) ∈ S := (hf0 hsV).1 (congrArg Prod.fst hs0)
  have hsζ := eventually_cylinderPoint_mem hζ.1 hsV
  have h4 : ∀ᶠ z : ℂ in 𝓝 0, z ≠ 0 → cylinderPoint (Φ.symm (z, s)) ∉ S ∪ P := by
    filter_upwards [eventually_mem_target hst, (contMDiffAt_disc hst).continuousAt.eventually
      (hsζ.and (hPc.isOpen_compl.mem_nhds hsP))] with z h5 h6 h7
    refine not_or_intro (fun h8 => h7 ?_) h6.2
    exact (congrArg Prod.fst ((hΦ (Φ.map_target h5)).trans (Φ.right_inv h5))).symm.trans
      ((hf0 h6.1).2 h8)
  exact ⟨s, hs.1, eventually_nhdsWithin_iff.2 h4, tendsto_comap_iff.2
    (tendsto_re_holonomyCylinder hA (f := fun z => cylinderPoint (Φ.symm (z, s)))
      (eventually_contDiffAt_disc hst) (h4.mono fun z hz => ⟨norm_toQuaternion_coe _, hz⟩) hsS
        fun V' ζ' hV' hζ' => (LinearMap.injective_iff_surjective (f := (fderiv ℝ (fun z : ℂ =>
          ζ' (cylinderPoint (Φ.symm (z, s))).1 (‖(cylinderPoint (Φ.symm (z, s))).2‖⁻¹ •
            (cylinderPoint (Φ.symm (z, s))).2)) 0).toLinearMap)).1
              (injective_fderiv_disc hΦ hst (hsζ.mono fun z hz => contMDiffAt_onCylinder hζ hz)
                hζ' hV' hsS (hsζ.mono fun z hz => (hf0 hz).2)))⟩

variable (hd : Dense (π ⁻¹' (cylinderPoint ⁻¹' (S ∪ P))ᶜ))
include hd

/-- **Frames near the sheet.** -/
theorem hasAdjointFrames_of_mem_sheet (hζ : IsSurfaceFunctionOn P V ζ)
    (hV : cylinderPoint (π y) ∈ V) (hyP : cylinderPoint (π y) ∈ P) (hyS : cylinderPoint (π y) ∉ S)
    (hy : IsLocalDiffeomorphAt I (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ π y)
    (h : ∀ᶠ u in 𝓝 y, cylinderPoint (π u) ∉ S ∪ P → HasAdjointFrames (cylinderForm A)
      (cylinderPoint ∘ π) (π ⁻¹' (cylinderPoint ⁻¹' (S ∪ P))ᶜ) u) :
    HasAdjointFrames (cylinderForm A) (cylinderPoint ∘ π) (π ⁻¹' (cylinderPoint ⁻¹' (S ∪ P))ᶜ)
      y := by
  obtain ⟨e, f, he, -, he'⟩ := exists_isDiscChart_of_mem_sheet hA hS hP hπ hζ hV hyP hyS hy h
  exact hasAdjointFrames_of_codimension_two he ((hS.union (hP.1.preimage
    contMDiff_cylinderPoint.continuous)).isOpen_compl.preimage hπ) hd
    ((tendsto_id'.2 inf_le_left).congr fun v => (pow_one v).symm)
    (fun u hu huD h1 => huD ((he' u hu).1.1 h1)) fun u hu h1 => (he' u hu).2 (mt (he' u hu).1.2 h1)

/-- **Frames near the surface** on the branched double cover. -/
theorem hasAdjointFrames_of_mem_surface [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ N]
    (hE : Module.finrank ℝ E = 4) (hζ : IsSurfaceFunctionOn S V ζ)
    (hV : cylinderPoint (π y) ∈ V) (hyS : cylinderPoint (π y) ∈ S)
    (hy : IsRootAt I (𝓘(ℝ, ℝ).prod (𝓡 3)) π (onCylinder ζ) w y)
    (h : ∀ᶠ u in 𝓝 y, cylinderPoint (π u) ∉ S → HasAdjointFrames (cylinderForm A)
      (cylinderPoint ∘ π) (π ⁻¹' (cylinderPoint ⁻¹' (S ∪ P))ᶜ) u) :
    HasAdjointFrames (cylinderForm A) (cylinderPoint ∘ π) (π ⁻¹' (cylinderPoint ⁻¹' (S ∪ P))ᶜ)
      y := by
  obtain ⟨e, f, he, -, he'⟩ := exists_isDiscChart_of_mem_surface hA hP hπ hE hζ hV hyS hy h
  exact hasAdjointFrames_of_codimension_two he ((hS.union (hP.1.preimage
    contMDiff_cylinderPoint.continuous)).isOpen_compl.preimage hπ) hd
    tendsto_sq_comap_re (fun u hu huD h1 => huD (.inl ((he' u hu).1.1 h1))) fun u hu h1 =>
      (he' u hu).2 (mt (he' u hu).1.2 h1)

end FurtherProofs.Orbifold
