import Canon.Lemmas.Manifold.ImmersionCriterion
import Canon.Lemmas.Manifold.InverseFunction
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.Virtual.ThickenedBoundary
import Canon.Published.Geometry.EmbeddingIsotopy
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Isotopies of embeddings

A smooth family of embeddings for all real times is the same as a family that is an isotopy of
embeddings on every compact interval of time.

Between manifolds of the same dimension an injective smooth map with injective differentials is an
open embedding. So an isotopy of embeddings is a smooth family of such maps. This is also stated for
families of maps of a manifold that carry one open subset into another.

## Main results

* `Published.Links.EmbeddingIsotopy.forall_segment_iff`: families for all real times.
* `Published.Links.EmbeddingIsotopy.iff_injective`,
  `Published.Links.EmbeddingIsotopy.opens_iff`: the two descriptions.
* `Published.Links.EmbeddingIsotopy.oriented_iff_zero`: an isotopy of embeddings preserves the
  orientation at all times if it does so at the beginning.
-/

namespace Published.Links.EmbeddingIsotopy

open Function Geometry Manifold Set
open scoped ContDiff

section Times

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {G : Type*} [TopologicalSpace G]
  {J : ModelWithCorners ℝ F G} {N : Type*} [TopologicalSpace N] [ChartedSpace G N]

/-- A family of maps for all real times is an isotopy of embeddings on every compact interval of
time exactly when it is smooth in the point and the time together and consists of embeddings. -/
theorem forall_segment_iff (f : ℝ → M → N) :
    (∀ a b : ℝ, a < b → IsEmbeddingIsotopy I J
        fun p : M × unitInterval => f (a + p.2 * (b - a)) p.1) ↔
      ContMDiff (I.prod 𝓘(ℝ, ℝ)) J ∞ (fun p : M × ℝ => f p.2 p.1) ∧
        ∀ t, IsSmoothEmbedding I J ∞ (f t) := by
  constructor
  · refine fun h => ⟨?_, fun t => ?_⟩
    · rintro ⟨x, t⟩
      have h0 : (t - (t - 1)) / 2 ∈ Ioo (0 : ℝ) 1 := by constructor <;> norm_num
      have h1 : ContMDiffAt (I.prod 𝓘(ℝ, ℝ)) (𝓡∂ 1) ∞
          (fun p : M × ℝ => projIcc (0 : ℝ) 1 zero_le_one ((p.2 - (t - 1)) / 2)) (x, t) := by
        have h2 : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡∂ 1) ∞ (projIcc (0 : ℝ) 1 zero_le_one)
            ((t - (t - 1)) / 2) :=
          (contMDiffOn_projIcc (x := (0 : ℝ)) (y := 1)).contMDiffAt (Icc_mem_nhds h0.1 h0.2)
        have h3 : ContDiff ℝ ∞ fun s : ℝ => (s - (t - 1)) / 2 := by fun_prop
        have h4 : ContMDiff (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ fun p : M × ℝ => (p.2 - (t - 1)) / 2 :=
          h3.contMDiff.comp contMDiff_snd
        exact ContMDiffAt.comp (x, t) h2 h4.contMDiffAt
      refine (((h (t - 1) (t + 1) (by linarith)).contMDiff _).comp (x, t)
        (contMDiffAt_fst.prodMk h1)).congr_of_eventuallyEq ?_
      have hc : ContinuousAt (fun p : M × ℝ => (p.2 - (t - 1)) / 2) (x, t) := by fun_prop
      refine (hc.eventually (isOpen_Ioo.mem_nhds h0)).mono fun p hp => ?_
      simp only [Function.comp_apply, projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hp)]
      congr 1
      ring
    · have := (h (t - 1) (t + 1) (by linarith)).isSmoothEmbedding ⟨1 / 2, by norm_num, by norm_num⟩
      simpa only [show t - 1 + (1 / 2 : ℝ) * (t + 1 - (t - 1)) = t by ring] using this
  · refine fun h a b _ => ⟨?_, fun s => h.2 (a + s * (b - a))⟩
    have h1 : ContDiff ℝ ∞ fun s : ℝ => a + s * (b - a) := by fun_prop
    exact h.1.comp (contMDiff_fst.prodMk
      (h1.contMDiff.comp (contMDiff_subtypeVal_Icc.comp contMDiff_snd)))

end Times

section Family

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' 1 M']

/-- Nearby bijective linear maps differ by an automorphism of positive determinant. -/
private theorem eventually_exists_det_pos {D : ℝ → E →L[ℝ] E} {t₀ : ℝ} (hD : ContinuousAt D t₀)
    (h₀ : Bijective (D t₀)) :
    ∀ᶠ t in nhds t₀, ∀ g : E → E, Bijective g → (∀ v, D t v = g v) →
      ∃ C : E ≃ₗ[ℝ] E, (∀ v, C (D t₀ v) = D t v) ∧ 0 < LinearMap.det (C : E →ₗ[ℝ] E) := by
  let e : E ≃ₗ[ℝ] E := LinearEquiv.ofBijective (D t₀ : E →ₗ[ℝ] E) h₀
  let L : E →L[ℝ] E := LinearMap.toContinuousLinearMap (e.symm : E →ₗ[ℝ] E)
  have hcomp : Continuous fun A : E →L[ℝ] E => A.comp L :=
    continuous_id.clm_comp continuous_const
  have hdet : Continuous fun A : E →L[ℝ] E => (A.comp L).det :=
    ContinuousLinearMap.continuous_det.comp hcomp
  have hid : (D t₀).comp L = ContinuousLinearMap.id ℝ E :=
    ContinuousLinearMap.ext fun v => e.apply_symm_apply v
  have h1 : 0 < ((D t₀).comp L).det := by
    rw [hid]
    change 0 < LinearMap.det (LinearMap.id : E →ₗ[ℝ] E)
    rw [LinearMap.det_id]
    exact one_pos
  have ho : IsOpen {A : E →L[ℝ] E | 0 < (A.comp L).det} := isOpen_lt continuous_const hdet
  filter_upwards [hD.preimage_mem_nhds (ho.mem_nhds h1)] with t ht g hg hgt
  have hb : Bijective (D t) := by
    rw [show ⇑(D t) = g from funext hgt]
    exact hg
  let e' : E ≃ₗ[ℝ] E := LinearEquiv.ofBijective (D t : E →ₗ[ℝ] E) hb
  have hC : ((e.symm.trans e' : E ≃ₗ[ℝ] E) : E →ₗ[ℝ] E) =
      (((D t).comp L : E →L[ℝ] E) : E →ₗ[ℝ] E) := LinearMap.ext fun v => rfl
  refine ⟨e.symm.trans e', fun v => congrArg (D t) (e.symm_apply_apply v), ?_⟩
  rw [hC]
  exact ht

/-- For a jointly `C¹` family of maps with bijective differentials at `x₀`, preserving the
orientation at `x₀` is locally constant in the parameter. -/
private theorem eventually_preservesAt_iff {o : Manifold.Orientation I M}
    {o' : Manifold.Orientation I' M'} {f : ℝ → M → M'} {t₀ : ℝ} {x₀ : M}
    (hf : ContMDiffAt (𝓘(ℝ, ℝ).prod I) I' 1 (Function.uncurry f) (t₀, x₀))
    (hbij : ∀ t, Function.Bijective (mfderiv I I' (f t) x₀)) :
    ∀ᶠ t in nhds t₀, (o.PreservesAt o' (f t) x₀ ↔ o.PreservesAt o' (f t₀) x₀) := by
  let D : ℝ → E →L[ℝ] E := inTangentCoordinates I I' (fun _ : ℝ => x₀) (fun t => f t x₀)
    (fun t => mfderiv I I' (f t) x₀) t₀
  have hD : ContinuousAt D t₀ :=
    (ContMDiffAt.mfderiv (m := 0) f (fun _ : ℝ => x₀) hf contMDiffAt_const le_rfl).continuousAt
  have hc : ContinuousAt (fun t : ℝ => f t x₀) t₀ := by
    have h1 : ContinuousAt (fun t : ℝ => (t, x₀)) t₀ := by fun_prop
    exact ContinuousAt.comp (f := fun t : ℝ => (t, x₀)) (g := Function.uncurry f)
      hf.continuousAt h1
  have hx₀ : x₀ ∈ (chartAt H x₀).source := mem_chart_source H x₀
  have hxx : x₀ ∈ (extChartAt I x₀).source := mem_extChartAt_source x₀
  have hfx₀ : f t₀ x₀ ∈ (chartAt H' (f t₀ x₀)).source := mem_chart_source H' (f t₀ x₀)
  have hD₀ : D t₀ = mfderiv I I' (f t₀) x₀ := by
    have key := inTangentCoordinates_eq (I := I) (I' := I') (fun _ : ℝ => x₀) (fun t => f t x₀)
      (fun t => mfderiv I I' (f t) x₀) (x₀ := t₀) (x := t₀) hx₀ hfx₀
    refine key.trans ?_
    ext v
    have h1 : tangentCoordChange I x₀ x₀ x₀ v = v := tangentCoordChange_self hxx
    have h2 : ∀ u, tangentCoordChange I' (f t₀ x₀) (f t₀ x₀) (f t₀ x₀) u = u := fun u =>
      tangentCoordChange_self (by rw [extChartAt_source]; exact hfx₀)
    exact (h2 _).trans (congrArg (mfderiv I I' (f t₀) x₀) h1)
  have hb₀ : Function.Bijective (D t₀) := by
    rw [hD₀]
    exact hbij t₀
  have h5 : ∀ᶠ t in nhds t₀, f t x₀ ∈ (chartAt H' (f t₀ x₀)).source :=
    hc.eventually ((chartAt H' (f t₀ x₀)).open_source.mem_nhds hfx₀)
  have h7 := hc.eventually (o'.locally_const (f t₀ x₀))
  filter_upwards [eventually_exists_det_pos hD hb₀, h5, h7] with t ht3 ht5 ht7
  obtain ⟨B', hB', hB'o⟩ := ht7
  have hDx : ∀ v : E, D t v = B' (mfderiv I I' (f t) x₀ v) := by
    intro v
    have key := inTangentCoordinates_eq (I := I) (I' := I') (fun _ : ℝ => x₀) (fun t => f t x₀)
      (fun t => mfderiv I I' (f t) x₀) (x₀ := t₀) (x := t) hx₀ ht5
    have h8 : tangentCoordChange I x₀ x₀ x₀ v = v := tangentCoordChange_self hxx
    have h9 : D t v = tangentCoordChange I' (f t x₀) (f t₀ x₀) (f t x₀)
          (mfderiv I I' (f t) x₀ (tangentCoordChange I x₀ x₀ x₀ v)) :=
      congrArg (fun L : E →L[ℝ] E => L v) key
    rw [h9, hB' (mfderiv I I' (f t) x₀ v)]
    exact congrArg (fun u => tangentCoordChange I' (f t x₀) (f t₀ x₀) (f t x₀)
      (mfderiv I I' (f t) x₀ u)) h8
  obtain ⟨C, hC, hCpos⟩ := ht3 (fun v => B' (mfderiv I I' (f t) x₀ v))
    (B'.bijective.comp (hbij t)) hDx
  rw [hD₀] at hC
  have hr : _root_.Orientation.map _ (LinearEquiv.refl ℝ E) (o.toFun x₀) = o.toFun x₀ := by
    rw [_root_.Orientation.map_refl]; rfl
  have hCo : _root_.Orientation.map _ C (o'.toFun (f t₀ x₀)) = o'.toFun (f t₀ x₀) :=
    (_root_.Orientation.map_eq_iff_det_pos _ C (Fintype.card_fin _)).2 hCpos
  constructor
  · intro h
    have hBs : _root_.Orientation.map _ B'.symm (o'.toFun (f t₀ x₀)) = o'.toFun (f t x₀) :=
      (Equiv.symm_apply_eq (_root_.Orientation.map _ B')).2 hB'o.symm
    have hs : ∀ v : E, B'.symm (D t v) = mfderiv I I' (f t) x₀ v := fun v =>
      (congrArg B'.symm (hDx v)).trans (B'.symm_apply_apply _)
    have h1 : CarriesOrientation (E := E) (E' := E) (o.toFun x₀) (o'.toFun (f t₀ x₀)) (D t) :=
      CarriesOrientation.of_conj (E := E) (E' := E) (LinearEquiv.refl ℝ E) B'.symm hr hBs h
        fun v => (hs v).symm
    exact CarriesOrientation.of_conj (E := E) (E' := E) (LinearEquiv.refl ℝ E) C hr hCo h1
      fun v => (hC v).symm
  · intro h
    have hCs : _root_.Orientation.map _ C.symm (o'.toFun (f t₀ x₀)) = o'.toFun (f t₀ x₀) :=
      (Equiv.symm_apply_eq (_root_.Orientation.map _ C)).2 hCo.symm
    have hs : ∀ v : E, C.symm (D t v) = mfderiv I I' (f t₀) x₀ v := fun v =>
      (congrArg C.symm (hC v)).symm.trans (C.symm_apply_apply _)
    have h1 : CarriesOrientation (E := E) (E' := E) (o.toFun x₀) (o'.toFun (f t₀ x₀)) (D t) :=
      CarriesOrientation.of_conj (E := E) (E' := E) (LinearEquiv.refl ℝ E) C.symm hr hCs h
        fun v => (hs v).symm
    exact CarriesOrientation.of_conj (E := E) (E' := E) (LinearEquiv.refl ℝ E) B' hr hB'o h1
      fun v => hDx v

/-- A jointly `C¹` family of maps whose differentials at a fixed point `x₀` are all bijective
preserves orientation at `x₀` for every value of the parameter as soon as it does so for one
value. -/
private theorem preservesAt_of_family {o : Manifold.Orientation I M}
    {o' : Manifold.Orientation I' M'} {f : ℝ → M → M'} {x₀ : M}
    (hf : ∀ t, ContMDiffAt (𝓘(ℝ, ℝ).prod I) I' 1 (Function.uncurry f) (t, x₀))
    (hbij : ∀ t, Function.Bijective (mfderiv I I' (f t) x₀)) {t₀ : ℝ}
    (h₀ : o.PreservesAt o' (f t₀) x₀) (t : ℝ) : o.PreservesAt o' (f t) x₀ := by
  have ev := fun s => eventually_preservesAt_iff (o := o) (o' := o') (hf s) hbij
  have ho : IsOpen {s : ℝ | o.PreservesAt o' (f s) x₀} := isOpen_iff_mem_nhds.2 fun s hs => by
    filter_upwards [ev s] with r hr using hr.2 hs
  have hc : IsOpen {s : ℝ | o.PreservesAt o' (f s) x₀}ᶜ := isOpen_iff_mem_nhds.2 fun s hs => by
    filter_upwards [ev s] with r hr using fun h => hs (hr.1 h)
  have hu := IsClopen.eq_univ ⟨isOpen_compl_iff.1 hc, ho⟩ ⟨t₀, h₀⟩
  exact hu.ge (mem_univ t)

end Family

section EqualDimension

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M N : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N]

/-- An injective linear map of a finite-dimensional space to itself is surjective. -/
theorem surjective_of_injective (L : E →L[ℝ] E) (hL : Injective L) :
    Surjective L :=
  LinearMap.surjective_of_injective (f := (L : E →ₗ[ℝ] E)) hL

/-- Between manifolds of the same dimension, such as open subsets of a surface, an isotopy of
embeddings is a smooth family of injective maps with injective differentials. -/
theorem iff_injective (σ : M × unitInterval → N) :
    IsEmbeddingIsotopy 𝓘(ℝ, E) 𝓘(ℝ, E) σ ↔
      ContMDiff (𝓘(ℝ, E).prod (𝓡∂ 1)) 𝓘(ℝ, E) ∞ σ ∧ ∀ t, Injective (fun x => σ (x, t)) ∧
        ∀ x, Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun x => σ (x, t)) x) := by
  refine ⟨fun h => ⟨h.contMDiff, fun t => ⟨(h.isSmoothEmbedding t).isEmbedding.injective,
    (h.isSmoothEmbedding t).isImmersion.injective_mfderiv (by simp)⟩⟩, fun h => ⟨h.1, fun t => ?_⟩⟩
  have ht : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ fun x => σ (x, t) :=
    h.1.comp (contMDiff_id.prodMk contMDiff_const)
  refine ⟨isImmersion_of_injective_mfderiv (by simp) ht (h.2 t).2, ?_⟩
  refine (Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap ht.continuous (h.2 t).1
    (isOpenMap_of_bijective_mfderiv (ht.of_le (by simp)) fun x => ⟨(h.2 t).2 x, ?_⟩)).isEmbedding
  exact surjective_of_injective (E := E) _ ((h.2 t).2 x)

/-- An isotopy of embeddings of an open subset `U` of a surface in an open subset `V` is a family
of maps from `U` to `V` that is smooth on `[0, 1] × U`, injective at every time and has injective
differentials. The same holds in other dimensions. -/
theorem opens_iff (U : TopologicalSpace.Opens M) (V : TopologicalSpace.Opens N)
    (σ : ℝ → M → N) (hσ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ U, σ t x ∈ V) :
    IsEmbeddingIsotopy 𝓘(ℝ, E) 𝓘(ℝ, E)
        (fun p : U × unitInterval => (⟨σ p.2 p.1, hσ p.2 p.2.2 p.1 p.1.2⟩ : V)) ↔
      ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ (fun p : ℝ × M => σ p.1 p.2)
          (Icc 0 1 ×ˢ U) ∧
        ∀ t ∈ Icc (0 : ℝ) 1, InjOn (σ t) U ∧
          ∀ x ∈ U, Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (σ t) x) := by
  have hsm : ContMDiff (𝓘(ℝ, E).prod (𝓡∂ 1)) 𝓘(ℝ, E) ∞
      (fun p : U × unitInterval => (⟨σ p.2 p.1, hσ p.2 p.2.2 p.1 p.1.2⟩ : V)) ↔
      ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ (fun p : ℝ × M => σ p.1 p.2)
          (Icc 0 1 ×ˢ U) := by
    classical
    constructor
    · rintro h ⟨t, x⟩ ⟨ht, hx⟩
      let s : M → U := fun y => if h : y ∈ U then ⟨y, h⟩ else ⟨x, hx⟩
      have hU : (U : Set M) ∈ nhds x := U.isOpen.mem_nhds hx
      have hsU : ∀ y ∈ U, (s y : M) = y := fun y hy => by simp only [s, dif_pos hy]
      have hs : ∀ᶠ y in nhds x, ((s y : U) : M) = y := Filter.mem_of_superset hU hsU
      have hs' : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ s x := by
        refine (ContMDiffAt.iff_comp_isImmersionAt
          ((IsImmersion.of_opens U).isImmersionAt _)).2 ⟨?_, ?_⟩
        · exact Topology.IsInducing.subtypeVal.continuousAt_iff.2
            (continuousAt_id.congr (hs.mono fun y hy => hy.symm))
        · exact contMDiffAt_id.congr_of_eventuallyEq hs
      have hF := (contMDiff_subtype_val (I := 𝓘(ℝ, E)) (n := ∞)).comp h
      have hcomp := (hF (s x, projIcc 0 1 zero_le_one t)).comp_contMDiffWithinAt (t, x)
        (f := fun p : ℝ × M => (s p.2, projIcc 0 1 zero_le_one p.1))
        (s := Icc (0 : ℝ) 1 ×ˢ (U : Set M))
        ((hs'.comp (t, x) contMDiffAt_snd).contMDiffWithinAt.prodMk
          ((contMDiffOn_projIcc t ht).comp (t, x) contMDiffWithinAt_fst fun p hp => hp.1))
      refine hcomp.congr_of_mem (fun p hp => ?_) ⟨ht, hx⟩
      change σ p.1 p.2 = σ (projIcc (0 : ℝ) 1 zero_le_one p.1) (s p.2)
      rw [hsU _ hp.2, projIcc_of_mem zero_le_one hp.1]
    · intro h
      have h' := h.comp_contMDiff (f := fun p : U × unitInterval => ((p.2 : ℝ), (p.1 : M)))
          ((contMDiff_subtypeVal_Icc.comp contMDiff_snd).prodMk
            (contMDiff_subtype_val.comp contMDiff_fst)) fun p => ⟨p.2.2, p.1.2⟩
      exact (ContMDiff.iff_comp_isImmersion (IsImmersion.of_opens V)).2
        ⟨h'.continuous.subtype_mk _, h'⟩
  rw [iff_injective, hsm]
  refine and_congr_right fun h => ?_
  have hd : ∀ (t : unitInterval) (x : U),
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun y : U => (⟨σ t y, hσ t t.2 y y.2⟩ : V)) x : E →L[ℝ] E) =
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (σ t) (x : M) := by
    intro t x
    have h1 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (σ t) (x : M) :=
      ((h.comp (f := fun y : M => ((t : ℝ), y)) (s := U)
        (contMDiff_const.prodMk contMDiff_id).contMDiffOn fun y hy => ⟨t.2, hy⟩).contMDiffAt
          (U.isOpen.mem_nhds x.2)).mdifferentiableAt (by simp)
    have h2 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E)
        (fun y : U => (⟨σ t y, hσ t t.2 y y.2⟩ : V)) x :=
      ((hsm.2 h).comp (contMDiff_id.prodMk (contMDiff_const (c := t)))).mdifferentiableAt (by simp)
    have h3 := mfderiv_comp x
      ((contMDiff_subtype_val (I := 𝓘(ℝ, E)) (n := 1)).mdifferentiableAt one_ne_zero) h2
    have h4 := mfderiv_comp x h1
      ((contMDiff_subtype_val (I := 𝓘(ℝ, E)) (n := 1)).mdifferentiableAt one_ne_zero)
    rw [mfderiv_opens_subtype_val] at h3 h4
    exact h3.symm.trans h4
  refine ⟨fun H t ht => ⟨fun x hx y hy hxy => ?_, fun x hx => ?_⟩,
    fun H t => ⟨fun x y hxy => ?_, fun x => ?_⟩⟩
  · exact congrArg Subtype.val ((H ⟨t, ht⟩).1 (a₁ := ⟨x, hx⟩) (a₂ := ⟨y, hy⟩) (Subtype.ext hxy))
  · exact hd ⟨t, ht⟩ ⟨x, hx⟩ ▸ (H ⟨t, ht⟩).2 ⟨x, hx⟩
  · exact Subtype.ext ((H t t.2).1 x.2 y.2 (congrArg Subtype.val hxy))
  · exact (hd t x).symm ▸ (H t t.2).2 x x.2

/-- An isotopy of embeddings that preserves the orientation at the beginning preserves it at all
times. -/
theorem oriented_iff_zero (o : Manifold.Orientation 𝓘(ℝ, E) M)
    (o' : Manifold.Orientation 𝓘(ℝ, E) N) {σ : M × unitInterval → N}
    (hσ : IsEmbeddingIsotopy 𝓘(ℝ, E) 𝓘(ℝ, E) σ) :
    IsOrientedEmbeddingIsotopy o o' σ ↔ o.Preserves o' fun x => σ (x, 0) := by
  refine ⟨fun h => h.preserves 0, fun h => ⟨hσ, fun t x => ?_⟩⟩
  let τ : ℝ → unitInterval := fun s => ⟨(1 - Real.cos s) / 2, by
    constructor <;> linarith [Real.cos_le_one s, Real.neg_one_le_cos s]⟩
  have hτ : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 1) ∞ τ := by
    refine contMDiff_iff_comp_subtypeVal_Icc.2 ⟨by fun_prop, ?_⟩
    exact ((contDiff_const.sub Real.contDiff_cos).div_const 2).contMDiff
  have ht : τ (Real.arccos (1 - 2 * t)) = t := by
    refine Subtype.ext ?_
    change (1 - Real.cos (Real.arccos (1 - 2 * t))) / 2 = (t : ℝ)
    rw [Real.cos_arccos (by linarith [t.2.2]) (by linarith [t.2.1])]
    ring
  have h0 : τ 0 = 0 := Subtype.ext (by simp [τ])
  have key := preservesAt_of_family (o := o) (o' := o')
    (f := fun s y => σ (y, τ s)) (x₀ := x) (t₀ := 0) (fun s => ?_) (fun s => ?_) ?_
    (Real.arccos (1 - 2 * t))
  · rwa [ht] at key
  · exact ((hσ.contMDiff.comp (contMDiff_snd.prodMk (hτ.comp contMDiff_fst))).of_le
      (by simp)).contMDiffAt
  · have hi := ((iff_injective σ).1 hσ).2 (τ s)
    exact ⟨hi.2 x, surjective_of_injective (E := E) _ (hi.2 x)⟩
  · rw [h0]; exact h x

end EqualDimension

end Published.Links.EmbeddingIsotopy
