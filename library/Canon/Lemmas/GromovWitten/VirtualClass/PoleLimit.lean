/-
Converging differentials with simple poles at marks.
-/
import Canon.Lemmas.GromovWitten.CurveBundle.VectorLimit
import Canon.Lemmas.GromovWitten.FixedMaps.PoleBundle

/-!
# Converging differentials with poles

On converging stable curves, the differentials with simple poles at given marks converge as vectors
of their bundle exactly when they do so as differentials, in coordinates that follow a coordinate of
the limit.  It is enough to know this off finitely many points.

## Main results

* `GromovWitten.tendsToForm_of_tendsToVector`: converging vectors are converging differentials.
* `GromovWitten.tendsToVector_of_tendsToForm`: converging differentials are converging vectors.
-/

open Filter Set Topology StableMappingClass.Moduli RiemannSurface GromovWitten.FixedMaps
open scoped Manifold ContDiff

noncomputable section

namespace RiemannSurface

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]

/-- Differentials that are holomorphic on an open set are equal when their coefficients are equal
off finitely many points. -/
theorem formsOn_ext_of_finite {U : Set X} (hU : IsOpen U) {θ η : atlas ℂ X → ℂ → ℂ}
    (hθ : θ ∈ formsOn U) (hη : η ∈ formsOn U) {S : Set X} (hS : S.Finite)
    (h : ∀ x ∉ S, ∃ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω X, x ∈ φ.source ∧
      coefficient φ x θ = coefficient φ x η) : θ = η := by
  funext e z
  by_cases hz : z ∈ e.1.target ∩ e.1.symm ⁻¹' U
  · have hc {ζ : atlas ℂ X → ℂ → ℂ} (hζ : ζ ∈ formsOn U) : Tendsto (ζ e) (𝓝[≠] z) (𝓝 (ζ e z)) :=
      ((hζ e e).1.differentiableAt ((e.1.isOpen_inter_preimage_symm hU).mem_nhds
        hz)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    refine tendsto_nhds_unique (hc hθ) ((hc hη).congr' ?_)
    filter_upwards [mem_nhdsWithin_of_mem_nhds ((e.1.continuousAt_symm hz.1).preimage_mem_nhds
      ((hS.sdiff (t := {e.1.symm z})).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl)),
      mem_nhdsWithin_of_mem_nhds (e.1.open_target.mem_nhds hz.1), self_mem_nhdsWithin]
      with w h1 h2 h3
    obtain ⟨φ, hφ, hφx, h4⟩ := h _ fun h4 => h1 ⟨h4, fun h5 => h3 (e.1.symm.injOn h2 hz.1 h5)⟩
    have hx := mem_chart_source ℂ (e.1.symm w)
    have h5 := mul_right_cancel₀ (deriv_coordinate_ne_zero hφ
      (IsManifold.chart_mem_maximalAtlas _) hφx hx) h4
    have h6 {ζ : atlas ℂ X → ℂ → ℂ} (hζ : ζ ∈ formsOn U) :=
      (hζ ⟨_, chart_mem_atlas ℂ (e.1.symm w)⟩ e).2.2 w ⟨h2, hx⟩
    exact (h6 hη).trans ((congrArg (· * _) h5.symm).trans (h6 hθ).symm)
  · exact ((hθ e e).2.1 hz).trans ((hη e e).2.1 hz).symm

end RiemannSurface

namespace GromovWitten

variable {g n : ℕ} {C : StableNodalCurve g n} {D : ℕ → StableNodalCurve g n}
  {h : ∀ k, C.carrier → (D k).carrier}

/-- Converging vectors of the Hodge bundle are converging differentials. -/
theorem tendsToForm_of_tendsToVector_hodgeBundle (H : IsNearLimit C D h)
    {θ : ∀ k, regularOneForms (D k).node} {θ₀ : regularOneForms C.node}
    (hθ : (hodgeBundle g n).TendsToVector h θ θ₀) :
    TendsToForm atTop h (range (specialPoint C))
      (fun k => (θ k : atlas ℂ (D k).carrier → ℂ → ℂ)) θ₀ := by
  intro x hx z r φ hxz hz y hy
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨ψ, hψ, hnψ⟩ := strictMono_subseq_of_tendsto_atTop hns
  obtain ⟨χ, E, F, hN, a, p, h', e, γ, hχ, rfl, H', he, hγ, hl, hl'⟩ := (H.comp hnψ).exists_model
  have hm := hnψ.comp hχ
  have h1 := tendsToForm_hodgeFrame H' zero_mem_frameDomain
    (hθ E F hN 0 zero_mem_frameDomain p h' H' _ hm e he γ hγ hl)
  have h2 := (H.comp hm).tendsToForm_regularMap (e := fun k => biholSymm (e k))
    (fun k => (he k).symm) (γ := biholSymm γ) hγ.symm hl' hl h1
  refine ⟨fun k => ψ (χ k), ?_⟩
  have h3 := h2 x hx z r (fun k => φ (ns (ψ (χ k)))) hxz (hz.comp_tendsto hm.tendsto_atTop)
    (fun k => y (ns (ψ (χ k)))) fun V hV => hm.tendsto_atTop.eventually (hy V hV)
  have h4 {E : StableNodalCurve g n} {b : Fin F.paramDim → ℂ}
      {e : Biholomorph E.carrier (F.curveFamily hN b).carrier} (he : IsNodalIso _ _ e)
      (ζ : regularOneForms E.node) : regularMap (biholSymm e) he.symm ((hodgeFrame F hN b).symm
        ((hodgeBundle g n).frame F hN b ((hodgeBundle g n).map e he ζ))) = ζ :=
    (congrArg _ ((hodgeFrame F hN b).symm_apply_apply _)).trans
      ((hodgeBundle g n).map_symm_map he ζ)
  simpa only [h4, Function.comp_apply] using h3

variable {S : Finset (Fin n)}

/-- A regular differential and the residues converge when the differentials with poles do so. -/
theorem tendsToVector_poleSum_iff (H : IsNearLimit C D h)
    {v : ∀ k, regularOneForms (D k).node × (laterMarks S → ℂ)}
    {v₀ : regularOneForms C.node × (laterMarks S → ℂ)} :
    (poleBundle g S).TendsToVector h (fun k => poleSum S (D k) (v k)) (poleSum S C v₀) ↔
      (hodgeBundle g n).TendsToVector h (fun k => (v k).1) v₀.1 ∧
        Tendsto (fun k => (v k).2) atTop (𝓝 v₀.2) := by
  have hf {E E' : StableNodalCurve g n} {F : CoverDiscs E} {hN : ∃ f P r, F.Normalises f P r}
      {a : Fin F.paramDim → ℂ} {e : Biholomorph E'.carrier (F.curveFamily hN a).carrier}
      (he : IsNodalIso _ _ e) (u : regularOneForms E'.node × (laterMarks S → ℂ)) :
      (poleBundle g S).frame F hN a ((poleBundle g S).map e he (poleSum S E' u)) =
        Sum.elim ((hodgeBundle g n).frame F hN a ((hodgeBundle g n).map e he u.1)) u.2 :=
    (congrArg _ (poleMap_poleSum he u)).trans (poleFrame_poleSum _)
  refine ⟨fun hv => ⟨fun E F hN a ha p h' H' φ hφ e he γ hγ hl => ?_, ?_⟩,
    fun hv E F hN a ha p h' H' φ hφ e he γ hγ hl => ?_⟩
  · have h1 := hv E F hN a ha p h' H' φ hφ e he γ hγ hl
    simp only [hf] at h1
    exact tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.1 h1 (.inl i)
  · refine tendsto_of_subseq_tendsto fun ns hns => ?_
    obtain ⟨ψ, hψ, hnψ⟩ := strictMono_subseq_of_tendsto_atTop hns
    obtain ⟨χ, E, F, hN, a, p, h', e, γ, hχ, rfl, H', he, hγ, hl, -⟩ := (H.comp hnψ).exists_model
    have h1 := hv E F hN 0 zero_mem_frameDomain p h' H' _ (hnψ.comp hχ) e he γ hγ hl
    simp only [hf] at h1
    exact ⟨fun k => ψ (χ k), tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.1 h1 (.inr i)⟩
  · simp only [hf]
    exact tendsto_pi_nhds.2 (Sum.rec
      (tendsto_pi_nhds.1 (hv.1 E F hN a ha p h' H' φ hφ e he γ hγ hl))
      (tendsto_pi_nhds.1 (hv.2.comp hφ.tendsto_atTop)))

/-- **Converging vectors of the bundle of differentials with poles** are converging
differentials. -/
theorem tendsToForm_of_tendsToVector (H : IsNearLimit C D h)
    {θ : ∀ k, poleForms (D k).node ((D k).mark '' S)} {θ₀ : poleForms C.node (C.mark '' S)}
    (hθ : (poleBundle g S).TendsToVector h θ θ₀) :
    TendsToForm atTop h (range (specialPoint C))
      (fun k => (θ k : atlas ℂ (D k).carrier → ℂ → ℂ)) θ₀ := by
  obtain ⟨v, rfl⟩ : ∃ v : ∀ k, regularOneForms (D k).node × (laterMarks S → ℂ),
      (fun k => poleSum S (D k) (v k)) = θ :=
    ⟨fun k => (poleSum S (D k)).symm (θ k), funext fun k => LinearEquiv.apply_symm_apply _ _⟩
  obtain ⟨v₀, rfl⟩ := (poleSum S C).surjective θ₀
  obtain ⟨h1, h2⟩ := (tendsToVector_poleSum_iff H).1 hθ
  have hU (E : StableNodalCurve g n) :
      (branches E.node ∪ E.mark '' S)ᶜᶜ ⊆ range (specialPoint E) := by
    rw [compl_compl, range_specialPoint]
    exact union_subset_union_right _ (image_subset_range _ _)
  have h3 := H.tendsToForm_indicator (tendsToForm_of_tendsToVector_hodgeBundle H h1)
    (U := fun k => (branches (D k).node ∪ (D k).mark '' S)ᶜ)
    (U₀ := (branches C.node ∪ C.mark '' S)ᶜ) (fun k => hU (D k)) (hU C)
  intro x hx z r φ hxz hz y hy
  have h4 (E : StableNodalCurve g n) (ψ : OpenPartialHomeomorph E.carrier ℂ) (p : E.carrier)
      (u : regularOneForms E.node × (laterMarks S → ℂ)) :
      coefficient ψ p (poleSum S E u : atlas ℂ E.carrier → ℂ → ℂ) =
        coefficient ψ p (fun e => (e.1.symm ⁻¹' (branches E.node ∪ E.mark '' S)ᶜ).indicator
          ((u.1 : atlas ℂ E.carrier → ℂ → ℂ) e)) +
          ∑ i, u.2 i * coefficient ψ p (poleBasis g S i E : atlas ℂ E.carrier → ℂ → ℂ) := by
    rw [← u.eta, poleSum_apply, Submodule.coe_add, map_add, Submodule.coe_sum, map_sum]
    exact congrArg _ (Finset.sum_congr rfl fun i _ => map_smul _ _ _)
  simp only [h4]
  exact (h3 x hx z r φ hxz hz y hy).add (tendsto_finsetSum _ fun i _ => (tendsto_pi_nhds.1 h2 i).mul
    ((exists_poleBasis g S i).choose_spec.2.2 H x hx z r φ hxz hz y hy))

/-- **Converging differentials with poles are converging vectors**, also when the convergence is
known only off finitely many further points. -/
theorem tendsToVector_of_tendsToForm (H : IsNearLimit C D h) {B : Set C.carrier} (hB : B.Finite)
    {θ : ∀ k, poleForms (D k).node ((D k).mark '' S)} {θ₀ : poleForms C.node (C.mark '' S)}
    (hθ : TendsToForm atTop h B (fun k => (θ k : atlas ℂ (D k).carrier → ℂ → ℂ)) θ₀) :
    (poleBundle g S).TendsToVector h θ θ₀ := by
  refine CurveBundle.tendsToVector_of_smul H fun φ hφ c c₀ θ' hc hθ' => Subtype.ext ?_
  have h1 := tendsToForm_of_tendsToVector (H.comp hφ) hθ'
  have hfin : (branches C.node ∪ C.mark '' S).Finite :=
    ((finite_range _).union (finite_range _)).union (S.finite_toSet.image _)
  refine formsOn_ext_of_finite hfin.isClosed.isOpen_compl θ'.2.1 (c₀ • θ₀).2.1
    ((finite_range (specialPoint C)).union hB) fun x hx => ?_
  obtain ⟨z, r, ψ, hxz, hz⟩ := H.isCurveLimit.exists_coordinates x fun h => hx (.inl h)
  refine ⟨z, hz.mem_atlas, hxz, tendsto_nhds_unique (h1 x (fun h => hx (.inl h)) z r
    (fun k => ψ (φ k)) hxz (hz.comp_tendsto hφ.tendsto_atTop) (fun k => h (φ k) x) fun V hV =>
      .of_forall fun k => mem_image_of_mem _ (mem_of_mem_nhds hV)) ?_⟩
  have h2 := hθ x (fun h => hx (.inr h)) z r ψ hxz hz (fun k => h k x) fun V hV =>
    .of_forall fun k => mem_image_of_mem _ (mem_of_mem_nhds hV)
  refine Eq.mpr (congrArg (Tendsto _ atTop <| 𝓝 ·) (map_smul (coefficient z x) c₀ _)) ?_
  exact (hc.smul (h2.comp hφ.tendsto_atTop)).congr fun k => (map_smul _ (c k) _).symm

end GromovWitten
