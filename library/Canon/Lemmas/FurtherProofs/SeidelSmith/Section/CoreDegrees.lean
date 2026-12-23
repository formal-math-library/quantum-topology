/-
Degrees of the common points of two subsets with a core.
-/
import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Gradings.Degree
import Canon.Lemmas.FurtherProofs.SeidelSmith.Index.KahlerPhases
import Canon.Lemmas.FurtherProofs.SeidelSmith.Section.CoreAngles
import Canon.Lemmas.FurtherProofs.SeidelSmith.Section.CoreRegion
import Canon.Lemmas.FurtherProofs.SeidelSmith.Stabilisation.Linked
import Canon.Lemmas.FurtherProofs.SeidelSmith.Suspension.Isotropic

/-!
# Degrees at a core

Let two graded submanifolds of a Kähler submanifold have a core, normally to which their tangent
spaces at the common points differ by multiplication by `i`.  Then the degree of a common point is
that in the core, up to the difference of the gradings.

## Main results

* `SeidelSmith.IsCore.hasAngleDegree`
-/

open EmbeddedKahler FurtherTheory.SymplecticKhovanov FloerAnalysis HeegaardFloer Manifold Module Set
open scoped ContDiff Topology

noncomputable section

namespace SeidelSmith

/-- A real linear map that commutes with `i`, as a complex linear map. -/
def toComplexLinear {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W]
    [NormedSpace ℂ W] (L : V →L[ℝ] W) (h : ∀ v, L (Complex.I • v) = Complex.I • L v) :
    V →ₗ[ℂ] W where
  toFun := L
  map_add' := map_add L
  map_smul' c v := by
    conv_lhs => rw [← Complex.re_add_im c, add_smul, mul_smul, Complex.coe_smul, Complex.coe_smul]
    conv_rhs => rw [RingHom.id_apply, ← Complex.re_add_im c, add_smul, mul_smul, Complex.coe_smul,
      Complex.coe_smul]
    rw [map_add, map_smul, map_smul, h]

variable {m d : ℕ} {Z X : Type*} [TopologicalSpace Z] [ChartedSpace (Fin m → ℂ) Z]
  [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X] {j : C(Z, X)} {π : X → Z} {a : X → ℂ}
  {V T Tα Tβ : Set X}

/-- Maps that are smooth on an open set carry the tangent vectors of its subsets to tangent
vectors. -/
theorem mfderiv_mem_tangentVectors_of_contMDiffOn (hV : IsOpen V)
    (hπ : ContMDiffOn 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin m → ℂ) ∞ π V) (hT : T ⊆ V) {S : Set Z}
    (hTS : MapsTo π T S) {x : X} {v : Fin d → ℂ} (hv : v ∈ tangentVectors T x) :
    (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin m → ℂ) π x v : Fin m → ℂ) ∈ tangentVectors S (π x) := by
  obtain ⟨c, hc, hcT, rfl, rfl⟩ := hv
  have hcV : ∀ τ, V ∈ 𝓝 (c τ) := fun τ => hV.mem_nhds (hT (hcT ⟨τ, rfl⟩))
  refine ⟨fun τ => π (c τ), fun τ => (hπ.contMDiffAt (hcV τ)).comp τ (hc τ), ?_, rfl, ?_⟩
  · rintro _ ⟨τ, rfl⟩
    exact hTS (hcT ⟨τ, rfl⟩)
  · have h1 := (((hπ.contMDiffAt (hcV 0)).mdifferentiableAt (by simp)).hasMFDerivAt).comp (0 : ℝ)
      (hc.mdifferentiableAt (by simp)).hasMFDerivAt
    exact congrArg (fun L : ℝ →L[ℝ] Fin m → ℂ => L 1) h1.mfderiv

/-- The tangent vectors of the core in a subset. -/
theorem IsCoreRetraction.mem_tangentVectors_preimage (h : IsCoreRetraction m d j π a V Tα Tβ)
    (hT : T ⊆ V) (hjT : MapsTo (j ∘ π) T T) {ζ : Z} (hζ : j ζ ∈ V) {w : Fin m → ℂ}
    (hw : (mfderiv 𝓘(ℝ, Fin m → ℂ) 𝓘(ℝ, Fin d → ℂ) j ζ w : Fin d → ℂ) ∈ tangentVectors T (j ζ)) :
    w ∈ tangentVectors (j ⁻¹' T) ζ := by
  have h1 := mfderiv_mem_tangentVectors_of_contMDiffOn h.isOpen h.contMDiffOn hT (S := j ⁻¹' T) hjT
    hw
  rwa [h.mfderiv_mfderiv hζ, h.apply_section ζ hζ] at h1

variable [IsManifold 𝓘(ℝ, Fin m → ℂ) ∞ Z] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] {ι' : Z → E}
  {A B : Set E} {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {ι : X → F} {K₀ K₁ : Set F}

/-- The tangent vectors of a submanifold, read on the manifold. -/
theorem mem_comap_tangent_iff (hι : IsKahlerEmbedding (d := d) ι) {K : Set F}
    (hK : HigherBord.IsSubmanifold d K) (hr : K ⊆ range ι) {x : X} (hx : ι x ∈ K) {v : Fin d → ℂ} :
    v ∈ (tangent K (ι x)).comap (differentialAt (d := d) ι x).toLinearMap ↔
      v ∈ tangentVectors (ι ⁻¹' K) x :=
  ⟨fun hv => mem_tangentVectors_of_differentialAt_mem hι hK hr hx hv,
    fun hv => differentialAt_mem_tangent hι hv⟩

/-- The tangent space is the image of its vectors on the manifold. -/
theorem map_comap_tangent (hι : IsKahlerEmbedding (d := d) ι) {K : Set F} (hr : K ⊆ range ι)
    (x : X) : ((tangent K (ι x)).comap (differentialAt (d := d) ι x).toLinearMap).map
      (differentialAt (d := d) ι x).toLinearMap = tangent K (ι x) := by
  have : FiniteDimensional ℝ F := FiniteDimensional.complexToReal F
  exact Submodule.map_comap_eq_of_le fun v hv =>
    (mem_tangent_range_iff hι).1 (Submodule.span_mono (tangentConeAt_mono hr) hv)

/-- Its dimension. -/
theorem finrank_comap_tangent (hι : IsKahlerEmbedding (d := d) ι) {K : Set F}
    (hK : HigherBord.IsSubmanifold d K) (hr : K ⊆ range ι) {x : X} (hx : ι x ∈ K) :
    finrank ℝ ((tangent K (ι x)).comap (differentialAt (d := d) ι x).toLinearMap) = d := by
  refine Eq.trans ?_ (finrank_tangent_of_isSubmanifold hK hx)
  rw [(Submodule.equivMapOfInjective (differentialAt (d := d) ι x).toLinearMap
    (injective_mfderiv_of_isKahlerEmbedding hι x) _).finrank_eq, map_comap_tangent hι hr]

/-- The tangent vectors of the core in a subset, in terms of a basis. -/
theorem IsCoreRetraction.mfderiv_mem_comap_tangent_iff (h : IsCoreRetraction m d j π a V Tα Tβ)
    (hι' : IsKahlerEmbedding (d := m) ι') (hA : HigherBord.IsSubmanifold m A) (hrA : A ⊆ range ι')
    (hι : IsKahlerEmbedding (d := d) ι) {K : Set F} (hK : HigherBord.IsSubmanifold d K)
    (hr : K ⊆ range ι) (hV : ι ⁻¹' K ⊆ V) (hjK : MapsTo (j ∘ π) (ι ⁻¹' K) (ι ⁻¹' K))
    (hjA : ∀ ζ, ι (j ζ) ∈ K ↔ ι' ζ ∈ A) {ζ : Z} (hζ : ι' ζ ∈ A) {g : Fin m → Fin m → ℂ}
    (hg : tangent A (ι' ζ) = Submodule.span ℝ (range fun i => differentialAt (d := m) ι' ζ (g i)))
    (v : Fin m → ℂ) : (mfderiv 𝓘(ℝ, Fin m → ℂ) 𝓘(ℝ, Fin d → ℂ) j ζ v : Fin d → ℂ) ∈
      (tangent K (ι (j ζ))).comap (differentialAt (d := d) ι (j ζ)).toLinearMap ↔
        v ∈ Submodule.span ℝ (range g) := by
  have h0 := (hjA ζ).2 hζ
  have h1 : j ⁻¹' (ι ⁻¹' K) = ι' ⁻¹' A := ext hjA
  refine (mem_comap_tangent_iff hι hK hr h0).trans ?_
  trans v ∈ tangentVectors (ι' ⁻¹' A) ζ
  · exact ⟨fun hv => h1 ▸ h.mem_tangentVectors_preimage hV hjK (hV h0) hv,
      fun hv => mfderiv_mem_tangentVectors h.isSmoothEmbedding.contMDiff (fun z hz => (hjA z).2 hz)
        hv⟩
  · rw [← mem_comap_tangent_iff hι' hA hrA hζ, hg]
    have h2 : Submodule.span ℝ (range fun i => differentialAt (d := m) ι' ζ (g i)) =
        (Submodule.span ℝ (range g)).map (differentialAt (d := m) ι' ζ).toLinearMap := by
      rw [Submodule.map_span, ← range_comp]
      rfl
    rw [h2, Submodule.comap_map_eq_of_injective (f := (differentialAt (d := m) ι' ζ).toLinearMap)
      (injective_mfderiv_of_isKahlerEmbedding hι' ζ)]

/-- **The degree at a core.** -/
theorem IsCore.hasAngleDegree (h : IsCore m d j π a V (ι ⁻¹' K₀) (ι ⁻¹' K₁))
    (hι' : IsKahlerEmbedding (d := m) ι') (hA : HigherBord.IsSubmanifold m A)
    (hB : HigherBord.IsSubmanifold m B) (hrA : A ⊆ range ι') (hrB : B ⊆ range ι')
    (hι : IsKahlerEmbedding (d := d) ι) (hK₀ : HigherBord.IsSubmanifold d K₀)
    (hK₁ : HigherBord.IsSubmanifold d K₁) (hr₀ : K₀ ⊆ range ι) (hr₁ : K₁ ⊆ range ι)
    {η : F → F [⋀^Fin d]→ₗ[ℂ] ℂ} {b₀ b₁ : F → ℝ} (hg₀ : IsGrading η K₀ b₀) (hg₁ : IsGrading η K₁ b₁)
    (hjA : ∀ ζ, ι (j ζ) ∈ K₀ ↔ ι' ζ ∈ A) (hjB : ∀ ζ, ι (j ζ) ∈ K₁ ↔ ι' ζ ∈ B) {ζ : Z}
    (hζ : ι' ζ ∈ A ∩ B) (ht : tangent K₀ (ι (j ζ)) ⊓ tangent K₁ (ι (j ζ)) = ⊥)
    (hi : ∀ v : Fin d → ℂ, differentialAt (d := d) ι (j ζ) v ∈ tangent K₀ (ι (j ζ)) →
      (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin m → ℂ) π (j ζ) v : Fin m → ℂ) = 0 →
        Complex.I • differentialAt (d := d) ι (j ζ) v ∈ tangent K₁ (ι (j ζ)))
    {a₀ a₁ : ℝ} {k : ℤ} (hk : HasMaslovDegree (range ι') (ι' ζ) (tangent A (ι' ζ)) a₀
      (tangent B (ι' ζ)) a₁ k) {c : ℤ}
    (hc : |b₁ (ι (j ζ)) - b₀ (ι (j ζ)) - (a₁ - a₀) - (c - 1)| < 1) :
    HasAngleDegree (range ι) (ι (j ζ)) (tangent K₀ (ι (j ζ))) (b₀ (ι (j ζ))) (tangent K₁ (ι (j ζ)))
      (b₁ (ι (j ζ))) (k + c) := by
  have : FiniteDimensional ℝ F := FiniteDimensional.complexToReal F
  have : FiniteDimensional ℝ E := FiniteDimensional.complexToReal E
  have h0 : ι (j ζ) ∈ K₀ := (hjA ζ).2 hζ.1
  have h1 : ι (j ζ) ∈ K₁ := (hjB ζ).2 hζ.2
  have hζV : j ζ ∈ V := h.subset_fst h0
  obtain ⟨z, N, hζN, -, hz⟩ := h.exists_coordinates ζ hζV
  have hinj := injective_mfderiv_of_isKahlerEmbedding hι (j ζ)
  have hdm : d = m + 2 := by
    obtain ⟨T, -⟩ := hz.isProductRegion.isInvertible _ hζN
    have h2 := T.toLinearEquiv.finrank_eq
    simp [finrank_prod, finrank_pi_fintype, Complex.finrank_real_complex] at h2
    omega
  let p : (Fin d → ℂ) →ₗ[ℂ] Fin m → ℂ := toComplexLinear
    (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin m → ℂ) π (j ζ) : (Fin d → ℂ) →L[ℝ] Fin m → ℂ)
    fun v => congrArg Prod.fst (hz.isProductRegion.pairDeriv_I_smul _ hζN v)
  let s : (Fin m → ℂ) →ₗ[ℂ] Fin d → ℂ := toComplexLinear
    (mfderiv 𝓘(ℝ, Fin m → ℂ) 𝓘(ℝ, Fin d → ℂ) j ζ : (Fin m → ℂ) →L[ℝ] Fin d → ℂ)
    fun v => h.intertwinesPaths 0 (by simp) ζ v
  obtain ⟨m', e, α, he, hs, hα, hΛ₀, hΛ₁, hk⟩ := hk
  obtain rfl : m' = m := by
    have h2 := finrank_tangent_of_isSubmanifold hA hζ.1
    rwa [hΛ₀, finrank_span_eq_card (he.linearIndependent.restrict_scalars' ℝ), Fintype.card_fin]
      at h2
  -- the basis, read on the manifold
  have hmem : ∀ j, ∃ v : Fin m' → ℂ, differentialAt ι' ζ v = e j := fun j =>
    (mem_tangent_range_iff hι').1 (hs ▸ Submodule.subset_span (mem_range_self j))
  choose f hf using hmem
  have hfe : LinearIndependent ℂ f := LinearIndependent.of_comp (complexDifferential hι' ζ) (by
    rw [show complexDifferential hι' ζ ∘ f = e from funext hf]
    exact he.linearIndependent)
  have hc' : ∀ (c : ℂ) (v : Fin m' → ℂ), differentialAt ι' ζ (c • v) = c • differentialAt ι' ζ v :=
    (complexDifferential hι' ζ).map_smul
  obtain ⟨g, β, hg, hβ, hg₀', hg₁', hsum⟩ := exists_angles_of_section (p := p) (s := s)
    (h.mfderiv_mfderiv hζV) (finrank_comap_tangent hι hK₀ hr₀ h0)
    (finrank_comap_tangent hι hK₁ hr₁ h1) (by
      rw [← Submodule.comap_inf, ht]
      exact LinearMap.ker_eq_bot.2 hinj) hfe hα
    (h.mfderiv_mem_comap_tangent_iff hι' hA hrA hι hK₀ hr₀ h.subset_fst h.mapsTo_fst hjA hζ.1 (by
      simpa only [hf] using hΛ₀))
    (h.mfderiv_mem_comap_tangent_iff hι' hB hrB hι hK₁ hr₁ h.subset_snd h.mapsTo_snd hjB hζ.2 (by
      simpa only [hc', hf] using hΛ₁))
    (fun v hv => by
      have h2 := mfderiv_mem_tangentVectors_of_contMDiffOn h.isOpen h.contMDiffOn h.subset_fst
        (S := j ⁻¹' (ι ⁻¹' K₀)) h.mapsTo_fst ((mem_comap_tangent_iff hι hK₀ hr₀ h0).1 hv)
      rw [h.apply_section ζ hζV] at h2
      exact (mem_comap_tangent_iff hι hK₀ hr₀ h0).2 (mfderiv_mem_tangentVectors
        h.isSmoothEmbedding.contMDiff (fun z hz => hz) h2)) fun v hv hv0 => by
      refine Submodule.mem_comap.2 (?_ : differentialAt (d := d) ι (j ζ) _ ∈ tangent K₁ (ι (j ζ)))
      rw [hι.2.2]
      exact hi v hv hv0
  have hg' : LinearIndependent ℂ fun i => differentialAt (d := d) ι (j ζ) (g i) :=
    hg.map' (complexDifferential hι (j ζ)) (LinearMap.ker_eq_bot.2 hinj)
  have hspan : ∀ {K : Set F} {v : Fin d → Fin d → ℂ}, K ⊆ range ι → Submodule.span ℝ (range v) =
      (tangent K (ι (j ζ))).comap (differentialAt (d := d) ι (j ζ)).toLinearMap →
      tangent K (ι (j ζ)) =
        Submodule.span ℝ (range fun i => differentialAt (d := d) ι (j ζ) (v i)) :=
    fun {K v} hr hv => by
      rw [← map_comap_tangent hι hr, ← hv, Submodule.map_span, ← range_comp]
      rfl
  have e₀ := hspan hr₀ hg₀'
  have e₁ := hspan hr₁ hg₁'
  have hc'' : ∀ (c : ℂ) (v : Fin d → ℂ), differentialAt (d := d) ι (j ζ) (c • v) =
      c • differentialAt (d := d) ι (j ζ) v := (complexDifferential hι (j ζ)).map_smul
  simp only [hc''] at e₁
  obtain ⟨n, hn⟩ := phase_rotated hg' (e₀ ▸ hg₀.2 _ h0) (e₁ ▸ hg₁.2 _ h1)
  refine ⟨d, _, β, hg', ?_, hβ, e₀, e₁, ?_⟩
  · have h2 := congrArg (Submodule.map (complexDifferential hι (j ζ)))
      (hg.span_eq_top_of_card_eq_finrank' (by simp))
    rw [Submodule.map_span, ← range_comp, Submodule.map_top] at h2
    refine (congrArg (Submodule.restrictScalars ℝ) h2).trans (Submodule.ext fun w => ?_)
    exact (mem_tangent_range_iff hι).symm
  · have h2 : k + c = n + d := by
      have h3 : ((k + c - (n + d) : ℤ) : ℝ) =
          -(b₁ (ι (j ζ)) - b₀ (ι (j ζ)) - (a₁ - a₀) - (c - 1)) := by
        push_cast
        rw [← hn, hk, hsum, hdm]
        push_cast
        ring
      have h4 : |((k + c - (n + d) : ℤ) : ℝ)| < 1 := by rwa [h3, abs_neg]
      have h5 := Int.abs_lt_one_iff.1 (by exact_mod_cast h4)
      omega
    rw [h2]
    push_cast
    linarith

end SeidelSmith
