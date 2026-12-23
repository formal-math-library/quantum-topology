import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Gradings.Images

/-!
# Paths of exact Lagrangian submanifolds

A compact Lagrangian submanifold moves through the members of a family of submanifolds of a
Hermitian space and stays exact.  Transport, Hamiltonian isotopies and families of vanishing cycles
are of this kind.

## Main definitions and results

* `FurtherTheory.SymplecticKhovanov.IsExactPath`
* `FurtherTheory.SymplecticKhovanov.IsExactPath.comp`: exact maps of the members carry such a path
  to another one.
-/

open Set Function EmbeddedKahler
open scoped ContDiff

namespace FurtherTheory.SymplecticKhovanov

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {d : ℕ}

/-- The maps `f r`, for `r` in `[0, 1]`, move the compact submanifold `L` of dimension `d` through
exact Lagrangian submanifolds of the members `F r` of a family, starting with `L` itself. -/
structure IsExactPath (d : ℕ) (F : ℝ → Set E) (L : Set E) (f : ℝ → E → E) : Prop where
  isCompact : IsCompact L
  isSubmanifold : HigherBord.IsSubmanifold d L
  contDiff : ContDiff ℝ ∞ (uncurry f)
  zero : ∀ y ∈ L, f 0 y = y
  mapsTo : ∀ r ∈ Icc (0 : ℝ) 1, MapsTo (f r) L (F r)
  injOn : ∀ r ∈ Icc (0 : ℝ) 1, InjOn (f r) L
  injective_fderiv : ∀ r ∈ Icc (0 : ℝ) 1, ∀ y ∈ L, ∀ v ∈ tangent L y, fderiv ℝ (f r) y v = 0 → v = 0
  exact : ∃ k : ℝ → E → ℝ, ContDiff ℝ ∞ (uncurry k) ∧ ∀ r ∈ Icc (0 : ℝ) 1, ∀ y ∈ L,
    ∀ v ∈ tangent L y, liouvilleForm (f r y) (fderiv ℝ (f r) y v) = fderiv ℝ (k r) y v

/-- The members of a smooth path of maps are differentiable. -/
theorem differentiable_of_uncurry {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {g : ℝ → V → W} (h : ContDiff ℝ ∞ (uncurry g))
    (r : ℝ) : Differentiable ℝ (g r) :=
  (h.comp (contDiff_prodMk_right r)).differentiable (by simp)

/-- Maps that agree on a set have the same derivatives along it. -/
theorem fderiv_apply_eq_of_eqOn {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {A : Set E}
    {f g : E → V} {y : E} (hf : DifferentiableAt ℝ f y) (hg : DifferentiableAt ℝ g y)
    (h : EqOn f g A) (hy : y ∈ A) {v : E} (hv : v ∈ tangent A y) :
    fderiv ℝ f y v = fderiv ℝ g y v :=
  LinearMap.eqOn_span (f := (fderiv ℝ f y : E →ₗ[ℝ] V)) (g := fderiv ℝ g y)
    (hf.hasFDerivAt.hasFDerivWithinAt.unique_on
      (hg.hasFDerivAt.hasFDerivWithinAt.congr h (h hy))) hv

/-- The derivative of a map carries tangent vectors to such. -/
theorem fderiv_mem_tangent {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {A : Set E}
    {B : Set V} {f : E → V} {y : E} (hf : DifferentiableAt ℝ f y) (h : MapsTo f A B) {v : E}
    (hv : v ∈ tangent A y) : fderiv ℝ f y v ∈ tangent B (f y) := by
  have h1 : tangent A y ≤ (tangent B (f y)).comap (fderiv ℝ f y : E →ₗ[ℝ] V) :=
    Submodule.span_le.2 fun w hw => Submodule.subset_span (tangentConeAt_mono h.image_subset
      (hf.hasFDerivAt.hasFDerivWithinAt.mapsTo_tangent_cone hw))
  exact h1 hv

namespace IsExactPath

variable {F F' : ℝ → Set E} {A : Set E} {f : ℝ → E → E}

/-- Only the members at the times of the path matter. -/
theorem congr (h : IsExactPath d F A f) (hF : ∀ r ∈ Icc (0 : ℝ) 1, F r = F' r) :
    IsExactPath d F' A f :=
  { h with mapsTo := fun r hr => hF r hr ▸ h.mapsTo r hr }

/-- **Exact maps carry paths of exact Lagrangians to such.** -/
theorem comp {E' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [FiniteDimensional ℂ E]
    [FiniteDimensional ℂ E'] (hf : IsExactPath d F A f) {F' : ℝ → Set E'} {Φ : ℝ → E → E'}
    {Ψ : E' → E} (hΦ : ContDiff ℝ ∞ (uncurry Φ)) (hΨ : ContDiff ℝ ∞ Ψ)
    (hΨΦ : ∀ y ∈ A, Ψ (Φ 0 y) = y) (hmaps : ∀ r ∈ Icc (0 : ℝ) 1, MapsTo (Φ r) (F r) (F' r))
    (hinj : ∀ r ∈ Icc (0 : ℝ) 1, InjOn (Φ r) (F r))
    (himm : ∀ r ∈ Icc (0 : ℝ) 1, ∀ y ∈ F r, ∀ v ∈ tangent (F r) y, fderiv ℝ (Φ r) y v = 0 → v = 0)
    {c : ℝ → ℝ} (hc : ContDiff ℝ ∞ c) {κ : ℝ → E → ℝ} (hκ : ContDiff ℝ ∞ (uncurry κ))
    (hexact : ∀ r ∈ Icc (0 : ℝ) 1, ∀ y ∈ F r, ∀ v ∈ tangent (F r) y,
      liouvilleForm (Φ r y) (fderiv ℝ (Φ r) y v) = c r * liouvilleForm y v + fderiv ℝ (κ r) y v) :
    IsExactPath d F' (Φ 0 '' A) fun r y => Φ r (f r (Ψ y)) := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hΦd := differentiable_of_uncurry hΦ
  have hfd := differentiable_of_uncurry hf.contDiff
  have hΨd := hΨ.differentiable (by simp)
  have hA : A ⊆ F 0 := fun y hy => hf.zero y hy ▸ hf.mapsTo 0 h0 hy
  have hAt : ∀ y, tangent A y ≤ tangent (F 0) y := fun y =>
    Submodule.span_mono (tangentConeAt_mono hA)
  obtain ⟨hS, hT⟩ := isSubmanifold_image hf.isCompact hf.isSubmanifold (f := Φ 0)
    (hΦ.comp (contDiff_prodMk_right 0)) ((hinj 0 h0).mono hA)
    fun y hy v hv => himm 0 h0 y (hA hy) v (hAt y hv)
  -- the tangent vectors of the image
  have hvec : ∀ y ∈ A, ∀ v ∈ tangent (Φ 0 '' A) (Φ 0 y), ∃ w ∈ tangent A y,
      fderiv ℝ Ψ (Φ 0 y) v = w ∧ fderiv ℝ (Φ 0) y w = v := fun y hy v hv => by
    rw [hT y hy] at hv
    obtain ⟨w, hw, rfl⟩ := hv
    refine ⟨w, hw, ?_, rfl⟩
    have h1 := fderiv_apply_eq_of_eqOn (f := Ψ ∘ Φ 0) (g := id)
      ((hΨd _).comp y (hΦd 0 y)) differentiableAt_id hΨΦ hy hw
    rwa [fderiv_comp y (hΨd _) (hΦd 0 y), fderiv_id] at h1
  have hder : ∀ r, ∀ y ∈ A, HasFDerivAt (fun x => f r (Ψ x))
      ((fderiv ℝ (f r) y).comp (fderiv ℝ Ψ (Φ 0 y))) (Φ 0 y) := fun r y hy => by
    have h1 := (hfd r (Ψ (Φ 0 y))).hasFDerivAt.comp (Φ 0 y)
      (hΨd (Φ 0 y)).hasFDerivAt
    rwa [hΨΦ y hy] at h1
  have hder' : ∀ r, ∀ y ∈ A, HasFDerivAt (fun x => Φ r (f r (Ψ x)))
      ((fderiv ℝ (Φ r) (f r y)).comp ((fderiv ℝ (f r) y).comp (fderiv ℝ Ψ (Φ 0 y)))) (Φ 0 y) :=
    fun r y hy => by
      have h1 := (hΦd r (f r (Ψ (Φ 0 y)))).hasFDerivAt.comp (Φ 0 y) (hder r y hy)
      rwa [hΨΦ y hy] at h1
  obtain ⟨k, hk, hk'⟩ := hf.exact
  refine ⟨hf.isCompact.image (hΦd 0).continuous, hS, ?_, ?_, ?_, ?_, ?_,
    fun r y => c r * k r (Ψ y) + κ r (f r (Ψ y)), ?_, ?_⟩
  · exact hΦ.comp (contDiff_fst.prodMk (hf.contDiff.comp
      (contDiff_fst.prodMk (hΨ.comp contDiff_snd))))
  · rintro _ ⟨y, hy, rfl⟩
    rw [hΨΦ y hy, hf.zero y hy]
  · rintro r hr _ ⟨y, hy, rfl⟩
    simp only [hΨΦ y hy]
    exact hmaps r hr (hf.mapsTo r hr hy)
  · rintro r hr _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩ h
    simp only [hΨΦ y hy, hΨΦ z hz] at h
    rw [hf.injOn r hr hy hz (hinj r hr (hf.mapsTo r hr hy) (hf.mapsTo r hr hz) h)]
  · rintro r hr _ ⟨y, hy, rfl⟩ v hv h
    obtain ⟨w, hw, h1, rfl⟩ := hvec y hy v hv
    rw [(hder' r y hy).fderiv] at h
    simp only [ContinuousLinearMap.comp_apply, h1] at h
    rw [hf.injective_fderiv r hr y hy w hw (himm r hr _ (hf.mapsTo r hr hy) _
      (fderiv_mem_tangent (hfd r y) (hf.mapsTo r hr) hw) h), map_zero]
  · exact ((hc.comp contDiff_fst).mul (hk.comp (contDiff_fst.prodMk (hΨ.comp contDiff_snd)))).add
      (hκ.comp (contDiff_fst.prodMk (hf.contDiff.comp
        (contDiff_fst.prodMk (hΨ.comp contDiff_snd)))))
  · rintro r hr _ ⟨y, hy, rfl⟩ v hv
    obtain ⟨w, hw, h1, rfl⟩ := hvec y hy v hv
    have h2 := (differentiable_of_uncurry hk r (Ψ (Φ 0 y))).hasFDerivAt.comp (Φ 0 y)
      (hΨd (Φ 0 y)).hasFDerivAt
    have h3 := (differentiable_of_uncurry hκ r (f r (Ψ (Φ 0 y)))).hasFDerivAt.comp (Φ 0 y)
      (hder r y hy)
    rw [hΨΦ y hy] at h2 h3
    have h4 : HasFDerivAt (fun y => c r * k r (Ψ y) + κ r (f r (Ψ y))) _ (Φ 0 y) :=
      (h2.const_mul (c r)).add h3
    rw [h4.fderiv, (hder' r y hy).fderiv]
    simp only [ContinuousLinearMap.comp_apply, add_apply, smul_apply, h1, hΨΦ y hy, smul_eq_mul]
    rw [hexact r hr _ (hf.mapsTo r hr hy) _
      (fderiv_mem_tangent (hfd r y) (hf.mapsTo r hr) hw), hk' r hr y hy w hw]

end IsExactPath

end FurtherTheory.SymplecticKhovanov
