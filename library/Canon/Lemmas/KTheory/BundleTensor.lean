import Canon.Lemmas.KTheory.BundleCharts

/-!
# The tensor product of vector bundles

The tensor products of the fibres of two complex vector bundles are the fibres of a vector bundle
for which the product of vectors is continuous.
-/

noncomputable section

open Bundle Topology TensorProduct

namespace Supplements.AlgebraClasses

variable {X : Type} [TopologicalSpace X]

/-- Bilinear functions of continuous vectors are continuous. -/
theorem continuousAt_tmul {Z : Type*} [TopologicalSpace Z] {F F' F'' : Type*} [NormedAddCommGroup F]
    [NormedSpace ℂ F] [FiniteDimensional ℂ F] [NormedAddCommGroup F'] [NormedSpace ℂ F']
    [FiniteDimensional ℂ F'] [NormedAddCommGroup F''] [NormedSpace ℂ F'']
    (L : F ⊗[ℂ] F' →ₗ[ℂ] F'') {u : Z → F} {v : Z → F'} {z₀ : Z} (hu : ContinuousAt u z₀)
    (hv : ContinuousAt v z₀) : ContinuousAt (fun z => L (u z ⊗ₜ v z)) z₀ :=
  continuousAt_family_apply (T := fun z => L ∘ₗ TensorProduct.mk ℂ F F' (u z)) (fun w =>
    (L ∘ₗ (TensorProduct.mk ℂ F F').flip w).continuous_of_finiteDimensional.continuousAt.comp hu) hv

/-- The sum of two continuous vectors in the sum of two bundles. -/
theorem continuousAt_whitneySum {ξ η : ComplexVectorBundle X} {Z : Type*} [TopologicalSpace Z]
    {b : Z → X} {u : ∀ z, ξ.E (b z)} {v : ∀ z, η.E (b z)} {z₀ : Z}
    (hu : ContinuousAt (fun z => (⟨b z, u z⟩ : TotalSpace ℂ ξ.E)) z₀)
    (hv : ContinuousAt (fun z => (⟨b z, v z⟩ : TotalSpace ℂ η.E)) z₀) :
    ContinuousAt (fun z => (⟨b z, (u z, v z)⟩ : TotalSpace ℂ (ξ.whitneySum η).E)) z₀ :=
  (IsInducing.induced fun p : TotalSpace ℂ (fun x => ξ.E x × η.E x) =>
    ((⟨p.1, p.2.1⟩ : TotalSpace ℂ ξ.E), (⟨p.1, p.2.2⟩ : TotalSpace ℂ η.E))).continuousAt_iff.2
      (hu.prodMk hv)

section Charts

variable {ξ η : ComplexVectorBundle X} (c : LocalChart ξ) (d : LocalChart η)

/-- The coordinates of the tensor product of two coordinate spaces. -/
def tensorBasis (m n : ℕ) : (Fin m → ℂ) ⊗[ℂ] (Fin n → ℂ) ≃ₗ[ℂ]
    (Fin (Module.finrank ℂ ((Fin m → ℂ) ⊗[ℂ] (Fin n → ℂ))) → ℂ) :=
  (Module.finBasis ℂ _).equivFun

/-- The coordinates of the tensor product of two fibres. -/
def tensorCoord (x : X) : ξ.E x ⊗[ℂ] η.E x →ₗ[ℂ]
    (Fin (Module.finrank ℂ ((Fin c.rank → ℂ) ⊗[ℂ] (Fin d.rank → ℂ))) → ℂ) :=
  (tensorBasis _ _).toLinearMap ∘ₗ TensorProduct.map (c.coord x) (d.coord x)

/-- The tensor with given coordinates. -/
def tensorVec (x : X) : (Fin (Module.finrank ℂ ((Fin c.rank → ℂ) ⊗[ℂ] (Fin d.rank → ℂ))) → ℂ) →ₗ[ℂ]
    ξ.E x ⊗[ℂ] η.E x :=
  TensorProduct.map (c.vec x) (d.vec x) ∘ₗ (tensorBasis _ _).symm.toLinearMap

/-- A tensor over the domain of two charts is determined by its coordinates. -/
theorem tensorVec_tensorCoord {x : X} (hx : x ∈ c.dom ∩ d.dom) (t : ξ.E x ⊗[ℂ] η.E x) :
    tensorVec c d x (tensorCoord c d x t) = t := by
  have h : TensorProduct.map (c.vec x) (d.vec x) ∘ₗ TensorProduct.map (c.coord x) (d.coord x) =
      .id := by
    rw [← TensorProduct.map_comp, ← TensorProduct.map_id]
    exact congrArg₂ _ (LinearMap.ext (c.vec_coord x hx.1)) (LinearMap.ext (d.vec_coord x hx.2))
  rw [tensorVec, tensorCoord, LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, ← LinearMap.comp_apply, h,
    LinearMap.id_apply]

/-- All coordinates occur over the domain of two charts. -/
theorem tensorCoord_tensorVec {x : X} (hx : x ∈ c.dom ∩ d.dom) (v) :
    tensorCoord c d x (tensorVec c d x v) = v := by
  have h : TensorProduct.map (c.coord x) (d.coord x) ∘ₗ TensorProduct.map (c.vec x) (d.vec x) =
      .id := by
    rw [← TensorProduct.map_comp, ← TensorProduct.map_id]
    exact congrArg₂ _ (LinearMap.ext (c.coord_vec x hx.1)) (LinearMap.ext (d.coord_vec x hx.2))
  rw [tensorVec, tensorCoord, LinearMap.comp_apply, LinearMap.comp_apply,
    ← LinearMap.comp_apply (TensorProduct.map _ _), h, LinearMap.id_apply, LinearEquiv.coe_coe,
    LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]

/-- A linear function of tensors with fixed coordinates is continuous if it is so for products. -/
theorem continuousAt_tensorVec {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] {Z : Type*}
    [TopologicalSpace Z] {b : Z → X} {z₀ : Z} (k : ∀ z, ξ.E (b z) ⊗[ℂ] η.E (b z) →ₗ[ℂ] F)
    (hk : ∀ u v, ContinuousAt (fun z => k z (c.vec (b z) u ⊗ₜ d.vec (b z) v)) z₀) (v) :
    ContinuousAt (fun z => k z (tensorVec c d (b z) v)) z₀ := by
  show ContinuousAt (fun z => k z (TensorProduct.map (c.vec (b z)) (d.vec (b z))
    ((tensorBasis _ _).symm v))) z₀
  induction (tensorBasis _ _).symm v using TensorProduct.induction_on with
  | zero => simpa using continuousAt_const
  | tmul u v => simpa using hk u v
  | add s t hs ht => exact (hs.add ht).congr (.of_forall fun z => by simp)

end Charts

section Universal

variable {ξ η ζ ζ' : ComplexVectorBundle X} (m : ∀ x, ξ.E x ⊗[ℂ] η.E x ≃ₗ[ℂ] ζ.E x)
  (hm : Continuous fun p : TotalSpace ℂ (ξ.whitneySum η).E =>
    (⟨p.proj, m p.proj (p.snd.1 ⊗ₜ p.snd.2)⟩ : TotalSpace ℂ ζ.E))

include hm in
/-- **Maps out of a tensor product of bundles** are continuous if they are so on the products of
vectors. -/
theorem continuousAt_of_tmul (g : ∀ x, ζ.E x →ₗ[ℂ] ζ'.E x) {p₀ : TotalSpace ℂ ζ.E}
    (hg : ∀ p : TotalSpace ℂ (ξ.whitneySum η).E, p.proj = p₀.proj →
      ContinuousAt (fun p : TotalSpace ℂ (ξ.whitneySum η).E =>
        (⟨p.proj, g p.proj (m p.proj (p.snd.1 ⊗ₜ p.snd.2))⟩ : TotalSpace ℂ ζ'.E)) p) :
    ContinuousAt (fun p : TotalSpace ℂ ζ.E => (⟨p.proj, g p.proj p.snd⟩ : TotalSpace ℂ ζ'.E))
      p₀ := by
  obtain ⟨c₁, h₁⟩ := exists_localChart ξ p₀.proj
  obtain ⟨c₂, h₂⟩ := exists_localChart η p₀.proj
  obtain ⟨c, h⟩ := exists_localChart ζ p₀.proj
  obtain ⟨c', h'⟩ := exists_localChart ζ' p₀.proj
  have hp : ContinuousAt (fun p : TotalSpace ℂ ζ.E => p.proj) p₀ := ζ.continuous_proj.continuousAt
  have key : ∀ {ω : ComplexVectorBundle X} (d : LocalChart ω) (_ : p₀.proj ∈ d.dom)
      (k : ∀ x, ξ.E x ⊗[ℂ] η.E x →ₗ[ℂ] ω.E x)
      (_ : ∀ p : TotalSpace ℂ (ξ.whitneySum η).E, p.proj = p₀.proj →
        ContinuousAt (fun p : TotalSpace ℂ (ξ.whitneySum η).E =>
          (⟨p.proj, k p.proj (p.snd.1 ⊗ₜ p.snd.2)⟩ : TotalSpace ℂ ω.E)) p) v,
      ContinuousAt (fun p : TotalSpace ℂ ζ.E =>
        d.coord p.proj (k p.proj (tensorVec c₁ c₂ p.proj v))) p₀ := fun d hd k hk v =>
    continuousAt_tensorVec c₁ c₂ (fun p : TotalSpace ℂ ζ.E => d.coord p.proj ∘ₗ k p.proj)
      (fun u v => ((d.continuousAt_iff (s := fun p : TotalSpace ℂ ζ.E =>
        k p.proj (c₁.vec p.proj u ⊗ₜ c₂.vec p.proj v)) hd).1 (ContinuousAt.comp
          (f := fun p : TotalSpace ℂ ζ.E =>
            (⟨p.proj, (c₁.vec p.proj u, c₂.vec p.proj v)⟩ : TotalSpace ℂ (ξ.whitneySum η).E))
          (hk _ rfl) (continuousAt_whitneySum (c₁.continuousAt_vec h₁ hp continuousAt_const)
            (c₂.continuousAt_vec h₂ hp continuousAt_const)))).2) v
  have hU : ∀ᶠ p : TotalSpace ℂ ζ.E in 𝓝 p₀, p.proj ∈ c₁.dom ∩ c₂.dom :=
    hp ((c₁.isOpen_dom.inter c₂.isOpen_dom).mem_nhds ⟨h₁, h₂⟩)
  have hσ : ContinuousAt (fun p : TotalSpace ℂ ζ.E =>
      tensorCoord c₁ c₂ p.proj ((m p.proj).symm p.snd)) p₀ := by
    refine continuousAt_of_family_apply (T := fun p : TotalSpace ℂ ζ.E =>
      c.coord p.proj ∘ₗ (m p.proj).toLinearMap ∘ₗ tensorVec c₁ c₂ p.proj)
      (key c h (fun x => (m x).toLinearMap) fun p _ => hm.continuousAt) ?_ ?_
    · exact (c.coord_injective h).comp ((m _).injective.comp
        (Function.LeftInverse.injective (tensorCoord_tensorVec c₁ c₂ ⟨h₁, h₂⟩)))
    · refine (((c.continuousAt_iff (b := fun p : TotalSpace ℂ ζ.E => p.proj)
        (s := fun p => p.snd) h).1 continuousAt_id).2).congr ?_
      filter_upwards [hU] with p hx
      simp [tensorVec_tensorCoord c₁ c₂ hx]
  refine (c'.continuousAt_iff h').2 ⟨hp, ?_⟩
  refine (continuousAt_family_apply (T := fun p : TotalSpace ℂ ζ.E =>
    c'.coord p.proj ∘ₗ (g p.proj ∘ₗ (m p.proj).toLinearMap) ∘ₗ tensorVec c₁ c₂ p.proj)
    (key c' h' (fun x => g x ∘ₗ (m x).toLinearMap) hg) hσ).congr ?_
  filter_upwards [hU] with p hx
  simp [tensorVec_tensorCoord c₁ c₂ hx]

end Universal

section Existence

variable (ξ η : ComplexVectorBundle X)

/-- The tensor products of the fibres of two bundles, with their local coordinates. -/
def tensorFamily : ChartedFamily fun x => ξ.E x ⊗[ℂ] η.E x where
  dom i := (exists_localChart ξ i).choose.dom ∩ (exists_localChart η i).choose.dom
  rank i := _
  coord i := tensorCoord (exists_localChart ξ i).choose (exists_localChart η i).choose
  vec i := tensorVec (exists_localChart ξ i).choose (exists_localChart η i).choose
  isOpen_dom i := (LocalChart.isOpen_dom _).inter (LocalChart.isOpen_dom _)
  mem_dom i := ⟨(exists_localChart ξ i).choose_spec, (exists_localChart η i).choose_spec⟩
  vec_coord i y hy := tensorVec_tensorCoord _ _ hy
  coord_vec i y hy := tensorCoord_tensorVec _ _ hy
  continuousAt_change i j w y hy :=
    continuousAt_tensorVec (b := id) _ _ (fun z => tensorCoord _ _ z) (fun u v => by
      have h := continuousAt_tmul (tensorBasis _ _).toLinearMap
        (((exists_localChart ξ j).choose.continuousAt_iff hy.2.1).1
          ((exists_localChart ξ i).choose.continuousAt_vec hy.1.1 continuousAt_id
            (continuousAt_const (y := u)))).2
        (((exists_localChart η j).choose.continuousAt_iff hy.2.2).1
          ((exists_localChart η i).choose.continuousAt_vec hy.1.2 continuousAt_id
            (continuousAt_const (y := v)))).2
      simpa [tensorCoord] using h) w

/-- The product of vectors is continuous. -/
theorem continuous_tensorFamily_tmul : Continuous fun p : TotalSpace ℂ (ξ.whitneySum η).E =>
    (⟨p.proj, p.snd.1 ⊗ₜ p.snd.2⟩ : TotalSpace ℂ (tensorFamily ξ η).toBundle.E) := by
  refine continuous_iff_continuousAt.2 fun p₀ => ?_
  refine (((tensorFamily ξ η).localChart p₀.proj).continuousAt_iff
    (s := fun p : TotalSpace ℂ (ξ.whitneySum η).E => p.snd.1 ⊗ₜ p.snd.2)
    ((tensorFamily ξ η).mem_dom p₀.proj)).2 ⟨(ξ.whitneySum η).continuous_proj.continuousAt, ?_⟩
  have hd : Continuous fun p : TotalSpace ℂ (ξ.whitneySum η).E =>
      ((⟨p.1, p.2.1⟩ : TotalSpace ℂ ξ.E), (⟨p.1, p.2.2⟩ : TotalSpace ℂ η.E)) :=
    continuous_induced_dom
  exact continuousAt_tmul (tensorBasis _ _).toLinearMap
    (((exists_localChart ξ p₀.proj).choose.continuousAt_iff
      (exists_localChart ξ p₀.proj).choose_spec).1 hd.fst.continuousAt).2
    (((exists_localChart η p₀.proj).choose.continuousAt_iff
      (exists_localChart η p₀.proj).choose_spec).1 hd.snd.continuousAt).2

end Existence

end Supplements.AlgebraClasses
