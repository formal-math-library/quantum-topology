/-
Regular differentials under biholomorphisms.
-/
import Canon.Lemmas.GromovWitten.Hodge.Coefficient
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.Analytic
import Canon.Lemmas.StableMappingClass.Moduli.Basic.Isomorphism
import Canon.Lemmas.StableMappingClass.Moduli.Covers.Deformation.Transfer

/-!
# Regular differentials under biholomorphisms

A biholomorphism of two surfaces carries regular differentials over to regular differentials when
it carries the points over the nodes to such points.  So an isomorphism of curves gives an
isomorphism of their spaces of regular differentials.

## Main definitions

* `RiemannSurface.comapCoordinate`: a coordinate read through a biholomorphism.
* `RiemannSurface.mapForm`: the image of a differential.
* `RiemannSurface.regularMap`: the isomorphism given by an isomorphism of curves.

## Main results

* `RiemannSurface.mapForm_mem_regularOneForms`.
* `RiemannSurface.coefficient_regularMap`: the coefficients of the image of a differential.
-/

open Filter Set Topology StableMappingClass.Moduli
open scoped Manifold ContDiff

noncomputable section

namespace RiemannSurface

variable {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
  [TopologicalSpace Y] [ChartedSpace ℂ Y] [RiemannSurface Y] (e : Biholomorph X Y) {κ κ' : Type*}
  {node : κ → X × X} {nodeY : κ' → Y × Y}

/-- A coordinate of `Y`, read on `X` through a biholomorphism. -/
def comapCoordinate (φ : OpenPartialHomeomorph Y ℂ) : OpenPartialHomeomorph X ℂ :=
  (biholHomeomorph e).transOpenPartialHomeomorph φ

/-- A coordinate read through a biholomorphism is holomorphic. -/
theorem comapCoordinate_mem {φ : OpenPartialHomeomorph Y ℂ}
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω Y) :
    comapCoordinate e φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω X := by
  have hd : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (comapCoordinate e φ) (comapCoordinate e φ).source :=
    ((contMDiffOn_of_mem_maximalAtlas hφ).mdifferentiableOn (by simp)).comp
      e.mdifferentiable_toFun.mdifferentiableOn fun _ hy => hy
  exact OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _
    (contMDiffOn_omega_of_mdifferentiableOn (comapCoordinate e φ).open_source hd)
    (contMDiffOn_omega_of_mdifferentiableOn (comapCoordinate e φ).open_target
      (mdifferentiableOn_symm_of_holomorphic hd))

/-- The image of a differential under a biholomorphism, set to zero at the points over the nodes
of the target. -/
def mapForm (nodeY : κ' → Y × Y) (θ : atlas ℂ X → ℂ → ℂ) : atlas ℂ Y → ℂ → ℂ := fun f =>
  (f.1.target ∩ f.1.symm ⁻¹' (branches nodeY)ᶜ).indicator fun w =>
    coefficient (comapCoordinate e f.1) (e.toEquiv.symm (f.1.symm w)) θ

/-- The coefficients of the image of a differential. -/
theorem coefficient_mapForm {φ : OpenPartialHomeomorph Y ℂ}
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω Y) {x : X} (hx : e.toEquiv x ∈ φ.source)
    (hb : e.toEquiv x ∉ branches nodeY) (θ : atlas ℂ X → ℂ → ℂ) :
    coefficient φ (e.toEquiv x) (mapForm e nodeY θ) = coefficient (comapCoordinate e φ) x θ := by
  set χ := chartAt ℂ (e.toEquiv x)
  have hχ : χ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω Y := IsManifold.chart_mem_maximalAtlas _
  have hxχ : e.toEquiv x ∈ χ.source := mem_chart_source ℂ _
  have h0 : χ (e.toEquiv x) ∈ χ.target ∩ χ.symm ⁻¹' (branches nodeY)ᶜ :=
    ⟨χ.map_source hxχ, by rwa [mem_preimage, χ.left_inv hxχ]⟩
  have h1 : mapForm e nodeY θ ⟨χ, chart_mem_atlas ℂ _⟩ (χ (e.toEquiv x)) =
      coefficient (comapCoordinate e χ) x θ :=
    (indicator_of_mem h0 _).trans (by rw [χ.left_inv hxχ, e.toEquiv.symm_apply_apply])
  rw [coefficient_apply, h1, coefficient_eq_mul_deriv (comapCoordinate_mem e hφ)
    (comapCoordinate_mem e hχ) hx hxχ]
  congr 2
  funext w
  exact congrArg χ (e.toEquiv.apply_symm_apply _).symm

/-- **The image of a regular differential is regular** when the points over nodes go to points over
nodes and the residues at the nodes of the target are opposite. -/
theorem mapForm_mem_regularOneForms [Finite κ] [Finite κ'] {θ : atlas ℂ X → ℂ → ℂ}
    (hθ : θ ∈ regularOneForms node) (hb : ∀ x ∈ branches node, e.toEquiv x ∈ branches nodeY)
    (hres : ∀ k, ∃ r, HasSimpleResidue θ (e.toEquiv.symm (nodeY k).1) r ∧
      HasSimpleResidue θ (e.toEquiv.symm (nodeY k).2) (-r)) :
    mapForm e nodeY θ ∈ regularOneForms nodeY := by
  have hfin : (branches nodeY).Finite := (finite_range _).union (finite_range _)
  have hatlas : ∀ f : atlas ℂ Y, f.1 ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω Y := fun f =>
    IsManifold.subset_maximalAtlas f.2
  have hval : ∀ f : atlas ℂ Y, ∀ w ∈ f.1.target ∩ f.1.symm ⁻¹' (branches nodeY)ᶜ,
      mapForm e nodeY θ f w =
        coefficient (comapCoordinate e f.1) ((comapCoordinate e f.1).symm w) θ := fun f w hw =>
    indicator_of_mem hw _
  have happly : ∀ (f : atlas ℂ Y) w, e.toEquiv ((comapCoordinate e f.1).symm w) = f.1.symm w :=
    fun f w => e.toEquiv.apply_symm_apply _
  have hopen : ∀ f : atlas ℂ Y, IsOpen (f.1.target ∩ f.1.symm ⁻¹' (branches nodeY)ᶜ) := fun f =>
    f.1.isOpen_inter_preimage_symm hfin.isClosed.isOpen_compl
  refine ⟨fun f f' => ⟨fun w hw => ?_, fun w hw => indicator_of_notMem hw _, fun w hw => ?_⟩,
    fun k => ?_⟩
  · refine (DifferentiableAt.congr_of_eventuallyEq (differentiableAt_coefficient hθ
      (comapCoordinate_mem e (hatlas f)) (w := w) hw.1 fun h => hw.2 ?_) ?_).differentiableWithinAt
    · have h' := hb _ h
      rwa [happly] at h'
    · filter_upwards [(hopen f).mem_nhds hw] with v hv using hval f v hv
  · simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source, mem_inter_iff,
      mem_preimage] at hw
    have hfw : f.1.symm (f.1 (f'.1.symm w)) = f'.1.symm w := f.1.left_inv hw.2
    simp only [OpenPartialHomeomorph.coe_trans, Function.comp_apply]
    by_cases hw' : f'.1.symm w ∈ branches nodeY
    · refine (indicator_of_notMem (fun h => h.2 hw') _).trans ?_
      rw [show mapForm e nodeY θ f (f.1 (f'.1.symm w)) = 0 from
        indicator_of_notMem (fun h => h.2 (by rwa [hfw])) _, zero_mul]
    · have h1 : (comapCoordinate e f.1).symm (f.1 (f'.1.symm w)) =
          (comapCoordinate e f'.1).symm w := congrArg e.toEquiv.symm hfw
      have h2 : e.toEquiv ((comapCoordinate e f'.1).symm w) ∈ f.1.source := by
        rw [happly]
        exact hw.2
      rw [hval f' w ⟨hw.1, hw'⟩, hval f _ ⟨f.1.map_source hw.2, by rwa [mem_preimage, hfw]⟩, h1,
        coefficient_eq_mul_deriv (comapCoordinate_mem e (hatlas f'))
          (comapCoordinate_mem e (hatlas f)) ((comapCoordinate e f'.1).map_target hw.1) h2,
        (comapCoordinate e f'.1).right_inv hw.1]
      congr 2
      funext v
      exact congrArg f.1 (happly f' v)
  · have hlim : ∀ {y : Y} {r : ℂ}, HasSimpleResidue θ (e.toEquiv.symm y) r →
        HasSimpleResidue (mapForm e nodeY θ) y r := fun {y r} hr => by
      set χ := chartAt ℂ y
      have hy : χ (e.toEquiv (e.toEquiv.symm y)) = χ y := by rw [e.toEquiv.apply_symm_apply]
      have h1 := hr.tendsto_coefficient hθ (comapCoordinate_mem e (hatlas ⟨χ, chart_mem_atlas ℂ y⟩))
        (show e.toEquiv (e.toEquiv.symm y) ∈ χ.source by
          rw [e.toEquiv.apply_symm_apply]; exact mem_chart_source ℂ y)
      rw [show comapCoordinate e χ (e.toEquiv.symm y) = χ y from hy] at h1
      refine h1.congr' ?_
      filter_upwards [(tendsto_chartAt_symm_punctured y).eventually (mem_nhdsWithin_of_mem_nhds
          ((hfin.sdiff (t := {y})).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl)),
        (tendsto_chartAt_symm_punctured y).eventually self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (χ.open_target.mem_nhds (mem_chart_target ℂ y))]
        with v hv hne hvt
      rw [hval ⟨χ, chart_mem_atlas ℂ y⟩ v ⟨hvt, fun h => hv ⟨h, hne⟩⟩]
    obtain ⟨r, h1, h2⟩ := hres k
    exact ⟨r, hlim h1, hlim h2⟩

/-- The image of a differential is linear in the differential. -/
theorem mapForm_add (θ η : atlas ℂ X → ℂ → ℂ) :
    mapForm e nodeY (θ + η) = mapForm e nodeY θ + mapForm e nodeY η := by
  ext f w
  simp only [mapForm, map_add, Pi.add_apply]
  exact congrFun (indicator_add _ _ _) w

/-- The image of a differential is linear in the differential. -/
theorem mapForm_smul (c : ℂ) (θ : atlas ℂ X → ℂ → ℂ) :
    mapForm e nodeY (c • θ) = c • mapForm e nodeY θ := by
  ext f w
  simp only [mapForm, map_smul, Pi.smul_apply]
  exact congrFun (indicator_const_smul _ c _) w

/-- A regular differential is determined by its coefficients off the points over the nodes. -/
theorem regularOneForms_ext {θ η : regularOneForms node} (h : ∀ x ∉ branches node,
    coefficient (chartAt ℂ x) x (θ : atlas ℂ X → ℂ → ℂ) =
      coefficient (chartAt ℂ x) x (η : atlas ℂ X → ℂ → ℂ)) : θ = η := by
  refine Subtype.ext (funext fun f => funext fun w => ?_)
  by_cases hw : w ∈ f.1.target ∩ f.1.symm ⁻¹' (branches node)ᶜ
  · have hval : ∀ ζ : regularOneForms node, (ζ : atlas ℂ X → ℂ → ℂ) f w =
        coefficient (chartAt ℂ (f.1.symm w)) (f.1.symm w) (ζ : atlas ℂ X → ℂ → ℂ) *
          deriv (chartAt ℂ (f.1.symm w) ∘ f.1.symm) w := fun ζ => by
      have h1 := coefficient_chart ζ.2 f (f.1.map_target hw.1)
      rw [f.1.right_inv hw.1] at h1
      rw [← h1, coefficient_chart ζ.2 ⟨_, chart_mem_atlas ℂ (f.1.symm w)⟩ (mem_chart_source ℂ _),
        coefficient_apply, f.1.right_inv hw.1]
    rw [hval, hval, h _ hw.2]
  · exact ((θ.2.1 f f).2.1 hw).trans ((η.2.1 f f).2.1 hw).symm

variable {g n : ℕ} {C D E : StableNodalCurve g n}

/-- An isomorphism of curves carries the points over the nodes to points over the nodes. -/
theorem _root_.StableMappingClass.Moduli.IsNodalIso.mem_branches
    {e : Biholomorph C.carrier D.carrier} (he : IsNodalIso C D e) {x : C.carrier}
    (hx : x ∈ branches C.node) : e.toEquiv x ∈ branches D.node := by
  obtain ⟨σ, hσ⟩ := he.exists_equiv
  obtain ⟨k, rfl⟩ | ⟨k, rfl⟩ := hx
  · rcases hσ k with h | h
    exacts [Or.inl ⟨σ k, by simp only [h]⟩, Or.inr ⟨σ k, by simp only [h]⟩]
  · rcases hσ k with h | h
    exacts [Or.inr ⟨σ k, by simp only [h]⟩, Or.inl ⟨σ k, by simp only [h]⟩]

/-- The linear map of regular differentials given by an isomorphism of curves. -/
def regularMapAux (e : Biholomorph C.carrier D.carrier) (he : IsNodalIso C D e) :
    regularOneForms C.node →ₗ[ℂ] regularOneForms D.node where
  toFun θ := ⟨mapForm e D.node θ, mapForm_mem_regularOneForms e θ.2 (fun _ => he.mem_branches)
    fun l => by
      obtain ⟨σ, hσ⟩ := he.exists_equiv
      obtain ⟨k, rfl⟩ := σ.surjective l
      obtain ⟨r, h1, h2⟩ := θ.2.2 k
      rcases hσ k with h | h
      · exact ⟨r, by simpa [h] using h1, by simpa [h] using h2⟩
      · exact ⟨-r, by simpa [h] using h2, by simpa [h] using h1⟩⟩
  map_add' θ η := Subtype.ext (mapForm_add e _ _)
  map_smul' c θ := Subtype.ext (mapForm_smul e c _)

/-- The coefficients of the image of a regular differential. -/
private theorem coefficient_regularMapAux {e : Biholomorph C.carrier D.carrier}
    (he : IsNodalIso C D e) (θ : regularOneForms C.node) {φ : OpenPartialHomeomorph D.carrier ℂ}
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω D.carrier) {y : D.carrier} (hy : y ∈ φ.source)
    (hb : y ∉ branches D.node) :
    coefficient φ y (regularMapAux e he θ : atlas ℂ D.carrier → ℂ → ℂ) =
      coefficient (comapCoordinate e φ) (e.toEquiv.symm y) (θ : atlas ℂ C.carrier → ℂ → ℂ) := by
  obtain ⟨x, rfl⟩ := e.toEquiv.surjective y
  rw [e.toEquiv.symm_apply_apply]
  exact coefficient_mapForm e hφ hy hb _

/-- A composite of isomorphisms carries the differentials over as the isomorphisms do. -/
private theorem regularMapAux_trans {e : Biholomorph C.carrier D.carrier} (he : IsNodalIso C D e)
    {e' : Biholomorph D.carrier E.carrier} (he' : IsNodalIso D E e') (θ : regularOneForms C.node) :
    regularMapAux (biholTrans e e') (he.trans he') θ =
      regularMapAux e' he' (regularMapAux e he θ) := by
  refine regularOneForms_ext fun y hy => ?_
  have hχ := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) y
  rw [coefficient_regularMapAux _ _ hχ (mem_chart_source ℂ y) hy,
    coefficient_regularMapAux _ _ hχ (mem_chart_source ℂ y) hy,
    coefficient_regularMapAux _ _ (comapCoordinate_mem e' hχ) ?_ fun h => hy ?_]
  · rfl
  · change e'.toEquiv (e'.toEquiv.symm y) ∈ (chartAt ℂ y).source
    rw [e'.toEquiv.apply_symm_apply]
    exact mem_chart_source ℂ y
  · simpa using he'.mem_branches h

/-- The identity carries every differential to itself. -/
private theorem regularMapAux_refl (θ : regularOneForms C.node) :
    regularMapAux (biholRefl C.carrier) (isNodalIso_refl C) θ = θ :=
  regularOneForms_ext fun y hy => coefficient_regularMapAux _ _
    (IsManifold.chart_mem_maximalAtlas y) (mem_chart_source ℂ y) hy

/-- An isomorphism and its inverse carry every differential to itself. -/
private theorem regularMapAux_symm {e : Biholomorph C.carrier D.carrier} (he : IsNodalIso C D e)
    (θ : regularOneForms C.node) :
    regularMapAux (biholSymm e) he.symm (regularMapAux e he θ) = θ := by
  rw [← regularMapAux_trans]
  have h : biholTrans e (biholSymm e) = biholRefl C.carrier :=
    biholomorph_toEquiv_injective e.toEquiv.self_trans_symm
  simp only [h, regularMapAux_refl]

/-- **The isomorphism of the spaces of regular differentials** given by an isomorphism of curves. -/
def regularMap (e : Biholomorph C.carrier D.carrier) (he : IsNodalIso C D e) :
    regularOneForms C.node ≃ₗ[ℂ] regularOneForms D.node :=
  .ofLinearMap (regularMapAux e he) (regularMapAux (biholSymm e) he.symm)
    (LinearMap.ext (regularMapAux_symm he.symm)) (LinearMap.ext (regularMapAux_symm he))

/-- **The coefficients of the image** of a regular differential under an isomorphism. -/
theorem coefficient_regularMap {e : Biholomorph C.carrier D.carrier} (he : IsNodalIso C D e)
    (θ : regularOneForms C.node) {φ : OpenPartialHomeomorph D.carrier ℂ}
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω D.carrier) {y : D.carrier} (hy : y ∈ φ.source)
    (hb : y ∉ branches D.node) :
    coefficient φ y (regularMap e he θ : atlas ℂ D.carrier → ℂ → ℂ) =
      coefficient (comapCoordinate e φ) (e.toEquiv.symm y) (θ : atlas ℂ C.carrier → ℂ → ℂ) :=
  coefficient_regularMapAux he θ hφ hy hb

/-- A composite of isomorphisms carries the differentials over as the isomorphisms do. -/
theorem regularMap_trans {e : Biholomorph C.carrier D.carrier} (he : IsNodalIso C D e)
    {e' : Biholomorph D.carrier E.carrier} (he' : IsNodalIso D E e') (θ : regularOneForms C.node) :
    regularMap (biholTrans e e') (he.trans he') θ = regularMap e' he' (regularMap e he θ) :=
  regularMapAux_trans he he' θ

/-- Points whose values determine the regular differentials go to such points. -/
theorem regularValues_injective_of_nodalIso {e : Biholomorph C.carrier D.carrier}
    (he : IsNodalIso C D e) {ι : Type*} {y : ι → C.carrier} (hy : ∀ i, y i ∉ branches C.node)
    (hinj : Function.Injective (regularValues C.node y)) :
    Function.Injective (regularValues D.node fun i => e.toEquiv (y i)) := by
  refine (injective_iff_map_eq_zero _).2 fun θ hθ => ?_
  obtain ⟨η, rfl⟩ := (regularMap e he).surjective θ
  rw [(injective_iff_map_eq_zero _).1 hinj η (funext fun i => ?_), map_zero]
  have hχ := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) (e.toEquiv (y i))
  have hχ' := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) (y i)
  have hb : e.toEquiv (y i) ∉ branches D.node := fun h => hy i (by
    simpa [biholSymm] using he.symm.mem_branches h)
  have h1 : coefficient (chartAt ℂ (e.toEquiv (y i))) (e.toEquiv (y i))
      (regularMap e he η : atlas ℂ D.carrier → ℂ → ℂ) = 0 :=
    (coefficient_chart (regularMap e he η).2 ⟨_, chart_mem_atlas ℂ _⟩ (mem_chart_source ℂ _)).trans
      (congrFun hθ i)
  rw [coefficient_regularMap he η hχ (mem_chart_source ℂ _) hb, e.toEquiv.symm_apply_apply,
    coefficient_eq_zero_iff (comapCoordinate_mem e hχ) hχ' (mem_chart_source ℂ (e.toEquiv (y i)))
      (mem_chart_source ℂ (y i))] at h1
  exact (coefficient_chart η.2 ⟨_, chart_mem_atlas ℂ _⟩ (mem_chart_source ℂ _)).symm.trans h1

end RiemannSurface
