/-
The representations of a torus on the sections and automorphisms of a fixed stable map.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.AssembledMap
import Canon.Lemmas.GromovWitten.FixedMaps.AssemblySections
import Canon.Lemmas.GromovWitten.FixedMaps.FormLimit
import Canon.Lemmas.GromovWitten.FixedMaps.FormNaturality
import Canon.Lemmas.GromovWitten.FixedMaps.TorusExists

/-!
# The torus on the sections and automorphisms of a fixed map

A torus that turns the sphere acts on the domain of a fixed stable map by a vector field, and so on
the cohomology of pulled back line bundles and on the infinitesimal automorphisms of the domain.
Isomorphisms of maps respect this.

## Main definitions

* `GromovWitten.FixedMaps.AssembledMap.torusField`: the vector field on the domain.
* `GromovWitten.FixedMaps.NaturalRepresentation.sections`: the spaces `H⁰(C, f^*O(l))`.
* `GromovWitten.FixedMaps.NaturalRepresentation.obstructions`: the spaces `H¹(C, f^*O(l))`.
* `GromovWitten.FixedMaps.NaturalRepresentation.automorphisms`: the infinitesimal automorphisms.

## Main results

* `GromovWitten.FixedMaps.AssembledMap.Iso.tensorMap_torusField`,
  `GromovWitten.FixedMaps.AssembledMap.Iso.fieldValue_torusField`.
-/

open Filter Function Set Topology RiemannSurface GromovWitten.TorusKnotBrane
  StableMappingClass.Moduli Canon.Models.RiemannSphereOnePoint
open StableMappingClass.Recon (curveDeriv)
open scoped Manifold OnePoint

noncomputable section

namespace RiemannSurface

variable {X Y Z : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
  [TopologicalSpace Y] [ChartedSpace ℂ Y] [RiemannSurface Y]
  [TopologicalSpace Z] [ChartedSpace ℂ Z] [RiemannSurface Z] [Nonempty X] [Nonempty Z]

/-- The pull-back of tensors along a composite. -/
theorem tensorMap_comp {k : ℤ} {i : X → Y} {j : Z → X} {l : Z → Y}
    (hi : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) i) (hio : IsOpenEmbedding i) (hj : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) j)
    (hjo : IsOpenEmbedding j) (hlo : IsOpenEmbedding l) (hl : ∀ z, i (j z) = l z)
    {t : atlas ℂ Y → ℂ → ℂ} (ht : ∀ y, IsTensorAt k t y) :
    tensorMap k (hjo.toOpenPartialHomeomorph j).symm
        (tensorMap k (hio.toOpenPartialHomeomorph i).symm t) =
      tensorMap k (hlo.toOpenPartialHomeomorph l).symm t := by
  obtain rfl : i ∘ j = l := funext hl
  funext e z
  by_cases hz : z ∈ e.1.target
  · rw [tensorMap, tensorMap, indicator_of_mem (by simpa using hz),
      indicator_of_mem (by simpa using hz)]
    exact tensorAlong_tensorMap (E := (hio.toOpenPartialHomeomorph i).symm)
      (hi.mdifferentiableOn (s := univ)) ((hj _).comp z (mdifferentiableAt_atlas_symm e.2 hz))
      (by simp) (ht _)
  · rw [tensorMap, tensorMap, indicator_of_notMem fun h => hz h.1,
      indicator_of_notMem fun h => hz h.1]

end RiemannSurface

namespace GromovWitten.FixedMaps

variable {g d h n a b e : ℕ} {Γ : FixedGraph g d h a b e} {m : Fin n → Fin a ⊕ Fin b}
  {A A' : AssembledMap Γ m}

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface
  StableMap.nonempty_carrier

namespace AssembledMap

/-- The **inverse** of an isomorphism. -/
def Iso.symm (I : A.Iso A') : A'.Iso A where
  domain := biholSymm I.domain
  part v := biholSymm (I.part v)
  isIso := I.isIso.symm
  isNodalIso v := (I.isNodalIso v).symm
  domain_curve v hv x := I.domain.toEquiv.symm_apply_eq.2 ((I.domain_curve v hv _).trans
    (congrArg _ ((I.part v).toEquiv.apply_symm_apply x))).symm
  domain_cover k z := I.domain.toEquiv.symm_apply_eq.2 (I.domain_cover k z).symm

theorem Iso.isOpenEmbedding (I : A.Iso A') : IsOpenEmbedding I.domain.toEquiv :=
  (biholHomeomorph I.domain).isOpenEmbedding

/-- The homeomorphism of the domains. -/
abbrev Iso.homeomorph (I : A.Iso A') :
    OpenPartialHomeomorph A.map.curve.carrier A'.map.curve.carrier :=
  I.isOpenEmbedding.toOpenPartialHomeomorph I.domain.toEquiv

variable (A) in
/-- **The vector field by which the torus acts** on the domain: there is exactly one that lifts the
field `t z ∂/∂z` of the sphere and vanishes on the curves of the vertices. -/
def torusField (t : ℂ) : atlas ℂ A.map.curve.carrier → ℂ → ℂ :=
  (A.isAssembly.exists_torusField t).choose

variable (A) in
theorem isTorusField (t : ℂ) :
    IsTorusField A.map.curve.node A.map.toFun t (A.torusField t) :=
  (A.isAssembly.exists_torusField t).choose_spec.1

variable (A) in
theorem isRotation (t : ℂ) : IsRotation A.map.curve.specialSet A.cover
    (fun k => t / (Γ.degree k : ℕ)) (A.torusField t) :=
  (A.isAssembly.exists_torusField t).choose_spec.2

/-- **The torus acts naturally**: isomorphisms carry the vector fields to each other. -/
theorem Iso.tensorMap_torusField (I : A.Iso A') (t : ℂ) :
    tensorMap (-1) I.homeomorph.symm (A'.torusField t) = A.torusField t := by
  have h := A.isRotation t
  have h' := A'.isRotation t
  have hv := h'.mem.1
  have hm : tensorMap (-1) I.homeomorph.symm (A'.torusField t) ∈ vectorFields A.map.curve.carrier :=
    tensorMap_mem_vectorFields (I.domain.mdifferentiable_toFun.mdifferentiableOn (s := univ))
      (by simp) (fun _ _ _ => differentiableAt_of_mem_vectorFields hv)
      fun x _ => isTensorAt_of_mem_vectorFields hv x
  funext E z
  by_cases hz : ∃ k, E.1.symm z ∈ range (A.cover k)
  · obtain ⟨k, hz⟩ := hz
    rw [← h.tensorMap_tensorMap hm hz, ← h.tensorMap_tensorMap h.mem.1 hz, h.tensorMap_eq,
      ← h'.tensorMap_eq k]
    exact congrArg (tensorMap (-1) (h.sphere k) · E z) (tensorMap_comp
      I.domain.mdifferentiable_toFun I.isOpenEmbedding (h.mdifferentiable k) (h.isOpenEmbedding k)
      (h'.isOpenEmbedding k) (I.domain_cover k) (isTensorAt_of_mem_vectorFields hv))
  · rw [h.eq_zero E z (not_exists.1 hz)]
    refine indicator_apply_eq_zero.2 fun _ => mul_eq_zero_of_left (h'.eq_zero _ _ fun k => ?_) _
    rw [(chartAt ℂ _).left_inv (mem_chart_source ℂ _)]
    rintro ⟨x, hx⟩
    exact hz ⟨k, x, I.domain.toEquiv.injective ((I.domain_cover k x).trans hx)⟩

/-- The pull-back of differentials respects the torus. -/
theorem Iso.formAction_pullForms (I : A.Iso A') (t w : ℂ) (l : ℤ)
    (θ : lineForms A'.map.curve.node A'.map.toFun l) :
    formAction A.map.mdifferentiable A.map.toFun_node (A.isTorusField t) w l
        (I.isIso.pullForms l θ) =
      I.isIso.pullForms l
        (formAction A'.map.mdifferentiable A'.map.toFun_node (A'.isTorusField t) w l θ) := by
  refine Subtype.ext (funext₂ fun b E => funext fun z => ?_)
  by_cases hz : z ∈ E.1.target ∩ E.1.symm ⁻¹' (formPoles A.map.curve.node A.map.toFun b)ᶜ
  · set x := I.domain.toEquiv (E.1.symm z) with hx
    set F : atlas ℂ A'.map.curve.carrier := ⟨chartAt ℂ x, chart_mem_atlas ℂ x⟩
    have hF : F.1.symm (F.1 x) = x := F.1.left_inv (mem_chart_source ℂ x)
    have hxF : F.1 x ∈ F.1.target ∩ F.1.symm ⁻¹' (formPoles A'.map.curve.node A'.map.toFun b)ᶜ := by
      refine ⟨F.1.map_source (mem_chart_source ℂ x), ?_⟩
      rw [mem_preimage, hF]
      refine fun h => hz.2 (h.imp I.isIso.mem_branches_iff.1 fun h => ?_)
      rwa [mem_preimage, I.isIso.2.2] at h
    have h1 (η : atlas ℂ A'.map.curve.carrier → ℂ → ℂ) : pullForm I.domain.toEquiv η E z =
        η F (F.1 x) * deriv (F.1 ∘ I.domain.toEquiv ∘ E.1.symm) z ^ (1 : ℤ) :=
      indicator_of_mem hz.1 _
    refine (formAction_apply A.map.mdifferentiable A.map.toFun_node (A.isTorusField t) w l
      (I.isIso.pullForms l θ) hz).trans (Eq.trans ?_ ((h1 _).trans (congrArg (· * _)
        (formAction_apply A'.map.mdifferentiable A'.map.toFun_node (A'.isTorusField t) w l θ
          hxF))).symm)
    have h2 := tensorMap_lieDerivative (k := 1)
      (E := I.homeomorph.symm)
      (I.domain.mdifferentiable_toFun.mdifferentiableOn (s := univ)) (A'.isRotation t).mem.1
      (f := E) ⟨hz.1, by simp⟩
      (.of_forall (isTensorAt_of_mem_formsOn (U := (formPoles _ _ b)ᶜ) (θ.2.1 b)))
      (analyticAt_of_mem_lineForms A'.map.mdifferentiable.continuous θ.2 hxF).differentiableAt
    rw [sub_mul, mul_assoc, ← h1, ← h1, I.isIso.coe_pullForms,
      pullForm_eq_tensorMap I.isOpenEmbedding, pullForm_eq_tensorMap I.isOpenEmbedding, h2,
      I.tensorMap_torusField]
  · exact ((Subtype.prop (formAction A.map.mdifferentiable A.map.toFun_node (A.isTorusField t) w l
      (I.isIso.pullForms l θ))).1 b E E).2.1 hz |>.trans
        (((Subtype.prop (I.isIso.pullForms l (formAction A'.map.mdifferentiable A'.map.toFun_node
          (A'.isTorusField t) w l θ))).1 b E E).2.1 hz).symm

/-- The **pull-back of vector fields** that vanish at the special points. -/
def Iso.pullFields (I : A.Iso A') : vectorFieldsVanishing A'.map.curve.specialSet →ₗ[ℂ]
    vectorFieldsVanishing A.map.curve.specialSet where
  toFun v := ⟨tensorMap (-1) I.homeomorph.symm v.1,
    tensorMap_mem_vectorFields (I.domain.mdifferentiable_toFun.mdifferentiableOn (s := univ))
      (by simp) (fun _ _ _ => differentiableAt_of_mem_vectorFields v.2.1)
      fun x _ => isTensorAt_of_mem_vectorFields v.2.1 x, fun x hx => by
        refine indicator_apply_eq_zero.2 fun _ => mul_eq_zero_of_left (v.2.2 _ ?_) _
        rw [comp_apply, (chartAt ℂ x).left_inv (mem_chart_source ℂ x)]
        refine hx.imp (fun h => ?_) fun ⟨y, hy⟩ => ⟨y, (I.isIso.2.1 y).symm.trans (congrArg _ hy)⟩
        rw [NodalCurve.mem_branchSet_iff_exists_pair, ← mem_branches_iff] at h ⊢
        exact I.isIso.mem_branches_iff.2 h⟩
  map_add' v w := Subtype.ext (tensorMap_add v.1 w.1)
  map_smul' c v := Subtype.ext (tensorMap_smul c v.1)

/-- The pull-back of vector fields respects the torus. -/
theorem Iso.fieldAction_pullFields (I : A.Iso A') (t : ℂ)
    (v : vectorFieldsVanishing A'.map.curve.specialSet) :
    fieldAction ⟨A.torusField t, (A.isRotation t).mem⟩ (I.pullFields v) =
      I.pullFields (fieldAction ⟨A'.torusField t, (A'.isRotation t).mem⟩ v) := by
  refine Eq.trans (congrArg Neg.neg (Subtype.ext (funext₂ fun E z => ?_))) (map_neg I.pullFields
    (lieField ⟨A'.torusField t, (A'.isRotation t).mem⟩ v)).symm
  by_cases hz : z ∈ E.1.target
  · have h := tensorMap_lieDerivative (k := -1)
      (E := I.homeomorph.symm)
      (I.domain.mdifferentiable_toFun.mdifferentiableOn (s := univ)) (A'.isRotation t).mem.1
      (f := E) ⟨hz, by simp⟩ (.of_forall (isTensorAt_of_mem_vectorFields v.2.1))
      (differentiableAt_of_mem_vectorFields v.2.1 (mem_chart_source ℂ _))
    rw [I.tensorMap_torusField] at h
    exact h.symm
  · exact ((Subtype.prop (lieField _ _)).1 E E).2.1 hz |>.trans
      ((Subtype.prop (I.pullFields _)).1 E E |>.2.1 hz).symm

/-- The inverse of the inverse of an isomorphism. -/
theorem Iso.coe_homeomorph_symm_symm (I : A.Iso A') :
    ⇑I.symm.homeomorph.symm = I.domain.toEquiv :=
  funext fun x => I.symm.domain.toEquiv.injective
    ((I.symm.homeomorph.right_inv (x := x) (by simp)).trans
      (I.domain.toEquiv.symm_apply_apply x).symm)

/-- The value of the image of a vector field. -/
theorem Iso.fieldValue_pullFields_symm (I : A.Iso A')
    (v : vectorFieldsVanishing A.map.curve.specialSet) (x : A.map.curve.carrier) :
    fieldValue (I.domain.toEquiv x) (I.symm.pullFields v).1 =
      curveDeriv I.domain.toEquiv x (fieldValue x v.1) := by
  have hE := I.coe_homeomorph_symm_symm
  have h := fieldValue_tensorMap (E := I.symm.homeomorph.symm) (x := x)
    (hE ▸ I.domain.mdifferentiable_toFun x)
    (I.symm.domain.mdifferentiable_toFun.mdifferentiableOn (s := univ)) (by simp) v.1
  rwa [hE] at h

/-- The values of the vector fields of the torus correspond. -/
theorem Iso.fieldValue_torusField (I : A.Iso A') (t : ℂ) (x : A.map.curve.carrier) :
    fieldValue (I.domain.toEquiv x) (A'.torusField t) =
      curveDeriv I.domain.toEquiv x (fieldValue x (A.torusField t)) := by
  rw [← I.symm.tensorMap_torusField t]
  exact I.fieldValue_pullFields_symm ⟨A.torusField t, (A.isRotation t).mem⟩ x

/-- The weights of the torus at the special points correspond. -/
theorem Iso.zeroWeight_torusField (I : A.Iso A') (t : ℂ) {x : A.map.curve.carrier}
    (hx : x ∈ A.map.curve.specialSet) :
    zeroWeight (A'.torusField t) (I.domain.toEquiv x) = zeroWeight (A.torusField t) x := by
  have h := zeroWeight_tensorMap (E := I.symm.homeomorph.symm) (x := x)
    (I.symm.domain.mdifferentiable_toFun.mdifferentiableOn (s := univ)) (by simp)
    (A.isRotation t).mem.1 ((A.isRotation t).mem.2 x hx)
  rwa [I.symm.tensorMap_torusField, I.coe_homeomorph_symm_symm] at h

end AssembledMap

namespace NaturalRepresentation

variable (Γ m)

/-- The spaces **`H⁰(C, f^*O(l))`**.  We write `t` for the weight of the torus on the tangent line
of the sphere at `0`, and `w` for that on the fibre of `O(l)` there.  Sections converge when their
values do so. -/
def sections (t w : ℂ) (l : ℤ) : NaturalRepresentation Γ m where
  space A := lineSections A.map.curve.node A.map.toFun l
  action A := sectionAction A.map.mdifferentiable (A.isTorusField t) w l
  map I := I.symm.isIso.pullSections l
  map_action {A A'} I σ := by
    refine Subtype.ext (funext₂ fun b y => ?_)
    have h0 {A : AssembledMap Γ m} (τ : lineSections A.map.curve.node A.map.toFun l) {y}
        (hy : A.map.toFun y = framePole b) : (τ : Bool → A.map.curve.carrier → ℂ) b y = 0 :=
      (τ.2.1 b y).2 hy
    by_cases hy : A'.map.toFun y = framePole b
    · exact (h0 (sectionAction A.map.mdifferentiable (A.isTorusField t) w l σ)
        ((I.symm.isIso.2.2 y).trans hy)).trans (h0 _ hy).symm
    · have hy' := (I.symm.isIso.2.2 y).trans_ne hy
      refine (sectionAction_apply A.map.mdifferentiable (A.isTorusField t) w l σ hy').trans
        (Eq.trans ?_ (sectionAction_apply A'.map.mdifferentiable (A'.isTorusField t) w l
          (I.symm.isIso.pullSections l σ) hy).symm)
      rw [← I.symm.tensorMap_torusField t]
      exact congrArg (frameWeight t w l b * _ - ·) (fieldDerivative_tensorMap
        I.symm.domain.mdifferentiable_toFun I.symm.isOpenEmbedding (A.isRotation t).mem.1
        ((σ.2.1 b _).1 hy')).symm
  TendsTo {A D} h σ σ₀ := ∀ b y,
    Tendsto (fun k => (σ k).1 b (A.extend (D k) (fun v => h v k) y)) atTop (𝓝 (σ₀.1 b y))

/-- The spaces **`H¹(C, f^*O(l))`**, the duals of the spaces of regular differentials with values in
`f^*O(-l)`.  Linear forms converge when their values at converging differentials do so. -/
def obstructions (t w : ℂ) (l : ℤ) : NaturalRepresentation Γ m where
  space A := Module.Dual ℂ (lineForms A.map.curve.node A.map.toFun (-l))
  action A := obstructionAction A.map.mdifferentiable A.map.toFun_node (A.isTorusField t) w l
  map I := (I.isIso.pullForms (-l)).dualMap
  map_action I φ := LinearMap.ext fun θ => congrArg (-φ ·) (I.formAction_pullForms t (-w) (-l) θ)
  TendsTo h φ φ₀ := TendsToObstruction h φ φ₀

/-- The **infinitesimal automorphisms** of the domains: the vector fields that vanish at the nodes
and the marked points.  They converge when their values on the covers do so. -/
def automorphisms (t : ℂ) : NaturalRepresentation Γ m where
  space A := vectorFieldsVanishing A.map.curve.specialSet
  action A := fieldAction ⟨A.torusField t, (A.isRotation t).mem⟩
  map I := I.symm.pullFields
  map_action I v := (I.symm.fieldAction_pullFields t v).symm
  TendsTo {A D} _ v v₀ := ∀ i z, Tendsto
    (fun k => (curveDeriv ((D k).cover i) z 1)⁻¹ * fieldValue ((D k).cover i z) (v k).1) atTop
    (𝓝 ((curveDeriv (A.cover i) z 1)⁻¹ * fieldValue (A.cover i z) v₀.1))

end NaturalRepresentation

end GromovWitten.FixedMaps
