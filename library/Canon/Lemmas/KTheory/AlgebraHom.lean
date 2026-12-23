import Canon.Lemmas.KTheory.AlgebraAction

/-!
# The bundle of equivariant maps

For a module `W` over a bundle of algebras that consists of all its endomorphisms, the spaces of
equivariant maps from `W` to another module are the fibres of a vector bundle.
-/

noncomputable section

open Bundle Topology TensorProduct KTheory

namespace Supplements.AlgebraClasses

/-- The fibres of a bundle have finite dimension. -/
theorem finite_fibre {X : Type} [TopologicalSpace X] (ξ : ComplexVectorBundle X) (x : X) :
    FiniteDimensional ℂ (ξ.E x) := by
  obtain ⟨c, hc⟩ := exists_localChart ξ x
  exact FiniteDimensional.of_injective (c.coord x) (c.coord_injective hc)

/-- The rank of a chart is the dimension of the fibres. -/
theorem LocalChart.finrank_eq {X : Type} [TopologicalSpace X] {ξ : ComplexVectorBundle X}
    (c : LocalChart ξ) {x : X} (hx : x ∈ c.dom) : Module.finrank ℂ (ξ.E x) = c.rank := by
  have h := (LinearEquiv.ofLinearMap (c.coord x) (c.vec x) (LinearMap.ext (c.coord_vec x hx))
    (LinearMap.ext (c.vec_coord x hx))).finrank_eq
  rw [h, Module.finrank_fin_fun]

variable {τ : EquivariantTwist} {A : AlgebraTwist τ} (W P : GradedTwistedBundle τ A)

/-- The equivariant maps of the fibres of two modules over a bundle of algebras. -/
abbrev HomFibre (x : τ.space) : Type :=
  equivariantMaps (W.moduleStructure.smul x) (P.moduleStructure.smul x)

variable {W P} (hW : ∀ x, Function.Bijective (W.moduleStructure.smul x))

section Charts

variable (c : LocalChart W.bundle) (d : LocalChart P.bundle) (i : Fin c.rank)

/-- A vector of the local frame of `W`. -/
def frameVec (x : τ.space) : W.bundle.E x := c.vec x (Pi.single i 1)

/-- A coordinate in the local frame of `W`. -/
def frameCoord (x : τ.space) : W.bundle.E x →ₗ[ℂ] ℂ := LinearMap.proj i ∘ₗ c.coord x

/-- The coordinate of a frame vector. -/
theorem frameCoord_frameVec {x : τ.space} (hx : x ∈ c.dom) :
    frameCoord c i x (frameVec c i x) = 1 := by
  simp [frameCoord, frameVec, c.coord_vec x hx]

/-- Equivariant maps with continuous data have continuous values. -/
theorem continuousAt_equivariantOf {Z : Type*} [TopologicalSpace Z] {b : Z → τ.space} {z₀ : Z}
    (h : b z₀ ∈ c.dom) {w : ∀ z, W.bundle.E (b z)} {p : ∀ z, P.bundle.E (b z)}
    (hw : ContinuousAt (fun z => (⟨b z, w z⟩ : TotalSpace ℂ W.bundle.E)) z₀)
    (hp : ContinuousAt (fun z => (⟨b z, p z⟩ : TotalSpace ℂ P.bundle.E)) z₀) :
    ContinuousAt (fun z => (⟨b z, (equivariantOf (P.moduleStructure.smul (b z)) (hW (b z))
      (frameCoord c i (b z)) (p z)).1 (w z)⟩ : TotalSpace ℂ P.bundle.E)) z₀ := by
  have hb := ((c.continuousAt_iff h).1 hw).1
  refine continuousAt_smul_of_faithful P.moduleStructure (N := W.moduleStructure)
    (fun x => (hW x).1) hb (fun v hv => ?_) hp
  simp only [apply_rankOne]
  refine (c.continuousAt_iff h).2 ⟨hb, ?_⟩
  simp only [map_smul]
  exact ContinuousAt.smul ((continuous_apply i).continuousAt.comp ((c.continuousAt_iff h).1 hv).2)
    ((c.continuousAt_iff h).1 hw).2

/-- The equivariant maps with constant coordinates: a basis of those over `x₀`, carried along the
frames of the two bundles. -/
def homVec (x₀ x : τ.space) :
    (Fin (Module.finrank ℂ (HomFibre W P x₀)) → ℂ) →ₗ[ℂ] HomFibre W P x :=
  have := finite_fibre W.bundle x₀
  have := finite_fibre P.bundle x₀
  equivariantOf (P.moduleStructure.smul x) (hW x) (frameCoord c i x) ∘ₗ d.vec x ∘ₗ d.coord x₀ ∘ₗ
    LinearMap.applyₗ (frameVec c i x₀) ∘ₗ Submodule.subtype _ ∘ₗ
      (Module.finBasis ℂ (HomFibre W P x₀)).equivFun.symm.toLinearMap

/-- At the point itself the coordinates of a homomorphism are determined by it. -/
theorem homVec_self_injective {x₀ : τ.space} (h : x₀ ∈ c.dom) (h' : x₀ ∈ d.dom) :
    Function.Injective (homVec hW c d i x₀ x₀) := by
  have := finite_fibre W.bundle x₀
  have := finite_fibre P.bundle x₀
  refine Function.LeftInverse.injective (g := (Module.finBasis ℂ (HomFibre W P x₀)).equivFun)
    fun v => (LinearEquiv.eq_symm_apply _).1 ?_
  refine (congrArg (equivariantOf _ (hW x₀) (frameCoord c i x₀)) (d.vec_coord x₀ h' _)).trans ?_
  exact equivariantOf_eq _ (hW x₀) (frameCoord_frameVec c i h) _

include hW in
/-- An equivariant map is given by its coordinates at a vector of the frame. -/
theorem coord_frameVec_injective {x : τ.space} (h : x ∈ c.dom) (h' : x ∈ d.dom) :
    Function.Injective fun f : HomFibre W P x => d.coord x (f.1 (frameVec c i x)) := by
  refine (d.coord_injective h').comp (eval_injective _ (hW x) fun h₀ => ?_)
  have h₁ := frameCoord_frameVec c i h
  rw [h₀, map_zero] at h₁
  exact zero_ne_one h₁

/-- The part of the common domain of two charts where these maps are a frame. -/
def homDom (x₀ : τ.space) : Set τ.space :=
  {x | (x ∈ c.dom ∧ x ∈ d.dom) ∧ Function.Injective (homVec hW c d i x₀ x)}

/-- The domain of the coordinates of homomorphisms is open. -/
theorem isOpen_homDom (x₀ : τ.space) : IsOpen (homDom hW c d i x₀) := by
  refine isOpen_iff_mem_nhds.2 fun y hy => ?_
  have hc : ContinuousAt (fun x => (⟨x, frameVec c i x⟩ : TotalSpace ℂ W.bundle.E)) y :=
    c.continuousAt_vec (b := id) hy.1.1 continuousAt_id continuousAt_const
  have h := eventually_injective_family (z₀ := y) (T := fun x => d.coord x ∘ₗ
    LinearMap.applyₗ (frameVec c i x) ∘ₗ Submodule.subtype _ ∘ₗ homVec hW c d i x₀ x)
    (fun v => ((d.continuousAt_iff hy.1.2).1 (continuousAt_equivariantOf hW c i (b := id) hy.1.1 hc
      (d.continuousAt_vec hy.1.2 continuousAt_id continuousAt_const))).2) ?_
  · filter_upwards [h, c.isOpen_dom.mem_nhds hy.1.1, d.isOpen_dom.mem_nhds hy.1.2] with x h₁ h₂ h₃
    exact ⟨⟨h₂, h₃⟩, Function.Injective.of_comp (f := fun f : HomFibre W P x =>
      d.coord x (f.1 (frameVec c i x))) h₁⟩
  · exact (coord_frameVec_injective hW c d i hy.1.1 hy.1.2).comp hy.2

/-- There the maps are a frame. -/
theorem homVec_bijective {x₀ x : τ.space} (h : x₀ ∈ c.dom) (h' : x₀ ∈ d.dom)
    (hx : x ∈ homDom hW c d i x₀) : Function.Bijective (homVec hW c d i x₀ x) := by
  have hr : ∀ y, y ∈ c.dom → y ∈ d.dom →
      c.rank * Module.finrank ℂ (HomFibre W P y) = d.rank := fun y hc hd => by
    have := finite_fibre W.bundle y
    have e := (evalEquiv (P.moduleStructure.smul y) (hW y) (frameCoord_frameVec c i hc)).finrank_eq
    rwa [Module.finrank_tensorProduct, c.finrank_eq hc, d.finrank_eq hd] at e
  have := finite_fibre W.bundle x
  have := finite_fibre P.bundle x
  refine ⟨hx.2, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).1 hx.2⟩
  rw [Module.finrank_fin_fun]
  exact Nat.eq_of_mul_eq_mul_left i.pos ((hr x₀ h h').trans (hr x hx.1.1 hx.1.2).symm)

open Classical in
/-- The coordinates of an equivariant map in this frame. -/
def homCoord (x₀ x : τ.space) :
    HomFibre W P x →ₗ[ℂ] (Fin (Module.finrank ℂ (HomFibre W P x₀)) → ℂ) :=
  if h : Function.Bijective (homVec hW c d i x₀ x) then
    (LinearEquiv.ofBijective _ h).symm.toLinearMap else 0

/-- A homomorphism is determined by its coordinates. -/
theorem homVec_homCoord {x₀ x : τ.space} (h : x₀ ∈ c.dom) (h' : x₀ ∈ d.dom)
    (hx : x ∈ homDom hW c d i x₀) (f : HomFibre W P x) :
    homVec hW c d i x₀ x (homCoord hW c d i x₀ x f) = f := by
  have hb := homVec_bijective hW c d i h h' hx
  rw [homCoord, dif_pos hb]
  exact (LinearEquiv.ofBijective _ hb).apply_symm_apply f

/-- All coordinates of homomorphisms occur. -/
theorem homCoord_homVec {x₀ x : τ.space} (h : x₀ ∈ c.dom) (h' : x₀ ∈ d.dom)
    (hx : x ∈ homDom hW c d i x₀) (v) :
    homCoord hW c d i x₀ x (homVec hW c d i x₀ x v) = v := by
  have hb := homVec_bijective hW c d i h h' hx
  rw [homCoord, dif_pos hb]
  exact (LinearEquiv.ofBijective _ hb).symm_apply_apply v

variable {Z : Type*} [TopologicalSpace Z] {b : Z → τ.space} {z₀ : Z}

/-- The frame has continuous values. -/
theorem continuousAt_homVec (h : b z₀ ∈ c.dom) (h' : b z₀ ∈ d.dom) (x₀ : τ.space) (v)
    {w : ∀ z, W.bundle.E (b z)}
    (hw : ContinuousAt (fun z => (⟨b z, w z⟩ : TotalSpace ℂ W.bundle.E)) z₀) :
    ContinuousAt (fun z => (⟨b z, (homVec hW c d i x₀ (b z) v).1 (w z)⟩ :
      TotalSpace ℂ P.bundle.E)) z₀ :=
  continuousAt_equivariantOf hW c i h hw
    (d.continuousAt_vec h' ((c.continuousAt_iff h).1 hw).1 continuousAt_const)

/-- An equivariant map has continuous coordinates if it has continuous values. -/
theorem continuousAt_homCoord {x₀ : τ.space} (h : x₀ ∈ c.dom) (h' : x₀ ∈ d.dom)
    (hb : ContinuousAt b z₀) (hz : b z₀ ∈ homDom hW c d i x₀) {f : ∀ z, HomFibre W P (b z)}
    (hf : ContinuousAt (fun z => (⟨b z, (f z).1 (frameVec c i (b z))⟩ :
      TotalSpace ℂ P.bundle.E)) z₀) :
    ContinuousAt (fun z => homCoord hW c d i x₀ (b z) (f z)) z₀ := by
  refine continuousAt_of_family_apply (T := fun z => d.coord (b z) ∘ₗ
    LinearMap.applyₗ (frameVec c i (b z)) ∘ₗ Submodule.subtype _ ∘ₗ homVec hW c d i x₀ (b z))
    (fun v => ((d.continuousAt_iff hz.1.2).1 (continuousAt_homVec hW c d i hz.1.1 hz.1.2 x₀ v
      (c.continuousAt_vec hz.1.1 hb continuousAt_const))).2)
    ((coord_frameVec_injective hW c d i hz.1.1 hz.1.2).comp hz.2) ?_
  refine ((d.continuousAt_iff hz.1.2).1 hf).2.congr ?_
  filter_upwards [hb ((isOpen_homDom hW c d i x₀).mem_nhds hz)] with z hz'
  exact congrArg (fun g : HomFibre W P (b z) => d.coord (b z) (g.1 (frameVec c i (b z))))
    (homVec_homCoord hW c d i h h' hz' (f z)).symm

end Charts

include hW in
/-- Faithful modules over the algebras are not zero. -/
theorem nontrivial_fibre (x : τ.space) : Nontrivial (W.bundle.E x) := by
  have := (A.isCentralSimple x).nontrivial
  by_contra h
  have := not_nontrivial_iff_subsingleton.1 h
  exact not_subsingleton (A.fiber x).carrier ((hW x).1.subsingleton)

include hW in
/-- Around every point there are coordinates of positive rank. -/
theorem exists_frame (x : τ.space) : ∃ c : LocalChart W.bundle, x ∈ c.dom ∧ 0 < c.rank := by
  obtain ⟨c, hc⟩ := exists_localChart W.bundle x
  have := nontrivial_fibre hW x
  have := finite_fibre W.bundle x
  exact ⟨c, hc, c.finrank_eq hc ▸ Module.finrank_pos⟩

/-- **The equivariant maps between two modules over a bundle of algebras**, the first of which has
all its endomorphisms from the algebras, with their local coordinates. -/
def homFamily : ChartedFamily (HomFibre W P) where
  dom x := homDom hW (exists_frame hW x).choose (exists_localChart P.bundle x).choose
    ⟨0, (exists_frame hW x).choose_spec.2⟩ x
  rank x := Module.finrank ℂ (HomFibre W P x)
  coord x := homCoord hW (exists_frame hW x).choose (exists_localChart P.bundle x).choose
    ⟨0, (exists_frame hW x).choose_spec.2⟩ x
  vec x := homVec hW (exists_frame hW x).choose (exists_localChart P.bundle x).choose
    ⟨0, (exists_frame hW x).choose_spec.2⟩ x
  isOpen_dom x := isOpen_homDom hW _ _ _ x
  mem_dom x := ⟨⟨(exists_frame hW x).choose_spec.1, (exists_localChart P.bundle x).choose_spec⟩,
    homVec_self_injective hW _ _ _ (exists_frame hW x).choose_spec.1
      (exists_localChart P.bundle x).choose_spec⟩
  vec_coord x _ hy := homVec_homCoord hW _ _ _ (exists_frame hW x).choose_spec.1
    (exists_localChart P.bundle x).choose_spec hy
  coord_vec x _ hy := homCoord_homVec hW _ _ _ (exists_frame hW x).choose_spec.1
    (exists_localChart P.bundle x).choose_spec hy
  continuousAt_change x x' w _ hy :=
    continuousAt_homCoord hW _ _ _ (exists_frame hW x').choose_spec.1
      (exists_localChart P.bundle x').choose_spec (b := id) continuousAt_id hy.2
      (continuousAt_homVec hW _ _ _ hy.1.1.1 hy.1.1.2 x w
        (LocalChart.continuousAt_vec _ hy.2.1.1 continuousAt_id continuousAt_const))

section Continuity

variable {Z : Type*} [TopologicalSpace Z] {b : Z → τ.space} {z₀ : Z} {f : ∀ z, HomFibre W P (b z)}

/-- A moving equivariant map is continuous if its values at continuous vectors are. -/
theorem continuousAt_hom (hb : ContinuousAt b z₀)
    (hf : ∀ w : ∀ z, W.bundle.E (b z),
      ContinuousAt (fun z => (⟨b z, w z⟩ : TotalSpace ℂ W.bundle.E)) z₀ →
        ContinuousAt (fun z => (⟨b z, (f z).1 (w z)⟩ : TotalSpace ℂ P.bundle.E)) z₀) :
    ContinuousAt (fun z => (⟨b z, f z⟩ : TotalSpace ℂ (homFamily (P := P) hW).toBundle.E)) z₀ :=
  (((homFamily hW).localChart (b z₀)).continuousAt_iff ((homFamily hW).mem_dom (b z₀))).2 ⟨hb,
    continuousAt_homCoord hW _ _ _ (exists_frame hW (b z₀)).choose_spec.1
      (exists_localChart P.bundle (b z₀)).choose_spec hb ((homFamily hW).mem_dom (b z₀))
      (hf _ (LocalChart.continuousAt_vec _ (exists_frame hW (b z₀)).choose_spec.1 hb
        continuousAt_const))⟩

/-- The value of a continuous equivariant map at a continuous vector is continuous. -/
theorem continuousAt_hom_apply
    (hf : ContinuousAt (fun z => (⟨b z, f z⟩ : TotalSpace ℂ (homFamily (P := P) hW).toBundle.E)) z₀)
    {w : ∀ z, W.bundle.E (b z)}
    (hw : ContinuousAt (fun z => (⟨b z, w z⟩ : TotalSpace ℂ W.bundle.E)) z₀) :
    ContinuousAt (fun z => (⟨b z, (f z).1 (w z)⟩ : TotalSpace ℂ P.bundle.E)) z₀ := by
  obtain ⟨hb, hσ⟩ := (((homFamily hW).localChart (b z₀)).continuousAt_iff
    ((homFamily hW).mem_dom (b z₀))).1 hf
  have h₁ := (exists_frame hW (b z₀)).choose_spec
  have h₂ := (exists_localChart P.bundle (b z₀)).choose_spec
  set c := (exists_frame hW (b z₀)).choose
  set d := (exists_localChart P.bundle (b z₀)).choose
  refine (d.continuousAt_iff h₂).2 ⟨hb, ?_⟩
  refine (continuousAt_family_apply (T := fun z => d.coord (b z) ∘ₗ LinearMap.applyₗ (w z) ∘ₗ
    Submodule.subtype _ ∘ₗ homVec hW c d ⟨0, h₁.2⟩ (b z₀) (b z)) (fun v =>
      ((d.continuousAt_iff h₂).1 (continuousAt_homVec hW c d _ h₁.1 h₂ (b z₀) v hw)).2) hσ).congr ?_
  filter_upwards [hb (((homFamily hW).isOpen_dom (b z₀)).mem_nhds ((homFamily hW).mem_dom (b z₀)))]
    with z hz
  exact congrArg (fun g : HomFibre W P (b z) => d.coord (b z) (g.1 (w z)))
    (homVec_homCoord hW c d _ h₁.1 h₂ hz (f z))

end Continuity

section OneElement

variable [Subsingleton τ.sym]

/-- For the group with one element a bundle of algebras carries no further structure. -/
theorem eq_ofBundle (A : AlgebraTwist τ) :
    A = .ofBundle A.toGradedAlgebraBundle A.isCentralSimple := by
  have h : ∀ (g : τ.sym) {x y : τ.space} (h : y = τ.act g x),
      A.act g h = (AlgebraTwist.fibreMap A.toGradedAlgebraBundle
        (h.trans (AlgebraTwist.act_eq_self g x))).toRingHom := fun g x y h => by
    obtain rfl := h.trans (AlgebraTwist.act_eq_self g x)
    refine RingHom.ext fun a => ?_
    refine (A.act_kernel g ?_ h a).trans rfl
    rw [Subsingleton.elim g 1]
    exact one_mem _
  obtain ⟨B, hB, a, h₁, h₂, h₃, h₄, h₅⟩ := A
  have ha : @a = fun g {x y} h => (AlgebraTwist.fibreMap B
        (h.trans (AlgebraTwist.act_eq_self g x))).toRingHom := by
    funext g x y hy
    exact h g hy
  subst ha
  rfl

end OneElement

end Supplements.AlgebraClasses
