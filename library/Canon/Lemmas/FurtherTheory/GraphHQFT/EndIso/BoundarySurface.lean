/-
The coloured surface on the boundary of a coloured G-graph.
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.ArcCount
import Canon.Lemmas.FurtherTheory.GraphHQFT.EndIso.Comp
import Canon.Lemmas.TensorCat.ZeroMonoidal

/-!
# The boundary of a coloured `G`-graph

The boundary of a coloured `G`-graph is a coloured `G`-surface.  Its marked points are the ends of
arcs on the boundary, and a track of a marked point has the colour of the track of the arc that it
determines.

The tracks of arcs that tracks on an end determine do not depend on the colours.  They are taken
here with colours in the zero category.

## Main definitions

* `FurtherTheory.GraphHQFT.GGraph.boundary`: the marked surface on the boundary.
* `FurtherTheory.GraphHQFT.ColouredXGraph.boundary`: the coloured surface on the boundary.
* `FurtherTheory.GraphHQFT.ColouredXGraph.boundaryIso`: it is an end of the coloured `G`-graph.

## Main results

* `FurtherTheory.GraphHQFT.ColouredXGraph.bijective_comp_boundaryIso`: the isomorphisms onto an end
  are the isomorphisms of coloured surfaces onto the boundary.
-/

open Set CategoryTheory MonoidalCategory TensorCat RibbonGraphB HQFT
open scoped Manifold ContDiff

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

open FieldTheoryResults.SurgeryHQFT (box)

theorem endIncl_mem_boundaryPoints {W : HQFT.Cobordism.{0} 2} {o : Bool} {m : (endSurface W o).M}
    (hm : m ∈ (endSurface W o).basepoints) : endIncl W o m ∈ boundaryPoints W := by
  cases o
  exacts [.inl ⟨m, hm, rfl⟩, .inr ⟨m, hm, rfl⟩]

/-- The zero category as a crossed category. -/
def zeroCrossed (k : Type w) [Field k] (G : Type w') [Group G] :
    BraidedGCrossed k G ZeroCat.{0, 0} where
  grading :=
    { component := fun _ => ⊤
      tensor_mem := fun _ _ => trivial
      eq_zero_of_ne := fun _ _ _ _ _ _ => Subsingleton.elim _ _
      unit_mem := trivial
      exists_decomposition := fun X => ⟨0, fun _ => 1, fun _ => X,
        { pt := X, π := fun i => i.elim0, ι := fun i => i.elim0, ι_π := fun i => i.elim0 },
        fun _ => trivial, ⟨⟨ZeroCat.isLimit _, ZeroCat.isColimit _⟩⟩, ⟨.refl X⟩⟩
      biproduct_mem := fun _ _ _ _ _ _ => trivial
      isClosedUnderIsomorphisms := fun _ => inferInstance
      isClosedUnderKernels := fun _ => inferInstance
      isClosedUnderCokernels := fun _ => inferInstance
      monoidalPreadditive := inferInstance }
  action :=
    { F := fun _ => 𝟭 _
      monoidal := fun _ => inferInstance
      isEquivalence := fun _ => inferInstance
      γ := fun _ _ => .refl _
      γ_monoidal := fun _ _ => ⟨Subsingleton.elim _ _, fun _ _ => Subsingleton.elim _ _⟩
      assoc := fun _ _ _ _ => Subsingleton.elim _ _ }
  braiding _ _ _ _ := ZeroCat.iso _ _
  map_add _ _ _ _ _ := Subsingleton.elim _ _
  map_smul _ _ _ _ _ := Subsingleton.elim _ _
  map_component _ _ _ _ := trivial
  braiding_naturality_left := by intros; exact Subsingleton.elim _ _
  braiding_naturality_right := by intros; exact Subsingleton.elim _ _
  hexagon_forward := by intros; exact Subsingleton.elim _ _
  hexagon_reverse := by intros; exact Subsingleton.elim _ _
  braiding_action := by intros; exact Subsingleton.elim _ _

namespace GGraph

variable {X : Type v'} [TopologicalSpace X] {x : X} (P : GGraph X x) (o : Bool)

variable {P o} in
/-- A point of the graph on an end is a free end of an arc. -/
theorem exists_tip {m : (endSurface P.space o).M} (h : endIncl P.space o m ∈ P.graph.support) :
    ∃ a : Fin P.graph.arcs × Bool, (∀ c top, a ∉ P.graph.legs c top) ∧
      endIncl P.space o m = P.graph.arc a.1 (1 / 2, level a.2, 0) := by
  obtain ⟨a, ha, h'⟩ := P.graph.support_inter_boundary.subset ⟨h, endIncl_mem P.space o m⟩
  exact ⟨a, ha, h'.symm⟩

variable {P o} in
/-- The framing of an arc that ends on the boundary is tangent to the boundary there. -/
theorem exists_direction {m : (endSurface P.space o).M} {a : Fin P.graph.arcs × Bool}
    (ha : ∀ c top, a ∉ P.graph.legs c top)
    (h : endIncl P.space o m = P.graph.arc a.1 (1 / 2, level a.2, 0)) :
    ∃ v : Module.Ray ℝ (TangentSpace (𝓡 2) m),
      SameRay ℝ (mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (endIncl P.space o) m v.someVector)
        (velocity (P.graph.rise (.inl a.1) (1 / 2, level a.2))) := by
  let q₀ : EuclideanSpace ℝ (Fin 2) := !₂[1 / 2, 0]
  have hq : (q₀ 0, level a.2, q₀ 1) ∈ box :=
    ⟨by norm_num [q₀], RibbonGraph.level_mem _, by norm_num [q₀]⟩
  obtain ⟨hj, hjb, hs⟩ := isThick_face (P.graph.isThick_arc a.1) ha hq
  set j := face (P.graph.arc a.1) a.2
  let J : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) :=
    mfderiv (𝓡 2) (𝓡∂ (2 + 1)) j q₀
  have hJ : Function.Injective J :=
    Bordism.HQFTBridge.injective_of_boundaryOrientationDet_ne_zero _ fun h₀ =>
      hs.ne' (by rw [h₀, mul_zero, mul_zero])
  have hi := contMDiff_endIncl P.space o
  obtain ⟨χ, hχ, hχa, H⟩ := exists_lift hj hjb hJ ((hi m).mdifferentiableAt (by simp))
    hi.continuous (.of_forall (endIncl_mem P.space o)) h
  let D : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := mfderiv (𝓡 2) (𝓡 2) χ m
  let E : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) :=
    mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (endIncl P.space o) m
  have hE : E = J.comp D :=
    ((HasMFDerivAt.comp (g := j) m (hχa.symm ▸ (hj.mdifferentiableAt (by simp)).hasMFDerivAt)
      hχ.hasMFDerivAt).congr_of_eventuallyEq (H.mono fun _ h => h.2.symm)).mfderiv
  have hEi : Function.Injective E :=
    Bordism.HQFTBridge.injective_of_boundaryOrientationDet_ne_zero _ fun h₀ =>
      (sign_endIncl P.space o m).ne' (by rw [h₀, mul_zero, mul_zero])
  have hD : Function.Injective D.toLinearMap := fun v w h' => hEi (by
    rw [hE]
    exact congrArg J h')
  obtain ⟨v, hv⟩ := LinearMap.surjective_of_injective hD (!₂[0, 1] : EuclideanSpace ℝ (Fin 2))
  have hv₀ : v ≠ 0 := by
    rintro rfl
    simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) hv
  have hvel : velocity (P.graph.rise (.inl a.1) (1 / 2, level a.2)) = E v := by
    rw [hE]
    exact (velocity_face (hj.mdifferentiableAt (by simp))).trans (congrArg J hv.symm)
  refine ⟨rayOfNeZero ℝ v hv₀, ?_⟩
  rw [hvel]
  exact ((ray_eq_iff (Module.Ray.someVector_ne_zero _) hv₀).1 (Module.Ray.someVector_ray _)).map
    E.toLinearMap

/-- **The marked surface on the boundary** of a `G`-graph: its outgoing (`o = true`) or its incoming
end, the latter with the opposite orientation and the opposite signs. -/
def boundary : MarkedSurface X x where
  toPointedClosedManifold := endSurface P.space o
  marks := endIncl P.space o ⁻¹' P.graph.support
  finite_marks := by
    refine Finite.of_finite_image ?_ (injective_endIncl P.space o).injOn
    refine (Set.toFinite ((fun a : Fin P.graph.arcs × Bool =>
      P.graph.arc a.1 (1 / 2, level a.2, 0)) '' {a | ∀ c top, a ∉ P.graph.legs c top})).subset ?_
    rintro _ ⟨m, hm, rfl⟩
    obtain ⟨a, ha, h⟩ := exists_tip hm
    exact ⟨a, ha, h.symm⟩
  disjoint_marks := disjoint_left.2 fun m hm hp => by
    obtain ⟨a, ha, h⟩ := exists_tip hm
    exact P.graph.end_notMem a.1 a.2 ha (h ▸ endIncl_mem_boundaryPoints hp)
  direction a := (exists_direction (exists_tip a.2).choose_spec.1
    (exists_tip a.2).choose_spec.2).choose
  sign a := (exists_tip a.2).choose.2 == o
  mapClass := P.mapClass.comap
    ⟨fun m => ⟨endIncl P.space o m, m.2⟩,
      ((contMDiff_endIncl P.space o).continuous.comp continuous_subtype_val).subtype_mk _⟩
    fun _ hm => .inl (endIncl_mem_boundaryPoints hm)

end GGraph

section Zero

variable {X : Type v'} [TopologicalSpace X] {x : X} (k : Type w) [Field k] {G : Type w'} [Group G]
  (φ : FundamentalGroup.Concat X x ≃* G)

theorem zeroCat_iso_eq {a b : ZeroCat.{0, 0}} (f g : a ≅ b) : f = g :=
  Iso.ext (Subsingleton.elim _ _)

/-- A marked surface with colours in the zero category. -/
def MarkedSurface.zeroColoured (M : MarkedSurface X x) : ColouredSurface (zeroCrossed k G) φ where
  toMarkedSurface := M
  colour _ := default
  colour_mem _ _ _ := trivial
  iso _ _ _ _ _ _ := ZeroCat.iso _ _
  iso_refl _ _ _ := zeroCat_iso_eq _ _
  iso_trans _ _ _ _ _ _ _ _ _ _ _ _ _ := zeroCat_iso_eq _ _

/-- A `G`-graph with colours in the zero category. -/
def GGraph.zeroColoured (P : GGraph X x) : ColouredXGraph (zeroCrossed k G) φ where
  toXGraph := P
  colouring :=
    { colour := fun _ => default
      colour_mem := fun _ => trivial
      iso := fun _ _ _ _ _ _ => ZeroCat.iso _ _
      iso_refl := fun _ _ _ => zeroCat_iso_eq _ _
      iso_trans := fun _ _ _ _ _ _ _ _ _ _ _ _ _ => zeroCat_iso_eq _ _
      hom := fun _ => 0
      hom_natural := fun _ _ _ _ _ _ => Subsingleton.elim _ _ }

/-- The marked surface on the boundary is an end of the `G`-graph. -/
def GGraph.boundaryEnd (P : GGraph X x) (o : Bool) :
    ((P.boundary o).zeroColoured k φ).EndIso (P.zeroColoured k φ) o where
  toDiffeomorph := .refl _ _ _
  isPreserving := (endSurface P.space o).orientation.isPreserving_id
  image_basepoints := image_id _
  mem_marks _ := .rfl
  tip a := (exists_tip a.2).choose
  apply_mark a := (exists_tip a.2).choose_spec.2
  direction_eq a := (exists_direction (exists_tip a.2).choose_spec.1
    (exists_tip a.2).choose_spec.2).choose_spec
  sign_eq _ := rfl
  mapClass_eq := by
    obtain ⟨h, hh⟩ := Quotient.exists_rep P.mapClass
    exact ⟨⟨h.comap _ _, congrArg (BasedMap.HomotopyClass.comap _ _) hh⟩, ⟨h, hh⟩,
      fun m w hw => congrArg h.1 (Subtype.ext hw.symm)⟩
  colourIso _ _ _ := ZeroCat.iso _ _
  colourIso_comp _ _ _ _ _ _ _ _ _ _ _ _ _ _ := zeroCat_iso_eq _ _

end Zero

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}
  (P : ColouredXGraph S φ) (o : Bool)

omit [RightRigidCategory C] in
/-- The isomorphism for a product of detours. -/
theorem Precolouring.iso_of_eq_trans {P : GGraph X x} (u : Precolouring S φ P) {p q q' : P.Point}
    {r : Fin P.graph.arcs} {β : P.Detour p q} {δ : P.Detour q q'} {ε : P.Detour p q'}
    (h : ε = β.trans δ) {γ : P.Track q' (.inl r)} {γ' : P.Track q (.inl r)}
    {γ'' : P.Track p (.inl r)} {a b : G} (hβ hδ hε ha hb hab) :
    u.iso ε γ γ'' hε (a * b) hab = u.iso β γ' γ'' hβ a ha ≪≫
      (S.action.F a).mapIso (u.iso δ γ γ' hδ b hb) ≪≫ (S.action.γ a b).app (u.colour γ) := by
  subst h
  exact u.iso_trans β δ γ γ' γ'' a b hβ hδ hε ha hb hab

/-- **The coloured surface on the boundary** of a coloured `G`-graph, its outgoing (`o = true`) or
its incoming end: a track of a marked point has the colour of the track of the arc that it
determines. -/
def ColouredXGraph.boundary : ColouredSurface S φ :=
  let r := P.boundaryEnd k φ o
  { P.toXGraph.boundary o with
    colour := fun γ => P.colouring.colour (r.track γ)
    colour_mem := fun γ μ h => r.elem_eq_degree h ▸ P.colouring.colour_mem (r.track γ.track)
    iso := fun β γ γ' hγ b hb => P.colouring.iso (r.loop β) (r.track γ) (r.track γ')
      ((r.track_comp β γ).symm.trans (congrArg r.track hγ)) b ((r.elem_loop β).trans hb)
    iso_refl := fun γ hγ hb => P.colouring.iso_refl _ _ _
    iso_trans := fun β δ γ γ' γ'' b d hβ hδ hβδ hb hd hbd => by
      refine P.colouring.iso_of_eq_trans ?_ _ _ _ _ _ _
      induction β using Path.Homotopic.Quotient.ind with | mk β =>
      induction δ using Path.Homotopic.Quotient.ind with | mk δ =>
      exact congrArg Path.Homotopic.Quotient.mk (Path.map_trans ..) }

/-- The coloured surface on the boundary is an end of the coloured `G`-graph. -/
def ColouredXGraph.boundaryIso : (P.boundary o).EndIso P o :=
  let r := P.boundaryEnd k φ o
  have e : ∀ {p : (P.boundary o).Point} {q : P.Point} {a : (P.boundary o).marks}
      (γ : (P.boundary o).Track p a) (τ : P.Track q (.inl (r.tip a).1)),
      MarkedSurface.MapsTrack (endIncl P.space o) γ τ →
        P.colouring.colour (r.track γ) = P.colouring.colour τ := fun γ τ h => by
    obtain rfl := r.eq_point h
    obtain rfl := r.mapsTrack_iff.1 h
    rfl
  { toDiffeomorph := r.toDiffeomorph
    isPreserving := r.isPreserving
    image_basepoints := r.image_basepoints
    mem_marks := r.mem_marks
    tip := r.tip
    apply_mark := r.apply_mark
    direction_eq := r.direction_eq
    sign_eq := r.sign_eq
    mapClass_eq := r.mapClass_eq
    colourIso := fun γ τ h => eqToIso (e γ τ h)
    colourIso_comp := fun {p q a} β β' hβ γ γ' τ τ' hγ hτ h h' b hb hb' => by
      obtain rfl := r.eq_point h
      obtain rfl := r.mapsLoop_iff.1 hβ
      obtain rfl := r.mapsTrack_iff.1 h
      obtain rfl := r.mapsTrack_iff.1 h'
      exact (Iso.refl_trans _).trans ((Iso.trans_refl _).symm.trans
        (congrArg (_ ≪≫ ·) (Functor.mapIso_refl (S.action.F b) _).symm)) }

/-- **The isomorphisms onto an end** of a coloured `G`-graph are the isomorphisms of coloured
surfaces onto its boundary there. -/
theorem ColouredXGraph.bijective_comp_boundaryIso {M : ColouredSurface S φ} :
    Function.Bijective
      ((P.boundaryIso o).comp : M.IsoOnto (P.boundary o) univ → M.EndIso P o) :=
  (P.boundaryIso o).bijective_comp

end FurtherTheory.GraphHQFT
