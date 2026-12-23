import Canon.Lemmas.HigherCat.FibreProductDetection
import Canon.Lemmas.InfinityCat.FullyFaithfulEdges
import Canon.Lemmas.InfinityCat.LeftFibrationVertices
import Canon.Lemmas.InfinityCat.LocalCospanSquare
import Canon.Lemmas.InfinityCat.LocalPoints

/-!
# The components of a section along a part of a shape

Let `W` be a left fibration over the nerve of a thin category with a section `σ` and let `i` map
into the nerve. The points all of whose edges to the image of `i` end in the component of `σ` form
a left fibration that is local along `i` when `W` is. Its fibres over the image of `i` are the
components of `σ`, so the comparison at the end of a cospan applies to these components: a map
that is a weak equivalence on the components at the feet and on the points over the apex that lead
to them is one on the component at the end.

## Main definitions and results

* `SSet.componentPoints`: the points with all such edges in the component of a section.
* `SSet.restricts_componentPoints`: locality.
* `SSet.subsingleton_π₀_componentPoints`: connectedness over the image of `i`.
* `SSet.IsLocalAlong.isWeakEquivalence_fibre_end`,
  `SSet.isWeakEquivalence_componentMap_foot`: the end of a cospan.
-/

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open InfinityCat InfinityCat.LeftLocalization

noncomputable section

namespace SSet

section End

open HomotopicalAlgebra
open scoped SSet.modelCategoryQuillen
open InfinityCat.mapOver

variable {B : SSet.{u}} {T' W W' : Over B} {D : nerve (AsSmall.{u, 0, 0} WalkingCospan) ⟶ B}
  {j : Over.mk D ⟶ T'} {t' : T'.left _⦋0⦌}

/-- **The end of a cospan.** A map of left fibrations local along a cone over a cospan, with
connected fibres over its end and weak equivalences on the fibres over its feet and over the apex,
is one on the fibres over the end, as soon as the source has a section over the cospan. -/
theorem IsLocalAlong.isWeakEquivalence_fibre_end (hW : leftFibrations W.hom)
    (hW' : leftFibrations W'.hom) (hj : IsLocalAlong j W) (hj' : IsLocalAlong j W')
    (ht' : leftAnodyne (SSet.const t' : (Δ[0] : SSet.{u}) ⟶ T'.left)) (f : W ⟶ W')
    (m : Over.mk D ⟶ W)
    (hl : HigherCat.IsWeakEquivalence (overFibreMap f
      (D.app _ (ComposableArrows.mk₀ (AsSmall.up.obj WalkingCospan.left)))))
    (hr : HigherCat.IsWeakEquivalence (overFibreMap f
      (D.app _ (ComposableArrows.mk₀ (AsSmall.up.obj WalkingCospan.right)))))
    [Subsingleton (π₀ (pullback W.hom (SSet.const (X := Δ[0])
      (D.app _ (ComposableArrows.mk₀ (AsSmall.up.obj WalkingCospan.one))))))]
    [Subsingleton (π₀ (pullback W'.hom (SSet.const (X := Δ[0])
      (D.app _ (ComposableArrows.mk₀ (AsSmall.up.obj WalkingCospan.one))))))]
    (h : HigherCat.IsWeakEquivalence (overFibreMap f (T'.hom.app _ t'))) :
    HigherCat.IsWeakEquivalence (overFibreMap f
      (D.app _ (ComposableArrows.mk₀ (AsSmall.up.obj WalkingCospan.one)))) := by
  have := fun {A : SSet.{u}} (g : A ⟶ B) => hW.kanComplex_mapOver g
  have := fun {A : SSet.{u}} (g : A ⟶ B) => hW'.kanComplex_mapOver g
  obtain ⟨⟨vl, hvl, al⟩, ⟨vr, hvr, ar⟩, vo, hvo, ao⟩ := exists_leg_vertices.{u}
  have := hW.fibration_precomp (Subcomplex.homOfLE (inf_le_left : leftLeg.{u} ⊓ rightLeg ≤ _))
    (by rw [← Category.assoc, Subcomplex.homOfLE_ι] : _ ≫ leftLeg.ι ≫ D = _)
  have := hW'.fibration_precomp (Subcomplex.homOfLE (inf_le_left : leftLeg.{u} ⊓ rightLeg ≤ _))
    (by rw [← Category.assoc, Subcomplex.homOfLE_ι] : _ ≫ leftLeg.ι ≫ D = _)
  -- a weak equivalence on the fibre over a left anodyne vertex is one on maps over the base
  have key : ∀ {A : SSet.{u}} (g : A ⟶ B) (v : A _⦋0⦌),
      leftAnodyne (SSet.const v : (Δ[0] : SSet.{u}) ⟶ A) →
        HigherCat.IsWeakEquivalence (overFibreMap f (g.app _ v)) →
          HigherCat.IsWeakEquivalence (postcomp g f.left (Over.w f)) := fun g v hv hf ↦ by
    refine HigherCat.IsWeakEquivalence.of_comp_right
      (isWeakEquivalence_evalFibre g W'.hom hW' v hv) ?_
    rw [postcomp_evalFibre]
    exact (isWeakEquivalence_evalFibre g W.hom hW v hv).comp hf
  have hL := key (leftLeg.ι ≫ D) vl al
    (by show HigherCat.IsWeakEquivalence (overFibreMap f (D.app _ vl.1)); rw [hvl]; exact hl)
  have hR := key (rightLeg.ι ≫ D) vr ar
    (by show HigherCat.IsWeakEquivalence (overFibreMap f (D.app _ vr.1)); rw [hvr]; exact hr)
  -- maps from the cospan
  have hω : HigherCat.IsWeakEquivalence (postcomp D f.left (Over.w f)) := by
    rw [isLocalAlong_iff_isEquivalence_precomp, isEquivalence_iff_isWeakEquivalence] at hj hj'
    refine HigherCat.IsWeakEquivalence.of_comp_left hj ?_
    refine (congrArg HigherCat.IsWeakEquivalence
      (postcomp_precomp j.left (Over.w j) f.left (Over.w f))).mp ?_
    exact (key T'.hom t' ht' h).comp hj'
  -- the common end
  let b := (leftLeg.{u} ⊓ rightLeg).ι ≫ D
  have hev := isWeakEquivalence_evalFibre b W.hom hW vo ao
  have hev' := isWeakEquivalence_evalFibre b W'.hom hW' vo ao
  have hb : b.app _ vo = D.app (op ⦋0⦌) (ComposableArrows.mk₀ (AsSmall.up.obj WalkingCospan.one)) :=
    congrArg (fun x => D.app (op ⦋0⦌) x) hvo
  rw [← hb]
  have : Subsingleton (π₀ (mapOver b W.hom)) := by
    have : Subsingleton (π₀ (pullback W.hom (SSet.const (X := Δ[0]) (b.app _ vo)))) := by
      rw [hb]; infer_instance
    exact hev.bijective_mapπ₀.1.subsingleton
  have : Subsingleton (π₀ (mapOver b W'.hom)) := by
    have : Subsingleton (π₀ (pullback W'.hom (SSet.const (X := Δ[0]) (b.app _ vo)))) := by
      rw [hb]; infer_instance
    exact hev'.bijective_mapπ₀.1.subsingleton
  have hγ := HigherCat.isWeakEquivalence_base_of_fibreProduct
    (isPullback_precomp_union W.hom D leftLeg_sup_rightLeg rfl rfl)
    (isPullback_precomp_union W'.hom D leftLeg_sup_rightLeg rfl rfl)
    (ω := postcomp D f.left (Over.w f)) (α := postcomp _ f.left (Over.w f))
    (β := postcomp _ f.left (Over.w f)) (γ := postcomp b f.left (Over.w f))
    (postcomp_precomp _ _ _ _) (postcomp_precomp _ _ _ _) (postcomp_precomp _ _ _ _).symm
    (postcomp_precomp _ _ _ _).symm hω hL hR
    (mapOver.curry _ _ (fst _ _ ≫ leftLeg.ι ≫ m.left)
      (by rw [Category.assoc, Category.assoc, Over.w m]; rfl))
    (mapOver.curry _ _ (fst _ _ ≫ rightLeg.ι ≫ m.left)
      (by rw [Category.assoc, Category.assoc, Over.w m]; rfl))
  refine HigherCat.IsWeakEquivalence.of_comp_left hev ?_
  rw [← postcomp_evalFibre b W.hom vo f.left (Over.w f)]
  exact hγ.comp hev'

end End

variable {C : Type u} [SmallCategory C] [Quiver.IsThin C]

/-- In the nerve of a thin category an edge is determined by its ends. -/
theorem edge_eq_of_isThin {e e' : (nerve C) _⦋1⦌}
    (h₁ : (nerve C).δ 1 e = (nerve C).δ 1 e') (h₀ : (nerve C).δ 0 e = (nerve C).δ 0 e') :
    e = e' :=
  ComposableArrows.ext₁ (congrArg (fun c : (nerve C) _⦋0⦌ ↦ (c : ComposableArrows C 0).obj 0) h₁ :)
    (congrArg (fun c : (nerve C) _⦋0⦌ ↦ (c : ComposableArrows C 0).obj 0) h₀ :)
    (Subsingleton.elim _ _)

variable {K : SSet.{u}} {W W' : Over (nerve C)} (i : K ⟶ nerve C)
  (σ : Over.mk (𝟙 (nerve C)) ⟶ W)

/-- The points all of whose edges to the image of `i` end in the component of the section. -/
def componentPoints : Set (W.left _⦋0⦌) :=
  {w | ∀ (w' : W.left _⦋0⦌) (k : K _⦋0⦌), Nonempty (Edge w w') →
    W.hom.app _ w' = i.app _ k → Nonempty (Edge w' (σ.left.app _ (i.app _ k)))}

variable {i σ} (hW : leftFibrations W.hom)

omit [Quiver.IsThin C] in
/-- The section lies over the identity. -/
theorem hom_app_section (c : (nerve C) _⦋0⦌) : W.hom.app _ (σ.left.app _ c) = c :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (Over.w σ) (op ⦋0⦌)) c

include hW

omit [Quiver.IsThin C] in
/-- Edges out of a point compose. -/
theorem nonempty_edge_comp_of_leftFibrations {x y z : W.left _⦋0⦌} (a : Edge x y) (b : Edge y z) :
    Nonempty (Edge x z) := by
  have := hW.innerFibration
  have : Quasicategory W.left := quasicategory_of_innerFibration W.hom
  obtain ⟨c, -⟩ := InfinityCat.exists_compStruct a b
  exact ⟨c⟩

/-- Two points reached from one are joined along an edge between their images. -/
theorem nonempty_edge_of_span {x y z : W.left _⦋0⦌} (a : Edge x y) (b : Edge x z)
    (d : Edge (W.hom.app _ y) (W.hom.app _ z)) : Nonempty (Edge y z) := by
  obtain ⟨c, ⟨s⟩⟩ := InfinityCat.exists_compStruct (a.map W.hom) d
  obtain ⟨τ, hτ₂, hτ₁, -⟩ := hW.exists_triangle a.edge b.edge s.simplex
    (a.src_eq.trans b.src_eq.symm) s.d₂
    (s.d₁.trans (edge_eq_of_isThin (c.src_eq.trans (b.map W.hom).src_eq.symm)
      (c.tgt_eq.trans (b.map W.hom).tgt_eq.symm)))
  exact ⟨Edge.mk (W.left.δ 0 τ)
    ((δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (by decide) τ).symm.trans
      ((congrArg (W.left.δ 0) hτ₂).trans a.tgt_eq))
    ((δ_comp_δ_apply (i := (0 : Fin 2)) (j := 0) le_rfl τ).symm.trans
      ((congrArg (W.left.δ 0) hτ₁).trans b.tgt_eq))⟩

/-- An edge in a fibre reverses. -/
theorem nonempty_edge_reverse {x y : W.left _⦋0⦌} (a : Edge x y)
    (h : W.hom.app _ y = W.hom.app _ x) : Nonempty (Edge y x) :=
  nonempty_edge_of_span hW a (Edge.id x) (Edge.ofEq (Edge.id _) h.symm rfl)

omit [Quiver.IsThin C] in
/-- The component points are closed under targets of edges. -/
theorem componentPoints_forward {x y : W.left _⦋0⦌} (a : Edge x y)
    (hx : x ∈ componentPoints i σ) : y ∈ componentPoints i σ := fun w' k ⟨b⟩ h ↦
  hx w' k (nonempty_edge_comp_of_leftFibrations hW a b) h

/-- Over the image of `i` the component points are the components of the section. -/
theorem mem_componentPoints_iff {w : W.left _⦋0⦌} {k : K _⦋0⦌}
    (hw : W.hom.app _ w = i.app _ k) :
    w ∈ componentPoints i σ ↔ Nonempty (Edge w (σ.left.app _ (i.app _ k))) := by
  refine ⟨fun h ↦ h w k ⟨Edge.id w⟩ hw, fun ⟨a⟩ w' l ⟨b⟩ hl ↦ ?_⟩
  let e : Edge (σ.left.app (op ⦋0⦌) (i.app _ k)) (σ.left.app _ (i.app _ l)) :=
    (Edge.ofEq (b.map W.hom) hw hl).map σ.left
  obtain ⟨c⟩ := nonempty_edge_comp_of_leftFibrations hW a e
  exact nonempty_edge_of_span hW b c
    (Edge.ofEq (Edge.id (i.app _ l)) hl.symm (hom_app_section _).symm)

omit [Quiver.IsThin C] in
/-- The component points form a left fibration. -/
theorem leftFibrations_componentPoints :
    leftFibrations ((fullSubcomplex W.left (componentPoints i σ)).ι ≫ W.hom) :=
  MorphismProperty.comp_mem leftHornInclusions.rlp _ _
    (InfinityCat.leftFibrations_fullSubcomplex_ι _ fun _ _ a h ↦ componentPoints_forward hW a h)
    hW

/-- A section with values in the component points over the image of `i` has all its values in
them. -/
theorem componentPoints_of_section (b : Over.mk (𝟙 (nerve C)) ⟶ W)
    (hb : ∀ l : K _⦋0⦌, b.left.app _ (i.app _ l) ∈ componentPoints i σ) (c : (nerve C) _⦋0⦌) :
    b.left.app _ c ∈ componentPoints i σ := fun w' l ⟨a⟩ hl ↦ by
  have hbc : ∀ c, W.hom.app _ (b.left.app _ c) = c := fun c ↦
    ConcreteCategory.congr_hom (NatTrans.congr_app (Over.w b) (op ⦋0⦌)) c
  -- the transported point of the section `b`
  let e : Edge (b.left.app (op ⦋0⦌) c) (b.left.app _ (i.app _ l)) :=
    (Edge.ofEq (a.map W.hom) (hbc c) hl).map b.left
  have hmem := hb l
  rw [mem_componentPoints_iff hW (hbc _)] at hmem
  obtain ⟨d⟩ := hmem
  obtain ⟨e'⟩ := nonempty_edge_comp_of_leftFibrations hW e d
  exact nonempty_edge_of_span hW a e'
    (Edge.ofEq (Edge.id (i.app _ l)) hl.symm (hom_app_section _).symm)

/-- **The component points are local along `i` when `W` is.** -/
theorem restricts_componentPoints (j : Over.mk i ⟶ Over.mk (𝟙 (nerve C)))
    (h : Restricts j W) :
    Restricts j (Over.mk ((fullSubcomplex W.left (componentPoints i σ)).ι ≫ W.hom)) := by
  refine restricts_fullSubcomplex j _ h fun b hb ↦ componentPoints_of_section hW b fun l ↦ ?_
  have hj : j.left.app _ l = i.app _ l :=
    ConcreteCategory.congr_hom (NatTrans.congr_app ((Category.comp_id _).symm.trans (Over.w j))
      (op ⦋0⦌)) l
  exact hj ▸ hb l

/-- The fibres of the component points over the image of `i` are connected. -/
theorem subsingleton_π₀_componentPoints (k : K _⦋0⦌) :
    Subsingleton (π₀ (pullback ((fullSubcomplex W.left (componentPoints i σ)).ι ≫ W.hom)
      (SSet.const (X := Δ[0]) (i.app _ k)))) := by
  let P := fullSubcomplex W.left (componentPoints i σ)
  let F := pullback (P.ι ≫ W.hom) (SSet.const (X := Δ[0]) (i.app _ k))
  have hF : ∀ x : F _⦋0⦌,
      W.hom.app _ ((pullback.fst _ _ : F ⟶ (P : SSet.{u})).app _ x).1 = i.app _ k :=
    fun x ↦ (ConcreteCategory.congr_hom (NatTrans.congr_app
      (pullback.condition (f := P.ι ≫ W.hom) (g := SSet.const (X := Δ[0]) (i.app _ k)))
        (op ⦋0⦌)) x :).trans (SSet.const_app_vertex _ _)
  refine ⟨fun x y ↦ ?_⟩
  obtain ⟨x, rfl⟩ := π₀.mk_surjective x
  obtain ⟨y, rfl⟩ := π₀.mk_surjective y
  let a : (P : SSet.{u}) _⦋0⦌ := (pullback.fst _ _ : F ⟶ (P : SSet.{u})).app _ x
  let b : (P : SSet.{u}) _⦋0⦌ := (pullback.fst _ _ : F ⟶ (P : SSet.{u})).app _ y
  have hmem : ∀ z : (P : SSet.{u}) _⦋0⦌, z.1 ∈ componentPoints i σ := fun z ↦
    (vertex_mem_fullSubcomplex_iff _).1 z.2
  obtain ⟨e₁⟩ := (mem_componentPoints_iff hW (hF x)).1 (hmem a)
  obtain ⟨e₂⟩ := (mem_componentPoints_iff hW (hF y)).1 (hmem b)
  obtain ⟨e₂'⟩ := nonempty_edge_reverse hW e₂ ((hom_app_section _).trans (hF y).symm)
  obtain ⟨e₃⟩ := nonempty_edge_comp_of_leftFibrations hW e₁ e₂'
  obtain ⟨e, he⟩ :=
    InfinityCat.exists_map_ι_eq (C := W.left) (P := componentPoints i σ) (x := a) (y := b) e₃
  have hbase : yonedaEquiv.symm e.edge ≫ P.ι ≫ W.hom =
      stdSimplex.isTerminalObj₀.from _ ≫ SSet.const (i.app _ k) := by
    rw [SSet.comp_const, yonedaEquiv_symm_comp]
    refine (Equiv.symm_apply_eq _).2 (edge_eq_of_isThin ?_ ?_)
    · exact ((e.map (P.ι ≫ W.hom)).src_eq.trans (hF x)).trans
        ((SSet.const_app_vertex _ _).symm.trans
        (δ_naturality_apply (SSet.const (X := Δ[1]) (i.app (op ⦋0⦌) k)) (1 : Fin 2)
          (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))))
    · exact ((e.map (P.ι ≫ W.hom)).tgt_eq.trans (hF y)).trans
        ((SSet.const_app_vertex _ _).symm.trans
        (δ_naturality_apply (SSet.const (X := Δ[1]) (i.app (op ⦋0⦌) k)) (0 : Fin 2)
          (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))))
  let l : (Δ[1] : SSet.{u}) ⟶ F := pullback.lift (yonedaEquiv.symm e.edge) _ hbase
  have := mono_const_vertex (i.app (op ⦋0⦌) k)
  have hinj := (mono_iff_injective ((pullback.fst (P.ι ≫ W.hom)
    (SSet.const (X := Δ[0]) (i.app _ k))).app (op ⦋0⦌))).1 inferInstance
  have hl : (pullback.fst _ _ : F ⟶ (P : SSet.{u})).app _ (yonedaEquiv l) = e.edge := by
    exact (yonedaEquiv_comp _ _).symm.trans ((congrArg yonedaEquiv (pullback.lift_fst _ _ _)).trans
      (Equiv.apply_symm_apply _ _))
  refine π₀.sound (Edge.mk (yonedaEquiv l) (hinj ?_) (hinj ?_))
  · exact (δ_naturality_apply _ (1 : Fin 2) _).trans ((congrArg _ hl).trans e.src_eq)
  · exact (δ_naturality_apply _ (0 : Fin 2) _).trans ((congrArg _ hl).trans e.tgt_eq)

/-- A point is a component point as soon as it reaches the component over vertices that lead to
all those of the image of `i`. -/
theorem mem_componentPoints_of_legs {w : W.left _⦋0⦌}
    (h : ∀ k : K _⦋0⦌, ∃ k₀ : K _⦋0⦌, Nonempty (Edge (i.app _ k₀) (i.app _ k)) ∧
      Nonempty (Edge w (σ.left.app _ (i.app _ k₀)))) :
    w ∈ componentPoints i σ := fun w' k ⟨a⟩ hk ↦ by
  obtain ⟨k₀, ⟨e⟩, ⟨b⟩⟩ := h k
  obtain ⟨c⟩ := nonempty_edge_comp_of_leftFibrations hW b (e.map σ.left)
  exact nonempty_edge_of_span hW a c
    (Edge.ofEq (Edge.id (i.app _ k)) hk.symm (hom_app_section _).symm)

variable (hW' : leftFibrations W'.hom) (f : W ⟶ W')

include hW' in
/-- A map over the base takes component points to component points of the image section. -/
theorem componentPoints_map {w : W.left _⦋0⦌} (hw : w ∈ componentPoints i σ) :
    f.left.app _ w ∈ componentPoints i (σ ≫ f) := fun w'' k ⟨a⟩ hk ↦ by
  have hf : ∀ x, W'.hom.app _ (f.left.app _ x) = W.hom.app _ x := fun x ↦
    ConcreteCategory.congr_hom (NatTrans.congr_app (Over.w f) (op ⦋0⦌)) x
  obtain ⟨e, he₁, he⟩ := hW.exists_lift_edge w
    (Edge.ofEq (a.map W'.hom) (hf w) rfl).edge (Edge.ofEq (a.map W'.hom) (hf w) rfl).src_eq
  have hk' : W.hom.app _ (W.left.δ 0 e) = i.app _ k :=
    ((δ_naturality_apply W.hom (0 : Fin 2) e).trans (congrArg _ he)).trans
      ((a.map W'.hom).tgt_eq.trans hk)
  obtain ⟨b⟩ := hw _ k ⟨Edge.mk e he₁ rfl⟩ hk'
  obtain ⟨c⟩ :=
    nonempty_edge_comp_of_leftFibrations hW' ((Edge.mk e he₁ rfl).map f.left) (b.map f.left)
  exact nonempty_edge_of_span hW' a c
    (Edge.ofEq (Edge.id (i.app _ k)) hk.symm (hom_app_section _).symm)

variable (i σ) in
/-- The component points over the base. -/
abbrev componentFibration : Over (nerve C) :=
  Over.mk ((fullSubcomplex W.left (componentPoints i σ)).ι ≫ W.hom)

variable (i σ) in
/-- A map over the base on component points. -/
def componentMap : componentFibration i σ ⟶ componentFibration i (σ ≫ f) :=
  Over.homMk (Subcomplex.lift ((fullSubcomplex W.left (componentPoints i σ)).ι ≫ f.left)
    (by
      rintro d _ ⟨z, rfl⟩ v
      rw [← NatTrans.naturality_apply]
      exact componentPoints_map hW hW' f
        ((vertex_mem_fullSubcomplex_iff _).1
          (((fullSubcomplex W.left (componentPoints i σ)) : SSet.{u}).map v.op z).2)))
    (by
      refine (Category.assoc _ _ _).symm.trans ?_
      exact (congrArg (· ≫ W'.hom) (Subcomplex.lift_ι _ _)).trans
        ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Over.w f))))

/-- The vertex of an object of the cospan. -/
abbrev cospanVertex (o : WalkingCospan) : (nerve (AsSmall.{u, 0, 0} WalkingCospan)) _⦋0⦌ :=
  ComposableArrows.mk₀ (AsSmall.up.obj o)

include hW hW' in
/-- **The end of a cospan on components.** A map of left fibrations with a section, with target
local along a cone over a cospan and source local at the components, is a weak equivalence on the
component at the end as soon as it is one on
the components at the feet and on the points over the apex that lead to these components. -/
theorem isWeakEquivalence_componentMap_foot {D : nerve (AsSmall.{u, 0, 0} WalkingCospan) ⟶ nerve C}
    (σ : Over.mk (𝟙 (nerve C)) ⟶ W) (j : Over.mk D ⟶ Over.mk (𝟙 (nerve C))) [Mono j.left]
    (hj : Restricts j (componentFibration D σ)) (hj' : Restricts j W') {t' : (nerve C) _⦋0⦌}
    (ht' : leftAnodyne (SSet.const t' : (Δ[0] : SSet.{u}) ⟶ nerve C))
    (hl : HigherCat.IsWeakEquivalence (overFibreMap (componentMap D σ hW hW' f)
      (D.app _ (cospanVertex WalkingCospan.left))))
    (hr : HigherCat.IsWeakEquivalence (overFibreMap (componentMap D σ hW hW' f)
      (D.app _ (cospanVertex WalkingCospan.right))))
    (h : HigherCat.IsWeakEquivalence (overFibreMap (componentMap D σ hW hW' f) t')) :
    HigherCat.IsWeakEquivalence (overFibreMap (componentMap D σ hW hW' f)
      (D.app _ (cospanVertex WalkingCospan.one))) := by
  have hP := leftFibrations_componentPoints hW (i := D) (σ := σ)
  have hP' := leftFibrations_componentPoints hW' (i := D) (σ := σ ≫ f)
  have h₁ := (restricts_iff_isLocalAlong (W := componentFibration D σ) hP j).1 hj
  have h₁' := (restricts_iff_isLocalAlong (W := componentFibration D (σ ≫ f)) hP' j).1
    (restricts_componentPoints hW' j hj')
  have : Subsingleton (π₀ (pullback (componentFibration D σ).hom
      (SSet.const (X := Δ[0]) (D.app _ (cospanVertex WalkingCospan.one))))) :=
    subsingleton_π₀_componentPoints hW _
  have : Subsingleton (π₀ (pullback (componentFibration D (σ ≫ f)).hom
      (SSet.const (X := Δ[0]) (D.app _ (cospanVertex WalkingCospan.one))))) :=
    subsingleton_π₀_componentPoints hW' _
  refine IsLocalAlong.isWeakEquivalence_fibre_end hP hP' h₁ h₁' ht'
    (componentMap D σ hW hW' f) (Over.homMk (Subcomplex.lift (D ≫ σ.left) ?_) ?_) hl hr h
  · rintro d _ ⟨z, rfl⟩ v
    rw [← NatTrans.naturality_apply]
    exact (mem_componentPoints_iff hW (hom_app_section _)).2 ⟨Edge.id _⟩
  · refine (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ W.hom) (Subcomplex.lift_ι _ _)).trans ?_)
    exact (Category.assoc _ _ _).trans ((congrArg (D ≫ ·) (Over.w σ)).trans (Category.comp_id _))

end SSet
