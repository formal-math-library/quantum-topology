import Canon.Lemmas.InfinityCat.ComparisonMap
import Mathlib.AlgebraicTopology.Quasicategory.Nerve

/-!
# Universal arrows on edges

A vertex of a mapping space is an edge, and a comparison map sends an edge `g` to a composite of
the arrow with the image of `g`.  So a universal arrow `e : c ⟶ G d` of quasicategories gives,
for every `y`, a bijection of morphisms `d ⟶ y` and `c ⟶ G y` of the homotopy categories: every
edge `c ⟶ G y` is such a composite, and two edges with homotopic composites are homotopic.  In
nerves of categories it is the classical notion of a universal arrow.

## Main results

* `InfinityCat.IsUniversalArrow.exists_compStruct`, `InfinityCat.IsUniversalArrow.homotopic`:
  existence and uniqueness of factorisations.
* `InfinityCat.IsUniversalArrow.bijective_nerve`: the classical bijection for nerves.
-/

universe v u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

namespace MapSpace

variable {C : SSet.{u}} {a b : C _⦋0⦌} {M : SSet.{u}}

/-- A constant map has its value at every vertex. -/
theorem const_app_vertex {X : SSet.{u}} (x : C _⦋0⦌) (v : X _⦋0⦌) :
    (SSet.const x : X ⟶ C).app (op ⦋0⦌) v = x := by
  refine Eq.trans ?_ (Functor.map_id_apply C (op ⦋0⦌) x)
  exact congrArg (fun t => C.map t x) (Quiver.Hom.unop_inj (Subsingleton.elim _ _))

/-- The edge that a vertex of a mapping space is. -/
noncomputable def vertexEdge (v : (SSet.mapSpace C a b) _⦋0⦌) : Edge a b :=
  Edge.mk (SSet.yonedaEquiv (lift (SSet.const v) (𝟙 Δ[1]) ≫ mapSpaceEval C a b))
    ((δ_one_component _ _).trans (by rw [ι₀_eval]; exact const_app_vertex a v))
    ((δ_zero_component _ _).trans (by rw [ι₁_eval]; exact const_app_vertex b v))

/-- Every edge is a vertex of a mapping space. -/
theorem exists_vertexEdge_eq (f : Edge a b) :
    ∃ v : (SSet.mapSpace C a b) _⦋0⦌, vertexEdge v = f := by
  obtain ⟨φ, hφ⟩ := exists_family_eq (a := a) (b := b)
    (snd Δ[0] Δ[1] ≫ SSet.yonedaEquiv.symm f.edge)
    (by
      rw [ι₀_snd_assoc, const_comp]
      exact congrArg SSet.const (Eq.trans (congrArg (fun t : ⦋0⦌ ⟶ ⦋1⦌ => C.map t.op f.edge)
        (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun (l : Fin 1) => by
          fin_cases l; rfl)))) f.src_eq))
    (by
      rw [ι₁_snd_assoc, const_comp]
      exact congrArg SSet.const (Eq.trans (congrArg (fun t : ⦋0⦌ ⟶ ⦋1⦌ => C.map t.op f.edge)
        (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun (l : Fin 1) => by
          fin_cases l; rfl)))) f.tgt_eq))
  refine ⟨φ.app _ (stdSimplex.obj₀Equiv.symm 0), Edge.ext ?_⟩
  refine Eq.trans (congrArg SSet.yonedaEquiv ?_) (SSet.yonedaEquiv.apply_symm_apply f.edge)
  rw [← const_comp, show lift (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 1)) ≫ φ) (𝟙 Δ[1]) =
    lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 Δ[1]) ≫ (φ ▷ Δ[1]) by
      rw [lift_whiskerRight], Category.assoc, ← family, hφ, lift_snd_assoc, Category.id_comp]

variable [C.Quasicategory]

/-- Homotopic maps into a mapping space give homotopic edges at every vertex. -/
theorem homMk_vertexEdge_eq {φ ψ : M ⟶ SSet.mapSpace C a b} (h : cls φ = cls ψ)
    (k : M _⦋0⦌) :
    Truncated.HomotopyCategory.homMk (vertexEdge (φ.app _ k)).toTruncated =
      Truncated.HomotopyCategory.homMk (vertexEdge (ψ.app _ k)).toTruncated := by
  obtain ⟨σ, h₂, h₀, h₁⟩ := (MapEdge.cls_comp_cls_iff (family φ) (fst M Δ[1] ≫ SSet.const b)
    (family ψ) (ι₀_family φ) (ι₁_family φ) (ι₀_fst_assoc _ _) (ι₁_fst_assoc _ _)
    (ι₀_family ψ) (ι₁_family ψ)).1 (by rw [MapEdge.cls_fst, Category.comp_id]; exact h)
  have key : ∀ χ : M ⟶ SSet.mapSpace C a b,
      SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ family χ) =
        (vertexEdge (χ.app _ k)).edge := fun χ => by
    refine congrArg SSet.yonedaEquiv ?_
    rw [family, lift_whiskerRight_assoc, const_comp]
  obtain ⟨s⟩ := MapEdge.nonempty_compStruct_component (a₀ := ι₀_family φ) (a₁ := ι₁_family φ)
    (b₀ := ι₀_fst_assoc _ _) (b₁ := ι₁_fst_assoc _ _) (c₀ := ι₀_family ψ) (c₁ := ι₁_family ψ)
    h₂ h₀ h₁ k
  have hid : (MapEdge.component (fst M Δ[1] ≫ SSet.const b) (ι₀_fst_assoc _ _)
      (ι₁_fst_assoc _ _) k).edge = (Edge.id b).edge := by
    rw [MapEdge.component_fst]
    exact congrArg (C.σ 0) (const_app_vertex b k)
  obtain ⟨t⟩ : Nonempty (Edge.CompStruct (vertexEdge (φ.app _ k)) (Edge.id b)
      (vertexEdge (ψ.app _ k))) :=
    ⟨Edge.CompStruct.mk s.simplex (s.d₂.trans (key φ)) (s.d₀.trans hid) (s.d₁.trans (key ψ))⟩
  have := Truncated.HomotopyCategory.homMk_comp_homMk t.toTruncated
  rw [show Truncated.HomotopyCategory.homMk (Edge.id b).toTruncated = 𝟙 _ from
    Truncated.HomotopyCategory.homMk_id _, Category.comp_id] at this
  exact this

/-- Homotopic edges are homotopic as maps of the point into the mapping space. -/
theorem cls_const_eq {v w : (SSet.mapSpace C a b) _⦋0⦌}
    (h : Truncated.HomotopyCategory.homMk (vertexEdge v).toTruncated =
      Truncated.HomotopyCategory.homMk (vertexEdge w).toTruncated) :
    cls (SSet.const v : Δ[0] ⟶ _) = cls (SSet.const w) := by
  obtain ⟨s⟩ := (TwoCells.nonempty_compStruct_iff (vertexEdge v) (Edge.id b) (vertexEdge w)).2
    (by rw [show Truncated.HomotopyCategory.homMk (Edge.id b).toTruncated = 𝟙 _ from
      Truncated.HomotopyCategory.homMk_id _, Category.comp_id]; exact h)
  have hb : snd Δ[0] Δ[1] ≫ SSet.yonedaEquiv.symm (Edge.id b).edge =
      fst Δ[0] Δ[1] ≫ SSet.const b := by
    rw [comp_const]
    ext m p
    exact ((Functor.map_comp_apply C _ _ b).symm).trans (congrArg (fun t => C.map t b)
      (Quiver.Hom.unop_inj (Subsingleton.elim _ _)))
  have hv : ∀ z : (SSet.mapSpace C a b) _⦋0⦌,
      snd Δ[0] Δ[1] ≫ SSet.yonedaEquiv.symm (vertexEdge z).edge =
        family (SSet.const z : Δ[0] ⟶ _) := fun z => by
    change snd _ _ ≫ SSet.yonedaEquiv.symm (SSet.yonedaEquiv _) = _
    rw [Equiv.symm_apply_apply, family, comp_lift_assoc, comp_const,
      Category.comp_id]
    congr 1
  have := (MapEdge.cls_comp_cls_iff (family (SSet.const v : Δ[0] ⟶ _))
    (fst Δ[0] Δ[1] ≫ SSet.const b) (family (SSet.const w : Δ[0] ⟶ _)) (ι₀_family _) (ι₁_family _)
    (ι₀_fst_assoc _ _) (ι₁_fst_assoc _ _) (ι₀_family _) (ι₁_family _)).2
    ⟨snd _ _ ≫ SSet.yonedaEquiv.symm s.simplex, by
      rw [whiskerLeft_snd_assoc, stdSimplex.δ_comp_yonedaEquiv_symm, s.d₂, hv], by
      rw [whiskerLeft_snd_assoc, stdSimplex.δ_comp_yonedaEquiv_symm, s.d₀, hb], by
      rw [whiskerLeft_snd_assoc, stdSimplex.δ_comp_yonedaEquiv_symm, s.d₁, hv]⟩
  rwa [MapEdge.cls_fst, Category.comp_id] at this

end MapSpace

open MapSpace

variable {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory] {G : D ⟶ C} {c : C _⦋0⦌}
  {d : D _⦋0⦌} {e : Edge c (G.app _ d)} {y : D _⦋0⦌}

omit [C.Quasicategory] [D.Quasicategory] in
/-- A comparison map sends an edge to a composite of the arrow with its image. -/
theorem IsComparisonMap.homMk_comp
    {φ : SSet.mapSpace D d y ⟶ SSet.mapSpace C c (G.app _ y)} (h : IsComparisonMap G e y φ)
    (v : (SSet.mapSpace D d y) _⦋0⦌) :
    Truncated.HomotopyCategory.homMk e.toTruncated ≫
        Truncated.HomotopyCategory.homMk ((vertexEdge v).map G).toTruncated =
      Truncated.HomotopyCategory.homMk (vertexEdge (φ.app _ v)).toTruncated := by
  obtain ⟨σ, h₂, h₀, h₁⟩ := h
  have face : ∀ (i : Fin 3) (t : C _⦋1⦌) (k : SSet.mapSpace D d y ⊗ Δ[1] ⟶ C),
      (_ ◁ stdSimplex.δ i) ≫ σ = k → SSet.yonedaEquiv (lift (SSet.const v) (𝟙 Δ[1]) ≫ k) = t →
      C.δ i (SSet.yonedaEquiv (lift (SSet.const v) (𝟙 Δ[2]) ≫ σ)) = t := by
    rintro i t k rfl rfl
    refine (yonedaEquiv_δ_comp i _).symm.trans (congrArg SSet.yonedaEquiv ?_)
    rw [← Category.assoc, ← Category.assoc]
    congr 1
  refine Truncated.HomotopyCategory.homMk_comp_homMk (Edge.CompStruct.mk
    (SSet.yonedaEquiv (lift (SSet.const v) (𝟙 Δ[2]) ≫ σ)) (face 2 _ _ h₂ ?_) (face 0 _ _ h₀ ?_)
    (face 1 _ _ h₁ ?_) : Edge.CompStruct e ((vertexEdge v).map G) (vertexEdge (φ.app _ v))).toTruncated
  · rw [lift_snd_assoc, Category.id_comp, Equiv.apply_symm_apply]
  · rw [← Category.assoc, SSet.yonedaEquiv_comp]
    rfl
  · refine congrArg SSet.yonedaEquiv ?_
    rw [lift_whiskerRight_assoc, const_comp]

/-- Every edge `c ⟶ G y` is a composite of a universal arrow with the image of an edge. -/
theorem IsUniversalArrow.exists_compStruct (he : IsUniversalArrow G e)
    (f : Edge c (G.app _ y)) :
    ∃ g : Edge d y, Nonempty (Edge.CompStruct e (g.map G) f) := by
  obtain ⟨φ, hφ, hφ'⟩ := he y
  obtain ⟨ψ, -, hψ⟩ := (isHomotopyEquivalence_iff φ).1 hφ'
  obtain ⟨v, rfl⟩ := exists_vertexEdge_eq f
  refine ⟨vertexEdge (ψ.app _ v), (TwoCells.nonempty_compStruct_iff _ _ _).2 ?_⟩
  exact (hφ.homMk_comp _).trans (homMk_vertexEdge_eq hψ v)

/-- Two edges with homotopic composites with a universal arrow are homotopic. -/
theorem IsUniversalArrow.homotopic (he : IsUniversalArrow G e) {g₁ g₂ : Edge d y}
    {f : Edge c (G.app _ y)} (h₁ : Nonempty (Edge.CompStruct e (g₁.map G) f))
    (h₂ : Nonempty (Edge.CompStruct e (g₂.map G) f)) :
    Truncated.HomotopyCategory.homMk g₁.toTruncated =
      Truncated.HomotopyCategory.homMk g₂.toTruncated := by
  obtain ⟨φ, hφ, hφ'⟩ := he y
  obtain ⟨ψ, hψ, -⟩ := (isHomotopyEquivalence_iff φ).1 hφ'
  obtain ⟨v₁, rfl⟩ := exists_vertexEdge_eq g₁
  obtain ⟨v₂, rfl⟩ := exists_vertexEdge_eq g₂
  have h : Truncated.HomotopyCategory.homMk (vertexEdge (φ.app _ v₁)).toTruncated =
      Truncated.HomotopyCategory.homMk (vertexEdge (φ.app _ v₂)).toTruncated := by
    rw [← hφ.homMk_comp, ← hφ.homMk_comp, (TwoCells.nonempty_compStruct_iff _ _ _).1 h₁,
      (TwoCells.nonempty_compStruct_iff _ _ _).1 h₂]
  have k := cls_comp_eq (cls_const_eq h) ψ
  rw [← const_comp, ← const_comp, Category.assoc, Category.assoc, comp_cls_eq hψ,
    comp_cls_eq hψ, Category.comp_id, Category.comp_id] at k
  have := homMk_vertexEdge_eq k (stdSimplex.obj₀Equiv.symm 0)
  simpa using this

section Nerve

variable {E : Type u} [Category.{v} E] {E' : Type u} [Category.{v} E'] (R : E' ⥤ E) {x : E}
  {z : E'}

/-- The edge of a morphism `x ⟶ R z` in a nerve, ending at the image of the vertex `z`. -/
def nerveArrow (η : x ⟶ R.obj z) :
    Edge (nerveEquiv.symm x) ((nerveMap R).app (op ⦋0⦌) (nerveEquiv.symm z)) :=
  Edge.mk (ComposableArrows.mk₁ η) (ComposableArrows.ext₀ rfl) (ComposableArrows.ext₀ rfl)

variable {R} {η : x ⟶ R.obj z}

/-- A triangle on the edge of a morphism and the image of another is a factorisation. -/
theorem nonempty_compStruct_nerveArrow_iff {w : E'} (g : z ⟶ w) (f : x ⟶ R.obj w) :
    Nonempty (Edge.CompStruct (nerveArrow R η) ((nerve.edgeMk g).map (nerveMap R))
      (nerveArrow R f)) ↔ η ≫ R.map g = f := by
  have key : ((nerve.edgeMk g).map (nerveMap R)).edge = (nerve.edgeMk (R.map g)).edge :=
    nerveMap_app_mk₁ R g
  rw [← nerve.nonempty_compStruct_iff]
  exact ⟨fun ⟨s⟩ => ⟨Edge.CompStruct.mk s.simplex s.d₂ (s.d₀.trans key) s.d₁⟩,
    fun ⟨s⟩ => ⟨Edge.CompStruct.mk s.simplex s.d₂ (s.d₀.trans key.symm) s.d₁⟩⟩

/-- In nerves of categories a universal arrow induces bijections of morphism sets. -/
theorem IsUniversalArrow.bijective_nerve
    (he : IsUniversalArrow (nerveMap R) (nerveArrow R η)) (w : E') :
    Function.Bijective fun g : z ⟶ w => η ≫ R.map g := by
  constructor
  · intro g₁ g₂ hg
    have := he.homotopic (y := nerveEquiv.symm w)
      ((nonempty_compStruct_nerveArrow_iff g₁ _).2 hg)
      ((nonempty_compStruct_nerveArrow_iff g₂ _).2 rfl)
    obtain ⟨s⟩ := (TwoCells.nonempty_compStruct_iff (nerve.edgeMk g₁) (Edge.id _)
      (nerve.edgeMk g₂)).2 ((congrArg (fun t => Truncated.HomotopyCategory.homMk
        (nerve.edgeMk g₁).toTruncated ≫ t)
          (Truncated.HomotopyCategory.homMk_id (V := (truncation 2).obj (nerve E'))
            (nerveEquiv.symm w))).trans ((Category.comp_id _).trans this))
    rw [← nerve.edgeMk_id] at s
    simpa using (nerve.nonempty_compStruct_iff _ _ _).1 ⟨s⟩
  · intro f
    obtain ⟨g', hs⟩ := he.exists_compStruct (y := nerveEquiv.symm w) (nerveArrow R f)
    obtain ⟨g, rfl⟩ := nerve.edgeMk_surjective g'
    exact ⟨g, (nonempty_compStruct_nerveArrow_iff g f).1 hs⟩

end Nerve

end InfinityCat
