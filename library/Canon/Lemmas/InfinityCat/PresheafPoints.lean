import Canon.InfinityCat.OppositeEdge
import Canon.Lemmas.InfinityCat.EvalAtEdge
import Canon.Lemmas.InfinityCat.PresheafComponents
import Canon.Lemmas.InfinityCat.RestrictionOfScalars.Opposite
import Canon.Lemmas.InfinityCat.UniversalArrowHomotopyClasses
import Canon.Lemmas.FurtherNotions.AccessibleNerve.Representable
import Canon.Lemmas.SSet.FunctorComplexVertex
import Canon.Lemmas.SSet.JoyalHorn.Dual

/-!
# The points of the values of a presheaf

The points of a represented presheaf are the maps to the representing object; those of a filtered
colimit come from the stages.  So a point of an Ind-object comes from an object in which finitely
many relations of the point hold.

See more: Lurie, *Higher topos theory*, Corollary 5.3.5.4.

## Main results

* `InfinityCat.IsUniversalArrow.comp_opEdge_eq_iff`: composites with maps to a represented presheaf.
* `InfinityCat.exists_point_of_retract`, `InfinityCat.exists_point_of_isColimitCocone`: the points
  of retracts and of filtered colimits of presheaves.
* `InfinityCat.exists_edge_of_forall_comp_eq`: the relations of a point of an Ind-object.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial SSet
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

noncomputable section

namespace InfinityCat

/-- Two edges have the same composite with an edge exactly when the opposite edges have. -/
theorem homMk_opEdge_comp_eq_iff {C : SSet.{u}} [Quasicategory C] {x y z : C _⦋0⦌}
    (φ φ' : SSet.Edge x y) (a : SSet.Edge y z) :
    HomotopyCategory.homMk (opEdge a).toTruncated ≫ HomotopyCategory.homMk (opEdge φ).toTruncated =
        HomotopyCategory.homMk (opEdge a).toTruncated ≫
          HomotopyCategory.homMk (opEdge φ').toTruncated ↔
      HomotopyCategory.homMk φ.toTruncated ≫ HomotopyCategory.homMk a.toTruncated =
        HomotopyCategory.homMk φ'.toTruncated ≫ HomotopyCategory.homMk a.toTruncated := by
  have : Quasicategory C.op := JoyalHorn.quasicategory_op
  obtain ⟨b, hb⟩ := TwoCells.exists_homMk_eq
    (HomotopyCategory.homMk φ'.toTruncated ≫ HomotopyCategory.homMk a.toTruncated)
  have h' := (TwoCells.nonempty_compStruct_iff _ _ _).1
    ((nonempty_compStruct_opEdge_iff φ' a b).2 ((TwoCells.nonempty_compStruct_iff _ _ _).2 hb.symm))
  rw [h', ← hb, ← TwoCells.nonempty_compStruct_iff, ← TwoCells.nonempty_compStruct_iff]
  exact nonempty_compStruct_opEdge_iff φ a b

/-- In a presheaf of spaces with a universal point at `x₀` the restrictions along `φ` and `φ'` of
the point given by a map to `x₀` agree exactly when the composites of the maps do. -/
theorem IsUniversalArrow.comp_opEdge_eq_iff {C : SSet.{u + 1}} [Quasicategory C]
    {G : C.op ⟶ kanComplexNerve.{u}} {x x' x₀ : C _⦋0⦌}
    {η : SSet.Edge kanComplexNerve.point.{u} (G.app _ (opObjEquiv.symm x₀))}
    (hη : IsUniversalArrow G η) (φ φ' : SSet.Edge x' x) (a : SSet.Edge x x₀) :
    (HomotopyCategory.homMk η.toTruncated ≫ HomotopyCategory.homMk ((opEdge a).map G).toTruncated) ≫
          HomotopyCategory.homMk ((opEdge φ).map G).toTruncated =
        (HomotopyCategory.homMk η.toTruncated ≫
            HomotopyCategory.homMk ((opEdge a).map G).toTruncated) ≫
          HomotopyCategory.homMk ((opEdge φ').map G).toTruncated ↔
      HomotopyCategory.homMk φ.toTruncated ≫ HomotopyCategory.homMk a.toTruncated =
        HomotopyCategory.homMk φ'.toTruncated ≫ HomotopyCategory.homMk a.toTruncated := by
  have : Quasicategory C.op := JoyalHorn.quasicategory_op
  have : Quasicategory kanComplexNerve.{u} := quasicategory_infinityCategoryOfSpaces
  let J := mapHomotopyCategory ((truncation 2).map G)
  rw [← homMk_opEdge_comp_eq_iff, ← (hη.bijective_homMk (opObjEquiv.symm x')).1.eq_iff]
  have hJ (ψ : SSet.Edge x' x) := (Category.assoc _ _ _).trans
    (congrArg (HomotopyCategory.homMk η.toTruncated ≫ ·)
      (J.map_comp (HomotopyCategory.homMk (opEdge a).toTruncated)
        (HomotopyCategory.homMk (opEdge ψ).toTruncated)).symm)
  exact iff_of_eq (congrArg₂ (· = ·) (hJ φ) (hJ φ'))

/-- In a presheaf of spaces with a universal point at `x₀` every point comes from a map to `x₀`. -/
theorem IsUniversalArrow.exists_eq_comp_opEdge {C : SSet.{u + 1}} [Quasicategory C]
    {G : C.op ⟶ kanComplexNerve.{u}} {x x₀ : C _⦋0⦌}
    {η : SSet.Edge kanComplexNerve.point.{u} (G.app _ (opObjEquiv.symm x₀))}
    (hη : IsUniversalArrow G η)
    (y : hoObj kanComplexNerve.point.{u} ⟶ hoObj (G.app _ (opObjEquiv.symm x))) :
    ∃ a : SSet.Edge x x₀, y = HomotopyCategory.homMk η.toTruncated ≫
      HomotopyCategory.homMk ((opEdge a).map G).toTruncated := by
  have : Quasicategory C.op := JoyalHorn.quasicategory_op
  have : Quasicategory kanComplexNerve.{u} := quasicategory_infinityCategoryOfSpaces
  obtain ⟨g, rfl⟩ := (hη.bijective_homMk (opObjEquiv.symm x)).2 y
  obtain ⟨b, rfl⟩ := TwoCells.exists_homMk_eq g
  exact ⟨Edge.mk (opObjEquiv b.edge)
    ((δ_opObjEquiv _ 1 b.edge).trans (congrArg opObjEquiv b.tgt_eq))
    ((δ_opObjEquiv _ 0 b.edge).trans (congrArg opObjEquiv b.src_eq)), rfl⟩

/-- A morphism of maps from `K` to `S`, up to homotopy, has values at the vertices of `K`,
functorial in the morphism and compatible with the images of edges. -/
theorem exists_values (K S : SSet.{u}) [Quasicategory S] [Quasicategory ((ihom K).obj S)] :
    ∃ θ : ∀ {F F' : ((ihom K).obj S) _⦋0⦌} (_ : hoObj F ⟶ hoObj F') (x : K _⦋0⦌),
        hoObj ((homOfVertex F).app _ x) ⟶ hoObj ((homOfVertex F').app _ x),
      (∀ F x, θ (𝟙 (hoObj F)) x = 𝟙 _) ∧
      (∀ {F F' F''} (i : hoObj F ⟶ hoObj F') (i' : hoObj F' ⟶ hoObj F'') x,
        θ (i ≫ i') x = θ i x ≫ θ i' x) ∧
      (∀ {F F'} (a : SSet.Edge F F') x, θ (HomotopyCategory.homMk a.toTruncated) x =
        HomotopyCategory.homMk ((a.map (evalAt S x)).ofEq (evalAt_app_eq_homOfVertex_app F x)
          (evalAt_app_eq_homOfVertex_app F' x)).toTruncated) ∧
      ∀ {F F'} (i : hoObj F ⟶ hoObj F') {x y : K _⦋0⦌} (e : SSet.Edge x y),
        HomotopyCategory.homMk (e.map (homOfVertex F)).toTruncated ≫ θ i y =
          θ i x ≫ HomotopyCategory.homMk (e.map (homOfVertex F')).toTruncated := by
  have h (x : K _⦋0⦌) (v : ((ihom K).obj S) _⦋0⦌ → S _⦋0⦌) (hv : ∀ F, (evalAt S x).app _ F = v F) :
      ∃ θ : ∀ {F F' : ((ihom K).obj S) _⦋0⦌} (_ : hoObj F ⟶ hoObj F'), hoObj (v F) ⟶ hoObj (v F'),
        (∀ F, θ (𝟙 (hoObj F)) = 𝟙 _) ∧
        (∀ {F F' F''} (i : hoObj F ⟶ hoObj F') (i' : hoObj F' ⟶ hoObj F''),
          θ (i ≫ i') = θ i ≫ θ i') ∧
        ∀ {F F'} (a : SSet.Edge F F'), θ (HomotopyCategory.homMk a.toTruncated) =
          HomotopyCategory.homMk ((a.map (evalAt S x)).ofEq (hv F) (hv F')).toTruncated := by
    obtain rfl := funext hv
    let J := mapHomotopyCategory ((truncation 2).map (evalAt S x))
    exact ⟨J.map, fun F => J.map_id _, fun i i' => J.map_comp i i', fun a => rfl⟩
  choose θ hid hcomp hedge using fun x => h x _ fun F => evalAt_app_eq_homOfVertex_app F x
  refine ⟨fun i x => θ x i, fun F x => hid x F, fun i i' x => hcomp x i i', fun a x => hedge x a,
    fun {F F'} i {x y} e => ?_⟩
  obtain ⟨a, rfl⟩ := TwoCells.exists_homMk_eq i
  refine (congrArg (_ ≫ ·) (hedge y a)).trans (Eq.trans ?_ (congrArg (· ≫ _) (hedge x a)).symm)
  let C : SSet.QCat.{u} := ⟨(ihom K).obj S, inferInstance⟩
  let D : SSet.QCat.{u} := ⟨S, inferInstance⟩
  exact (HoCat.square_congr (b' := e.map (homOfVertex F'))
    (c' := e.map (homOfVertex F)) (HoCat.component_natural (C := C) (D := D)
    (f := InducedCategory.homMk (evalAt S x)) (g := InducedCategory.homMk (evalAt S y))
    (evalAtEdge S e) (ι₀_evalAtEdge S e) (ι₁_evalAtEdge S e) a) rfl (component_evalAtEdge S e F')
    (component_evalAtEdge S e F) rfl).symm

/-- Each point of a retract gives one of the larger map, and its images under two edges agree if
those of the latter do. -/
theorem exists_point_of_retract {K S : SSet.{u}} [Quasicategory S]
    [Quasicategory ((ihom K).obj S)] {F F' : ((ihom K).obj S) _⦋0⦌}
    (r : Retract (hoObj F') (hoObj F)) {t : S _⦋0⦌} {x : K _⦋0⦌}
    (y : hoObj t ⟶ hoObj ((homOfVertex F').app _ x)) :
    ∃ y₀ : hoObj t ⟶ hoObj ((homOfVertex F).app _ x), ∀ {x' : K _⦋0⦌} (e e' : SSet.Edge x x'),
      y₀ ≫ HomotopyCategory.homMk (e.map (homOfVertex F)).toTruncated =
          y₀ ≫ HomotopyCategory.homMk (e'.map (homOfVertex F)).toTruncated →
        y ≫ HomotopyCategory.homMk (e.map (homOfVertex F')).toTruncated =
          y ≫ HomotopyCategory.homMk (e'.map (homOfVertex F')).toTruncated := by
  obtain ⟨θ, hid, hcomp, -, hnat⟩ := exists_values K S
  refine ⟨y ≫ θ r.i _, fun {x'} e e' h => ?_⟩
  have key (d : SSet.Edge x x') : y ≫ HomotopyCategory.homMk (d.map (homOfVertex F')).toTruncated =
      ((y ≫ θ r.i _) ≫ HomotopyCategory.homMk (d.map (homOfVertex F)).toTruncated) ≫ θ r.r _ :=
    (Category.comp_id _).symm.trans ((congrArg (_ ≫ ·) ((hcomp r.i r.r x').symm.trans
      ((congrArg (θ · _) r.retract).trans (hid _ _))).symm).trans
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ θ r.r _) ((Category.assoc _ _ _).trans
          ((congrArg (y ≫ ·) (hnat r.i d)).trans (Category.assoc _ _ _).symm)))))
  exact (key e).trans ((congrArg (· ≫ θ r.r _) h).trans (key e').symm)

/-- Each point of a small filtered colimit of presheaves comes from one of a stage, and its images
under two edges agree if those at the stage do. -/
theorem exists_point_of_isColimitCocone {A K : SSet.{u + 1}} (hK : ∀ n, Small.{u} (K.obj n))
    (hf : SSet.IsCardinalFiltered.{u} Cardinal.aleph0 K) {p : K ⟶ presheaves.{u} A}
    {c : (coconeSpace p) _⦋0⦌} (hc : SSet.IsColimitCocone c) {b : A.op _⦋0⦌}
    (y : hoObj kanComplexNerve.point.{u} ⟶ hoObj ((presheaves.toHom (coconeApex c)).app _ b)) :
    ∃ (k : K _⦋0⦌) (y₀ : hoObj kanComplexNerve.point.{u} ⟶
        hoObj ((presheaves.toHom (p.app _ k)).app _ b)), ∀ {b' : A.op _⦋0⦌} (e e' : SSet.Edge b b'),
      y₀ ≫ HomotopyCategory.homMk (e.map (presheaves.toHom (p.app _ k))).toTruncated =
          y₀ ≫ HomotopyCategory.homMk (e'.map (presheaves.toHom (p.app _ k))).toTruncated →
        y ≫ HomotopyCategory.homMk (e.map (presheaves.toHom (coconeApex c))).toTruncated =
          y ≫ HomotopyCategory.homMk (e'.map (presheaves.toHom (coconeApex c))).toTruncated := by
  have : Quasicategory kanComplexNerve.{u} := quasicategory_infinityCategoryOfSpaces
  obtain ⟨θ, -, -, hθ, hnat⟩ := exists_values A.op kanComplexNerve.{u}
  obtain ⟨b, rfl⟩ := opObjEquiv.symm.surjective b
  obtain ⟨k, y₀, rfl⟩ := presheaves.exists_comp_coconeLeg_eq hK hf hc (b := b)
    (fun F => evalAt_app_eq_homOfVertex_app F _) y
  refine ⟨k, y₀, fun {b'} e e' h => ?_⟩
  have key (d : SSet.Edge (opObjEquiv.symm b) b') := (Category.assoc _ _ _).trans
    ((congrArg (y₀ ≫ ·) ((congrArg (· ≫ _) (hθ (coconeLeg c k) (opObjEquiv.symm b)).symm).trans
      (hnat _ d).symm)).trans (Category.assoc _ _ _).symm)
  exact (key e).trans ((congrArg (· ≫ θ _ _) h).trans (key e').symm)

/-- **Relations of a point of an Ind-object.**  If the images of a point of an Ind-object under two
edges agree, the point comes from an object where the edges become equal. -/
theorem exists_edge_of_comp_eq {A : SSet.{u + 1}} [Quasicategory A]
    {hκ : (Cardinal.aleph0.{u}).IsRegular} {F : (presheaves.{u} A) _⦋0⦌}
    (hF : F ∈ (indCategory A Cardinal.aleph0 hκ).obj (op ⦋0⦌)) {x x' : A.op _⦋0⦌}
    (e e' : SSet.Edge x x')
    (y : hoObj kanComplexNerve.point.{u} ⟶ hoObj ((presheaves.toHom F).app _ x))
    (h : y ≫ HomotopyCategory.homMk (e.map (presheaves.toHom F)).toTruncated =
      y ≫ HomotopyCategory.homMk (e'.map (presheaves.toHom F)).toTruncated) :
    ∃ (z : A.op _⦋0⦌) (a : SSet.Edge z x)
      (y' : hoObj kanComplexNerve.point.{u} ⟶ hoObj ((presheaves.toHom F).app _ z)),
      y' ≫ HomotopyCategory.homMk (a.map (presheaves.toHom F)).toTruncated = y ∧
        HomotopyCategory.homMk a.toTruncated ≫ HomotopyCategory.homMk e.toTruncated =
          HomotopyCategory.homMk a.toTruncated ≫ HomotopyCategory.homMk e'.toTruncated := by
  have : Quasicategory A.op := JoyalHorn.quasicategory_op
  have : Quasicategory kanComplexNerve.{u} := quasicategory_infinityCategoryOfSpaces
  refine (vertex_mem_fullSubcomplex_iff_pred _ _).1 hF (fun F => ∀
    (y : hoObj kanComplexNerve.point.{u} ⟶ hoObj ((presheaves.toHom F).app _ x))
    (_ : y ≫ HomotopyCategory.homMk (e.map (presheaves.toHom F)).toTruncated =
      y ≫ HomotopyCategory.homMk (e'.map (presheaves.toHom F)).toTruncated),
    ∃ (z : A.op _⦋0⦌) (a : SSet.Edge z x)
      (y' : hoObj kanComplexNerve.point.{u} ⟶ hoObj ((presheaves.toHom F).app _ z)),
      y' ≫ HomotopyCategory.homMk (a.map (presheaves.toHom F)).toTruncated = y ∧
        HomotopyCategory.homMk a.toTruncated ≫ HomotopyCategory.homMk e.toTruncated =
          HomotopyCategory.homMk a.toTruncated ≫ HomotopyCategory.homMk e'.toTruncated) ?_ ?_ y h
  · intro G hG y h
    obtain ⟨z, η, hη⟩ := FurtherNotions.AccessibleNerve.isRepresentable_iff.1 hG
    obtain ⟨g, rfl⟩ := (hη.bijective_homMk x).2 y
    obtain ⟨a, rfl⟩ := TwoCells.exists_homMk_eq g
    let J := mapHomotopyCategory ((truncation 2).map (presheaves.toHom G))
    have hJ (e : SSet.Edge x x') := (Category.assoc _ _ _).trans
      (congrArg (HomotopyCategory.homMk η.toTruncated ≫ ·)
        (J.map_comp (HomotopyCategory.homMk a.toTruncated)
          (HomotopyCategory.homMk e.toTruncated)).symm)
    exact ⟨z, a, HomotopyCategory.homMk η.toTruncated, rfl,
      (hη.bijective_homMk x').1 ((hJ e).symm.trans (h.trans (hJ e')))⟩
  · intro K hK p c hf hc hp y h
    obtain ⟨θ, -, hcomp, hθ, hnat⟩ := exists_values A.op kanComplexNerve.{u}
    obtain ⟨k, α, rfl⟩ := presheaves.exists_comp_coconeLeg_eq hK hf hc (b := x)
      (fun F => evalAt_app_eq_homOfVertex_app F _) y
    have hleg {F F' : (presheaves.{u} A) _⦋0⦌} {w w' : A.op _⦋0⦌} (i : hoObj F ⟶ hoObj F')
        (γ : hoObj kanComplexNerve.point.{u} ⟶ hoObj ((presheaves.toHom F).app _ w))
        (d : SSet.Edge w w') :
        (γ ≫ θ i w) ≫ HomotopyCategory.homMk (d.map (presheaves.toHom F')).toTruncated =
          (γ ≫ HomotopyCategory.homMk (d.map (presheaves.toHom F)).toTruncated) ≫ θ i w' :=
      (Category.assoc _ _ _).trans ((congrArg (γ ≫ ·) (hnat i d).symm).trans
        (Category.assoc _ _ _).symm)
    have hθ' {F F' : (presheaves.{u} A) _⦋0⦌} (i : SSet.Edge F F') {w : A.op _⦋0⦌}
        (γ : hoObj kanComplexNerve.point.{u} ⟶ hoObj ((presheaves.toHom F).app _ w)) :=
      congrArg (γ ≫ ·) (hθ i w)
    obtain ⟨l, d, hd⟩ := presheaves.exists_comp_map_eq hK hf hc (b := x')
      (fun F => evalAt_app_eq_homOfVertex_app F _)
      ((hθ' (coconeLeg c k) _).symm.trans ((hleg _ α e).symm.trans
        ((congrArg (· ≫ _) (hθ' (coconeLeg c k) α)).trans (h.trans
          ((congrArg (· ≫ _) (hθ' (coconeLeg c k) α).symm).trans
            ((hleg _ α e').trans (hθ' (coconeLeg c k) _)))))))
    obtain ⟨z, a, y', hy', ha⟩ := hp l _ ((hleg _ α e).trans ((hθ' (d.map p) _).trans
      (hd.trans ((hθ' (d.map p) _).symm.trans (hleg _ α e').symm))))
    refine ⟨z, a, y' ≫ θ (HomotopyCategory.homMk (coconeLeg c l).toTruncated) z, ?_, ha⟩
    exact (hleg _ y' a).trans ((congrArg (· ≫ _) hy').trans ((Category.assoc _ _ _).trans
      ((congrArg (α ≫ ·) ((hcomp _ _ x).symm.trans
        (congrArg (θ · x) (edgeClass_comp_coconeLeg c d)))).trans (hθ' (coconeLeg c k) α))))

/-- If two edges have the same composite with an edge `a`, the images of a point agree that comes
from one along `a`. -/
theorem comp_opEdge_congr {C : SSet.{u + 1}} [Quasicategory C] {G : C.op ⟶ kanComplexNerve.{u}}
    {x x' z : C _⦋0⦌} {φ φ' : SSet.Edge x' x} {a : SSet.Edge x z}
    (y : hoObj kanComplexNerve.point.{u} ⟶ hoObj (G.app _ (opObjEquiv.symm z)))
    (h : HomotopyCategory.homMk φ.toTruncated ≫ HomotopyCategory.homMk a.toTruncated =
      HomotopyCategory.homMk φ'.toTruncated ≫ HomotopyCategory.homMk a.toTruncated) :
    (y ≫ HomotopyCategory.homMk ((opEdge a).map G).toTruncated) ≫
        HomotopyCategory.homMk ((opEdge φ).map G).toTruncated =
      (y ≫ HomotopyCategory.homMk ((opEdge a).map G).toTruncated) ≫
        HomotopyCategory.homMk ((opEdge φ').map G).toTruncated := by
  let J := mapHomotopyCategory ((truncation 2).map G)
  have hJ (ψ : SSet.Edge x' x) := (Category.assoc _ _ _).trans (congrArg (y ≫ ·)
    (J.map_comp (HomotopyCategory.homMk (opEdge a).toTruncated)
      (HomotopyCategory.homMk (opEdge ψ).toTruncated)).symm)
  exact (hJ φ).trans ((congrArg (fun g => y ≫ J.map g)
    ((homMk_opEdge_comp_eq_iff φ φ' a).2 h)).trans (hJ φ').symm)

/-- The image of a point along a composite is the image of its image. -/
theorem comp_opEdge_comp_opEdge {C : SSet.{u + 1}} [Quasicategory C]
    {G : C.op ⟶ kanComplexNerve.{u}} {x z w : C _⦋0⦌} {a : SSet.Edge x z} {b : SSet.Edge z w}
    {d : SSet.Edge x w} (h : HomotopyCategory.homMk a.toTruncated ≫
      HomotopyCategory.homMk b.toTruncated = HomotopyCategory.homMk d.toTruncated)
    (y : hoObj kanComplexNerve.point.{u} ⟶ hoObj (G.app _ (opObjEquiv.symm w))) :
    (y ≫ HomotopyCategory.homMk ((opEdge b).map G).toTruncated) ≫
        HomotopyCategory.homMk ((opEdge a).map G).toTruncated =
      y ≫ HomotopyCategory.homMk ((opEdge d).map G).toTruncated := by
  have : Quasicategory C.op := JoyalHorn.quasicategory_op
  let J := mapHomotopyCategory ((truncation 2).map G)
  exact (Category.assoc _ _ _).trans (congrArg (y ≫ ·)
    ((J.map_comp (HomotopyCategory.homMk (opEdge b).toTruncated)
      (HomotopyCategory.homMk (opEdge a).toTruncated)).symm.trans (congrArg J.map
        ((TwoCells.nonempty_compStruct_iff _ _ _).1 ((nonempty_compStruct_opEdge_iff a b d).2
          ((TwoCells.nonempty_compStruct_iff _ _ _).2 h))))))

/-- **Relations of a point of an Ind-object**, finitely many at once. -/
theorem exists_edge_of_forall_comp_eq {A : SSet.{u + 1}} [Quasicategory A]
    {hκ : (Cardinal.aleph0.{u}).IsRegular} {F : (presheaves.{u} A) _⦋0⦌}
    (hF : F ∈ (indCategory A Cardinal.aleph0 hκ).obj (op ⦋0⦌)) {ι : Type*} (s : Finset ι)
    {x : A.op _⦋0⦌} {x' : ι → A.op _⦋0⦌} (e e' : ∀ i, SSet.Edge x (x' i))
    (y : hoObj kanComplexNerve.point.{u} ⟶ hoObj ((presheaves.toHom F).app _ x))
    (h : ∀ i ∈ s, y ≫ HomotopyCategory.homMk ((e i).map (presheaves.toHom F)).toTruncated =
      y ≫ HomotopyCategory.homMk ((e' i).map (presheaves.toHom F)).toTruncated) :
    ∃ (z : A.op _⦋0⦌) (a : SSet.Edge z x)
      (y' : hoObj kanComplexNerve.point.{u} ⟶ hoObj ((presheaves.toHom F).app _ z)),
      y' ≫ HomotopyCategory.homMk (a.map (presheaves.toHom F)).toTruncated = y ∧ ∀ i ∈ s,
        HomotopyCategory.homMk a.toTruncated ≫ HomotopyCategory.homMk (e i).toTruncated =
          HomotopyCategory.homMk a.toTruncated ≫ HomotopyCategory.homMk (e' i).toTruncated := by
  have : Quasicategory A.op := JoyalHorn.quasicategory_op
  let J := mapHomotopyCategory ((truncation 2).map (presheaves.toHom F))
  have hJ {z x w : A.op _⦋0⦌} {a : SSet.Edge z x} {e : SSet.Edge x w} {b : SSet.Edge z w}
      (hb : HomotopyCategory.homMk b.toTruncated = HomotopyCategory.homMk a.toTruncated ≫
        HomotopyCategory.homMk e.toTruncated)
      (y : hoObj kanComplexNerve.point.{u} ⟶ hoObj ((presheaves.toHom F).app _ z)) :
      y ≫ HomotopyCategory.homMk (b.map (presheaves.toHom F)).toTruncated =
        (y ≫ HomotopyCategory.homMk (a.map (presheaves.toHom F)).toTruncated) ≫
          HomotopyCategory.homMk (e.map (presheaves.toHom F)).toTruncated :=
    (congrArg (y ≫ ·) ((congrArg J.map hb).trans (J.map_comp _ _))).trans
      (Category.assoc _ _ _).symm
  classical
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨z, a, y', h, -⟩ := exists_edge_of_comp_eq hF (SSet.Edge.id x) (SSet.Edge.id x) y rfl
    exact ⟨z, a, y', h, by simp⟩
  | insert j s hj ih =>
    obtain ⟨z, a, y', rfl, ha⟩ := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    obtain ⟨b, hb⟩ := TwoCells.exists_homMk_eq (E := A.op)
      (HomotopyCategory.homMk a.toTruncated ≫ HomotopyCategory.homMk (e j).toTruncated)
    obtain ⟨b', hb'⟩ := TwoCells.exists_homMk_eq (E := A.op)
      (HomotopyCategory.homMk a.toTruncated ≫ HomotopyCategory.homMk (e' j).toTruncated)
    obtain ⟨w, c, y'', rfl, hc⟩ := exists_edge_of_comp_eq hF b b' y'
      ((hJ hb y').trans ((h j (Finset.mem_insert_self _ _)).trans (hJ hb' y').symm))
    obtain ⟨d, hd⟩ := TwoCells.exists_homMk_eq (E := A.op)
      (HomotopyCategory.homMk c.toTruncated ≫ HomotopyCategory.homMk a.toTruncated)
    refine ⟨w, d, y'', hJ hd y'', fun i hi => ?_⟩
    rw [hd, Category.assoc, Category.assoc]
    obtain rfl | hi := Finset.mem_insert.1 hi
    · rwa [← hb, ← hb']
    · rw [ha i hi]

end InfinityCat
