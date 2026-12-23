import Canon.Lemmas.FurtherProofs.MultifusionClassification.Gray.Pairing
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Sections.Adjoints
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Sections.Evaluation

/-!
# Duals of coherent sections

Over a diagram of linear Gray categories whose 1-morphisms have adjoints, a coherent section has a
dual if its values have duals: the evaluations determine the comparisons of the duals, as
composition with an evaluation is an equivalence of categories.

## Main results

* `GrayDiagram.hasDuals`: coherent sections have duals.
-/

universe w u

open CategoryTheory Bicategory HigherFusion

namespace FurtherProofs.CoherentSections

open Cells TwoDiagram
open ArrowClasses (IsDual cls)
open GrayCategories (GrayBox arr arr_comp cell_eq_iff)

variable {k : Type w} [Field k] {P : Type u} [SmallCategory P] {ι : Type}

/-- The class of a product of 1-morphisms. -/
theorem cls_box (G : GrayBox.{w, u} k ι) {i j l : ι} {x x' : G.hom i j} {y y' : G.hom j l}
    (f : x ⟶ x') (g : y ⟶ y') : cls (G.box f g) =
      ArrowClasses.tensorRight G.toGrayCat y (cls f) *
        ArrowClasses.tensorLeft G.toGrayCat x' (cls g) := by
  have h := GrayCategories.dom_eq (G.comp_id_left f (𝟙 y) g)
  rw [Bicategory.Strict.id_comp] at h
  rw [← h, ArrowClasses.cls_comp]
  rfl

namespace GrayDiagram

variable {D : GrayDiagram.{w, u} k P ι} {i j : ι}

/-- The image of an evaluation. -/
def actEv {p q : P} (u : p ⟶ q) {x : (D.box p).hom i j} {y : (D.box p).hom j i}
    (ev : (D.box p).tensor y x ⟶ (D.box p).unit j) :
    (D.box q).tensor ((D.hom j i).onObj u y) ((D.hom i j).onObj u x) ⟶ (D.box q).unit j :=
  eqToHom ((D.map u).obj_tensor y x).symm ≫ (D.hom j j).act u ev ≫ eqToHom ((D.map u).obj_unit j)

/-- The comparisons of the duals of the values of a coherent section. -/
theorem exists_dualMap (x : (D.hom i j).Section) {y : ∀ p, (D.box p).hom j i}
    (ev : ∀ p, (D.box p).tensor (y p) (x.obj p) ⟶ (D.box p).unit j)
    (coev : ∀ p, (D.box p).unit i ⟶ (D.box p).tensor (x.obj p) (y p))
    (h : ∀ p, IsDual (D := (D.box p).toGrayCat) (ev p) (coev p)) {p q : P} (u : p ⟶ q) :
    ∃ n : (D.hom j i).onObj u (y p) ⟶ y q, Bicategory.IsEquivalence n ∧
      Nonempty ((D.hom j j).act u (ev p) ≫ (D.unit j).map u ≅
        (eqToHom ((D.map u).obj_tensor _ _) ≫ (D.box q).box n (x.map u)) ≫ ev q) := by
  have h₁ := isEquivalence_boxPairing (D.box q) (h q) (x.isEquivalence u)
    ((D.hom j i).onObj u (y p))
  obtain ⟨n, ⟨e⟩⟩ := CategoryTheory.Functor.EssSurj.mem_essImage
    (F := boxPairing (D.box q) (ev q) (x.map u) ((D.hom j i).onObj u (y p))) (actEv u (ev p))
  refine ⟨n, ?_, ⟨?_⟩⟩
  · refine (h q).isEquivalence ((h p).map (D.map u).toFunctor) (x.isEquivalence u) (n := n) ?_
    have h₂ := ArrowClasses.cls_eq_iff.2 ⟨e⟩
    rw [boxPairing, ArrowClasses.cls_comp, cls_box] at h₂
    exact h₂
  · exact castIso (by rw [arr_comp_eqToHom, actEv, arr_eqToHom_comp, arr_comp_eqToHom])
      (by rw [arr_comp, arr_eqToHom_comp, ← arr_comp]; rfl) e.symm

/-- The comparisons of the duals of the values of a coherent section compose. -/
theorem exists_dualComp (x : (D.hom i j).Section) {y : ∀ p, (D.box p).hom j i}
    (ev : ∀ p, (D.box p).tensor (y p) (x.obj p) ⟶ (D.box p).unit j)
    (coev : ∀ p, (D.box p).unit i ⟶ (D.box p).tensor (x.obj p) (y p))
    (h : ∀ p, IsDual (D := (D.box p).toGrayCat) (ev p) (coev p))
    {n : ∀ {p q : P} (u : p ⟶ q), (D.hom j i).onObj u (y p) ⟶ y q}
    (θ : ∀ {p q : P} (u : p ⟶ q), (D.hom j j).act u (ev p) ≫ (D.unit j).map u ≅
      (eqToHom ((D.map u).obj_tensor _ _) ≫ (D.box q).box (n u) (x.map u)) ≫ ev q)
    {p q r : P} (u : p ⟶ q) (v : q ⟶ r) :
    ∃ ξ : (D.hom j i).act v (n u) ≫ n v ≅
        eqToHom ((D.hom j i).onObj_comp u v (y p)).symm ≫ n (u ≫ v),
      left ((D.hom j j).act v ((D.hom j j).act u (ev p))) (cell ((D.unit j).comp u v).hom) *
          cell (θ (u ≫ v)).hom =
        right ((D.unit j).map v) (cell ((D.hom j j).act₂ v (θ u).hom)) *
          left ((D.hom j j).act v (eqToHom ((D.map u).obj_tensor _ _) ≫
            (D.box q).box (n u) (x.map u))) (cell (θ v).hom) *
              right (ev r) (boxTriangle (D.box r) ξ.hom (x.comp u v).hom) := by
  obtain ⟨K, hK⟩ := exists_prism (D.hom j j) ((D.unit j).comp u v) (θ u) (θ v) (θ (u ≫ v))
  have hf : Bicategory.IsEquivalence ((D.hom i j).act v (x.map u) ≫ x.map v) :=
    (isEquivalence_map ((D.hom i j).fn v) (x.isEquivalence u)).comp (x.isEquivalence v)
  have := isEquivalence_boxPairing (D.box r) (h r) hf ((D.hom j i).onObj v
    ((D.hom j i).onObj u (y p)))
  let K' : (D.box r).box ((D.hom j i).act v (n u) ≫ n v)
        ((D.hom i j).act v (x.map u) ≫ x.map v) ≫ ev r ≅
      (D.box r).box (eqToHom ((D.hom j i).onObj_comp u v (y p)).symm ≫ n (u ≫ v))
        ((D.hom i j).act v (x.map u) ≫ x.map v) ≫ ev r :=
    whiskerRightIso ((D.box r).comp _ _ _ _).symm (ev r) ≪≫
      castIso (g' := (eqToHom ((D.hom j j).onObj_comp u v _).symm ≫
          eqToHom ((D.map (u ≫ v)).obj_tensor _ _) ≫
            (D.box r).box (n (u ≫ v)) (x.map (u ≫ v))) ≫ ev r)
        (by rw [arr_comp, arr_comp, arr_comp, arr_comp, arr_eqToHom_comp, ← arr_act_box,
              arr_act_congr _ v (arr_eqToHom_comp _ _)])
        (by rw [arr_comp, arr_comp, arr_eqToHom_comp, arr_eqToHom_comp,
              arr_box_congr _ (arr_eqToHom_comp _ _) (arr_eqToHom_comp _ _)]) K ≪≫
        whiskerRightIso ((D.box r).mapIso (Iso.refl _) (x.comp u v).symm) (ev r)
  have hK' : cell K'.hom = right (ev r) (boxInv (D.box r) ((D.hom j i).act v (n u))
      ((D.hom i j).act v (x.map u)) (n v) (x.map v)) * (cell K.hom * right (ev r)
        (boxLeft (D.box r) (eqToHom ((D.hom j i).onObj_comp u v (y p)).symm ≫ n (u ≫ v))
          (cell (x.comp u v).inv))) := by
    rw [Iso.trans_hom, Iso.trans_hom, cell_comp, cell_comp, cell_castIso, boxInv, boxLeft_cell,
      right_cell, right_cell]
    rfl
  let ξ := (boxPairing (D.box r) (ev r) _ _).preimageIso K'
  have hξ : right (ev r) (boxRight (D.box r) ((D.hom i j).act v (x.map u) ≫ x.map v)
      (cell ξ.hom)) = cell K'.hom := by
    rw [boxRight_cell, right_cell]
    exact congrArg cell ((boxPairing (D.box r) (ev r) _ _).map_preimage K'.hom)
  refine ⟨ξ, hK.trans (congrArg _ ?_)⟩
  rw [boxTriangle, cell_map, map_mul, map_mul, hξ, hK', mul_assoc, mul_assoc, ← map_mul,
    ← map_mul, cell_inv_hom, map_one, map_one, mul_one, ← mul_assoc, ← map_mul, boxComp_boxInv,
    map_one, one_mul]

private theorem map_eq_map_of_isUnit {M N : Type*} [Monoid M] [Monoid N] (f : M →* N)
    {a b b' c : M} (ha : IsUnit a) (hc : IsUnit c) (h : f (a * (b * c)) = f (a * (b' * c))) :
    f b = f b' := by
  simp only [map_mul] at h
  exact (hc.map f).mul_right_cancel ((ha.map f).mul_left_cancel h)

theorem isUnit_tripleComp {l : ι} (x : PreSection (D.hom i j)) (y : PreSection (D.hom j l))
    {p q r s : P} (u : p ⟶ q) (v : q ⟶ r) (w : r ⟶ s) : IsUnit (tripleComp x y u v w) :=
  ((isUnit_cell ((D.box s).comp _ _ _ _)).map _).mul (isUnit_cell ((D.box s).comp _ _ _ _))

/-- Comparisons are coherent if their products with a coherent section are so after composition with
evaluations. -/
theorem isCoherent_of_evaluation (x : (D.hom i j).Section) (y : PreSection (D.hom j i))
    (e : (preTensor y (.ofSection x)).Hom (D.unit j))
    (coev : ∀ p, (D.box p).unit i ⟶ (D.box p).tensor (x.obj p) (y.obj p))
    (h : ∀ p, IsDual (D := (D.box p).toGrayCat) (e.app p) (coev p)) : y.IsCoherent := by
  intro p q r s u v w
  have h₁ := e.right_coherence u v w
  have h₂ : IsUnit (right (x.map w) (cell ((D.hom i j).act₂ w (x.comp u v).hom)) *
      cell (x.comp (u ≫ v) w).hom) :=
    ((isUnit_cell ((D.hom i j).act₂Iso w (x.comp u v))).map _).mul (isUnit_cell _)
  rw [preTensor_left, preTensor_right, ← x.assoc u v w] at h₁
  replace h₁ := map_eq_map_of_isUnit _ (isUnit_tripleComp _ _ u v w) (h₂.map _) h₁
  have hf : Bicategory.IsEquivalence ((D.hom i j).act w ((D.hom i j).act v (x.map u)) ≫
      (D.hom i j).act w (x.map v) ≫ x.map w) :=
    (isEquivalence_map ((D.hom i j).fn w) (isEquivalence_map ((D.hom i j).fn v)
      (x.isEquivalence u))).comp ((isEquivalence_map ((D.hom i j).fn w) (x.isEquivalence v)).comp
        (x.isEquivalence w))
  have := isEquivalence_boxPairing (D.box s) (h s) hf ((D.hom j i).onObj w ((D.hom j i).onObj v
    ((D.hom j i).onObj u (y.obj p))))
  obtain ⟨α, hα⟩ := (y.isCell_left u v w).exists_hom
  obtain ⟨β, hβ⟩ := (y.isCell_right u v w).exists_hom
  rw [← hα, ← hβ] at h₁ ⊢
  rw [boxRight_cell, boxRight_cell, right_cell, right_cell] at h₁
  exact congrArg cell ((boxPairing (D.box s) (e.app s) _ _).map_injective (cell_injective h₁))

/-- The duals of the values of a coherent section form a coherent section, and the evaluations a
1-morphism. -/
theorem exists_evaluation (x : (D.hom i j).Section)
    (h : ∀ p, ∃ y, (D.box p).toGrayCat.IsDualPair (x.obj p) y) :
    ∃ (y : (D.hom j i).Section) (e : tensor y x ⟶ D.unit j), ∀ p,
      ∃ c, IsDual (D := (D.box p).toGrayCat) (e.app p) c := by
  choose y hy using h
  choose ev coev h using fun p => ArrowClasses.isDualPair_iff.1 (hy p)
  choose n hn θ using fun {p q : P} (u : p ⟶ q) => exists_dualMap x ev coev h u
  replace θ {p q : P} (u : p ⟶ q) := (θ u).some
  choose ξ hξ using fun {p q r : P} (u : p ⟶ q) (v : q ⟶ r) =>
    exists_dualComp x ev coev h (n := n) θ u v
  let y₀ : PreSection (D.hom j i) := { obj := y, map := n, comp := ξ }
  let e₀ : (preTensor y₀ (.ofSection x)).Hom (D.unit j) :=
    { app := ev
      naturality := θ
      comp := fun u v => (hξ u v).trans (congrArg (fun t => _ * right _ t)
        (cell_preTensor_comp y₀ (.ofSection x) u v).symm) }
  let z := y₀.toSection (isCoherent_of_evaluation x y₀ e₀ coev h) hn
  let e : tensor z x ⟶ D.unit j :=
    { app := ev
      naturality := θ
      comp := e₀.comp }
  exact ⟨z, e, fun p => ⟨coev p, h p⟩⟩

/-- **Coherent sections have duals** if their values have duals and the 1-morphisms between the
values have adjoints. -/
theorem hasDuals [Finite (ConnectedComponents P)] (D : GrayDiagram.{w, u} k P ι)
    (h : ∀ p, (D.box p).toGrayCat.HasDuals)
    (hadj : ∀ (p : P) {i j : ι} {a b : (D.box p).hom i j} (f : a ⟶ b), Bicategory.HasAdjoints f) :
    D.sections.toGrayCat.HasDuals := by
  intro i j x
  have hS {i j : ι} {a b : (D.hom i j).Section} (f : a ⟶ b) : Bicategory.HasAdjoints f :=
    Section.hasAdjoints _ f fun p => hadj p _
  obtain ⟨y, e, he⟩ := exists_evaluation (D := D) x fun p => (h p _).1
  obtain ⟨x', e', he'⟩ := exists_evaluation y fun p => (h p _).1
  obtain ⟨c, ⟨adj⟩⟩ := (hS e').2
  obtain ⟨coev, h'⟩ := ArrowClasses.exists_isDual_of_values (D := D.sections.toGrayCat)
    (x := x) (x' := x') (y := y)
    (fun p => (D.evaluation p).toFunctor) (fun f hf => Section.isEquivalence_of_app f hf) hadj
    (e := e) (e' := e') (c := c) adj
    (fun p => (he p).imp fun _ h => h.congr (ArrowClasses.cls_mapEv (D.evaluation p).toFunctor _))
    (fun p => (he' p).imp fun _ h => h.congr (ArrowClasses.cls_mapEv (D.evaluation p).toFunctor _))
  obtain ⟨e₁, ⟨a₁⟩⟩ := (hS e).1
  obtain ⟨c₁, ⟨a₂⟩⟩ := (hS coev).1
  exact ⟨⟨y, ArrowClasses.isDualPair_iff.2 ⟨e, coev, h'⟩⟩,
    ⟨y, ArrowClasses.isDualPair_iff.2 ⟨c₁, e₁, (ArrowClasses.isDual_reverse_iff a₁ a₂).1 h'⟩⟩⟩

end GrayDiagram

end FurtherProofs.CoherentSections
