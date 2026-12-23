import Canon.AlgebraicTopology.Quasicategory.IndCompletion
import Canon.AlgebraicTopology.Quasicategory.Stable
import Canon.Lemmas.InfinityCat.CompactObjects.Components
import Canon.Lemmas.InfinityCat.CompactObjects.EdgeCocone
import Canon.Lemmas.InfinityCat.CompactObjects.LaterStage
import Canon.Lemmas.InfinityCat.FunctorSmallColimits
import Canon.Lemmas.InfinityCat.OppositeClasses
import Canon.Lemmas.InfinityCat.UniversalArrowHomotopyClasses
import Canon.Lemmas.FurtherNotions.AccessibleNerve.Representable
import Canon.Lemmas.FurtherNotions.PointCompact.Point
import Canon.Lemmas.SatakeTheory.IndCompletion.SpacesColimits

/-!
# The components of the values of presheaves

The presheaf that an object `a` represents has at most one component at `b` when there is at most
one map from `b` to `a`.  Having at most one component somewhere along a sequence of objects passes
to colimits over shapes that are filtered for an uncountable cardinal, but not to all filtered
colimits.

## Main definitions and results

* `SSet.presheaves.components F b`: the components of the value at `b`.
* `SSet.presheaves.exists_subsingleton_components`: representable presheaves.
* `SSet.presheaves.exists_comp_coconeLeg_eq`, `SSet.presheaves.exists_comp_map_eq`: the points of
  filtered colimits.
* `SSet.presheaves.exists_subsingleton_components_coconeApex`: colimits.
-/

universe v

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat

noncomputable section

namespace SSet.presheaves

variable {A : SSet.{v + 1}}

/-- The components of the value of a presheaf at an object: the arrows to it from the point, up to
homotopy. -/
abbrev components (F : (presheaves.{v} A) _⦋0⦌) (b : A _⦋0⦌) : Type (v + 1) :=
  hoObj kanComplexNerve.point.{v} ⟶
    hoObj ((evalAt kanComplexNerve.{v} (opObjEquiv.symm b : A.op _⦋0⦌)).app _ F)

/-- The value of a presheaf represented by `a` has at most one component at `b`, if there is at most
one map from `b` to `a`. -/
theorem exists_subsingleton_components [Quasicategory A] {F : (presheaves.{v} A) _⦋0⦌}
    (hF : IsRepresentable F) :
    ∃ a : A _⦋0⦌, ∀ b : A _⦋0⦌,
      Subsingleton (hoObj b ⟶ hoObj a) → Subsingleton (components F b) := by
  have : Quasicategory A.op := JoyalHorn.quasicategory_op
  have : Quasicategory kanComplexNerve.{v} := quasicategory_infinityCategoryOfSpaces
  obtain ⟨a, e, he⟩ := FurtherNotions.AccessibleNerve.isRepresentable_iff.1 hF
  refine ⟨opObjEquiv a, fun b h => ?_⟩
  have hb : (evalAt _ (opObjEquiv.symm b : A.op _⦋0⦌)).app _ F =
      (toHom F).app _ (opObjEquiv.symm b) := (homOfVertex_app_app (𝟙 _) F _).symm
  rw [components, hb]
  exact @Function.Surjective.subsingleton _ _ _ (subsingleton_hom_op_iff.2 h)
    (he.bijective_homMk _).2

/-- The values of a small colimit of presheaves at an object are a colimit of spaces. -/
theorem exists_isColimitCocone_evalAt {K : SSet.{v + 1}} (hK : ∀ n, Small.{v} (K.obj n))
    {p : K ⟶ presheaves.{v} A} {c : (coconeSpace p) _⦋0⦌} (hc : SSet.IsColimitCocone c)
    (b : A.op _⦋0⦌) :
    ∃ (c' : (coconeSpace (p ≫ evalAt kanComplexNerve.{v} b)) _⦋0⦌)
      (h : coconeApex c' = (evalAt _ b).app _ (coconeApex c)), SSet.IsColimitCocone c' ∧
        ∀ k, (coconeLeg c k).map (evalAt _ b) = (coconeLeg c' k).ofEq rfl h := by
  refine ⟨(coconeSpaceMap (evalAt _ b) p).app _ c, coconeApex_coconeSpaceMap _ p c,
    IsColimitCocone.sset ?_, fun k => Edge.ext ?_⟩
  · rw [coconeCylinder_coconeSpaceMap, coconeApex_coconeSpaceMap]
    exact (isColimitCocone_of_sset hc).evalAt (fun k => by
      obtain ⟨d, y, hd, hy⟩ := SatakeTheory.IndCompletion.hasColimitsOfShape_spaces hK
        (ι₀ ≫ coconeCylinder c ≫ evalAt _ k)
      exact ⟨d, y, hd, hy⟩) _
  · refine Eq.trans ?_ (coconeLeg_edge_eq_component _ k).symm
    rw [coconeCylinder_coconeSpaceMap]
    exact congrArg ((evalAt kanComplexNerve.{v} b).app _) (coconeLeg_edge_eq_component c k)

section Points

variable {K : SSet.{v + 1}} (hK : ∀ n, Small.{v} (K.obj n))
  (hf : IsCardinalFiltered.{v} Cardinal.aleph0 K) {p : K ⟶ presheaves.{v} A}
  {c : (coconeSpace p) _⦋0⦌} (hc : SSet.IsColimitCocone c) {b : A.op _⦋0⦌}
  {v : (presheaves.{v} A) _⦋0⦌ → kanComplexNerve.{v} _⦋0⦌} (hv : ∀ F, (evalAt _ b).app _ F = v F)
include hK hf hc

/-- **Points of filtered colimits.**  The point is compact, so a class of points of the value `v F`
at `b` of a small filtered colimit `F` of presheaves comes from a stage. -/
theorem exists_comp_coconeLeg_eq (y : hoObj kanComplexNerve.point.{v} ⟶ hoObj (v (coconeApex c))) :
    ∃ (k : K _⦋0⦌) (α : hoObj kanComplexNerve.point.{v} ⟶ hoObj (v (p.app _ k))),
      α ≫ edgeClass (((coconeLeg c k).map (evalAt _ b)).ofEq (hv _) (hv _)) = y := by
  have : Quasicategory kanComplexNerve.{v} := quasicategory_infinityCategoryOfSpaces
  obtain ⟨k₀⟩ := hf.nonempty_vertex le_rfl
  obtain rfl := funext hv
  obtain ⟨c', h, hc', hl⟩ := exists_isColimitCocone_evalAt hK hc b
  have key (a : kanComplexNerve.{v} _⦋0⦌) (h : coconeApex c' = a)
      (y : hoObj kanComplexNerve.point.{v} ⟶ hoObj a) :
      ∃ (k : K _⦋0⦌) (α : hoObj kanComplexNerve.point.{v} ⟶ hoObj ((p ≫ evalAt _ b).app _ k)),
        α ≫ edgeClass ((coconeLeg c' k).ofEq rfl h) = y := by
    subst h
    exact FurtherNotions.isCardinalCompact_point.exists_coconeLeg_factor hf hc' k₀ y
  simp only [hl]
  exact key _ h y

/-- Two classes of points of a stage that agree in the colimit agree at a later stage. -/
theorem exists_comp_map_eq {k : K _⦋0⦌}
    {α β : hoObj kanComplexNerve.point.{v} ⟶ hoObj (v (p.app _ k))}
    (h : α ≫ edgeClass (((coconeLeg c k).map (evalAt _ b)).ofEq (hv _) (hv _)) =
      β ≫ edgeClass (((coconeLeg c k).map (evalAt _ b)).ofEq (hv _) (hv _))) :
    ∃ (l : K _⦋0⦌) (e : Edge k l),
      α ≫ edgeClass (((e.map p).map (evalAt _ b)).ofEq (hv _) (hv _)) =
        β ≫ edgeClass (((e.map p).map (evalAt _ b)).ofEq (hv _) (hv _)) := by
  have : Quasicategory kanComplexNerve.{v} := quasicategory_infinityCategoryOfSpaces
  obtain rfl := funext hv
  obtain ⟨c', h', hc', hl⟩ := exists_isColimitCocone_evalAt hK hc b
  rw [hl] at h
  have key (a : kanComplexNerve.{v} _⦋0⦌) (h' : coconeApex c' = a)
      (h : α ≫ edgeClass ((coconeLeg c' k).ofEq rfl h') =
        β ≫ edgeClass ((coconeLeg c' k).ofEq rfl h')) :
      ∃ (l : K _⦋0⦌) (e : Edge k l), α ≫ edgeClass (e.map (p ≫ evalAt _ b)) =
        β ≫ edgeClass (e.map (p ≫ evalAt _ b)) := by
    subst h'
    exact FurtherNotions.isCardinalCompact_point.exists_comp_map_eq hf hc' h
  exact key _ h' h

end Points

/-- For a colimit over a shape that is filtered for an uncountable cardinal: if each presheaf of the
diagram has at most one component at some member of a sequence of objects, so has the colimit. -/
theorem exists_subsingleton_components_coconeApex {κ : Cardinal.{v}} (hκ : κ.IsRegular)
    (hκ' : Cardinal.aleph0 < κ) {K : SSet.{v + 1}} (hK : ∀ n, Small.{v} (K.obj n))
    (hf : IsCardinalFiltered κ K) {p : K ⟶ presheaves.{v} A} {c : (coconeSpace p) _⦋0⦌}
    (hc : SSet.IsColimitCocone c) {b : ℕ → A _⦋0⦌}
    (hp : ∀ k, ∃ n, Subsingleton (components (p.app _ k) (b n))) :
    ∃ n, Subsingleton (components (coconeApex c) (b n)) := by
  have : Quasicategory kanComplexNerve.{v} := quasicategory_infinityCategoryOfSpaces
  by_contra hne
  push Not at hne
  have hf₀ : IsCardinalFiltered.{v} Cardinal.aleph0 K :=
    ⟨hf.1, fun B q h => hf.2 B q (h.trans_le (Cardinal.lift_le.2 hκ'.le))⟩
  let ev (n : ℕ) := evalAt kanComplexNerve.{v} (opObjEquiv.symm (b n) : A.op _⦋0⦌)
  have fac : ∀ (n : ℕ) (γ : components (coconeApex c) (b n)), ∃ k : K _⦋0⦌, ∀ z, Edge k z →
      ∃ α : components (p.app _ z) (b n), α ≫ edgeClass ((coconeLeg c z).map (ev n)) = γ :=
    fun n γ => by
      obtain ⟨k, α, hα⟩ := exists_comp_coconeLeg_eq hK hf₀ hc (fun _ => rfl) γ
      let J := Truncated.mapHomotopyCategory ((truncation 2).map (ev n))
      exact ⟨k, fun z e => ⟨α ≫ J.map (edgeClass (e.map p)), (Category.assoc _ _ _).trans
        ((congrArg (α ≫ ·) ((J.map_comp _ _).symm.trans
          (congrArg J.map (edgeClass_comp_coconeLeg c e)))).trans hα)⟩⟩
  choose x y hxy using fun n => (hne n).exists_pair_ne
  choose k hk using fun n => fac n (x n)
  choose l hl using fun n => fac n (y n)
  have hcard : HasCardinalLT (ℕ ⊕ ℕ) κ := by
    rw [HasCardinalLT, Cardinal.mk_eq_aleph0, Cardinal.lift_aleph0]
    exact Cardinal.aleph0_lt_lift.2 hκ'
  obtain ⟨z, leg, -⟩ := hf.exists_cocone_edges hκ hcard
    (hasCardinalLT_of_finite PEmpty κ hκ.aleph0_le)
    (Sum.elim k l) PEmpty.elim PEmpty.elim fun i => i.elim
  obtain ⟨n, hn⟩ := hp z
  obtain ⟨α, hα⟩ := hk n z (leg (Sum.inl n))
  obtain ⟨β, hβ⟩ := hl n z (leg (Sum.inr n))
  exact hxy n (hα.symm.trans ((congrArg (· ≫ _) (hn.elim α β)).trans hβ))

end SSet.presheaves
