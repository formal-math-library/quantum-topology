import Canon.Bridge.Proofs.DerivedGeometry.AnimatedEquivalence
import Canon.Bridge.Proofs.DerivedGeometry.Laft.TruncatedColimit
import Canon.Lemmas.LanglandsSpectral.LS.Laft.SphereClassEdges

/-!
# Recognition of filtered colimits of animated algebras

Over a `ℚ`-algebra an edge of animated algebras is invertible when it is bijective on the classes of
maps from all spheres to the spaces at one variable.  These classes commute with filtered colimits,
so a cocone on a filtered diagram of animated algebras is a colimit as soon as every class at its
end comes from a stage, and two classes of a stage that agree at the end agree at a later stage.

## Main definitions and results

* `FurtherNotions.LocallyFiniteType.isInvertibleEdge_of_bijective_classes`: invertible edges.
* `FurtherNotions.LocallyFiniteType.Classes`, `FurtherNotions.LocallyFiniteType.classesAlong`: the classes
  of maps from a sphere to an animated algebra, and the maps along edges.
* `FurtherNotions.LocallyFiniteType.isColimitCocone_of_classes`: the recognition.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet
open InfinityCat DerivedGeometry DerivedGeometry.animatedAlgebras
open InfinityCat.MapEdge (cls component)

noncomputable section

namespace FurtherNotions.LocallyFiniteType

variable {k : Type u} [CommRing k]

/-- Maps that agree along equalities of their sources and targets are bijective together. -/
theorem bijective_iff_of_heq {A B A' B' : Type u} (hA : A = A') (hB : B = B') {f : A → B}
    {f' : A' → B'} (h : ∀ a a', a ≍ a' → f a ≍ f' a') :
    Function.Bijective f ↔ Function.Bijective f' := by
  subst hA hB
  obtain rfl : f = f' := funext fun a => eq_of_heq (h a a HEq.rfl)
  rfl

/-- **An edge of animated algebras is invertible when it is bijective on the classes of maps from
all spheres** to the spaces at one variable. -/
theorem isInvertibleEdge_of_bijective_classes [Algebra ℚ k] {a b : (animatedAlgebras k) _⦋0⦌}
    (e : SSet.Edge a b) (h : ∀ n, Function.Bijective
      (nerve.homEquiv ((e.map (lineSpace k)).map (classesMap (sphere.{u} n))))) :
    IsInvertibleEdge e := by
  refine LanglandsSpectral.isInvertibleEdge_of_classesIso (isEquivalence_toAnimated k) e
    fun n => (ConcreteCategory.isIso_iff_bijective _).2 ?_
  exact (bijective_iff_of_heq (sphereClasses_vertex_eq n e.edge (0 : Fin 2) (map_const_src e))
    (sphereClasses_vertex_eq n e.edge (1 : Fin 2) (map_const_tgt e))
    (sphereClasses_map_heq n e)).2 (h n)

/-- A composite of edges depends on the underlying simplices alone. -/
theorem homMk_comp_eq_of_edge_eq' {C : SSet.{u}} {x y z x₁ y₁ z₁ : C _⦋0⦌} {a : SSet.Edge x y}
    {b : SSet.Edge y z} {c : SSet.Edge x z} {a₁ : SSet.Edge x₁ y₁} {b₁ : SSet.Edge y₁ z₁}
    {c₁ : SSet.Edge x₁ z₁} (h : homotopyHom a ≫ homotopyHom b = homotopyHom c)
    (ha : a₁.edge = a.edge) (hb : b₁.edge = b.edge) (hc : c₁.edge = c.edge) :
    homotopyHom a₁ ≫ homotopyHom b₁ = homotopyHom c₁ := by
  obtain rfl : x₁ = x := a₁.src_eq.symm.trans ((congrArg _ ha).trans a.src_eq)
  obtain rfl : y₁ = y := a₁.tgt_eq.symm.trans ((congrArg _ ha).trans a.tgt_eq)
  obtain rfl : z₁ = z := b₁.tgt_eq.symm.trans ((congrArg _ hb).trans b.tgt_eq)
  rw [SSet.Edge.ext ha, SSet.Edge.ext hb, SSet.Edge.ext hc]
  exact h

variable {J : Type u} [SmallCategory J]

/-- The leg of a cocone on a given diagram. -/
def leg {X : SSet.{u + 1}} {p : nerve (AsSmall.{u + 1} J) ⟶ X}
    {h : nerve (AsSmall.{u + 1} J) ⊗ Δ[1] ⟶ X} {x : X _⦋0⦌} (h₀ : ι₀ ≫ h = p)
    (h₁ : ι₁ ≫ h = SSet.const x) (a : AsSmall.{u + 1} J) :
    SSet.Edge (p.app _ (nerveEquiv.symm a)) x :=
  (component h h₀ h₁ (nerveEquiv.symm a)).ofEq rfl (SSet.const_app_vertex _ _)

/-- The values of an animated algebra on spheres. -/
abbrev Classes (n : ℕ) (x : (animatedAlgebras k) _⦋0⦌) : Type u :=
  nerveEquiv ((classesMap (sphere.{u} n)).app _ ((lineSpace k).app _ x))

/-- The map on classes along an edge. -/
abbrev classesAlong (n : ℕ) {x y : (animatedAlgebras k) _⦋0⦌} (e : SSet.Edge x y) :
    Classes n x → Classes n y :=
  nerve.homEquiv ((e.map (lineSpace k)).map (classesMap (sphere.{u} n)))

/-- Classes along composites. -/
theorem classesAlong_comp (n : ℕ) {x y z : (animatedAlgebras k) _⦋0⦌} {a : SSet.Edge x y}
    {b : SSet.Edge y z} {e : SSet.Edge x z} (h : homotopyHom a ≫ homotopyHom b = homotopyHom e)
    (c : Classes n x) : classesAlong n b (classesAlong n a c) = classesAlong n e c := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨s⟩ := (TwoCells.nonempty_compStruct_iff a b e).2 h
  exact (ConcreteCategory.congr_hom
    (nerve.homEquiv_comp ((s.map (lineSpace k)).map (classesMap (sphere.{u} n)))) c :)

variable [IsFiltered J] {p : nerve (AsSmall.{u + 1} J) ⟶ animatedAlgebras k}
  {h : nerve (AsSmall.{u + 1} J) ⊗ Δ[1] ⟶ animatedAlgebras k} {x : (animatedAlgebras k) _⦋0⦌}

/-- Classes of a filtered colimit come from a stage. -/
theorem exists_classesAlong_leg_eq (hh : IsColimitCocone h x) (h₀ : ι₀ ≫ h = p)
    (h₁ : ι₁ ≫ h = SSet.const x) (n : ℕ) (c : Classes n x) :
    ∃ (a : AsSmall.{u + 1} J) (d : Classes n (p.app _ (nerveEquiv.symm a))),
      classesAlong n (leg h₀ h₁ a) d = c := by
  subst h₀
  have := small_nerve_asSmall J
  obtain ⟨v, d, hd⟩ := exists_stage_class (isColimitCocone_comp_lineSpace hh) c
  obtain ⟨a, rfl⟩ := nerveEquiv.symm.surjective v
  exact ⟨a, d, hd⟩

/-- Equal classes of a filtered colimit are equal later. -/
theorem exists_classesAlong_eq_later (hh : IsColimitCocone h x) (h₀ : ι₀ ≫ h = p)
    (h₁ : ι₁ ≫ h = SSet.const x) (n : ℕ) {a : AsSmall.{u + 1} J}
    (d d' : Classes n (p.app _ (nerveEquiv.symm a)))
    (hd : classesAlong n (leg h₀ h₁ a) d = classesAlong n (leg h₀ h₁ a) d') :
    ∃ (b : AsSmall.{u + 1} J) (f : a ⟶ b),
      classesAlong n ((nerve.edgeMk f).map p) d = classesAlong n ((nerve.edgeMk f).map p) d' := by
  subst h₀
  have := small_nerve_asSmall J
  exact exists_class_eq_later (isColimitCocone_comp_lineSpace hh) d d' hd

omit [IsFiltered J] in
/-- Composites of legs and edges of the diagram. -/
theorem classesAlong_leg (h₀ : ι₀ ≫ h = p) (h₁ : ι₁ ≫ h = SSet.const x) (n : ℕ)
    {a b : AsSmall.{u + 1} J} (f : a ⟶ b) (d : Classes n (p.app _ (nerveEquiv.symm a))) :
    classesAlong n (leg h₀ h₁ b) (classesAlong n ((nerve.edgeMk f).map p) d) =
      classesAlong n (leg h₀ h₁ a) d := by
  subst h₀
  have := animatedAlgebras.quasicategory k
  exact classesAlong_comp n (homMk_map_comp_cylinderLeg h h₁ (nerve.edgeMk f)) d

/-- **Recognition of filtered colimits of animated algebras.** -/
theorem isColimitCocone_of_classes [Algebra ℚ k] (h₀ : ι₀ ≫ h = p) (h₁ : ι₁ ≫ h = SSet.const x)
    (hs : ∀ n (c : Classes n x), ∃ (a : AsSmall.{u + 1} J)
      (d : Classes n (p.app _ (nerveEquiv.symm a))), classesAlong n (leg h₀ h₁ a) d = c)
    (hi : ∀ n (a : AsSmall.{u + 1} J) (d d' : Classes n (p.app _ (nerveEquiv.symm a))),
      classesAlong n (leg h₀ h₁ a) d = classesAlong n (leg h₀ h₁ a) d' →
        ∃ (b : AsSmall.{u + 1} J) (f : a ⟶ b), classesAlong n ((nerve.edgeMk f).map p) d =
          classesAlong n ((nerve.edgeMk f).map p) d') : IsColimitCocone h x := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨c, y, c₀, hc, -⟩ := exists_isColimitCocone_animated (isSifted_nerve_asSmall J)
    (small_nerve_asSmall J) p
  obtain ⟨c₁, -⟩ := id hc
  obtain ⟨u, hu⟩ := hc.exists_cls_comp_constCls_eq c₀ c₁ (cls h h₀ h₁)
  refine hc.of_cls_comp_constCls_eq c₀ c₁ h₀ h₁ u
    (isInvertibleEdge_of_bijective_classes u fun n => ?_) hu
  have key : ∀ a (d : Classes n (p.app _ (nerveEquiv.symm a))),
      classesAlong n u (classesAlong n (leg c₀ c₁ a) d) = classesAlong n (leg h₀ h₁ a) d := by
    intro a d
    refine classesAlong_comp n ?_ d
    refine homMk_comp_eq_of_edge_eq' (homMk_component_of_cls_comp hu (nerveEquiv.symm a)) rfl
      ((SSet.yonedaEquiv.apply_symm_apply u.edge).symm.trans (congrArg SSet.yonedaEquiv ?_)) rfl
    rw [constEdge, lift_snd_assoc, Category.id_comp]
  have pair : ∀ z z' : Classes n y, ∃ (a : AsSmall.{u + 1} J)
      (d d' : Classes n (p.app _ (nerveEquiv.symm a))),
      classesAlong n (leg c₀ c₁ a) d = z ∧ classesAlong n (leg c₀ c₁ a) d' = z' := by
    intro z z'
    obtain ⟨a, d, rfl⟩ := exists_classesAlong_leg_eq hc c₀ c₁ n z
    obtain ⟨a', d', rfl⟩ := exists_classesAlong_leg_eq hc c₀ c₁ n z'
    exact ⟨IsFiltered.max a a', _, _, classesAlong_leg c₀ c₁ n (IsFiltered.leftToMax a a') d,
      classesAlong_leg c₀ c₁ n (IsFiltered.rightToMax a a') d'⟩
  refine ⟨fun z z' hz => ?_, fun z => ?_⟩
  · obtain ⟨a, d, d', rfl, rfl⟩ := pair z z'
    obtain ⟨b, f, hf⟩ := hi n a d d' ((key a d).symm.trans (hz.trans (key a d')))
    rw [← classesAlong_leg c₀ c₁ n f d, hf, classesAlong_leg]
  · obtain ⟨a, d, rfl⟩ := hs n z
    exact ⟨_, key a d⟩

end FurtherNotions.LocallyFiniteType
