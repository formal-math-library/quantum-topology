import Canon.Lemmas.InfinityCat.CoCartesianFactor
import Canon.InfinityCat.CoCartesian
import Mathlib.CategoryTheory.FiberedCategory.Cocartesian

/-!
# The homotopy category of a map to a nerve

A map `p : X ⟶ N(D)` gives a functor from the homotopy category of `X` to `D`.  When `X` is a
quasicategory, the class of a coCartesian edge is a strongly cocartesian arrow of this functor, so
for a coCartesian fibration this functor is an opfibration and a map over `N(D)` that preserves
coCartesian edges induces a functor that preserves strongly cocartesian arrows.

## Main definitions and results

* `InfinityCat.indexFunctor p`: the functor.
* `InfinityCat.IsCoCartesianEdge.isStronglyCocartesian_homMk`: coCartesian edges.
* `InfinityCat.IsCoCartesianFibration.exists_isStronglyCocartesian`: lifts exist.
* `InfinityCat.isStronglyCocartesian_map`: preservation.
-/

universe v u

open CategoryTheory Simplicial Opposite SSet
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

namespace InfinityCat

/-- An arrow lifts any arrow with the same image in the category of arrows. -/
theorem isHomLift_of_arrowMk_eq {𝒳 𝒮 : Type*} [Category 𝒳] [Category 𝒮] {P : 𝒳 ⥤ 𝒮} {R S : 𝒮}
    {f : R ⟶ S} {a b : 𝒳} {φ : a ⟶ b} (h : Arrow.mk (P.map φ) = Arrow.mk f) :
    P.IsHomLift f φ := by
  cases h
  exact IsHomLift.map P φ

/-- The image of an arrow that lifts `f` along a composite lifts `f`. -/
theorem isHomLift_map_of_comp {𝒳 𝒴 𝒮 : Type*} [Category 𝒳] [Category 𝒴] [Category 𝒮]
    (F : 𝒳 ⥤ 𝒴) (G : 𝒴 ⥤ 𝒮) {R S : 𝒮} (f : R ⟶ S) {a b : 𝒳} (φ : a ⟶ b)
    [(F ⋙ G).IsHomLift f φ] : G.IsHomLift f (F.map φ) := by
  subst_hom_lift (F ⋙ G) f φ
  exact IsHomLift.map G (F.map φ)

variable {D : Type u} [Category.{v} D] {X Y : SSet.{max u v}} (p : X ⟶ nerve D)

/-- The functor from the homotopy category of `X` given by a map `p` to the nerve of `D`. -/
noncomputable def indexFunctor : ((truncation 2).obj X).HomotopyCategory ⥤ D :=
  HomotopyCategory.lift (fun v => nerveEquiv (p.app _ v))
    (fun e => arrowBelow p (Edge.ofTruncated e))
    (fun v => arrowBelow_id (p := p) v) (fun h => arrowBelow_comp (Edge.CompStruct.ofTruncated h))

@[simp]
theorem indexFunctor_obj (x : X _⦋0⦌) :
    (indexFunctor p).obj (HomotopyCategory.mk x) = nerveEquiv (p.app _ x) :=
  rfl

@[simp]
theorem indexFunctor_map {a b : X _⦋0⦌} (e : Edge a b) :
    (indexFunctor p).map (HomotopyCategory.homMk e.toTruncated) = arrowBelow p e := by
  unfold indexFunctor
  exact Category.id_comp _

/-- The edge of the nerve below an edge is the one of the arrow below it. -/
theorem mk₁_arrowBelow {a b : X _⦋0⦌} (e : Edge a b) :
    ComposableArrows.mk₁ (arrowBelow p e) = p.app _ e.edge :=
  congrArg Edge.edge (nerve.homEquiv.symm_apply_apply (e.map p))

/-- The class of an edge lifts an arrow if the edge lies over the edge of that arrow. -/
theorem isHomLift_homMk {a b : X _⦋0⦌} (e : Edge a b) {R S : D} (f : R ⟶ S)
    (h : p.app _ e.edge = ComposableArrows.mk₁ f) :
    (indexFunctor p).IsHomLift f (HomotopyCategory.homMk e.toTruncated) := by
  refine isHomLift_of_arrowMk_eq ?_
  rw [indexFunctor_map]
  exact ComposableArrows.arrowEquiv.symm.injective ((mk₁_arrowBelow p e).trans h)

/-- The functor of a composite is the composite with the induced functor. -/
theorem mapHomotopyCategory_comp_indexFunctor (g : Y ⟶ X) :
    mapHomotopyCategory ((truncation 2).map g) ⋙ indexFunctor p = indexFunctor (g ≫ p) := by
  refine HomotopyCategory.functor_ext (fun _ => rfl) (fun x y e => ?_)
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  exact (indexFunctor_map p ((Edge.ofTruncated e).map g)).trans
    ((indexFunctor_map (g ≫ p) (Edge.ofTruncated e)).symm)

variable {p} [Quasicategory X]

/-- The class of a coCartesian edge is strongly cocartesian. -/
theorem IsCoCartesianEdge.isStronglyCocartesian_homMk {a b : X _⦋0⦌} {e : Edge a b}
    (he : IsCoCartesianEdge p e.edge) {R S : D} (f : R ⟶ S)
    (h : p.app _ e.edge = ComposableArrows.mk₁ f) :
    (indexFunctor p).IsStronglyCocartesian f (HomotopyCategory.homMk e.toTruncated) := by
  have := isHomLift_homMk p e f h
  refine { universal_property' := fun {c} g φ' hφ' => ?_ }
  obtain ⟨z, rfl⟩ := HomotopyCategory.mk_surjective c
  obtain ⟨f', rfl⟩ := TwoCells.exists_homMk_eq φ'
  subst_hom_lift (indexFunctor p) f (HomotopyCategory.homMk e.toTruncated)
  have hf' : arrowBelow p e ≫ g = arrowBelow p f' := by
    rw [← indexFunctor_map p e, ← indexFunctor_map p f']
    exact IsHomLift.eq_of_isHomLift (indexFunctor p)
      ((indexFunctor p).map (HomotopyCategory.homMk e.toTruncated) ≫ g) _
  obtain ⟨r, hr, ⟨s⟩⟩ := he.exists_comp_eq f' g hf'
  refine ⟨HomotopyCategory.homMk r.toTruncated, ⟨?_, ?_⟩, fun χ ⟨hχ, hc⟩ => ?_⟩
  · rw [← hr, ← indexFunctor_map p r]
    exact IsHomLift.map _ _
  · exact HomotopyCategory.homMk_comp_homMk s.toTruncated
  · obtain ⟨r', rfl⟩ := TwoCells.exists_homMk_eq χ
    refine he.eq_of_comp_eq ?_ (hc.trans (HomotopyCategory.homMk_comp_homMk s.toTruncated).symm)
    rw [hr, ← indexFunctor_map p r']
    exact (IsHomLift.eq_of_isHomLift (indexFunctor p) g _).symm

omit [Quasicategory X] in
/-- In a coCartesian fibration every arrow out of the image of an object has a strongly
cocartesian lift by the class of a coCartesian edge. -/
theorem IsCoCartesianFibration.exists_edge (hp : IsCoCartesianFibration p) (x : X _⦋0⦌) {S : D}
    (f : nerveEquiv (p.app _ x) ⟶ S) :
    ∃ (y : X _⦋0⦌) (e : Edge x y), p.app _ e.edge = ComposableArrows.mk₁ f ∧
      IsCoCartesianEdge p e.edge := by
  obtain ⟨e, he₁, hpe, he⟩ := hp.2 x (ComposableArrows.mk₁ f)
    ((nerve.edgeMk f).src_eq.trans (nerveEquiv.symm_apply_apply _))
  exact ⟨X.δ 0 e, Edge.mk e he₁ rfl, hpe, he⟩

/-- In a coCartesian fibration every arrow out of the image of an object has a strongly
cocartesian lift. -/
theorem IsCoCartesianFibration.exists_isStronglyCocartesian (hp : IsCoCartesianFibration p)
    (x : ((truncation 2).obj X).HomotopyCategory) {S : D}
    (f : (indexFunctor p).obj x ⟶ S) :
    ∃ (y : ((truncation 2).obj X).HomotopyCategory) (φ : x ⟶ y),
      (indexFunctor p).IsStronglyCocartesian f φ := by
  obtain ⟨x, rfl⟩ := HomotopyCategory.mk_surjective x
  obtain ⟨y, e, hpe, he⟩ := hp.exists_edge x f
  exact ⟨_, HomotopyCategory.homMk e.toTruncated, he.isStronglyCocartesian_homMk f hpe⟩

/-- A map over the nerve that carries coCartesian edges to coCartesian edges induces a functor
that preserves strongly cocartesian arrows. -/
theorem isStronglyCocartesian_map (hp : IsCoCartesianFibration p) [Quasicategory Y]
    {p' : Y ⟶ nerve D} (g : X ⟶ Y) (hg : g ≫ p' = p)
    (hge : ∀ e : X _⦋1⦌, IsCoCartesianEdge p e → IsCoCartesianEdge p' (g.app _ e)) {R S : D}
    (f : R ⟶ S) {a b : ((truncation 2).obj X).HomotopyCategory} (φ : a ⟶ b)
    (hφ : (indexFunctor p).IsStronglyCocartesian f φ) :
    (indexFunctor p').IsStronglyCocartesian f
      ((mapHomotopyCategory ((truncation 2).map g)).map φ) := by
  subst hg
  have := hφ.toIsHomLift
  obtain ⟨a, rfl⟩ := HomotopyCategory.mk_surjective a
  have ha := IsHomLift.domain_eq (indexFunctor (g ≫ p')) f φ
  subst ha
  obtain ⟨y, e, hpe, he⟩ := hp.exists_edge a f
  have h₁ := he.isStronglyCocartesian_homMk f hpe
  have h₂ := (hge _ he).isStronglyCocartesian_homMk (e := e.map g) f hpe
  let i := Functor.IsStronglyCocartesian.map (indexFunctor (g ≫ p')) f
    (HomotopyCategory.homMk e.toTruncated) (g := 𝟙 S) (Category.comp_id f).symm φ
  have hi₀ : (indexFunctor (g ≫ p')).IsHomLift (𝟙 S) i :=
    Functor.IsStronglyCocartesian.map_isHomLift (indexFunctor (g ≫ p')) f
      (HomotopyCategory.homMk e.toTruncated) (Category.comp_id f).symm φ
  have hi : IsIso i := by
    let i' := Functor.IsStronglyCocartesian.map (indexFunctor (g ≫ p')) f φ (g := 𝟙 S)
      (Category.comp_id f).symm (HomotopyCategory.homMk e.toTruncated)
    have hy := IsHomLift.id (IsHomLift.codomain_eq (indexFunctor (g ≫ p')) f
      (HomotopyCategory.homMk e.toTruncated))
    have hb := IsHomLift.id (IsHomLift.codomain_eq (indexFunctor (g ≫ p')) f φ)
    refine ⟨i', ?_, ?_⟩
    · refine Functor.IsStronglyCocartesian.ext (indexFunctor (g ≫ p')) f
        (HomotopyCategory.homMk e.toTruncated) (𝟙 S) ?_
      simp [i, i']
    · refine Functor.IsStronglyCocartesian.ext (indexFunctor (g ≫ p')) f φ (𝟙 S) ?_
      simp [i, i']
  have hi' : (indexFunctor p').IsHomLift (𝟙 S)
      ((mapHomotopyCategory ((truncation 2).map g)).map i) := by
    rw [← mapHomotopyCategory_comp_indexFunctor p' g] at hi₀
    exact isHomLift_map_of_comp _ (indexFunctor p') (𝟙 S) i
  rw [show φ = HomotopyCategory.homMk e.toTruncated ≫ i from
    (Functor.IsStronglyCocartesian.fac (indexFunctor (g ≫ p')) f
      (HomotopyCategory.homMk e.toTruncated) (Category.comp_id f).symm φ).symm,
    Functor.map_comp, ← Category.comp_id f]
  exact @Functor.IsStronglyCocartesian.comp _ _ _ _ (indexFunctor p') _ _ _ _ _ _ f (𝟙 S)
    ((mapHomotopyCategory ((truncation 2).map g)).map (HomotopyCategory.homMk e.toTruncated))
    ((mapHomotopyCategory ((truncation 2).map g)).map i) h₂ inferInstance

end InfinityCat
