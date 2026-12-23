import Canon.Lemmas.FurtherProofs.MultifusionClassification.BaseChange.HomObject
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Descent.Elements
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Spec.Universal

/-!
# The 2-morphisms of coherent sections over the orbits

Let `D` be a functor from a free model of the fibre functors of `E` to multifusion 2-categories over
super vector spaces, and `p` a point of the model. The 2-morphisms with coefficients in super vector
spaces between the values at `p` of 1-morphisms of coherent sections over the orbits of the parity
are the 2-morphisms of coherent sections with coefficients in `E`.

## Main results

* `FreeModel.exists_hom_of_universal`: universal elements are universal among invariant families;
* `coefficientFamily_parity`: the parity acts on elements by the parity of super vector spaces;
* `coefficientMap_orbitValue_bijective`: the comparison of 2-morphisms.
-/

universe u

open CategoryTheory MonoidalCategory HigherFusion TensorCat

namespace FurtherProofs.MultifusionClassification

variable {k : Type u} [Field k] {E : Type (u + 1)} [Category.{u} E] [Preadditive E] [Linear k E]
  [MonoidalCategory E] [SymmetricCategory E] (P : FreeModel k E)

/-- Universal elements are universal among the invariant families of elements. -/
theorem FreeModel.exists_hom_of_universal [IsMultifusion k E] [IsAlgClosed k] [CharZero k]
    {M : P.Obj ⥤ (SuperVec k).1 ⥤ ModuleCat.{u} k}
    (hi : ∀ {q r : P.Obj} (u : q ⟶ r) (s : (SuperVec k).1), Function.Injective ((M.map u).app s))
    {e : E} {θ : ∀ q, (M.obj q).obj ((P.evaluation.obj e).obj q)}
    (hθ : ∀ {q r : P.Obj} (u : q ⟶ r),
      (M.map u).app _ ((M.obj q).map ((P.evaluation.obj e).map u) (θ q)) = θ r)
    (h : ∀ q s, Function.Bijective fun m : (P.evaluation.obj e).obj q ⟶ s => (M.obj q).map m (θ q))
    {a : E} (η : ∀ q, (M.obj q).obj ((P.evaluation.obj a).obj q))
    (hη : ∀ {q r : P.Obj} (u : q ⟶ r),
      (M.map u).app _ ((M.obj q).map ((P.evaluation.obj a).map u) (η q)) = η r) :
    ∃ m : e ⟶ a, ∀ q, (M.obj q).map ((P.evaluation.map m).app q) (θ q) = η q := by
  choose m hm using fun q => (h q ((P.evaluation.obj a).obj q)).2 (η q)
  simp only at hm
  have := P.full_faithful_evaluation.1
  obtain ⟨n, hn⟩ := P.evaluation.map_surjective (X := e) (Y := a)
    { app := m
      naturality := fun q r u => (h q _).1 (hi u _ (by
        have h₁ := NatTrans.naturality_apply (M.map u) (m r)
          ((M.obj q).map ((P.evaluation.obj e).map u) (θ q))
        simp only [Functor.map_comp, ModuleCat.comp_apply, hm, hη]
        rw [h₁, hθ, hm])) }
  exact ⟨n, fun q => by rw [hn]; exact hm q⟩

open CoherentSections TwoDiagram

variable (D : P.Obj ⥤ SuperMultifusion k)
    (hD : ∀ p, D.map (P.parity.app p) = SuperMultifusion.parityAction.app (D.obj p))
  [Finite (ConnectedComponents P.Obj)] [Finite (ConnectedComponents (Orbits P.parity))]
  {x y : (orbitSections P D hD).toGrayCat.hom 0 0}

theorem linear_multiples (g : x ⟶ y) :
    (multiples P D hD g).Additive ∧ (multiples P D hD g).Linear k := by
  have h₃ : (Bicategory.precomp (upstairs P D hD y) (upstairsHom P D hD g)).Additive :=
    ⟨fun {_ _ _ _} => Bicategory.LocallyLinear.whiskerLeft_add (k := k) _ _ _⟩
  have h₄ : (Bicategory.precomp (upstairs P D hD y) (upstairsHom P D hD g)).Linear k :=
    ⟨fun _ _ => Bicategory.LocallyLinear.whiskerLeft_smul (k := k) _ _ _⟩
  exact ⟨inferInstanceAs (_ ⋙ _).Additive, inferInstanceAs ((_ ⋙ _).Linear k)⟩

theorem linear_coefficientFamily (f g : x ⟶ y) (q : P.Obj) :
    ((coefficientFamily P D hD f g).obj q).Additive ∧
      ((coefficientFamily P D hD f g).obj q).Linear k := by
  obtain ⟨h, h'⟩ := linear_multiples P D hD g
  refine ⟨⟨fun {s s' m n} => ?_⟩, ⟨fun {s s'} m c => ?_⟩⟩
  · refine ModuleCat.hom_ext (LinearMap.ext fun η => ?_)
    have h₁ := congrArg (fun κ => Section.Hom₂.app κ q)
      ((multiples P D hD g).map_add (f := m) (g := n))
    exact (congrArg (η ≫ ·) h₁).trans (Preadditive.comp_add _ _ _ _ _ _)
  · refine ModuleCat.hom_ext (LinearMap.ext fun η => ?_)
    have h₁ := congrArg (fun κ => Section.Hom₂.app κ q) (Functor.Linear.map_smul
      (F := multiples P D hD g) m c)
    exact (congrArg (η ≫ ·) h₁).trans (Linear.comp_smul _ _ _ _ _ _)

theorem finite_coefficientFamily (f g : x ⟶ y) (q : P.Obj) (s : (SuperVec k).1) :
    FiniteDimensional k (((coefficientFamily P D hD f g).obj q).obj s) :=
  ((D.obj q).isMultifusion.isFiniteSemisimpleTwoCategory.isFiniteSemisimple _ _).2.1 _ _

theorem isIso_coefficientFamily (f g : x ⟶ y) {q r : P.Obj} (u : q ⟶ r) :
    IsIso ((coefficientFamily P D hD f g).map u) := by
  refine (NatTrans.isIso_iff_isIso_app _).2 fun s =>
    (ConcreteCategory.isIso_iff_bijective _).2 ?_
  exact Section.carry_bijective (D := (centralDiagram (superFamily P D)
    (faithful_superFamily P D)).hom 0 0) (upstairsHom P D hD f) ((multiples P D hD g).obj s) u
      fun a b => ((D.map u).2.isEquivalence 0 0 a b).full

/-- The action of the parity on multiples. -/
theorem orbitTurn_multiples (g : x ⟶ y) (s : (SuperVec k).1) :
    orbitTurn P D hD ((multiples P D hD g).obj s) =
      (multiples P D hD g).map ((parity k).toIdInvolution.app s) := by
  refine (turn_comp (D := (centralDiagram (orbitFamily P D hD)
    (faithful_orbitFamily P D hD)).hom 0 0) (r := Orbits.proj P.parity) (x := x) (y := y) (z := y)
      (upstairsHom P D hD g) proj_map_parity
        ((centralAct (superSections P D) (upstairs P D hD y)).obj s)).trans ?_
  refine Eq.trans (b := Bicategory.whiskerRight (𝟙 (upstairsHom P D hD g)) _ ≫
    Bicategory.whiskerLeft (upstairsHom P D hD g)
      ((centralAct (superSections P D) (upstairs P D hD y)).map
        ((parity k).toIdInvolution.app s))) ?_ ?_
  · exact congrArg₂ (fun a b => Bicategory.whiskerRight a _ ≫ Bicategory.whiskerLeft _ b)
      (turn_pushHom _ _) (orbitTurn_act P D hD s)
  · rw [Bicategory.id_whiskerRight, Category.id_comp]
    rfl

theorem coefficientFamily_parity (f g : x ⟶ y) (q : P.Obj) (s : (SuperVec k).1) :
    ((coefficientFamily P D hD f g).map (P.parity.app q)).app s =
      ((coefficientFamily P D hD f g).obj q).map ((parity k).toIdInvolution.app s) := by
  refine ModuleCat.hom_ext (LinearMap.ext fun η => ?_)
  have h := turn_comp_carry (D := (centralDiagram (orbitFamily P D hD)
    (faithful_orbitFamily P D hD)).hom 0 0) (r := Orbits.proj P.parity) (x := x) (y := y)
      proj_map_parity (f := upstairsHom P D hD f) (g := (multiples P D hD g).obj s) (p := q) η
  have h₁ := congrArg (fun κ => Section.Hom₂.app κ q) (turn_pushHom (D := (centralDiagram
    (orbitFamily P D hD) (faithful_orbitFamily P D hD)).hom 0 0) (r := Orbits.proj P.parity)
      proj_map_parity f)
  have h₂ := congrArg (fun κ => Section.Hom₂.app κ q) (orbitTurn_multiples P D hD g s)
  refine ((Category.id_comp _).symm.trans (congrArg (· ≫ _) h₁.symm)).trans (h.trans ?_)
  exact congrArg (η ≫ ·) h₂

/-- The 2-morphisms of coherent sections with coefficientFamily. -/
theorem coefficientMap_orbitValue_bijective [IsMultifusion k E] [IsAlgClosed k] [CharZero k]
    (f g : x ⟶ y) (p : P.Obj) {a : E} {s : (SuperVec k).1} (ε : (P.fiber.obj p).functor.obj a ⟶ s)
    (hε : IsUniversalArrow (P.fiber.obj p).functor ε) :
    Function.Bijective (coefficientMap (t := (P.fiber.obj p).functor) (Y := (superFamily P D).obj p)
      (orbitValue P D hD p) (f := f) (g := g) ε) := by
  obtain ⟨e, θ, hθ, hu⟩ := P.exists_universal (coefficientFamily P D hD f g)
    (linear_coefficientFamily P D hD f g) (finite_coefficientFamily P D hD f g)
    (isIso_coefficientFamily P D hD f g) (coefficientFamily_parity P D hD f g)
  obtain ⟨Θ, hΘ⟩ := exists_toElement P D hD θ hθ
  obtain ⟨T, hT, h⟩ := exists_coefficientMap_eq P D hD f g p s
  let A (h : e ⟶ a) : f ⟶ g ≫ (centralAct (orbitSections P D hD) y).obj a :=
    Θ ≫ Bicategory.whiskerLeft g ((centralAct (orbitSections P D hD) y).map h)
  have hA' (m : e ⟶ a) (q : P.Obj) : toElement P D hD
      ((((orbitValue P D hD q).functor.fn 0 0).map x y).map (A m)) =
        ((coefficientFamily P D hD f g).obj q).map ((P.fiber.obj q).functor.map m) (θ q) :=
    (toElement_map P D hD Θ m q).trans (congrArg _ (hΘ q))
  have hA : Function.Surjective A := fun η => by
    obtain ⟨m, hm⟩ := P.exists_hom_of_universal (fun u s => by
      have := isIso_coefficientFamily P D hD f g u
      exact ((ConcreteCategory.isIso_iff_bijective _).1 inferInstance).1) hθ hu
      (fun q => toElement P D hD ((((orbitValue P D hD q).functor.fn 0 0).map x y).map η))
      fun u => (toElement_carry P D hD u _).trans (congrArg (toElement P D hD)
        (overCarry_map (F := orbitFamily P D hD) (faithful_orbitFamily P D hD) _ η))
    refine ⟨m, over_map_injective (F := orbitFamily P D hD) (faithful_orbitFamily P D hD)
      fun q => ?_⟩
    exact (toElement_bijective P D hD f g q.as a).1 ((hA' m q.as).trans (hm q.as))
  have hB (m : e ⟶ a) : coefficientMap (t := (P.fiber.obj p).functor)
      (Y := (superFamily P D).obj p) (orbitValue P D hD p) ε (A m) =
        T (((coefficientFamily P D hD f g).obj p).map
          ((P.fiber.obj p).functor.map m ≫ ε) (θ p)) := by
    refine (h a ε (A m)).trans (congrArg T ((congrArg _ (hA' m p)).trans ?_))
    exact (ConcreteCategory.congr_hom (((coefficientFamily P D hD f g).obj p).map_comp
      ((P.fiber.obj p).functor.map m) ε) (θ p)).symm
  have hB' := hT.comp ((hu p s).comp (hε e))
  refine ⟨fun η η' h' => ?_, fun κ => ?_⟩
  · obtain ⟨m, rfl⟩ := hA η
    obtain ⟨m', rfl⟩ := hA η'
    rw [hB, hB] at h'
    exact congrArg A (hB'.1 h')
  · obtain ⟨m, hm⟩ := hB'.2 κ
    exact ⟨A m, (hB m).trans hm⟩

end FurtherProofs.MultifusionClassification
