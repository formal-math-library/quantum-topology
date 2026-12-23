import Canon.Lemmas.InfinityCat.NerveBarTrivialFibration
import Canon.Lemmas.InfinityCat.NerveBarWeakEquivalence

/-!
# Constant sections

A map from a constant diagram gives a homomorphism to the sections.  If the constants detect
bounds at an object and every natural family of classes is constant there, and the diagram is
acyclic at the object, it is a weak equivalence.

## Main definitions and results

* `InfinityCat.RelativeNerve.constantSections`: the homomorphism.
* `InfinityCat.RelativeNerve.IsConstantAt`: the two conditions on classes.
* `InfinityCat.RelativeNerve.isWeakEquivalence_constantSections`.
-/

universe w v u

open CategoryTheory Limits SSet Simplicial Opposite AlgebraicTopology InfinityCat.Monadicity
  DerivedGeometry CategoryTheory.SimplicialObject Abelian

noncomputable section

namespace InfinityCat.RelativeNerve

variable {k : Type v} [Ring k] {I : Type u} [SmallCategory I]
  {G : SimplicialObject (I ⥤ ModuleCat.{max u v} k)}
  {B : SimplicialObject (ModuleCat.{max u v} k)} (c : B ⋙ Functor.const I ⟶ G)

/-- The underlying simplicial group of a simplicial module. -/
abbrev groupOf (B : SimplicialObject (ModuleCat.{max u v} k)) :
    SimplicialObject AddCommGrpCat.{max u v} :=
  B ⋙ forget₂ (ModuleCat.{max u v} k) AddCommGrpCat.{max u v}

/-- The value at an object of a map from a constant diagram. -/
def constantValue (i : I) : groupOf B ⟶ valuesAt G i :=
  Functor.whiskerRight (Functor.whiskerRight c ((evaluation I _).obj i))
    (forget₂ (ModuleCat.{max u v} k) AddCommGrpCat.{max u v})

/-- Constant values are natural in the object. -/
theorem valuesRestrict_constantValue {i i' : I} (g : i ⟶ i') {j : SimplexCategoryᵒᵖ}
    (b : (groupOf B).obj j) :
    (valuesRestrict G g).app j ((constantValue c i).app j b) = (constantValue c i').app j b :=
  (congr($((c.app j).naturality g) b)).symm

/-- The constant section at a simplex. -/
def constantSection (j : SimplexCategory) (b : (groupOf B).obj (op j)) :
    (sectionsGroup G).obj (op j) :=
  descBarTimes (fun n i _ s => (constantValue c i).app (op n) ((groupOf B).map s.op b))
    (fun _ _ _ g _ _ => valuesRestrict_constantValue c g _)
    (fun n n' θ i _ s => by
      refine (congr($((constantValue c i).naturality θ.op) ((groupOf B).map s.op b))).symm.trans ?_
      exact congrArg ((constantValue c i).app (op n'))
        (congr($((groupOf B).map_comp s.op θ.op) b)).symm)

/-- The values of a constant section. -/
@[simp]
theorem value_constantSection {j n : SimplexCategory} (b : (groupOf B).obj (op j)) {i : I}
    (x : OverSimplex (𝟙 (nerve I)) i n) (s : n ⟶ j) :
    value (constantSection c j b) x s =
      (constantValue c i).app (op n) ((groupOf B).map s.op b) :=
  descBarTimes_gen _ _ _ x s

/-- The constant sections, as a homomorphism of simplicial groups. -/
def constantSections : groupOf B ⟶ sectionsGroup G where
  app j := AddCommGrpCat.ofHom <| AddMonoidHom.mk' (constantSection c j.unop) fun b b' =>
    section_ext fun n i x s => by
      refine (value_constantSection c (b + b') x s).trans ?_
      rw [map_add, map_add]
      exact (congrArg₂ (· + ·) (value_constantSection c b x s)
        (value_constantSection c b' x s)).symm
  naturality j j' φ := by
    ext b
    refine section_ext fun n i x s => ?_
    refine (value_constantSection c _ x s).trans (Eq.trans ?_ (value_map φ.unop _ x s).symm)
    refine Eq.trans ?_ (value_constantSection c b x (s ≫ φ.unop)).symm
    exact congrArg ((constantValue c i).app (op n))
      (congr($((groupOf B).map_comp φ s.op) b)).symm

/-- The value of a constant section at an object. -/
theorem sectionAt_constantSections (i : I) {j : SimplexCategoryᵒᵖ} (b : (groupOf B).obj j) :
    (sectionAt G i).app j ((constantSections c).app j b) = (constantValue c i).app j b :=
  (value_constantSection c b (pointSimplex i j.unop) (𝟙 _)).trans
    (congrArg ((constantValue c i).app j) (congr($((groupOf B).map_id j) b)))

/-- The constants detect bounds at `i₀`, and natural families of classes are constant there. -/
structure IsConstantAt (i₀ : I) : Prop where
  /-- The constants detect bounds. -/
  bounds : ∀ (m : ℕ) (b : (groupOf B) _⦋m⦌), HasNoFaces (A := groupOf B) b →
    Bounds (A := valuesAt G i₀) ((constantValue c i₀).app (op ⦋m⦌) b) → Bounds (A := groupOf B) b
  /-- Natural families of classes are constant. -/
  constant : ∀ (m : ℕ) (x : ∀ i, (valuesAt G i) _⦋m⦌),
    (∀ i, HasNoFaces (A := valuesAt G i) (x i)) →
    (∀ {i i' : I} (g : i ⟶ i'), Bounds (A := valuesAt G i')
      ((valuesRestrict G g).app (op ⦋m⦌) (x i) - x i')) →
    ∃ b : (groupOf B) _⦋m⦌, HasNoFaces (A := groupOf B) b ∧
      Bounds (A := valuesAt G i₀) (x i₀ - (constantValue c i₀).app (op ⦋m⦌) b)

/-- A homomorphism keeps the absence of faces. -/
theorem hasNoFaces_map {A A' : SimplicialObject AddCommGrpCat.{u}} (f : A ⟶ A') :
    ∀ {m : ℕ} {x : A _⦋m⦌}, HasNoFaces (A := A) x → HasNoFaces (A := A') (f.app (op ⦋m⦌) x)
  | 0, _, _ => trivial
  | _ + 1, _, hx => fun l => (δ_map f l _).trans ((congrArg _ (hx l)).trans (map_zero _))

/-- Differences of simplices without faces have no faces. -/
theorem hasNoFaces_sub' {A : SimplicialObject AddCommGrpCat.{u}} :
    ∀ {m : ℕ} {x y : A _⦋m⦌}, HasNoFaces (A := A) x → HasNoFaces (A := A) y →
      HasNoFaces (A := A) (x - y)
  | 0, _, _, _, _ => trivial
  | _ + 1, x, y, hx, hy => fun l => by rw [map_sub, hx l, hy l, sub_zero]

/-- A homomorphism keeps bounds. -/
theorem Bounds.map {A A' : SimplicialObject AddCommGrpCat.{u}} (f : A ⟶ A') {m : ℕ}
    {x : A _⦋m⦌} (hx : Bounds (A := A) x) : Bounds (A := A') (f.app (op ⦋m⦌) x) := by
  obtain ⟨e, he₀, he⟩ := hx
  exact ⟨f.app _ e, (δ_map f 0 e).trans (congrArg _ he₀),
    fun l => (δ_map f l.succ e).trans ((congrArg _ (he l)).trans (map_zero _))⟩

/-- The constant sections detect bounds. -/
theorem IsConstantAt.bounds_constantSections {i₀ : I} (hc : IsConstantAt c i₀) (m : ℕ)
    (b : (groupOf B) _⦋m⦌) (hb : HasNoFaces (A := groupOf B) b)
    (hbd : Bounds (A := sectionsGroup G) ((constantSections c).app (op ⦋m⦌) b)) :
    Bounds (A := groupOf B) b :=
  hc.bounds m b hb (by
    rw [← sectionAt_constantSections]
    exact hbd.map (sectionAt G i₀))

variable [HasExt.{w, max u v, max (u + 1) (v + 1)} (I ⥤ ModuleCat.{max u v} k)]

/-- Every section without faces is a constant up to a bound. -/
theorem exists_constantSections_bounds {i₀ : I} (hG : IsAcyclicAt.{w} G i₀)
    (hc : IsConstantAt c i₀) (m : ℕ) (z : (sectionsGroup G) _⦋m⦌)
    (hz : HasNoFaces (A := sectionsGroup G) z) :
    ∃ b : (groupOf B) _⦋m⦌, HasNoFaces (A := groupOf B) b ∧
      Bounds (A := sectionsGroup G) (z - (constantSections c).app (op ⦋m⦌) b) := by
  obtain ⟨b, hb, hbx⟩ := hc.constant m (fun i => (sectionAt G i).app _ z)
    (fun i => hasNoFaces_map (sectionAt G i) hz) fun g => bounds_map_sectionAt_sub z hz g
  refine ⟨b, hb, exists_filler hG _ (hasNoFaces_sub' hz (hasNoFaces_map _ hb)) ?_⟩
  rw [map_sub, sectionAt_constantSections]
  exact hbx

/-- **The constant sections are a weak equivalence.** -/
theorem isWeakEquivalence_constantSections {i₀ : I} (hG : IsAcyclicAt.{w} G i₀)
    (hc : IsConstantAt c i₀) : HigherCat.IsWeakEquivalence (setMap (constantSections c)) :=
  isWeakEquivalence_setMap_of_classes _ hc.bounds_constantSections
    (exists_constantSections_bounds c hG hc)

end InfinityCat.RelativeNerve
