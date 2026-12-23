import Canon.Lemmas.FurtherProofs.MultifusionClassification.BaseChange.ActMul
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Descent.Coefficients
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Descent.Values
import Canon.Lemmas.TensorCat.VecG.DirectSum
import Canon.Lemmas.TensorCat.WittGroup.SuperPresentation

/-!
# The values of coherent sections over the orbits are base changes

Let `D` be a functor from a free model of the fibre functors of `E` to multifusion 2-categories over
super vector spaces, on which the parity acts as it does on super vector spaces. The value at a
point of coherent sections over the orbits of the parity is a base change along its fibre functor.

## Main results

* `exists_retract_orbitValue`: the 1-morphisms between values are summands of multiples;
* `isBaseChange_orbitValue`: the values are base changes.
-/

universe w u

open CategoryTheory HigherFusion TensorCat Limits

namespace FurtherProofs.MultifusionClassification

open CoherentSections TwoDiagram

section

open Bicategory

/-- A summand of a sum of multiples of 1-morphisms. -/
theorem nonempty_retract_comp {k : Type w} [Field k] {B : LinearTwoCat.{w, u} k} {x y z : B}
    {h : x ⟶ z} {g g' f : x ⟶ y} {K K' L : y ⟶ z} {s : h ⟶ g ≫ K} {r : g ≫ K ⟶ h}
    {s' : h ⟶ g' ≫ K'} {r' : g' ≫ K' ⟶ h} (e : s ≫ r + s' ≫ r' = 𝟙 h) (R : Retract g f)
    (R' : Retract g' f) {j : K ⟶ L} {q : L ⟶ K} {j' : K' ⟶ L} {q' : L ⟶ K'} (h₁ : j ≫ q = 𝟙 K)
    (h₂ : j' ≫ q' = 𝟙 K') (h₃ : j ≫ q' = 0) (h₄ : j' ≫ q = 0) : Nonempty (Retract h (f ≫ L)) := by
  refine ⟨⟨s ≫ R.i ▷ K ≫ f ◁ j + s' ≫ R'.i ▷ K' ≫ f ◁ j',
    f ◁ q ≫ R.r ▷ K ≫ r + f ◁ q' ≫ R'.r ▷ K' ≫ r', ?_⟩⟩
  have h₅ (a b : y ⟶ z) : f ◁ (0 : a ⟶ b) = 0 := whiskerLeft_zero f a b
  have e₁ : R.i ▷ K ≫ R.r ▷ K = 𝟙 _ := by rw [← comp_whiskerRight, R.retract, id_whiskerRight]
  have e₂ : R'.i ▷ K' ≫ R'.r ▷ K' = 𝟙 _ := by rw [← comp_whiskerRight, R'.retract, id_whiskerRight]
  simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc, ← whiskerLeft_comp_assoc,
    h₁, h₂, h₃, h₄, h₅, zero_comp, comp_zero, add_zero, zero_add, whiskerLeft_id, Category.id_comp]
  rw [reassoc_of% e₁, reassoc_of% e₂, e]

end

/-- The summands of an object may be replaced by isomorphic objects. -/
theorem sum_iso_eq_id {C : Type*} [Category* C] [Preadditive C] {h a a' b b' : C} (ε : a ≅ b)
    (ε' : a' ≅ b') {s : h ⟶ a} {r : a ⟶ h} {s' : h ⟶ a'} {r' : a' ⟶ h}
    (e : s ≫ r + s' ≫ r' = 𝟙 h) :
    (s ≫ ε.hom) ≫ ε.inv ≫ r + (s' ≫ ε'.hom) ≫ ε'.inv ≫ r' = 𝟙 h := by
  simpa using e

open MonoidalCategory

/-- The odd line has parity `-1`. -/
theorem parity_fermionLine (k : Type w) [Field k] :
    (parity k).toIdInvolution.app (SuperVec.fermionLine k) =
      (-1 : k) • 𝟙 (SuperVec.fermionLine k) :=
  (EmergentFermions.parityMap_odd k).trans (neg_one_smul k _).symm

variable {k : Type u} [Field k] {E : Type (u + 1)} [Category.{u} E] [Preadditive E] [Linear k E]
  [MonoidalCategory E] [SymmetricCategory E] (P : FreeModel k E) (D : P.Obj ⥤ SuperMultifusion k)
    (hD : ∀ p, D.map (P.parity.app p) = SuperMultifusion.parityAction.app (D.obj p))

theorem isFiniteSemisimpleTwoCategory_orbitFamily (p : Orbits P.parity) :
    Bicategory.IsFiniteSemisimpleTwoCategory (((centralDiagram (orbitFamily P D hD)
      (faithful_orbitFamily P D hD)).hom 0 0).cat p) k :=
  (D.obj p.as).isMultifusion.isFiniteSemisimpleTwoCategory

theorem isEquivalence_orbitFamily {p q : Orbits P.parity} (u : p ⟶ q) :
    (((centralDiagram (orbitFamily P D hD) (faithful_orbitFamily P D hD)).hom 0 0).fn
      u).IsEquivalence := by
  obtain ⟨u, rfl⟩ := (Orbits.proj P.parity).map_surjective u
  exact isEquivalence_fn (D.map u)

variable [Finite (ConnectedComponents P.Obj)] [Finite (ConnectedComponents (Orbits P.parity))]
  {x y : (orbitSections P D hD).toGrayCat.hom 0 0} [IsMultifusion k E] [IsAlgClosed k] [CharZero k]
  (p : P.Obj)

/-- The 1-morphisms between values of coherent sections are summands of multiples. -/
theorem exists_retract_orbitValue
    (h : (orbitValue P D hD p).functor.obj 0 0 x ⟶ (orbitValue P D hD p).functor.obj 0 0 y) :
    ∃ (f : x ⟶ y) (s : (SuperVec k).1),
      Nonempty (Retract h ((((orbitValue P D hD p).functor.fn 0 0).map x y).obj f ≫
        (centralAct ((superFamily P D).obj p)
          ((orbitValue P D hD p).functor.obj 0 0 y)).obj s)) := by
  let π := SuperVec.fermionLine k
  obtain ⟨ν⟩ := SuperVec.nonempty_fermionLine_tensor_iso_unit k
  let N := (centralAct (superSections P D) (upstairs P D hD y)).obj π
  have hN : orbitTurn P D hD N = (-1 : k) • 𝟙 N := by
    refine (orbitTurn_act P D hD π).trans ((congrArg _ (parity_fermionLine k)).trans ?_)
    exact (Functor.map_smul _ _ _).trans (congrArg _ (CategoryTheory.Functor.map_id _ _))
  have hN' : Nonempty (N ≫ N ≅ 𝟙 _) :=
    ⟨actMul (superSections P D) (upstairs P D hD y) π π ≪≫
      (centralAct (superSections P D) (upstairs P D hD y)).mapIso ν ≪≫
        (centralActUnit (superSections P D) (upstairs P D hD y)).symm⟩
  have hF := isFiniteSemisimpleTwoCategory_orbitFamily P D hD
  obtain ⟨(g : x ⟶ y), (g' : x ⟶ y), s, r, s', r', e⟩ := exists_hom_section P
    ((centralDiagram (orbitFamily P D hD) (faithful_orbitFamily P D hD)).hom 0 0)
      (isEquivalence_orbitFamily P D hD) hF hN hN' p h
  have hB : HasFiniteBiproducts (x ⟶ y) := Section.hasFiniteBiproducts _ _ _ fun p =>
    ((hF p).isFiniteSemisimple _ _).1.toHasFiniteBiproducts
  have : HasBinaryBiproducts (x ⟶ y) := hasBinaryBiproducts_of_finite_biproducts _
  have : HasFiniteBiproducts (SuperVec k).1 := VecG.instHasFiniteBiproducts
  have : HasBinaryBiproducts (SuperVec k).1 := hasBinaryBiproducts_of_finite_biproducts _
  let V := ((orbitValue P D hD p).functor.fn 0 0).map x y
  let Y := (superFamily P D).obj p
  let J := centralAct Y ((orbitValue P D hD p).functor.obj 0 0 y)
  let ε : V.obj g ≅ V.obj g ≫ J.obj (𝟙_ _) := (Bicategory.rightUnitor _).symm ≪≫
    Bicategory.whiskerLeftIso (V.obj g) (centralActUnit Y ((orbitValue P D hD p).functor.obj 0 0 y))
  let ε' : V.obj g' ≫ overApp (F := superFamily P D) (faithful_superFamily P D) N p ≅
      V.obj g' ≫ J.obj π :=
    eqToIso (congrArg (V.obj g' ≫ ·) (overApp_centralAct (F := superFamily P D)
      (faithful_superFamily P D) π p))
  refine ⟨g ⊞ g', 𝟙_ _ ⊞ π, nonempty_retract_comp (sum_iso_eq_id ε ε' e)
    ((Retract.mk biprod.inl biprod.fst biprod.inl_fst).map V)
    ((Retract.mk biprod.inr biprod.snd biprod.inr_snd).map V) (j := J.map biprod.inl)
    (q := J.map biprod.fst) (j' := J.map biprod.inr) (q' := J.map biprod.snd) ?_ ?_ ?_ ?_⟩
  · rw [← J.map_comp, biprod.inl_fst, J.map_id]
  · rw [← J.map_comp, biprod.inr_snd, J.map_id]
  · rw [← J.map_comp, biprod.inl_snd, J.map_zero]
  · rw [← J.map_comp, biprod.inr_fst, J.map_zero]

/-- **The values of coherent sections over the orbits are base changes.** -/
theorem isBaseChange_orbitValue : IsBaseChange (t := (P.fiber.obj p).functor)
    (Y := (superFamily P D).obj p) (orbitValue P D hD p) where
  bijective {i j x y} f g {a s} ε hε := by
    obtain rfl := Subsingleton.elim i 0
    obtain rfl := Subsingleton.elim j 0
    exact coefficientMap_orbitValue_bijective P D hD f g p ε hε
  exists_retract {i j x y} h := by
    obtain rfl := Subsingleton.elim i 0
    obtain rfl := Subsingleton.elim j 0
    exact exists_retract_orbitValue P D hD p h
  generates i j := by
    obtain rfl := Subsingleton.elim i 0
    obtain rfl := Subsingleton.elim j 0
    exact generates_section P _ (isEquivalence_orbitFamily P D hD)
      (isFiniteSemisimpleTwoCategory_orbitFamily P D hD) ((Orbits.proj P.parity).obj p)

end FurtherProofs.MultifusionClassification
