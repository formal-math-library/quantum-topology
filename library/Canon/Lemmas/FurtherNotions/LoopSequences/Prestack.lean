import Canon.Lemmas.DerivedGeometry.Laft.GermPrestack
import Canon.Lemmas.DerivedGeometry.Laft.UniquePoints
import Canon.Lemmas.FurtherNotions.AffineLine.TruncationClasses
import Canon.Lemmas.FurtherNotions.DerivedAlgebras.FunctorPrestackLaft
import Canon.Lemmas.FurtherNotions.FilteredAlgebras.TruncatedValues
import Canon.Lemmas.FurtherNotions.LoopSequences.Stages

/-!
# A prestack that ordinary algebras do not see

To an animated algebra attach the sequences of classes of loops in its space of elements, where
constant loops are not distinguished.  They depend on the homotopy up to degree one, so they form a
convergent prestack, and over a `0`-truncated algebra there is only one.

## Main definitions

* `FurtherNotions.LoopSequences.loops`: the classes of loops in a space.
* `FurtherNotions.LoopSequences.loopPrestack k`: the prestack of sequences of loops.

## Main results

* `FurtherNotions.LoopSequences.isConvergent_nerveElements`: elements of an invariant of low degree.
* `FurtherNotions.LoopSequences.loopPrestack.isConvergent`
* `FurtherNotions.LoopSequences.loopPrestack.existsUnique_fibre`: one point over `0`-truncated algebras.
-/

universe u

open CategoryTheory Simplicial SimplicialCategory MonoidalCategory CartesianMonoidalCategory
  Opposite SSet InfinityCat DerivedGeometry
open FurtherTheory.AnimatedEquivalence (animatedValue)

noncomputable section

namespace FurtherNotions.LoopSequences

open animatedAlgebras DerivedAlgebras

/-! ### Loops -/

/-- A class is constant if its image under a map that is injective on classes is. -/
theorem isConstantClass_of_map {m : ℕ} {X Y : InfinityCat.Kan.{u}} {f : X ⟶ Y}
    (hf : Function.Injective ((homotopyClassesFunctor (sphere.{u} m)).map f))
    {c : (homotopyClassesFunctor (sphere.{u} m)).obj X}
    (h : IsConstantClass ((homotopyClassesFunctor (sphere.{u} m)).map f c)) :
    IsConstantClass c := by
  obtain ⟨a, ha⟩ := h
  refine ⟨evaluateClass (basePoint.{u} m) c, hf ?_⟩
  have h₁ := congrArg (evaluateClass (basePoint.{u} m)) ha
  have h₂ := ConcreteCategory.congr_hom ((evaluateClasses (basePoint.{u} m)).naturality f) c
  have h₃ := constantClass_map (sphere.{u} m) f.hom (evaluateClass (basePoint.{u} m) c)
  rw [DiscreteValues.evaluateClass_constantClass] at h₁
  exact h₃.symm.trans ((congrArg (constantClass _) (h₁.trans h₂).symm).trans ha)

/-- Two classes of loops agree, or both are constant. -/
def loopSetoid (X : InfinityCat.Kan.{u}) :
    Setoid ((homotopyClassesFunctor (sphere.{u} 1)).obj X) where
  r c c' := c = c' ∨ IsConstantClass c ∧ IsConstantClass c'
  iseqv :=
    { refl := fun _ => Or.inl rfl
      symm := fun h => h.imp Eq.symm And.symm
      trans := by
        rintro _ _ _ (rfl | h) (rfl | h')
        exacts [Or.inl rfl, Or.inr h', Or.inr h, Or.inr ⟨h.1, h'.2⟩] }

/-- The classes of loops in a space, where constant loops are not distinguished. -/
def loops : InfinityCat.Kan.{u} ⥤ Type u where
  obj X := Quotient (loopSetoid X)
  map f := ↾(Quotient.map ((homotopyClassesFunctor (sphere.{u} 1)).map f) fun _ _ h =>
    h.imp (congrArg _) fun hc => ⟨hc.1.map f, hc.2.map f⟩)
  map_id X := by
    ext q
    induction q using Quotient.inductionOn with
    | h c => exact congrArg (Quotient.mk _) (Functor.map_id_apply (homotopyClassesFunctor _) _ c)
  map_comp f g := by
    ext q
    induction q using Quotient.inductionOn with
    | h c =>
      exact congrArg (Quotient.mk _) (Functor.map_comp_apply (homotopyClassesFunctor _) f g c)

/-- Loops depend on maps only up to homotopy. -/
theorem isConstantOnEdges_loops : CoherentNerve.IsConstantOnEdges loops.{u} := by
  intro X Y e
  ext q
  induction q using Quotient.inductionOn with
  | h c =>
    exact congrArg (fun g => (Quotient.mk _ (g c) : loops.obj Y))
      (isConstantOnEdges_homotopyClassesFunctor (sphere.{u} 1) e)

/-- A map that is bijective on classes of loops is so when constant loops are not distinguished. -/
theorem bijective_loops {X Y : InfinityCat.Kan.{u}} {f : X ⟶ Y}
    (hf : Function.Bijective ((homotopyClassesFunctor (sphere.{u} 1)).map f)) :
    Function.Bijective (loops.map f) := by
  refine ⟨fun q q' => ?_, fun q => ?_⟩
  · refine Quotient.inductionOn₂ q q' fun c c' h => Quotient.sound ?_
    exact (Quotient.exact h).imp (fun e => hf.1 e) fun hc =>
      ⟨isConstantClass_of_map hf.1 hc.1, isConstantClass_of_map hf.1 hc.2⟩
  · induction q using Quotient.inductionOn with
    | h c =>
      obtain ⟨c, rfl⟩ := hf.2 c
      exact ⟨Quotient.mk _ c, rfl⟩

/-- Where evaluation of classes of loops is injective, all loops are constant. -/
theorem subsingleton_loops {X : InfinityCat.Kan.{u}}
    (h : Function.Injective (evaluateClass (basePoint.{u} 1) (X := X.obj))) :
    Subsingleton (loops.obj X) := by
  have hc : ∀ c : (homotopyClassesFunctor (sphere.{u} 1)).obj X, IsConstantClass c := fun c =>
    ⟨_, h (DiscreteValues.evaluateClass_constantClass (basePoint.{u} 1) (evaluateClass _ c))⟩
  exact ⟨fun q q' => Quotient.inductionOn₂ q q' fun c c' => Quotient.sound (Or.inr ⟨hc c, hc c'⟩)⟩

/-! ### Convergence -/

variable {k : Type u} [CommRing k]

/-- The elements of a functor along an invariant that does not change under truncation in high
degrees form a convergent prestack. -/
theorem isConvergent_nerveElements {B : Type (u + 1)} [Category.{u} B]
    (r : animatedAlgebras k ⟶ nerve B) (F : B ⥤ Type (u + 1)) (N : ℕ)
    (hr : ∀ {A A' : (animatedAlgebras k) _⦋0⦌} (e : SSet.Edge A A'),
      (∀ i ≤ N, Function.Bijective (homotopyGroupMap i e.edge (Fin.zero_le (1 : Fin 2)))) →
        IsIso (baseHom r e)) :
    Prestack.IsConvergent (⟨nerveElements r F, leftFibrations_elementsOver r F⟩ : Prestack k) :=
  fun T hT => by
  rw [isLocalAlong_iff_isEquivalence_precomp]
  refine isEquivalence_precomp_elementsOver_of_cone r F towerInclusion T rfl _ towerEdgeTo
    (fun _ _ f => nonempty_compStruct_towerEdgeTo f) fun s hs => ?_
  let o (n : ℕ) : nerve (AsSmall.{u + 1} ℕᵒᵖ) _⦋0⦌ := nerveEquiv.symm (AsSmall.up.obj (op n))
  let ρ := fun l => baseHom r ((towerEdgeTo (towerInclusion.app _ l)).map T)
  have hρ : ∀ n, N ≤ n → Function.Bijective (F.map (ρ (o n))) := fun n hn =>
    have : IsIso (ρ (o n)) := hr _ fun i hi => (hT n).2 i (hi.trans hn)
    (isIso_iff_bijective _).1 inferInstance
  have hf : ∀ {m n : ℕ}, m ≤ n → ∃ f : SSet.Edge (o n) (o m), ∀ a, F.map (baseHom r
      ((f.map towerInclusion).map T)) (F.map (ρ (o n)) a) = F.map (ρ (o m)) a := fun {m n} h => by
    let f : SSet.Edge (o n) (o m) := nerve.edgeMk (AsSmall.up.map (homOfLE h).op)
    obtain ⟨t⟩ := nonempty_compStruct_towerEdgeTo (f.map towerInclusion)
    exact ⟨f, fun a => (Functor.map_comp_apply F _ _ a).symm.trans
      (congrArg (fun φ => F.map φ a) (nerve.homEquiv_comp ((t.map T).map r)))⟩
  obtain ⟨a, ha⟩ := (hρ N le_rfl).2 (s (o N))
  refine ⟨a, nerveEquiv.symm.surjective.forall.2 fun ⟨⟨n⟩⟩ => ?_,
    fun a' ha' => (hρ N le_rfl).1 ((ha' _).trans ha.symm)⟩
  change F.map (ρ (o n)) a = s (o n)
  rcases le_total n N with h | h
  · obtain ⟨f, hf⟩ := hf h
    rw [← hf, ha, hs]
  · obtain ⟨f, hf⟩ := hf h
    obtain ⟨b, hb⟩ := (hρ n h).2 (s (o n))
    have : b = a := (hρ N le_rfl).1 (by rw [ha, ← hf, hb, hs])
    rw [← this, hb]

/-! ### The prestack -/

variable (k) in
/-- The loops in the elements of an animated algebra. -/
def loopMap : animatedAlgebras k ⟶ nerve (Type u) :=
  animatedValue k ⟨1⟩ ≫ invariantMap isConstantOnEdges_loops

variable (k) in
/-- The prestack whose points over an animated algebra are the sequences of loops in it. -/
def loopPrestack : Prestack k :=
  ⟨nerveElements (loopMap k) sequences, leftFibrations_elementsOver _ _⟩

namespace loopPrestack

/-- The space of elements of an animated algebra. -/
abbrev elementSpace (A : (animatedAlgebras k) _⦋0⦌) : InfinityCat.Kan.{u} :=
  (show EnrichedFunctor SSet (SimplicialThickening (ULift.{u} (Fin 1))) InfinityCat.Kan.{u} from
    (animatedValue k ⟨1⟩).app (op ⦋0⦌) A).obj ⟨⟨0⟩⟩

/-- An animated algebra has elements. -/
theorem nonempty_elementSpace (A : (animatedAlgebras k) _⦋0⦌) :
    Nonempty ((elementSpace A).obj _⦋0⦌) := by
  have h := congrArg (fun v : SSet.infinityCategoryOfSpaces.{u} _⦋0⦌ =>
    (show EnrichedFunctor SSet (SimplicialThickening (ULift.{u} (Fin 1))) InfinityCat.Kan.{u}
      from v).obj ⟨⟨0⟩⟩) (vertexOf_value A)
  change value A ⟨1⟩ = elementSpace A at h
  rw [← h, ← kanObj_simplexValues]
  exact ⟨(π₀.mk_surjective (X := (kanObj (simplexValues A) ((0 : Fin 1),
    op (⟨1⟩ : PolynomialAlgebraCat k))).obj) (0 : (piZeroChain A).obj (0 : Fin 1))).choose⟩

/-- Over a `0`-truncated algebra there is exactly one point. -/
theorem existsUnique_fibre {A : (animatedAlgebras k) _⦋0⦌} (hA : IsTruncated 0 A) :
    ∃! y : (loopPrestack k).points _⦋0⦌, (loopPrestack k).proj.app _ y = A := by
  have hs : Subsingleton (loops.obj (elementSpace A)) := subsingleton_loops
    (injective_evaluateClass_of_isTruncated hA
      (KanNerveConstColimit.eq_vertexOf _).symm Nat.zero_lt_one)
  obtain ⟨x⟩ := nonempty_elementSpace A
  let c : loops.obj (elementSpace A) := Quotient.mk _ (classOf _ (SSet.const x))
  refine ⟨elementsOverVertex (loopMap k) sequences A ⟨↾fun _ => c⟩,
    hom_elementsOverVertex (loopMap k) sequences A _, fun y hy => ?_⟩
  obtain ⟨s, rfl⟩ := exists_eq_elementsOverVertex (loopMap k) sequences y hy
  exact congrArg (elementsOverVertex (loopMap k) sequences A)
    (ULift.ext _ _ (ConcreteCategory.hom_ext _ _ fun i => hs.elim _ _))

/-- An edge that is bijective on homotopy groups up to degree one is invertible on loops. -/
theorem isIso_baseHom {A A' : (animatedAlgebras k) _⦋0⦌} (e : SSet.Edge A A')
    (he : ∀ i ≤ 1, Function.Bijective (homotopyGroupMap i e.edge (Fin.zero_le (1 : Fin 2)))) :
    IsIso (baseHom (loopMap k) e) := by
  have hc : LanglandsSpectral.ClassesIso 1 e.edge :=
    (LanglandsSpectral.classesIso_iff_bijective 1 e.edge
      (bijective_piZeroChain_map e.edge _ (he 0 zero_le_one))).2 (he 1 le_rfl)
  obtain ⟨m, hm, -⟩ := exists_kanHom (simplexValues e.edge) (variableStep (k := k))
  let E := (nerve.edgeMk (AsSmall.up.map (variableStep (k := k)))).map
    (simplexValues e.edge ≫ invariantMap isConstantOnEdges_loops)
  have hE : IsIso (nerve.homEquiv E) := by
    refine (isIso_iff_bijective _).2 ?_
    rw [show nerve.homEquiv E = _ from hm _ isConstantOnEdges_loops]
    refine bijective_loops ?_
    rw [← hm _ (isProductInvariant_homotopyClassesFunctor _).constant]
    exact hc.bijective
  refine (isInvertibleEdge_iff_isIso_homEquiv (e.map (loopMap k))).1 (isInvertibleEdge_of_edge_eq
    ?_ ((isInvertibleEdge_iff_isIso_homEquiv E).2 hE))
  exact congrArg ((invariantMap isConstantOnEdges_loops).app _)
    (simplexValues_variableStep e.edge)

variable (k) in
/-- The prestack of sequences of loops is convergent. -/
theorem isConvergent : Prestack.IsConvergent (loopPrestack k) :=
  isConvergent_nerveElements (loopMap k) sequences 1 isIso_baseHom

variable (k) in
/-- The prestack of sequences of loops preserves filtered colimits of `0`-truncated algebras. -/
theorem preserves_zero : Prestack.PreservesFilteredColimitsOfTruncated 0 (loopPrestack k) :=
  fun _ _ _ h _ _ => IsDiscreteLeftFibration.isWeakEquivalence_start
    (isDiscreteLeftFibration_nerveElements (loopMap k) sequences) (h ≫ (truncated 0).ι) (fun v =>
      existsUnique_fibre ((InfinityCat.vertex_mem_fullSubcomplex_iff _).1 (h.app _ v).2)) _

end loopPrestack

end FurtherNotions.LoopSequences
