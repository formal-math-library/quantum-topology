import Canon.Bridge.Proofs.HigherCat.Completion.Replacement
import Canon.CobordismLow.Powers.Proofs.Continuous
import Canon.Lemmas.CobordismLow.DimensionOne.ComponentRetract
import Canon.Lemmas.HigherCat.PiComponents
import Canon.Lemmas.HigherFusion.GappedBoundary.ObjectSub
import Canon.Lemmas.HigherFusion.GappedBoundary.PositiveBord
import Canon.Lemmas.HigherFusion.GappedBoundary.ResolutionInjective

/-!
# The framed bordisms of positive dimension are symmetric monoidal

The levels of the framed bordisms of positive dimension are not Kan complexes, so they become a
symmetric monoidal 3-fold Segal space only after a Kan replacement. The continuous framed bordisms
have Kan levels; their part on the path component of the unit is symmetric monoidal and receives a
levelwise weak equivalence from the framed bordisms of positive dimension.

## Main definitions

* `HigherFusion.unitComponent e`: the objects in the path component of the unit.
* `HigherFusion.positiveBordUnit`: the inclusion in the Kan replacement.

## Main results

* `HigherFusion.isSymmetricMonoidal_unitPart`: the part on the path component of the unit.
* `HigherFusion.isSymmetricMonoidal_kanReplacement_positiveBord`: the Kan replacement is symmetric
  monoidal.
* `HigherFusion.isWeakEquivalence_toUnit_kanReplacement_positiveBord`: its objects form a weakly
  contractible space.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace HigherBord
  Supplements CobordismLow CobordismLow.DualLink CartesianMonoidalCategory

universe w

namespace HigherFusion

section Unit

variable {n : ℕ} {A : SegalGamma ⥤ NUpleSimplicialSpace.{w} (n + 1)} (e : (A.obj (0 : ℕ)).Obj)

/-- The objects in the path component of a unit. -/
def unitComponent : Set (A.obj (1 : ℕ)).Obj :=
  {x | SSet.π₀.mk x = SSet.π₀.mk (objMap (A.map (SegalGamma.unitHom (1 : ℕ))) e)}

/-- The part of a symmetric monoidal higher category on the path component of the unit is symmetric
monoidal. -/
theorem isSymmetricMonoidal_unitPart (hA : IsSymmetricMonoidal A)
    (kA : ∀ m K, SSet.KanComplex ((A.obj m).obj K)) :
    IsSymmetricMonoidal (subGamma A (unitComponent e) Set.univ) := by
  have hmap {m m' : SegalGamma} (g : m ⟶ m') {x y : (A.obj m).Obj}
      (h : SSet.π₀.mk x = SSet.π₀.mk y) :
      SSet.π₀.mk (objMap (A.map g) x) = SSet.π₀.mk (objMap (A.map g) y) :=
    congrArg (SSet.mapπ₀ ((A.map g).app (op (zeroIndex (n + 1))))) h
  have hseg {m : ℕ} {x y : (A.obj m).Obj}
      (h : ∀ β : Fin m, SSet.π₀.mk (objMap (A.map (SegalGamma.segalMorphism m β)) x) =
        SSet.π₀.mk (objMap (A.map (SegalGamma.segalMorphism m β)) y)) :
      SSet.π₀.mk x = SSet.π₀.mk y := by
    refine (hA.2 m (op (zeroIndex (n + 1)))).bijective_mapπ₀.1 ?_
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk]
    refine π₀_mk_eq_of_forall_pi_π fun β => ?_
    simp only [← NatTrans.comp_app_apply, Limits.Pi.lift_π]
    exact h β
  refine ObjectSub.isSymmetricMonoidal A _ (fun a b h ha => h.symm.trans ha) hA kA
    (fun e' => hmap _ (hseg fun β => β.elim0)) fun t h₀ h₁ => ?_
  have hunit {m : ℕ} (g : @Quiver.Hom SegalGamma _ m (1 : ℕ)) :
      objMap (A.map g) (objMap (A.map (SegalGamma.unitHom m)) e) =
        objMap (A.map (SegalGamma.unitHom (1 : ℕ))) e := by
    have h : SegalGamma.unitHom m ≫ g = SegalGamma.unitHom (1 : ℕ) :=
      SegalGamma.hom_ext fun j => by
        obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
        exact (SegalGamma.unitHom m ≫ g).hom.map_point
    rw [← h, A.map_comp]
    rfl
  refine (hmap gammaFold (hseg (y := objMap (A.map (SegalGamma.unitHom (2 : ℕ))) e)
    fun β => ?_)).trans (congrArg SSet.π₀.mk (hunit gammaFold))
  rw [hunit]
  fin_cases β
  exacts [h₀, h₁]

end Unit

section Restrict

variable {n : ℕ} {A C : SegalGamma ⥤ NUpleSimplicialSpace.{w} (n + 1)} (f : A ⟶ C)
  {p : Set (A.obj (1 : ℕ)).Obj} {q : Set (C.obj (1 : ℕ)).Obj}

/-- A levelwise weak equivalence restricts to one between the part of its target on a class of
objects closed under paths and the part of its source on the preimage of this class. -/
theorem exists_subGamma_hom (hpq : ∀ x, x ∈ p ↔ objMap (f.app (1 : ℕ)) x ∈ q)
    (hq : ∀ a b, SSet.π₀.mk a = SSet.π₀.mk b → a ∈ q → b ∈ q)
    (a : ∀ m K, (((subGamma A p Set.univ).obj m).obj K) _⦋0⦌)
    (hf : ∀ m K, IsWeakEquivalence ((f.app m).app K)) :
    ∃ g : subGamma A p Set.univ ⟶ subGamma C q Set.univ,
      g ≫ subGamma.ι C q Set.univ = subGamma.ι A p Set.univ ≫ f ∧
        ∀ m K, IsWeakEquivalence ((g.app m).app K) := by
  have hp : ∀ x y, SSet.π₀.mk x = SSet.π₀.mk y → x ∈ p → y ∈ p := fun x y h hx =>
    (hpq y).2 (hq _ _ (congrArg (SSet.mapπ₀ ((f.app (1 : ℕ)).app (op (zeroIndex (n + 1))))) h)
      ((hpq x).1 hx))
  have hmem : ∀ m K (z : ((A.obj m).obj K) _⦋0⦌),
      ((f.app m).app K).app (op ⦋0⦌) z ∈
          Set.range ((((subGamma.ι C q Set.univ).app m).app K).app (op ⦋0⦌)) ↔
        z ∈ Set.range ((((subGamma.ι A p Set.univ).app m).app K).app (op ⦋0⦌)) := fun m K z => by
    rw [ObjectSub.mem_range_ι_iff, ObjectSub.mem_range_ι_iff]
    refine forall_congr' fun v => forall_congr' fun g => ?_
    rw [hpq]
    have h₁ := congrArg (fun φ => φ.app (op ⦋0⦌) z) ((f.app m).naturality v.op)
    have h₂ := congrArg (fun φ => objMap φ (((A.obj m).map v.op).app (op ⦋0⦌) z)) (f.naturality g)
    exact iff_of_eq (congrArg (· ∈ q) ((congrArg (objMap (C.map g)) h₁.symm).trans h₂.symm))
  have hA := ObjectSub.isComponentInclusion_ι A p hp
  have hC := ObjectSub.isComponentInclusion_ι C q hq
  obtain ⟨g, hg⟩ := exists_hom_lift hC (subGamma.ι A p Set.univ ≫ f)
    fun m K b => (hmem m K _).2 ⟨b, rfl⟩
  refine ⟨g, hg, fun m K => (hA m K).isWeakEquivalence_restrict (hC m K)
    (congrArg (fun φ : subGamma A p Set.univ ⟶ C => (φ.app m).app K) hg)
    (fun z => (hmem m K z).1) (a m K) (hf m K)⟩

end Restrict

section Bordisms

/-- The image of the empty tuple in the continuous framed bordisms. -/
noncomputable abbrev continuousEmpty : ((continuousBord 3).obj (0 : ℕ)).Obj :=
  objMap ((framedComparison 3).app (0 : ℕ)) (PBordStrGamma.empty _ _ 3 3 0)

/-- A framed bordism is an object of the framed bordisms of positive dimension exactly when it lies
over the path component of the unit of the continuous framed bordisms. -/
theorem eq_empty_iff_mem_unitComponent
    (x : NUpleSimplicialSpace.Obj ((PBordFrGamma 3 3).obj (1 : ℕ))) :
    (x.1.2 = fun _ => ∅) ↔
      objMap ((framedComparison 3).app (1 : ℕ)) x ∈ unitComponent continuousEmpty := by
  let u : NUpleSimplicialSpace.Obj ((PBordFrGamma 3 3).obj (1 : ℕ)) :=
    objMap ((PBordFrGamma 3 3).map (SegalGamma.unitHom (1 : ℕ))) (PBordStrGamma.empty _ _ 3 3 0)
  have hu : u.1.2 = fun _ => ∅ := funext fun j => Set.iUnion_of_empty _
  have hcu : objMap ((framedComparison 3).app (1 : ℕ)) u =
      objMap ((continuousBord 3).map (SegalGamma.unitHom (1 : ℕ))) continuousEmpty :=
    congrArg (fun φ => objMap φ (PBordStrGamma.empty _ _ 3 3 0))
      ((framedComparison 3).naturality (SegalGamma.unitHom (1 : ℕ)))
  rw [unitComponent, Set.mem_ofPred_eq, ← hcu]
  constructor
  · intro hx
    let φ := PBordStrGamma.emptyMap (EuclideanSpace ℝ (Fin 3))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 3))) 3 1 (op (zeroIndex 3))
    have hφ (z : NUpleSimplicialSpace.Obj ((PBordFrGamma 3 3).obj (1 : ℕ)))
        (hz : z.1.2 = fun _ => ∅) : φ.app (op ⦋0⦌) z.1.1 = z := Subtype.ext (Prod.ext rfl hz.symm)
    have hI : SSet.π₀.mk (X := (IntN 3).obj (op (zeroIndex 3))) x.1.1 = SSet.π₀.mk u.1.1 :=
      (IntN.isWeakEquivalence_toUnit 3 _).bijective_mapπ₀.1 rfl
    rw [← hφ x hx, ← hφ u hu]
    exact congrArg (SSet.mapπ₀ (φ ≫ ((framedComparison 3).app (1 : ℕ)).app _)) hI
  · intro h
    have h' : SSet.π₀.mk x = SSet.π₀.mk u :=
      (isWeakEquivalence_framedComparison_app 3 (1 : ℕ) (op (zeroIndex 3))).bijective_mapπ₀.1 h
    exact funext fun β => (PBordStrGamma.eq_empty_iff_of_π₀_mk_eq h' β).2 (congrFun hu β)

/-- The inclusion of the framed bordisms of positive dimension in their Kan replacement. -/
noncomputable def positiveBordUnit :
    positiveBord ⟶ positiveBord ⋙ (Functor.whiskeringRight _ _ _).obj kanReplacement :=
  Functor.whiskerLeft positiveBord ((Functor.whiskeringRight _ _ _).map kanReplacementUnit)

/-- The inclusion in the Kan replacement is injective. -/
theorem mono_positiveBordUnit_app (m : SegalGamma) (K : (Fin 3 → SimplexCategory)ᵒᵖ) :
    Mono ((positiveBordUnit.app m).app K) :=
  mono_of_anodyneExtensions (anodyneExtensions_kanReplacementUnit_app _)

/-- The inclusion in the Kan replacement is a levelwise weak equivalence. -/
theorem isWeakEquivalence_positiveBordUnit_app (m : SegalGamma)
    (K : (Fin 3 → SimplexCategory)ᵒᵖ) : IsWeakEquivalence ((positiveBordUnit.app m).app K) :=
  isWeakEquivalence_kanReplacementUnit_app _

/-- **The framed bordisms of positive dimension are symmetric monoidal**: their Kan replacement is a
symmetric monoidal 3-fold Segal space. -/
theorem isSymmetricMonoidal_kanReplacement_positiveBord :
    IsSymmetricMonoidal (positiveBord ⋙ (Functor.whiskeringRight _ _ _).obj kanReplacement) := by
  have hC := isSymmetricMonoidal_continuousBord 3
  have kC : ∀ m K, SSet.KanComplex (((continuousBord 3).obj m).obj K) :=
    fun m => (hC.1 m).kanComplex_level
  have hq : ∀ a b, SSet.π₀.mk a = SSet.π₀.mk b → a ∈ unitComponent continuousEmpty →
      b ∈ unitComponent continuousEmpty := fun a b h ha => h.symm.trans ha
  obtain ⟨g, -, hg⟩ := exists_subGamma_hom (framedComparison 3) eq_empty_iff_mem_unitComponent hq
    (fun m K => ⟨_, emptySimplex_mem_positiveBord fun i => IntSimplex.unitFamily _ _⟩)
    (isWeakEquivalence_framedComparison_app 3)
  refine (isSymmetricMonoidal_iff_of_common_source positiveBordUnit g
    isWeakEquivalence_positiveBordUnit_app hg
    (fun _ _ => kanComplex_kanReplacement_obj _) fun m K => ?_).2
    (isSymmetricMonoidal_unitPart _ hC kC)
  have := kC m K
  exact (ObjectSub.isComponentInclusion_ι _ _ hq m K).kanComplex

/-- The Kan replacement of the framed bordisms of positive dimension has a weakly contractible space
of objects, at every level of the remaining directions. -/
theorem isWeakEquivalence_toUnit_kanReplacement_positiveBord (m : SegalGamma)
    (K : (Fin 2 → SimplexCategory)ᵒᵖ) : IsWeakEquivalence (toUnit
      ((NUpleSimplicialSpace.curry
        ((positiveBord ⋙ (Functor.whiskeringRight _ _ _).obj kanReplacement).obj m) _⦋0⦌).obj K)) :=
  .of_comp_left (isWeakEquivalence_positiveBordUnit_app m _)
    (isWeakEquivalence_toUnit_positiveBord m K : IsWeakEquivalence (_ ≫ toUnit _))

end Bordisms

end HigherFusion
