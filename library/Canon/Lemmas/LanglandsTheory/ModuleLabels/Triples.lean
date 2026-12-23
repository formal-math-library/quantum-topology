import Canon.LanglandsStatement.LocalSystemPoints.ModuleIdentity
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.MonoCommas
import Canon.Lemmas.LanglandsTheory.SpectralFibration.SupportTriples

/-!
# Triples over tuples whose output is the module

Every point of the curve counts at the module, whatever the labels. So over a family of tuples with
module output a triple of a point, an arrow of algebras and a point of the curve gives a triple
with constant operation, and forgetting the change of operation retracts all triples onto these,
up to a homotopy over constant algebras that keeps the point.

## Main definitions and results

* `LanglandsTheory.ModuleLabels.HasModuleOutput`: the families of tuples with module output.
* `LanglandsTheory.ModuleLabels.toTriples`, `ofTriples`: the two maps.
* `LanglandsTheory.ModuleLabels.exists_deformation`: the homotopy.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory
  CartesianMonoidalCategory DerivedGeometry InfinityCat LanglandsStatement SSet
  SSet.ArrowRetraction
open LanglandsTheory.SpectralFibration (Triples tripleAlgebras supportPoints tupleChains
  tupleOperations supportPoints_π tupleChains_algebras tupleChains_operations triples_hom_ext
  tupleArrow_ext exists_tupleArrow exists_triples tripleArrow_start tripleEnd_hom pairPointFunctor)

noncomputable section

namespace LanglandsTheory.ModuleLabels

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {K M : SSet.{u + 1}}

/-- Every tuple of the family has the module as output. -/
def HasModuleOutput (σ : K ⟶ (heckeTuples X).left) : Prop :=
  ∀ v : K _⦋0⦌, outputSlot (nerveEquiv ((σ ≫ tupleChains X).app _ v)).1.1 = .module

/-- A family pulled back from one with module output has module output. -/
theorem HasModuleOutput.comp {σ : K ⟶ (heckeTuples X).left} (hσ : HasModuleOutput σ)
    (c : M ⟶ K) : HasModuleOutput (c ≫ σ) := fun v => hσ (c.app _ v)

/-- The operation of the chain of a tuple is that of the tuple. -/
theorem operation_eq {a : M ⟶ (heckeTuples X).left} {f : M ⟶ nerve HeckeOperation.{u}}
    (h : a ≫ (heckeTuples X).hom ≫ fst _ _ = f) (m : M _⦋0⦌) :
    (nerveEquiv ((a ≫ tupleChains X).app _ m)).1.1 = nerveEquiv (f.app _ m) := by
  have e : (a ≫ tupleChains X) ≫ tupleOperations X = f := by
    rw [Category.assoc, tupleChains_operations, h]
  exact congrArg (fun g : M ⟶ nerve HeckeOperation.{u} => nerveEquiv (g.app _ m)) e

/-- A family with constant operation of module output has module output. -/
theorem HasModuleOutput.of_const {σ : K ⟶ (heckeTuples X).left} {ρ : HeckeOperation.{u}}
    (hρ : outputSlot ρ = .module)
    (h : σ ≫ (heckeTuples X).hom ≫ fst _ _ = SSet.const (nerveEquiv.symm ρ)) :
    HasModuleOutput σ := fun v => by
  have e : (nerveEquiv ((σ ≫ tupleChains X).app _ v)).1.1 = ρ :=
    (operation_eq h v).trans (nerveEquiv.apply_symm_apply ρ)
  rw [e]
  exact hρ

/-- At the module a tuple forms a pair with every point of the curve over its algebra. -/
theorem exists_moduleSupport (c : (heckeTupleFunctor X).Elements)
    (hc : outputSlot c.1.1 = .module)
    (z : ((Scheme.schemePoints (CommRingCat.of k)).obj X).Elements) (hz : z.1 = c.1.2) :
    ∃ e : (heckePairFunctor X).Elements, heckeSupportProperty X e ∧
      (NatTrans.mapElements (heckePairTuple X)).obj e = c ∧ (pairPointFunctor X).obj e = z := by
  obtain ⟨R, p⟩ := z
  subst hz
  exact ⟨⟨c.1, ⟨(c.2.down, p)⟩⟩, slotSupports_module X _ hc _ _, rfl, rfl⟩

variable (X) in
/-- The points of the curve of the de Rham stack. -/
abbrev curvePoints : (schemeDeRham X).points ⟶
    nerve ((Scheme.schemePoints (CommRingCat.of k)).obj X).Elements :=
  (DerivedGeometry.fibreProduct _ _).ι ≫ fst _ _

/-- Maps into the de Rham stack with the same points and algebras are equal. -/
theorem deRham_hom_ext {f g : M ⟶ (schemeDeRham X).points}
    (h : f ≫ curvePoints X = g ≫ curvePoints X)
    (h' : f ≫ (schemeDeRham X).proj = g ≫ (schemeDeRham X).proj) : f = g :=
  (cancel_mono (DerivedGeometry.fibreProduct _ _).ι).1 (CartesianMonoidalCategory.hom_ext _ _
    ((Category.assoc _ _ _).trans (h.trans (Category.assoc _ _ _).symm))
    ((Category.assoc _ _ _).trans (h'.trans (Category.assoc _ _ _).symm)))

variable (X) in
/-- The points of the curve lie over the reduced algebras. -/
theorem curvePoints_π :
    curvePoints X ≫ nerveMap (CategoryOfElements.π _) =
      (schemeDeRham X).proj ≫ animatedAlgebras.reducedPiZero k :=
  NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun z => z.2)

/-- The triples of the de Rham stack over the algebras of a family of tuples. -/
abbrev CurveTriples (σ : K ⟶ (heckeTuples X).left) : SSet.{u + 1} :=
  arrowTriples (σ ≫ heckeTuples.toAlgebras X) (schemeDeRham X).obj.hom

/-- The operations of the starts of triples, constant along their arrows. -/
abbrev startOperations (σ : K ⟶ (heckeTuples X).left) (x : M ⟶ K) :
    M ⊗ Δ[1] ⟶ nerve HeckeOperation.{u} :=
  fst _ _ ≫ (x ≫ σ) ≫ (heckeTuples X).hom ≫ fst _ _

variable {σ : K ⟶ (heckeTuples X).left}

/-- Maps into triples with the same points, constant operations, the same arrows of algebras and
the same points of the curve are equal. -/
theorem hom_ext_of_const {a b : M ⟶ Triples σ}
    (h₁ : a ≫ triplePoint σ _ = b ≫ triplePoint σ _)
    (ha : toHomotopy (a ≫ tripleArrow σ _) ≫ (heckeTuples X).hom ≫ fst _ _ =
      startOperations σ (a ≫ triplePoint σ _))
    (hb : toHomotopy (b ≫ tripleArrow σ _) ≫ (heckeTuples X).hom ≫ fst _ _ =
      startOperations σ (b ≫ triplePoint σ _))
    (h₂ : toHomotopy (a ≫ tripleArrow σ _) ≫ (heckeTuples X).hom ≫ snd _ _ =
      toHomotopy (b ≫ tripleArrow σ _) ≫ (heckeTuples X).hom ≫ snd _ _)
    (h₃ : a ≫ tripleEnd σ _ ≫ supportPoints X = b ≫ tripleEnd σ _ ≫ supportPoints X) :
    a = b := by
  refine triples_hom_ext h₁ (tupleArrow_ext ?_ (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)) h₃
  · exact (Category.assoc _ _ _).trans ((congrArg (a ≫ ·) (triplePoint_comp σ _)).symm.trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ σ) h₁).trans ((Category.assoc _ _ _).trans
        ((congrArg (b ≫ ·) (triplePoint_comp σ _)).trans (Category.assoc _ _ _).symm)))))
  · rw [Category.assoc, Category.assoc, ha, hb, h₁]
  · rw [Category.assoc, Category.assoc, h₂]

/-- Over tuples with module output the triples of the de Rham stack give triples with constant
operation. -/
theorem exists_toTriples (hσ : HasModuleOutput σ) :
    ∃ T : CurveTriples σ ⟶ Triples σ, T ≫ triplePoint σ _ = triplePoint _ _ ∧
      toHomotopy (T ≫ tripleArrow σ _) ≫ (heckeTuples X).hom =
        lift (startOperations σ (triplePoint _ _)) (toHomotopy (tripleArrow _ _)) ∧
      T ≫ tripleEnd σ _ ≫ supportPoints X = tripleEnd _ _ ≫ curvePoints X := by
  let x := triplePoint (σ ≫ heckeTuples.toAlgebras X) (schemeDeRham X).obj.hom
  let a := tripleArrow (σ ≫ heckeTuples.toAlgebras X) (schemeDeRham X).obj.hom
  obtain ⟨r, hrs, hrg⟩ := exists_tupleArrow (x ≫ σ) (lift (startOperations σ x) (toHomotopy a)) (by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, Category.assoc ι₀, lift_fst, ι₀_fst_assoc, Category.assoc]
    · rw [Category.assoc, Category.assoc ι₀, lift_snd, ← comp_source, ← triplePoint_comp]
      simp only [x, heckeTuples.toAlgebras, Category.assoc])
  have hop : (r ≫ target _) ≫ (heckeTuples X).hom ≫ fst _ _ =
      (x ≫ σ) ≫ (heckeTuples X).hom ≫ fst _ _ := by
    rw [comp_target, Category.assoc, reassoc_of% hrg, lift_fst, ι₁_fst_assoc]
  have halg : (r ≫ target _) ≫ (heckeTuples X).hom ≫ snd _ _ =
      tripleEnd _ _ ≫ (schemeDeRham X).proj := by
    rw [comp_target, Category.assoc, reassoc_of% hrg, lift_snd, ← comp_target, tripleArrow_comp]
  let z := tripleEnd (σ ≫ heckeTuples.toAlgebras X) (schemeDeRham X).obj.hom ≫ curvePoints X
  have hz : z ≫ nerveMap (CategoryOfElements.π _) =
      (r ≫ target _) ≫ tupleChains X ≫ SpectralFibration.tupleAlgebras X := by
    rw [Category.assoc, curvePoints_π, tupleChains_algebras, ← reassoc_of% halg]
    simp only [Category.assoc]
  obtain ⟨T, hT₁, hT₂, hT₃⟩ := exists_triples σ x r hrs.symm z hz (fun m =>
    exists_moduleSupport _ (by
      have e := (operation_eq hop m).trans (operation_eq (a := x ≫ σ) rfl m).symm
      rw [e]
      exact hσ.comp x m) _
      (congrArg (fun g : CurveTriples σ ⟶ nerve (CommAlgCat.{u} k) => nerveEquiv (g.app _ m)) hz))
  exact ⟨T, hT₁, by rw [hT₂]; exact hrg, hT₃⟩

/-- The triples of the de Rham stack among those over tuples with module output. -/
def toTriples (hσ : HasModuleOutput σ) : CurveTriples σ ⟶ Triples σ :=
  (exists_toTriples hσ).choose

variable (hσ : HasModuleOutput σ)

/-- They keep the points. -/
theorem toTriples_point : toTriples hσ ≫ triplePoint σ _ = triplePoint _ _ :=
  (exists_toTriples hσ).choose_spec.1

/-- Their operations are constant. -/
theorem toTriples_operations :
    toHomotopy (toTriples hσ ≫ tripleArrow σ _) ≫ (heckeTuples X).hom ≫ fst _ _ =
      startOperations σ (triplePoint _ _) := by
  rw [toTriples, reassoc_of% (exists_toTriples hσ).choose_spec.2.1, lift_fst]

/-- Their arrows of algebras are the given ones. -/
theorem toTriples_algebras :
    toHomotopy (toTriples hσ ≫ tripleArrow σ _) ≫ (heckeTuples X).hom ≫ snd _ _ =
      toHomotopy (tripleArrow (σ ≫ heckeTuples.toAlgebras X) (schemeDeRham X).obj.hom) := by
  rw [toTriples, reassoc_of% (exists_toTriples hσ).choose_spec.2.1, lift_snd]

/-- Their ends are the points of the curve. -/
theorem toTriples_end :
    toTriples hσ ≫ tripleEnd σ _ ≫ supportPoints X = tripleEnd _ _ ≫ curvePoints X :=
  (exists_toTriples hσ).choose_spec.2.2

/-- Their ends lie over the ends of the given arrows. -/
theorem toTriples_end_algebras :
    toTriples hσ ≫ tripleEnd σ _ ≫ (heckeSupport X).hom ≫ heckeTuples.toAlgebras X =
      arrowTriples.hom (σ ≫ heckeTuples.toAlgebras X) (schemeDeRham X).obj.hom := by
  rw [← Category.assoc (tripleEnd σ _), tripleEnd_hom, Category.assoc, ← ι₁_comp_assoc,
    ← Category.assoc (_ ▷ _), ← toHomotopy_comp, toTriples_algebras, ← comp_target]
  exact tripleArrow_comp _ _

variable (σ) in
/-- The point of the curve of a triple, over the algebra at the end of its arrow. -/
theorem exists_curvePoint :
    ∃ ν : Triples σ ⟶ (schemeDeRham X).points,
      ν ≫ curvePoints X = tripleEnd _ (heckeSupport X).hom ≫ supportPoints X ∧
      ν ≫ (schemeDeRham X).proj =
        tripleEnd _ (heckeSupport X).hom ≫ (heckeSupport X).hom ≫ heckeTuples.toAlgebras X := by
  let a := tripleEnd σ (heckeSupport X).hom
  have e : (a ≫ supportPoints X) ≫ nerveMap (CategoryOfElements.π _) =
      (a ≫ (heckeSupport X).hom ≫ heckeTuples.toAlgebras X) ≫
        animatedAlgebras.reducedPiZero k := by
    rw [Category.assoc, supportPoints_π, tupleChains_algebras]
    simp only [Category.assoc]
  refine ⟨SSet.Subcomplex.lift (lift (a ≫ supportPoints X)
    (a ≫ (heckeSupport X).hom ≫ heckeTuples.toAlgebras X))
      (by rintro d _ ⟨y, rfl⟩; exact ConcreteCategory.congr_hom (NatTrans.congr_app e d) y),
    ?_, ?_⟩
  · exact (SSet.Subcomplex.lift_ι_assoc _ _ _).trans (lift_fst _ _)
  · exact (SSet.Subcomplex.lift_ι_assoc _ _ _).trans (lift_snd _ _)

variable (σ) in
/-- **Forgetting the change of operation**: the triple of the de Rham stack of the curve. -/
def ofTriples : Triples σ ⟶ CurveTriples σ :=
  triplesLift _ _ (triplePoint _ _)
    (tripleArrow _ _ ≫ (ihom (Δ[1] : SSet.{u + 1})).map (heckeTuples.toAlgebras X))
    (exists_curvePoint σ).choose
    (((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ heckeTuples.toAlgebras X)
        (triplePoint_comp σ _)).trans (Category.assoc _ _ _))).trans
      ((congrArg (tripleArrow _ _ ≫ ·) (ihom_map_comp_source _)).symm.trans
        (Category.assoc _ _ _).symm))
    ((Category.assoc _ _ _).trans ((congrArg (tripleArrow _ _ ≫ ·) (ihom_map_comp_target _)).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ heckeTuples.toAlgebras X)
        (tripleArrow_comp _ _)).trans ((Category.assoc _ _ _).trans
          (exists_curvePoint σ).choose_spec.2.symm)))))

variable (σ) in
/-- The retraction keeps the points. -/
theorem ofTriples_point : ofTriples σ ≫ triplePoint _ _ = triplePoint σ _ :=
  triplesLift_point _ _ _ _ _ _ _

variable (σ) in
/-- The retraction keeps the arrows of algebras. -/
theorem ofTriples_arrow :
    toHomotopy (ofTriples σ ≫ tripleArrow _ _) = tripleAlgebras σ := by
  rw [ofTriples, triplesLift_arrow, toHomotopy_comp_ihom_map]

variable (σ) in
/-- The retraction keeps the points of the curve. -/
theorem ofTriples_end :
    ofTriples σ ≫ tripleEnd _ _ ≫ curvePoints X = tripleEnd σ _ ≫ supportPoints X := by
  rw [ofTriples, triplesLift_end_assoc, (exists_curvePoint σ).choose_spec.1]

/-- It retracts the inclusion. -/
theorem toTriples_ofTriples : toTriples hσ ≫ ofTriples σ = 𝟙 _ := by
  refine triples_ext ?_ (toHomotopy_injective ?_) (deRham_hom_ext ?_ ?_)
  · rw [Category.assoc, ofTriples_point, toTriples_point, Category.id_comp]
  · rw [Category.assoc, toHomotopy_comp, ofTriples_arrow, Category.id_comp,
      ← Category.assoc (_ ▷ _), ← toHomotopy_comp, toTriples_algebras]
  · simp only [Category.assoc, Category.id_comp]
    rw [ofTriples_end, toTriples_end]
  · simp only [Category.assoc, Category.id_comp]
    rw [ofTriples, triplesLift_end_assoc, (exists_curvePoint σ).choose_spec.2,
      toTriples_end_algebras]

/-- The composite keeps the points. -/
theorem ofTo_point : (ofTriples σ ≫ toTriples hσ) ≫ triplePoint σ _ = triplePoint σ _ := by
  rw [Category.assoc, toTriples_point, ofTriples_point]

/-- The composite forgets the change of operation. -/
theorem ofTo_arrow :
    toHomotopy ((ofTriples σ ≫ toTriples hσ) ≫ tripleArrow σ _) ≫ (heckeTuples X).hom =
      lift (startOperations σ (triplePoint σ _)) (tripleAlgebras σ) := by
  rw [Category.assoc, toHomotopy_comp, Category.assoc]
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, Category.assoc, lift_fst, toTriples_operations]
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (whiskerRight_fst _ _)).trans
      ((Category.assoc _ _ _).trans (congrArg (fst _ _ ≫ ·) ?_)))
    refine (Category.assoc _ _ _).symm.trans (congrArg (fun g : Triples σ ⟶ (heckeTuples X).left =>
      g ≫ (heckeTuples X).hom ≫ fst _ _) ?_)
    exact (Category.assoc _ _ _).symm.trans (congrArg (fun g => g ≫ σ) (ofTriples_point σ))
  · simp only [Category.assoc, lift_snd]
    rw [toTriples_algebras, ← toHomotopy_comp, ofTriples_arrow]

/-- The composite keeps the points of the curve. -/
theorem ofTo_end :
    (ofTriples σ ≫ toTriples hσ) ≫ tripleEnd σ _ ≫ supportPoints X =
      tripleEnd σ _ ≫ supportPoints X := by
  rw [Category.assoc, toTriples_end, ofTriples_end]

/-- A triple of constant operation is that of its point of the curve. -/
theorem comp_ofTo_of_const (P : M ⟶ Triples σ)
    (h : toHomotopy (P ≫ tripleArrow σ _) ≫ (heckeTuples X).hom ≫ fst _ _ =
      startOperations σ (P ≫ triplePoint σ _)) :
    P ≫ ofTriples σ ≫ toTriples hσ = P := by
  have hp : (P ≫ ofTriples σ ≫ toTriples hσ) ≫ triplePoint σ _ = P ≫ triplePoint σ _ := by
    rw [Category.assoc, ofTo_point]
  refine hom_ext_of_const hp ?_ h ?_ ?_
  · rw [hp, Category.assoc P, toHomotopy_comp, Category.assoc,
      ← Category.assoc (toHomotopy _) (heckeTuples X).hom, ofTo_arrow hσ, lift_fst, startOperations,
      startOperations, ← Category.assoc (_ ▷ _), whiskerRight_fst]
    simp only [Category.assoc]
  · rw [Category.assoc P, toHomotopy_comp, toHomotopy_comp P, Category.assoc,
      ← Category.assoc (toHomotopy _) (heckeTuples X).hom, ofTo_arrow hσ, lift_snd]
    simp only [Category.assoc]
  · rw [Category.assoc, ofTo_end]

/-- **The triples over tuples with module output deform onto those of the de Rham stack**, over
constant algebras and keeping the point, and keeping those triples. -/
theorem exists_deformation :
    ∃ Φ : Triples σ ⊗ Δ[1] ⟶ Triples σ,
      ι₀ ≫ Φ = ofTriples σ ≫ toTriples hσ ∧ ι₁ ≫ Φ = 𝟙 _ ∧
      Φ ≫ tripleEnd σ _ ≫ (heckeSupport X).hom ≫ heckeTuples.toAlgebras X =
        fst _ _ ≫ tripleEnd σ _ ≫ (heckeSupport X).hom ≫ heckeTuples.toAlgebras X ∧
      Φ ≫ triplePoint σ _ = fst _ _ ≫ triplePoint σ _ ∧
      (toTriples hσ ▷ Δ[1] ≫ Φ) ≫ ofTriples σ ≫ toTriples hσ = toTriples hσ ▷ Δ[1] ≫ Φ := by
  obtain ⟨Φ, h₀, h₁, hend, hpoint, hop⟩ := SpectralFibration.exists_transfer_homotopy
    σ (ofTriples σ ≫ toTriples hσ) (ofTo_point hσ) (ofTo_arrow hσ) (ofTo_end hσ)
  refine ⟨Φ, h₀, h₁, hend, hpoint, comp_ofTo_of_const hσ _ ?_⟩
  rw [Category.assoc, toHomotopy_comp, Category.assoc, hop, ← Category.assoc (_ ▷ Δ[1]),
    MonoidalCategory.associator_naturality_left, Category.assoc, ← whisker_exchange_assoc,
    ← Category.assoc (_ ▷ Δ[1]), ← toHomotopy_comp, toTriples_operations]
  simp only [startOperations, Category.assoc, hpoint, whiskerLeft_fst_assoc,
    whiskerRight_fst_assoc, associator_hom_fst_assoc]
  rw [reassoc_of% (toTriples_point hσ)]

end LanglandsTheory.ModuleLabels

end
