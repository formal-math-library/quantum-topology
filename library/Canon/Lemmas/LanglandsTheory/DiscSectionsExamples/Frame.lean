import Canon.LanglandsStatement.SatakeFunctor.DiscSections
import Canon.Lemmas.ClassicalLanglands.SquareRoot.TorsorVectorBundle
import Canon.Lemmas.LanglandsTheory.DiscSectionsExamples.Twist

/-!
# Adjoint sections of a trivialised torsor on a punctured disc

Let `P` be a torsor on a punctured disc with a map `γ` to the group that turns the action into
right multiplication.  Then the adjoint sections of `P` are the functions on the disc with values in
the Lie algebra: the twists by `γ⁻¹` of the vectors of a basis form a basis.  Restriction along maps
that respect `γ` keeps these sections.  A constant function is a section of the trivial torsor
only if the rational points fix its value, whatever the group.

## Main definitions

* `LanglandsTheory.DiscSections.frameSection`: the section of a vector.
* `LanglandsTheory.DiscSections.frameBasis`: the basis of sections of a basis.
* `LanglandsTheory.DiscSections.trivialMap`: trivial torsors restrict to trivial torsors.

## Main results

* `LanglandsTheory.DiscSections.pullback_frameSection`
* `LanglandsTheory.DiscSections.rid_coact_eq_of_constant`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry TensorProduct
  WithConv HopfAlgebra
open ClassicalLanglands hiding associatedBundle
open scoped MonObj

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open LanglandsStatement
open LanglandsStatement.DiscSections (val val_smul globalHom totalMap val_pullback pullback)

namespace LanglandsTheory.DiscSections

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {D D' : PuncturedDiscData X}
  {P : SchemeTorsor (hopfGroup k H) (testScheme (PuncturedDiscData.functionsFunctor.obj D))}
  {P' : SchemeTorsor (hopfGroup k H) (testScheme (PuncturedDiscData.functionsFunctor.obj D'))}

omit [Algebra.FiniteType k H] in
variable (P) in
/-- Invariant functions on the torsor come from the disc. -/
theorem existsUnique_toTotal_of_invariant
    (a : totalSections (testScheme (PuncturedDiscData.functionsFunctor.obj D)).hom P.proj.left ⊤)
    (ha : projMap (H := H) (testScheme (PuncturedDiscData.functionsFunctor.obj D)).hom
        P.proj.left ⊤ a =
      actMap (testScheme (PuncturedDiscData.functionsFunctor.obj D)).hom P.proj.left P.schemeAct
        P.schemeAct_proj ⊤ a) :
    ∃! r, (P.proj.left.app ⊤).hom r = a :=
  (isTorsorAction_of_schemeTorsor P P.schemeAct rfl P.schemeAct_proj).existsUnique_toTotal ⊤ a ha

variable (γ : P.tot ⟶ hopfGroup k H)
  (hγ : P.act ≫ γ = fst P.tot (hopfGroup k H) ≫ γ * snd P.tot (hopfGroup k H))

/-- The inverse of the coordinate. -/
abbrev coordinateInv : WithConv (H →ₐ[k]
    totalSections (testScheme (PuncturedDiscData.functionsFunctor.obj D)).hom P.proj.left ⊤) :=
  pointInverse (toConv (coordinateMap P γ))

/-- The section that is the vector `v` where the coordinate is the unit. -/
def frameSection (v : adjointComodule k H) : DiscSections D P :=
  ⟨coefficientTwist (adjointComodule k H) (coordinateInv γ) (1 ⊗ₜ[k] v),
    (coefficientTwist_mem_iff _ _ _ P.schemeAct P.schemeAct_proj ⊤
      (groupMap_mul_actMap_coordinateInv P hγ) _).2 (by simp)⟩

/-- The value of the section of a vector. -/
theorem val_frameSection (v : adjointComodule k H) :
    (frameSection γ hγ v).val =
      coefficientTwist (adjointComodule k H) (coordinateInv γ) (1 ⊗ₜ[k] v) :=
  rfl

variable {I : Type*} [Fintype I]

/-- A combination of the sections of vectors is the twist of a function from the disc. -/
theorem val_sum_smul_frameSection (c : I → PuncturedDiscData.functionsFunctor.obj D)
    (b : I → adjointComodule k H) :
    (∑ i, c i • frameSection γ hγ (b i)).val =
      coefficientTwist (adjointComodule k H) (coordinateInv γ)
        (∑ i, (show totalSections (testScheme (PuncturedDiscData.functionsFunctor.obj D)).hom
          P.proj.left ⊤ from (P.proj.left.app ⊤).hom (globalHom D (c i))) ⊗ₜ[k] b i) := by
  have hsum : ∀ (t : Finset I) (s : I → DiscSections D P),
      (∑ i ∈ t, s i).val = ∑ i ∈ t, (s i).val := fun t s => by
    classical
    induction t using Finset.induction_on with
    | empty => rfl
    | insert a t ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
      rfl
  rw [hsum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [val_smul, val_frameSection, ← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]

/-- **The sections of the vectors of a basis give each section in exactly one way.** -/
theorem bijective_linearCombination_frameSection
    (b : Module.Basis I k (adjointComodule k H)) :
    Function.Bijective fun c : I → PuncturedDiscData.functionsFunctor.obj D =>
      ∑ i, c i • frameSection γ hγ (b i) := by
  classical
  let S := testScheme (PuncturedDiscData.functionsFunctor.obj D)
  let A := totalSections S.hom P.proj.left ⊤
  let Φ := TensorProduct.equivFinsuppOfBasisRight (M := A) b
  have hglob : Function.Bijective (globalHom D) :=
    ConcreteCategory.bijective_of_isIso
      (Scheme.ΓSpecIso (CommRingCat.of (PuncturedDiscData.functionsFunctor.obj D))).inv
  have hrec : ∀ (c : I → A) (j), Φ (∑ i, c i ⊗ₜ[k] b i) j = c j := fun c j => by
    simp [Φ, Finsupp.single_apply, eq_comm]
  constructor
  · intro c c' h
    have h' := congrArg val h
    simp only [val_sum_smul_frameSection] at h'
    funext j
    refine hglob.1 ((existsUnique_toTotal_of_invariant P
      ((P.proj.left.app ⊤).hom (globalHom D (c' j)))
      (actMap_app _ _ P.schemeAct P.schemeAct_proj ⊤ _).symm).unique ?_ rfl)
    have e := congrArg (fun z => Φ z j) ((bijective_coefficientTwist _ _).1 h')
    simp only [hrec] at e
    exact e
  · intro s
    obtain ⟨z, hz⟩ := (bijective_coefficientTwist (adjointComodule k H) (coordinateInv γ)).2 s.val
    have hinv := (coefficientTwist_mem_iff _ _ _ P.schemeAct P.schemeAct_proj ⊤
      (groupMap_mul_actMap_coordinateInv P hγ) z).1 (by rw [hz]; exact s.2)
    have hcoord : ∀ i, projMap (H := H) S.hom P.proj.left ⊤ (Φ z i) =
        actMap S.hom P.proj.left P.schemeAct P.schemeAct_proj ⊤ (Φ z i) := fun i => by
      have h := congrArg (fun w => TensorProduct.equivFinsuppOfBasisRight b w i) hinv
      simp only [coords_rTensor] at h
      exact h
    choose r hr using fun i => (existsUnique_toTotal_of_invariant P (Φ z i) (hcoord i)).exists
    choose c hc using fun i => hglob.2 (r i)
    refine ⟨c, LanglandsStatement.DiscSections.ext ?_⟩
    dsimp only
    rw [val_sum_smul_frameSection]
    refine Eq.trans (congrArg _ (Φ.injective (Finsupp.ext fun j => ?_))) hz
    rw [hrec, hc, hr]

/-- **The adjoint sections of a trivialised torsor are functions on the disc with values in the Lie
algebra**: the sections of a basis are a basis. -/
def frameBasis (b : Module.Basis I k (adjointComodule k H)) :
    Module.Basis I (PuncturedDiscData.functionsFunctor.obj D) (DiscSections D P) :=
  .ofEquivFun (LinearEquiv.ofBijective
    (Fintype.linearCombination (PuncturedDiscData.functionsFunctor.obj D)
      fun i => frameSection γ hγ (b i))
    (bijective_linearCombination_frameSection γ hγ b)).symm

/-- The basis vectors are the sections of the basis. -/
theorem frameBasis_apply (b : Module.Basis I k (adjointComodule k H)) (i : I) :
    frameBasis γ hγ b i = frameSection γ hγ (b i) := by
  classical
  simp [frameBasis, Module.Basis.coe_ofEquivFun, Fintype.linearCombination_apply, Pi.single_apply,
    ite_smul]

/-- Restriction along a map of torsors that respects the coordinates keeps the sections of
vectors. -/
theorem pullback_frameSection {f : D ⟶ D'}
    (e : SchemeTorsor.MapOver (testHom (PuncturedDiscData.functionsFunctor.map f)) P' P)
    {γ' : P'.tot ⟶ hopfGroup k H}
    (hγ' : P'.act ≫ γ' = fst P'.tot (hopfGroup k H) ≫ γ' * snd P'.tot (hopfGroup k H))
    (he : e.hom ≫ γ = γ') (v : adjointComodule k H) :
    pullback f e (frameSection γ hγ v) = frameSection γ' hγ' v := by
  refine LanglandsStatement.DiscSections.ext ?_
  rw [val_pullback, val_frameSection, val_frameSection, coefficientTwist_natural,
    LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, map_one, comp_pointInverse]
  have h : (totalMap e).comp (coordinateMap P γ) = coordinateMap P' γ' := AlgHom.ext fun x => by
    change totalMap e (overMap γ.left ((Over.w γ).trans (Over.w P.proj).symm) le_top
        (toSpecSections H x)) =
      overMap γ'.left ((Over.w γ').trans (Over.w P'.proj).symm) le_top (toSpecSections H x)
    exact overMap_overMap (hg' := ((congrArg (_ ≫ ·) (Over.w P.proj)).trans
      (Over.w e.hom)).trans (Over.w P'.proj).symm) (congrArg CommaMorphism.left he) _
  rw [show (totalMap e).comp (toConv (coordinateMap P γ)).ofConv = coordinateMap P' γ' from h]

section Trivial

variable [Flat (hopfGroup k H).hom] [LocallyOfFinitePresentation (hopfGroup k H).hom]

variable (H D) in
/-- The trivial torsor on the disc. -/
abbrev trivialTorsor :
    SchemeTorsor (hopfGroup k H) (testScheme (PuncturedDiscData.functionsFunctor.obj D)) :=
  SchemeTorsor.trivial (hopfGroup k H) (testScheme (PuncturedDiscData.functionsFunctor.obj D))

omit [Algebra.FiniteType k H] in
/-- The second projection turns the action into right multiplication. -/
theorem act_snd_trivialTorsor :
    (trivialTorsor H D).act ≫ snd _ (hopfGroup k H) =
      fst (trivialTorsor H D).tot (hopfGroup k H) ≫ snd _ (hopfGroup k H) *
        snd (trivialTorsor H D).tot (hopfGroup k H) :=
  CartesianMonoidalCategory.lift_snd _ _

omit [Algebra.FiniteType k H] in
/-- The action on the trivial torsor commutes with restriction. -/
theorem act_trivialMap (f : D ⟶ D') :
    (trivialTorsor H D').act ≫
        CartesianMonoidalCategory.lift
            (fst _ (hopfGroup k H) ≫ testHom (PuncturedDiscData.functionsFunctor.map f))
          (snd _ (hopfGroup k H)) =
      CartesianMonoidalCategory.lift (fst (trivialTorsor H D').tot (hopfGroup k H) ≫
          CartesianMonoidalCategory.lift
            (fst _ (hopfGroup k H) ≫ testHom (PuncturedDiscData.functionsFunctor.map f))
            (snd _ (hopfGroup k H)))
        (snd (trivialTorsor H D').tot (hopfGroup k H)) ≫ (trivialTorsor H D).act := by
  change CartesianMonoidalCategory.lift _ _ ≫ _ = _ ≫ CartesianMonoidalCategory.lift _ _
  apply CartesianMonoidalCategory.hom_ext <;> simp [MonObj.comp_mul] <;> rfl

variable (H) in
/-- The trivial torsor restricts to the trivial torsor. -/
def trivialMap (f : D ⟶ D') :
    SchemeTorsor.MapOver (testHom (PuncturedDiscData.functionsFunctor.map f))
      (trivialTorsor H D') (trivialTorsor H D) where
  hom := CartesianMonoidalCategory.lift
    (fst _ _ ≫ testHom (PuncturedDiscData.functionsFunctor.map f)) (snd _ _)
  isPullback := isPullback_map_fst (testHom (PuncturedDiscData.functionsFunctor.map f)) _
  act_hom := act_trivialMap f

/-- Restriction of trivial torsors keeps the sections of vectors. -/
theorem pullback_trivialMap_frameSection (f : D ⟶ D') (v : adjointComodule k H) :
    pullback f (trivialMap H f) (frameSection (snd _ _) act_snd_trivialTorsor v) =
      frameSection (snd _ _) act_snd_trivialTorsor v :=
  pullback_frameSection _ _ _ _ (CartesianMonoidalCategory.lift_snd _ _) v

/-- **A constant section of the trivial torsor has a value fixed by the rational points.** -/
theorem rid_coact_eq_of_constant [Nontrivial (PuncturedDiscData.functionsFunctor.obj D)]
    (s : DiscSections D (trivialTorsor H D)) (v : adjointComodule k H) (hs : s.val = 1 ⊗ₜ[k] v)
    (g : WithConv (H →ₐ[k] k)) :
    TensorProduct.rid k (adjointComodule k H)
      (g.ofConv.toLinearMap.lTensor (adjointComodule k H) ((adjointComodule k H).coact v)) = v := by
  classical
  let P := trivialTorsor H D
  let S := testScheme (PuncturedDiscData.functionsFunctor.obj D)
  let γ : P.tot ⟶ hopfGroup k H := snd _ _
  let b := Module.finBasis k (adjointComodule k H)
  obtain ⟨c, hc⟩ := (bijective_linearCombination_frameSection γ act_snd_trivialTorsor b).2 s
  have h1 := (congrArg val hc).trans hs
  dsimp only at h1
  rw [val_sum_smul_frameSection] at h1
  replace h1 := congrArg
    (coefficientTwist (adjointComodule k H) (toConv (coordinateMap P γ))) h1
  rw [coefficientTwist_mul, mul_pointInverse, coefficientTwist_one, LinearMap.id_apply] at h1
  -- evaluation at a rational point of the group
  let pt (x : WithConv (H →ₐ[k] k)) : S ⟶ hopfGroup k H :=
    globalPointsEquiv S (toConv ((Algebra.ofId k _).comp x.ofConv))
  let σ (x : WithConv (H →ₐ[k] k)) : S ⟶ P.tot := CartesianMonoidalCategory.lift (𝟙 S) (pt x)
  let ev (x : WithConv (H →ₐ[k] k)) : totalSections S.hom P.proj.left ⊤ →ₐ[k] globalFunctions S :=
    overMap (σ x).left ((congrArg (_ ≫ ·) (Over.w P.proj)).trans (Over.w (σ x))) le_top
  have hbase : ∀ x r, ev x ((P.proj.left.app ⊤).hom r) = r := fun x r => by
    have e : (σ x ≫ P.proj).left.appTop = 𝟙 _ := by
      rw [show σ x ≫ P.proj = 𝟙 S from CartesianMonoidalCategory.lift_fst _ _, Over.id_left,
        Scheme.Hom.id_appTop]
    rw [Over.comp_left, Scheme.Hom.comp_appTop] at e
    refine Eq.trans ?_ (congrArg (fun ψ => ψ.hom r) e)
    have h : (σ x).left.appTop = (σ x).left.appLE ⊤ ⊤ le_top := by
      rw [Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE]
      rfl
    rw [h]
    rfl
  have hcoord : ∀ x, (ev x).comp (coordinateMap P γ) = (Algebra.ofId k _).comp x.ofConv := by
    intro x
    refine congrArg WithConv.ofConv ((globalPointsEquiv (H := H) S).injective
      (a₁ := toConv _) (a₂ := toConv _) ?_)
    have h := comp_globalPointsEquiv (σ x ≫ γ) (toConv (toSpecSections (k := k) H))
    rw [globalPointsEquiv_toSpecSections, Category.comp_id] at h
    refine Eq.trans (congrArg (fun y => globalPointsEquiv S (toConv y)) (AlgHom.ext fun y => ?_))
      (h.symm.trans (CartesianMonoidalCategory.lift_snd _ _))
    change ev x (overMap γ.left ((Over.w γ).trans (Over.w P.proj).symm) le_top
        (toSpecSections H y)) = globalMap (σ x ≫ γ) (toSpecSections H y)
    exact overMap_overMap rfl _
  have key : ∀ x : WithConv (H →ₐ[k] k),
      coefficientTwist (adjointComodule k H) (toConv ((Algebra.ofId k _).comp x.ofConv))
          ((1 : globalFunctions S) ⊗ₜ[k] v) =
        ∑ i, (show globalFunctions S from globalHom D (c i)) ⊗ₜ[k] b i := fun x => by
    have h := congrArg ((ev x).toLinearMap.rTensor (adjointComodule k H)) h1
    rw [map_sum, coefficientTwist_natural, LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply,
      map_one] at h
    rw [← hcoord x]
    exact h.symm.trans (Finset.sum_congr rfl fun i _ =>
      (LinearMap.rTensor_tmul _ _ _ _).trans (congrArg (· ⊗ₜ[k] _) (hbase x _)))
  have hv : ∀ x : WithConv (H →ₐ[k] k),
      coefficientTwist (adjointComodule k H) (toConv ((Algebra.ofId k _).comp x.ofConv))
          ((1 : globalFunctions S) ⊗ₜ[k] v) =
        (1 : globalFunctions S) ⊗ₜ[k] TensorProduct.rid k (adjointComodule k H)
          (x.ofConv.toLinearMap.lTensor (adjointComodule k H)
            ((adjointComodule k H).coact v)) := fun x => by
    rw [coefficientTwist_tmul, one_smul]
    generalize (adjointComodule k H).coact v = z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add y y' hy hy' => simp only [map_add, TensorProduct.tmul_add, hy, hy']
    | tmul w y => simp [Algebra.algebraMap_eq_smul_one]
  have hone := ((hv g).symm.trans ((key g).trans (key 1).symm))
  rw [show (toConv ((Algebra.ofId k (globalFunctions S)).comp
      (1 : WithConv (H →ₐ[k] k)).ofConv)) = 1 from
      ofConv_injective (AlgHom.ext fun _ => (Algebra.ofId k _).commutes _),
    coefficientTwist_one, LinearMap.id_apply] at hone
  have : Nontrivial (globalFunctions S) :=
    (Scheme.ΓSpecIso (CommRingCat.of (PuncturedDiscData.functionsFunctor.obj D))
      ).commRingCatIsoToRingEquiv.toRingHom.domain_nontrivial
  refine b.ext_elem fun i => (algebraMap k (globalFunctions S)).injective ?_
  simpa [Algebra.algebraMap_eq_smul_one,
    TensorProduct.equivFinsuppOfBasisRight_apply_tmul_apply] using
    congrArg (fun z => TensorProduct.equivFinsuppOfBasisRight b z i) hone

end Trivial

end LanglandsTheory.DiscSections
