import Canon.LanglandsStatement.DetLine
import Canon.LanglandsStatement.GlobalCut
import Canon.LanglandsStatement.SatakeFunctor.DiscSections
import Canon.LanglandsStatement.StackLine
import Canon.Lemmas.ClassicalLanglands.BunG.Charts.Affine
import Canon.Lemmas.ClassicalLanglands.BunG.Frames.RowsExtension
import Canon.Lemmas.ClassicalLanglands.SchemeTorsor.BaseChange
import Canon.Lemmas.LanglandsSpectral.HK.RootLines.TopPowerHom
import Canon.Lemmas.LanglandsStatement.SurfaceBundles.NormalMap
import Canon.Lemmas.MainEquivalence.Separated.CentralTranslation
import Canon.Lemmas.FurtherNotions.EllipticCurve.ProjectiveLine
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Bundles.EvaluationRank
import Canon.RingTheory.HopfAlgebra.PointDerivation
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

/-!
# The line of a character at a rational point

A character of a commutative group gives a line on the stack of bundles: the functions on the fibre
at a rational point that the group multiplies by it.  Automorphisms of bundles act on it by the
character, so it is not trivial.  The group of signs over the rationals has no Lie algebra, and such
a character.

## Main definitions

* `LanglandsStatement.SurfaceBundles.fibreLine x hc`: the line.
* `LanglandsStatement.SurfaceBundles.signs`: the functions on the group of signs.

## Main results

* `LanglandsStatement.SurfaceBundles.exists_line`: a line on the stack of bundles of signs on a
  surface that is not trivial.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory Opposite
open ClassicalLanglands BeilinsonDrinfeldGrassmannian
open HopfAlgebra (AffineTorsor)
open scoped TensorProduct KaehlerDifferential

namespace LanglandsStatement.SurfaceBundles

section Fibre

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FinitePresentation k H]
  {X : Over (Spec (CommRingCat.of k))} (x : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ X)

/-- The constant section at a rational point. -/
abbrev constantSection (R : CommAlgCat.{u} k) :
    (Spec (CommRingCat.of R)).asOver (Spec (CommRingCat.of k)) ⟶
      X ⊗ (algSpec (CommRingCat.of k)).obj (op R) :=
  lift (toUnit _ ≫ x) (𝟙 _)

/-- Constant sections are natural. -/
theorem comp_lift_toUnit {S T : Over (Spec (CommRingCat.of k))} (f : T ⟶ S) :
    f ≫ lift (toUnit S ≫ x) (𝟙 S) = lift (toUnit T ≫ x) (𝟙 T) ≫ X ◁ f := by
  apply CartesianMonoidalCategory.hom_ext <;> simp

/-- A bundle restricted to a rational point, by its functions. -/
structure Fibre (b : BunPoint X (hopfGroup k H)) where
  /-- The functions. -/
  torsor : AffineTorsor k H b.algebra
  /-- The map to the bundle. -/
  map : torsor.torsor.tot ⟶ b.torsor.tot
  isBaseChange : IsBaseChange torsor.torsor b.torsor (constantSection x b.algebra) map

/-- Each bundle has a restriction. -/
theorem nonempty_fibre (b : BunPoint X (hopfGroup k H)) : Nonempty (Fibre x b) := by
  obtain ⟨T, ⟨e⟩⟩ := AffineTorsor.exists_torsor_iso
    (b.torsor.pullback (constantSection x b.algebra))
  have h := (isBaseChange_hom e.hom).comp (isBaseChange_pullbackFst b.torsor _)
  rw [Category.id_comp] at h
  exact ⟨⟨T, _, h⟩⟩

variable {x} {a b d : BunPoint X (hopfGroup k H)}

/-- Maps of bundles restrict to the fibres. -/
theorem Fibre.existsUnique_hom (A : Fibre x a) (B : Fibre x b) (m : a ⟶ b) :
    ∃! f : AffineTorsor.Hom m.map.hom A.torsor B.torsor,
      f.specMap ≫ A.map = B.map ≫ m.torsor.hom := by
  have hm : IsBaseChange b.torsor a.torsor (X ◁ algHomEquivSpec m.map.hom) m.torsor.hom :=
    ⟨m.torsor.isPullback, m.torsor.act_hom⟩
  have w : algHomEquivSpec m.map.hom ≫ constantSection x a.algebra =
      constantSection x b.algebra ≫ X ◁ algHomEquivSpec m.map.hom :=
    comp_lift_toUnit x (algHomEquivSpec m.map.hom)
  obtain ⟨q, hq, e⟩ := A.isBaseChange.exists_lift (B.isBaseChange.comp hm) _ w
  obtain ⟨f, rfl, -⟩ := AffineTorsor.existsUnique_hom q hq.isPullback.w hq.act
  exact ⟨f, e, fun f' hf' => AffineTorsor.Hom.specMap_injective
    (A.isBaseChange.eq_of_comp_eq f'.isBaseChange f.isBaseChange (hf'.trans e.symm))⟩

/-- The restriction of a map of bundles to the fibres. -/
def Fibre.hom (A : Fibre x a) (B : Fibre x b) (m : a ⟶ b) :
    AffineTorsor.Hom m.map.hom A.torsor B.torsor :=
  (A.existsUnique_hom B m).choose

theorem Fibre.hom_map (A : Fibre x a) (B : Fibre x b) (m : a ⟶ b) :
    (A.hom B m).specMap ≫ A.map = B.map ≫ m.torsor.hom :=
  (A.existsUnique_hom B m).choose_spec.1

theorem Fibre.hom_eq (A : Fibre x a) (B : Fibre x b) (m : a ⟶ b)
    {f : AffineTorsor.Hom m.map.hom A.torsor B.torsor}
    (h : f.specMap ≫ A.map = B.map ≫ m.torsor.hom) : A.hom B m = f :=
  (A.existsUnique_hom B m).unique (A.hom_map B m) h

variable {c : Fin 1 → Fin 1 → H}

omit [Algebra.FinitePresentation k H] in
/-- The bundle of a comatrix of size one is a line. -/
theorem invertible_rows {B : Type u} [CommRing B] [Algebra k B] (P : AffineTorsor k H B)
    (hc : FDComod.IsComatrix (k := k) c) : Module.Invertible B (P.rows c) := by
  have : Module.Finite B (P.rows c) := P.isTorsor.finite_equivariantRows hc
  have : Module.Projective B (P.rows c) := P.isTorsor.projective_equivariantRows hc
  have := LanglandsSpectral.invertible_topPower (P.rankAtStalk_rows hc)
  exact Module.Invertible.congr (exteriorPower.oneEquiv B (P.rows c))

omit [Algebra.FinitePresentation k H] in
/-- The sections of the bundle of a comatrix span those over a larger base. -/
theorem span_range_mapRows {B B' : Type u} [CommRing B] [Algebra k B] [CommRing B'] [Algebra k B']
    {φ : B →ₐ[k] B'} {P : AffineTorsor k H B} {P' : AffineTorsor k H B'}
    (f : AffineTorsor.Hom φ P P') (hc : FDComod.IsComatrix (k := k) c) :
    Submodule.span B' (Set.range (f.mapRows (c := c))) = ⊤ := by
  let : Algebra B B' := φ.toRingHom.toAlgebra
  let : Algebra B P' := ((algebraMap B' P').comp φ.toRingHom).toAlgebra
  have : IsScalarTower B B' P' := .of_algebraMap_eq fun _ => rfl
  let g : P.rows c →ₗ[B] P'.rows c :=
    { toFun := f.mapRows
      map_add' := map_add f.mapRows
      map_smul' := fun r v => (f.mapRows_smul r v).trans (Subtype.ext (funext fun j => by
        simp [Algebra.smul_def]
        rfl)) }
  refine top_unique fun y _ => ?_
  obtain ⟨z, rfl⟩ := (f.bijective_liftBaseChange_rows (fun _ => rfl) hc g fun _ => rfl).2 y
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul s v =>
    rw [LinearMap.liftBaseChange_tmul]
    exact Submodule.smul_mem _ s (Submodule.subset_span (Set.mem_range_self v))
  | add z w hz hw => simpa using Submodule.add_mem _ (hz trivial) (hw trivial)

variable (x) in
/-- A choice of restrictions. -/
def fibre (b : BunPoint X (hopfGroup k H)) : Fibre x b := (nonempty_fibre x b).some

variable (x c) in
/-- The functions on the fibre of a bundle that the group multiplies by a character. -/
abbrev fibreModule (b : BunPoint X (hopfGroup k H)) : ModuleCat.{u} b.algebra :=
  ModuleCat.of b.algebra ((fibre x b).torsor.rows c)

variable (c) in
/-- Their maps along maps of bundles. -/
abbrev fibreMap (m : a ⟶ b) : fibreModule x c a →+ fibreModule x c b :=
  ((fibre x a).hom (fibre x b) m).mapRows.toAddMonoidHom

theorem invertible_fibreModule (hc : FDComod.IsComatrix (k := k) c)
    (b : BunPoint X (hopfGroup k H)) : Module.Invertible b.algebra (fibreModule x c b) :=
  invertible_rows (fibre x b).torsor hc

theorem fibreMap_id (b : BunPoint X (hopfGroup k H)) (v : fibreModule x c b) :
    fibreMap c (𝟙 b) v = v := by
  have h : (fibre x b).hom (fibre x b) (𝟙 b) = .id _ := by
    refine (fibre x b).hom_eq _ _ ?_
    exact ((congrArg (· ≫ (fibre x b).map) algHomEquivSpec_id).trans (Category.id_comp _)).trans
      (Category.comp_id (fibre x b).map).symm
  exact Subtype.ext (funext fun j => congrArg (fun f : AffineTorsor.Hom _ _ _ =>
    f.toAlgHom (v.1 j)) h)

theorem fibreMap_comp (m : a ⟶ b) (m' : b ⟶ d) (v : fibreModule x c a) :
    fibreMap c (m ≫ m') v = fibreMap c m' (fibreMap c m v) := by
  have h : (fibre x a).hom (fibre x d) (m ≫ m') =
      ((fibre x b).hom (fibre x d) m').comp ((fibre x a).hom (fibre x b) m) fun _ => rfl := by
    refine (fibre x a).hom_eq _ _ ?_
    refine (congrArg (· ≫ (fibre x a).map) (algHomEquivSpec_comp _ _)).trans ?_
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Fibre.hom_map _ _ m)).trans ?_)
    exact (reassoc_of% (Fibre.hom_map (fibre x b) (fibre x d) m')) m.torsor.hom
  exact Subtype.ext (funext fun j => congrArg (fun f : AffineTorsor.Hom _ _ _ =>
    f.toAlgHom (v.1 j)) h)

variable (x) in
/-- **The line of a character at a rational point**: the functions on the fibre of a bundle that
the group multiplies by the character. -/
def fibreLine (hc : FDComod.IsComatrix (k := k) c) : StackLine (bunStack X (hopfGroup k H)) where
  module b := fibreModule x c b
  invertible b := invertible_fibreModule hc b
  map m := fibreMap c m
  map_smul {a b} m r v := ((fibre x a).hom (fibre x b) m).mapRows_smul r v
  span_range_map {a b} m := span_range_mapRows ((fibre x a).hom (fibre x b) m) hc
  map_id b v := fibreMap_id b v
  map_comp m m' v := fibreMap_comp m m' v

variable (g : H →ₐ[k] k) [IsCommMonObj (hopfGroup k H)]

omit [Algebra.FinitePresentation k H] in
/-- A point of a commutative group is central. -/
theorem isCentralPoint {S : Over (Spec (CommRingCat.of k))} (z : S ⟶ hopfGroup k H) :
    SchemeTorsor.IsCentralPoint z := fun T _ _ =>
  letI : CommMonoid (T ⟶ hopfGroup k H) := Hom.commMonoid
  mul_comm _ _

/-- A rational point of the group as a constant point. -/
abbrev constant (R : CommAlgCat.{u} k) :
    (algSpec (CommRingCat.of k)).obj (op R) ⟶ hopfGroup k H :=
  algHomEquivSpec ((Algebra.ofId k R).comp g)

/-- Translation of a bundle by a rational point of a commutative group. -/
def translation (b : BunPoint X (hopfGroup k H)) : b ⟶ b where
  map := 𝟙 _
  torsor :=
    { hom := (b.torsor.translateBy (isCentralPoint (snd X _ ≫ constant g b.algebra))).hom
      isPullback := SchemeTorsor.isPullback_of_equivariant _ (by simp) (SchemeTorsor.Hom.act_hom _)
      act_hom := SchemeTorsor.Hom.act_hom _ }

/-- Translation of a torsor algebra by a rational point evaluates the coaction. -/
theorem translateBy_hom {R : CommAlgCat.{u} k} (T : AffineTorsor k H R) :
    (T.torsor.translateBy (isCentralPoint (constant g R))).hom =
      algHomEquivSpec (T.isAlgebraCoaction.act (AlgHom.id k T.A)
        (WithConv.toConv ((Algebra.ofId k T.A).comp g))) := by
  refine Eq.trans ?_ (SchemeTorsor.lift_specAct T.isAlgebraCoaction _ _)
  refine congrArg₂ (fun p q => lift p q ≫ SchemeTorsor.specAct T.isAlgebraCoaction)
    algHomEquivSpec_id.symm ?_
  refine (algHomEquivSpec_comp _ _).symm.trans (congrArg _ (AlgHom.ext fun h => ?_))
  exact (IsScalarTower.algebraMap_apply k R T.A (g h)).symm

/-- The restriction of a translation to the fibre. -/
theorem hom_translation (b : BunPoint X (hopfGroup k H)) (F : Fibre x b) (a : F.torsor.A) :
    (F.hom F (translation g b)).toAlgHom a = F.torsor.isAlgebraCoaction.act (AlgHom.id k _)
      (WithConv.toConv ((Algebra.ofId k F.torsor.A).comp g)) a := by
  refine DFunLike.congr_fun (algHomEquivSpec.injective (Eq.trans ?_
    (translateBy_hom g F.torsor))) a
  have h := isBaseChange_hom (F.torsor.torsor.translateBy (isCentralPoint (constant g b.algebra)))
  refine F.isBaseChange.eq_of_comp_eq (g := 𝟙 _)
    (algHomEquivSpec_id (k := k) (A := b.algebra) ▸ (F.hom F (translation g b)).isBaseChange) h ?_
  refine (F.hom_map F (translation g b)).trans ?_
  exact SchemeTorsor.comp_translateBy F.isBaseChange.isPullback.w F.isBaseChange.act
    (isCentralPoint (snd X _ ≫ constant g b.algebra)) (isCentralPoint (constant g b.algebra))
    ((lift_snd_assoc _ _ (constant g b.algebra)).trans (Category.id_comp _)).symm

/-- Translation multiplies the functions of a character by its value. -/
theorem fibreMap_translation (b : BunPoint X (hopfGroup k H)) (v : fibreModule x c b) :
    fibreMap c (translation g b) v = algebraMap k b.algebra (g (c 0 0)) • v := by
  refine Subtype.ext (funext fun j => (hom_translation g b (fibre x b) (v.1 j)).trans ?_)
  rw [RightComodule.IsAlgebraCoaction.act_apply,
    (RightComodule.IsAlgebraCoaction.mem_equivariantRows _ _).1 v.2 j, Subsingleton.elim j 0]
  simp [Algebra.smul_def, mul_comm]

/-- A character that is not trivial at a rational point gives a line that is not trivial. -/
theorem not_nonempty_iso_trivial (hc : FDComod.IsComatrix (k := k) c) (hg : g (c 0 0) ≠ 1)
    (b : BunPoint X (hopfGroup k H)) [Nontrivial b.algebra] :
    ¬ Nonempty (StackLine.Iso (fibreLine x hc) (StackLine.trivial _)) := by
  rintro ⟨e⟩
  have h (v : fibreModule x c b) :
      algebraMap k b.algebra (g (c 0 0)) • v = (1 : b.algebra) • v := by
    rw [← fibreMap_translation, one_smul]
    exact (e.app b).injective (e.naturality (translation g b) v)
  have := invertible_fibreModule (x := x) hc b
  exact hg ((algebraMap k b.algebra).injective
    ((FaithfulSMul.eq_of_smul_eq_smul h).trans (map_one _).symm))

end Fibre

/-- The functions on the group of signs over the rationals. -/
abbrev signs : Type := MonoidAlgebra ℚ (Multiplicative (ZMod 2))

/-- The product of two projective lines is proper. -/
instance : IsProper surface.hom := by
  rw [Over.tensorObj_hom]
  infer_instance

/-- The group of two elements has no tangent vectors: twice the value of one at a sign is its value
at the square of the sign. -/
instance : Subsingleton (HopfAlgebra.PointDerivation ℚ signs) := by
  refine subsingleton_of_forall_eq 0 fun ξ => HopfAlgebra.PointDerivation.ext fun a => ?_
  refine DFunLike.congr_fun (MonoidAlgebra.lhom_ext'
    (f := HopfAlgebra.PointDerivation.toForm ℚ signs ξ)
    (g := HopfAlgebra.PointDerivation.toForm ℚ signs 0) fun g => LinearMap.ext_ring ?_) a
  have h := HopfAlgebra.PointDerivation.toForm_mul ξ (MonoidAlgebra.single g 1)
    (MonoidAlgebra.single g 1)
  have hg : ∀ g : Multiplicative (ZMod 2), g * g = 1 := by decide
  rw [MonoidAlgebra.single_mul_single, hg, mul_one, ← MonoidAlgebra.one_def,
    HopfAlgebra.PointDerivation.toForm_one] at h
  simp at h ⊢
  linarith

instance : Algebra.FinitePresentation ℚ signs :=
  Algebra.FinitePresentation.of_finiteType.1 inferInstance

/-- The group of signs is unramified: twice the differential of a sign is that of its square. -/
instance : Algebra.FormallyUnramified ℚ signs where
  subsingleton_kaehlerDifferential := by
    have h (x : signs) : KaehlerDifferential.D ℚ signs x = 0 := by
      refine DFunLike.congr_fun (MonoidAlgebra.lhom_ext'
        (f := (KaehlerDifferential.D ℚ signs).toLinearMap) (g := 0)
          fun g => LinearMap.ext_ring ?_) x
      let s : signs := MonoidAlgebra.single g 1
      have hg : ∀ g : Multiplicative (ZMod 2), g * g = 1 := by decide
      have hs : s * s = 1 := by
        rw [MonoidAlgebra.single_mul_single, hg, mul_one, MonoidAlgebra.one_def]
      have e := (KaehlerDifferential.D ℚ signs).leibniz s s
      rw [hs, Derivation.map_one_eq_zero, ← two_smul ℚ, eq_comm,
        smul_eq_zero_iff_right two_ne_zero] at e
      have e' : KaehlerDifferential.D ℚ signs s = 0 := by
        simpa only [← mul_smul, hs, one_smul, smul_zero] using congrArg (s • ·) e
      exact e'
    refine subsingleton_of_forall_eq 0 fun ω => ?_
    have hω := (KaehlerDifferential.span_range_derivation ℚ signs).ge (Submodule.mem_top (x := ω))
    have hr : Set.range (KaehlerDifferential.D ℚ signs) = {0} :=
      Set.eq_singleton_iff_nonempty_unique_mem.2
        ⟨Set.range_nonempty _, by rintro _ ⟨x, rfl⟩; exact h x⟩
    rwa [hr, Submodule.span_zero_singleton, Submodule.mem_bot] at hω

instance : Smooth (hopfGroup ℚ signs).hom := by
  have := Algebra.FormallyEtale.of_formallyUnramified_of_field (K := ℚ) (A := signs)
  have : Algebra.Smooth ℚ signs := ⟨inferInstance, inferInstance⟩
  exact (HasRingHomProperty.Spec_iff (P := @Smooth)).2 (RingHom.smooth_algebraMap.2 this)

instance : IsIntegralHom (hopfGroup ℚ signs).hom :=
  IsIntegralHom.SpecMap_iff.2 (algebraMap_isIntegral_iff.2 inferInstance)

/-- The character of the group of two elements that is not trivial. -/
def signHom : Multiplicative (ZMod 2) →* ℤ where
  toFun a := if a = 1 then 1 else -1
  map_one' := rfl
  map_mul' := by decide

/-- The point `-1` of the group of signs. -/
def minusOne : signs →ₐ[ℚ] ℚ :=
  MonoidAlgebra.lift ℚ ℚ _ ((Int.castRingHom ℚ).toMonoidHom.comp signHom)

/-- The function that takes the value `-1` there. -/
def sign : Fin 1 → Fin 1 → signs := fun _ _ => MonoidAlgebra.single (Multiplicative.ofAdd 1) 1

theorem isComatrix_sign : FDComod.IsComatrix (k := ℚ) sign :=
  ⟨fun _ _ => by simp [sign], fun i j => by simp [sign, Subsingleton.elim i j]⟩

theorem minusOne_sign : minusOne (sign 0 0) = -1 := by
  have h : signHom (Multiplicative.ofAdd 1) = -1 := by decide
  simp [minusOne, sign, MonoidAlgebra.lift_single, h]

/-- There is a line on the stack of bundles of signs on the surface that is not trivial. -/
theorem exists_line : ∃ L : StackLine (bunStack surface (hopfGroup ℚ signs)),
    ¬ Nonempty (StackLine.Iso L (StackLine.trivial _)) := by
  have x : 𝟙_ (Over (Spec (CommRingCat.of ℚ))) ⟶ projectiveLine ℚ :=
    FurtherNotions.ProjectiveLine.zeroSection ℚ
  refine ⟨fibreLine (lift x x) isComatrix_sign, ?_⟩
  have : Nontrivial (CommAlgCat.of ℚ ℚ) := inferInstanceAs (Nontrivial ℚ)
  have : LocallyOfFinitePresentation (hopfGroup ℚ signs).hom :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation)).2
      (RingHom.finitePresentation_algebraMap.2 inferInstance)
  refine not_nonempty_iso_trivial minusOne isComatrix_sign ?_
    ⟨CommAlgCat.of ℚ ℚ, SchemeTorsor.trivial _ _⟩
  rw [minusOne_sign]
  norm_num

end LanglandsStatement.SurfaceBundles

end
