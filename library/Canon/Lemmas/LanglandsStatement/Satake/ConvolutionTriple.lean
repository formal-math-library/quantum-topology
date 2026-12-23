import Canon.Lemmas.LanglandsSatake.Convolution.TwistedTriple
import Canon.Lemmas.LanglandsStatement.ConvolutionAssociator

/-!
# The associativity constraint of convolution and the threefold twisted product

For a connected reductive group and a convolution structure on the Satake category, `(A ⊗ B) ⊗ C`
and `A ⊗ (B ⊗ C)` are both the direct image `m_! (A ⊠~ B ⊠~ C)` of the threefold twisted product:
the classes of the structure for either bracketing are the universal classes of this direct image,
along exactly one map.  The associativity constraint is the composite of the two isomorphisms.

## Main definitions

* `LanglandsStatement.MatrixRealisation.threefoldConvolution`: the module `m_! (A ⊠~ B ⊠~ C)`.
* `LanglandsStatement.MatrixRealisation.IsUniversalThreefold`: its universal classes.

## Main results

* `LanglandsStatement.MatrixRealisation.nonempty_threefoldConvolution_iso`: it is `A ⋆ (B ⋆ C)`.
* `LanglandsStatement.MatrixRealisation.ConvolutionStructure.exists_isos_threefoldConvolution`: the
  associativity constraint.
-/

noncomputable section

universe e v₁ v₂ v₃ u₁ u₂ u₃ u

open CategoryTheory CategoryTheory.MonoidalCategory AlgebraicGeometry ClassicalLanglands
  DerivedGeometry LanglandsSatake SatakeTheory

namespace LanglandsStatement.MatrixRealisation

section General

variable {D : Type u₁} [Category.{v₁} D] {D' : Type u₂} [Category.{v₂} D'] {A : Type u₃}
  [Category.{v₃} A] [Abelian A] [HasExt.{e} A] (L : D ⥤ D') (F : D' ⥤ A)

/-- Let `ζ₀` be universal with object `I`, let `T` and `Q` have lifts isomorphic to `I`, and let `V`
be isomorphic to `Q`.  Then `V` has a universal family, and for each such family `T` and `Q` are
isomorphic to `V` by exactly one map of the families. -/
private theorem exists_isos_of_universal_lift {N : A}
    {K : ∀ Z : D', Set (∀ n, Abelian.Ext (F.obj Z) N n)} {S : D → Prop} {T Q V : D} {I : D'}
    (hT : S T) (hQ : S Q) (hV : S V) {ζ₀ : ∀ n, Abelian.Ext (F.obj I) N n}
    (hζ₀ : ∀ Z, Set.BijOn (fun f : Z ⟶ I => gradedPre (F.map f) ζ₀) Set.univ (K Z))
    (φ₀ : L.obj T ≅ I) (φ₀' : L.obj Q ≅ I) (η : V ≅ Q)
    (hL : ∀ Y Y', S Y → S Y' → Function.Bijective fun f : Y ⟶ Y' => L.map f) {a : T ⟶ Q}
    (ha : L.map a = φ₀.hom ≫ φ₀'.inv) {U : (∀ n, Abelian.Ext (F.obj (L.obj V)) N n) → Prop}
    (hU : ∀ ζ, U ζ ↔ ∀ Y, S Y → Set.BijOn (fun f : Y ⟶ V => gradedPre (F.map (L.map f)) ζ) Set.univ
      (K (L.obj Y))) :
    (∃ ζ, U ζ) ∧ ∀ ζ, U ζ → ∃ (φ : T ≅ V) (φ' : Q ≅ V),
      (∀ f, gradedPre (F.map (L.map f)) ζ = gradedPre (F.map φ₀.hom) ζ₀ ↔ f = φ.hom) ∧
      (∀ f, gradedPre (F.map (L.map f)) ζ = gradedPre (F.map φ₀'.hom) ζ₀ ↔ f = φ'.hom) ∧
      a = φ.hom ≫ φ'.inv := by
  have carry {T T' : D} (φ : L.obj T ≅ I) (η : T' ≅ T) (hT : S T) (Y) (hY : S Y) :
      Set.BijOn (fun f : Y ⟶ T' => gradedPre (F.map (L.map f))
        (gradedPre (F.map (L.map η.hom ≫ φ.hom)) ζ₀)) Set.univ (K (L.obj Y)) := by
    have h : Function.Bijective fun f : Y ⟶ T' => L.map (f ≫ η.hom) ≫ φ.hom :=
      ((Iso.homToEquiv φ).bijective.comp (hL Y T hY hT)).comp (Iso.homToEquiv η).bijective
    refine ((hζ₀ (L.obj Y)).comp (Set.bijOn_univ.2 h)).congr fun f _ => ?_
    simp only [Function.comp_apply, gradedPre_gradedPre, ← F.map_comp, L.map_comp, Category.assoc]
  have carry' {T : D} (φ : L.obj T ≅ I) (hT : S T) (Y) (hY : S Y) :
      Set.BijOn (fun f : Y ⟶ T => gradedPre (F.map (L.map f)) (gradedPre (F.map φ.hom) ζ₀)) Set.univ
        (K (L.obj Y)) := by
    have h := carry φ (Iso.refl T) hT Y hY
    rwa [Iso.refl_hom, L.map_id, Category.id_comp] at h
  refine ⟨⟨_, (hU _).2 (carry φ₀' η hQ)⟩, fun ζ hζ => ?_⟩
  obtain ⟨φ, hφ⟩ := exists_iso_of_universal_classes L F hT hV (carry' φ₀ hT) ((hU ζ).1 hζ)
  obtain ⟨φ', hφ'⟩ := exists_iso_of_universal_classes L F hQ hV (carry' φ₀' hQ) ((hU ζ).1 hζ)
  refine ⟨φ, φ', hφ, hφ', (Iso.eq_comp_inv _).2 ((hφ _).1 ?_)⟩
  rw [L.map_comp, F.map_comp, ← gradedPre_gradedPre, (hφ' _).2 rfl, ha, gradedPre_gradedPre,
    ← F.map_comp, Category.assoc, Iso.inv_hom_id, Category.comp_id]

end General

attribute [local instance] smooth_latticeAmbient SheafOfModules.hasExt smooth_prod smooth_graphComp
  smooth_graphAmbient smooth_graphAmbient_prod smooth_prod_map_id smooth_prod_id_map

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] {ρ : MatrixRealisation k H}
  {P : HopfAlgebra.BorelTorus k H X} (hG : HopfAlgebra.IsReductive k H)

variable (ρ) in
/-- The threefold convolution `m_! (A ⊠~ B ⊠~ C)` in degree zero. -/
abbrev threefoldConvolution (a b e : ℕ)
    (A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient e k)))
    (B : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient b k)))
    (C : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient a k))) :
    SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient e k)) :=
  (lastLatticeImage ρ e).obj (((twistedTriple ρ b e).obj A).obj
    (((twistedProduct ρ a b).obj B).obj C))

include hG in
/-- It is the iterated convolution, for modules of the windows. -/
theorem nonempty_threefoldConvolution_iso {a b e : ℕ} (hab : a ≤ b) (hbe : b ≤ e)
    {A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient e k))}
    {B : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient b k))}
    {C : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient a k))}
    (hA : windowModules ρ P b e A) (hB : windowModules ρ P a b B) (hC : windowModules ρ P 0 a C) :
    Nonempty (ρ.threefoldConvolution a b e A B C ≅
      ((ρ.convolutionModule b e).obj A).obj (((ρ.convolutionModule a b).obj B).obj C)) := by
  obtain ⟨i⟩ := nonempty_lastLatticeImage_iso hG P ρ (J := Discrete PUnit.{1})
    ((Functor.const _).obj A) (fun _ => hA.1.1) hab hbe ((Functor.const _).obj ⟨B, hB⟩)
    ((Functor.const _).obj ⟨C, hC⟩)
  exact ⟨i.app ⟨⟨⟩⟩⟩

/-- The threefold convolution of the members of three objects of the Satake category. -/
abbrev threefoldMember (A B C : ρ.SatakeCategory P) (a b e : ℕ) :
    SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient e k)) :=
  ρ.threefoldConvolution a b e (StableSystem.obj A.obj e) (StableSystem.obj B.obj b)
    (StableSystem.obj C.obj a)

/-- The families of classes from the threefold convolution to the product of the lifts of its
factors. -/
abbrev ThreefoldClasses (A B C : ρ.SatakeCategory P) (b d e : ℕ) : Type _ :=
  ∀ n, Abelian.Ext ((modulePullback (tripleComp ρ 0 b d e)).obj
    ((graphLift ρ 0 e).obj (threefoldMember A B C b d e))) (liftTriple A B C 0 b d e) n

/-- A family of classes from the threefold convolution is *universal* if every family of classes
graded by codimension, from a module of the Satake category, comes from it along exactly one map. -/
def IsUniversalThreefold {A B C : ρ.SatakeCategory P} {b d e : ℕ}
    (ζ : ThreefoldClasses A B C b d e) : Prop :=
  ∀ Y, ρ.IsSatakeModule P e Y → Set.BijOn (fun f : Y ⟶ threefoldMember A B C b d e =>
    gradedPre ((modulePullback (tripleComp ρ 0 b d e)).map ((graphLift ρ 0 e).map f)) ζ) Set.univ
    (codimensionClasses (tripleComp ρ 0 b d e) (tripleDimension k H b d)
      ((graphLift ρ 0 e).obj Y) (liftTriple A B C 0 b d e) : Set _)

set_option maxHeartbeats 4000000 in
-- products of lifts are compared by unfolding
include hG in
/-- **The associativity constraint of convolution is that of the threefold twisted product.**  At
levels far apart `m_! (A ⊠~ B ⊠~ C)` has universal classes.  The composites of the classes of the
structure for `(A ⊗ B) ⊗ C` and for `A ⊗ (B ⊗ C)` come from them along exactly one map each, both
are isomorphisms, and the member of the associativity constraint is the composite. -/
theorem ConvolutionStructure.exists_isos_threefoldConvolution (c : ρ.ConvolutionStructure P)
    (A B C : ρ.SatakeCategory P) (αs : StableSystem.compatibleFamilies k
      (c.tensorObj (c.tensorObj A B) C).obj (c.tensorObj A (c.tensorObj B C)).obj)
    (hα : StableSystem.Hom.mk αs = (c.associator A B C).hom.hom) :
    ∃ n₀, ∀ b d e, n₀ ≤ b → b + n₀ ≤ d → d + n₀ ≤ e →
      (∃ ζ : ThreefoldClasses A B C b d e, IsUniversalThreefold ζ) ∧
      ∀ ζ : ThreefoldClasses A B C b d e, IsUniversalThreefold ζ →
        ∃ (φ : StableSystem.obj (c.tensorObj (c.tensorObj A B) C).obj e ≅
            threefoldMember A B C b d e)
          (φ' : StableSystem.obj (c.tensorObj A (c.tensorObj B C)).obj e ≅
            threefoldMember A B C b d e),
          (∀ f, IsLeftComposite (c.pairing A B b d e) (c.pairing (c.tensorObj A B) C 0 b e)
            (gradedPre ((modulePullback (tripleComp ρ 0 b d e)).map ((graphLift ρ 0 e).map f))
              ζ) ↔ f = φ.hom) ∧
          (∀ f, IsRightComposite (graphComp_assoc ρ 0 b d e).symm (c.pairing B C 0 b d)
            (c.pairing A (c.tensorObj B C) 0 d e)
            (gradedPre ((modulePullback (tripleComp ρ 0 b d e)).map ((graphLift ρ 0 e).map f))
              ζ) ↔ f = φ'.hom) ∧
          αs.1 e = φ.hom ≫ φ'.inv := by
  let _ := c.toMonoidalCategory
  obtain ⟨n₁, h₁⟩ := c.exists_isos_threefold hG A B C αs hα
  obtain ⟨E, hE, -, -⟩ := exists_isos_directImage_comp ρ P hG
  obtain ⟨n₂, h₂⟩ := hE c B C
  obtain ⟨n₃, h₃⟩ := hE c A (B ⊗ C)
  obtain ⟨n₄, hA, hB, hC, hABC, hABC'⟩ := (fun p q r s t : ℕ =>
    (⟨p + q + r + s + t, by omega⟩ : ∃ n, p ≤ n ∧ q ≤ n ∧ r ≤ n ∧ s ≤ n ∧ t ≤ n))
      (satakeLevel ρ P A) (satakeLevel ρ P B) (satakeLevel ρ P C)
      (satakeLevel ρ P ((A ⊗ B) ⊗ C)) (satakeLevel ρ P (A ⊗ (B ⊗ C)))
  refine ⟨n₁ + n₂ + n₃ + n₄, fun b d e hb hbd hde => ?_⟩
  have hw {a b : ℕ} (h : a + n₄ ≤ b) {X : ρ.SatakeCategory P} (hX : satakeLevel ρ P X ≤ n₄) :
      windowModules ρ P a b (StableSystem.obj X.obj b) :=
    windowModules_member (by omega) (hX.trans (by omega))
  obtain ⟨ζ₀, φ₀, φ₀', hζ₀, hl, hr, hα₀⟩ := h₁ 0 b d e (by omega) (by omega) (by omega)
  have := h₂ b d (by omega) (by omega)
  have := h₃ d e (by omega) (by omega)
  obtain ⟨i⟩ := nonempty_threefoldConvolution_iso hG (by omega : b ≤ d) (by omega : d ≤ e)
    (hw (by omega) hA) (hw (by omega) hB) (hw (by omega) hC)
  let η : threefoldMember A B C b d e ≅ StableSystem.obj (A ⊗ (B ⊗ C)).obj e :=
    i ≪≫ ((ρ.convolutionModule d e).obj _).mapIso (asIso (E c B C b d)).symm ≪≫
      (asIso (E c A (B ⊗ C) d e)).symm
  have hT := (hw (a := 0) (b := e) (by omega) hABC).1
  have hQ := (hw (a := 0) (b := e) (by omega) hABC').1
  have hV := IsSatakeModule.of_iso η.symm hQ
  have key := exists_isos_of_universal_lift (graphLift ρ 0 e)
    (modulePullback (tripleComp ρ 0 b d e)) (K := fun Z =>
      codimensionClasses (tripleComp ρ 0 b d e) (tripleDimension k H b d) Z
        (liftTriple A B C 0 b d e)) (S := ρ.IsSatakeModule P e) hT hQ hV hζ₀ φ₀ φ₀' η
    (fun Y Y' hY hY' => bijective_graphLift_zero_map ρ e
      (vanishesOffLevel_self ρ P hY).isZeroOn_compl (vanishesOffLevel_self ρ P hY').isZeroOn_compl)
    ((hα₀ _).1 rfl) (U := IsUniversalThreefold) fun ζ => Iff.rfl
  refine ⟨key.1, fun ζ hζ => ?_⟩
  obtain ⟨φ, φ', hφ, hφ', h⟩ := key.2 ζ hζ
  refine ⟨φ, φ', fun f => ⟨fun hf => (hφ f).1 ?_, fun hf => ?_⟩,
    fun f => ⟨fun hf => (hφ' f).1 ?_, fun hf => ?_⟩, h⟩
  · exact (existsUnique_isLeftComposite _ _).unique hf hl
  · rw [(hφ f).2 hf]
    exact hl
  · exact (existsUnique_isRightComposite _ _ _).unique hf hr
  · rw [(hφ' f).2 hf]
    exact hr

end LanglandsStatement.MatrixRealisation
