import Canon.LanglandsStatement.Satake.ConvolutionStructure.Monoidal
import Canon.Lemmas.LanglandsSatake.Convolution.ThreefoldUniversal

/-!
# The associativity constraint of convolution is that of the threefold product

For a connected reductive group, the classes of a convolution structure on the Satake category
compose to classes from `(A ⋆ B) ⋆ C` and from `A ⋆ (B ⋆ C)` to the product of the lifts of `A`, `B`
and `C` on three torsors of loops.  Both composites are universal, so both objects are the lowest
direct image of this threefold product, and the associativity constraint is the isomorphism between
them.

## Main results

* `LanglandsStatement.MatrixRealisation.ConvolutionStructure.exists_isos_threefold`
-/

noncomputable section

universe e v₁ v₂ u₁ u₂ u

open CategoryTheory CategoryTheory.MonoidalCategory AlgebraicGeometry ClassicalLanglands
  DerivedGeometry LanglandsSatake SatakeTheory

namespace LanglandsStatement.MatrixRealisation

section General

/-- The members of an isomorphism of systems are isomorphisms from some level on. -/
private theorem exists_isIso_member {R : Type*} [CommRing R] {C : ℕ → Type u₁}
    [∀ n, Category.{v₁} (C n)] [∀ n, Preadditive (C n)] [∀ n, Linear R (C n)]
    {F : ∀ n, C n ⥤ C (n + 1)} [∀ n, (F n).Additive] [∀ n, (F n).Linear R]
    {A B : StableSystemCat R F} (e : A ≅ B) (f : StableSystem.compatibleFamilies R A B)
    (hf : StableSystem.Hom.mk f = e.hom) : ∃ m, ∀ n, m ≤ n → IsIso (f.1 n) := by
  obtain ⟨g, hg⟩ := StableSystem.Hom.mk_surjective e.inv
  have h₁ : (StableSystem.Hom.mk f).comp (StableSystem.Hom.mk g) = StableSystem.Hom.id R A := by
    rw [hf, hg]
    exact e.hom_inv_id
  have h₂ : (StableSystem.Hom.mk g).comp (StableSystem.Hom.mk f) = StableSystem.Hom.id R B := by
    rw [hf, hg]
    exact e.inv_hom_id
  obtain ⟨m, hm⟩ := StableSystem.Hom.mk_eq_mk.1 h₁
  obtain ⟨m', hm'⟩ := StableSystem.Hom.mk_eq_mk.1 h₂
  exact ⟨max m m', fun n hn => ⟨g.1 n, hm n ((le_max_left _ _).trans hn),
    hm' n ((le_max_right _ _).trans hn)⟩⟩

variable {D : Type u₁} [Category.{v₁} D] {A : Type u₂} [Category.{v₂} A] [Abelian A]
  [HasExt.{e} A] (F : D ⥤ A) {N : A} {K : ∀ Z : D, Set (∀ n, Abelian.Ext (F.obj Z) N n)}

/-- Two objects with universal families of the same classes are isomorphic by a map that takes one
family to the other. -/
private theorem exists_iso_of_universal {T Q : D} {ψ : ∀ n, Abelian.Ext (F.obj T) N n}
    {κ : ∀ n, Abelian.Ext (F.obj Q) N n}
    (hψ : ∀ Y, Set.BijOn (fun f : Y ⟶ T => gradedPre (F.map f) ψ) Set.univ (K Y))
    (hκ : ∀ Y, Set.BijOn (fun f : Y ⟶ Q => gradedPre (F.map f) κ) Set.univ (K Y)) :
    ∃ e : T ≅ Q, gradedPre (F.map e.hom) κ = ψ := by
  have self : ψ ∈ K T := by
    simpa [gradedPre_id] using (hψ T).mapsTo (Set.mem_univ (𝟙 _))
  have self' : κ ∈ K Q := by
    simpa [gradedPre_id] using (hκ Q).mapsTo (Set.mem_univ (𝟙 _))
  obtain ⟨a, -, ha⟩ := (hκ T).surjOn self
  obtain ⟨b, -, hb⟩ := (hψ Q).surjOn self'
  dsimp only at ha hb
  refine ⟨⟨a, b, (hψ T).injOn trivial trivial ?_, (hκ Q).injOn trivial trivial ?_⟩, ha⟩
  · rw [F.map_comp, ← gradedPre_gradedPre, F.map_id, gradedPre_id, hb, ha]
  · rw [F.map_comp, ← gradedPre_gradedPre, F.map_id, gradedPre_id, ha, hb]

/-- Let `ψ` be universal with object `T`, let `κ` be a family of the same classes out of `Q` that an
isomorphism `a : T ≅ Q` takes to `ψ`, and let `ζ` be universal.  Then `T` and `Q` are isomorphic to
the object of `ζ`, and `a` is the composite. -/
private theorem exists_isos_of_universal {T Q V : D} {ψ : ∀ n, Abelian.Ext (F.obj T) N n}
    {κ : ∀ n, Abelian.Ext (F.obj Q) N n} {ζ : ∀ n, Abelian.Ext (F.obj V) N n}
    (hψ : ∀ Y, Set.BijOn (fun f : Y ⟶ T => gradedPre (F.map f) ψ) Set.univ (K Y))
    (hζ : ∀ Y, Set.BijOn (fun f : Y ⟶ V => gradedPre (F.map f) ζ) Set.univ (K Y))
    (a : T ⟶ Q) [IsIso a] (ha : ψ = gradedPre (F.map a) κ) :
    ∃ (φ : T ≅ V) (φ' : Q ≅ V), gradedPre (F.map φ.hom) ζ = ψ ∧ gradedPre (F.map φ'.hom) ζ = κ ∧
      ∀ b : T ⟶ Q, ψ = gradedPre (F.map b) κ ↔ b = φ.hom ≫ φ'.inv := by
  obtain ⟨φ, hφ⟩ := exists_iso_of_universal F hψ hζ
  have h' : gradedPre (F.map ((asIso a).symm ≪≫ φ).hom) ζ = κ := by
    rw [Iso.trans_hom, F.map_comp, ← gradedPre_gradedPre, hφ, ha, gradedPre_gradedPre,
      ← F.map_comp, Iso.symm_hom, asIso_inv, IsIso.inv_hom_id, F.map_id, gradedPre_id]
  refine ⟨φ, (asIso a).symm ≪≫ φ, hφ, h', fun b => ?_⟩
  rw [← hφ, ← h', gradedPre_gradedPre, ← F.map_comp, Iso.eq_comp_inv]
  exact ⟨fun h => ((hζ T).injOn trivial trivial h).symm, fun h => by rw [h]⟩

end General

attribute [local instance] smooth_latticeAmbient SheafOfModules.hasExt smooth_prod smooth_graphComp
  smooth_graphAmbient_prod smooth_prod_map_id smooth_prod_id_map HasDerivedCategory.standard

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] {ρ : MatrixRealisation k H}
  {P : HopfAlgebra.BorelTorus k H X} (hG : HopfAlgebra.IsReductive k H)

omit [ConnectedSpace (PrimeSpectrum H)] in
/-- The bijections of a universal pairing. -/
private theorem exists_bijOn [MonoidalCategory (ρ.SatakeCategory P)]
    {ψ : ∀ (A B : ρ.SatakeCategory P) (a b c n : ℕ),
      Abelian.Ext ((modulePullback (graphComp ρ a b c)).obj
        ((graphLift ρ a c).obj (StableSystem.obj (A ⊗ B).obj c))) (liftPair ρ P A B a b c) n}
    (h : IsUniversalPairing ρ P ψ) (A B : ρ.SatakeCategory P) :
    ∃ n₀, ∀ a b c, b ≥ a + n₀ → c ≥ b + n₀ → ∀ Y, ρ.IsSatakeModule P c Y →
      VanishesOffLevel ρ P (c - a) c Y → Set.BijOn
        (fun f : Y ⟶ StableSystem.obj (A ⊗ B).obj c => gradedPre
          (C := SheafOfModules.{u} (differentialOperatorSheaf
            (graphAmbient ρ b c ⨯ graphAmbient ρ a b)))
          ((modulePullback (graphComp ρ a b c)).map ((graphLift ρ a c).map f)) (ψ A B a b c))
        Set.univ
        (codimensionClasses (graphComp ρ a b c) (jetsDimension k H (2 * b))
          ((graphLift ρ a c).obj Y) (liftPair ρ P A B a b c) : Set _) :=
  h A B

variable (ρ) in
/-- The multiplication of three torsors of loops. -/
abbrev tripleComp (a b d e : ℕ) :
    (graphAmbient ρ d e ⨯ graphAmbient ρ b d) ⨯ graphAmbient ρ a b ⟶ graphAmbient ρ a e :=
  Limits.prod.map (graphComp ρ b d e) (𝟙 (graphAmbient ρ a b)) ≫ graphComp ρ a b e

/-- The lifts `L A ⊠ L B ⊠ L C` of the members of three objects to three torsors of loops. -/
abbrev liftTriple (A B C : ρ.SatakeCategory P) (a b d e : ℕ) :
    SheafOfModules.{u} (differentialOperatorSheaf
      ((graphAmbient ρ d e ⨯ graphAmbient ρ b d) ⨯ graphAmbient ρ a b)) :=
  tripleProduct ((graphLift ρ d e).obj (StableSystem.obj A.obj e))
    ((graphLift ρ b d).obj (StableSystem.obj B.obj d))
    ((graphLift ρ a b).obj (StableSystem.obj C.obj b))

variable (k H) in
/-- The dimension of the jets that the multiplication of three torsors divides out. -/
abbrev tripleDimension (b d : ℕ) : ℕ := jetsDimension k H (2 * d) + jetsDimension k H (2 * b)

/-- The lowest direct image of `L A ⊠ L B ⊠ L C` along the multiplication. -/
abbrev tripleImage (A B C : ρ.SatakeCategory P) (a b d e : ℕ) :
    SheafOfModules.{u} (differentialOperatorSheaf (graphAmbient ρ a e)) :=
  (DerivedCategory.homologyFunctor _ (-(tripleDimension k H b d : ℤ))).obj
    ((directImage (tripleComp ρ a b d e)).obj
      ((DerivedCategory.singleFunctor _ 0).obj (liftTriple A B C a b d e)))

set_option maxHeartbeats 4000000 in
-- products of lifts are compared by unfolding
include hG in
/-- **The associativity constraint of convolution is that of the threefold product.**  At levels far
apart, the composites of the classes for the two bracketings make `(A ⊗ B) ⊗ C` and `A ⊗ (B ⊗ C)`
the lowest direct image of the product of `A`, `B` and `C` on three torsors of loops, and the member
of the constraint is the only map whose lift is the isomorphism between the two. -/
theorem ConvolutionStructure.exists_isos_threefold (c : ρ.ConvolutionStructure P)
    (A B C : ρ.SatakeCategory P) (αs : StableSystem.compatibleFamilies k
      (c.tensorObj (c.tensorObj A B) C).obj (c.tensorObj A (c.tensorObj B C)).obj)
    (hα : StableSystem.Hom.mk αs = (c.associator A B C).hom.hom) :
    ∃ n₀, ∀ a b d e, a + n₀ ≤ b → b + n₀ ≤ d → d + n₀ ≤ e →
      ∃ (ζ : ∀ n, Abelian.Ext ((modulePullback (tripleComp ρ a b d e)).obj
          (tripleImage A B C a b d e)) (liftTriple A B C a b d e) n)
        (φ : (graphLift ρ a e).obj (StableSystem.obj (c.tensorObj (c.tensorObj A B) C).obj e) ≅
          tripleImage A B C a b d e)
        (φ' : (graphLift ρ a e).obj (StableSystem.obj (c.tensorObj A (c.tensorObj B C)).obj e) ≅
          tripleImage A B C a b d e),
        (∀ Z, Set.BijOn (fun h : Z ⟶ tripleImage A B C a b d e =>
            gradedPre ((modulePullback (tripleComp ρ a b d e)).map h) ζ) Set.univ
          (codimensionClasses (tripleComp ρ a b d e) (tripleDimension k H b d) Z
            (liftTriple A B C a b d e) : Set _)) ∧
        IsLeftComposite (c.pairing A B b d e) (c.pairing (c.tensorObj A B) C a b e)
          (gradedPre ((modulePullback (tripleComp ρ a b d e)).map φ.hom) ζ) ∧
        IsRightComposite (graphComp_assoc ρ a b d e).symm (c.pairing B C a b d)
          (c.pairing A (c.tensorObj B C) a d e)
          (gradedPre ((modulePullback (tripleComp ρ a b d e)).map φ'.hom) ζ) ∧
        ∀ f, f = αs.1 e ↔ (graphLift ρ a e).map f = φ.hom ≫ φ'.inv := by
  let _ := c.toMonoidalCategory
  obtain ⟨n₁, h₁⟩ := c.associator_iff A B C αs hα
  obtain ⟨n₂, h₂⟩ := exists_bijOn c.isConvolutionPairing.2.1 A B
  obtain ⟨n₃, h₃⟩ := exists_bijOn c.isConvolutionPairing.2.1 (A ⊗ B) C
  obtain ⟨n₅, h₅⟩ := exists_isIso_member ((ObjectProperty.ι _).mapIso (α_ A B C)) αs hα
  obtain ⟨n₄, hA, hB, hC, hAB, hABC⟩ := (fun p q r s t : ℕ =>
    (⟨p + q + r + s + t, by omega⟩ : ∃ n, p ≤ n ∧ q ≤ n ∧ r ≤ n ∧ s ≤ n ∧ t ≤ n))
      (satakeLevel ρ P A) (satakeLevel ρ P B) (satakeLevel ρ P C) (satakeLevel ρ P (A ⊗ B))
      (satakeLevel ρ P ((A ⊗ B) ⊗ C))
  refine ⟨n₁ + n₂ + n₃ + n₄ + n₅, fun a b d e hab hbd hde => ?_⟩
  have hw {a b : ℕ} (h : a + n₄ ≤ b) {X : ρ.SatakeCategory P} (hX : satakeLevel ρ P X ≤ n₄) :
      windowModules ρ P a b (StableSystem.obj X.obj b) :=
    windowModules_member (by omega) (hX.trans (by omega))
  obtain ⟨ζ, hζ⟩ := exists_universal_windows hG (by omega : a ≤ b) (by omega : b ≤ d)
    (by omega : d ≤ e) (hw (by omega) hA) (hw (by omega) hB) (hw (by omega) hC)
  obtain ⟨u, hu, -⟩ := existsUnique_isLeftComposite (c.pairing A B b d e)
    (c.pairing (A ⊗ B) C a b e)
  obtain ⟨v, hv, -⟩ := existsUnique_isRightComposite (graphComp_assoc ρ a b d e).symm
    (c.pairing B C a b d) (c.pairing A (B ⊗ C) a d e)
  have huniv := hu.bijOn_windows hG (by omega : a ≤ b) (by omega : b ≤ d) (by omega : d ≤ e)
    (hw (by omega) hA) (hw (by omega) hB) (hw (by omega) hC) (hw (by omega) hAB)
    (hw (by omega) hABC)
    (fun Y hY =>
      have hY := (windowModules_iff (by omega)).1 hY
      h₂ b d e (by omega) (by omega) Y hY.1 hY.2)
    (fun Y hY =>
      have hY := (windowModules_iff (by omega)).1 hY
      h₃ a b e (by omega) (by omega) Y hY.1 hY.2)
  have hc f := (h₁ a b d e (by omega) (by omega) (by omega) f).trans
    (isAssociatedPairings_iff_of_isComposite hu hv ((graphLift ρ a e).map f))
  have := h₅ e (by omega)
  have : IsIso ((graphLift ρ a e).map (αs.1 e)) := inferInstance
  obtain ⟨φ, φ', hφ, hφ', h⟩ := exists_isos_of_universal (modulePullback (tripleComp ρ a b d e))
    huniv hζ ((graphLift ρ a e).map (αs.1 e)) ((hc _).1 rfl)
  exact ⟨ζ, φ, φ', hζ, hφ ▸ hu, hφ' ▸ hv, fun f => (hc f).trans (h _)⟩

end LanglandsStatement.MatrixRealisation

end
