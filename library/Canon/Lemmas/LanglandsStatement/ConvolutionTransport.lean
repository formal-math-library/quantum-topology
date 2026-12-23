import Canon.LanglandsStatement.Satake.ConvolutionStructure.Monoidal
import Canon.Lemmas.CategoryTheory.StableSystem.Limits
import Canon.Lemmas.LanglandsSatake.Convolution.AssociatedTransport
import Mathlib.CategoryTheory.Monoidal.Functor

/-!
# Convolution on the Satake category is carried along isomorphisms

A monoidal structure on the Satake category is a convolution structure if its products are naturally
isomorphic to those of a convolution structure, so that the associativity constraints correspond and
the units are isomorphic: the isomorphisms with the convolution `A ⋆ B` and the universal classes
`μ^* L (A ⋆ B) → L A ⊠ L B` are preceded by the isomorphisms of the products.  So every monoidal
structure for which the identity is a monoidal functor from a convolution structure is convolution.

## Main definitions

* `LanglandsStatement.MatrixRealisation.precededPairing`

## Main results

* `LanglandsStatement.MatrixRealisation.ConvolutionStructure.exists_of_monoidal`
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.MonoidalCategory ClassicalLanglands DerivedGeometry
  LanglandsSatake

/-- The tensorators of a monoidal structure on the identity carry one associator to the other. -/
theorem CategoryTheory.Functor.Monoidal.id_associator {C : Type*} [Category* C]
    {M N : MonoidalCategory C} (F : @Functor.Monoidal C _ M C _ N (𝟭 C)) (X Y Z : C) :
    letI μ (X Y : C) : N.tensorObj X Y ⟶ M.tensorObj X Y :=
      @Functor.LaxMonoidal.μ C _ M C _ N (𝟭 C) F.toLaxMonoidal X Y
    (N.associator X Y Z).hom ≫ μ X (N.tensorObj Y Z) ≫ M.tensorHom (𝟙 X) (μ Y Z) =
      μ (N.tensorObj X Y) Z ≫ M.tensorHom (μ X Y) (𝟙 Z) ≫ (M.associator X Y Z).hom := by
  have h₁ := @Functor.LaxMonoidal.μ_natural C _ M C _ N (𝟭 C) F.toLaxMonoidal
  have h₂ := @Functor.LaxMonoidal.associativity C _ M C _ N (𝟭 C) F.toLaxMonoidal X Y Z
  have e₁ := h₁ (𝟙 X) (@Functor.LaxMonoidal.μ C _ M C _ N (𝟭 C) F.toLaxMonoidal Y Z)
  have e₂ := h₁ (@Functor.LaxMonoidal.μ C _ M C _ N (𝟭 C) F.toLaxMonoidal X Y) (𝟙 Z)
  simp only [Functor.id_map, Functor.id_obj] at e₁ e₂ h₂
  rw [← @MonoidalCategory.id_tensorHom C _ N, ← @MonoidalCategory.tensorHom_id C _ N] at h₂
  exact (congrArg _ e₁.symm).trans (h₂.symm.trans ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) e₂).trans (Category.assoc _ _ _))))

namespace CategoryTheory.StableSystemCat

open StableSystem

variable {R : Type*} [CommRing R] {C : ℕ → Type*} [∀ n, Category* (C n)]
  [∀ n, Preadditive (C n)] [∀ n, Linear R (C n)] {F : ∀ n, C n ⥤ C (n + 1)}
  [∀ n, (F n).Additive] [∀ n, (F n).Linear R] {A B B' D : StableSystemCat R F}

/-- The identity is the germ of the identities of the members. -/
theorem exists_mk_eq_id (A : StableSystemCat R F) :
    ∃ f : compatibleFamilies R A A, Hom.mk f = 𝟙 A ∧ ∀ n, f.1 n = 𝟙 (StableSystem.obj A n) :=
  ⟨⟨fun n => 𝟙 (StableSystem.obj A n), 0, fun n _ _ _ => by simp⟩, rfl, fun _ => rfl⟩

/-- The members of a commutative square commute from some level on. -/
theorem exists_comp_eq {f : compatibleFamilies R A B} {g : compatibleFamilies R B D}
    {f' : compatibleFamilies R A B'} {g' : compatibleFamilies R B' D} {u : A ⟶ B} {v : B ⟶ D}
    {u' : A ⟶ B'} {v' : B' ⟶ D} (hf : Hom.mk f = u) (hg : Hom.mk g = v) (hf' : Hom.mk f' = u')
    (hg' : Hom.mk g' = v') (h : u ≫ v = u' ≫ v') :
    ∃ m, ∀ n, m ≤ n → f.1 n ≫ g.1 n = f'.1 n ≫ g'.1 n := by
  subst hf hg hf' hg'
  exact Hom.mk_eq_mk.1 h

/-- The members of an isomorphism are isomorphisms from some level on. -/
theorem exists_isIso {f : compatibleFamilies R A B} {u : A ⟶ B} [IsIso u] (hf : Hom.mk f = u) :
    ∃ m, ∀ n, m ≤ n → IsIso (f.1 n) := by
  obtain ⟨g, hg⟩ := Hom.mk_surjective (inv u)
  obtain ⟨m, hm⟩ := Hom.mk_eq_mk.1 (show (Hom.mk f).comp (Hom.mk g) = Hom.id R A by
    rw [hf, hg]; exact IsIso.hom_inv_id u)
  obtain ⟨m', hm'⟩ := Hom.mk_eq_mk.1 (show (Hom.mk g).comp (Hom.mk f) = Hom.id R B by
    rw [hf, hg]; exact IsIso.inv_hom_id u)
  exact ⟨max m m', fun n hn => ⟨g.1 n, hm n (le_of_max_le_left hn), hm' n (le_of_max_le_right hn)⟩⟩

end CategoryTheory.StableSystemCat

namespace LanglandsStatement.MatrixRealisation

attribute [local instance] smooth_latticeAmbient smooth_graphAmbient smooth_graphAmbient_prod
  SheafOfModules.hasExt HasDerivedCategory.standard

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  {ρ : MatrixRealisation k H} {P : HopfAlgebra.BorelTorus k H X}

section Families

variable {T T' : ρ.SatakeCategory P → ρ.SatakeCategory P → ρ.SatakeCategory P}
  (ψ : ∀ (A B : ρ.SatakeCategory P) (a b c n : ℕ),
    Abelian.Ext ((modulePullback (graphComp ρ a b c)).obj
      ((graphLift ρ a c).obj (StableSystem.obj (T A B).obj c))) (liftPair ρ P A B a b c) n)
  (τ : ∀ A B : ρ.SatakeCategory P, StableSystem.compatibleFamilies k (T' A B).obj (T A B).obj)

/-- The classes `ψ` of a product preceded by maps `τ` from the members of another one. -/
def precededPairing (A B : ρ.SatakeCategory P) (a b c n : ℕ) :
    Abelian.Ext ((modulePullback (graphComp ρ a b c)).obj
      ((graphLift ρ a c).obj (StableSystem.obj (T' A B).obj c))) (liftPair ρ P A B a b c) n :=
  gradedPre ((modulePullback (graphComp ρ a b c)).map ((graphLift ρ a c).map ((τ A B).1 c)))
    (ψ A B a b c) n

/-- Maps in front of preceded classes are composed. -/
theorem gradedPre_precededPairing (A B : ρ.SatakeCategory P) (a b c : ℕ)
    {Y : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient c k))}
    (f : Y ⟶ StableSystem.obj (T' A B).obj c) :
    gradedPre ((modulePullback (graphComp ρ a b c)).map ((graphLift ρ a c).map f))
      (precededPairing ψ τ A B a b c) =
    gradedPre ((modulePullback (graphComp ρ a b c)).map ((graphLift ρ a c).map (f ≫ (τ A B).1 c)))
      (ψ A B a b c) := by
  rw [Functor.map_comp, Functor.map_comp, ← gradedPre_gradedPre]
  rfl

variable {ψ τ} in
/-- An equation for maps followed by classes holds for the preceded classes. -/
theorem gradedPre_precededPairing_eq {A B A' B' : ρ.SatakeCategory P} {a b c : ℕ}
    {f : StableSystem.obj (T' A B).obj c ⟶ StableSystem.obj (T' A' B').obj c}
    {g : StableSystem.obj (T A B).obj c ⟶ StableSystem.obj (T A' B').obj c}
    (e : f ≫ (τ A' B').1 c = (τ A B).1 c ≫ g)
    {p : liftPair ρ P A B a b c ⟶ liftPair ρ P A' B' a b c}
    (h : gradedPre ((modulePullback (graphComp ρ a b c)).map ((graphLift ρ a c).map g))
      (ψ A' B' a b c) = gradedPost (ψ A B a b c) p) :
    gradedPre ((modulePullback (graphComp ρ a b c)).map ((graphLift ρ a c).map f))
      (precededPairing ψ τ A' B' a b c) = gradedPost (precededPairing ψ τ A B a b c) p := by
  rw [gradedPre_precededPairing, e, Functor.map_comp, Functor.map_comp, ← gradedPre_gradedPre, h,
    ← gradedPre_gradedPost]
  rfl

end Families

section Products

variable {M M' : MonoidalCategory (ρ.SatakeCategory P)}
  (t : ∀ A B : ρ.SatakeCategory P, M'.tensorObj A B ≅ M.tensorObj A B)
  (τ : ∀ A B : ρ.SatakeCategory P,
    StableSystem.compatibleFamilies k (M'.tensorObj A B).obj (M.tensorObj A B).obj)
  (hτ : ∀ A B, StableSystem.Hom.mk (τ A B) = (t A B).hom.hom)
  (ht : ∀ {A A' B B' : ρ.SatakeCategory P} (f : A ⟶ A') (g : B ⟶ B'),
    M'.tensorHom f g ≫ (t A' B').hom = (t A B).hom ≫ M.tensorHom f g)
  {ψ : ∀ (A B : ρ.SatakeCategory P) (a b c n : ℕ),
    Abelian.Ext ((modulePullback (graphComp ρ a b c)).obj
      ((graphLift ρ a c).obj (StableSystem.obj (M.tensorObj A B).obj c)))
    (liftPair ρ P A B a b c) n}

include hτ ht in
/-- Natural classes stay natural. -/
theorem isNaturalPairing_precededPairing (h : @IsNaturalPairing _ _ _ _ _ _ _ _ _ _ _ ρ P M ψ) :
    @IsNaturalPairing _ _ _ _ _ _ _ _ _ _ _ ρ P M' (precededPairing ψ τ) := by
  intro A A' B B' f g fs gs hs h₁ h₂ h₃
  obtain ⟨hs₀, h₀⟩ := StableSystem.Hom.mk_surjective (M.tensorHom f g).hom
  obtain ⟨n₀, hn⟩ := h A A' B B' f g fs gs hs₀ h₁ h₂ h₀
  obtain ⟨m, hm⟩ := StableSystemCat.exists_comp_eq h₃ (hτ A' B') (hτ A B) h₀
    (congrArg (fun z => z.hom) (ht f g))
  refine ⟨max n₀ m, fun a b c hb hc => ?_⟩
  exact gradedPre_precededPairing_eq (hm c (by omega)) (hn a b c (by omega) (by omega))

include hτ in
/-- Universal classes stay universal. -/
theorem isUniversalPairing_precededPairing
    (h : @IsUniversalPairing _ _ _ _ _ _ _ _ _ _ _ ρ P M ψ) :
    @IsUniversalPairing _ _ _ _ _ _ _ _ _ _ _ ρ P M' (precededPairing ψ τ) := by
  intro A B
  obtain ⟨n₀, hn⟩ := h A B
  have : IsIso (t A B).hom.hom := inferInstanceAs (IsIso ((ρ.IsSatakeSystem P).ι.map (t A B).hom))
  obtain ⟨m, hm⟩ := StableSystemCat.exists_isIso (hτ A B)
  refine ⟨max n₀ m, fun a b c hb hc Y hY hY' => ?_⟩
  have := hm c (by omega)
  have hb : Function.Bijective fun f : Y ⟶ StableSystem.obj (M'.tensorObj A B).obj c =>
      f ≫ (τ A B).1 c :=
    ⟨fun f g e => (cancel_mono ((τ A B).1 c)).1 e, fun g => ⟨g ≫ inv ((τ A B).1 c), by simp⟩⟩
  exact ((hn a b c (by omega) (by omega) Y hY hY').comp
    (Set.bijOn_univ.2 hb)).congr fun f _ =>
      (gradedPre_precededPairing ψ τ A B a b c f).symm

include hτ in
set_option maxHeartbeats 2000000 in
/-- The classes for the two bracketings of a threefold product stay associated. -/
theorem isAssociatedPairings_precededPairing
    (h : @IsNaturalPairing _ _ _ _ _ _ _ _ _ _ _ ρ P M ψ) {A B C : ρ.SatakeCategory P}
    (hα : (M'.associator A B C).hom ≫ (t A (M'.tensorObj B C)).hom ≫
        M.tensorHom (𝟙 A) (t B C).hom =
      (t (M'.tensorObj A B) C).hom ≫ M.tensorHom (t A B).hom (𝟙 C) ≫ (M.associator A B C).hom)
    {αs : StableSystem.compatibleFamilies k (M.tensorObj (M.tensorObj A B) C).obj
      (M.tensorObj A (M.tensorObj B C)).obj}
    (hαs : StableSystem.Hom.mk αs = (M.associator A B C).hom.hom)
    (hM : ∃ n₀, ∀ a b c e, b ≥ a + n₀ → c ≥ b + n₀ → e ≥ c + n₀ → ∀ f, f = αs.1 e ↔
      IsAssociatedPairings externalProduct (fun U V => externalPairing U V)
        (graphComp ρ b c e) (graphComp ρ a b e) (graphComp ρ a b c) (graphComp ρ a c e)
        (graphComp_assoc ρ a b c e).symm (ψ A B b c e) (ψ (M.tensorObj A B) C a b e)
        (ψ B C a b c) (ψ A (M.tensorObj B C) a c e) ((graphLift ρ a e).map f))
    (αs' : StableSystem.compatibleFamilies k (M'.tensorObj (M'.tensorObj A B) C).obj
      (M'.tensorObj A (M'.tensorObj B C)).obj)
    (hαs' : StableSystem.Hom.mk αs' = (M'.associator A B C).hom.hom) :
    ∃ n₀, ∀ a b c e, b ≥ a + n₀ → c ≥ b + n₀ → e ≥ c + n₀ → ∀ f, f = αs'.1 e ↔
      IsAssociatedPairings externalProduct (fun U V => externalPairing U V)
        (graphComp ρ b c e) (graphComp ρ a b e) (graphComp ρ a b c) (graphComp ρ a c e)
        (graphComp_assoc ρ a b c e).symm (precededPairing ψ τ A B b c e)
        (precededPairing ψ τ (M'.tensorObj A B) C a b e) (precededPairing ψ τ B C a b c)
        (precededPairing ψ τ A (M'.tensorObj B C) a c e) ((graphLift ρ a e).map f) := by
  obtain ⟨n₀, hn⟩ := hM
  obtain ⟨ω, hω⟩ := StableSystem.Hom.mk_surjective (M.tensorHom (t A B).hom (𝟙 C)).hom
  obtain ⟨ω', hω'⟩ := StableSystem.Hom.mk_surjective (M.tensorHom (𝟙 A) (t B C).hom).hom
  obtain ⟨oC, hC, hC'⟩ := StableSystemCat.exists_mk_eq_id C.obj
  obtain ⟨oA, hA, hA'⟩ := StableSystemCat.exists_mk_eq_id A.obj
  obtain ⟨n₁, h₁⟩ := h _ _ C C (t A B).hom (𝟙 C) (τ A B) oC ω (hτ A B) hC hω
  obtain ⟨n₂, h₂⟩ := h A A _ _ (𝟙 A) (t B C).hom oA (τ B C) ω' hA (hτ B C) hω'
  have hi {D D' : ρ.SatakeCategory P} (g : D ⟶ D') [IsIso g] : IsIso g.hom :=
    inferInstanceAs (IsIso ((ρ.IsSatakeSystem P).ι.map g))
  have j₁ : IsIso (M.tensorHom (t A B).hom (𝟙 C)) :=
    @MonoidalCategory.tensor_isIso _ _ M _ _ _ _ _ _ _ _
  have j₂ : IsIso (M.tensorHom (𝟙 A) (t B C).hom) :=
    @MonoidalCategory.tensor_isIso _ _ M _ _ _ _ _ _ _ _
  have := hi (t A B).hom
  have := hi (t B C).hom
  have := hi (t (M'.tensorObj A B) C).hom
  have := hi (t A (M'.tensorObj B C)).hom
  have := hi (M.tensorHom (t A B).hom (𝟙 C))
  have := hi (M.tensorHom (𝟙 A) (t B C).hom)
  obtain ⟨m₁, i₁⟩ := StableSystemCat.exists_isIso (hτ A B)
  obtain ⟨m₂, i₂⟩ := StableSystemCat.exists_isIso (hτ B C)
  obtain ⟨m₃, i₃⟩ := StableSystemCat.exists_isIso (hτ (M'.tensorObj A B) C)
  obtain ⟨m₄, i₄⟩ := StableSystemCat.exists_isIso (hτ A (M'.tensorObj B C))
  obtain ⟨m₅, i₅⟩ := StableSystemCat.exists_isIso hω
  obtain ⟨m₆, i₆⟩ := StableSystemCat.exists_isIso hω'
  obtain ⟨m₇, h₇⟩ := StableSystemCat.exists_comp_eq
    (g := StableSystem.compFamily (τ A (M'.tensorObj B C)) ω')
    (f' := StableSystem.compFamily (τ (M'.tensorObj A B) C) ω)
    (v := (t A (M'.tensorObj B C)).hom.hom ≫ (M.tensorHom (𝟙 A) (t B C).hom).hom)
    (u' := (t (M'.tensorObj A B) C).hom.hom ≫ (M.tensorHom (t A B).hom (𝟙 C)).hom) hαs'
    (by rw [← hτ, ← hω']; rfl) (by rw [← hτ, ← hω]; rfl) hαs
    ((congrArg (fun z => z.hom) hα).trans (Category.assoc _ _ _).symm)
  refine ⟨n₀ + n₁ + n₂ + m₁ + m₂ + m₃ + m₄ + m₅ + m₆ + m₇, fun a b c e hb hc he f => ?_⟩
  have := i₁ e (by omega)
  have := i₂ c (by omega)
  have := i₃ e (by omega)
  have := i₄ e (by omega)
  have := i₅ e (by omega)
  have := i₆ e (by omega)
  have h₇ : αs'.1 e ≫ (τ A (M'.tensorObj B C)).1 e ≫ ω'.1 e =
    ((τ (M'.tensorObj A B) C).1 e ≫ ω.1 e) ≫ αs.1 e := h₇ e (by omega)
  have hn := hn a b c e (by omega) (by omega) (by omega)
  obtain ⟨⟨_, _⟩, ⟨_, _⟩, _, _⟩ := ((hn _).1 rfl).exact
  have h₁ := h₁ a b e (by omega) (by omega)
  have h₂ := h₂ a c e (by omega) (by omega)
  have hy : gradedPost (precededPairing ψ τ (M'.tensorObj A B) C a b e)
      (((externalProduct (graphAmbient ρ b e) (graphAmbient ρ a b)).map
        ((graphLift ρ b e).map ((τ A B).1 e))).app _) =
      gradedPre ((modulePullback (graphComp ρ a b e)).map
        ((graphLift ρ a e).map ((τ (M'.tensorObj A B) C).1 e ≫ ω.1 e)))
          (ψ (M.tensorObj A B) C a b e) := by
    rw [hC', CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.comp_id] at h₁
    rw [Functor.map_comp, Functor.map_comp, ← gradedPre_gradedPre, h₁, ← gradedPre_gradedPost]
    rfl
  have hy' : gradedPost (precededPairing ψ τ A (M'.tensorObj B C) a c e)
      (((externalProduct (graphAmbient ρ c e) (graphAmbient ρ a c)).obj _).map
        ((graphLift ρ a c).map ((τ B C).1 c))) =
      gradedPre ((modulePullback (graphComp ρ a c e)).map
        ((graphLift ρ a e).map ((τ A (M'.tensorObj B C)).1 e ≫ ω'.1 e)))
          (ψ A (M.tensorObj B C) a c e) := by
    rw [hA', CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, NatTrans.id_app,
      Category.id_comp] at h₂
    rw [Functor.map_comp, Functor.map_comp, ← gradedPre_gradedPre, h₂, ← gradedPre_gradedPost]
    rfl
  let f₀ := inv ((τ (M'.tensorObj A B) C).1 e ≫ ω.1 e) ≫ f ≫
    (τ A (M'.tensorObj B C)).1 e ≫ ω'.1 e
  have hβ : (graphLift ρ a e).map f ≫
      (graphLift ρ a e).map ((τ A (M'.tensorObj B C)).1 e ≫ ω'.1 e) =
      (graphLift ρ a e).map ((τ (M'.tensorObj A B) C).1 e ≫ ω.1 e) ≫ (graphLift ρ a e).map f₀ := by
    rw [← Functor.map_comp, ← Functor.map_comp, IsIso.hom_inv_id_assoc]
  have key := isAssociatedPairings_iff_of_iso (x := ψ A B b c e) (x' := ψ B C a b c)
    (hμ := (graphComp_assoc ρ a b c e).symm) ((graphLift ρ b e).map ((τ A B).1 e))
    ((graphLift ρ a c).map ((τ B C).1 c)) hβ hy hy'
  refine Iff.trans ?_ ((hn f₀).trans key.symm)
  constructor
  · rintro rfl
    exact (IsIso.inv_comp_eq _).2 h₇
  · intro h
    have e₁ := (IsIso.inv_comp_eq _).1 h
    rw [← h₇] at e₁
    exact (cancel_mono _).1 e₁

end Products

/-- **Convolution structures are carried along isomorphisms of products**: a monoidal structure with
products naturally isomorphic to those of a convolution structure, compatibly with the units and the
associativity constraints, is one itself. -/
theorem ConvolutionStructure.exists_of_iso (c : ρ.ConvolutionStructure P)
    {M' : MonoidalCategory (ρ.SatakeCategory P)}
    (t : ∀ A B : ρ.SatakeCategory P, M'.tensorObj A B ≅ c.tensorObj A B)
    (ht : ∀ {A A' B B' : ρ.SatakeCategory P} (f : A ⟶ A') (g : B ⟶ B'),
      M'.tensorHom f g ≫ (t A' B').hom = (t A B).hom ≫ c.tensorHom f g)
    (hα : ∀ A B C, (M'.associator A B C).hom ≫ (t A (M'.tensorObj B C)).hom ≫
        c.tensorHom (𝟙 A) (t B C).hom =
      (t (M'.tensorObj A B) C).hom ≫ c.tensorHom (t A B).hom (𝟙 C) ≫ (c.associator A B C).hom)
    (u : M'.tensorUnit ≅ c.tensorUnit) :
    ∃ c' : ρ.ConvolutionStructure P, c'.toMonoidalCategory = M' := by
  choose τ hτ using fun A B => StableSystem.Hom.mk_surjective (t A B).hom.hom
  have ha (A B C) := isAssociatedPairings_precededPairing t τ hτ c.isConvolutionPairing.1
    (hα A B C) (StableSystem.Hom.mk_surjective _).choose_spec
    (c.associator_iff A B C _ (StableSystem.Hom.mk_surjective _).choose_spec)
  refine ⟨{
    toMonoidalCategory := M'
    unit := ?_
    product := fun A B a b => (t A B).hom.hom ≫ c.product A B a b
    isIso_product := ?_
    natural := ?_
    pairing := precededPairing c.pairing τ
    pairing_natural := ?_
    isConvolutionPairing := ?_
    associator_iff := fun A B C => ha A B C }, rfl⟩
  · obtain ⟨n₀, h⟩ := c.unit
    obtain ⟨m, hm⟩ := StableSystemCat.exists_iso_of_iso ((ρ.IsSatakeSystem P).ι.mapIso u)
    exact ⟨max n₀ m, fun n hn => ⟨(hm n (le_of_max_le_right hn)).some ≪≫
      (h n (le_of_max_le_left hn)).some⟩⟩
  · intro A B
    obtain ⟨n₀, h⟩ := c.isIso_product A B
    have : IsIso (t A B).hom.hom :=
      inferInstanceAs (IsIso ((ρ.IsSatakeSystem P).ι.map (t A B).hom))
    refine ⟨n₀, fun a b ha hb => ⟨(h a b ha hb).1, ?_⟩⟩
    have := (h a b ha hb).2
    exact IsIso.comp_isIso
  · intro A A' B B' f g fs gs hf hg
    obtain ⟨n₀, h⟩ := c.natural f g fs gs hf hg
    refine ⟨n₀, fun a b ha hb => ?_⟩
    have e : (M'.tensorHom f g).hom ≫ (t A' B').hom.hom = (t A B).hom.hom ≫ (c.tensorHom f g).hom :=
      congrArg (fun z => z.hom) (ht f g)
    rw [← Category.assoc, e, Category.assoc, h a b ha hb, Category.assoc]
  · intro A A' B B' f fs hf
    obtain ⟨gs, hg⟩ := StableSystem.Hom.mk_surjective ((t A B).inv ≫ f ≫ (t A' B').hom).hom
    obtain ⟨n₀, h⟩ := c.pairing_natural _ gs hg
    obtain ⟨m, hm⟩ := StableSystemCat.exists_comp_eq hf (hτ A' B') (hτ A B) hg
      (congrArg (fun z => z.hom) (show f ≫ (t A' B').hom =
        (t A B).hom ≫ (t A B).inv ≫ f ≫ (t A' B').hom by simp))
    refine ⟨max n₀ m, fun a b ha hb v w e => ?_⟩
    refine gradedPre_precededPairing_eq (hm b (by omega))
      (h a b (le_of_max_le_left ha) (by omega) v w ?_)
    have e₁ : ((t A B).inv ≫ f ≫ (t A' B').hom).hom =
      (t A B).inv.hom ≫ f.hom ≫ (t A' B').hom.hom := rfl
    have e₂ : (t A B).inv.hom ≫ (t A B).hom.hom = 𝟙 _ :=
      congrArg (fun z => z.hom) (t A B).inv_hom_id
    rw [e₁, Category.assoc, Category.assoc, e, Category.assoc, reassoc_of% e₂]
  · refine ⟨isNaturalPairing_precededPairing t τ hτ ht c.isConvolutionPairing.1,
      isUniversalPairing_precededPairing t τ hτ c.isConvolutionPairing.2.1, fun A B C αs hαs => ?_⟩
    obtain ⟨n₀, h⟩ := ha A B C αs hαs
    exact ⟨n₀, fun a b c e hb hc he => (h a b c e hb hc he _).1 rfl⟩

/-- **A monoidal structure on the Satake category is convolution as soon as the identity is a
monoidal functor to it from a convolution structure.** -/
theorem ConvolutionStructure.exists_of_monoidal (c : ρ.ConvolutionStructure P)
    (M : MonoidalCategory (ρ.SatakeCategory P))
    (F : @Functor.Monoidal _ _ c.toMonoidalCategory _ _ M (𝟭 (ρ.SatakeCategory P))) :
    ∃ c' : ρ.ConvolutionStructure P, c'.toMonoidalCategory = M :=
  c.exists_of_iso (fun A B => @Functor.Monoidal.μIso _ _ c.toMonoidalCategory _ _ M (𝟭 _) F A B)
    (fun f g => @Functor.LaxMonoidal.μ_natural _ _ c.toMonoidalCategory _ _ M (𝟭 _) F.toLaxMonoidal
      _ _ _ _ f g)
    (fun A B C => F.id_associator A B C)
    (@Functor.Monoidal.εIso _ _ c.toMonoidalCategory _ _ M (𝟭 _) F)

end LanglandsStatement.MatrixRealisation

end
