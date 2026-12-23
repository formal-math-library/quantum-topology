/-
Complexes of 1-morphisms that commute with 1-morphisms.
-/
import Canon.Lemmas.FoamCategories.Complexes.HorizontalLaws
import Canon.Lemmas.FoamCategories.Invariance.Exchange
import Canon.Lemmas.FoamCategories.Invariance.HomotopyCancellation
import Canon.Lemmas.FoamCategories.Invariance.RetractDecomposition
import Canon.Lemmas.FoamCategories.Invariance.Multiplicity
import Canon.Lemmas.FoamCategories.Invariance.SingleTerms

/-!
# Complexes that commute with 1-morphisms

A complex `X` at `a` and a complex `X'` at `b` commute along a 1-morphism `f : a ⟶ b` when
`f X' ≃ X f`.  This is closed under composites, and it holds for `X = T L`, `X' = T' L'` when `f`
passes `T` at the price of a complex `C` that passes `L` giving `f` back.  If `X` commutes along
`f` with an identity, `g : b ⟶ a` is arbitrary and `f g` is a sum of shifts of `𝟙 a`, then the
same sum of shifts of `X` is homotopy equivalent to that sum of shifts of `𝟙 a`, so `X` is the
identity as soon as those shifts form a triangular family.

## Main results

* `FoamCat.singleComplex`, `FoamCat.hcompComplexSingleIso`.
* `FoamCat.CommutesAlong`, `FoamCat.CommutesAlong.of_slides`, `FoamCat.CommutesAlong.trans`.
* `FoamCat.nonempty_homotopyEquiv_identity_of_commutesAlong`: the cancellation.
-/

open CategoryTheory CategoryTheory.Bicategory Limits HomologicalComplex

universe w v u

noncomputable section

namespace FoamCat

variable {B : Type u} [Bicategory.{w, v} B] [∀ a b : B, Preadditive (a ⟶ b)]
  [∀ a b : B, HasFiniteBiproducts (a ⟶ b)] [LocallyPreadditive B]

omit [∀ a b : B, HasFiniteBiproducts (a ⟶ b)] in
/-- Composition with a fixed 1-morphism on the right is additive. -/
instance postcomposing_obj_additive (a b c : B) (f : b ⟶ c) :
    ((postcomposing a b c).obj f).Additive :=
  ⟨LocallyPreadditive.add_whiskerRight _ _ f⟩

/-- A 1-morphism as a complex alone in degree `0`. -/
def singleComplex {a b : B} (f : a ⟶ b) : BoundedHomComplex a b :=
  haveI : HasZeroObject (a ⟶ b) := hasZeroObject_of_hasFiniteBiproducts _
  ⟨(single (a ⟶ b) (ComplexShape.up ℤ) 0).obj f, isBounded_single f 0⟩

/-- Composing a complex with a 1-morphism is composing its terms with it. -/
def hcompComplexSingleIso {a b c : B} (K : BoundedHomComplex a b) (f : b ⟶ c) :
    (hcompComplex K (singleComplex f)).1 ≅
      (((postcomposing a b c).obj f).mapHomologicalComplex (ComplexShape.up ℤ)).obj K.1 :=
  haveI := precomposing_additive a b c
  haveI : ∀ g : a ⟶ b, ((precomposing a b c).obj g).Additive := precomposing_obj_additive a b c
  haveI : ∀ g : b ⟶ c, ((precomposing a b c).flip.obj g).Additive :=
    fun g => ⟨LocallyPreadditive.add_whiskerRight _ _ g⟩
  haveI : (precomposing a b c).flip.Additive :=
    ⟨fun {_ _ η θ} => by ext g; exact LocallyPreadditive.whiskerLeft_add g η θ⟩
  haveI : HasZeroObject (b ⟶ c) := hasZeroObject_of_hasFiniteBiproducts _
  haveI := hasMapBifunctor_of_isBounded (precomposing a b c) K.2 (singleComplex f).2
  haveI := hasMapBifunctor_of_isBounded (precomposing a b c).flip (singleComplex f).2 K.2
  haveI : HasMapBifunctor ((single (b ⟶ c) (ComplexShape.up ℤ) 0).obj f) K.1
      (precomposing a b c).flip (ComplexShape.up ℤ) :=
    hasMapBifunctor_of_isBounded (precomposing a b c).flip (isBounded_single f 0) K.2
  mapBifunctorExchangeIso (ComplexShape.up ℤ) (F := precomposing a b c)
      (G := (precomposing a b c).flip) (Iso.refl _) K.1 (singleComplex f).1 ≪≫
    (mapBifunctorSingleIso (precomposing a b c).flip f K.1).symm

/-- The complexes `X` at `a` and `X'` at `b` commute along `f`. -/
def CommutesAlong {a b : B} (X : BoundedHomComplex a a) (X' : BoundedHomComplex b b)
    (f : a ⟶ b) : Prop :=
  Nonempty (HomotopyEquiv (hcompComplex (singleComplex f) X').1
    (hcompComplex X (singleComplex f)).1)

/-- Two 1-morphisms in degree `0` compose to their composite in degree `0`. -/
theorem nonempty_hcompComplex_singleComplex {a b c : B} (f : a ⟶ b) (g : b ⟶ c) :
    Nonempty (HomotopyEquiv (hcompComplex (singleComplex f) (singleComplex g)).1
      (singleComplex (f ≫ g)).1) :=
  haveI : ∀ a b : B, HasZeroObject (a ⟶ b) := fun _ _ => hasZeroObject_of_hasFiniteBiproducts _
  nonempty_hcompComplex_single ⟨HomotopyEquiv.refl _⟩ ⟨HomotopyEquiv.refl _⟩

/-- Isomorphic 1-morphisms give homotopy equivalent complexes. -/
def singleComplexEquiv {a b : B} {f g : a ⟶ b} (e : f ≅ g) :
    HomotopyEquiv (singleComplex f).1 (singleComplex g).1 :=
  haveI : HasZeroObject (a ⟶ b) := hasZeroObject_of_hasFiniteBiproducts _
  HomotopyEquiv.ofIso ((single (a ⟶ b) (ComplexShape.up ℤ) 0).mapIso e)

namespace CommutesAlong

variable {a b c : B} {X : BoundedHomComplex a a} {X' : BoundedHomComplex b b}
  {X'' : BoundedHomComplex c c}

/-- Commuting is kept by isomorphisms of the 1-morphism. -/
theorem of_iso {f g : a ⟶ b} (e : f ≅ g) : CommutesAlong X X' f → CommutesAlong X X' g :=
  fun ⟨h⟩ => ⟨(hcompComplexHomotopyEquiv (singleComplexEquiv e.symm) (.refl _)).trans
    (h.trans (hcompComplexHomotopyEquiv (.refl _) (singleComplexEquiv e)))⟩

/-- Commuting along composites. -/
theorem trans {f : a ⟶ b} {g : b ⟶ c} :
    CommutesAlong X X' f → CommutesAlong X' X'' g → CommutesAlong X X'' (f ≫ g) := by
  rintro ⟨hf⟩ ⟨hg⟩
  obtain ⟨e⟩ := nonempty_hcompComplex_singleComplex f g
  refine ⟨(hcompComplexHomotopyEquiv e.symm (.refl _)).trans ?_⟩
  refine (HomotopyEquiv.ofIso (hcompComplexAssociator _ _ _)).trans ?_
  refine (hcompComplexHomotopyEquiv (.refl _) hg).trans ?_
  refine (HomotopyEquiv.ofIso (hcompComplexAssociator _ _ _).symm).trans ?_
  refine (hcompComplexHomotopyEquiv hf (.refl _)).trans ?_
  exact (HomotopyEquiv.ofIso (hcompComplexAssociator _ _ _)).trans
    (hcompComplexHomotopyEquiv (.refl _) e)

end CommutesAlong

/-- A 1-morphism that slides through `T` into `S` and a complex `S` that slides through `L` back
into the 1-morphism make the composites of `T` and `L` commute along it. -/
theorem CommutesAlong.of_slides {a a' b b' : B} {T : BoundedHomComplex a a'}
    {L : BoundedHomComplex a' a} {T' : BoundedHomComplex b b'} {L' : BoundedHomComplex b' b}
    {f : a ⟶ b} {S : BoundedHomComplex a' b'}
    (h₁ : Nonempty (HomotopyEquiv (hcompComplex (singleComplex f) T').1 (hcompComplex T S).1))
    (h₂ : Nonempty (HomotopyEquiv (hcompComplex S L').1 (hcompComplex L (singleComplex f)).1)) :
    CommutesAlong (hcompComplex T L) (hcompComplex T' L') f := by
  obtain ⟨h₁⟩ := h₁
  obtain ⟨h₂⟩ := h₂
  refine ⟨(HomotopyEquiv.ofIso (hcompComplexAssociator _ _ _).symm).trans ?_⟩
  refine (hcompComplexHomotopyEquiv h₁ (.refl _)).trans ?_
  refine (HomotopyEquiv.ofIso (hcompComplexAssociator _ _ _)).trans ?_
  exact (hcompComplexHomotopyEquiv (.refl _) h₂).trans
    (HomotopyEquiv.ofIso (hcompComplexAssociator _ _ _).symm)

variable {k : Type*} [Field k] [∀ a b : B, Linear k (a ⟶ b)]

/-- **Cancellation along a path.**  If `X` commutes along `f` with a complex homotopy equivalent
to the identity and `f g` is a non-empty sum of members of a triangular family `U` of shifts of
the identity, then `X` is homotopy equivalent to the identity. -/
theorem nonempty_homotopyEquiv_identity_of_commutesAlong {a b : B} (U : ℤ → (a ⟶ a))
    (hU : IsTriangular k U) (eU : ∀ s t, U t ≫ U s ≅ U (s + t)) (e₀ : U 0 ≅ 𝟙 a)
    {X : BoundedHomComplex a a} {X' : BoundedHomComplex b b} {f : a ⟶ b} {g : b ⟶ a}
    (hf : CommutesAlong X X' f)
    (hX' : Nonempty (HomotopyEquiv X'.1 (identityComplex b).1))
    {P : LaurentPolynomial ℤ} (hP : P ≠ 0) (hfg : HasMultiplicity U (f ≫ g) P) :
    Nonempty (HomotopyEquiv X.1 (identityComplex a).1) := by
  obtain ⟨hf⟩ := hf
  obtain ⟨hX'⟩ := hX'
  obtain ⟨M, _, _, d, ⟨D⟩, rfl⟩ := hfg
  have : Nonempty M := by
    by_contra hM
    have := not_nonempty_iff.1 hM
    exact hP (Finset.sum_of_isEmpty _)
  have : HasZeroObject (a ⟶ a) := hasZeroObject_of_hasFiniteBiproducts _
  have : ∀ s, ((postcomposing a a a).obj (U s)).Additive :=
    fun s => ⟨LocallyPreadditive.add_whiskerRight _ _ _⟩
  obtain ⟨efg⟩ := nonempty_hcompComplex_singleComplex f g
  obtain ⟨eb⟩ := nonempty_hcompComplex_singleComplex f (𝟙 b)
  have h₁ : HomotopyEquiv (singleComplex f).1 (hcompComplex X (singleComplex f)).1 :=
    (singleComplexEquiv (ρ_ f).symm).trans
      (eb.symm.trans ((hcompComplexHomotopyEquiv (.refl _) hX'.symm).trans hf))
  have h₂ : HomotopyEquiv (singleComplex (f ≫ g)).1
      (hcompComplex X (singleComplex (f ≫ g))).1 :=
    efg.symm.trans ((hcompComplexHomotopyEquiv h₁ (.refl _)).trans
      ((HomotopyEquiv.ofIso (hcompComplexAssociator _ _ _)).trans
        (hcompComplexHomotopyEquiv (.refl _) efg)))
  let pre : ∀ W : a ⟶ a, HomotopyCategory (a ⟶ a) (ComplexShape.up ℤ) := fun W =>
    (HomotopyCategory.quotient _ _).obj
      ((((postcomposing a a a).obj W).mapHomologicalComplex (ComplexShape.up ℤ)).obj X.1)
  let G : (a ⟶ a) ⥤ HomotopyCategory (a ⟶ a) (ComplexShape.up ℤ) :=
    { obj := pre
      map := fun η => (HomotopyCategory.quotient _ _).map
        ((NatTrans.mapHomologicalComplex ((postcomposing a a a).map η) _).app X.1)
      map_id := fun W => by
        rw [← CategoryTheory.Functor.map_id]
        congr 1
        ext m
        simp
      map_comp := fun η θ => by
        rw [← Functor.map_comp]
        congr 1
        ext m
        simp }
  have : G.Additive := ⟨fun {_ _ η θ} => by
    show (HomotopyCategory.quotient _ _).map _ = _ + _
    refine Eq.trans (congrArg _ ?_) ((HomotopyCategory.quotient _ _).map_add)
    ext m
    exact LocallyPreadditive.whiskerLeft_add _ η θ⟩
  let DY := (D.mapId ((single (a ⟶ a) (ComplexShape.up ℤ) 0) ⋙ HomotopyCategory.quotient _ _))
  let eW : (single (a ⟶ a) (ComplexShape.up ℤ) 0 ⋙ HomotopyCategory.quotient _ _).obj (f ≫ g) ≅
      G.obj (f ≫ g) :=
    HomotopyCategory.isoOfHomotopyEquiv
      (h₂.trans (HomotopyEquiv.ofIso (hcompComplexSingleIso X (f ≫ g))))
  let DX := ((D.mapId G).congrObj fun j => Iso.refl (pre (U (d j))))
  obtain ⟨e⟩ := nonempty_homotopyEquiv_single_of_multiples (k := k) (Y := U)
    (fun s => (postcomposing a a a).obj (U s)) hU (fun s t => eU s t)
    (fun s t => NatIso.ofComponents (fun W => α_ W (U t) (U s) ≪≫ whiskerLeftIso W (eU s t))
      (fun {W W'} η => by
        show η ▷ U t ▷ U s ≫ (α_ W' (U t) (U s)).hom ≫ W' ◁ (eU s t).hom =
          ((α_ W (U t) (U s)).hom ≫ W ◁ (eU s t).hom) ≫ η ▷ U (s + t)
        rw [Category.assoc, associator_naturality_left_assoc, ← whisker_exchange]))
    (NatIso.ofComponents (fun W => whiskerLeftIso W e₀ ≪≫ ρ_ W)
      (fun {W W'} η => by
        show η ▷ U 0 ≫ W' ◁ e₀.hom ≫ (ρ_ W').hom = (W ◁ e₀.hom ≫ (ρ_ W).hom) ≫ η
        rw [Category.assoc, ← whisker_exchange_assoc, rightUnitor_naturality]))
    X.1 d DX
    { incl := fun j => DY.incl j ≫ eW.hom
      proj := fun j => eW.inv ≫ DY.proj j
      incl_proj_self := fun j hj => by simp [DY.incl_proj_self j hj]
      incl_proj_of_ne := fun i hi j hj hij => by simp [DY.incl_proj_of_ne i hi j hj hij]
      sum_proj_incl := by
        simp only [Category.assoc, ← Preadditive.comp_sum]
        simp only [← Category.assoc (DY.proj _), ← Preadditive.sum_comp, DY.sum_proj_incl]
        simp }
  exact ⟨e.trans (singleComplexEquiv e₀)⟩

end FoamCat

end
