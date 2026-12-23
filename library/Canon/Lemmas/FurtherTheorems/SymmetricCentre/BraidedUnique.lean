/-
Deligne products of braided monoidal categories are unique.
-/
import Canon.Lemmas.PrTensor.ProductUnique
import Canon.Lemmas.TensorCat.CentralUnitEnd
import Canon.Lemmas.TensorCat.Dual.ProductAssociativeEquivalence
import Canon.TensorCat.Functor

/-!
# Braided Deligne products are unique

Let `A` and `A'` be `k`-linear braided monoidal categories, and let `T : A × A' ⥤ B` exhibit the
`k`-linear braided monoidal category `B` as their Deligne tensor product: `T` is monoidal and
braided for the componentwise structure of `A × A'`, and universal among the right exact bilinear
functors.
If the tensor product of `B` is right exact and linear in each variable, then `B` is determined by
this up to an equivalence of braided monoidal categories that is compatible with `T`. No finiteness
or semisimplicity is needed: a natural transformation of right exact linear functors out of `B` is
determined by its components at the objects `T (a, a')`, and so are those of two or three variables.

* `FurtherTheorems.SymmetricCentre.eq_of_eq_on_pairs`, `FurtherTheorems.SymmetricCentre.exists_natIso₂`:
  natural families of morphisms are determined by, and can be defined on, the objects `T (a, a')`.
* `FurtherTheorems.SymmetricCentre.exists_monoidal`: a right exact linear functor `e` out of `B` with a
  monoidal composite `T ⋙ e` is monoidal.
* `FurtherTheorems.SymmetricCentre.exists_braidedEquivalence`: braided Deligne products are unique.
-/

noncomputable section

namespace FurtherTheorems.SymmetricCentre

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat PrTensorLemmas

open Functor.LaxMonoidal Functor.OplaxMonoidal

universe w v u

section Pairs

variable {k : Type w} [Field k]
  {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M]
  {N : Type u} [Category.{v} N] [Preadditive N] [Linear k N]
  {P : Type u} [Category.{v} P] [Preadditive P] [Linear k P]
  {L : Type u} [Category.{v} L] [Preadditive L] [Linear k L]
  {T : M × N ⥤ P} (hT : IsDeligneTensorProduct k (Functor.curry.obj T))
  (hL : ∃ a : Abelian L, a.toPreadditive = ‹Preadditive L›)

include hT hL

/-- Two natural families of morphisms between the values of right exact linear functors out of a
Deligne tensor product are equal if they agree at the pairs. -/
theorem eq_of_eq_on_pairs {G G' : P ⥤ L} (hG : IsRightExactLinear k G)
    (hG' : IsRightExactLinear k G') (a b : ∀ x : P, G.obj x ⟶ G'.obj x)
    (ha : ∀ {x y : P} (f : x ⟶ y), G.map f ≫ a y = a x ≫ G'.map f)
    (hb : ∀ {x y : P} (f : x ⟶ y), G.map f ≫ b y = b x ≫ G'.map f)
    (h : ∀ p : M × N, a (T.obj p) = b (T.obj p)) (x : P) : a x = b x :=
  congrArg (fun σ => NatTrans.app σ x) (hT.natTrans_ext hL hG hG'
    (γ := ⟨a, fun _ _ f => ha f⟩) (γ' := ⟨b, fun _ _ f => hb f⟩) fun m n => h (m, n))

/-- Morphisms between the values at the pairs of two right exact linear functors out of a Deligne
tensor product, natural in the pair, extend to a natural transformation. -/
theorem exists_natTrans_of_pairs {G G' : P ⥤ L} (hG : IsRightExactLinear k G)
    (hG' : IsRightExactLinear k G') (θ : ∀ p : M × N, G.obj (T.obj p) ⟶ G'.obj (T.obj p))
    (hθ : ∀ {p q : M × N} (f : p ⟶ q), G.map (T.map f) ≫ θ q = θ p ≫ G'.map (T.map f)) :
    ∃ α : G ⟶ G', ∀ p : M × N, α.app (T.obj p) = θ p := by
  obtain ⟨γ, hγ⟩ := hT.exists_natTrans_app hL hG hG' (fun m n => θ (m, n)) fun {m m' n n'} f g => by
    have h : ((Functor.curry.obj T).map f).app n ≫ ((Functor.curry.obj T).obj m').map g =
        T.map (Prod.mkHom f g) := (T.map_comp _ _).symm.trans (congrArg T.map (Prod.ext
      (Category.comp_id f) (Category.id_comp g)))
    rw [h]
    exact hθ (Prod.mkHom f g)
  exact ⟨γ, fun p => hγ p.1 p.2⟩

/-- Isomorphisms between the values at the pairs of two right exact linear functors out of a Deligne
tensor product, natural in the pair, extend to a natural isomorphism. -/
theorem exists_natIso_of_pairs {G G' : P ⥤ L} (hG : IsRightExactLinear k G)
    (hG' : IsRightExactLinear k G') (θ : T ⋙ G ≅ T ⋙ G') :
    ∃ α : G ≅ G', ∀ p : M × N, α.hom.app (T.obj p) = θ.hom.app p := by
  obtain ⟨α, hα⟩ := exists_natTrans_of_pairs hT hL hG hG' (fun p => θ.hom.app p)
    fun f => θ.hom.naturality f
  obtain ⟨β, hβ⟩ := exists_natTrans_of_pairs hT hL hG' hG (fun p => θ.inv.app p)
    fun f => θ.inv.naturality f
  refine ⟨⟨α, β, hT.natTrans_ext hL hG hG fun m n => ?_, hT.natTrans_ext hL hG' hG' fun m n => ?_⟩,
    hα⟩
  · exact (congrArg₂ (· ≫ ·) (hα (m, n)) (hβ (m, n))).trans (θ.hom_inv_id_app (m, n))
  · exact (congrArg₂ (· ≫ ·) (hβ (m, n)) (hα (m, n))).trans (θ.inv_hom_id_app (m, n))

/-- Two natural transformations between right exact bilinear functors of two variables out of a
Deligne tensor product are equal if they agree at the pairs. -/
theorem natTrans_ext_of_pairs₂ {F₁ F₂ : P ⥤ P ⥤ L} (h₁ : IsRightExactBilinear k F₁)
    (h₂ : IsRightExactBilinear k F₂) {α β : F₁ ⟶ F₂}
    (h : ∀ p q : M × N, (α.app (T.obj p)).app (T.obj q) = (β.app (T.obj p)).app (T.obj q)) :
    α = β := by
  have hA : ∀ p : M × N, α.app (T.obj p) = β.app (T.obj p) := fun p =>
    hT.natTrans_ext hL (h₁.1 _) (h₂.1 _) fun m n => h p (m, n)
  ext x y
  have hB : ((flipFunctor P P L).map α).app y = ((flipFunctor P P L).map β).app y :=
    hT.natTrans_ext hL (h₁.2 y) (h₂.2 y) fun m n => congrArg (fun σ => NatTrans.app σ y) (hA (m, n))
  exact congrArg (fun σ => NatTrans.app σ x) hB

/-- Morphisms between the values at the pairs of two right exact bilinear functors of two variables
out of a Deligne tensor product, natural in each pair, extend to a natural transformation. -/
theorem exists_natTrans_of_pairs₂ {F₁ F₂ : P ⥤ P ⥤ L} (h₁ : IsRightExactBilinear k F₁)
    (h₂ : IsRightExactBilinear k F₂)
    (θ : ∀ p q : M × N, (F₁.obj (T.obj p)).obj (T.obj q) ⟶ (F₂.obj (T.obj p)).obj (T.obj q))
    (hθ₁ : ∀ {p p' : M × N} (f : p ⟶ p') (q : M × N),
      (F₁.map (T.map f)).app (T.obj q) ≫ θ p' q = θ p q ≫ (F₂.map (T.map f)).app (T.obj q))
    (hθ₂ : ∀ (p : M × N) {q q' : M × N} (g : q ⟶ q'),
      (F₁.obj (T.obj p)).map (T.map g) ≫ θ p q' = θ p q ≫ (F₂.obj (T.obj p)).map (T.map g)) :
    ∃ α : F₁ ⟶ F₂, ∀ p q : M × N, (α.app (T.obj p)).app (T.obj q) = θ p q := by
  choose a ha using fun p : M × N =>
    exists_natTrans_of_pairs hT hL (h₁.1 (T.obj p)) (h₂.1 (T.obj p)) (θ p) (hθ₂ p)
  have h1b : ∀ {p p' : M × N} (f : p ⟶ p'),
      F₁.map (T.map f) ≫ a p' = a p ≫ F₂.map (T.map f) := fun {p p'} f =>
    hT.natTrans_ext hL (h₁.1 _) (h₂.1 _) fun m n =>
      (congrArg (_ ≫ ·) (ha p' (m, n))).trans ((hθ₁ f (m, n)).trans
        (congrArg (· ≫ _) (ha p (m, n)).symm))
  choose b hb using fun y : P =>
    exists_natTrans_of_pairs hT hL (h₁.2 y) (h₂.2 y) (fun p => (a p).app y)
      fun f => congrArg (fun σ => NatTrans.app σ y) (h1b f)
  have h2b : ∀ {y y' : P} (g : y ⟶ y'),
      F₁.flip.map g ≫ b y' = b y ≫ F₂.flip.map g := fun {y y'} g =>
    hT.natTrans_ext hL (h₁.2 y) (h₂.2 y') fun m n =>
      (congrArg (_ ≫ ·) (hb y' (m, n))).trans (((a (m, n)).naturality g).trans
        (congrArg (· ≫ _) (hb y (m, n)).symm))
  refine ⟨{ app := fun x =>
              { app := fun y => (b y).app x
                naturality := fun y y' g => congrArg (fun σ => NatTrans.app σ x) (h2b g) }
            naturality := fun x x' f => by
              ext y
              exact (b y).naturality f }, fun p q => (hb (T.obj q) p).trans (ha p q)⟩

/-- Isomorphisms between the values at the pairs of two right exact bilinear functors of two
variables out of a Deligne tensor product, natural in each pair, extend to a natural isomorphism. -/
theorem exists_natIso₂ {F₁ F₂ : P ⥤ P ⥤ L} (h₁ : IsRightExactBilinear k F₁)
    (h₂ : IsRightExactBilinear k F₂)
    (θ : ∀ p q : M × N, (F₁.obj (T.obj p)).obj (T.obj q) ≅ (F₂.obj (T.obj p)).obj (T.obj q))
    (hθ₁ : ∀ {p p' : M × N} (f : p ⟶ p') (q : M × N),
      (F₁.map (T.map f)).app (T.obj q) ≫ (θ p' q).hom =
        (θ p q).hom ≫ (F₂.map (T.map f)).app (T.obj q))
    (hθ₂ : ∀ (p : M × N) {q q' : M × N} (g : q ⟶ q'),
      (F₁.obj (T.obj p)).map (T.map g) ≫ (θ p q').hom =
        (θ p q).hom ≫ (F₂.obj (T.obj p)).map (T.map g)) :
    ∃ φ : F₁ ≅ F₂, ∀ p q : M × N, (φ.hom.app (T.obj p)).app (T.obj q) = (θ p q).hom := by
  obtain ⟨α, hα⟩ := exists_natTrans_of_pairs₂ hT hL h₁ h₂ (fun p q => (θ p q).hom) hθ₁ hθ₂
  obtain ⟨β, hβ⟩ := exists_natTrans_of_pairs₂ hT hL h₂ h₁ (fun p q => (θ p q).inv)
    (fun f q => by rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp, hθ₁])
    (fun p _ _ g => by rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp, hθ₂])
  refine ⟨⟨α, β, ?_, ?_⟩, hα⟩
  · refine natTrans_ext_of_pairs₂ hT hL h₁ h₁ fun p q => ?_
    rw [NatTrans.comp_app, NatTrans.comp_app, hα, hβ, Iso.hom_inv_id]
    rfl
  · refine natTrans_ext_of_pairs₂ hT hL h₂ h₂ fun p q => ?_
    rw [NatTrans.comp_app, NatTrans.comp_app, hα, hβ, Iso.inv_hom_id]
    rfl

end Pairs

section Monoidal

variable {k : Type w} [Field k]
  {A : Type u} [Category.{v} A] [Preadditive A] [Linear k A] [MonoidalCategory A]
  {A' : Type u} [Category.{v} A'] [Preadditive A'] [Linear k A'] [MonoidalCategory A']
  {B : Type u} [Category.{v} B] [Preadditive B] [Linear k B] [MonoidalCategory B]
  {B' : Type u} [Category.{v} B'] [Preadditive B'] [Linear k B'] [MonoidalCategory B']
  {T : A × A' ⥤ B} [T.Monoidal] {T' : A × A' ⥤ B'} [T'.Monoidal]
  (hT : IsDeligneTensorProduct k (Functor.curry.obj T))
  (hB : IsRightExactBilinear k (curriedTensor B))
  (hL : ∃ a : Abelian B', a.toPreadditive = ‹Preadditive B'›)
  (hB' : IsRightExactBilinear k (curriedTensor B'))
  {e : B ⥤ B'} (he : IsRightExactLinear k e) (i : T ⋙ e ≅ T')

include hT hB hL hB' he

/-- The comparison of the tensor products at the pairs extends to all objects. -/
theorem exists_tensorator : ∃ m : ∀ x y : B, e.obj x ⊗ e.obj y ≅ e.obj (x ⊗ y),
    (∀ {x x' : B} (f : x ⟶ x') (y : B),
      e.map f ▷ e.obj y ≫ (m x' y).hom = (m x y).hom ≫ e.map (f ▷ y)) ∧
    (∀ (x : B) {y y' : B} (g : y ⟶ y'),
      e.obj x ◁ e.map g ≫ (m x y').hom = (m x y).hom ≫ e.map (x ◁ g)) ∧
    ∀ p q : A × A', (m (T.obj p) (T.obj q)).hom = (pureTensorIso T T' i p q).hom := by
  obtain ⟨φ, hφ⟩ := exists_natIso₂ hT hL
    (F₁ := e ⋙ curriedTensor B' ⋙ (Functor.whiskeringLeft B B' B').obj e)
    (F₂ := curriedTensor B ⋙ (Functor.whiskeringRight B B B').obj e)
    ⟨fun x => he.comp (hB'.1 (e.obj x)), fun y => he.comp (hB'.2 (e.obj y))⟩ (hB.postcomp he)
    (pureTensorIso T T' i) (fun f q => pureTensorIso_natural_left T T' i f q)
    (fun p _ _ g => pureTensorIso_natural_right T T' i p g)
  exact ⟨fun x y => (φ.app x).app y,
    fun f y => congrArg (fun σ => NatTrans.app σ y) (φ.hom.naturality f),
    fun x _ _ g => (φ.hom.app x).naturality g, hφ⟩

/-- A right exact linear functor out of a Deligne tensor product of monoidal categories with a
monoidal composite `T ⋙ e` is monoidal. -/
theorem exists_monoidal : ∃ _ : e.Monoidal, NatTrans.IsMonoidal i.hom ∧
    ∀ p q : A × A', μ e (T.obj p) (T.obj q) = (pureTensorIso T T' i p q).hom := by
  obtain ⟨m, hl, hr, hm⟩ := exists_tensorator hT hB hL hB' he i
  have h₃ : ∀ (p q : A × A') (z : B),
      (m (T.obj p) (T.obj q)).hom ▷ e.obj z ≫ (m (T.obj p ⊗ T.obj q) z).hom ≫
          e.map (α_ (T.obj p) (T.obj q) z).hom =
        (α_ (e.obj (T.obj p)) (e.obj (T.obj q)) (e.obj z)).hom ≫
          e.obj (T.obj p) ◁ (m (T.obj q) z).hom ≫ (m (T.obj p) (T.obj q ⊗ z)).hom := fun p q =>
    eq_of_eq_on_pairs hT hL
      (G := e ⋙ tensorLeft (e.obj (T.obj p) ⊗ e.obj (T.obj q)))
      (G' := tensorLeft (T.obj q) ⋙ tensorLeft (T.obj p) ⋙ e)
      (he.comp (hB'.1 _)) ((hB.1 _).comp ((hB.1 _).comp he)) _ _
      (fun h => assoc_left_natural₃ hr _ _ h) (fun h => assoc_right_natural₃ hr _ _ h)
      (fun r => associativity_of_pureTensorIso T T' i (fun x y => (m x y).hom) hm hl hr p q r)
  have h₂ : ∀ (p : A × A') (y z : B),
      (m (T.obj p) y).hom ▷ e.obj z ≫ (m (T.obj p ⊗ y) z).hom ≫ e.map (α_ (T.obj p) y z).hom =
        (α_ (e.obj (T.obj p)) (e.obj y) (e.obj z)).hom ≫
          e.obj (T.obj p) ◁ (m y z).hom ≫ (m (T.obj p) (y ⊗ z)).hom :=
    fun p y z => eq_of_eq_on_pairs hT hL
      (G := e ⋙ tensorLeft (e.obj (T.obj p)) ⋙ tensorRight (e.obj z))
      (G' := tensorRight z ⋙ tensorLeft (T.obj p) ⋙ e)
      (he.comp ((hB'.1 _).comp (hB'.2 _))) ((hB.2 _).comp ((hB.1 _).comp he))
      (fun y => (m (T.obj p) y).hom ▷ e.obj z ≫ (m (T.obj p ⊗ y) z).hom ≫
        e.map (α_ (T.obj p) y z).hom)
      (fun y => (α_ (e.obj (T.obj p)) (e.obj y) (e.obj z)).hom ≫
        e.obj (T.obj p) ◁ (m y z).hom ≫ (m (T.obj p) (y ⊗ z)).hom)
      (fun g => assoc_left_natural₂ hl hr _ g _) (fun g => assoc_right_natural₂ hl hr _ g _)
      (fun q => h₃ p q z) y
  let c : e.CoreMonoidal :=
    { εIso := pureUnitIso T T' i
      μIso := m
      μIso_hom_natural_left := hl
      μIso_hom_natural_right := fun x f => hr x f
      associativity := fun x y z => eq_of_eq_on_pairs hT hL
        (G := e ⋙ tensorRight (e.obj y) ⋙ tensorRight (e.obj z)) (G' := tensorRight (y ⊗ z) ⋙ e)
        (he.comp ((hB'.2 _).comp (hB'.2 _))) ((hB.2 _).comp he)
        (fun x => (m x y).hom ▷ e.obj z ≫ (m (x ⊗ y) z).hom ≫ e.map (α_ x y z).hom)
        (fun x => (α_ (e.obj x) (e.obj y) (e.obj z)).hom ≫ e.obj x ◁ (m y z).hom ≫
          (m x (y ⊗ z)).hom)
        (fun f => assoc_left_natural₁ hl f _ _) (fun f => assoc_right_natural₁ hl f _ _)
        (fun p => h₂ p y z) x
      left_unitality := eq_of_eq_on_pairs hT hL (G := e ⋙ tensorLeft (𝟙_ B')) (G' := e)
        (he.comp (hB'.1 _)) he (fun x => (λ_ (e.obj x)).hom)
        (fun x => (pureUnitIso T T' i).hom ▷ e.obj x ≫ (m (𝟙_ B) x).hom ≫ e.map (λ_ x).hom)
        (fun f => leftUnitor_naturality (e.map f))
        (fun {x y} f => by
          change 𝟙_ B' ◁ e.map f ≫ (pureUnitIso T T' i).hom ▷ e.obj y ≫ (m (𝟙_ B) y).hom ≫
            e.map (λ_ y).hom = ((pureUnitIso T T' i).hom ▷ e.obj x ≫ (m (𝟙_ B) x).hom ≫
              e.map (λ_ x).hom) ≫ e.map f
          rw [whisker_exchange_assoc, reassoc_of% (hr (𝟙_ B) f), ← e.map_comp,
            leftUnitor_naturality, e.map_comp]
          simp only [Category.assoc])
        (fun p => left_unitality_of_pureTensorIso T T' i (fun x y => (m x y).hom) hm hl p)
      right_unitality := eq_of_eq_on_pairs hT hL (G := e ⋙ tensorRight (𝟙_ B')) (G' := e)
        (he.comp (hB'.2 _)) he (fun x => (ρ_ (e.obj x)).hom)
        (fun x => e.obj x ◁ (pureUnitIso T T' i).hom ≫ (m x (𝟙_ B)).hom ≫ e.map (ρ_ x).hom)
        (fun f => rightUnitor_naturality (e.map f))
        (fun {x y} f => by
          change e.map f ▷ 𝟙_ B' ≫ e.obj y ◁ (pureUnitIso T T' i).hom ≫ (m y (𝟙_ B)).hom ≫
            e.map (ρ_ y).hom = (e.obj x ◁ (pureUnitIso T T' i).hom ≫ (m x (𝟙_ B)).hom ≫
              e.map (ρ_ x).hom) ≫ e.map f
          rw [← whisker_exchange_assoc, reassoc_of% (hl f (𝟙_ B)), ← e.map_comp,
            rightUnitor_naturality, e.map_comp]
          simp only [Category.assoc])
        (fun p => right_unitality_of_pureTensorIso T T' i (fun x y => (m x y).hom) hm hr p) }
  let M := c.toMonoidal
  refine ⟨M, ⟨?_, fun p q => ?_⟩, hm⟩
  · change ((pureUnitIso T T' i).hom ≫ e.map (ε T)) ≫ i.hom.app (𝟙_ (A × A')) = ε T'
    rw [pureUnitIso_hom]
    simp only [Category.assoc, Functor.Monoidal.map_η_ε_assoc, Iso.inv_hom_id_app,
      Category.comp_id]
  · change ((m (T.obj p) (T.obj q)).hom ≫ e.map (μ T p q)) ≫ i.hom.app (p ⊗ q) =
      (i.hom.app p ⊗ₘ i.hom.app q) ≫ μ T' p q
    rw [comp_map_μ_of_pureTensorIso T T' i (fun x y => (m x y).hom) hm p q]
    simp only [Category.assoc, Iso.inv_hom_id_app, Category.comp_id]

/-- If `T` and `T'` are braided for the componentwise braiding, then `e` is braided. -/
theorem exists_braided [BraidedCategory A] [BraidedCategory A'] [BraidedCategory B]
    [BraidedCategory B'] (bT : IsProdBraided T) (bT' : IsProdBraided T') :
    ∃ _ : e.Braided, NatTrans.IsMonoidal i.hom := by
  obtain ⟨M, hi, hm⟩ := exists_monoidal hT hB hL hB' he i
  have h₁ : ∀ (x : B) (q : A × A'),
      μ e x (T.obj q) ≫ e.map (β_ x (T.obj q)).hom =
        (β_ (e.obj x) (e.obj (T.obj q))).hom ≫ μ e (T.obj q) x := fun x q =>
    eq_of_eq_on_pairs hT hL (G := e ⋙ tensorRight (e.obj (T.obj q)))
      (G' := tensorLeft (T.obj q) ⋙ e) (he.comp (hB'.2 _)) ((hB.1 _).comp he)
      (fun x => μ e x (T.obj q) ≫ e.map (β_ x (T.obj q)).hom)
      (fun x => (β_ (e.obj x) (e.obj (T.obj q))).hom ≫ μ e (T.obj q) x)
      (fun {x y} f => by
        change e.map f ▷ e.obj (T.obj q) ≫ μ e y (T.obj q) ≫ e.map (β_ y (T.obj q)).hom =
          (μ e x (T.obj q) ≫ e.map (β_ x (T.obj q)).hom) ≫ e.map (T.obj q ◁ f)
        rw [μ_natural_left_assoc, Category.assoc, ← e.map_comp, ← e.map_comp,
          BraidedCategory.braiding_naturality_left])
      (fun {x y} f => by
        change e.map f ▷ e.obj (T.obj q) ≫ (β_ (e.obj y) (e.obj (T.obj q))).hom ≫
          μ e (T.obj q) y = ((β_ (e.obj x) (e.obj (T.obj q))).hom ≫ μ e (T.obj q) x) ≫
            e.map (T.obj q ◁ f)
        rw [BraidedCategory.braiding_naturality_left_assoc, μ_natural_right, Category.assoc])
      (fun p => by
        rw [hm, hm]
        exact (pureTensorIso_braiding T T' i bT bT' p q).symm) x
  refine ⟨{ M with
    braided := fun x y => eq_of_eq_on_pairs hT hL (G := e ⋙ tensorLeft (e.obj x))
      (G' := tensorRight x ⋙ e) (he.comp (hB'.1 _)) ((hB.2 _).comp he)
      (fun y => μ e x y ≫ e.map (β_ x y).hom) (fun y => (β_ (e.obj x) (e.obj y)).hom ≫ μ e y x)
      (fun {y z} f => ?_) (fun {y z} f => ?_) (fun q => h₁ x q) y }, hi⟩
  · change e.obj x ◁ e.map f ≫ μ e x z ≫ e.map (β_ x z).hom =
      (μ e x y ≫ e.map (β_ x y).hom) ≫ e.map (f ▷ x)
    rw [μ_natural_right_assoc, Category.assoc, ← e.map_comp, ← e.map_comp,
      BraidedCategory.braiding_naturality_right]
  · change e.obj x ◁ e.map f ≫ (β_ (e.obj x) (e.obj z)).hom ≫ μ e z x =
      ((β_ (e.obj x) (e.obj y)).hom ≫ μ e y x) ≫ e.map (f ▷ x)
    rw [BraidedCategory.braiding_naturality_right_assoc, μ_natural_left, Category.assoc]

end Monoidal

section Equivalence

variable {k : Type w} [Field k]
  {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M]
  {N : Type u} [Category.{v} N] [Preadditive N] [Linear k N]
  {P : Type u} [Category.{v} P] [Preadditive P] [Linear k P]
  {P' : Type u} [Category.{v} P'] [Preadditive P'] [Linear k P']
  {T : M × N ⥤ P} {T' : M × N ⥤ P'}

/-- A right exact bilinear functor of pairs factors through a Deligne tensor product. -/
theorem exists_comp_iso_of_pairs (hT : IsDeligneTensorProduct k (Functor.curry.obj T))
    (hL : ∃ a : Abelian P', a.toPreadditive = ‹Preadditive P'›)
    (hT' : IsRightExactBilinear k (Functor.curry.obj T')) :
    ∃ e : P ⥤ P', IsRightExactLinear k e ∧ Nonempty (T ⋙ e ≅ T') := by
  obtain ⟨e, he, ⟨i⟩⟩ := hT.exists_comp_iso hL hT'
  refine ⟨e, he, ⟨NatIso.ofComponents (fun p => (i.app p.1).app p.2) fun {p q} f => ?_⟩⟩
  have h₁ : e.map (T.map (Prod.mkHom f.1 (𝟙 p.2))) ≫ (i.hom.app q.1).app p.2 =
      (i.hom.app p.1).app p.2 ≫ T'.map (Prod.mkHom f.1 (𝟙 p.2)) :=
    congrArg (fun σ => NatTrans.app σ p.2) (i.hom.naturality f.1)
  have h₂ : e.map (T.map (Prod.mkHom (𝟙 q.1) f.2)) ≫ (i.hom.app q.1).app q.2 =
      (i.hom.app q.1).app p.2 ≫ T'.map (Prod.mkHom (𝟙 q.1) f.2) :=
    (i.hom.app q.1).naturality f.2
  have hf : f = Prod.mkHom f.1 (𝟙 p.2) ≫ Prod.mkHom (𝟙 q.1) f.2 :=
    Prod.ext (Category.comp_id f.1).symm (Category.id_comp f.2).symm
  change e.map (T.map f) ≫ (i.hom.app q.1).app q.2 = (i.hom.app p.1).app p.2 ≫ T'.map f
  rw [hf, T.map_comp, e.map_comp, T'.map_comp, Category.assoc]
  exact (congrArg (_ ≫ ·) h₂).trans ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) h₁).trans (Category.assoc _ _ _)))

/-- A right exact linear functor between two Deligne tensor products that is compatible with the
pairs is an equivalence. -/
theorem isEquivalence_of_pairs (hT : IsDeligneTensorProduct k (Functor.curry.obj T))
    (hT' : IsDeligneTensorProduct k (Functor.curry.obj T')) {e : P ⥤ P'}
    (he : IsRightExactLinear k e) (i : T ⋙ e ≅ T') : e.IsEquivalence := by
  obtain ⟨e', he', ⟨i'⟩⟩ := exists_comp_iso_of_pairs hT' hT.abelian hT.isRightExactBilinear
  obtain ⟨η, -⟩ := exists_natIso_of_pairs hT hT.abelian isRightExactLinear_id (he.comp he')
    (T.rightUnitor ≪≫ i'.symm ≪≫ Functor.isoWhiskerRight i.symm e' ≪≫ Functor.associator T e e')
  obtain ⟨ε, -⟩ := exists_natIso_of_pairs hT' hT'.abelian (he'.comp he) isRightExactLinear_id
    ((Functor.associator T' e' e).symm ≪≫ Functor.isoWhiskerRight i' e ≪≫ i ≪≫
      T'.rightUnitor.symm)
  exact (CategoryTheory.Equivalence.mk e e' η ε).isEquivalence_functor

end Equivalence

section Unique

variable {k : Type w} [Field k]
  {A : Type u} [Category.{v} A] [Preadditive A] [Linear k A] [MonoidalCategory A]
  [BraidedCategory A]
  {A' : Type u} [Category.{v} A'] [Preadditive A'] [Linear k A'] [MonoidalCategory A']
  [BraidedCategory A']
  {B : Type u} [Category.{v} B] [Preadditive B] [Linear k B] [MonoidalCategory B]
  [BraidedCategory B]
  {B' : Type u} [Category.{v} B'] [Preadditive B'] [Linear k B'] [MonoidalCategory B']
  [BraidedCategory B']

/-- A tensor product of a braided category that is linear and right exact in the second variable is
so in both. -/
theorem isRightExactBilinear_curriedTensor_of_braided [MonoidalPreadditive B] [MonoidalLinear k B]
    [∀ x : B, PreservesFiniteColimits (tensorLeft x)] :
    IsRightExactBilinear k (curriedTensor B) := by
  have h : ∀ x : B, IsRightExactLinear k (tensorLeft x) := fun x =>
    ⟨inferInstance, inferInstance, inferInstance⟩
  exact ⟨h, fun x => (h x).of_iso (BraidedCategory.tensorLeftIsoTensorRight x)⟩

/-- **Braided Deligne products are unique.** Let `T : A × A' ⥤ B` and `T' : A × A' ⥤ B'` be monoidal
and braided for the componentwise structures, and let both be Deligne tensor products. If the tensor
products of `B` and `B'` are right exact and linear in each variable, then there is a braided linear
equivalence `e : B ⥤ B'` with a monoidal isomorphism `T ⋙ e ≅ T'`. -/
theorem exists_braidedEquivalence {T : A × A' ⥤ B} [T.Monoidal] {T' : A × A' ⥤ B'} [T'.Monoidal]
    (hT : IsDeligneTensorProduct k (Functor.curry.obj T)) (bT : IsProdBraided T)
    (hB : IsRightExactBilinear k (curriedTensor B))
    (hT' : IsDeligneTensorProduct k (Functor.curry.obj T')) (bT' : IsProdBraided T')
    (hB' : IsRightExactBilinear k (curriedTensor B')) :
    ∃ (e : B ⥤ B') (_ : e.Braided) (i : T ⋙ e ≅ T'),
      IsTensorFunctor k e ∧ e.IsEquivalence ∧ NatTrans.IsMonoidal i.hom := by
  obtain ⟨e, he, ⟨i⟩⟩ := exists_comp_iso_of_pairs hT hT'.abelian hT'.isRightExactBilinear
  obtain ⟨b, hi⟩ := exists_braided hT hB hT'.abelian hB' he i bT bT'
  have h := isEquivalence_of_pairs hT hT' he i
  exact ⟨e, b, i, ⟨he.1, he.2.1, inferInstance, inferInstance, inferInstance⟩, h, hi⟩

end Unique

end FurtherTheorems.SymmetricCentre
