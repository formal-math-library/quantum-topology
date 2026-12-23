/-
A generator exchanged along a tensor functor with injective inflation makes a bimodule regular.
-/
import Canon.Lemmas.FusionFieldTheory.Pivotal.CentralGenerator
import Canon.Lemmas.TensorCat.VecG.Lines
import Canon.TensorCat.TwistedGroupCategory
import Mathlib.CategoryTheory.Monoidal.Preadditive
import Mathlib.Data.Fintype.BigOperators

/-!
# Detection of the regular bimodule category by a tensor functor

Let `C` be spanned by lines indexed by a group `G`, and let `F : D ⥤ C` send lines indexed by a
group `E` to these along a surjection `p` along which only coboundaries become coboundaries in
degree two. A bimodule category over `C`, freely generated on the right by an object `n` with a
natural multiplicative exchange past the objects in the image of `F`, is regular.

* `FusionFieldTheory.exists_exchange_of_lines`: exchanges are given by their values on lines.
* `FusionFieldTheory.nonempty_equivalence_regular_of_lines`: the detection.
* `FusionFieldTheory.nonempty_equivalence_regular_of_exchange`: the case of a cover of
  `Vec_G^ω` by a group category.
-/

namespace FusionFieldTheory

open CategoryTheory MonoidalCategory TensorCat TensorCat.FinBimodCat BimoduleCategory
open scoped MonoidalLeftAction MonoidalRightAction
open Functor.LaxMonoidal

universe w v u

variable {k : Type w} [Field k] {C : FinTensorCat.{w, v, u} k} {Z : FinBimodCat k C C}

/-- Acting on a fixed object from the right commutes with sums. -/
theorem rightAction_actionHomRight_sum (n : Z.carrier) {J : Type*} [Fintype J]
    {c c' : C.carrier} (f : J → (c ⟶ c')) : n ⊴ᵣ (∑ j, f j) = ∑ j, n ⊴ᵣ f j := by
  have : ((MonoidalRightAction.curriedAction C.carrier Z.carrier).flip.obj n).Additive :=
    (Z.rightAction_bilinear.2 n).1
  exact ((MonoidalRightAction.curriedAction C.carrier Z.carrier).flip.obj n).map_sum f _

/-- Acting on a fixed object from the left commutes with sums. -/
theorem leftAction_sum_actionHomLeft (n : Z.carrier) {J : Type*} [Fintype J]
    {c c' : C.carrier} (f : J → (c ⟶ c')) : (∑ j, f j) ⊵ₗ n = ∑ j, f j ⊵ₗ n := by
  have : ((MonoidalLeftAction.curriedAction C.carrier Z.carrier).flip.obj n).Additive :=
    (Z.leftAction_bilinear.2 n).1
  exact ((MonoidalLeftAction.curriedAction C.carrier Z.carrier).flip.obj n).map_sum f _

/-- Acting on a fixed object from the right commutes with scalars. -/
theorem rightAction_actionHomRight_scalar (n : Z.carrier) (r : k) {c c' : C.carrier}
    (f : c ⟶ c') : n ⊴ᵣ (r • f) = r • n ⊴ᵣ f := by
  have : ((MonoidalRightAction.curriedAction C.carrier Z.carrier).flip.obj n).Linear k :=
    (Z.rightAction_bilinear.2 n).2.1
  exact ((MonoidalRightAction.curriedAction C.carrier Z.carrier).flip.obj n).map_smul r f

/-- Acting on a fixed object from the left commutes with scalars. -/
theorem leftAction_scalar_actionHomLeft (n : Z.carrier) (r : k) {c c' : C.carrier}
    (f : c ⟶ c') : (r • f) ⊵ₗ n = r • f ⊵ₗ n := by
  have : ((MonoidalLeftAction.curriedAction C.carrier Z.carrier).flip.obj n).Linear k :=
    (Z.leftAction_bilinear.2 n).2.1
  exact ((MonoidalLeftAction.curriedAction C.carrier Z.carrier).flip.obj n).map_smul r f

/-- A scalar on an object acted on from the left comes out. -/
theorem leftAction_actionHomRight_scalar (c : C.carrier) (r : k) {m m' : Z.carrier}
    (f : m ⟶ m') : c ⊴ₗ (r • f) = r • c ⊴ₗ f := by
  have : ((MonoidalLeftAction.curriedAction C.carrier Z.carrier).obj c).Linear k :=
    (Z.leftAction_bilinear.1 c).2.1
  exact ((MonoidalLeftAction.curriedAction C.carrier Z.carrier).obj c).map_smul r f

/-- A scalar on an object acted on from the right comes out. -/
theorem rightAction_scalar_actionHomLeft (c : C.carrier) (r : k) {m m' : Z.carrier}
    (f : m ⟶ m') : (r • f) ⊵ᵣ c = r • f ⊵ᵣ c := by
  have : ((MonoidalRightAction.curriedAction C.carrier Z.carrier).obj c).Linear k :=
    (Z.rightAction_bilinear.1 c).2.1
  exact ((MonoidalRightAction.curriedAction C.carrier Z.carrier).obj c).map_smul r f

variable {n : Z.carrier} {ι : Type*} (L : ι → C.carrier)

/-- An exchange given on lines, natural in maps of lines, extends to a natural exchange at all
objects when every object is spanned by lines. -/
theorem exists_exchange_of_lines
    (total : ∀ c : C.carrier, ∃ (J : Type) (_ : Fintype J) (f : J → ι) (p : ∀ j, c ⟶ L (f j))
      (q : ∀ j, L (f j) ⟶ c), ∑ j, p j ≫ q j = 𝟙 c)
    (u : ∀ i, n ⊙ᵣ L i ≅ L i ⊙ₗ n)
    (hu : ∀ i j (g : L i ⟶ L j), n ⊴ᵣ g ≫ (u j).hom = (u i).hom ≫ g ⊵ₗ n) :
    ∃ U : ∀ c : C.carrier, n ⊙ᵣ c ≅ c ⊙ₗ n,
      (∀ {c c'} (g : c ⟶ c'), n ⊴ᵣ g ≫ (U c').hom = (U c).hom ≫ g ⊵ₗ n) ∧
        ∀ i, (U (L i)).hom = (u i).hom := by
  choose J hJ f p q hpq using total
  let T : ∀ c, n ⊙ᵣ c ⟶ c ⊙ₗ n := fun c =>
    ∑ j, n ⊴ᵣ p c j ≫ (u (f c j)).hom ≫ q c j ⊵ₗ n
  have hline : ∀ i, T (L i) = (u i).hom := fun i => by
    have e : ∀ j, n ⊴ᵣ p (L i) j ≫ (u (f (L i) j)).hom ≫ q (L i) j ⊵ₗ n =
        (u i).hom ≫ (p (L i) j ≫ q (L i) j) ⊵ₗ n := fun j => by
      rw [reassoc_of% (hu _ _ (p (L i) j)), MonoidalLeftAction.comp_actionHomLeft]
    simp only [T, e, ← Preadditive.comp_sum, ← leftAction_sum_actionHomLeft, hpq,
      MonoidalLeftAction.id_actionHomLeft, Category.comp_id]
  have hnat : ∀ {c c'} (g : c ⟶ c'), n ⊴ᵣ g ≫ T c' = T c ≫ g ⊵ₗ n := fun {c c'} g => by
    have hc : n ⊴ᵣ g = ∑ i, n ⊴ᵣ p c i ≫ n ⊴ᵣ (q c i ≫ g) := by
      simp only [← MonoidalRightAction.actionHomRight_comp, ← rightAction_actionHomRight_sum,
        ← Category.assoc, ← Preadditive.sum_comp, hpq, Category.id_comp]
    have hr : ∀ i, (u (f c i)).hom ≫ (q c i ≫ g) ⊵ₗ n =
        n ⊴ᵣ (q c i ≫ g) ≫ T c' := fun i => by
      have e : ∀ j, n ⊴ᵣ (q c i ≫ g) ≫ n ⊴ᵣ p c' j ≫ (u (f c' j)).hom ≫ q c' j ⊵ₗ n =
          (u (f c i)).hom ≫ ((q c i ≫ g) ≫ p c' j ≫ q c' j) ⊵ₗ n := fun j => by
        rw [← MonoidalRightAction.actionHomRight_comp_assoc, reassoc_of% (hu _ _ _),
          ← MonoidalLeftAction.comp_actionHomLeft, Category.assoc]
      simp only [T]
      rw [Preadditive.comp_sum, Finset.sum_congr rfl fun j _ => e j, ← Preadditive.comp_sum,
        ← leftAction_sum_actionHomLeft, ← Preadditive.comp_sum, hpq, Category.comp_id]
    rw [hc, Preadditive.sum_comp]
    simp only [Category.assoc, ← hr]
    simp only [T, Preadditive.sum_comp, MonoidalLeftAction.comp_actionHomLeft, Category.assoc]
  let T' : ∀ c, c ⊙ₗ n ⟶ n ⊙ᵣ c := fun c =>
    ∑ j, p c j ⊵ₗ n ≫ (u (f c j)).inv ≫ n ⊴ᵣ q c j
  have h₁ : ∀ c, T c ≫ T' c = 𝟙 _ := fun c => by
    have e : ∀ j, T c ≫ p c j ⊵ₗ n ≫ (u (f c j)).inv ≫ n ⊴ᵣ q c j =
        n ⊴ᵣ (p c j ≫ q c j) := fun j => by
      rw [← reassoc_of% (hnat (p c j)), hline, Iso.hom_inv_id_assoc,
        ← MonoidalRightAction.actionHomRight_comp]
    simp only [T', Preadditive.comp_sum, e, ← rightAction_actionHomRight_sum, hpq,
      MonoidalRightAction.actionHomRight_id]
  have h₂ : ∀ c, T' c ≫ T c = 𝟙 _ := fun c => by
    have e : ∀ j, (p c j ⊵ₗ n ≫ (u (f c j)).inv ≫ n ⊴ᵣ q c j) ≫ T c =
        (p c j ≫ q c j) ⊵ₗ n := fun j => by
      simp only [Category.assoc]
      rw [hnat, hline, Iso.inv_hom_id_assoc, MonoidalLeftAction.comp_actionHomLeft]
    simp only [T', Preadditive.sum_comp, e, ← leftAction_sum_actionHomLeft, hpq,
      MonoidalLeftAction.id_actionHomLeft]
  exact ⟨fun c => ⟨T c, T' c, h₁ c, h₂ c⟩, fun g => hnat g, hline⟩

variable {U : ∀ c : C.carrier, n ⊙ᵣ c ≅ c ⊙ₗ n}

/-- The exchange with a product made from an exchange: one factor after the other. -/
noncomputable def exchangeProduct (n : Z.carrier) (U : ∀ c : C.carrier, n ⊙ᵣ c ≅ c ⊙ₗ n)
    (c c' : C.carrier) : n ⊙ᵣ (c ⊗ c') ⟶ (c ⊗ c') ⊙ₗ n :=
  (generatorLineator n U c c').hom ≫ c ⊴ₗ (U c').hom ≫ (αₗ c c' n).inv

/-- The exchange with a product is natural. -/
theorem exchangeProduct_naturality
    (hnat : ∀ {c c'} (g : c ⟶ c'), n ⊴ᵣ g ≫ (U c').hom = (U c).hom ≫ g ⊵ₗ n)
    {a a' b b' : C.carrier} (f : a ⟶ a') (g : b ⟶ b') :
    n ⊴ᵣ (f ⊗ₘ g) ≫ exchangeProduct n U a' b' =
      exchangeProduct n U a b ≫ (f ⊗ₘ g) ⊵ₗ n := by
  have h1 : n ⊴ᵣ (f ▷ b) ≫ exchangeProduct n U a' b =
      exchangeProduct n U a b ≫ (f ▷ b) ⊵ₗ n := by
    simp only [exchangeProduct, Category.assoc]
    rw [reassoc_of% (generatorLineator_naturality_left hnat f b),
      ← MonoidalLeftAction.action_exchange_assoc]
    simp
  have h2 : n ⊴ᵣ (a' ◁ g) ≫ exchangeProduct n U a' b' =
      exchangeProduct n U a' b ≫ (a' ◁ g) ⊵ₗ n := by
    simp only [exchangeProduct, Category.assoc]
    rw [reassoc_of% (generatorLineator_naturality_right (n := n) (U := U) a' g),
      ← MonoidalLeftAction.actionHomRight_comp_assoc, hnat,
      MonoidalLeftAction.actionHomRight_comp_assoc]
    simp
  rw [tensorHom_def, MonoidalRightAction.actionHomRight_comp, Category.assoc, h2,
    reassoc_of% h1, MonoidalLeftAction.comp_actionHomLeft]

/-- A multiplicative natural exchange is unital. -/
theorem exchange_unit_of_mul
    (hmul : (U (𝟙_ C.carrier ⊗ 𝟙_ C.carrier)).hom = exchangeProduct n U (𝟙_ _) (𝟙_ _))
    (hnat : ∀ {c c'} (g : c ⟶ c'), n ⊴ᵣ g ≫ (U c').hom = (U c).hom ≫ g ⊵ₗ n) :
    (U (𝟙_ C.carrier)).hom ≫ (λₗ n).hom = (ρᵣ n).hom := by
  let v : n ≅ n := (ρᵣ n).symm ≪≫ U (𝟙_ C.carrier) ≪≫ λₗ n
  have hv : (U (𝟙_ C.carrier)).hom ≫ (λₗ n).hom = (ρᵣ n).hom ≫ v.hom := by simp [v]
  have key : n ⊴ᵣ (λ_ (𝟙_ C.carrier)).hom ≫ (ρᵣ n).hom ≫ v.hom =
      n ⊴ᵣ (λ_ (𝟙_ C.carrier)).hom ≫ (ρᵣ n).hom ≫ v.hom ≫ v.hom := by
    calc _ = (U (𝟙_ C.carrier ⊗ 𝟙_ C.carrier)).hom ≫
          (λ_ (𝟙_ C.carrier)).hom ⊵ₗ n ≫ (λₗ n).hom := by
            rw [← hv, reassoc_of% (hnat (λ_ (𝟙_ C.carrier)).hom)]
      _ = (generatorLineator n U (𝟙_ _) (𝟙_ _)).hom ≫ (λₗ (n ⊙ᵣ 𝟙_ C.carrier)).hom ≫
          (U (𝟙_ C.carrier)).hom ≫ (λₗ n).hom := by
            rw [hmul]
            simp [exchangeProduct]
      _ = _ := by
            simp only [generatorLineator, Iso.trans_hom, asIso_hom, Category.assoc]
            rw [reassoc_of% (triangle_left n (𝟙_ C.carrier)),
              ← MonoidalRightAction.comp_actionHomLeft_assoc, hv]
            simp
  rw [hv]
  have h := (cancel_epi _).1 ((cancel_epi _).1 key)
  conv_rhs => rw [← Category.comp_id (ρᵣ n).hom]
  congr 1
  rw [← cancel_epi v.hom, Category.comp_id]
  exact h.symm

variable {G E : Type*} [Group G] [Group E] {D : FinTensorCat.{w, v, u} k}
  (F : D.carrier ⥤ C.carrier) [F.Monoidal]

/-- A bimodule category freely generated on the right by an object with a natural multiplicative
exchange past the image of a functor onto the lines, with injective inflation in degree two, is
the regular one. -/
theorem nonempty_equivalence_regular_of_lines (p : E →* G) (hp : Function.Surjective p)
    (hinf : ∀ (β : G → G → kˣ) (μ : E → kˣ),
      (∀ a b, μ a * μ b = β (p a) (p b) * μ (a * b)) →
        ∃ ρ : G → kˣ, ∀ g g', β g g' * ρ (g * g') = ρ g * ρ g')
    (P : G → C.carrier)
    (total : ∀ c : C.carrier, ∃ (J : Type) (_ : Fintype J) (f : J → G) (π : ∀ j, c ⟶ P (f j))
      (ι : ∀ j, P (f j) ⟶ c), ∑ j, π j ≫ ι j = 𝟙 c)
    (hzero : ∀ g g', g ≠ g' → ∀ f : P g ⟶ P g', f = 0)
    (hend : ∀ g (f : P g ⟶ P g), ∃ r : k, f = r • 𝟙 (P g))
    (hne : ∀ g, 𝟙 (P g) ≠ 0)
    (hP : ∀ g g', Nonempty (P g ⊗ P g' ≅ P (g * g')))
    (M : E → D.carrier) (hM : ∀ a b, Nonempty (M a ⊗ M b ≅ M (a * b)))
    (e : ∀ a, F.obj (M a) ≅ P (p a))
    (n : Z.carrier)
    (hfree : ((MonoidalRightAction.curriedAction C.carrier Z.carrier).flip.obj n).IsEquivalence)
    (χ : ∀ d, n ⊙ᵣ F.obj d ≅ F.obj d ⊙ₗ n)
    (hχ : ∀ {d d'} (g : d ⟶ d'),
      n ⊴ᵣ F.map g ≫ (χ d').hom = (χ d).hom ≫ F.map g ⊵ₗ n)
    (hχμ : ∀ d d', n ⊴ᵣ μ F d d' ≫ (χ (d ⊗ d')).hom =
      (αᵣ n (F.obj d) (F.obj d')).hom ≫ (χ d).hom ⊵ᵣ F.obj d' ≫
        (middleAssocIso (F.obj d) n (F.obj d')).hom ≫ F.obj d ⊴ₗ (χ d').hom ≫
          (αₗ (F.obj d) (F.obj d') n).inv ≫ μ F d d' ⊵ₗ n) :
    Nonempty (Bicategory.Equivalence (regular C) Z) := by
  choose s hs using hp
  let R := (MonoidalRightAction.curriedAction C.carrier Z.carrier).flip.obj n
  have : R.IsEquivalence := hfree
  have hscal : ∀ (x : C.carrier), (∀ f : x ⟶ x, ∃ r : k, f = r • 𝟙 x) →
      ∀ A B : n ⊙ᵣ x ≅ x ⊙ₗ n, ∃ r : k, A.hom = r • B.hom := fun x hx A B => by
    obtain ⟨f, hf⟩ := R.map_surjective (A.hom ≫ B.inv)
    obtain ⟨r, rfl⟩ := hx f
    refine ⟨r, ?_⟩
    have h : (n ⊴ᵣ (r • 𝟙 x)) ≫ B.hom = A.hom := by
      rw [← Iso.eq_comp_inv]
      exact hf
    rw [← h]
    rw [rightAction_actionHomRight_scalar, MonoidalRightAction.actionHomRight_id,
      Linear.smul_comp, Category.id_comp]
  have hcancel : ∀ (x : C.carrier) (B : n ⊙ᵣ x ≅ x ⊙ₗ n), 𝟙 x ≠ 0 →
      ∀ r r' : k, r • B.hom = r' • B.hom → r = r' := fun x B hx r r' h => by
    have h' := congrArg (· ≫ B.inv) h
    simp only [Linear.smul_comp, Iso.hom_inv_id] at h'
    rw [← MonoidalRightAction.actionHomRight_id, ← rightAction_actionHomRight_scalar,
      ← rightAction_actionHomRight_scalar] at h'
    exact smul_left_injective k hx (R.map_injective h')
  have hvanish : ∀ (x : C.carrier) (A : n ⊙ᵣ x ≅ x ⊙ₗ n), A.hom = 0 → 𝟙 x = 0 := fun x A h =>
    R.map_injective (by
      rw [R.map_id]
      change 𝟙 (n ⊙ᵣ x) = n ⊴ᵣ _
      rw [← A.hom_inv_id, h, Limits.zero_comp, ← zero_smul k (0 : x ⟶ x),
        rightAction_actionHomRight_scalar, zero_smul])
  have hu : ∀ (v : ∀ g, n ⊙ᵣ P g ≅ P g ⊙ₗ n) g g' (f : P g ⟶ P g'),
      n ⊴ᵣ f ≫ (v g').hom = (v g).hom ≫ f ⊵ₗ n := fun v g g' f => by
    rcases eq_or_ne g g' with rfl | hg
    · obtain ⟨r, rfl⟩ := hend g f
      rw [rightAction_actionHomRight_scalar, leftAction_scalar_actionHomLeft,
        MonoidalRightAction.actionHomRight_id, MonoidalLeftAction.id_actionHomLeft,
        Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id]
    · rw [hzero g g' hg f, ← zero_smul k (0 : P g ⟶ P g'), rightAction_actionHomRight_scalar,
        leftAction_scalar_actionHomLeft, zero_smul, zero_smul, Limits.zero_comp,
        Limits.comp_zero]
  let j : ∀ g g', P g ⊗ P g' ≅ P (g * g') := fun g g' => (hP g g').some
  let u : ∀ g, n ⊙ᵣ P g ≅ P g ⊙ₗ n := fun g =>
    asIso (n ⊴ᵣ (eqToIso (congrArg P (hs g)).symm ≪≫ (e (s g)).symm).hom) ≪≫ χ (M (s g)) ≪≫
      asIso (((e (s g)) ≪≫ eqToIso (congrArg P (hs g))).hom ⊵ₗ n)
  obtain ⟨U, hnat, hU⟩ := exists_exchange_of_lines P total u (hu u)
  have hmove : ∀ {x y : C.carrier} (i : x ≅ y) (r : k) (A : n ⊙ᵣ y ⟶ y ⊙ₗ n),
      A = r • (U y).hom → n ⊴ᵣ i.hom ≫ A ≫ i.inv ⊵ₗ n = r • (U x).hom :=
    fun i r A hA => by
      rw [hA, Linear.smul_comp, Linear.comp_smul, reassoc_of% (hnat i.hom),
        ← MonoidalLeftAction.comp_actionHomLeft, Iso.hom_inv_id,
        MonoidalLeftAction.id_actionHomLeft, Category.comp_id]
  have hmove' : ∀ {x y : C.carrier} (i : x ≅ y) (A : n ⊙ᵣ x ⟶ x ⊙ₗ n)
      (B : n ⊙ᵣ y ⟶ y ⊙ₗ n), n ⊴ᵣ i.hom ≫ B = A ≫ i.hom ⊵ₗ n →
      n ⊴ᵣ i.hom ≫ B ≫ i.inv ⊵ₗ n = A := fun i A B h => by
    rw [reassoc_of% h, ← MonoidalLeftAction.comp_actionHomLeft, Iso.hom_inv_id,
      MonoidalLeftAction.id_actionHomLeft, Category.comp_id]
  have hpair : ∀ g g' (f : P g ⊗ P g' ⟶ P g ⊗ P g'), ∃ r : k, f = r • 𝟙 _ :=
    fun g g' f => by
      obtain ⟨r, hr⟩ := hend _ ((j g g').inv ≫ f ≫ (j g g').hom)
      refine ⟨r, ?_⟩
      rw [← cancel_epi (j g g').inv, ← cancel_mono (j g g').hom, Category.assoc, hr]
      simp
  -- the defect of multiplicativity, as a scalar and its inverse
  have hβ : ∀ g g', ∃ b : kˣ, exchangeProduct n U (P g) (P g') =
      (b : k) • (U (P g ⊗ P g')).hom := fun g g' => by
    let A : n ⊙ᵣ (P g ⊗ P g') ≅ (P g ⊗ P g') ⊙ₗ n := generatorLineator n U (P g) (P g') ≪≫
      asIso (P g ⊴ₗ (U (P g')).hom) ≪≫ (αₗ (P g) (P g') n).symm
    obtain ⟨r, hr⟩ := hscal _ (hpair g g') A (U (P g ⊗ P g'))
    refine ⟨Units.mk0 r fun h0 => hne (g * g') ?_, hr⟩
    have h2 : 𝟙 (P g ⊗ P g') = 0 := hvanish _ A (by rw [hr, h0, zero_smul])
    rw [← (j g g').inv_hom_id, ← Category.id_comp (j g g').hom, h2, Limits.zero_comp,
      Limits.comp_zero]
  choose β hβ using hβ
  -- the exchange of the functor against the exchange on lines
  have hμ : ∀ a, ∃ m : kˣ, (χ (M a)).hom = (m : k) • (U (F.obj (M a))).hom := fun a => by
    have hFM : ∀ f : F.obj (M a) ⟶ F.obj (M a), ∃ r : k, f = r • 𝟙 _ := fun f => by
      obtain ⟨r, hr⟩ := hend _ ((e a).inv ≫ f ≫ (e a).hom)
      refine ⟨r, ?_⟩
      rw [← cancel_epi (e a).inv, ← cancel_mono (e a).hom, Category.assoc, hr]
      simp
    obtain ⟨r, hr⟩ := hscal _ hFM (χ (M a)) (U _)
    refine ⟨Units.mk0 r fun h0 => hne (p a) ?_, hr⟩
    have h2 : 𝟙 (F.obj (M a)) = 0 := hvanish _ (χ (M a)) (by rw [hr, h0, zero_smul])
    rw [← (e a).inv_hom_id, ← Category.id_comp (e a).hom, h2, Limits.zero_comp,
      Limits.comp_zero]
  choose m hm using hμ
  have hrel : ∀ a b, m a * m b = (β (p a) (p b))⁻¹ * m (a * b) := fun a b => by
    let i := (e a ⊗ᵢ e b)
    have hT : exchangeProduct n U (F.obj (M a)) (F.obj (M b)) =
        (β (p a) (p b) : k) • (U (F.obj (M a) ⊗ F.obj (M b))).hom := by
      rw [← hmove i _ _ (hβ (p a) (p b))]
      exact (hmove' i _ _ (exchangeProduct_naturality hnat (e a).hom (e b).hom)).symm
    let i' := F.mapIso (hM a b).some
    have hab : (χ (M a ⊗ M b)).hom = (m (a * b) : k) • (U (F.obj (M a ⊗ M b))).hom := by
      rw [← hmove i' _ _ (hm (a * b))]
      exact (hmove' i' _ _ (hχ (hM a b).some.hom)).symm
    have h := hχμ (M a) (M b)
    rw [hab, Linear.comp_smul, hnat (μ F (M a) (M b)), hm a, hm b,
      rightAction_scalar_actionHomLeft, leftAction_actionHomRight_scalar] at h
    simp only [Linear.comp_smul, Linear.smul_comp, smul_smul] at h
    have h' : (m (a * b) : k) • (U (F.obj (M a) ⊗ F.obj (M b))).hom ≫
        μ F (M a) (M b) ⊵ₗ n = ((m b : k) * (m a : k)) •
          exchangeProduct n U (F.obj (M a)) (F.obj (M b)) ≫ μ F (M a) (M b) ⊵ₗ n := by
      refine h.trans ?_
      simp [exchangeProduct, generatorLineator]
    have hi : IsIso (μ F (M a) (M b) ⊵ₗ n) := inferInstance
    rw [hT, ← Linear.smul_comp, ← Linear.smul_comp, cancel_mono, smul_smul] at h'
    have hne' : 𝟙 (F.obj (M a) ⊗ F.obj (M b)) ≠ 0 := fun h0 => hne (p a * p b) (by
      rw [← ((j (p a) (p b)).symm ≪≫ i.symm).hom_inv_id,
        ← Category.id_comp ((j (p a) (p b)).symm ≪≫ i.symm).inv, h0, Limits.zero_comp,
        Limits.comp_zero])
    have h3 := hcancel _ _ hne' _ _ h'
    rw [eq_inv_mul_iff_mul_eq]
    ext
    push_cast
    rw [h3]
    ring
  obtain ⟨ρ, hρ⟩ := hinf (fun g g' => (β g g')⁻¹) m hrel
  -- rescale
  let u' : ∀ g, n ⊙ᵣ P g ≅ P g ⊙ₗ n := fun g =>
    { hom := (ρ g : k) • (U (P g)).hom
      inv := ((ρ g)⁻¹ : kˣ).val • (U (P g)).inv
      hom_inv_id := by simp [Linear.smul_comp, Linear.comp_smul, smul_smul]
      inv_hom_id := by simp [Linear.smul_comp, Linear.comp_smul, smul_smul] }
  obtain ⟨U', hnat', hU'⟩ := exists_exchange_of_lines P total u' (hu u')
  have hprod : ∀ g g', exchangeProduct n U' (P g) (P g') = (U' (P g ⊗ P g')).hom :=
    fun g g' => by
      have e1 : (U' (P g ⊗ P g')).hom = (ρ (g * g') : k) • (U (P g ⊗ P g')).hom := by
        rw [← hmove (j g g') _ _ (hU' (g * g'))]
        exact (hmove' (j g g') _ _ (hnat' _)).symm
      have e2 : exchangeProduct n U' (P g) (P g') =
          ((ρ g : k) * (ρ g' : k)) • exchangeProduct n U (P g) (P g') := by
        simp only [exchangeProduct, generatorLineator, Iso.trans_hom, asIso_hom, hU']
        simp only [u', rightAction_scalar_actionHomLeft, leftAction_actionHomRight_scalar,
          Linear.comp_smul, Linear.smul_comp, smul_smul, mul_comm (ρ g' : k)]
      rw [e1, e2, hβ, smul_smul, ← Units.val_mul, ← Units.val_mul]
      congr 1
      rw [← hρ g g', mul_comm (β g g')⁻¹, inv_mul_cancel_right]
  have hmul : ∀ c c', (U' (c ⊗ c')).hom = exchangeProduct n U' c c' := fun c c' => by
    obtain ⟨J, hJ, f, π, ι', hsum⟩ := total c
    obtain ⟨J', hJ', f', π', ι'', hsum'⟩ := total c'
    have hs : ∑ ij : J × J', (π ij.1 ⊗ₘ π' ij.2) ≫ (ι' ij.1 ⊗ₘ ι'' ij.2) = 𝟙 (c ⊗ c') := by
      simp only [tensorHom_comp_tensorHom, Fintype.sum_prod_type, ← tensor_sum, ← sum_tensor,
        hsum', hsum]
      exact id_tensorHom_id _ _
    have e : ∀ W : ∀ a b : C.carrier, n ⊙ᵣ (a ⊗ b) ⟶ (a ⊗ b) ⊙ₗ n,
        (∀ {a a' b b'} (x : a ⟶ a') (y : b ⟶ b'),
          n ⊴ᵣ (x ⊗ₘ y) ≫ W a' b' = W a b ≫ (x ⊗ₘ y) ⊵ₗ n) →
        W c c' = ∑ ij : J × J', n ⊴ᵣ (π ij.1 ⊗ₘ π' ij.2) ≫ W (P (f ij.1)) (P (f' ij.2)) ≫
          (ι' ij.1 ⊗ₘ ι'' ij.2) ⊵ₗ n := fun W hW => by
      conv_lhs => rw [← Category.id_comp (W c c'), ← MonoidalRightAction.actionHomRight_id,
        ← hs, rightAction_actionHomRight_sum, Preadditive.sum_comp]
      refine Finset.sum_congr rfl fun ij _ => ?_
      rw [MonoidalRightAction.actionHomRight_comp, Category.assoc, hW]
    rw [e (fun a b => (U' (a ⊗ b)).hom) (fun x y => hnat' _),
      e (exchangeProduct n U') (fun x y => exchangeProduct_naturality hnat' x y)]
    simp only [hprod]
  exact nonempty_equivalence_regular_of_generator n U' hnat' hmul
    (exchange_unit_of_mul (hmul _ _) hnat') hfree

section VecG

open TensorCat.VecG

variable {E G : Type v} [Group E] [Group G] [Finite E] [Finite G]
  {ω : groupCohomology.mulCocycles₃ G kˣ}
  {F : (VecG.finTensorCat k (1 : groupCohomology.mulCocycles₃ E kˣ)).carrier ⥤
    (VecG.finTensorCat k ω).carrier} [F.Monoidal]

/-- A bimodule category over `Vec_G^ω` with a free generator that has a natural multiplicative
exchange past the image of a cover by `Vec_E` with injective inflation is the regular one. -/
theorem nonempty_equivalence_regular_of_exchange (p : E →* G) (hp : Function.Surjective p)
    (hinf : ∀ (β : G → G → kˣ) (μ : E → kˣ),
      (∀ a b, μ a * μ b = β (p a) (p b) * μ (a * b)) →
        ∃ ρ : G → kˣ, ∀ g g', β g g' * ρ (g * g') = ρ g * ρ g')
    (e : ∀ a, F.obj (single k (1 : groupCohomology.mulCocycles₃ E kˣ) a) ≅ single k ω (p a))
    {Z : FinBimodCat k (VecG.finTensorCat k ω) (VecG.finTensorCat k ω)} (n : Z.carrier)
    (hfree : ((MonoidalRightAction.curriedAction (VecG.finTensorCat k ω).carrier
      Z.carrier).flip.obj n).IsEquivalence)
    (χ : ∀ d, n ⊙ᵣ F.obj d ≅ F.obj d ⊙ₗ n)
    (hχ : ∀ {d d'} (g : d ⟶ d'),
      n ⊴ᵣ F.map g ≫ (χ d').hom = (χ d).hom ≫ F.map g ⊵ₗ n)
    (hχμ : ∀ d d', n ⊴ᵣ μ F d d' ≫ (χ (d ⊗ d')).hom =
      (αᵣ n (F.obj d) (F.obj d')).hom ≫ (χ d).hom ⊵ᵣ F.obj d' ≫
        (middleAssocIso (F.obj d) n (F.obj d')).hom ≫ F.obj d ⊴ₗ (χ d').hom ≫
          (αₗ (F.obj d) (F.obj d') n).inv ≫ μ F d d' ⊵ₗ n) :
    Nonempty (Bicategory.Equivalence (regular (VecG.finTensorCat k ω)) Z) :=
  nonempty_equivalence_regular_of_lines F p hp hinf (fun g => single k ω g)
    (fun c => ⟨_, inferInstance, fun i => Obj.deg c i, fun i => proj c i, fun i => incl c i,
      proj_incl_total c⟩)
    (fun _ _ h f => single_hom_eq_zero h f) (fun _ f => ⟨_, single_hom_eq_smul_id f⟩)
    (fun g => id_single_ne_zero g)
    (fun g g' => nonempty_single_tensor_single_iso (k := k) (ω := ω) g g')
    (fun a => single k (1 : groupCohomology.mulCocycles₃ E kˣ) a)
    (fun a b => nonempty_single_tensor_single_iso (k := k) a b)
    e n hfree χ hχ hχμ

end VecG

end FusionFieldTheory
