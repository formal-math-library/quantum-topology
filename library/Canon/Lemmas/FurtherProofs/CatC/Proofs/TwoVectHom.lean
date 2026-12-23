/-
Morphisms from the unit in bicategories of 2-vector spaces.
-/
import Canon.Lemmas.CategoryTheory.Bicategory.WhiskerAdjunction
import Canon.Lemmas.FurtherProofs.CatC.SemisimpleColimits
import Canon.Lemmas.FurtherProofs.CatC.TwoVect
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Limits.Preserves.Finite
import Mathlib.CategoryTheory.Preadditive.Transfer

/-!
# Morphisms from the unit of 2-vector spaces

Let `e` be the unit of a bicategory of 2-vector spaces and let `a` be an object, with morphisms
`i s : e ⟶ a` and `p s : a ⟶ e` which show it as a finite sum of copies of `e`.  Composition with
the `p s` is a fully faithful functor from `e ⟶ a` to families of objects of `e ⟶ e`, so that
`e ⟶ a` is a linear category, and its simple objects are the `i s`.

## Main results

* `FurtherProofs.CatC.IsTwoVect.exists_linear`: the category `e ⟶ a` is semisimple.
* `FurtherProofs.CatC.IsTwoVect.preservesFiniteColimits_postcomp`: composition is exact.
* `FurtherProofs.CatC.IsTwoVect.exists_retract`: every object is a retract of `e`.
-/

open CategoryTheory CategoryTheory.Limits Bicategory

universe w v u

namespace FurtherProofs.CatC

/-- A coproduct all of whose summands but one are initial is that summand. -/
theorem isIso_of_isInitial {C : Type u} [Category.{v} C] {ι : Type w} {f : ι → C} {P : C}
    {g : ∀ s, f s ⟶ P} (hg : IsColimit (Cofan.mk P g)) {t : ι}
    (h : ∀ s, s ≠ t → Nonempty (IsInitial (f s))) : IsIso (g t) := by
  classical
  let q : P ⟶ f t := Cofan.IsColimit.desc hg fun s =>
    if hs : s = t then eqToHom (congrArg f hs) else (h s hs).some.to _
  have hq : ∀ s, g s ≫ q = if hs : s = t then eqToHom (congrArg f hs) else (h s hs).some.to _ :=
    fun s => Cofan.IsColimit.fac hg _ s
  refine ⟨q, by simp [hq], Cofan.IsColimit.hom_ext hg _ _ fun s => ?_⟩
  by_cases hs : s = t
  · subst hs
    simp [reassoc_of% hq s]
  · exact (h s hs).some.hom_ext _ _

section Sum

variable {B : Type u} [Bicategory.{w, v} B] {a x y : B} {ι : Type} {q : ι → (a ⟶ a)}
  {c : ∀ s, q s ⟶ 𝟙 a} (hc : IsColimit (Cofan.mk (𝟙 a) c))

/-- Morphisms into an object are sums of their composites with the summands of the identity. -/
noncomputable def isColimitLeft (u : x ⟶ a) [IsRightAdjoint u] :
    IsColimit (Cofan.mk u fun s => u ◁ c s ≫ (ρ_ u).hom) :=
  (isColimitCofanMkObjOfIsColimit (precomp a u) _ _ hc).ofIsoColimit (Cofan.ext (ρ_ u))

/-- Morphisms out of an object are sums of their composites with the summands of the identity. -/
noncomputable def isColimitRight (f : a ⟶ y) [IsLeftAdjoint f] :
    IsColimit (Cofan.mk f fun s => c s ▷ f ≫ (λ_ f).hom) :=
  (isColimitCofanMkObjOfIsColimit (postcomp a f) _ _ hc).ofIsoColimit (Cofan.ext (λ_ f))

end Sum

section Morphisms

variable {B : Type u} [Bicategory.{w, v} B] [hl : ∀ {x y : B} (f : x ⟶ y), IsLeftAdjoint f]
  [hr : ∀ {x y : B} (f : x ⟶ y), IsRightAdjoint f] {e a : B} {ι : Type} {i : ι → (e ⟶ a)}
  {p : ι → (a ⟶ e)} (ψ : ∀ s, i s ≫ p s ≅ 𝟙 e)
  (h0 : ∀ s t, s ≠ t → Nonempty (IsInitial (i s ≫ p t))) {c : ∀ s, p s ≫ i s ⟶ 𝟙 a}
  (hc : IsColimit (Cofan.mk (𝟙 a) c))

omit hl hr in
/-- The inclusion of a summand of a morphism is natural. -/
theorem inclusion_comp {q : a ⟶ e} {j : e ⟶ a} (c : q ≫ j ⟶ 𝟙 a) {u v : e ⟶ a} (g : u ⟶ v) :
    (u ◁ c ≫ (ρ_ u).hom) ≫ g =
      (α_ u q j).inv ≫ (g ▷ q) ▷ j ≫ (α_ v q j).hom ≫ v ◁ c ≫ (ρ_ v).hom := by
  rw [Category.assoc, ← rightUnitor_naturality, whisker_exchange_assoc]
  simp

omit hl hr in
/-- A 2-morphism whiskered by a pair of morphisms with composite the identity. -/
theorem whiskerRight_whiskerRight_eq {j : e ⟶ a} {q : a ⟶ e} (ψ : j ≫ q ≅ 𝟙 e) {r r' : e ⟶ e}
    (k : r ⟶ r') : k ▷ j ▷ q = (α_ r j q).hom ≫ r ◁ ψ.hom ≫ (ρ_ r).hom ≫ k ≫ (ρ_ r').inv ≫
      r' ◁ ψ.inv ≫ (α_ r' j q).inv := by
  rw [← rightUnitor_naturality_assoc, whisker_exchange_assoc]
  simp

include hc in
omit hl in
/-- Morphisms between morphisms are determined by their components. -/
theorem faithful_pi : (Functor.pi' fun s => postcomp e (p s)).Faithful where
  map_injective {u v g g'} h := Cofan.IsColimit.hom_ext (isColimitLeft hc u) _ _ fun s =>
    (inclusion_comp (c s) g).trans (by
      rw [show g ▷ p s = g' ▷ p s from congrFun h s]
      exact (inclusion_comp (c s) g').symm)

include ψ h0 hc in
/-- Morphisms between the components come from morphisms. -/
theorem full_pi : (Functor.pi' fun s => postcomp e (p s)).Full where
  map_surjective {u v} h₀ := by
    let h : ∀ t, u ≫ p t ⟶ v ≫ p t := h₀
    -- the components of a morphism into `a`, up to automorphisms
    have hK : ∀ (u : e ⟶ a) (t : ι), IsIso ((u ◁ c t ≫ (ρ_ u).hom) ▷ p t) := fun u t => by
      refine isIso_of_isInitial (isColimitCofanMkObjOfIsColimit (postcomp e (p t)) _ _
        (isColimitLeft hc u)) fun s hs => ⟨?_⟩
      exact ((h0 s t hs).some.isInitialObj (precomp e (u ≫ p s)) _).ofIso
        ((α_ _ _ _) ≪≫ whiskerLeftIso _ (α_ _ _ _).symm ≪≫ (α_ _ _ _).symm)
    let M : ∀ (u : e ⟶ a) (t : ι), (u ≫ p t ≫ i t) ≫ p t ≅ u ≫ p t := fun u t =>
      whiskerRightIso (α_ u (p t) (i t)).symm (p t) ≪≫ α_ (u ≫ p t) (i t) (p t) ≪≫
        whiskerLeftIso (u ≫ p t) (ψ t) ≪≫ ρ_ (u ≫ p t)
    let k : ∀ t, u ≫ p t ⟶ v ≫ p t := fun t => (M u t).inv ≫ (u ◁ c t ≫ (ρ_ u).hom) ▷ p t ≫
      h t ≫ inv ((v ◁ c t ≫ (ρ_ v).hom) ▷ p t) ≫ (M v t).hom
    let g : u ⟶ v := Cofan.IsColimit.desc (isColimitLeft hc u) fun s =>
      (α_ u (p s) (i s)).inv ≫ k s ▷ i s ≫ (α_ v (p s) (i s)).hom ≫ v ◁ c s ≫ (ρ_ v).hom
    have hg : ∀ t, (u ◁ c t ≫ (ρ_ u).hom) ≫ g = (α_ u (p t) (i t)).inv ≫ k t ▷ i t ≫
        (α_ v (p t) (i t)).hom ≫ v ◁ c t ≫ (ρ_ v).hom :=
      fun t => Cofan.IsColimit.fac (isColimitLeft hc u) _ t
    suffices key : ∀ t, g ▷ p t = h t from ⟨g, funext key⟩
    intro t
    rw [← cancel_epi ((u ◁ c t ≫ (ρ_ u).hom) ▷ p t), ← comp_whiskerRight, hg]
    have hk : ((α_ u (p t) (i t)).inv ≫ k t ▷ i t ≫ (α_ v (p t) (i t)).hom) ▷ p t =
        (M u t).hom ≫ k t ≫ (M v t).inv := by
      simp [M, whiskerRight_whiskerRight_eq (ψ t)]
    simp only [comp_whiskerRight, Category.assoc] at hk ⊢
    rw [reassoc_of% hk]
    simp [k]

end Morphisms

section Scalars

variable {B : Type u} [Bicategory.{w, v} B] {e : B} [Preadditive (e ⟶ e)] [Linear ℂ (e ⟶ e)]

/-- Scalars are natural. -/
theorem comp_scalar {a : B} {u v : e ⟶ a} (f : u ⟶ v) (z : ℂ) :
    f ≫ scalar v z = scalar u z ≫ f := by
  rw [scalar, scalar, leftUnitor_inv_naturality_assoc, whisker_exchange_assoc, Category.assoc,
    Category.assoc, leftUnitor_naturality]

/-- Scalars act on composites through the first morphism. -/
theorem scalar_whiskerRight {a b : B} (u : e ⟶ a) (f : a ⟶ b) (z : ℂ) :
    scalar u z ▷ f = scalar (u ≫ f) z := by
  simp [scalar]

/-- The action on the identity. -/
theorem scalar_id (z : ℂ) : scalar (𝟙 e) z = z • 𝟙 (𝟙 e) := by
  simp [scalar, unitors_equal]

/-- Scalars act on endomorphisms of `e` as scalars. -/
theorem scalar_eq_smul (h : IsSimpleBasis fun _ : Unit => 𝟙 e) (v : e ⟶ e) (z : ℂ) :
    scalar v z = z • 𝟙 v := by
  obtain ⟨n, t, i, p, -, -, hs⟩ := h.exists_sum v
  rw [← Category.id_comp (scalar v z), ← hs, Preadditive.sum_comp, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Category.assoc, comp_scalar, scalar_id]
  simp

end Scalars

/-- Families of objects of a preadditive category. -/
@[implicit_reducible]
def preadditivePi (ι : Type) (D : Type u) [Category.{v} D] [Preadditive D] :
    Preadditive (ι → D) where
  homGroup X Y := inferInstanceAs (AddCommGroup (∀ s, X s ⟶ Y s))
  add_comp _ _ _ f f' g := funext fun s => Preadditive.add_comp _ _ _ (f s) (f' s) (g s)
  comp_add _ _ _ f g g' := funext fun s => Preadditive.comp_add _ _ _ (f s) (g s) (g' s)

section Linear

variable {B : Type u} [Bicategory.{w, v} B] {e a : B} [Preadditive (e ⟶ e)] [Linear ℂ (e ⟶ e)]
  [hl : ∀ {x y : B} (f : x ⟶ y), IsLeftAdjoint f] [hr : ∀ {x y : B} (f : x ⟶ y), IsRightAdjoint f]
  (h : IsSimpleBasis fun _ : Unit => 𝟙 e) {n : ℕ} {i : Fin n → (e ⟶ a)}
  {p : Fin n → (a ⟶ e)} (ψ : ∀ s, i s ≫ p s ≅ 𝟙 e)
  (h0 : ∀ s t, s ≠ t → Nonempty (IsInitial (i s ≫ p t))) {c : ∀ s, p s ≫ i s ⟶ 𝟙 a}
  (hc : IsColimit (Cofan.mk (𝟙 a) c))

include h ψ h0 hc in
/-- The structure of a linear category on morphisms from `e`. -/
theorem exists_linear_additive : ∃ (_ : Preadditive (e ⟶ a)) (_ : Linear ℂ (e ⟶ a)),
    (∀ (u : e ⟶ a) (z : ℂ), z • 𝟙 u = scalar u z) ∧ ∀ s, (postcomp e (p s)).Additive := by
  let _ := preadditivePi (Fin n) (e ⟶ e)
  have := full_pi ψ h0 hc
  have := faithful_pi hc
  let F := Functor.pi' fun s => postcomp e (p s)
  let P : Preadditive (e ⟶ a) :=
    Preadditive.ofFullyFaithful (Functor.FullyFaithful.ofFullyFaithful F)
  have hF : F.Additive := (Functor.FullyFaithful.ofFullyFaithful F).additive_ofFullyFaithful
  have hp : ∀ s, (postcomp e (p s)).Additive := fun s =>
    ⟨fun {u v f g} => congrFun (F.map_add (f := f) (g := g)) s⟩
  let _ : ∀ u v : e ⟶ a, SMul ℂ (u ⟶ v) := fun u v => ⟨fun z f => scalar u z ≫ f⟩
  have hs : ∀ {u v : e ⟶ a} (z : ℂ) (f : u ⟶ v) s, (z • f) ▷ p s = z • f ▷ p s :=
    fun {u v} z f s => by
      change (scalar u z ≫ f) ▷ p s = _
      rw [comp_whiskerRight, scalar_whiskerRight, scalar_eq_smul h]
      simp
  let _ : ∀ u v : e ⟶ a, Module ℂ (u ⟶ v) := fun u v =>
    Function.Injective.module ℂ
      (M := ∀ s, u ≫ p s ⟶ v ≫ p s) (F.mapAddHom : (u ⟶ v) →+ (F.obj u ⟶ F.obj v)) F.map_injective
      fun z f => funext (hs z f)
  refine ⟨P, { homModule := inferInstance, smul_comp := ?_, comp_smul := ?_ }, fun u z => ?_, hp⟩
  · intro u v w z f g
    exact Category.assoc _ _ _
  · intro u v w f z g
    change f ≫ scalar v z ≫ g = scalar u z ≫ f ≫ g
    rw [← Category.assoc, comp_scalar, Category.assoc]
  · exact Category.comp_id _

omit hl hr in
/-- Sums over a finite type. -/
theorem exists_fin_sum {C : Type u} [Category.{v} C] [Preadditive C] {σ : Type} {s : σ → C} {x : C}
    {κ : Type} [Fintype κ] {t : κ → σ} {i : ∀ k, s (t k) ⟶ x} {p : ∀ k, x ⟶ s (t k)}
    (h1 : ∀ k, i k ≫ p k = 𝟙 _) (h2 : ∀ k l, k ≠ l → i k ≫ p l = 0) (h3 : ∑ k, p k ≫ i k = 𝟙 x) :
    ∃ (n : ℕ) (t : Fin n → σ) (i : ∀ k, s (t k) ⟶ x) (p : ∀ k, x ⟶ s (t k)),
      (∀ k, i k ≫ p k = 𝟙 _) ∧ (∀ k l, k ≠ l → i k ≫ p l = 0) ∧ ∑ k, p k ≫ i k = 𝟙 x :=
  let ε := (Fintype.equivFin κ).symm
  ⟨Fintype.card κ, fun k => t (ε k), fun k => i (ε k), fun k => p (ε k), fun k => h1 (ε k),
    fun _ _ hkl => h2 _ _ fun hε => hkl (ε.injective hε),
    (Equiv.sum_comp ε fun k => p k ≫ i k).trans h3⟩

include h ψ h0 hc in
omit hl in
/-- The summands of an object are the simple morphisms. -/
theorem isSimpleBasis_of_isColimit [HasFiniteCoproducts (e ⟶ e)] [HasFiniteCoproducts (e ⟶ a)]
    [Preadditive (e ⟶ a)] [Linear ℂ (e ⟶ a)]
    (hz : ∀ (u : e ⟶ a) (z : ℂ), z • 𝟙 u = scalar u z) (hp : ∀ s, (postcomp e (p s)).Additive) :
    IsSimpleBasis i where
  id_ne_zero r hr := by
    have h1 : 𝟙 (i r ≫ p r) = 0 := by
      rw [← id_whiskerRight, hr]
      exact (postcomp e (p r)).map_zero _ _
    exact h.id_ne_zero () ((cancel_epi (ψ r).hom).1 (by
      rw [Category.comp_id, ← Category.id_comp (ψ r).hom, h1]
      simp))
  exists_smul r f := by
    obtain ⟨z, hz'⟩ := h.exists_smul () ((ψ r).inv ≫ f ▷ p r ≫ (ψ r).hom)
    refine ⟨z, (faithful_pi hc).map_injective (funext fun s => ?_)⟩
    change f ▷ p s = (z • 𝟙 (i r)) ▷ p s
    by_cases hs : r = s
    · subst hs
      rw [hz, scalar_whiskerRight, scalar_eq_smul h, ← cancel_mono (ψ r).hom,
        ← cancel_epi (ψ r).inv, hz']
      simp
    · exact (h0 r s hs).some.hom_ext _ _
  eq_zero r r' hr f := (faithful_pi hc).map_injective (funext fun s => by
    change f ▷ p s = (0 : i r ⟶ i r') ▷ p s
    by_cases hs : r = s
    · subst hs
      rw [← Category.comp_id (f ▷ p r), ← Category.comp_id ((0 : i r ⟶ i r') ▷ p r),
        (h0 r' r hr.symm).some.hom_ext (𝟙 (i r' ≫ p r)) 0, comp_zero, comp_zero]
    · exact (h0 r s hs).some.hom_ext _ _)
  exists_sum x := by
    have hi : ∀ s, (postcomp e (i s)).Additive := fun s => by
      have := HasFiniteBiproducts.of_hasFiniteCoproducts (C := e ⟶ e)
      have := HasFiniteBiproducts.of_hasFiniteCoproducts (C := e ⟶ a)
      have := ((Bicategory.Adjunction.ofIsRightAdjoint (i s)).postcompAdj e).isRightAdjoint
      exact Functor.additive_of_preserves_binary_products _
    obtain ⟨ι, π, hι, hι', hπ⟩ : ∃ (ι : ∀ s, x ≫ p s ≫ i s ⟶ x) (π : ∀ s, x ⟶ x ≫ p s ≫ i s),
        (∀ s, ι s ≫ π s = 𝟙 _) ∧ (∀ s s', s ≠ s' → ι s ≫ π s' = 0) ∧ ∑ s, π s ≫ ι s = 𝟙 x :=
      let b := Bicone.ofColimitCocone (isColimitLeft hc x)
      ⟨b.ι, b.π, bicone_ι_π_self b, fun s s' => bicone_ι_π_ne b,
        IsBilimit.total (biconeIsBilimitOfColimitCoconeOfIsColimit (isColimitLeft hc x))⟩
    choose m t j q h1 h2 h3 using fun s => h.exists_sum (x ≫ p s)
    refine exists_fin_sum (κ := Σ s, Fin (m s)) (t := fun k => k.1)
      (i := fun k => (λ_ (i k.1)).inv ≫ j k.1 k.2 ▷ i k.1 ≫ (α_ x (p k.1) (i k.1)).hom ≫ ι k.1)
      (p := fun k => π k.1 ≫ (α_ x (p k.1) (i k.1)).inv ≫ q k.1 k.2 ▷ i k.1 ≫ (λ_ (i k.1)).hom)
      ?_ ?_ ?_
    · rintro ⟨s, k⟩
      have h4 : j s k ▷ i s ≫ q s k ▷ i s = 𝟙 (𝟙 e ≫ i s) := by
        rw [← comp_whiskerRight, h1, id_whiskerRight]
      simp [reassoc_of% hι s, reassoc_of% h4]
    · rintro ⟨s, k⟩ ⟨s', k'⟩ hk
      by_cases hs : s = s'
      · subst hs
        have h4 : j s k ▷ i s ≫ q s k' ▷ i s = 0 := by
          rw [← comp_whiskerRight, h2 s k k' fun h => hk (by rw [h])]
          exact (postcomp e (i s)).map_zero _ _
        simp [reassoc_of% hι s, reassoc_of% h4]
      · simp [reassoc_of% hι' s s' hs]
    · rw [Fintype.sum_sigma, ← hπ]
      refine Finset.sum_congr rfl fun s _ => ?_
      have h4 : ∑ k, q s k ▷ i s ≫ j s k ▷ i s = 𝟙 ((x ≫ p s) ≫ i s) := by
        simp only [← comp_whiskerRight]
        exact ((postcomp e (i s)).map_sum (fun k => q s k ≫ j s k) Finset.univ).symm.trans
          ((congrArg (· ▷ i s) (h3 s)).trans (id_whiskerRight _ _))
      have h5 := congrArg
        (fun g => π s ≫ (α_ x (p s) (i s)).inv ≫ g ≫ (α_ x (p s) (i s)).hom ≫ ι s) h4
      simpa [Preadditive.sum_comp, Preadditive.comp_sum] using h5

end Linear


namespace IsTwoVect

variable {B : Type u} [Bicategory.{w, v} B] {e : B} [Preadditive (e ⟶ e)] [Linear ℂ (e ⟶ e)]

/-- The category of morphisms from `e` to any object is semisimple, with the action of scalars. -/
theorem exists_linear (h : IsTwoVect e) (a : B) :
    ∃ (_ : Preadditive (e ⟶ a)) (_ : Linear ℂ (e ⟶ a)),
      (∀ (u : e ⟶ a) (z : ℂ), z • 𝟙 u = scalar u z) ∧ HasFiniteColimits (e ⟶ a) ∧
        ∃ (n : ℕ) (s : Fin n → (e ⟶ a)), IsSimpleBasis s := by
  have hl := @h.isLeftAdjoint
  have hr := @h.isRightAdjoint
  have := h.hasFiniteCoproducts
  obtain ⟨n, i, p, ψ, h0, c, ⟨hc⟩⟩ := h.exists_sum a
  obtain ⟨P, L, hz, hp⟩ := exists_linear_additive h.isSimpleBasis (fun s => (ψ s).some) h0 hc
  have hi := isSimpleBasis_of_isColimit h.isSimpleBasis (fun s => (ψ s).some) h0 hc hz hp
  exact ⟨P, L, hz, hi.hasFiniteColimits, n, i, hi⟩

/-- The summands of an object are the simple morphisms, for every structure of a linear category
with the action of scalars. -/
theorem isSimpleBasis_of_isColimit (h : IsTwoVect e) {a : B} [Preadditive (e ⟶ a)]
    [Linear ℂ (e ⟶ a)] (hs : ∀ (u : e ⟶ a) (z : ℂ), z • 𝟙 u = scalar u z) {n : ℕ}
    {i : Fin n → (e ⟶ a)} {p : Fin n → (a ⟶ e)} (h₁ : ∀ s, Nonempty (i s ≫ p s ≅ 𝟙 e))
    (h₂ : ∀ s t, s ≠ t → Nonempty (IsInitial (i s ≫ p t))) {c : ∀ s, p s ≫ i s ⟶ 𝟙 a}
    (hc : IsColimit (Cofan.mk (𝟙 a) c)) : IsSimpleBasis i := by
  have hl := @h.isLeftAdjoint
  have hr := @h.isRightAdjoint
  have := h.hasFiniteCoproducts
  have := HasBinaryBiproducts.of_hasBinaryCoproducts (C := e ⟶ a)
  exact CatC.isSimpleBasis_of_isColimit h.isSimpleBasis (fun s => (h₁ s).some) h₂ hc hs fun s =>
    have := preservesBinaryBiproducts_of_preservesBinaryCoproducts (postcomp e (p s))
    Functor.additive_of_preservesBinaryBiproducts _

/-- Composition with a morphism is exact. -/
theorem preservesFiniteColimits_postcomp (h : IsTwoVect e) {a b : B} (f : a ⟶ b) :
    PreservesFiniteColimits (postcomp e f) :=
  have := h.isLeftAdjoint f
  ⟨fun _ _ _ => inferInstance⟩

/-- Every object is a retract of `e` through morphisms from and to `e`. -/
theorem exists_retract (h : IsTwoVect e) (a : B) :
    ∃ (i : e ⟶ a) (p : a ⟶ e), Nonempty (Retract (𝟙 a) (p ≫ i)) := by
  classical
  have hl := @h.isLeftAdjoint
  have hr := @h.isRightAdjoint
  have := h.hasFiniteCoproducts
  obtain ⟨n, i, p, -, -, c, ⟨hc⟩⟩ := h.exists_sum a
  have hz : ∀ s t, Nonempty (p s ≫ i t ⟶ 𝟙 a) := fun s t => by
    have h1 := ((initialIsInitial (C := e ⟶ e)).isInitialObj (precomp e (p s)) _).isInitialObj
      (postcomp a (i t)) _
    exact ⟨((ρ_ (p s)).inv ≫ p s ◁ (0 : 𝟙 e ⟶ ⊥_ (e ⟶ e))) ▷ i t ≫ h1.to _⟩
  let d : ∀ s t, p s ≫ i t ⟶ 𝟙 a := fun s t =>
    if h : s = t then eqToHom (by rw [h]) ≫ c t else (hz s t).some
  let r : (∐ p) ≫ (∐ i) ⟶ 𝟙 a := Cofan.IsColimit.desc (isColimitCofanMkObjOfIsColimit
    (precomp a (∐ p)) _ _ (coproductIsCoproduct i)) fun t => Cofan.IsColimit.desc
      (isColimitCofanMkObjOfIsColimit (postcomp a (i t)) _ _ (coproductIsCoproduct p))
        fun s => d s t
  have hd : ∀ s t, Sigma.ι p s ▷ i t ≫ (∐ p) ◁ Sigma.ι i t ≫ r = d s t := fun s t => by
    have h1 : (∐ p) ◁ Sigma.ι i t ≫ r = _ := Cofan.IsColimit.fac (isColimitCofanMkObjOfIsColimit
      (precomp a (∐ p)) _ _ (coproductIsCoproduct i)) _ t
    rw [h1]
    exact Cofan.IsColimit.fac (isColimitCofanMkObjOfIsColimit (postcomp a (i t)) _ _
      (coproductIsCoproduct p)) _ s
  refine ⟨∐ i, ∐ p, ⟨{
    i := Cofan.IsColimit.desc hc fun s => Sigma.ι p s ▷ i s ≫ (∐ p) ◁ Sigma.ι i s
    r := r
    retract := Cofan.IsColimit.hom_ext hc _ _ fun s => ?_ }⟩⟩
  have h1 := Cofan.IsColimit.fac hc (fun s => Sigma.ι p s ▷ i s ≫ (∐ p) ◁ Sigma.ι i s) s
  rw [reassoc_of% h1, hd]
  simp [d]

end IsTwoVect

end FurtherProofs.CatC
