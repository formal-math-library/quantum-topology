import Canon.Lemmas.GradedModule.BoundedBelow
import Canon.Lemmas.GradedModule.LocalEnd
import Canon.Lemmas.GradedModule.Top
import Canon.Lemmas.KTheory.GradedK0
import Canon.Lemmas.KTheory.KrullSchmidtBasis
import Canon.Lemmas.Semisimple.Multiplicity
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Projective covers of the graded simple modules and the multiplicity formula

Let `𝒜` be a graded algebra over a field `k` that is bounded below, with finite-dimensional
components, and split: the degree-preserving endomorphisms of its graded simple modules are the
scalars. Then the finitely generated graded projective modules with local endomorphism rings
have representatives `P b` up to isomorphism and shift, each with a graded simple quotient
`L b`; every graded simple module is a shift of exactly one `L b`; the classes `[P b]` form a
basis of the Grothendieck group over `ℤ[T;T⁻¹]`, and the coefficient of `T ^ s [P b]` in the
class of a finitely generated graded projective module `X` is the dimension of the space of
morphisms from `X` to `L b` shifted by `s`.

* `CategoryTheory.isLocalRing_end_obj_of_fullyFaithful`: a fully faithful additive functor
  preserves locality of endomorphism rings.
* `CategoryTheory.Linear.finrank_biproduct_hom_eq_card`: the dimension of the space of
  morphisms out of a finite direct sum whose summands have at most a line of morphisms.
* `GradedModuleCatB.regularShiftHom`: the morphism `a ↦ a • x` of a homogeneous element.
* `GradedModuleCatB.exists_basis_projective_covers`: the statement above.
-/

universe u v w

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory

section FullyFaithful

variable {C : Type*} [Category C] [Preadditive C] {D : Type*} [Category D] [Preadditive D]

/-- A fully faithful additive functor sends an object with local endomorphism ring to an
object with local endomorphism ring. -/
theorem isLocalRing_end_obj_of_fullyFaithful (F : C ⥤ D) [F.Additive] [F.Full] [F.Faithful]
    (X : C) [IsLocalRing (End X)] : IsLocalRing (End (F.obj X)) := by
  have hnt : Nontrivial (End (F.obj X)) := by
    refine ⟨⟨0, 1, fun h => zero_ne_one (α := End X) ?_⟩⟩
    refine F.map_injective ?_
    rw [Functor.map_zero]
    exact h.trans (F.map_id X).symm
  refine IsLocalRing.of_isUnit_or_isUnit_of_isUnit_add fun a b hab => ?_
  obtain ⟨a', rfl⟩ := F.map_surjective a
  obtain ⟨b', rfl⟩ := F.map_surjective b
  have h1 : IsIso (F.map (a' + b')) := by
    rw [Functor.map_add]
    exact (isUnit_iff_isIso (X := F.obj X) _).1 hab
  have h2 : IsIso (a' + b') := isIso_of_fully_faithful F _
  have h3 : IsUnit ((show End X from a') + (show End X from b')) :=
    (isUnit_iff_isIso (X := X) _).2 h2
  rcases IsLocalRing.isUnit_or_isUnit_of_isUnit_add h3 with h | h
  · have : IsIso a' := (isUnit_iff_isIso (X := X) _).1 h
    exact Or.inl ((isUnit_iff_isIso (X := F.obj X) _).2 inferInstance)
  · have : IsIso b' := (isUnit_iff_isIso (X := X) _).1 h
    exact Or.inr ((isUnit_iff_isIso (X := F.obj X) _).2 inferInstance)

end FullyFaithful

section Linear

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [HasFiniteBiproducts C]

/-- If the morphisms from each summand of a finite direct sum to an object `N` are either all
zero or the multiples of one non-zero morphism, the dimension of the space of morphisms from
the sum to `N` is the number of summands of the second kind. -/
theorem Linear.finrank_biproduct_hom_eq_card {ι : Type} [Fintype ι] (Q : ι → C) (N : C)
    (p : ι → Prop) [DecidablePred p]
    (h1 : ∀ i, p i → ∃ f : Q i ⟶ N, f ≠ 0 ∧ ∀ g : Q i ⟶ N, ∃ c : k, g = c • f)
    (h0 : ∀ i, ¬ p i → ∀ g : Q i ⟶ N, g = 0) :
    Module.finrank k ((⨁ Q) ⟶ N) = (Finset.univ.filter p).card := by
  have hfin : ∀ i, Module.Finite k (Q i ⟶ N) := fun i => by
    have hgen : ∃ f : Q i ⟶ N, ∀ g : Q i ⟶ N, ∃ c : k, c • f = g := by
      by_cases hp : p i
      · obtain ⟨f, -, hf⟩ := h1 i hp
        exact ⟨f, fun g => (hf g).imp fun c hc => hc.symm⟩
      · exact ⟨0, fun g => ⟨0, by rw [h0 i hp g, smul_zero]⟩⟩
    obtain ⟨f, hf⟩ := hgen
    exact Module.Finite.of_surjective (LinearMap.toSpanSingleton k (Q i ⟶ N) f) hf
  rw [(Semisimple.biproductHomEquiv (k := k) Q N).finrank_eq, Module.finrank_pi_fintype,
    Finset.card_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs with hp
  · obtain ⟨f, hf0, hf⟩ := h1 i hp
    rw [finrank_eq_one_iff_of_nonzero' f hf0]
    exact fun g => (hf g).imp fun c hc => hc.symm
  · have : Subsingleton (Q i ⟶ N) := ⟨fun f g => (h0 i hp f).trans (h0 i hp g).symm⟩
    exact Module.finrank_zero_of_subsingleton

end Linear

end CategoryTheory

namespace GradedModuleCatB

variable {k : Type v} [Field k] {A : Type u} [Ring A] [Algebra k A]
  {𝒜 : ℤ → Submodule k A} [GradedAlgebra 𝒜]

/-- The morphism `a ↦ a • x` from the regular module, shifted by `d`, to a graded module with
an element `x` of degree `d`. -/
def regularShiftHom (M : GradedModuleCatB 𝒜) {d : ℤ} (x : M) (hx : x ∈ M.deg d) :
    (regular 𝒜).shift d ⟶ M :=
  ofLinearMap (M := (regular 𝒜).shift d) (LinearMap.toSpanSingleton A M x) fun n a ha => by
    have h := M.smul_mem (show a ∈ 𝒜 (n - d) from ha) hx
    rwa [sub_add_cancel] at h

/-- The morphism of a homogeneous element `x` sends `a` to `a • x`. -/
theorem regularShiftHom_apply (M : GradedModuleCatB 𝒜) {d : ℤ} (x : M) (hx : x ∈ M.deg d)
    (a : A) : (M.regularShiftHom x hx).1 a = a • x :=
  rfl

/-- A decomposition of a finitely generated graded projective module into shifts of members
of a family, in the category of these modules, is a decomposition of the underlying graded
module into the shifted underlying modules. -/
theorem nonempty_iso_biproduct_shift {B : Type w} (P : B → (isFGProjective 𝒜).FullSubcategory)
    {X : (isFGProjective 𝒜).FullSubcategory} {m : ℕ} (c : Fin m → B) (t : Fin m → ℤ)
    (e : X ≅ ⨁ fun i => (P (c i))⟦t i⟧) :
    Nonempty (X.obj ≅ ⨁ fun i => (P (c i)).obj.shift (t i)) :=
  ⟨(isFGProjective 𝒜).ι.mapIso e ≪≫
    (isFGProjective 𝒜).ι.mapBiproduct (fun i => (P (c i))⟦t i⟧) ≪≫
    biproduct.mapIso fun i => ((isFGProjective 𝒜).ι.commShiftIso (t i)).app (P (c i))⟩

/-- **Projective covers of the graded simple modules.** Over a split Laurentian graded algebra
there are families `P b`, `L b` of finitely generated projective and graded simple modules,
`L b` a quotient of `P b`, such that every graded simple module is a shift of exactly one `L b`,
the classes `[P b]` form a basis of `K₀` over `ℤ[T;T⁻¹]`, and the coefficient of `T ^ s [P b]`
in the class of a finitely generated projective `X` is the dimension of `Hom(X, L b {s})`. -/
theorem exists_basis_projective_covers (hbdd : ∃ m₀ : ℤ, ∀ m < m₀, 𝒜 m = ⊥)
    (hfin : ∀ m, Module.Finite k (𝒜 m)) (hsplit : IsSplit k 𝒜) :
    ∃ (B : Type (u + 1)) (P L : B → GradedModuleCatB 𝒜) (hP : ∀ b, isFGProjective 𝒜 (P b))
      (β : Module.Basis B (LaurentPolynomial ℤ) (KTheory.GradedK0 𝒜)),
      (∀ b, IsLocalRing (End (P b))) ∧ (∀ b, (L b).IsSimple) ∧
      (∀ b, ∃ π : P b ⟶ L b, Function.Surjective π.1) ∧
      (∀ S : GradedModuleCatB 𝒜, S.IsSimple → ∃ (b : B) (s : ℤ), Nonempty (S ≅ (L b).shift s)) ∧
      (∀ (b b' : B) (s : ℤ), Nonempty (L b ≅ (L b').shift s) → b = b' ∧ s = 0) ∧
      (∀ b, β b = KTheory.GradedK0.of (P b) (hP b)) ∧
      ∀ (X : GradedModuleCatB 𝒜) (hX : isFGProjective 𝒜 X) (b : B) (s : ℤ),
        (β.repr (KTheory.GradedK0.of X hX) b).coeff s =
          (Module.finrank k (X ⟶ (L b).shift s) : ℤ) := by
  classical
  -- representatives of the modules with local endomorphism rings, up to isomorphism and shift
  obtain ⟨B, P, hlocD, -, hdec, hinj⟩ :=
    KTheory.SplitK0.exists_representatives_of_isLocalRing
      (C := (isFGProjective 𝒜).FullSubcategory)
      (fun X => exists_iso_biproduct_isLocalRing_end hfin X)
      (fun X s hX he => by
        obtain ⟨e⟩ := he
        exact eq_zero_of_iso_shift_of_isFGProjective hbdd X (not_isZero_of_isLocalRing_end hX) e)
  obtain ⟨β, hβ⟩ := KTheory.SplitK0.exists_basis_laurent_of_isLocalRing P hlocD hdec hinj
  have hPfg : ∀ b, isFGProjective 𝒜 (P b).obj := fun b => (P b).property
  have hloc : ∀ b, IsLocalRing (End (P b).obj) := fun b => by
    have := hlocD b
    exact isLocalRing_end_obj_of_fullyFaithful (isFGProjective 𝒜).ι (P b)
  have hex : ∀ b, ∃ (L : GradedModuleCatB 𝒜) (π : (P b).obj ⟶ L),
      L.IsSimple ∧ Function.Surjective π.1 := fun b => by
    have := (hPfg b).1
    have := hloc b
    exact exists_isSimple_quotient (P b).obj exists_ne_zero_of_nontrivial_end
  choose L π hL hπ using hex
  -- the shifted modules and their top maps
  have hlocs : ∀ b s, IsLocalRing (End ((P b).obj.shift s)) := fun b s => by
    have := hloc b
    exact isLocalRing_end_shift (P b).obj s
  let πs : ∀ b s, (P b).obj.shift s ⟶ (L b).shift s := fun b s => (shiftFunctor 𝒜 s).map (π b)
  have hπs : ∀ b s, πs b s ≠ 0 := fun b s h => by
    obtain ⟨y, hy⟩ := (hL b).1
    obtain ⟨x, rfl⟩ := hπ b y
    exact hy (congrArg (fun t : (P b).obj.shift s ⟶ (L b).shift s => t.1 x) h)
  -- a shift of a member maps nontrivially only to the same shift of its own simple quotient
  have huniq : ∀ (b b' : B) (t s : ℤ) (g : (P b).obj.shift t ⟶ (L b').shift s), g ≠ 0 →
      b = b' ∧ t = s := by
    intro b b' t s g hg
    obtain ⟨e⟩ := nonempty_iso_of_hom_ne_zero (P := (P b).obj.shift t)
      (Q := (P b').obj.shift s) (hPfg b) (hPfg b') (hlocs b t) (hlocs b' s) ((hL b').shift s) g
      (πs b' s) hg (hπs b' s)
    let ψ : (P b)⟦t⟧ ≅ (P b')⟦s⟧ := (isFGProjective 𝒜).isoMk
      (((isFGProjective 𝒜).ι.commShiftIso t).app (P b) ≪≫ e ≪≫
        (((isFGProjective 𝒜).ι.commShiftIso s).app (P b')).symm)
    have ψ' : P b ≅ (P b')⟦s + -t⟧ :=
      (shiftShiftNeg (P b) t).symm ≪≫ (CategoryTheory.shiftFunctor _ (-t)).mapIso ψ ≪≫
        (shiftAdd (P b') s (-t)).symm
    obtain ⟨rfl, hs⟩ := hinj b b' _ ⟨ψ'⟩
    exact ⟨rfl, by omega⟩
  refine ⟨B, fun b => (P b).obj, L, hPfg, β, hloc, hL, fun b => ⟨π b, hπ b⟩, ?_, ?_, hβ, ?_⟩
  · -- every graded simple module is a shift of some `L b`
    intro S hS
    obtain ⟨n, x, hx, hx0⟩ := hS.exists_mem_deg_ne_zero
    have hf0 : S.regularShiftHom x hx ≠ 0 := fun h => hx0 (by
      have h1 := congrArg (fun t : (regular 𝒜).shift n ⟶ S => t.1 (1 : A)) h
      rwa [regularShiftHom_apply, one_smul] at h1)
    obtain ⟨m, c, t, ⟨e⟩⟩ := hdec ⟨(regular 𝒜).shift n, isFGProjective_regular (𝒜 := 𝒜)⟩
    obtain ⟨φ⟩ := nonempty_iso_biproduct_shift P c t e
    obtain ⟨i, hi⟩ : ∃ i, biproduct.ι (fun i => (P (c i)).obj.shift (t i)) i ≫ φ.inv ≫
        S.regularShiftHom x hx ≠ 0 := by
      by_contra hcon
      refine hf0 ?_
      rw [← cancel_epi φ.inv]
      refine biproduct.hom_ext' _ _ fun i => ?_
      rw [comp_zero, comp_zero]
      by_contra hne
      exact hcon ⟨i, hne⟩
    obtain ⟨ψ⟩ := nonempty_iso_of_top (P := (P (c i)).obj.shift (t i)) (hPfg (c i))
      (hlocs (c i) (t i)) ((hL (c i)).shift (t i)) hS (πs (c i) (t i)) (hπs _ _) _ hi
    exact ⟨c i, t i, ⟨ψ.symm⟩⟩
  · -- the simple quotients are pairwise non-isomorphic, even up to shift
    rintro b b' s ⟨ψ⟩
    have hg : (shiftZeroIso (P b).obj).hom ≫ π b ≫ ψ.hom ≠ 0 := fun h => by
      obtain ⟨y, hy⟩ := (hL b).1
      obtain ⟨x, rfl⟩ := hπ b y
      have h1 := congrArg (fun t : (P b).obj.shift 0 ⟶ (L b').shift s => t.1 x) h
      have h2 : ψ.hom.1 ((π b).1 x) = 0 := h1
      refine hy ?_
      have h3 := congrArg ψ.inv.1 h2
      rwa [map_zero, show ψ.inv.1 (ψ.hom.1 ((π b).1 x)) = (π b).1 x from
        (linearEquivOfIso ψ).symm_apply_apply _] at h3
    obtain ⟨rfl, h⟩ := huniq b b' 0 s _ hg
    exact ⟨rfl, h.symm⟩
  · -- the multiplicity formula
    intro X hX b s
    obtain ⟨m, c, t, ⟨e⟩⟩ := hdec ⟨X, hX⟩
    obtain ⟨φ⟩ := nonempty_iso_biproduct_shift P c t e
    have hclass : KTheory.GradedK0.of X hX =
        ∑ i, (LaurentPolynomial.T (t i) : LaurentPolynomial ℤ) • β (c i) := by
      change KTheory.SplitK0.of (ObjectProperty.FullSubcategory.mk X hX) = _
      rw [KTheory.SplitK0.of_iso e, KTheory.SplitK0.of_biproduct]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hβ, KTheory.SplitK0.T_smul_of]
    have hrepr : (β.repr (KTheory.GradedK0.of X hX) b).coeff s =
        ((Finset.univ.filter fun i => c i = b ∧ t i = s).card : ℤ) := by
      rw [hclass, map_sum, Finsupp.finsetSum_apply, AddMonoidAlgebra.coeff_sum,
        Finsupp.finsetSum_apply, Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, Module.Basis.repr_self, Finsupp.smul_apply, smul_eq_mul]
      by_cases hcb : c i = b
      · rw [Finsupp.single_apply, if_pos hcb, mul_one, LaurentPolynomial.T_apply]
        by_cases hts : t i = s
        · rw [if_pos hts, if_pos ⟨hcb, hts⟩, Nat.cast_one]
        · rw [if_neg hts, if_neg fun h => hts h.2, Nat.cast_zero]
      · rw [Finsupp.single_apply, if_neg hcb, mul_zero, if_neg fun h => hcb h.1, Nat.cast_zero]
        rfl
    rw [hrepr, (Linear.homCongr k φ (Iso.refl ((L b).shift s))).finrank_eq,
      Linear.finrank_biproduct_hom_eq_card (k := k) (fun i => (P (c i)).obj.shift (t i))
        ((L b).shift s) (fun i => c i = b ∧ t i = s)]
    · rintro i ⟨rfl, rfl⟩
      exact ⟨πs (c i) (t i), hπs _ _, fun g => exists_smul_eq_of_isSplit hsplit
        (P := (P (c i)).obj.shift (t i)) (hPfg (c i)) (hlocs _ _) ((hL (c i)).shift (t i)) _ g
        (hπs _ _)⟩
    · intro i hi g
      by_contra hg
      exact hi (huniq (c i) b (t i) s g hg)

end GradedModuleCatB
