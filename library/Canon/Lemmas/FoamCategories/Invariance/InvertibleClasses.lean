/-
Complexes that an invertible complex carries to one object.
-/
import Canon.Lemmas.FoamCategories.Complexes.InvertibleComplex
import Canon.Lemmas.FoamCategories.Invariance.CommutingComplexes
import Canon.Lemmas.FoamCategories.Invariance.ScalarClasses
import Mathlib.Algebra.Homology.BifunctorShift

/-!
# A complex that an invertible complex carries to one object

Let the terms of a complex `C` be sums of members of a triangular family of shifts and let an
invertible complex compose with `C` to a single 1-morphism with only the idempotents `0` and `1`.
Maps from `C` to shifts of `C` in non-zero degree are then null-homotopic, so after cancellation
all members are in one degree, and as the idempotents of `C` are trivial up to homotopy there is
one member only.  A turn next to a crossing is such a complex.

## Main results

* `FoamCat.exists_whiskerRight_eq`: whiskering with an invertible 1-morphism is full.
* `FoamCat.nonempty_homotopy_zero_of_single`: maps from an object in degree zero to a complex
  with nothing in degree zero.
* `FoamCat.nonempty_homotopyEquiv_member_of_invertible`: the single member.
-/

open CategoryTheory CategoryTheory.Bicategory Limits HomologicalComplex LaurentPolynomial

universe w v u

noncomputable section

namespace FoamCat

/-- A map between complexes that are an object in degree zero and a complex with nothing in
degree zero, up to homotopy, is null-homotopic. -/
theorem nonempty_homotopy_zero_of_single {V : Type*} [Category V] [Preadditive V] [HasZeroObject V]
    {A B M : CochainComplex V ℤ} {g : V}
    (eA : HomotopyEquiv A ((single V (ComplexShape.up ℤ) 0).obj g)) (eB : HomotopyEquiv B M)
    (hM : IsZero (M.X 0)) (f : A ⟶ B) : Nonempty (Homotopy f 0) := by
  have h : eA.inv ≫ f ≫ eB.hom = 0 := from_single_hom_ext (hM.eq_of_tgt _ _)
  exact ⟨(Homotopy.ofEq (Category.id_comp f).symm).trans
    ((eA.homotopyHomInvId.symm.compRight f).trans
      ((Homotopy.ofEq (show (eA.hom ≫ eA.inv) ≫ f = (eA.hom ≫ eA.inv ≫ f) ≫ 𝟙 B by simp)).trans
        ((eB.homotopyHomInvId.symm.compLeft _).trans
          (Homotopy.ofEq (by simp [reassoc_of% h])))))⟩

variable {B : Type u} [Bicategory.{w, v} B]

/-- Whiskering on the right with an invertible 1-morphism is full. -/
theorem exists_whiskerRight_eq {a b c : B} (g : b ⟶ c) (g' : c ⟶ b) (e : g ≫ g' ≅ 𝟙 b)
    (e' : g' ≫ g ≅ 𝟙 c) {f f' : a ⟶ b} (θ : f ≫ g ⟶ f' ≫ g) : ∃ η, η ▷ g = θ := by
  let E : (a ⟶ b) ≌ (a ⟶ c) := CategoryTheory.Equivalence.mk ((postcomposing a b c).obj g)
    ((postcomposing a c b).obj g')
    ((rightUnitorNatIso a b).symm ≪≫ (postcomposing a b b).mapIso e.symm ≪≫
      (associatorNatIsoLeft a g g').symm)
    (associatorNatIsoLeft a g' g ≪≫ (postcomposing a c c).mapIso e' ≪≫ rightUnitorNatIso a c)
  exact E.functor.map_surjective θ

variable [∀ a b : B, Preadditive (a ⟶ b)] [∀ a b : B, HasFiniteBiproducts (a ⟶ b)]
  [LocallyPreadditive B] {k : Type*} [Field k] [∀ a b : B, Linear k (a ⟶ b)]

/-- **One member only.**  Let `Y` be a triangular family without zero members that the shifts `U`
of an identity move by levels, let the terms of `C` be sums of members and let exactly one member
have the level `L`, in degree `l`.  If a complex with a right inverse up to homotopy composes
with `C` to a 1-morphism with only the idempotents `0` and `1`, then `C` is that member. -/
theorem nonempty_homotopyEquiv_member_of_invertible {a b d : B} [HasZeroObject (a ⟶ d)]
    {Y : ℤ → (a ⟶ d)} (hY : IsTriangular k Y) (h0 : ∀ t, 𝟙 (Y t) ≠ 0) (U : ℤ → (d ⟶ d))
    (eU : ∀ s t, U t ≫ U s ≅ U (s + t)) (e₀ : U 0 ≅ 𝟙 d) (eY : ∀ s t, Y t ≫ U s ≅ Y (s + t))
    (T : BoundedHomComplex a b) (K : BoundedHomComplex b a)
    (hTK : Nonempty (HomotopyEquiv (hcompComplex T K).1 (identityComplex a).1))
    (C : BoundedHomComplex a d) {g : b ⟶ d}
    (hKC : Nonempty (HomotopyEquiv (hcompComplex K C).1 (singleComplex g).1))
    (hid : ∀ ψ : g ⟶ g, ψ ≫ ψ = ψ → ψ = 0 ∨ ψ = 𝟙 g)
    {Q : ℤ → LaurentPolynomial ℤ} (hC : ∀ j, HasMultiplicity Y (C.1.X j) (Q j)) {l L : ℤ}
    (hl : (Q l).coeff L = 1) (hQ : ∀ j, j ≠ l → (Q j).coeff L = 0) :
    Nonempty (HomotopyEquiv C.1 ((single (a ⟶ d) (ComplexShape.up ℤ) l).obj (Y L))) := by
  classical
  obtain ⟨eTK⟩ := hTK
  obtain ⟨eKC⟩ := hKC
  have : HasZeroObject (b ⟶ d) := hasZeroObject_of_hasFiniteBiproducts _
  -- the minimal idempotent
  choose M' _ _ lv hD hQ' using hC
  let D₀ := fun j => (hD j).some
  obtain ⟨P, hP, S, D, hDP, hcl, hkeep⟩ := exists_minimal_idempotent hY D₀ C.2.toFinset fun j hj =>
    isEmpty_of_isZero D₀ h0 (not_not.1 fun hz => hj (C.2.mem_toFinset.2 hz))
  have hcount : ∀ j, (Q j).coeff L =
      ((Finset.univ.filter fun x : M' j => lv j x = L).card : ℤ) := fun j => by
    rw [← hQ' j]
    exact sum_T_apply _ _
  obtain ⟨x₀, hx₀⟩ := Finset.card_eq_one.1
    (by exact_mod_cast (hcount l).symm.trans hl :
      (Finset.univ.filter fun x : M' l => lv l x = L).card = 1)
  have hx₀L : lv l x₀ = L := by
    have : x₀ ∈ Finset.univ.filter fun x : M' l => lv l x = L := by simp [hx₀]
    simpa using this
  have hmem : x₀ ∈ S l := hkeep l x₀ fun j y hy => by
    by_contra hj
    have h' : (Finset.univ.filter fun x : M' j => lv j x = L).card = 0 := by
      exact_mod_cast (hcount j).symm.trans (hQ j hj)
    simp only [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h'
    exact h' (Finset.mem_univ y) (hy.trans hx₀L)
  -- all members are in one degree
  let I := C.2.toFinset.filter fun j => (S j).Nonempty
  have hI : ∀ j, (S j).Nonempty → j ∈ I := fun j hj => by
    refine Finset.mem_filter.2 ⟨?_, hj⟩
    by_contra hj'
    exact (isEmpty_of_isZero D₀ h0 (not_not.1 fun hz => hj' (C.2.mem_toFinset.2 hz))).false
        hj.choose
  have hIne : I.Nonempty := ⟨l, hI l ⟨x₀, hmem⟩⟩
  have hzero : ∀ j, ¬ (S j).Nonempty → P.f j = 0 := fun j hj => by
    rw [← (D j).sum_proj_incl]
    exact Finset.sum_eq_zero fun x hx => absurd ⟨x, hx⟩ hj
  have hIdeg : I.min' hIne = I.max' hIne := by
    by_contra hne
    obtain ⟨y, hy⟩ := (Finset.mem_filter.1 (I.min'_mem hIne)).2
    obtain ⟨r, hr⟩ : ∃ r, I.max' hIne = I.min' hIne + r :=
      ⟨I.max' hIne - I.min' hIne, by omega⟩
    obtain ⟨x, hx⟩ := (Finset.mem_filter.1 (I.max'_mem hIne)).2
    have hc : HasScalarClass Y C.1 (I.max' hIne) (lv (I.max' hIne) x) :=
      ⟨_, _, (D _).incl_proj_self x hx, (hcl _ x hx).1, (hcl _ x hx).2⟩
    set c := lv (I.max' hIne) x
    rw [hr] at hc
    set t := lv (I.min' hIne) y - c with ht
    have hinv : Nonempty (U t ≫ U (-t) ≅ 𝟙 d) ∧ Nonempty (U (-t) ≫ U t ≅ 𝟙 d) :=
      ⟨⟨eU (-t) t ≪≫ eqToIso (by rw [neg_add_cancel]) ≪≫ e₀⟩,
        ⟨eU t (-t) ≪≫ eqToIso (by rw [add_neg_cancel]) ≪≫ e₀⟩⟩
    have : ((postcomposing a d d).obj (U t)).Full :=
      ⟨fun {_ _} θ => exists_whiskerRight_eq (U t) (U (-t)) hinv.1.some hinv.2.some θ⟩
    obtain ⟨f, hf⟩ := exists_hom_not_homotopic_zero (Y := Y) (K := C.1)
      ((postcomposing a d d).obj (U t)) hP ⟨_, _, (D _).incl_proj_self y hy, (hcl _ y hy).1,
          (hcl _ y hy).2⟩ hc
      (fun j hj => hzero j fun h => absurd (I.min'_le j (hI j h)) (by omega))
      (fun j hj => hzero j fun h => absurd (I.le_max' j (hI j h)) (by omega))
      ((eY t c ≪≫ eqToIso (by rw [ht, sub_add_cancel])).symm) (h0 _)
    refine hf.false (Classical.choice ?_)
    let L₀ := hcompComplex C (singleComplex (U t))
    let Z := shiftHomComplex L₀ r
    let ι : (((postcomposing a d d).obj (U t)).mapHomologicalComplex (ComplexShape.up ℤ)).obj C.1 ≅
        L₀.1 := (hcompComplexSingleIso C (U t)).symm
    let f' : C.1 ⟶ Z.1 := f ≫ (shiftFunctor (CochainComplex (a ⟶ d) ℤ) r).map ι.hom
    obtain ⟨eKL⟩ : Nonempty (HomotopyEquiv (hcompComplex K L₀).1 (singleComplex (g ≫ U t)).1) := by
      obtain ⟨e'⟩ := nonempty_hcompComplex_singleComplex g (U t)
      exact ⟨(HomotopyEquiv.ofIso (hcompComplexAssociator K C (singleComplex (U t))).symm).trans
        ((hcompComplexHomotopyEquiv eKC (.refl _)).trans e')⟩
    have hM : IsZero (((shiftFunctor (CochainComplex (b ⟶ d) ℤ) r).obj
        (singleComplex (g ≫ U t)).1).X 0) :=
      isZero_single_obj_X (ComplexShape.up ℤ) 0 (g ≫ U t) (0 + r) (by omega)
    have eKZ : HomotopyEquiv (hcompComplex K Z).1
        ((shiftFunctor (CochainComplex (b ⟶ d) ℤ) r).obj (singleComplex (g ≫ U t)).1) :=
      haveI := precomposing_additive b a d
      haveI : ∀ x : b ⟶ a, ((precomposing b a d).obj x).Additive :=
        precomposing_obj_additive b a d
      haveI : CochainComplex.HasMapBifunctor K.1 L₀.1 (precomposing b a d) :=
        hasMapBifunctor_of_isBounded (precomposing b a d) K.2 L₀.2
      (HomotopyEquiv.ofIso
        (CochainComplex.mapBifunctorShift₂Iso K.1 L₀.1 (precomposing b a d) r)).trans
        { hom := (shiftFunctor _ r).map eKL.hom
          inv := (shiftFunctor _ r).map eKL.inv
          homotopyHomInvId := (Homotopy.ofEq ((shiftFunctor _ r).map_comp _ _).symm).trans
            ((eKL.homotopyHomInvId.shift r).trans (Homotopy.ofEq ((shiftFunctor _ r).map_id _)))
          homotopyInvHomId := (Homotopy.ofEq ((shiftFunctor _ r).map_comp _ _).symm).trans
            ((eKL.homotopyInvHomId.shift r).trans (Homotopy.ofEq ((shiftFunctor _ r).map_id _))) }
    obtain ⟨h₁⟩ := nonempty_homotopy_zero_of_single eKC eKZ hM
      (hcompComplexMap (K := K) (L := C) (L' := Z) (𝟙 K.1) f')
    obtain ⟨h₂⟩ := nonempty_homotopy_of_hcompComplexMap (C := C) (C' := Z) eTK (σ := f') (ρ := 0)
      (h₁.trans (Homotopy.ofEq (hcompComplexMap_zero _).symm))
    refine ⟨(Homotopy.ofEq ?_).trans ((h₂.compRight
      ((shiftFunctor (CochainComplex (a ⟶ d) ℤ) r).map ι.inv)).trans (Homotopy.ofEq zero_comp))⟩
    exact (Category.comp_id f).symm.trans ((congrArg (f ≫ ·)
      (((shiftFunctor (CochainComplex (a ⟶ d) ℤ) r).mapIso ι).hom_inv_id).symm).trans
        (Category.assoc _ _ _).symm)
  have hone : ∀ j, (S j).Nonempty → j = l := fun j hj => by
    have := I.min'_le j (hI j hj)
    have := I.le_max' j (hI j hj)
    have := I.min'_le l (hI l ⟨x₀, hmem⟩)
    have := I.le_max' l (hI l ⟨x₀, hmem⟩)
    omega
  have hne : ∀ j, j ≠ l → P.f j = 0 := fun j hj => hzero j fun h => hj (hone j h)
  -- one member
  have hS : ∀ y ∈ S l, y = x₀ := fun y hy => by
    by_contra hy₀
    obtain ⟨π, hπl, hπne⟩ := exists_map_single_degree (K := C.1)
      ((D l).proj x₀ ≫ (D l).incl x₀)
      (fun j => by
        by_cases hj : (ComplexShape.up ℤ).Rel j l
        · rw [← hDP l x₀ hmem, Category.assoc, ← Category.assoc (C.1.d j l), ← P.comm,
            hne j (fun e => by simp [e] at hj), zero_comp, zero_comp]
        · rw [C.1.shape j l hj, zero_comp])
      (fun j => by
        by_cases hj : (ComplexShape.up ℤ).Rel l j
        · rw [← (D l).incl_comp hmem]
          simp only [Category.assoc, P.comm, hne j (fun e => by simp [e] at hj), comp_zero]
        · rw [C.1.shape l j hj, comp_zero])
    have hπ : π ≫ π = π := by
      ext j
      by_cases hj : j = l
      · subst hj
        rw [comp_f, hπl, Category.assoc, reassoc_of% ((D j).incl_proj_self x₀ hmem)]
      · rw [comp_f, hπne j hj, comp_zero]
    have hπ' : hcompComplexMap (𝟙 K.1) π ≫ hcompComplexMap (𝟙 K.1) π =
        hcompComplexMap (𝟙 K.1) π := by
      simp only [← hcompComplexMap_comp, Category.id_comp, hπ]
    rcases homotopic_zero_or_id_of_single hid eKC hπ' with ⟨⟨h⟩⟩ | ⟨⟨h⟩⟩
    · obtain ⟨h'⟩ := nonempty_homotopy_of_hcompComplexMap eTK (σ := π) (ρ := 0)
        (h.trans (Homotopy.ofEq (hcompComplexMap_zero _).symm))
      have hval := comp_eq_zero_of_homotopy (hcl l x₀ hmem).1 (hcl l x₀ hmem).2 h'
      rw [hπl, Category.assoc, reassoc_of% ((D l).incl_proj_self x₀ hmem),
        (D l).incl_proj_self x₀ hmem] at hval
      exact h0 _ hval
    · obtain ⟨h'⟩ := nonempty_homotopy_of_hcompComplexMap eTK (σ := π) (ρ := 𝟙 C.1)
        (h.trans (Homotopy.ofEq (hcompComplexMap_id K C).symm))
      have hval := comp_eq_zero_of_homotopy (hcl l y hy).1 (hcl l y hy).2
        (Homotopy.equivSubZero h')
      rw [sub_f_apply, HomologicalComplex.id_f, Preadditive.sub_comp, Preadditive.comp_sub, hπl,
        Category.assoc, reassoc_of% ((D l).incl_proj_of_ne y hy x₀ hmem hy₀), zero_comp,
        Category.id_comp, (D l).incl_proj_self y hy, zero_sub, neg_eq_zero] at hval
      exact h0 _ hval
  have hSl : S l = {x₀} := Finset.eq_singleton_iff_unique_mem.2 ⟨hmem, hS⟩
  have hPl : (D l).proj x₀ ≫ (D l).incl x₀ = P.f l :=
    ((Finset.sum_singleton (fun y => (D l).proj y ≫ (D l).incl y) x₀).symm.trans
      (congrArg (fun s => ∑ y ∈ s, (D l).proj y ≫ (D l).incl y) hSl.symm)).trans
      (D l).sum_proj_incl
  exact nonempty_homotopyEquiv_of_idempotent hP
    (eqToHom (congrArg Y hx₀L.symm) ≫ (D l).incl x₀)
    ((D l).proj x₀ ≫ eqToHom (congrArg Y hx₀L))
    (by simp [reassoc_of% ((D l).incl_proj_self x₀ hmem)]) (by simp [hPl]) hne

end FoamCat

end
