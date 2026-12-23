import Canon.Lemmas.HigherCat.CoherentExhaust
import Canon.Lemmas.Tangle.Higher.Colimit.EquivalenceCriterion

/-!
# Weak equivalences by deformation

An inclusion `S ⟶ F` of simplicial sets is a weak equivalence if the simplices of `F` can be
deformed into `S`, those of `S` within `S`.  The deformation of a simplex may depend on choices, as
long as the choices for its boundary extend to the simplex.  The simplicial sets need not be Kan
complexes.

## Main results

* `HigherCat.isWeakEquivalence_of_rlp_of_homotopy`: the criterion, with the choices as a simplicial
  set over `F`.
* `HigherCat.isWeakEquivalence_of_rlp_of_cylinder`: the criterion for deformations given by natural
  operations with values at the vertices.
-/

universe u

open CategoryTheory Limits Simplicial MonoidalCategory MorphismProperty

namespace HigherCat

variable {S F K : SSet.{u}}

/-- **Weak equivalences by deformation.**  The simplices of `K` are those of `F` with choices, which
extend from the boundary, and `H` deforms them into `S`, over `S` within `S`. -/
theorem isWeakEquivalence_of_rlp_of_homotopy {i : S ⟶ F} [Mono i] {q : K ⟶ F}
    (hq : (monomorphisms SSet.{u}).rlp q) {m : K ⟶ S} (H : SSet.Homotopy q (m ≫ i))
    (hH : ∀ (n : SimplexCategoryᵒᵖ) (x : (K ⊗ Δ[1] : SSet.{u}).obj n),
      q.app n x.1 ∈ Set.range (i.app n) → H.h.app n x ∈ Set.range (i.app n)) :
    IsWeakEquivalence i := by
  -- the choices for the simplices of `S` and their deformation within `S`
  let H' := homotopyPrecomp (pullback.snd i q) H
  have hrange : SSet.Subcomplex.range H'.h ≤ SSet.Subcomplex.range i := by
    rintro n _ ⟨x, rfl⟩
    refine hH n ((pullback.snd i q ▷ Δ[1]).app n x) ⟨(pullback.fst i q).app n x.1, ?_⟩
    exact ConcreteCategory.congr_hom
      (NatTrans.congr_app (pullback.condition (f := i) (g := q)) n) x.1
  let k := SSet.Subcomplex.lift H'.h hrange ≫ inv (SSet.Subcomplex.toRange i)
  have hk : k ≫ i = H'.h := by
    have h : inv (SSet.Subcomplex.toRange i) ≫ i = (SSet.Subcomplex.range i).ι := by
      rw [IsIso.inv_comp_eq, SSet.Subcomplex.toRange_ι]
    rw [Category.assoc, h, SSet.Subcomplex.lift_ι]
  have h₁ : HomotopyClass.mk (pullback.fst i q) = HomotopyClass.mk (pullback.snd i q ≫ m) :=
    Quot.sound ⟨{
      h := k
      h₀ := by
        change _ = pullback.fst i q
        rw [← cancel_mono i, Category.assoc, hk, H'.h₀, pullback.condition]
      h₁ := by
        change _ = pullback.snd i q ≫ m
        rw [← cancel_mono i, Category.assoc, hk, H'.h₁, Category.assoc]
      rel := by
        ext _ ⟨⟨_, hx⟩, _⟩
        simp at hx }⟩
  have hfst : IsWeakEquivalence (pullback.fst i q) := isWeakEquivalence_of_rlp_monomorphisms
    ((monomorphisms SSet.{u}).rlp.of_isPullback (IsPullback.of_hasPullback i q).flip hq)
  have hmi : IsWeakEquivalence (m ≫ i) :=
    (isWeakEquivalence_of_rlp_monomorphisms hq).of_homotopyClass_eq (Quot.sound ⟨H⟩)
  refine IsWeakEquivalence.of_comp_left (f := m) (fun W _ => ⟨?_, ?_⟩) hmi
  · have h := hfst.of_homotopyClass_eq h₁ W
    rw [HomotopyClass.precomp_comp] at h
    exact h.1.of_comp
  · have h := hmi W
    rw [HomotopyClass.precomp_comp] at h
    exact h.2.of_comp

open HigherTangle.Bridge in
/-- **Weak equivalences by natural deformations.**  The deformation is given by operations with
values at the vertices of the simplices. -/
theorem isWeakEquivalence_of_rlp_of_cylinder {i : S ⟶ F} [Mono i] {q : K ⟶ F}
    (hq : (monomorphisms SSet.{u}).rlp q)
    (H : ∀ L, K.obj L → (Fin (L.unop.len + 1) → ℝ) → F.obj L)
    (hH : ∀ {L L'} (f : L ⟶ L') (x : K.obj L) (c : Fin (L.unop.len + 1) → ℝ),
      F.map f (H L x c) = H L' (K.map f x) (c ∘ f.unop.toOrderHom))
    (h₀ : ∀ L x, H L x (fun _ => 0) = q.app L x)
    (h₁ : ∀ L x, H L x (fun _ => 1) ∈ Set.range (i.app L))
    (hS : ∀ L x c, q.app L x ∈ Set.range (i.app L) → H L x c ∈ Set.range (i.app L)) :
    IsWeakEquivalence i := by
  choose m hm using h₁
  have hi (L) : Function.Injective (i.app L) :=
    (mono_iff_injective _).1 ((NatTrans.mono_iff_mono_app i).1 inferInstance L)
  let m' : K ⟶ S :=
    { app L := TypeCat.ofHom (m L)
      naturality L L' f := by
        ext x : 3
        refine hi L' ((hm L' _).trans ?_)
        refine (hH f x _).symm.trans ((congrArg (F.map f) (hm L x).symm).trans ?_)
        exact (ConcreteCategory.congr_hom (i.naturality f) (m L x)).symm }
  refine isWeakEquivalence_of_rlp_of_homotopy hq (m := m')
    { h := cylinderMap H hH
      h₀ := ι₀_cylinderMap H hH h₀
      h₁ := ι₁_cylinderMap H hH (g := m' ≫ i) fun L x => (hm L x).symm
      rel := by
        ext _ ⟨⟨_, hx⟩, _⟩
        simp at hx } fun L x => hS L x.1 _

end HigherCat
