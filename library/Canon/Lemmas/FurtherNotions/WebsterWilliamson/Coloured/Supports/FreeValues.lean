import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.OpenFunctions
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Supports.Degrees

/-!
# Functions with free values

Let the group of a quotient stack be trivial. Functions are smooth coordinates on a closed
substack, if its points lift along ideals of square zero with arbitrary values of the functions. So
the sections of constant sheaves with support in the zeros of `r` such functions lie in degrees at
least `2 r`.

## Main definitions

* `WebsterWilliamson.HaveFreeValues V Z c`: functions that have arbitrary values at the lifts.
* `WebsterWilliamson.QuotientStack.SemiInvariant.ofSubsingleton`: functions for the trivial group.

## Main results

* `WebsterWilliamson.HaveFreeValues.isSmoothCoordinate`
* `FurtherNotions.WebsterWilliamson.isZero_restriction_closedPart_of_haveFreeValues`: the degrees of the
  sections with support.
-/

open CategoryTheory DerivedCategory Limits StatementNotions.EtaleCohomology
open StatementNotions.WebsterWilliamson

noncomputable section

namespace WebsterWilliamson

open QuotientStack

section

variable {k : Type} [CommRing k] {T : QuotientStack k}
  [∀ (A : Type) [CommRing A] [Algebra k A], Subsingleton (T.Group A)]

/-- If the group is trivial, every function is semi-invariant. -/
def QuotientStack.SemiInvariant.ofSubsingleton
    (f : ∀ (A : Type) [CommRing A] [Algebra k A], T.Points A → A)
    (hf : ∀ (A B : Type) [CommRing A] [CommRing B] [Algebra k A] [Algebra k B] (g : A →ₐ[k] B)
      (x : T.Points A), g (f A x) = f B (mapPoint g x)) : SemiInvariant T :=
  ⟨f, hf, fun A _ _ g x ↦ by rw [Subsingleton.elim g 1, one_smul]⟩

end

variable {k : Type} [Field k] {T : QuotientStack k} {κ : Type*} (V : OpenPart T)
  (Z : Set (SemiInvariant T)) (c : κ → SemiInvariant T)

/-- Functions on a quotient stack have free values on the zeros of the functions in `Z` in an open
substack, if the points lift along ideals of square zero with arbitrary values of the functions. -/
def HaveFreeValues : Prop :=
  ∀ ⦃A : Type⦄ [CommRing A] [Algebra k A] ⦃I : Ideal A⦄, I ^ 2 = ⊥ → ∀ x ∈ V.1 (A ⧸ I),
    (∀ s ∈ Z, s.value x = 0) → ∀ v : κ → A, (∀ i, Ideal.Quotient.mk I (v i) = (c i).value x) →
      ∃ y : T.Points A, mapPoint (Ideal.Quotient.mkₐ k I) y = x ∧ (∀ s ∈ Z, s.value y = 0) ∧
        ∀ i, (c i).value y = v i

variable {V Z c} [Fintype k] {F : Type} [Field F] [Algebra k F] [Algebra.IsAlgebraic k F]
  [∀ (A : Type) [CommRing A] [Algebra k A], Subsingleton (T.Group A)]

/-- Functions with free values are smooth coordinates, if the group is trivial. -/
theorem HaveFreeValues.isSmoothCoordinate (h : HaveFreeValues V Z c) {p : Chart T F}
    (hp : p.point ∈ V.1 p.ring) {i : κ} {E : Set κ} (hi : i ∉ E) : IsSmoothCoordinate F
      (Ideal.Quotient.mk (p.locusIdeal (Z ∪ c '' E)) ((c i).value p.point)) := by
  classical
  refine .of_lift _ fun B _ _ I hI f t b hb ↦ ?_
  let : Algebra k B := Algebra.compHom B (algebraMap k F)
  have : IsScalarTower k F B := .of_algebraMap_eq fun _ ↦ rfl
  have hI' : IsNilpotent I := ⟨2, hI⟩
  let f₀ : p.ring →ₐ[F] B ⧸ I := f.comp (Ideal.Quotient.mkₐ F (p.locusIdeal (Z ∪ c '' E)))
  let x := mapPoint (f₀.restrictScalars k) p.point
  have hZ (s : SemiInvariant T) (hs : s ∈ Z ∪ c '' E) : s.value x = 0 :=
    (s.map_value (f₀.restrictScalars k) p.point).symm.trans ((congrArg f
      (Ideal.Quotient.eq_zero_iff_mem.2 (p.value_mem_locusIdeal hs))).trans (map_zero f))
  obtain ⟨t', ht⟩ : ∃ t' : Bˣ, Ideal.Quotient.mk I t' = t := by
    obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective t.1
    exact ⟨(hI'.isUnit_quotient_mk_iff.1 (hx ▸ t.isUnit)).unit, hx⟩
  choose u hu using fun j ↦ Ideal.Quotient.mk_surjective ((c j).value x)
  let v (j : κ) : B := if j ∈ E then 0 else if j = i then ↑t'⁻¹ * b else u j
  obtain ⟨y, hy, hyZ, hyv⟩ := h hI x (OpenPart.map _ hp) (fun s hs ↦ hZ s (.inl hs)) v fun j ↦ by
    simp only [v]
    split_ifs with h₁ h₂
    · exact (map_zero _).trans (hZ _ (.inr ⟨j, h₁, rfl⟩)).symm
    · subst h₂
      rw [map_mul, ← hb, ← mul_assoc, ← ht, ← map_mul, Units.inv_mul, map_one, one_mul]
      exact (c j).map_value (f₀.restrictScalars k) p.point
    · exact hu j
  obtain ⟨f', g, h₁, -, h₂⟩ := p.exists_algHom_lift hI f₀ 1 y (hy.trans (one_smul _ _).symm)
  have h₃ (s : SemiInvariant T) : f' (s.value p.point) = s.value y := by
    rw [← h₂, Subsingleton.elim g 1, one_smul]
    exact s.map_value (f'.restrictScalars k) p.point
  have h₄ : p.locusIdeal (Z ∪ c '' E) ≤ RingHom.ker f' := by
    refine Ideal.span_le.2 ?_
    rintro _ ⟨s, hs | ⟨j, hj, rfl⟩, rfl⟩
    · exact (h₃ s).trans (hyZ s hs)
    · exact (h₃ (c j)).trans ((hyv j).trans (if_pos hj))
  refine ⟨Ideal.Quotient.liftₐ _ f' h₄, t', Ideal.Quotient.algHom_ext _ h₁, ht, ?_⟩
  have h₅ : f' ((c i).value p.point) = ↑t'⁻¹ * b :=
    (h₃ (c i)).trans ((hyv i).trans ((if_neg hi).trans (if_pos rfl)))
  exact (congrArg (t'.val * ·) h₅).trans (Units.mul_inv_cancel_left _ _)

end WebsterWilliamson

namespace FurtherNotions.WebsterWilliamson

open _root_.WebsterWilliamson QuotientStack Charts

variable {k : Type} [Field k] [Fintype k] {T : QuotientStack k} {V : OpenPart T}
  {Z : Set (SemiInvariant T)} {κ : Type*} [Finite κ] {c : κ → SemiInvariant T} {F : Type} [Field F]
  [Algebra k F] [Algebra.IsAlgebraic k F] [IsAlgClosed F]
  [∀ (A : Type) [CommRing A] [Algebra k A], Subsingleton (T.Group A)] {ℓ : ℕ} [Fact ℓ.Prime]
  [NeZero (ℓ : k)] {O : Type} [CommRing O] [Algebra ℤ_[ℓ] O] [Module.Finite ℤ_[ℓ] O]
  [Module.Projective ℤ_[ℓ] O] [HasFrobeniusForm ℤ_[ℓ] O]

/-- **Semi-purity**: the sections of the constant sheaf on a closed substack with support in the
zeros of `r` functions with free values lie in degrees at least `2 r`. -/
theorem isZero_restriction_closedPart_of_haveFreeValues (h : HaveFreeValues V Z c) {q : Oˣ}
    (hq : (q : O) = Nat.card k) (u : Oˣ) {U : OpenPart T}
    (hU : ∀ (L : Type) [Field L] [Algebra k L] (x : T.Points L), x ∈ V.1 L → x ∉ U.1 L →
      ∀ i, (c i).value x = 0) {j : ℤ} (hj : j < 2 * Nat.card κ) :
    IsZero ((Charts.restriction F O V).obj ((Plus.homologyFunctor _ j).obj
      ((closedPart F O U true).obj ((Plus.singleFunctor _ 0).obj
        (locallyConstantSheaf F (adicQuotients ℓ O) (scalarAut _ u) Z))))) := by
  let X := (Plus.singleFunctor _ 0).obj
    (locallyConstantSheaf F (adicQuotients ℓ O) (scalarAut _ u) Z)
  let r := Nat.card κ
  let e := Finite.equivFin κ
  let l := (List.ofFn (c ∘ e.symm)).reverse
  have hl : {b | b ∈ l} = Set.range c := Set.ext fun b ↦ by
    simpa [l] using (e.symm.surjective.exists (p := (c · = b))).symm
  obtain ⟨W, hW⟩ := exists_openPart {b | b ∈ l}
  obtain ⟨e₁⟩ := nonempty_openRestriction_closedPart_iso (F := F) (R := O) (V := V) (U := W)
    (l := l) (fun p _ ↦ hW p.ring p.point) (X⟦(0 : ℤ)⟧)
  obtain ⟨e₂⟩ := nonempty_openRestriction_foldr_iso (F := F) (ℓ := ℓ) (V := V) hq (Z := Z)
    (c := c ∘ e.symm) (fun p hp i ↦ by
      rw [Set.image_comp]
      exact h.isSmoothCoordinate hp fun ⟨j, hj, hj'⟩ ↦ hj.ne (e.symm.injective hj')) u 0
  let Y := locallyConstantSheaf F (adicQuotients ℓ O) (scalarAut _ (q ^ r * u))
    (Z ∪ Set.range (c ∘ e.symm))
  have h₁ : ((openRestriction F O V).mapDerivedPlus.obj
      (((Plus.singleFunctor _ 0).obj Y)⟦(0 - 2 * r : ℤ)⟧)).IsGE (2 * r) :=
    have := Plus.TStructure.t.isGE_shift ((Plus.singleFunctor _ 0).obj ((openRestriction F O V).obj
      Y)) 0 (0 - 2 * r) (2 * r) (by lia)
    Plus.TStructure.t.isGE_of_iso (openRestrictionSingleIso Y _).symm _
  let e₀ := (shiftFunctorZero _ ℤ).app X
  obtain ⟨e₃⟩ := nonempty_support_closedPart_iso (F := F) (R := O) U (V := V) (W := W) X
    fun A _ _ x hx hx' ↦ OpenPart.mem_of_forall_field fun L _ _ f ↦ by
      by_contra h₀
      refine top_ne_bot (((hW L _).1 (OpenPart.map f hx')).symm.trans (Ideal.span_eq_bot.2 ?_))
      rw [hl, ← Set.range_comp]
      rintro _ ⟨i, rfl⟩
      exact hU L _ (OpenPart.map f hx) h₀ i
  obtain ⟨e₄⟩ := nonempty_closedPart_openRestriction_iso F O V U
  have h₂ : ((openRestriction F O V).mapDerivedPlus.obj ((closedPart F O W true).obj X)).IsGE
      (2 * r) :=
    Plus.TStructure.t.isGE_of_iso ((e₁ ≪≫ e₂).symm ≪≫ (openRestriction F O V).mapDerivedPlus.mapIso
      ((closedPart F O W true).mapIso e₀)) _
  have h₃ : ((openRestriction F O V).mapDerivedPlus.obj ((closedPart F O U true).obj X)).IsGE
      (2 * r) :=
    have : (((openRestriction F O V).mapDerivedPlus ⋙ closedPart F O (V.restrict U) true).obj
        ((closedPart F O W true).obj X)).IsGE (2 * r) :=
      isGE_rightDerivedFunctorPlus (kernel (Charts.restrictionAdjunction F O _).unit) h₂
    Plus.TStructure.t.isGE_of_iso ((e₄.app _).symm ≪≫ e₃) _
  exact isGE_openRestriction_iff.1 h₃ j hj

end FurtherNotions.WebsterWilliamson
