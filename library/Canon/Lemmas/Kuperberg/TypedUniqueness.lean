/-
A framed diagram has one scalar for integrals of any type.
-/
import Canon.Lemmas.Kuperberg.ObjectRelabel
import Canon.Lemmas.Kuperberg.TypedCodeValue
import Mathlib.CategoryTheory.Monoidal.Linear

/-!
# A framed diagram has one scalar for integrals of any type

The contraction of a code for a system of integrals with values in an invertible object `L` is an
endomorphism of a tensor power of `L`. It does not depend on the names of the crossings. So a framed
diagram on a manifold modelled on `ℝ³` has at most one scalar, if the tensor product is linear and
the scalars act faithfully on the unit object.

## Main results

* `Kuperberg.TypedIntegrals.contraction_map`: the names of the crossings do not matter.
* `Kuperberg.TypedIntegrals.eq_of_isCodeValue`: codes that differ by the names of the crossings have
  equal scalars.
-/

open CategoryTheory MonoidalCategory
open scoped MonObj ComonObj HopfObj Manifold ContDiff

universe w w' v u

namespace Kuperberg.TypedIntegrals

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  {H : C} [HopfObj H] {L : C}

section Relabel

variable {X : Type w} {Y : Type w'}

omit [SymmetricCategory C] in
/-- The tensor product with a morphism from an equal object. -/
theorem tensorHom_eqToHom_comp {A B D D' E : C} (p : D = D') (f : A ⟶ B) (g : D' ⟶ E) :
    f ⊗ₘ (eqToHom p ≫ g) = eqToHom (congrArg (fun Z => A ⊗ Z) p) ≫ (f ⊗ₘ g) := by
  subst p
  simp

omit [SymmetricCategory C] in
/-- The tensor product with a morphism to an equal object. -/
theorem tensorHom_comp_eqToHom {A B D E E' : C} (q : E = E') (f : A ⟶ B) (g : D ⟶ E) :
    f ⊗ₘ (g ≫ eqToHom q) = (f ⊗ₘ g) ≫ eqToHom (congrArg (fun Z => B ⊗ Z) q) := by
  subst q
  simp

/-- The morphism of the lower circles of a renamed code. -/
theorem lowerHom_map (i : ℤ → (L ⟶ H)) (e : X → Y) (f : Y → (H ⟶ H))
    (lower : List (ℤ × List X)) :
    lowerHom i f (lower.map (Prod.map id (List.map e))) =
      eqToHom (congrArg (tensorPow L) (List.length_map _)) ≫ lowerHom i (fun x => f (e x)) lower ≫
        eqToHom (congrArg (tensorPow H)
          (show (lower.flatMap Prod.snd).length =
              ((lower.map (Prod.map id (List.map e))).flatMap Prod.snd).length by
            rw [flatMap_snd_map, List.length_map])) := by
  induction lower with
  | nil =>
    change 𝟙 (𝟙_ C) = eqToHom _ ≫ 𝟙 (𝟙_ C) ≫ eqToHom _
    rw [Category.id_comp]
    exact ((eqToHom_trans _ _).trans (eqToHom_refl _ _)).symm
  | cons c cs ih =>
    change ((i c.1 ≫ comulPow H (c.2.map e).length ≫ tensorMap H f (c.2.map e)) ⊗ₘ
          lowerHom i f (cs.map (Prod.map id (List.map e)))) ≫
        (tensorPowAppend H (c.2.map e)
          ((cs.map (Prod.map id (List.map e))).flatMap Prod.snd)).hom =
      eqToHom _ ≫ (((i c.1 ≫ comulPow H c.2.length ≫ tensorMap H (fun x => f (e x)) c.2) ⊗ₘ
          lowerHom i (fun x => f (e x)) cs) ≫
        (tensorPowAppend H c.2 (cs.flatMap Prod.snd)).hom) ≫ eqToHom _
    rw [ih, tensorMap_map, comulPow_eqToHom_assoc H (List.length_map (as := c.2) e),
      tensorPowAppend_hom_congr H c.2 (cs.flatMap Prod.snd) (c.2.map e)
        ((cs.map (Prod.map id (List.map e))).flatMap Prod.snd) (List.length_map e)
        (by rw [flatMap_snd_map, List.length_map])]
    simp only [Category.assoc, tensorHom_comp_tensorHom_assoc, eqToHom_trans, eqToHom_refl,
      Category.comp_id]
    rw [tensorHom_eqToHom_comp, Category.assoc]

/-- The morphism of the upper circles of a renamed code. -/
theorem upperHom_map (i : ℤ → (H ⟶ L)) (e : X → Y) (upper : List (ℤ × List X)) :
    upperHom i (upper.map (Prod.map id (List.map e))) =
      eqToHom (congrArg (tensorPow H)
          (show ((upper.map (Prod.map id (List.map e))).flatMap Prod.snd).length =
              (upper.flatMap Prod.snd).length by
            rw [flatMap_snd_map, List.length_map])) ≫
        upperHom i upper ≫ eqToHom (congrArg (tensorPow L) (List.length_map _).symm) := by
  induction upper with
  | nil =>
    change 𝟙 (𝟙_ C) = eqToHom _ ≫ 𝟙 (𝟙_ C) ≫ eqToHom _
    rw [Category.id_comp]
    exact ((eqToHom_trans _ _).trans (eqToHom_refl _ _)).symm
  | cons c cs ih =>
    change (tensorPowAppend H (c.2.map e)
          ((cs.map (Prod.map id (List.map e))).flatMap Prod.snd)).inv ≫
        ((mulPow H (c.2.map e).length ≫ i c.1) ⊗ₘ
          upperHom i (cs.map (Prod.map id (List.map e)))) =
      eqToHom _ ≫ ((tensorPowAppend H c.2 (cs.flatMap Prod.snd)).inv ≫
        ((mulPow H c.2.length ≫ i c.1) ⊗ₘ upperHom i cs)) ≫ eqToHom _
    rw [ih, ← eqToHom_mulPow H (List.length_map (as := c.2) e),
      tensorPowAppend_inv_congr H c.2 (cs.flatMap Prod.snd) (c.2.map e)
        ((cs.map (Prod.map id (List.map e))).flatMap Prod.snd) (List.length_map e)
        (by rw [flatMap_snd_map, List.length_map])]
    simp only [Category.assoc, tensorHom_comp_tensorHom, eqToHom_trans_assoc, eqToHom_refl,
      Category.id_comp]
    rw [tensorHom_comp_eqToHom]

variable (P : TypedIntegrals H L) (a : 𝟙_ C ⟶ H) (α : H ⟶ 𝟙_ C)

/-- **The names of the crossings do not matter.** Renaming the crossings of a code by an injective
map `e`, in the lists of the circles and in the maps of the crossings, does not change its
contraction. -/
theorem contraction_map [DecidableEq X] [DecidableEq Y] {e : X → Y} (he : Function.Injective e)
    (f : Y → (H ⟶ H)) {lower upper : List (ℤ × List X)}
    (h : (lower.flatMap Prod.snd).Perm (upper.flatMap Prod.snd))
    (h' : ((lower.map (Prod.map id (List.map e))).flatMap Prod.snd).Perm
      ((upper.map (Prod.map id (List.map e))).flatMap Prod.snd)) :
    P.contraction a α f (lower.map (Prod.map id (List.map e)))
        (upper.map (Prod.map id (List.map e))) h' =
      eqToHom (congrArg (tensorPow L) (List.length_map _)) ≫
        P.contraction a α (fun x => f (e x)) lower upper h ≫
        eqToHom (congrArg (tensorPow L) (List.length_map _).symm) := by
  have hs : sortWord ((lower.map (Prod.map id (List.map e))).flatMap Prod.snd)
      ((upper.map (Prod.map id (List.map e))).flatMap Prod.snd) 0 =
      sortWord (lower.flatMap Prod.snd) (upper.flatMap Prod.snd) 0 := by
    rw [flatMap_snd_map, flatMap_snd_map, sortWord_map he]
  rw [contraction, contraction, hs, lowerHom_map, upperHom_map]
  simp only [Category.assoc]
  rw [eqToHom_swapWord_assoc H
    (show (lower.flatMap Prod.snd).length =
        ((lower.map (Prod.map id (List.map e))).flatMap Prod.snd).length by
      rw [flatMap_snd_map, List.length_map])]
  simp only [eqToHom_trans_assoc]

end Relabel

section Faithful

variable {k : Type*} [Field k] [Preadditive C] [Linear k C]

omit [MonoidalCategory C] [SymmetricCategory C] in
/-- If two scalars agree on an object, they agree on an isomorphic one. -/
theorem smul_id_congr {Y Z : C} (i : Y ≅ Z) {a b : k} (h : a • 𝟙 Y = b • 𝟙 Y) :
    a • 𝟙 Z = b • 𝟙 Z := by
  have h1 : ∀ c : k, c • 𝟙 Z = i.inv ≫ (c • 𝟙 Y) ≫ i.hom := fun c => by simp
  rw [h1, h1, h]

variable [MonoidalPreadditive C] [MonoidalLinear k C]

/-- If two scalars agree on a tensor power of an invertible object, they agree on the unit
object. -/
theorem smul_id_tensorPow (hL : ∃ L' : C, Nonempty (L ⊗ L' ≅ 𝟙_ C)) {a b : k} (g : ℕ)
    (h : a • 𝟙 (tensorPow L g) = b • 𝟙 (tensorPow L g)) : a • 𝟙 (𝟙_ C) = b • 𝟙 (𝟙_ C) := by
  obtain ⟨L', ⟨i⟩⟩ := hL
  induction g with
  | zero => exact h
  | succ g ih =>
    refine ih (smul_id_congr (?_ : L' ⊗ (L ⊗ tensorPow L g) ≅ tensorPow L g) ?_)
    · exact (α_ _ _ _).symm ≪≫ whiskerRightIso (β_ L' L ≪≫ i) _ ≪≫ λ_ _
    · have h1 : ∀ c : k, c • 𝟙 (L' ⊗ (L ⊗ tensorPow L g)) = L' ◁ (c • 𝟙 (L ⊗ tensorPow L g)) :=
        fun c => by simp
      rw [h1, h1]
      exact congrArg _ h

variable (hk : Function.Injective fun a : k => a • 𝟙 (𝟙_ C)) (P : TypedIntegrals H L)

include hk P in
/-- The scalar by which the symmetry exchanges two integrals is unique, and it is not zero. -/
theorem eq_of_braiding {σ σ' : k} (h : (β_ L L).hom = σ • 𝟙 (L ⊗ L))
    (h' : (β_ L L).hom = σ' • 𝟙 (L ⊗ L)) : σ = σ' ∧ σ ≠ 0 := by
  have h1 : ∀ {a b : k}, a • 𝟙 (L ⊗ L) = b • 𝟙 (L ⊗ L) → a = b := fun h =>
    hk (smul_id_tensorPow P.exists_inverse 2 (smul_id_congr (whiskerLeftIso L (ρ_ L).symm) h))
  refine ⟨h1 (h.symm.trans h'), ?_⟩
  rintro rfl
  refine zero_ne_one (h1 (?_ : (0 : k) • 𝟙 (L ⊗ L) = (1 : k) • 𝟙 (L ⊗ L)))
  rw [one_smul, ← Iso.hom_inv_id (β_ L L), h]
  simp

include hk in
/-- The scalars of two codes which differ by the names of the crossings are equal. -/
theorem eq_of_isCodeValue {g c c' : ℕ} {lower upper : Fin g → ℝ × List (Fin c)}
    {lower' upper' : Fin g → ℝ × List (Fin c')} {n t : Fin c → ℤ} {n' t' : Fin c' → ℤ}
    (e : Fin c ≃ Fin c') (hl : ∀ i, lower' i = ((lower i).1, (lower i).2.map e))
    (hu : ∀ j, upper' j = ((upper j).1, (upper j).2.map e))
    (hnt : ∀ x, n' (e x) = n x ∧ t' (e x) = t x) {z z' : k}
    (h : Integrals.IsDiagramValue.IsCodeValue P k lower upper n t z)
    (h' : Integrals.IsDiagramValue.IsCodeValue P k lower' upper' n' t' z') : z = z' := by
  obtain ⟨a, α, S, T, -, -, -, ha, hα, hS, hT, -⟩ := id h
  obtain ⟨el, mu, hel, hmu, hp, hz⟩ := (isCodeValue_iff ha hα hS hT).1 h
  obtain ⟨el', mu', hel', hmu', hp', hz'⟩ := (isCodeValue_iff ha hα hS hT).1 h'
  obtain rfl : el' = el := funext fun i => by
    have h3 := (hel' i).trans ((congrArg Prod.fst (hl i)).trans (hel i).symm)
    exact_mod_cast sub_left_injective h3
  obtain rfl : mu' = mu := funext fun j => by
    have h3 := (hmu' j).trans ((congrArg (fun p => -p.1) (hu j)).trans (hmu j).symm)
    exact_mod_cast sub_left_injective h3
  have key : ∀ (lo up : List (ℤ × List (Fin c))) (lo' up' : List (ℤ × List (Fin c')))
      (h : tensorPow L lo.length = tensorPow L up.length)
      (h' : tensorPow L lo'.length = tensorPow L up'.length) (hp) (hp'),
      lo' = lo.map (Prod.map id (List.map e)) → up' = up.map (Prod.map id (List.map e)) →
      P.contraction a α (fun x => (T ^ t x).hom ≫ (S ^ (n x + 1)).hom) lo up hp = z • eqToHom h →
      P.contraction a α (fun x => (T ^ t' x).hom ≫ (S ^ (n' x + 1)).hom) lo' up' hp' =
        z' • eqToHom h' → z = z' := by
    rintro lo up - - h h' hp hp' rfl rfl h1 h2
    rw [P.contraction_map a α e.injective _ hp] at h2
    simp only [hnt] at h2
    rw [h1] at h2
    refine hk (smul_id_tensorPow P.exists_inverse lo.length ?_)
    have h3 := congrArg (fun f => eqToHom (congrArg (tensorPow L) (List.length_map _).symm) ≫ f ≫
      eqToHom (congrArg (tensorPow L) (List.length_map _)) ≫ eqToHom h.symm) h2
    simpa using h3
  refine key _ _ _ _ _ _ hp hp' ?_ ?_ hz hz'
  · rw [List.map_ofFn]
    exact congrArg List.ofFn (funext fun i => by simp [hl i])
  · rw [List.map_ofFn]
    exact congrArg List.ofFn (funext fun j => by simp [hu j])

end Faithful

end Kuperberg.TypedIntegrals
