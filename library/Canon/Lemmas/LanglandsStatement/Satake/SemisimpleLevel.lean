/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.CategoryTheory.Linear.Semisimple
import Canon.Lemmas.CategoryTheory.SimpleSummands
import Canon.Lemmas.CategoryTheory.StableSystem.ExtendHom
import Canon.Lemmas.LanglandsStatement.Satake.IntersectionCohomologySystemSimple
import Canon.Lemmas.LanglandsStatement.Satake.SystemBiproducts

/-!
# The Satake category is semisimple when its levels are

If at every level each object of the Satake category is a finite biproduct of intersection
cohomology modules, each object of the category is a finite biproduct of objects `IC_l`: the
decomposition at a level where an object is stable extends to the system. Then the simple
objects are the `IC_l`, a non-zero map of two of them is invertible, being so at a level, and
idempotents split, as a retract of a sum of simple modules is the sum of a subfamily.

## Main results

* `MatrixRealisation.isSumOfIntersectionCohomology_of_level`
* `MatrixRealisation.isSemisimpleCategory_satakeCategory_of_level`
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry DerivedGeometry ClassicalLanglands Opposite

namespace LanglandsStatement.MatrixRealisation

attribute [local instance] smooth_latticeAmbient

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] (hG : HopfAlgebra.IsReductive k H)
  (P : HopfAlgebra.BorelTorus k H X) (ρ : MatrixRealisation k H) {l m : X →+ ℤ} {N : ℕ}

include hG in
/-- A non-zero map of two modules `IC` at a level is an isomorphism. -/
theorem IsIntersectionCohomology.isIso_of_ne_zero (hl : P.IsDominant l) (hm : P.IsDominant m)
    {M M' : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k))}
    (hM : ρ.IsIntersectionCohomology P N l M) (hM' : ρ.IsIntersectionCohomology P N m M')
    {f : M ⟶ M'} (hf : f ≠ 0) : IsIso f := by
  obtain ⟨hq, _⟩ := IsIntersectionCohomology.isSimpleDModule hG P ρ hl hM
  obtain ⟨hq', _⟩ := IsIntersectionCohomology.isSimpleDModule hG P ρ hm hM'
  let φ : (⟨M, hq⟩ : DModule _) ⟶ ⟨M', hq'⟩ := ObjectProperty.homMk f
  have : IsIso φ := isIso_of_hom_simple fun h => hf (congrArg (fun q => q.hom) h)
  exact inferInstanceAs (IsIso ((isQuasicoherentDModule _).ι.map φ))

/-- The levels of the Satake category are semisimple, with simple objects the modules `IC`. -/
def IsSumOfIntersectionCohomologyAtLevels : Prop :=
  ∀ N M, ρ.IsSatakeModule P N M → ∃ (r : ℕ) (l : Fin r → X →+ ℤ)
    (S : Fin r → SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k)))
    (b : Bicone S), (∀ i, P.IsDominant (l i) ∧ ρ.IsIntersectionCohomology P N (l i) (S i)) ∧
      b.pt = M ∧ Nonempty b.IsBilimit

include hG

/-- **Each object is a sum of objects `IC_l`.** -/
theorem isSumOfIntersectionCohomology_of_level
    (hdec : ρ.IsSumOfIntersectionCohomologyAtLevels P) (A : ρ.SatakeCategory P) :
    ρ.IsSumOfIntersectionCohomology P A := by
  obtain ⟨a, ha⟩ := A.property
  let n := a + StableSystem.start A.obj
  have hA : StableSystem.start A.obj ≤ n := Nat.le_add_left _ _
  obtain ⟨r, l, S, ⟨pt, π, ι, hιπ⟩, hS, rfl, ⟨hb⟩⟩ := hdec n _ (ha n (Nat.le_add_right _ _))
  choose B hBs hB using fun i =>
    ρ.exists_isIntersectionCohomology_stableFrom hG P (hS i).1 (hS i).2.1
  let e := fun i =>
    (IsIntersectionCohomology.nonempty_iso hG P ρ (hS i).1 (hB i n le_rfl) (hS i).2).some
  let ι' : ∀ i, B i ⟶ A := fun i =>
    ObjectProperty.homMk (StableSystemCat.extendHom (hBs i) hA ((e i).hom ≫ ι i))
  let π' : ∀ i, A ⟶ B i := fun i =>
    ObjectProperty.homMk (StableSystemCat.extendHom hA (hBs i) (π i ≫ (e i).inv))
  refine ⟨r, l, B, fun i => ⟨(hS i).1, n, hB i⟩,
    { pt := A, π := π', ι := ι', ι_π := fun i j => ?_ }, rfl, ⟨isBilimitOfTotal _ ?_⟩⟩
  · refine ObjectProperty.hom_ext _ ((StableSystemCat.extendHom_comp ..).trans ?_)
    by_cases hij : i = j
    · subst hij
      rw [Category.assoc, ← Category.assoc (ι i), hιπ, dif_pos rfl, eqToHom_refl,
        Category.id_comp, (e i).hom_inv_id, StableSystemCat.extendHom_id, dif_pos rfl]
      rfl
    · rw [Category.assoc, ← Category.assoc (ι i), hιπ, dif_neg hij, zero_comp, comp_zero,
        map_zero, dif_neg hij]
      rfl
  · refine ObjectProperty.hom_ext _ (((ObjectProperty.ι _).map_sum _ _).trans ?_)
    refine StableSystemCat.total_extendHom hA hBs _ _ ?_
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_)
      (CategoryTheory.Limits.IsBilimit.total hb)
    simp

/-- A non-zero map of two objects `IC` is an isomorphism. -/
theorem isIso_of_ne_zero_intersectionCohomologySystem (hl : P.IsDominant l) (hm : P.IsDominant m)
    {A B : ρ.SatakeCategory P} (hA : ρ.IsIntersectionCohomologySystem P l A)
    (hB : ρ.IsIntersectionCohomologySystem P m B) {f : A ⟶ B} (hf : f ≠ 0) : IsIso f := by
  obtain ⟨a, hA⟩ := hA
  obtain ⟨b, hB⟩ := hB
  obtain ⟨c, hc⟩ := StableSystemCat.exists_eq_extendHom f.hom
  let n := a + b + c + StableSystem.start A.obj + StableSystem.start B.obj
  have hsA : StableSystem.start A.obj ≤ n := by omega
  have hsB : StableSystem.start B.obj ≤ n := by omega
  obtain ⟨g, hg⟩ := hc n (by omega) hsA hsB
  have : IsIso g := IsIntersectionCohomology.isIso_of_ne_zero hG P ρ hl hm (hA n (by omega))
    (hB n (by omega)) fun h => hf (ObjectProperty.hom_ext _ (by rw [hg, h, map_zero]; rfl))
  refine ⟨ObjectProperty.homMk (StableSystemCat.extendHom hsB hsA (inv g)),
    ObjectProperty.hom_ext _ ?_, ObjectProperty.hom_ext _ ?_⟩
  · change f.hom ≫ _ = 𝟙 _
    rw [hg]
    exact (StableSystemCat.extendHom_comp ..).trans
      (by rw [IsIso.hom_inv_id, StableSystemCat.extendHom_id])
  · change _ ≫ f.hom = 𝟙 _
    rw [hg]
    exact (StableSystemCat.extendHom_comp ..).trans
      (by rw [IsIso.inv_hom_id, StableSystemCat.extendHom_id])

/-- **Idempotents split.** -/
theorem isIdempotentComplete_satakeCategory_of_level
    (hdec : ρ.IsSumOfIntersectionCohomologyAtLevels P) :
    IsIdempotentComplete (ρ.SatakeCategory P) := by
  refine ⟨fun A p hp => ?_⟩
  have hfaith : ∀ i, (ClassicalLanglands.pushforwardDModule (ρ.ambientInclusion i k)).Faithful :=
    fun i => ⟨fun {M M'} _ _ h => by
      have := ρ.isClosedImmersion_ambientInclusion i k
      exact (bijective_map_pushforwardDModule _ M M').1 h⟩
  obtain ⟨a, ha⟩ := A.property
  obtain ⟨c₀, hc₀⟩ := StableSystemCat.exists_eq_extendHom p.hom
  let n := a + c₀ + StableSystem.start A.obj
  have hA : StableSystem.start A.obj ≤ n := by omega
  obtain ⟨g, hg⟩ := hc₀ n (by omega) hA hA
  have hgg : g ≫ g = g := StableSystemCat.extendHom_injective (R := k) hA hA <| by
    rw [← StableSystemCat.extendHom_comp hA hA hA, ← hg]
    exact congrArg (fun q => q.hom) hp
  have hM : ρ.IsSatakeModule P n (StableSystem.obj A.obj n) := ha n (by omega)
  obtain ⟨r, l, S, b, hS, hpt, ⟨hb⟩⟩ := hdec n _ hM
  obtain ⟨pt, π, ι, hιπ⟩ := b
  subst hpt
  choose hq hsimple using fun i =>
    IsIntersectionCohomology.isSimpleDModule hG P ρ (hS i).1 (hS i).2
  let S' : Fin r → DModule (ρ.latticeAmbient n k) := fun i => ⟨S i, hq i⟩
  let b' : Bicone S' :=
    { pt := ⟨_, hM.1.1.1⟩
      π := fun i => ObjectProperty.homMk (π i)
      ι := fun i => ObjectProperty.homMk (ι i)
      ι_π := fun i j => ObjectProperty.hom_ext _ ((hιπ i j).trans (by
        split_ifs with h
        · subst h; rfl
        · rfl)) }
  have hb' : b'.IsBilimit := isBilimitOfTotal _ (ObjectProperty.hom_ext _
    (((ObjectProperty.ι _).map_sum _ _).trans (CategoryTheory.Limits.IsBilimit.total hb)))
  let g' : b'.pt ⟶ b'.pt := ObjectProperty.homMk g
  have hgg' : g' ≫ g' = g' := ObjectProperty.hom_ext _ hgg
  let κ := kernel.ι (𝟙 b'.pt - g')
  let t : b'.pt ⟶ kernel (𝟙 b'.pt - g') :=
    kernel.lift _ g' (by rw [Preadditive.comp_sub, hgg', Category.comp_id, sub_self])
  have htκ : t ≫ κ = g' := kernel.lift_ι _ _ _
  have hκt : κ ≫ t = 𝟙 _ := (cancel_mono κ).1 <| by
    have h := kernel.condition (𝟙 b'.pt - g')
    rw [Preadditive.comp_sub, Category.comp_id, sub_eq_zero] at h
    rw [Category.assoc, htκ, Category.id_comp]
    exact h.symm
  obtain ⟨s, σ, ⟨K, cπ, cι, cιπ⟩, hK, ⟨hcb⟩⟩ :=
    Bicone.exists_simple_summands_of_retract hb' hsimple κ t hκt
  dsimp only at hK
  subst hK
  choose B hBs hB using fun q =>
    ρ.exists_isIntersectionCohomology_stableFrom hG P (hS (σ q)).1 (hS (σ q)).2.1
  let e := fun q =>
    (IsIntersectionCohomology.nonempty_iso hG P ρ (hS (σ q)).1 (hB q n le_rfl) (hS (σ q)).2).some
  have := hasFiniteBiproducts_satakeCategory ρ P
  let x : ∀ q, B q ⟶ A := fun q => ObjectProperty.homMk
    (StableSystemCat.extendHom (hBs q) hA ((e q).hom ≫ (cι q ≫ κ).hom))
  let y : ∀ q, A ⟶ B q := fun q => ObjectProperty.homMk
    (StableSystemCat.extendHom hA (hBs q) ((t ≫ cπ q).hom ≫ (e q).inv))
  refine ⟨⨁ B, biproduct.desc x, biproduct.lift y, biproduct.hom_ext' _ _ fun q =>
    biproduct.hom_ext _ _ fun q' => ?_, ?_⟩
  · simp only [Category.assoc, biproduct.ι_desc_assoc, biproduct.lift_π, Category.id_comp]
    refine ObjectProperty.hom_ext _ ((StableSystemCat.extendHom_comp ..).trans ?_)
    have h : (cι q ≫ κ).hom ≫ (t ≫ cπ q').hom = (cι q ≫ cπ q').hom := by
      change ((cι q ≫ κ) ≫ t ≫ cπ q').hom = _
      rw [Category.assoc, ← Category.assoc κ, hκt, Category.id_comp]
    rw [Category.assoc, ← Category.assoc (cι q ≫ κ).hom, h, cιπ, biproduct.ι_π]
    by_cases hqq : q = q'
    · subst hqq
      rw [dif_pos rfl, dif_pos rfl]
      exact (congrArg _ ((congrArg ((e q).hom ≫ ·) (Category.id_comp _)).trans
        (e q).hom_inv_id)).trans (StableSystemCat.extendHom_id _)
    · rw [dif_neg hqq, dif_neg hqq]
      exact (congrArg _ ((congrArg ((e q).hom ≫ ·) zero_comp).trans comp_zero)).trans
        (map_zero _)
  · rw [biproduct.lift_desc]
    refine ObjectProperty.hom_ext _ (((ObjectProperty.ι _).map_sum _ _).trans ?_)
    simp only [Functor.map_comp]
    refine (Finset.sum_congr rfl fun q _ => StableSystemCat.extendHom_comp ..).trans ?_
    rw [← map_sum, hg]
    refine congrArg _ ?_
    have htot : ∑ q, t ≫ cπ q ≫ cι q ≫ κ = g' := by
      rw [← Preadditive.comp_sum]
      simp only [← Category.assoc, ← Preadditive.sum_comp]
      rw [show ∑ q, cπ q ≫ cι q = 𝟙 _ from CategoryTheory.Limits.IsBilimit.total hcb]
      exact (congrArg (t ≫ ·) (Category.id_comp κ)).trans htκ
    refine (?_ : _ = ∑ q, (t ≫ cπ q ≫ cι q ≫ κ).hom).trans
      (((ObjectProperty.ι _).map_sum _ _).symm.trans (congrArg (fun q => q.hom) htot))
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Category.assoc, Iso.inv_hom_id_assoc]
    rfl

/-- **The Satake category is semisimple when its levels are.** -/
theorem isSemisimpleCategory_satakeCategory_of_level
    (hdec : ρ.IsSumOfIntersectionCohomologyAtLevels P) :
    IsSemisimpleCategory (ρ.SatakeCategory P) := by
  have hsimple : ∀ {l A}, P.IsDominant l → ρ.IsIntersectionCohomologySystem P l A → Simple A :=
    simple_intersectionCohomologySystem hG P ρ
  exact
    { isSemisimpleObject := fun A => by
        obtain ⟨r, l, B, hB, b, rfl, hb⟩ :=
          isSumOfIntersectionCohomology_of_level hG P ρ hdec A
        exact ⟨r, B, b, fun i => hsimple (hB i).1 (hB i).2, hb, ⟨Iso.refl _⟩⟩
      comp_ne_zero := fun {A B D} _ _ _ {f g} hf hg => by
        obtain ⟨l, hl, hA⟩ :=
          exists_isIntersectionCohomologySystem_of_simple hG P ρ A
        obtain ⟨m, hm, hB⟩ :=
          exists_isIntersectionCohomologySystem_of_simple hG P ρ B
        have := isIso_of_ne_zero_intersectionCohomologySystem hG P ρ hl hm hA hB hf
        exact fun h => hg ((cancel_epi f).1 (h.trans comp_zero.symm))
      toHasFiniteBiproducts := hasFiniteBiproducts_satakeCategory ρ P
      toIsIdempotentComplete := isIdempotentComplete_satakeCategory_of_level hG P ρ hdec }

end LanglandsStatement.MatrixRealisation

end
