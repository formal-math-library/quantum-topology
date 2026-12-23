/-
Braiding universality of an object of a unitary braided fusion category, in both descriptions.
-/
import Canon.BraidRep.UniversalAnyons
import Canon.Lemmas.BraidRep.Transfer
import Canon.Lemmas.JonesRep.NonAbelian
import Canon.Lemmas.KazhdanWenzl.PartialTraceNondeg
import Canon.Lemmas.Links3.Proofs.Category.BraidRepresentation
import Canon.Lemmas.Links3.Proofs.Category.ConjugateDensity
import Canon.Lemmas.TensorCat.FusionMultiplicity
import Canon.Lemmas.TensorCat.FusionTower.Level
import Canon.Lemmas.TensorCat.TensorFactorScalar
import Canon.Other.Proofs.Lemmas.Category.Unitary.HomSpace

/-!
# Braiding universal objects of a unitary braided fusion category

`Canon.IsBraidingUniversalAnyon U X` and the official `BraidRep.IsBraidingUniversal X` say that the
braids on many copies of an object `X` are dense in the special unitary groups of the irreducible
spaces of states. The first looks at the morphisms `X^{⊗n} ⟶ Y`, with the inner product of the
unitary structure `U`, and asks that `X` is not an abelian anyon; the second looks at the morphisms
`Y ⟶ X^{⊗n}`, and asks for an irreducible space other than a line. In a unitary braided fusion
category they agree: taking adjoints carries one space of morphisms to the other, and when the
braids on some number of copies do not commute, some irreducible space is not a line for every
larger number of copies.

## Main results

* `Published3.Links.BraidingUniversalAnyon.isBraidingUniversalAnyon_iff`
-/

open CategoryTheory MonoidalCategory JonesRep Matrix
open _root_.BraidRep

universe v u

namespace Published3.Links.BraidingUniversalAnyon

section Representations

variable {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V] {σ : Representation ℂ G V}

/-- When two elements of a group do not act by commuting operators in a representation that is
unitary in some basis, the representation has an irreducible subrepresentation other than a
line. -/
theorem exists_isIrreducible_of_ne {m : ℕ} (b : Module.Basis (Fin m) ℂ V)
    (hb : ∀ g, LinearMap.toMatrix b b (σ g) ∈ unitaryGroup (Fin m) ℂ) {x y : G}
    (hxy : σ (x * y) ≠ σ (y * x)) :
    ∃ W : Subrepresentation σ, W.toRepresentation.IsIrreducible ∧
      Module.finrank ℂ W.toSubmodule ≠ 1 := by
  let f : G →* Matrix (Fin m) (Fin m) ℂ := (LinearMap.toMatrixAlgEquiv b : _ →* _).comp σ
  let ρ : Representation ℂ G (Fin m → ℂ) :=
    (Matrix.toLinAlgEquiv' (R := ℂ)).toAlgHom.toMonoidHom.comp f
  have e : σ.Equiv ρ := Representation.Equiv.mk b.equivFun fun g => LinearMap.ext fun v =>
    (LinearMap.toMatrix_mulVec_repr b b (σ g) v).symm
  refine exists_isIrreducible_finrank_ne_one_of_equiv e.symm
    (exists_isIrreducible_finrank_ne_one_of_not_commute (f.codRestrict _ hb) ρ (fun _ => rfl)
      (a := x) (b := y) fun h => hxy ?_)
  refine (LinearMap.toMatrixAlgEquiv b).injective ?_
  exact (f.map_mul x y).trans (h.trans (f.map_mul y x).symm)

/-- When all elements of a group act by commuting operators, the irreducible subrepresentations
of finite dimension are lines. -/
theorem finrank_eq_one_of_forall_eq (h : ∀ x y, σ (x * y) = σ (y * x)) (W : Subrepresentation σ)
    [FiniteDimensional ℂ W.toSubmodule] (hW : W.toRepresentation.IsIrreducible) :
    Module.finrank ℂ W.toSubmodule = 1 := by
  have hs : ∀ g, ∃ c : ℂ, W.toRepresentation g = c • LinearMap.id := fun g => by
    let f : W.toRepresentation.IntertwiningMap W.toRepresentation :=
      ⟨W.toRepresentation g, fun x => LinearMap.ext fun w => Subtype.ext <|
        (LinearMap.congr_fun (σ.map_mul g x) w).symm.trans
          ((LinearMap.congr_fun (h g x) w).trans (LinearMap.congr_fun (σ.map_mul x g) w))⟩
    obtain ⟨c, hc⟩ :=
      Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed.2 f
    exact ⟨c, (congrArg Representation.IntertwiningMap.toLinearMap hc).symm⟩
  have e := equivOfToSubmoduleEqTop (⊤ : Subrepresentation W.toRepresentation) rfl
  exact (finrank_eq_of_equiv e).symm.trans
    (finrank_eq_one_of_isIrreducible_of_forall_eq_smul hs ⊤ (isIrreducible_of_equiv e.symm hW))

end Representations

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C]

/-- The adjoint of a morphism out of a tensor power, as a morphism into the tensor power. -/
def adjoint (U : Canon.UnitaryStructure C) (X Y : C) (n : ℕ) :
    (Canon.tensorPow X n ⟶ Y) ≃ₗ⋆[ℂ] (Y ⟶ tensorPow X n) where
  toFun f := U.dagger f ≫ eqToHom (BraidRep.tensorPow_eq X n).symm
  invFun g := U.dagger (g ≫ eqToHom (BraidRep.tensorPow_eq X n))
  map_add' f g := by rw [U.dagger_add, Preadditive.add_comp]
  map_smul' z f := by rw [U.dagger_smul, Linear.smul_comp]
  left_inv f := by simp [U.dagger_dagger]
  right_inv g := by simp [U.dagger_dagger]

/-- Taking adjoints carries the braid group action on the morphisms out of a tensor power to the
action on the morphisms into it. -/
theorem adjoint_homBraidRep (U : Canon.UnitaryStructure C) (X Y : C) (n : ℕ)
    (b : Braid.BraidGroup n) (f : Canon.tensorPow X n ⟶ Y) :
    adjoint U X Y n (Canon.homBraidRep ℂ X n Y (Bridge.Braid.groupEquiv n b) f) =
      homRep ℂ Y X n b (adjoint U X Y n f) := by
  have h : (Canon.tensorPowBraidRep X n (Bridge.Braid.groupEquiv n b)).hom =
      eqToHom (BraidRep.tensorPow_eq X n).symm ≫ (rep X n b).hom ≫
        eqToHom (BraidRep.tensorPow_eq X n) := by
    rw [← BraidRep.conjAut_rep, Iso.conjAut_hom]
    rfl
  change U.dagger ((Canon.tensorPowBraidRep X n _).inv ≫ f) ≫ _ =
    (U.dagger f ≫ _) ≫ (rep X n b).hom
  rw [U.dagger_comp, U.dagger_inv _ (U.dagger_tensorPowBraidRep X n _), h]
  simp

/-- Two braids act in the same way on the morphisms out of a tensor power exactly when they do on
the morphisms into it. -/
theorem homBraidRep_eq_iff (U : Canon.UnitaryStructure C) (X Y : C) (n : ℕ)
    (a b : Braid.BraidGroup n) :
    Canon.homBraidRep ℂ X n Y (Bridge.Braid.groupEquiv n a) =
        Canon.homBraidRep ℂ X n Y (Bridge.Braid.groupEquiv n b) ↔
      homRep ℂ Y X n a = homRep ℂ Y X n b := by
  refine ⟨fun h => LinearMap.ext fun g => ?_, fun h => LinearMap.ext fun f =>
    (adjoint U X Y n).injective (by rw [adjoint_homBraidRep, adjoint_homBraidRep, h])⟩
  obtain ⟨f, rfl⟩ := (adjoint U X Y n).surjective g
  rw [← adjoint_homBraidRep, ← adjoint_homBraidRep, h]

/-- The braiding representation on the morphisms out of a tensor power, as a unitary
representation, has the action on the morphisms into it as a conjugate linear copy. -/
theorem exists_conj {U : Canon.UnitaryStructure C} {X Y : C} {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] {ρ : Canon.BraidGroup n →* (H ≃ₗᵢ[ℂ] H)}
    (hρ : Canon.IsUnitaryHomRep U X Y n ρ) :
    ∃ T : H ≃ₗ⋆[ℂ] (Y ⟶ tensorPow X n), ∀ b x,
      T (ρ (Bridge.Braid.groupEquiv n b) x) = homRep ℂ Y X n b (T x) := by
  obtain ⟨-, L, -, -, hL⟩ := hρ
  exact ⟨L.trans (adjoint U X Y n), fun b x => (congrArg _ (hL _ x)).trans
    (adjoint_homBraidRep U X Y n b (L x))⟩

section Shift

omit [Preadditive C] [Linear ℂ C]

/-- An automorphism of a tensor power, with one more factor on the left. -/
def addFactor (X : C) (n : ℕ) :
    Aut (tensorPow X n) →* Aut (tensorPow X (n + 1)) :=
  (tensorLeft X).mapAut _

/-- The automorphism by which a braid acts, with one more factor on the left, is the action of
some braid with one more strand. -/
theorem exists_rep_eq_addFactor (X : C) (n : ℕ) (b : Braid.BraidGroup n) :
    ∃ b' : Braid.BraidGroup (n + 1),
      rep X (n + 1) b' = addFactor X n (rep X n b) := by
  cases n with
  | zero => exact ⟨1, by rw [rep_eq_one_of_le_one X zero_le_one b, map_one, map_one]⟩
  | succ n =>
    suffices h : (rep X (n + 1)).range.map (addFactor X (n + 1)) ≤
        (rep X (n + 2)).range from h ⟨_, ⟨b, rfl⟩, rfl⟩
    rw [range_rep_succ, range_rep_succ, MonoidHom.map_closure,
      Subgroup.closure_le]
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    exact Subgroup.subset_closure ⟨i.succ, rfl⟩

/-- When tensoring with `X` is injective on morphisms and some braids on `n` strands do not act on
the tensor power of `X` by commuting automorphisms, the same holds for more strands. -/
theorem exists_rep_ne_of_le {X : C} (hX : ∀ A B, Function.Injective fun f : A ⟶ B => X ◁ f)
    {n m : ℕ} (hnm : n ≤ m)
    (h : ∃ a b, rep X n (a * b) ≠ rep X n (b * a)) :
    ∃ a b, rep X m (a * b) ≠ rep X m (b * a) := by
  induction m, hnm using Nat.le_induction with
  | base => exact h
  | succ m _ ih =>
    obtain ⟨a, b, hab⟩ := ih
    obtain ⟨a', ha⟩ := exists_rep_eq_addFactor X m a
    obtain ⟨b', hb⟩ := exists_rep_eq_addFactor X m b
    refine ⟨a', b', fun e => hab (Iso.ext (hX _ _ ?_))⟩
    rw [map_mul, map_mul, ha, hb, ← map_mul, ← map_mul, ← map_mul, ← map_mul] at e
    exact congrArg Iso.hom e

end Shift

section Fusion

open TensorCat

variable [IsTensor ℂ C] [IsSemisimple C]

omit [BraidedCategory C] in
/-- Tensoring with an object that is not zero is injective on the morphisms of a semisimple tensor
category. -/
theorem whiskerLeft_injective {X : C} (hX : 𝟙 X ≠ 0) (A B : C) :
    Function.Injective fun f : A ⟶ B => X ◁ f := by
  have : Limits.HasKernels C := IsLocallyFinite.hasKernels ℂ C
  have : MonoidalPreadditive C := IsMultitensor.monoidalPreadditiveB ℂ
  let _ : RigidCategory C := IsMultitensor.rigidCategory ℂ C
  have : Simple (𝟙_ C) := simple_unit ℂ
  have hη : η_ (ᘁX) X ≠ 0 := fun h0 => hX <| by
    have h1 := ExactPairing.coevaluation_evaluation (ᘁX) X
    rw [h0, MonoidalPreadditive.whiskerLeft_zero, Limits.zero_comp] at h1
    calc 𝟙 X = (ρ_ X).inv ≫ ((ρ_ X).hom ≫ (λ_ X).inv) ≫ (λ_ X).hom := by simp
      _ = 0 := by rw [← h1, Limits.zero_comp, Limits.comp_zero]
  obtain ⟨r, hr⟩ := IsSemisimpleObject.exists_retraction
    (exists_bicone_simple ℂ ((ᘁX : C) ⊗ X)) hη
  intro f g h
  refine whiskerLeft_injective_of_retract ⟨_, r, hr⟩ A B ?_
  have h' : X ◁ f = X ◁ g := h
  simp only [tensor_whiskerLeft, h']

omit [Linear ℂ C] [IsTensor ℂ C] [IsSemisimple C] in
/-- An object whose braids do not all act in the same way is not zero. -/
theorem id_ne_zero_of_rep_ne [MonoidalPreadditive C] {X : C} {n : ℕ} {a b : Braid.BraidGroup n}
    (h : rep X n a ≠ rep X n b) : 𝟙 X ≠ 0 := fun h0 => h <| by
  cases n with
  | zero => rw [rep_eq_one_of_le_one X zero_le_one a,
      rep_eq_one_of_le_one X zero_le_one b]
  | succ n =>
    have h1 : 𝟙 (X ⊗ tensorPow X n) = 0 := by
      rw [← id_whiskerRight, h0, MonoidalPreadditive.zero_whiskerRight]
    have hz := (Limits.IsZero.iff_id_eq_zero _).2 h1
    exact Iso.ext (hz.eq_of_src _ _)

/-- **Braiding universality is the same** in both descriptions: for an object of a unitary braided
fusion category, and more generally of a unitary braided semisimple tensor category. -/
theorem isBraidingUniversalAnyon_iff (U : Canon.UnitaryStructure C) (X : C) :
    Canon.IsBraidingUniversalAnyon U X ↔ IsBraidingUniversal X := by
  have : MonoidalPreadditive C := IsMultitensor.monoidalPreadditiveB ℂ
  constructor
  · rintro ⟨⟨n, Y, a, b, hY, hab⟩, n₀, hd⟩
    refine isBraidingUniversal_of_forall_of_exists_ne_one (n₀ := n₀)
      (fun n hn Y hY => ?_) ?_
    · obtain ⟨d, ρ, hρ, hden⟩ := hd n hn Y hY
      obtain ⟨T, hT⟩ := exists_conj hρ
      exact (ConjugateDensity.forall_isDense_iff ρ _ T _ hT).1 hden
    · obtain ⟨a, rfl⟩ := (Bridge.Braid.groupEquiv n).surjective a
      obtain ⟨b, rfl⟩ := (Bridge.Braid.groupEquiv n).surjective b
      rw [← map_mul, ← map_mul, Ne, homBraidRep_eq_iff U] at hab
      have hab' : rep X n (a * b) ≠ rep X n (b * a) := fun h =>
        hab (congrArg (fun φ : Aut _ => Linear.rightComp ℂ Y φ.hom) h)
      obtain ⟨a, b, hab⟩ := exists_rep_ne_of_le
        (whiskerLeft_injective (id_ne_zero_of_rep_ne hab')) (le_max_left n n₀) ⟨a, b, hab'⟩
      obtain ⟨Z, hZ, u, hu⟩ := KazhdanWenzl.exists_simple_comp_ne_zero
        (exists_bicone_simple ℂ _) (sub_ne_zero.2 fun e => hab (Iso.ext e))
      obtain ⟨d, ρ, hρ, -⟩ := hd _ (le_max_right n n₀) Z hZ
      obtain ⟨T, hT⟩ := exists_conj hρ
      refine ⟨_, le_max_right n n₀, Z, hZ, exists_isIrreducible_of_ne
        (ConjugateDensity.conjBasis (EuclideanSpace.basisFun (Fin d) ℂ).toBasis T)
        (fun g => ?_) (x := a) (y := b) fun e => hu ?_⟩
      · rw [ConjugateDensity.toMatrix_conjBasis _ T
          (f := (ρ (Bridge.Braid.groupEquiv _ g)).toLinearEquiv.toLinearMap) (hT g)]
        exact map_star_mem_unitaryGroup_iff.2
          ((toMatrix_mem_unitaryGroup_iff _ _).2 (ρ _).inner_map_map)
      · rw [Preadditive.comp_sub, sub_eq_zero]
        exact LinearMap.congr_fun e u
  · rintro ⟨n₀, hd, n, hn, Y, hY, W, hW, h1⟩
    refine ⟨?_, n₀, fun n hn Y hY => ?_⟩
    · by_contra hna
      have := Module.finite_of_finrank_pos (zero_lt_one.trans h1)
      refine h1.ne' (finrank_eq_one_of_forall_eq (fun a b => ?_) W hW)
      by_contra hab
      rw [← homBraidRep_eq_iff U, map_mul (Bridge.Braid.groupEquiv n),
        map_mul (Bridge.Braid.groupEquiv n)] at hab
      exact hna ⟨n, Y, _, _, hY, hab⟩
    · have : Canon.HasScalarEnd_o ℂ Y := ⟨IsLocallyFinite.bijective_algebraMap_end ℂ Y⟩
      have := IsLocallyFinite.finite_hom (k := ℂ) (Canon.tensorPow X n) Y
      obtain ⟨ρ, hρ⟩ := U.exists_isUnitaryHomRep X Y n
      obtain ⟨T, hT⟩ := exists_conj hρ
      exact ⟨_, ρ, hρ, (ConjugateDensity.forall_isDense_iff ρ _ T _ hT).2 (hd n hn Y hY)⟩

end Fusion

end Published3.Links.BraidingUniversalAnyon
