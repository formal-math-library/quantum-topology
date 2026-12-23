/-
Extensions with a given lift form a torsor under the third cohomology group.
-/
import Canon.Lemmas.Algebra.AddTorsorOfRel
import Canon.Lemmas.FurtherTheory.CrossedTwist.TwistEquiv
import Canon.Lemmas.GroupCohomology.TrivialUnitsThree
import Canon.Lemmas.TensorCat.CoboundaryTwist
import Canon.Lemmas.TensorCat.GroupTheoretical.ConjugateCochain
import Canon.Lemmas.TensorCat.Picard.CrossedGlue.LiftedTwist
import Canon.Lemmas.TensorCat.Picard.CrossedGlue.TwistFree
import Canon.Lemmas.TensorCat.Picard.CrossedGlue.TwistTransitive

/-!
# The torsor of extensions with a given lift

* `FurtherTheory.CrossedTwist.exists_twistEquiv_coboundary`: the identity functor, its tensor
  structure scaled by a cochain that is `1` at units, twists an extension by the coboundary;
  `isEquivalent_of_twistEquiv_coboundary`: so twisting by a coboundary gives an equivalent
  extension.
* `FurtherTheory.CrossedTwist.isTwist_iff`: `IsTwist` in terms of twisted equivalences.
* `FurtherTheory.CrossedTwist.isTwist_zero_iff`, `isTwist_add`, `isTwist_eq_zero_of_self`: twisting
  by the zero class is equivalence, twists add, and a twist of an extension to itself is trivial.
* `FurtherTheory.CrossedTwist.exists_addTorsor_isTwist`: when an extension exists, the extensions
  with lift `L` up to equivalence form a torsor under `H³(G, k^×)`.
-/

noncomputable section

namespace FurtherTheory.CrossedTwist

open CategoryTheory MonoidalCategory groupCohomology TensorCat
open TensorCat.trivialUnitsModule TensorCat.LiftedExtension

open Functor.LaxMonoidal Functor.OplaxMonoidal

universe w t

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k] {C : FinTensorCat.{w, w, w + 1} k}
  [BraidedCategory C.carrier]

section Coboundary

variable {G : Type t} [Group G]
  {L : MonoidalFunctor (Discrete G) (BraidedAutGroupoid k C.carrier)}

omit [CharZero k] in
/-- **Scaling the tensor structure of the identity twists an extension by a coboundary.** -/
theorem exists_twistEquiv_coboundary (E : LiftedExtension L) {ω : G → G → G → kˣ}
    (hω : IsUnitalCocycle ω) (ψ : G → G → kˣ) (hl : ∀ g, ψ 1 g = 1) (hr : ∀ g, ψ g 1 = 1)
    (h : ∀ g h l, ω g h l * (ψ g h * ψ (g * h) l) = ψ h l * ψ g (h * l)) :
    Nonempty (TwistEquiv ω E E) := by
  classical
  have := E.extension.total.isFusion
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := E.extension.total.carrier)
  have := IsMultitensor.monoidalLinear (k := k) (C := E.extension.total.carrier)
  obtain ⟨a⟩ := E.extension.total.crossed.grading.nonempty_anchor_of_isFaithful (k := k)
    E.extension.isFaithful
  let γ := E.extension.total.crossed.grading
  let J : ∀ X Y : E.extension.total.carrier, X ⊗ Y ≅ X ⊗ Y := fun X Y =>
    Twist.scale₂Iso γ.proj γ.degrees (Grading.proj_comp_proj γ) (Grading.sum_degrees_proj γ) ψ X Y
  have hJ : ∀ {x y : G} {X Y : E.extension.total.carrier}, γ.component x X → γ.component y Y →
      (J X Y).hom = (ψ x y : k) • 𝟙 (X ⊗ Y) := fun {x y X Y} hX hY => by
    have e := Twist.tensorHom_comp_scale₂ γ.proj γ.degrees (Grading.proj_comp_proj γ)
      (Grading.sum_degrees_proj γ) (fun a b => (ψ a b : k)) (f := 𝟙 X) (g := 𝟙 Y) (a := x) (b := y)
      (by rw [Category.id_comp, γ.proj_of_mem hX, if_pos rfl])
      (by rw [Category.id_comp, γ.proj_of_mem hY, if_pos rfl])
    rw [id_tensorHom_id, Category.id_comp] at e
    exact e
  have hleft : ∀ {U : E.extension.total.carrier}, γ.component 1 U → ∀ Y,
      (J U Y).hom = 𝟙 (U ⊗ Y) := fun {U} hU Y => by
    refine Twist.hom_ext₂ γ.proj γ.degrees (Grading.sum_degrees_proj γ) fun x y => ?_
    change _ ≫ Twist.scale₂ γ.proj γ.degrees (fun a b => (ψ a b : k)) U Y = _
    rw [Twist.tensorHom_comp_scale₂ γ.proj γ.degrees (Grading.proj_comp_proj γ)
      (Grading.sum_degrees_proj γ) _ (Twist.proj_comp_proj_self _ (Grading.proj_comp_proj γ) x U)
      (Twist.proj_comp_proj_self _ (Grading.proj_comp_proj γ) y Y), Category.comp_id]
    by_cases hx : x = 1
    · rw [hx, hl, Units.val_one, one_smul]
    · rw [γ.proj_of_mem hU, if_neg hx, MonoidalPreadditive.zero_tensor, smul_zero]
  have hright : ∀ {U : E.extension.total.carrier}, γ.component 1 U → ∀ Y,
      (J Y U).hom = 𝟙 (Y ⊗ U) := fun {U} hU Y => by
    refine Twist.hom_ext₂ γ.proj γ.degrees (Grading.sum_degrees_proj γ) fun x y => ?_
    change _ ≫ Twist.scale₂ γ.proj γ.degrees (fun a b => (ψ a b : k)) Y U = _
    rw [Twist.tensorHom_comp_scale₂ γ.proj γ.degrees (Grading.proj_comp_proj γ)
      (Grading.sum_degrees_proj γ) _ (Twist.proj_comp_proj_self _ (Grading.proj_comp_proj γ) x Y)
      (Twist.proj_comp_proj_self _ (Grading.proj_comp_proj γ) y U), Category.comp_id]
    by_cases hy : y = 1
    · rw [hy, hr, Units.val_one, one_smul]
    · rw [γ.proj_of_mem hU, if_neg hy, MonoidalPreadditive.tensor_zero, smul_zero]
  have hleft' : ∀ {U : E.extension.total.carrier}, γ.component 1 U → ∀ Y,
      (J U Y).inv = 𝟙 (U ⊗ Y) := fun {U} hU Y => by
    rw [← Category.id_comp (J U Y).inv, ← hleft hU Y, Iso.hom_inv_id, hleft hU Y]
  have hright' : ∀ {U : E.extension.total.carrier}, γ.component 1 U → ∀ Y,
      (J Y U).inv = 𝟙 (Y ⊗ U) := fun {U} hU Y => by
    rw [← Category.id_comp (J Y U).inv, ← hright hU Y, Iso.hom_inv_id, hright hU Y]
  let t : BraidedGCrossed.Tensorator ω E.extension.total.crossed E.extension.total.crossed :=
    { functor := 𝟭 E.extension.total.carrier
      map_component := fun _ _ h => h
      tensorIso := J
      tensorIso_naturality := fun f f' => Twist.tensorHom_comp_scale₂_comm γ.proj γ.degrees
        (Grading.proj_naturality γ) (Grading.proj_comp_proj γ) (Grading.sum_degrees_proj γ)
        (fun a b => (ψ a b : k)) f f'
      tensorIso_assoc := fun {x y z X Y Z} hX hY hZ => by
        have hk := congrArg Units.val (h x y z)
        simp only [Units.val_mul] at hk
        simp only [Functor.id_map, Functor.id_obj, hJ hX hY, hJ hY hZ,
          hJ (γ.tensor_mem hX hY) hZ, hJ hX (γ.tensor_mem hY hZ),
          MonoidalLinear.smul_whiskerRight, id_whiskerRight, MonoidalLinear.whiskerLeft_smul,
          whiskerLeft_id, Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id,
          smul_smul]
        congr 1
        linear_combination hk }
  have hc : t.CarriesTrivialBraiding := fun U hU X => by
    change (E.extension.total.crossed.trivialBraiding U hU X).hom ≫ (J X U).inv =
      (J U X).inv ≫ (E.extension.total.crossed.trivialBraiding U hU X).hom
    rw [hright' hU, hleft' hU, Category.id_comp, Category.comp_id]
  have he := t.mapsBraiding_η a (fun g h => ⟨hω.map_one_mid g h, hω.map_one_right g h⟩) hc
  have hi : ∀ b, γ.component 1 (E.incl.obj b) := fun b => (E.extension.emb.obj b).property
  refine ⟨TwistEquiv.ofTensorator t he E.incl.rightUnitor (fun b b' => ?_)
    (fun g b => lift_of_crossing t he a E.incl.rightUnitor g b fun X hX => ?_)⟩
  · change (J (E.incl.obj b) (E.incl.obj b')).hom ≫ μ E.incl b b' ≫ 𝟙 _ = (𝟙 _ ⊗ₘ 𝟙 _) ≫ _
    rw [hleft (hi b)]
    simp
  · change _ ≫ (J (E.incl.obj ((autFunctor L g).obj b)) X).inv ≫ 𝟙 _ ▷ X =
      (J X (E.incl.obj b)).inv ≫ X ◁ 𝟙 _ ≫ _
    rw [hleft' (hi _), hright' (hi b)]
    simp
    rfl

omit [CharZero k] in
/-- **Twisting by a coboundary gives an equivalent extension.** -/
theorem isEquivalent_of_twistEquiv_coboundary {E E' : LiftedExtension L} {ω : G → G → G → kˣ}
    (ψ : G → G → kˣ) (hl : ∀ g, ψ 1 g = 1) (hr : ∀ g, ψ g 1 = 1)
    (hψ : ∀ g h l, ω g h l * (ψ h l * ψ g (h * l)) = ψ g h * ψ (g * h) l)
    (T : TwistEquiv ω E E') : E.IsEquivalent E' := by
  classical
  have := E'.extension.total.isFusion
  obtain ⟨a⟩ := E'.extension.total.crossed.grading.nonempty_anchor_of_isFaithful (k := k)
    E'.extension.isFaithful
  have e : ∀ g h l, (ω g h l)⁻¹ = ψ h l * ψ g (h * l) * (ψ g h * ψ (g * h) l)⁻¹ := fun g h l => by
    rw [← hψ, mul_inv_rev, mul_inv_cancel_left]
  have hω : IsUnitalCocycle fun g h l => (ω g h l)⁻¹ :=
    ⟨fun a b c d => by
      refine Additive.ofMul.injective ?_
      simp only [e, mul_assoc, ofMul_mul, ofMul_inv]
      abel,
      fun g l => by simp [e, hl], fun g l => by simp [e, hl, hr, mul_comm],
      fun g l => by simp [e, hr]⟩
  obtain ⟨S⟩ := exists_twistEquiv_coboundary E hω ψ hl hr fun g h l => by
    rw [← hψ, inv_mul_cancel_left]
  exact (S.trans T).isEquivalent (fun g h l => inv_mul_cancel (ω g h l)) a

end Coboundary

section Torsor

variable {G : Type (max w t)} [Group G]
  {L : MonoidalFunctor (Discrete G) (BraidedAutGroupoid k C.carrier)}

omit [CharZero k] in
/-- A twist is witnessed by a twisted equivalence, for a cocycle that is `1` at units. -/
theorem isTwist_iff (x : groupCohomology (trivialUnitsModule.{w, t} k G) 3)
    (E E' : LiftedExtension L) :
    LiftedExtension.IsTwist.{w, w, w + 1, t} x E E' ↔
      ∃ z, π (trivialUnitsModule.{w, t} k G) 3 z = x ∧
      IsUnitalCocycle (cocycleValue z) ∧ Nonempty (TwistEquiv (cocycleValue z) E E') := by
  refine exists_congr fun z => and_congr_right fun _ => ⟨fun ⟨hz, h⟩ => ⟨⟨hz.1,
      IsNormalizedMulCocycle₃.map_one_fst hz, hz.2, IsNormalizedMulCocycle₃.map_one_thd hz⟩,
      (nonempty_twistEquiv_iff (hω := hz)).2 h⟩,
    fun ⟨hz, h⟩ => ⟨⟨hz.isCocycle, hz.map_one_mid⟩,
      (nonempty_twistEquiv_iff (hω := ⟨hz.isCocycle, hz.map_one_mid⟩)).1 h⟩⟩

omit [CharZero k] in
/-- The twist by a normalised cocycle is a twist by its class. -/
theorem isTwist_twist (E : LiftedExtension L) {ω : G → G → G → kˣ}
    (hω : IsNormalizedMulCocycle₃ ω) (z : cocycles (trivialUnitsModule.{w, t} k G) 3)
    (hz : cocycleValue z = ω) :
    LiftedExtension.IsTwist.{w, w, w + 1, t} (π (trivialUnitsModule.{w, t} k G) 3 z) E
      (E.cocycleTwist ω hω) := by
  subst hz
  exact ⟨z, rfl, hω, (nonempty_twistEquiv_iff (hω := hω)).1 ⟨twistSelfEquiv E hω⟩⟩

omit [CharZero k] in
/-- Every extension has a twist by every class. -/
theorem exists_isTwist (x : groupCohomology (trivialUnitsModule.{w, t} k G) 3)
    (E : LiftedExtension L) : ∃ E', LiftedExtension.IsTwist.{w, w, w + 1, t} x E E' := by
  obtain ⟨z, rfl, hz⟩ := trivialUnitsModule.exists_unital_π_eq x
  exact ⟨_, isTwist_twist E ⟨isMulCocycle₃B_cocycleValue z, fun g l => (hz g l).2.1⟩ z rfl⟩

omit [CharZero k] in
/-- Twists add. -/
theorem isTwist_add {x y : groupCohomology (trivialUnitsModule.{w, t} k G) 3}
    {E E' E'' : LiftedExtension L} (h : LiftedExtension.IsTwist.{w, w, w + 1, t} x E E')
    (h' : LiftedExtension.IsTwist.{w, w, w + 1, t} y E' E'') :
    LiftedExtension.IsTwist.{w, w, w + 1, t} (x + y) E E'' := by
  obtain ⟨z, rfl, hz, ⟨T⟩⟩ := (isTwist_iff _ _ _).1 h
  obtain ⟨z', rfl, hz', ⟨T'⟩⟩ := (isTwist_iff _ _ _).1 h'
  refine (isTwist_iff _ _ _).2 ⟨z + z', map_add _ _ _, ⟨isMulCocycle₃B_cocycleValue _, ?_, ?_, ?_⟩,
    ⟨(cocycleValue_add z z').symm ▸ T.trans T'⟩⟩ <;> intro g l <;>
    simp [cocycleValue_add, hz.map_one_left, hz'.map_one_left, hz.map_one_mid, hz'.map_one_mid,
      hz.map_one_right, hz'.map_one_right]

omit [CharZero k] in
/-- Twisting by the zero class is equivalence. -/
theorem isTwist_zero_iff (E E' : LiftedExtension L) :
    LiftedExtension.IsTwist.{w, w, w + 1, t}
        (0 : groupCohomology (trivialUnitsModule.{w, t} k G) 3) E E' ↔
      E.IsEquivalent E' := by
  have := E'.extension.total.isFusion
  obtain ⟨a⟩ := E'.extension.total.crossed.grading.nonempty_anchor_of_isFaithful (k := k)
    E'.extension.isFaithful
  rw [isTwist_iff, isEquivalent_iff_nonempty_twistEquiv a]
  refine ⟨fun ⟨z, hx, hz, ⟨T⟩⟩ => ?_, fun h => ⟨0, map_zero _, ?_, ?_⟩⟩
  · obtain ⟨ψ, hψ⟩ := (π_eq_iff 0 z).1 ((map_zero _).trans hx.symm)
    obtain ⟨φ, hl, hr, hφ⟩ := exists_unital_of_eq_mul_coboundary
      (ω := cocycleValue (0 : cocycles (trivialUnitsModule.{w, t} k G) 3))
      (fun g l => by rw [cocycleValue_zero]) hz.map_one_mid hψ
    have hφ' : ∀ g h l, cocycleValue z g h l =
        φ g h * φ (g * h) l * (φ h l * φ g (h * l))⁻¹ := fun g h l => by
      rw [hφ g h l, cocycleValue_zero, one_mul]
    have hinv : IsUnitalCocycle fun g h l => (cocycleValue z g h l)⁻¹ :=
      ⟨fun a b c d => by
        have e := congrArg (fun u : kˣ => u⁻¹) (hz.isCocycle a b c d)
        simp only [mul_inv_rev] at e
        refine Additive.ofMul.injective ?_
        replace e := congrArg Additive.ofMul e
        simp only [ofMul_mul] at e ⊢
        linear_combination (norm := abel) e,
        fun g l => by simp [hz.map_one_left], fun g l => by simp [hz.map_one_mid],
        fun g l => by simp [hz.map_one_right]⟩
    obtain ⟨S⟩ := exists_twistEquiv_coboundary E hinv (fun g h => φ g h) hl hr fun g h l => by
      rw [hφ']
      refine Additive.ofMul.injective ?_
      simp only [ofMul_mul, ofMul_inv]
      abel
    have e : (fun g h l => (cocycleValue z g h l)⁻¹ * cocycleValue z g h l) =
        fun _ _ _ => (1 : kˣ) := by simp
    exact ⟨e ▸ S.trans T⟩
  · rw [cocycleValue_zero]
    exact ⟨fun _ _ _ _ => by simp, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  · rw [cocycleValue_zero]
    exact h

/-- A twist of an extension to itself is trivial. -/
theorem isTwist_eq_zero_of_self [Finite G] [IsFusion k C.carrier]
    (hC : HasTrivialMugerCenter C.carrier)
    {x : groupCohomology (trivialUnitsModule.{w, t} k G) 3} {E : LiftedExtension L}
    (h : LiftedExtension.IsTwist.{w, w, w + 1, t} x E E) : x = 0 := by
  classical
  obtain ⟨z, rfl, hz, ⟨T⟩⟩ := (isTwist_iff _ _ _).1 h
  obtain ⟨β, hβ⟩ := exists_coboundary_of_twistEquiv hC hz T
  refine ((π_eq_iff 0 z).2 ⟨β, fun g h l => ?_⟩).symm.trans (map_zero _)
  rw [cocycleValue_zero, one_mul, hβ]

/-- **The extensions with lift `L` form a torsor under `H³(G, k^×)`**, acting by twisting the
associativity constraint. -/
theorem exists_addTorsor_isTwist [Finite G] [IsFusion k C.carrier]
    (hC : HasTrivialMugerCenter C.carrier) (hL : Nonempty (LiftedExtension L)) :
    ∃ T : AddTorsor (groupCohomology (trivialUnitsModule.{w, t} k G) 3)
        (Quot (IsEquivalent : LiftedExtension L → LiftedExtension L → Prop)),
      ∀ (c : groupCohomology (trivialUnitsModule.{w, t} k G) 3) (E E' : LiftedExtension L),
        T.vadd c (Quot.mk _ E) = Quot.mk _ E' ↔ LiftedExtension.IsTwist.{w, w, w + 1, t} c E E' :=
  AddTorsor.exists_vadd_quot_iff _ exists_isTwist (fun _ _ _ _ _ h h' => isTwist_add h h')
    (fun E E' => by
      classical
      obtain ⟨ω, hω, h⟩ := exists_twistEquiv hC E E'
      obtain ⟨z, hz⟩ := exists_cocycleValue_eq hω.isCocycle
      exact ⟨_, (isTwist_iff _ _ _).2 ⟨z, rfl, hz ▸ hω, hz ▸ h⟩⟩)
    (fun _ _ h => isTwist_eq_zero_of_self hC h) isTwist_zero_iff

end Torsor

end FurtherTheory.CrossedTwist

end
