import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.GeneratorRetraction
import Canon.Lemmas.FurtherProofs.EmergentFermions.Flux.TransparentCommuting
import Canon.Lemmas.FurtherProofs.EmergentFermions.Flux.TransparentUnit
import Canon.Lemmas.FurtherProofs.EmergentFermions.HalfBraiding.CommutingUnit
import Canon.Lemmas.FurtherProofs.EmergentFermions.HalfBraiding.TransparentRetract
import Canon.Lemmas.FurtherProofs.EmergentFermions.HalfBraiding.UnitCell

/-!
# The unit meets its transparent summands

Let `ε` be a summand of the identity of a half-braided object `b`, along which all endomorphisms of
the unit of the centre are transparent. Over a connected fusion 2-category some point of `b` is not
zero on `ε`. There it commutes with the Müger centre of the endomorphisms of the unit, so it has a
summand that is a 1-morphism of the centre.

## Main results

* `FurtherProofs.EmergentFermions.exists_hom_of_transparent`
-/

universe w₀ w v u

open CategoryTheory Bicategory Limits HigherFusion FarTopology.Fusion TensorCat
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace CategoryTheory.Bicategory

variable {M : Type u} [Bicategory.{w, v} M] {a b c d : M}

/-- 2-morphisms that agree after a 1-morphism agree after every composite with it. -/
theorem whiskerLeft_eq_of_iso_comp {f : a ⟶ b} {g : b ⟶ c} {p : a ⟶ c} (e : p ≅ f ≫ g)
    {x y : c ⟶ d} {η θ : x ⟶ y} (h : g ◁ η = g ◁ θ) : p ◁ η = p ◁ θ := by
  rw [← cancel_mono (e.hom ▷ y), whisker_exchange, whisker_exchange, comp_whiskerLeft,
    comp_whiskerLeft, h]

/-- A retract of a composite with a summand `e` of the identity is a retract of its own composite
with `e`. -/
theorem nonempty_retract_comp {e : b ⟶ b} (r : Retract e (𝟙 b)) {f g : a ⟶ b}
    (t : Retract f (g ≫ e)) : Nonempty (Retract f (f ≫ e)) := by
  have h : e ◁ (r.r ≫ r.i) = 𝟙 _ := by
    calc _ = (r.i ≫ r.r) ▷ 𝟙 b ≫ e ◁ (r.r ≫ r.i) := by simp
      _ = r.i ▷ 𝟙 b ≫ 𝟙 b ◁ (r.r ≫ r.i) ≫ r.r ▷ 𝟙 b := by
        rw [comp_whiskerRight, Category.assoc, ← whisker_exchange]
      _ = _ := by simp [unitors_equal]
  refine ⟨⟨(ρ_ f).inv ≫ f ◁ r.r, f ◁ r.i ≫ (ρ_ f).hom, ?_⟩⟩
  calc _ = (ρ_ f).inv ≫ (t.i ≫ t.r) ▷ 𝟙 b ≫ f ◁ (r.r ≫ r.i) ≫ (ρ_ f).hom := by simp
    _ = (ρ_ f).inv ≫ t.i ▷ 𝟙 b ≫ (g ≫ e) ◁ (r.r ≫ r.i) ≫ t.r ▷ 𝟙 b ≫ (ρ_ f).hom := by
      rw [comp_whiskerRight, Category.assoc, ← whisker_exchange_assoc]
    _ = _ := by rw [comp_whiskerLeft, h]; simp

/-- A modification law that holds on the top of a square holds after pasting with it. -/
theorem SquareComm.pasteNat_of_whiskerLeft_eq {a' b' c' : M} {u₀ : a ⟶ a'} {u : b ⟶ b'}
    {v : c ⟶ c'} {z : a ⟶ b} {z' : a' ⟶ b'} (n₀ : u₀ ≫ z' ≅ z ≫ u) {x y : b ⟶ c} {x' y' : b' ⟶ c'}
    {n₁ : u ≫ x' ≅ x ≫ v} {n₂ : u ≫ y' ≅ y ≫ v} {σ : x ⟶ y} {σ' : x' ⟶ y'}
    (h : z ◁ (u ◁ σ' ≫ n₂.hom) = z ◁ (n₁.hom ≫ σ ▷ v)) :
    SquareComm (pasteNat n₀ n₁) (pasteNat n₀ n₂) (z ◁ σ) (z' ◁ σ') := by
  unfold SquareComm
  simp only [pasteNat, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom]
  calc _ = (α_ u₀ z' x').inv ≫ (u₀ ≫ z') ◁ σ' ≫ n₀.hom ▷ y' ≫ (α_ z u y').hom ≫
        z ◁ n₂.hom ≫ (α_ z y v).inv := by simp
    _ = (α_ u₀ z' x').inv ≫ n₀.hom ▷ x' ≫ (α_ z u x').hom ≫ z ◁ (u ◁ σ' ≫ n₂.hom) ≫
        (α_ z y v).inv := by rw [whisker_exchange_assoc]; simp
    _ = _ := by rw [h]; simp

end CategoryTheory.Bicategory

namespace FurtherProofs.EmergentFermions

variable {M : Type u} [Bicategory.{w, v} M] {MC : MonoidalBicategory M}

section Trivialised

variable {S : TensorAssociator M} {φ : S.tensor ⟶ S.tensor} {p p' p'' : M × M} {η : φ.app p ≅ 𝟙 _}
  {η' : φ.app p' ≅ 𝟙 _} {η'' : φ.app p'' ≅ 𝟙 _}

/-- Trivialisations of a transformation commute with a 1-morphism when its square is trivial. -/
theorem commutesWith_iff_squareComm (q : p ⟶ p') : HigherFusion.CommutesWith φ η η' q ↔
    SquareComm (φ.naturality q) (idNat (S.tensor.map q)) η.hom η'.hom := by
  unfold HigherFusion.CommutesWith SquareComm
  rw [idNat, Iso.trans_hom, Iso.symm_hom, ← Category.assoc, ← Category.assoc, Iso.comp_inv_eq,
    eq_comm]

/-- If trivialisations commute with a 1-morphism `q` and with a composite `q ≫ q'`, then they
commute with `q'` after `q`. -/
theorem whiskerLeft_eq_of_commutesWith_comp {q : p ⟶ p'} {q' : p' ⟶ p''}
    (h : HigherFusion.CommutesWith φ η η' q) (h' : HigherFusion.CommutesWith φ η η'' (q ≫ q')) :
    S.tensor.map q ◁ (S.tensor.map q' ◁ η''.hom ≫ (idNat _).hom) =
      S.tensor.map q ◁ ((φ.naturality q').hom ≫ η'.hom ▷ S.tensor.map q') :=
  Pseudofunctor.StrongTrans.whiskerLeft_eq_of_commutes_comp (θ' := 𝟙 S.tensor)
    ((commutesWith_iff_squareComm q).1 h) ((commutesWith_iff_squareComm (q ≫ q')).1 h')

/-- Trivialisations that commute with a 1-morphism commute with its retracts. -/
theorem commutesWith_of_retract {q q' : p ⟶ p'} (r : Retract q q')
    (h : HigherFusion.CommutesWith φ η η' q') : HigherFusion.CommutesWith φ η η' q :=
  (commutesWith_iff_squareComm q).2 (Pseudofunctor.StrongTrans.commutes_of_retract
    (θ' := 𝟙 S.tensor) r ((commutesWith_iff_squareComm q').1 h))

end Trivialised

/-- Let the trivialisations of the double braiding with the unit commute with a 1-morphism `ε` of
the centre, and also with `ε` and an endomorphism `f` of the unit. Then every point followed by `ε`
commutes with `f`. -/
theorem commutesWith_comp_hom (L : CentreLaws MC) (f : L.unitObj ⟶ L.unitObj)
    {b b' : HalfBraided MC} (ε : b ⟶ b')
    {η : (doubleBraiding L.braided.braiding).app (L.unitObj, b) ≅ 𝟙 _}
    {η' : (doubleBraiding L.braided.braiding).app (L.unitObj, b') ≅ 𝟙 _}
    (h₁ : HigherFusion.CommutesWith (doubleBraiding L.braided.braiding) η η' (𝟙 L.unitObj ×ₘ ε))
    (h₂ : HigherFusion.CommutesWith (doubleBraiding L.braided.braiding) η η' (f ×ₘ ε))
    (q : MC.tensorUnit.unit ⟶ b.obj) :
    CommutesWith (fun p => p = TwoHalfBraiding.Hom.hom f) L.unitObj.braiding.squares
      b'.braiding.squares (q ≫ TwoHalfBraiding.Hom.hom ε) := by
  let ζ : L.unitObj.braiding.app b'.obj ≫ b'.braiding.app L.unitObj.obj ≅
      𝟙 (MC.tensorObj L.unitObj.obj b'.obj) :=
    ⟨η'.hom.1, η'.inv.1, congrArg Subtype.val η'.hom_inv_id, congrArg Subtype.val η'.inv_hom_id⟩
  have h₃ := whiskerLeft_eq_of_commutesWith_comp (q := 𝟙 L.unitObj ×ₘ ε) (q' := f ×ₘ 𝟙 b') h₁
    (h₂.of_iso (Iso.prod (λ_ f).symm (ρ_ ε).symm))
  have h₄ : MC.tensorHom (𝟙 L.unitObj.obj) (TwoHalfBraiding.Hom.hom ε) ◁
      (MC.tensorHom (TwoHalfBraiding.Hom.hom f) (𝟙 b'.obj) ◁ ζ.hom ≫ (idNat _).hom) =
    MC.tensorHom (𝟙 L.unitObj.obj) (TwoHalfBraiding.Hom.hom ε) ◁
      ((pasteNat (crossSquare L.unitObj.braiding.squares (TwoHalfBraiding.Hom.cell f) (𝟙 b'.obj))
        (crossSquare b'.braiding.squares (idCell b'.braiding.app)
          (TwoHalfBraiding.Hom.hom f))).hom ≫ ζ.hom ▷ _) := congrArg Subtype.val h₃
  rw [crossSquare_id, crossSquare_idCell] at h₄
  exact commutesWith_of_squareComm L (isTransparentAt_unit L.braided f) ζ
    (.pasteNat_of_whiskerLeft_eq _ (whiskerLeft_eq_of_iso_comp (leftComp _ q _) h₄))

variable {k : Type w₀} [Field k] [IsAlgClosed k] [CharZero k] [∀ a b : M, Preadditive (a ⟶ b)]
  [∀ a b : M, Linear k (a ⟶ b)]

/-- **The unit meets its transparent summands.** In the centre of a connected fusion 2-category a
summand `ε` of the identity of `b`, along which all endomorphisms of the unit are transparent, is
met by a 1-morphism from the unit. -/
theorem exists_hom_of_transparent (hC : IsFusionTwoCategory k MC)
    (hconn : ∀ c : M, ¬ IsZero (𝟙 c) → ∃ f : MC.tensorUnit.unit ⟶ c, ¬ IsZero f)
    (L : CentreLaws MC) {b : HalfBraided MC} (ε : b ⟶ b) (r : Retract ε (𝟙 b))
    (hε : ¬ IsZero (TwoHalfBraiding.Hom.hom ε))
    (h : ∀ f : L.unitObj ⟶ L.unitObj,
      ∃ η : (doubleBraiding L.braided.braiding).app (L.unitObj, b) ≅ 𝟙 _,
        HigherFusion.CommutesWith (doubleBraiding L.braided.braiding) η η (f ×ₘ ε)) :
    ∃ w : L.unitObj ⟶ b, ¬ IsZero (TwoHalfBraiding.Hom.hom (w ≫ ε)) := by
  have := hC.isLinear.toLocallyLinear
  have := isFusion_endUnit hC
  obtain ⟨θ⟩ := nonempty_unitorsIso MC
  let _ := UnitBraiding.endSwapBraided MC.tensorUnit θ
  choose s _ _ using Reduction.exists_pointRetraction_of_connected
    hC.isFiniteSemisimpleTwoCategory MC.tensorUnit.unit hconn
  let e : b.obj ⟶ b.obj := TwoHalfBraiding.Hom.hom ε
  let q := (s b.obj).point
  have hq : ¬ IsZero (q ≫ e) := fun hz => hε <| isZero_of_retract
    ⟨(λ_ e).inv ≫ (s b.obj).sec ▷ e ≫ (α_ _ _ _).hom,
      (α_ _ _ _).inv ≫ (s b.obj).ret ▷ e ≫ (λ_ e).hom,
      by simp [← comp_whiskerRight_assoc, (s b.obj).sec_ret]⟩
    (isZero_comp_right k (s b.obj).back hz)
  have hq' : CommutesWith (mugerCenter (EndMonoidal MC.tensorUnit.unit)) L.unitObj.braiding.squares
      b.braiding.squares (q ≫ e) := by
    obtain ⟨φ⟩ := nonempty_iso_passUnit (nonempty_app_lApp_iso L.unitObj.braiding)
    obtain ⟨φ'⟩ := nonempty_iso_passUnit (nonempty_app_lApp_iso b.braiding)
    refine (commutesWith_iff φ φ' (q ≫ e)).2 fun g hg => ?_
    obtain ⟨γ, hγ⟩ := (commutesWith_unit_iff θ L.unitObj.braiding g).2 hg
    obtain ⟨f, rfl⟩ := exists_hom_of_unit_cell s L.unitObj.braiding L.unitObj.braiding g γ
      fun t => hγ t trivial
    obtain ⟨η, hη⟩ := h f
    exact (commutesWith_iff φ φ' (q ≫ e)).1 (commutesWith_comp_hom L f ε
      (commutesWith_of_retract ⟨𝟙 _ ×ₘ r.i, 𝟙 _ ×ₘ r.r, Prod.ext (Category.comp_id _) r.retract⟩
        (commutesWith_id η)) hη q) _ rfl
  obtain ⟨a, q₀, hq₀, ⟨t⟩, γ, hγ⟩ := exists_commuting_retract_of_transparent hC θ
    L.unitObj.braiding b.braiding hq hq'
  obtain ⟨w, rfl⟩ := exists_hom_of_unit_cell s L.unitObj.braiding b.braiding q₀ γ
    fun t => hγ t trivial
  obtain ⟨t⟩ := nonempty_retract_comp ⟨r.i.1, r.r.1, congrArg Subtype.val r.retract⟩
    (t.trans (.ofIso (α_ a q e).symm))
  exact ⟨w, fun hz => hq₀ (isZero_of_retract t hz)⟩

end FurtherProofs.EmergentFermions
