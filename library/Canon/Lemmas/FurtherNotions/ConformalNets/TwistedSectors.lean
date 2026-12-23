/-
Sectors twisted below by an automorphism of their lower defect.
-/
import Canon.Lemmas.ConformalNet.Dual.DefectIso
import Canon.Lemmas.ConformalNet.Dual.SectorRelabel
import Canon.Lemmas.ConformalNet.VerticalUnique
import Canon.Lemmas.FieldTheoryResults.ConformalNets.DefectModels
import Canon.Lemmas.FieldTheoryResults.ConformalNets.TwoPointFusion
import Canon.FieldTheoryResults.ConformalNets.Units

/-!
# Twisted sectors

A sector may be read below through an automorphism of its lower defect, which changes the action of
the lower half only. Here every defect is given an automorphism that is not trivial on the upper
half circle, if it has one. When the upper half of a sector acts by all operators by which its lower
half acts, the sector is not isomorphic to the twisted one. This is so for the vacuum sector of a
defect whose algebra on the upper half circle is commutative, like two points over the trivial net.

## Main definitions

* `FurtherNotions.ConformalNets.mover`: an automorphism of a defect.
* `FurtherNotions.ConformalNets.twisted`: a sector read through it below.
* `FurtherNotions.ConformalNets.pair`: two points as a defect over the trivial net.

## Main results

* `FurtherNotions.ConformalNets.not_exists_iso_twisted`: the twisted sector is another one.
-/

open CategoryTheory VonNeumannAlgebra ConformalNet FieldTheoryResults.ConformalNets
open BiInterval (standard isUpper_standard isLower_standard_reverse)

noncomputable section

namespace FurtherNotions.ConformalNets

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar

section Twist

variable {A B : Net} {D E : BicolouredNet A B}

/-- The algebra of the upper half circle is commutative, and some automorphism moves it. -/
structure IsMovable (D : BicolouredNet A B) : Prop where
  /-- The algebra is commutative. -/
  comm : ∀ x y : (D.alg standard).Elements, Commute x y
  /-- Some automorphism is not trivial on it. -/
  exists_ne : ∃ (α : DefectIso D D) (x : _), α.hom standard x ≠ x

/-- Isomorphic defects are movable together. -/
theorem IsMovable.congr (h : IsMovable D) (ρ : DefectIso D E) : IsMovable E := by
  obtain ⟨α, x, hx⟩ := h.exists_ne
  refine ⟨fun x y => ?_, (ρ.symm.trans α).trans ρ, ρ.hom standard x, fun e => hx ?_⟩
  · obtain ⟨x, rfl⟩ := (ρ.bijective standard).2 x
    obtain ⟨y, rfl⟩ := (ρ.bijective standard).2 y
    exact (h.comm x y).map (ρ.hom standard).toStarAlgHom
  · exact (congrArg (α.hom standard) (ρ.symm_hom_apply standard x).symm).trans
      ((ρ.bijective standard).1 e)

/-- Every defect has an automorphism that moves the algebra of the upper half circle if one does. -/
theorem exists_moving_iso (D : BicolouredNet A B) : ∃ α : DefectIso D D,
    (∃ (β : DefectIso D D) (x : _), β.hom standard x ≠ x) → ∃ x, α.hom standard x ≠ x := by
  by_cases h : ∃ (β : DefectIso D D) (x : _), β.hom standard x ≠ x
  · exact ⟨h.choose, fun _ => h.choose_spec⟩
  · exact ⟨DefectIso.refl D, fun h' => (h h').elim⟩

/-- An automorphism of a defect that moves the algebra of the upper half circle if one does. -/
def mover (D : BicolouredNet A B) : DefectIso D D := (exists_moving_iso D).choose

/-- A vertical fusion of two vacuum sectors is a vacuum sector. -/
theorem isVacuum_of_isVerticalFusion {H K L : Sector D D} (h : Sector.IsVerticalFusion H K L)
    (hH : H.IsVacuum) (hK : K.IsVacuum) : L.IsVacuum := by
  obtain ⟨W, hl, hr⟩ := (hH.isVerticalFusion_self K).exists_unitary_relabel h
    (NormalStarAlgHom.id _) (NormalStarAlgHom.id _) Function.bijective_id (NormalStarAlgHom.id _)
    (LinearIsometryEquiv.refl ℂ _) (fun _ _ => rfl) (fun _ _ => rfl) (LinearIsometryEquiv.refl ℂ _)
    (fun _ _ => rfl) fun _ _ => rfl
  obtain ⟨S, U, hU, hU'⟩ := hK
  exact ⟨S, U.trans W, fun x v => (congrArg W (hU x v)).trans (hl x _),
    fun y v => (congrArg W (hU' y v)).trans (hr y _)⟩

end Twist

section Sectors

variable {A B : FiniteNet} {D E : Defect A B}

/-- A sector read below through the automorphism of its lower defect. -/
def twisted (H : DefectSector D E) : DefectSector D E :=
  ⟨H.sector.congrLower (mover E.net), H.separable⟩

/-- **A sector is not isomorphic to its twist** over the identities of the defects, if its lower
defect is movable and acts faithfully by operators by which the upper one acts. -/
theorem not_exists_iso_twisted (hE : IsMovable E.net) {H : DefectSector D E}
    (h : ∀ y, ∃ x, (H.sector.toBimodule.right y).unop = H.sector.toBimodule.left x)
    (hi : ∀ y z, (H.sector.toBimodule.right y).unop = (H.sector.toBimodule.right z).unop → y = z) :
    ¬ ∃ e : (⟨A, B, D, E, H⟩ : SectorObj) ≅ ⟨A, B, D, E, twisted H⟩,
      SectorObj.upperFunctor.map e.hom = 𝟙 _ ∧ SectorObj.lowerFunctor.map e.hom = 𝟙 _ := by
  rintro ⟨e, hu, hl⟩
  obtain ⟨y, hy⟩ := (exists_moving_iso E.net).choose_spec hE.exists_ne
  obtain ⟨x, hx⟩ := h y
  let T : H.sector.space →L[ℂ] H.sector.space := SectorHom.toCLM e.hom
  have h₁ : ∀ v, T (H.sector.toBimodule.left x v) = H.sector.toBimodule.left x (T v) := fun v =>
    (DFunLike.congr_fun (SectorHom.comm_upper e.hom _ isUpper_standard x) v).trans
      (congrArg (fun z => H.sector.upper _ isUpper_standard z (T v))
        (congrArg (fun d : DefectHom _ _ => d.iso.hom standard x) hu))
  have h₂ : ∀ v, T ((H.sector.toBimodule.right y).unop v) =
      (H.sector.toBimodule.right ((mover E.net).hom standard y)).unop (T v) := fun v =>
    ((DFunLike.congr_fun (SectorHom.comm_lower e.hom _ isLower_standard_reverse
      (E.net.map standard.flip y)) v).trans
        (congrArg (fun z => (twisted H).sector.lower _ isLower_standard_reverse z (T v))
          (congrArg (fun d : DefectHom _ _ => d.iso.hom standard.reverse
            (E.net.map standard.flip y)) hl))).trans
      (DFunLike.congr_fun (Sector.congrLower_toBimodule_right (mover E.net) H.sector y) (T v))
  refine hy (hi _ _ (ContinuousLinearMap.ext fun v => ?_))
  obtain ⟨w, rfl⟩ : ∃ w, T w = v :=
    ⟨SectorHom.toCLM e.inv v, congrArg (fun f : SectorHom _ _ => f.toCLM v) e.inv_hom_id⟩
  exact (h₂ w).symm.trans
    ((congrArg (fun S : H.sector.space →L[ℂ] H.sector.space => T (S w)) hx).trans
      ((h₁ w).trans (congrArg (fun S : H.sector.space →L[ℂ] H.sector.space => S (T w)) hx.symm)))

/-- **A vacuum sector of a movable defect is not isomorphic to its twist.** -/
theorem not_exists_iso_twisted_of_isVacuum (hD : IsMovable D.net) {V : DefectSector D D}
    (hV : V.sector.IsVacuum) : ¬ ∃ e : (⟨A, B, D, D, V⟩ : SectorObj) ≅ ⟨A, B, D, D, twisted V⟩,
      SectorObj.upperFunctor.map e.hom = 𝟙 _ ∧ SectorObj.lowerFunctor.map e.hom = 𝟙 _ :=
  not_exists_iso_twisted hD (fun y => ⟨y, hV.right_eq_left (hD.comm y)⟩) fun y z h =>
    hV.left_injective ((hV.right_eq_left (hD.comm y)).symm.trans
      (h.trans (hV.right_eq_left (hD.comm z))))

/-- **A left identity sector of a constant movable defect is not isomorphic to its twist.** -/
theorem not_exists_iso_twisted_of_isLeftIdentity (hE : IsMovable E.net)
    (hs : ∀ f : BiInterval.Emb standard.rightPart standard, Function.Surjective (E.net.map f))
    {φ} {L : DefectSector D E} (hL : L.sector.IsLeftIdentity φ) :
    ¬ ∃ e : (⟨A, B, D, E, L⟩ : SectorObj) ≅ ⟨A, B, D, E, twisted L⟩,
      SectorObj.upperFunctor.map e.hom = 𝟙 _ ∧ SectorObj.lowerFunctor.map e.hom = 𝟙 _ := by
  obtain ⟨-, -, V, U, -, r, hV, -, -, -, h₁, h₂⟩ := hL
  have key : ∀ y v, (L.sector.toBimodule.right y).unop (U v) = U (V.toBimodule.left y v) :=
    fun y v => (h₂ (E.net.map standard.flip y) v).symm.trans
      (congrArg (fun T : V.space →L[ℂ] V.space => U (T v)) (hV.right_eq_left (hE.comm y)))
  refine not_exists_iso_twisted hE (fun y => ?_) fun y z h => hV.left_injective
    (ContinuousLinearMap.ext fun v => U.injective ?_)
  · obtain ⟨x, rfl⟩ := hs r y
    refine ⟨φ.right _ x, ContinuousLinearMap.ext fun w => ?_⟩
    obtain ⟨v, rfl⟩ := U.surjective w
    exact (key _ v).trans (h₁ x v)
  · exact (key y v).symm.trans ((congrArg (fun T : L.sector.space →L[ℂ] L.sector.space => T (U v))
      h).trans (key z v))

end Sectors

/-! ### An example -/

/-- Two points as a defect over the trivial net: the diagonal operators on `ℂ²`. -/
def pair : Defect FiniteNet.trivial FiniteNet.trivial where
  net := LineTensor.twoPoint
  isDefect := isDefect_of_surjective_map (fun _ y => ⟨y, rfl⟩) fun _ =>
    inferInstanceAs (TopologicalSpace.SeparableSpace Plane.Space)
  separable _ := inferInstanceAs (TopologicalSpace.SeparableSpace Plane.Space)

/-- The exchange of the points moves them. -/
theorem isMovable_pair : IsMovable pair.net where
  comm := Plane.diag_mul_comm
  exists_ne := by
    have h : ∀ x : scalarAlgebra.Elements, TwistedTwoPoint.exchange
        (Exchange.unitMap Exchange.alg x) = Exchange.unitMap Exchange.alg x := fun x =>
      (map_smul (Plane.diagPower true) (Exchange.value x) 1).trans
        (congrArg (Exchange.value x • ·) (Plane.diagPower_one true))
    exact ⟨⟨fun _ => TwistedTwoPoint.exchange,
      fun _ => Function.Involutive.bijective TwistedTwoPoint.exchange_exchange, fun _ _ => rfl,
      fun _ => h, fun _ => h⟩, ⟨Plane.first, Plane.first_mem_diag⟩, fun h =>
        Plane.swap_first_ne (congrArg Subtype.val h)⟩

end FurtherNotions.ConformalNets

end
