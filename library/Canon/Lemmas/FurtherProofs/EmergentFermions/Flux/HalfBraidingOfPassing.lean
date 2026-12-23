/-
Half-braidings from the passage of endomorphisms of the unit.
-/
import Canon.Lemmas.CategoryTheory.Bicategory.PointFamily.SquareExtension
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.PointwiseSplit.ActionFaces
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.PointwiseSplit.Equivalence
import Canon.Lemmas.FurtherProofs.EmergentFermions.Flux.TwistedSquares
import Canon.Lemmas.FurtherProofs.EmergentFermions.HalfBraiding.FromUnit
import Canon.Lemmas.FurtherProofs.EmergentFermions.HalfBraiding.UnitFactors

/-!
# Half-braidings from the passage of endomorphisms of the unit

Over a 2-category all of whose objects are retracts of the unit, the way in which endomorphisms of
the unit pass an object `a` at its points gives a half-braiding of `a`. If every point of `a`
commutes with an endomorphism `p` of the unit for this half-braiding, then `p` passes `a` by one
automorphism of `p`.

## Main results

* `FurtherProofs.EmergentFermions.exists_twoHalfBraiding_of_pointPassing`
-/

universe w v u

open CategoryTheory Bicategory HigherFusion TensorCat FarTopology.Fusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

variable {M : Type u} [Bicategory.{w, v} M] {MC : MonoidalBicategory M}

section Squares

variable (θ : MC.tensorUnit.lApp MC.tensorUnit.unit ≅ MC.tensorUnit.rApp MC.tensorUnit.unit) {a : M}
  (p q : MC.tensorUnit.unit ⟶ MC.tensorUnit.unit) (g : MC.tensorUnit.unit ⟶ a)

/-- An endomorphism of the unit on the right factor, followed by a point there, comes out on the
left factor. -/
def passSquare : MC.tensorHom (𝟙 MC.tensorUnit.unit) p ≫ MC.tensorHom (𝟙 MC.tensorUnit.unit) g ≅
    MC.tensorHom (𝟙 MC.tensorUnit.unit) g ≫ MC.tensorHom p (𝟙 a) :=
  whiskerRightIso (factorIso θ p).symm _ ≪≫ MC.tensorInterchange p g

/-- The square is the interchange with the endomorphism read on the right factor. -/
private theorem passSquare_legsComm : LegsComm (passSquare θ p g) (MC.tensorInterchange p g)
    (factorIso θ p).inv (𝟙 _) := by
  simp [LegsComm, passSquare]

/-- The squares are natural in the point. -/
private theorem passSquare_squareComm {g g' : MC.tensorUnit.unit ⟶ a} (ζ : g ⟶ g') :
    SquareComm (passSquare θ p g) (passSquare θ p g') (leftMap₂ _ ζ) (leftMap₂ _ ζ) :=
  .of_legs (Iso.refl _) (passSquare_legsComm θ p g) (passSquare_legsComm θ p g')
    (tensorInterchange_squareComm' p ζ)

/-- The squares at the composite of an endomorphism of the unit with a point. -/
private theorem passSquare_comp_point : SquareComm
    (pasteNat ((tensorLeftBy MC.toTensorAssociator MC.tensorUnit.unit).mapSquare
      (MC.tensorUnit.endSwap θ p q)) (passSquare θ p g)) (passSquare θ p (q ≫ g))
      (leftComp _ q g).inv (leftComp _ q g).inv :=
  .of_legs (Iso.refl _) ((legsComm_factorIso θ p q).pasteNat (passSquare_legsComm θ p g))
    (passSquare_legsComm θ p (q ≫ g)) (leftComp_inv_interchange p q g)

/-- The squares are natural in the endomorphism of the unit. -/
private theorem passSquare_natural {p q : MC.tensorUnit.unit ⟶ MC.tensorUnit.unit} (η : p ⟶ q) :
    LegsComm (passSquare θ p g) (passSquare θ q g) (leftMap₂ _ η) (rightMap₂ η a) := by
  have h : LegsComm (MC.tensorInterchange p g) (MC.tensorInterchange q g) (rightMap₂ η _)
      (rightMap₂ η a) := by
    rw [← tensorEndRight_naturality, ← tensorEndRight_naturality]
    exact (tensorEndRight g).naturality_naturality η
  have h' := ((passSquare_legsComm θ p g).comp h).comp
    ((passSquare_legsComm θ q g).inv (factorIso θ q).symm (Iso.refl _))
  rw [Category.assoc] at h'
  simpa [factorIso_natural] using h'

/-- The squares are multiplicative in the endomorphism of the unit. -/
private theorem passSquare_comp : LegsComm (sqVPaste (passSquare θ p g) (passSquare θ q g))
    (passSquare θ (p ≫ q) g) (leftComp _ p q).inv (rightComp p q a).inv := by
  have h : LegsComm (sqVPaste (MC.tensorInterchange p g) (MC.tensorInterchange q g))
      (MC.tensorInterchange (p ≫ q) g) (rightComp p q _).inv (rightComp p q a).inv := by
    rw [← tensorEndRight_naturality, ← tensorEndRight_naturality, ← tensorEndRight_naturality]
    exact (tensorEndRight g).naturality_sqVPaste p q
  have h' := (((passSquare_legsComm θ p g).sqVPaste (passSquare_legsComm θ q g)).comp h).comp
    ((passSquare_legsComm θ (p ≫ q) g).inv (factorIso θ (p ≫ q)).symm (Iso.refl _))
  rw [Category.assoc] at h'
  simpa [factorIso_comp] using h'

end Squares

section Twisted

variable {θ : MC.tensorUnit.lApp MC.tensorUnit.unit ≅ MC.tensorUnit.rApp MC.tensorUnit.unit} {a : M}
  (σ : PointPassing θ a)

/-- The squares at the points of `a`, twisted by the way in which endomorphisms of the unit pass
`a`. -/
def twistedPass (p : MC.tensorUnit.unit ⟶ MC.tensorUnit.unit) (g : MC.tensorUnit.unit ⟶ a) :
    MC.tensorHom (𝟙 MC.tensorUnit.unit) p ≫ MC.tensorHom (𝟙 MC.tensorUnit.unit) g ≅
      MC.tensorHom (𝟙 MC.tensorUnit.unit) g ≫ MC.tensorHom p (𝟙 a) :=
  twist σ (K := tensorLeftBy MC.toTensorAssociator MC.tensorUnit.unit) (passSquare θ p g)

/-- The twisted squares at the composite of an endomorphism of the unit with a point. -/
private theorem twistedPass_comp_point (p q : MC.tensorUnit.unit ⟶ MC.tensorUnit.unit)
    (g : MC.tensorUnit.unit ⟶ a) : SquareComm
    (pasteNat ((tensorLeftBy MC.toTensorAssociator MC.tensorUnit.unit).mapSquare
      (MC.tensorUnit.endSwap θ q p)).symm (twistedPass σ p g)) (twistedPass σ p (q ≫ g))
      (leftComp _ q g).inv (leftComp _ q g).inv :=
  twist_comp_point σ (K := tensorLeftBy MC.toTensorAssociator MC.tensorUnit.unit)
    (passSquare_comp_point θ p q g)

/-- The twisted squares are multiplicative in the endomorphism of the unit. -/
private theorem twistedPass_comp (p q : MC.tensorUnit.unit ⟶ MC.tensorUnit.unit)
    (g : MC.tensorUnit.unit ⟶ a) :
    LegsComm (sqVPaste (twistedPass σ p g) (twistedPass σ q g)) (twistedPass σ (p ≫ q) g)
      (leftComp _ p q).inv (rightComp p q a).inv :=
  have h := passSquare_comp_point θ q p g
  twist_comp σ (K := tensorLeftBy MC.toTensorAssociator MC.tensorUnit.unit)
    (passSquare_comp θ p q g) (h.comp ((passSquare_squareComm θ q (σ.pass p g).hom).comp
      (h.inv (leftComp _ p g).symm (leftComp _ p g).symm)))

/-- The twisted squares, with the point on the left factor passing the unit. -/
def passingSquare (p : MC.tensorUnit.unit ⟶ MC.tensorUnit.unit) (g : MC.tensorUnit.unit ⟶ a) :
    MC.tensorHom (𝟙 MC.tensorUnit.unit) p ≫ MC.tensorHom g (𝟙 MC.tensorUnit.unit) ≫ passApp MC a ≅
      (MC.tensorHom g (𝟙 MC.tensorUnit.unit) ≫ passApp MC a) ≫ MC.tensorHom p (𝟙 a) :=
  conjSquare (twistedPass σ p g) (pointFactorIso θ g).symm (pointFactorIso θ g).symm

/-- The comparison of points commutes with the twisted squares. -/
private theorem twistedPass_squareComm (p : MC.tensorUnit.unit ⟶ MC.tensorUnit.unit)
    (g : MC.tensorUnit.unit ⟶ a) : SquareComm (twistedPass σ p g) (passingSquare σ p g)
      (pointFactorIso θ g).inv (pointFactorIso θ g).inv :=
  conjSquare_squareComm (twistedPass σ p g) (pointFactorIso θ g).symm (pointFactorIso θ g).symm

/-- An endomorphism of the unit has a square over the passage of `a` through the unit constraints
from which its twisted squares are pasted. -/
private theorem exists_passing_square (r : PointRetraction MC.tensorUnit.unit a)
    (p : MC.tensorUnit.unit ⟶ MC.tensorUnit.unit) :
    ∃ N : MC.tensorHom (𝟙 a) p ≫ passApp MC a ≅ passApp MC a ≫ MC.tensorHom p (𝟙 a),
      ∀ g : MC.tensorUnit.unit ⟶ a, pasteNat (MC.tensorInterchange g p).symm N =
        passingSquare σ p g := by
  have h (g : MC.tensorUnit.unit ⟶ a) : SquareComm (passingSquare σ p g) (twistedPass σ p g)
      (pointFactorIso θ g).hom (pointFactorIso θ g).hom :=
    (twistedPass_squareComm σ p g).inv (pointFactorIso θ g).symm (pointFactorIso θ g).symm
  refine exists_pasteNat_eq_of_points
    (F := tensorRightBy MC.toTensorAssociator MC.tensorUnit.unit) r
    (s := fun c => (MC.tensorInterchange c p).symm) _ _ (fun ζ => tensorInterchange_squareComm p ζ)
    (fun {g g'} ζ => ?_) (fun c g => (rightComp_interchange p c g).inv _ _) (fun c g => ?_)
  · have e : (pointFactorIso θ g).hom ≫ leftMap₂ _ ζ ≫ (pointFactorIso θ g').inv =
        rightMap₂ ζ _ ▷ passApp MC a := by
      rw [← reassoc_of% (pointFactorIso_natural θ ζ), Iso.hom_inv_id, Category.comp_id]
    exact (congrArg₂ (SquareComm _ _) e e).mp ((h g).comp ((twist_squareComm σ
      (K := tensorLeftBy MC.toTensorAssociator MC.tensorUnit.unit) ζ
      (passSquare_squareComm θ p ζ)).comp (twistedPass_squareComm σ p g')))
  · have e : MC.tensorHom c (𝟙 _) ◁ (pointFactorIso θ g).hom ≫
        (factorIso θ c).hom ▷ MC.tensorHom (𝟙 _) g ≫ (leftComp _ c g).inv ≫
          (pointFactorIso θ (c ≫ g)).inv =
        (α_ _ _ _).inv ≫ (rightComp c g _).inv ▷ passApp MC a := by
      rw [(Iso.eq_comp_inv _).2 (pointFactorIso_comp θ c g)]
      simp
    exact (congrArg₂ (SquareComm _ _) e e).mp (((h g).whiskerLeft _).comp
      (((SquareComm.of_legsComm ((legsComm_factorIso θ c p).inv (factorIso θ c).symm
        (factorIso θ c).symm)).whiskerRight _).comp
          ((twistedPass_comp_point σ p c g).comp (twistedPass_squareComm σ p (c ≫ g)))))

/-- The squares over the passage of `a` are natural and multiplicative. -/
private theorem exists_passing_squares (r : PointRetraction MC.tensorUnit.unit a) :
    ∃ N : ∀ p : MC.tensorUnit.unit ⟶ MC.tensorUnit.unit,
        MC.tensorHom (𝟙 a) p ≫ passApp MC a ≅ passApp MC a ≫ MC.tensorHom p (𝟙 a),
      (∀ {p q : MC.tensorUnit.unit ⟶ MC.tensorUnit.unit} (η : p ⟶ q),
        LegsComm (N p) (N q) (leftMap₂ a η) (rightMap₂ η a)) ∧
      (∀ p q : MC.tensorUnit.unit ⟶ MC.tensorUnit.unit,
        LegsComm (sqVPaste (N p) (N q)) (N (p ≫ q)) (leftComp a p q).inv (rightComp p q a).inv) ∧
      ∀ (p : MC.tensorUnit.unit ⟶ MC.tensorUnit.unit) (g : MC.tensorUnit.unit ⟶ a),
        pasteNat (MC.tensorInterchange g p).symm (N p) = passingSquare σ p g := by
  choose N hN using exists_passing_square σ r
  have hr {T : M} {x y : MC.tensorObj a MC.tensorUnit.unit ⟶ T} {η η' : x ⟶ y}
      (h : MC.tensorHom r.point (𝟙 MC.tensorUnit.unit) ◁ η = MC.tensorHom r.point (𝟙 _) ◁ η') :
      η = η' :=
    PointTrans.hom_ext_point (F := tensorRightBy MC.toTensorAssociator MC.tensorUnit.unit) r h
  refine ⟨N, fun {p q} η => ?_, fun p q => ?_, hN⟩
  · have h : LegsComm (MC.tensorInterchange r.point p).symm (MC.tensorInterchange r.point q).symm
        (leftMap₂ _ η) (leftMap₂ a η) := by
      rw [← tensorEndLeft_naturality, ← tensorEndLeft_naturality]
      exact (tensorEndLeft r.point).naturality_naturality η
    refine LegsComm.cancel_left_pasteNat hr h ?_
    rw [hN, hN]
    exact (twist_legsComm σ (K := tensorLeftBy MC.toTensorAssociator MC.tensorUnit.unit)
      (passSquare_natural θ r.point η)).congr_ends (pointFactorIso θ r.point).symm
      (pointFactorIso θ r.point).symm (twistedPass_squareComm σ p r.point)
      (twistedPass_squareComm σ q r.point)
  · have h : LegsComm (sqVPaste (MC.tensorInterchange r.point p).symm
        (MC.tensorInterchange r.point q).symm) (MC.tensorInterchange r.point (p ≫ q)).symm
        (leftComp _ p q).inv (leftComp a p q).inv := by
      rw [← tensorEndLeft_naturality, ← tensorEndLeft_naturality, ← tensorEndLeft_naturality]
      exact (tensorEndLeft r.point).naturality_sqVPaste p q
    refine LegsComm.cancel_left_pasteNat hr h ?_
    rw [pasteNat_sqVPaste, hN, hN, hN]
    exact (twistedPass_comp σ p q r.point).congr_ends (pointFactorIso θ r.point).symm
      (pointFactorIso θ r.point).symm ((twistedPass_squareComm σ p r.point).sqVPaste
        (twistedPass_squareComm σ q r.point)) (twistedPass_squareComm σ (p ≫ q) r.point)

end Twisted

/-- **The way in which endomorphisms of the unit pass an object gives a half-braiding of it.** An
endomorphism of the unit with which all points of the object commute passes it by an automorphism of
its own. -/
theorem exists_twoHalfBraiding_of_pointPassing
    (r : ∀ x : M, PointRetraction MC.tensorUnit.unit x)
    (hid : ∀ a b : M, IsIdempotentComplete (a ⟶ b))
    {θ : MC.tensorUnit.lApp MC.tensorUnit.unit ≅ MC.tensorUnit.rApp MC.tensorUnit.unit} {a : M}
    (σ : PointPassing θ a) :
    ∃ h : TwoHalfBraiding MC a, ∀ (u : TwoHalfBraiding MC MC.tensorUnit.unit)
      (p : MC.tensorUnit.unit ⟶ MC.tensorUnit.unit),
      (∀ g : MC.tensorUnit.unit ⟶ a, CommutesWith (fun q => q = p) u.squares h.squares g) →
      ∃ τ : p ≅ p, ∀ g, (σ.pass p g).hom = τ.hom ▷ g := by
  obtain ⟨N, h₂, h₁, hN⟩ := exists_passing_squares σ (r a)
  obtain ⟨h, e, he⟩ : ∃ (h : TwoHalfBraiding MC a) (e : h.app MC.tensorUnit.unit ≅ passApp MC a),
      ∀ p : MC.tensorUnit.unit ⟶ MC.tensorUnit.unit, SquareComm (h.squares p) (N p) e.hom e.hom :=
    exists_twoHalfBraiding_of_pointTrans r hid (PointTrans.ofSquares
      (F := tensorLeftBy MC.toTensorAssociator a) (F' := tensorRightBy MC.toTensorAssociator a)
      (passApp MC a) N h₂ h₁) ⟨α_ _ _ _ ≪≫ whiskerLeftIso _ (MC.lInvHomId a) ≪≫ ρ_ _⟩
  refine ⟨h, fun u p hp => ?_⟩
  obtain ⟨ε⟩ := nonempty_app_lApp_iso u
  let ψ : u.app MC.tensorUnit.unit ≅ 𝟙 _ := (passUnitIso ε).symm ≪≫ passUnitSelf θ
  let ξ := endOverId ψ (u.squares p) ≪≫ factorIso θ p
  let K := tensorLeftBy MC.toTensorAssociator MC.tensorUnit.unit
  have hξ (g : MC.tensorUnit.unit ⟶ a) :
      (K.mapSquare (σ.pass p g)).hom = ξ.hom ▷ MC.tensorHom (𝟙 _) g := by
    let γ : MC.tensorHom g (𝟙 _) ≫ h.app MC.tensorUnit.unit ≅
        u.app MC.tensorUnit.unit ≫ MC.tensorHom (𝟙 _) g :=
      whiskerLeftIso _ e ≪≫ pointFactorIso θ g ≪≫ (λ_ _).symm ≪≫ whiskerRightIso ψ.symm _
    have h₃ : SquareComm _ _ γ.hom γ.hom := (hp g).natural ⟨ε⟩ γ p rfl
    have h₄ := ((he p).inv e e).whiskerLeft (MC.tensorInterchange g p).symm
    rw [hN] at h₄
    have e' : (pointFactorIso θ g).inv ≫ MC.tensorHom g (𝟙 _) ◁ e.inv ≫ γ.hom =
        (λ_ _).inv ≫ ψ.inv ▷ MC.tensorHom (𝟙 _) g := by
      simp [γ]
    have h₅ := eq_endOverId_of_squareComm ψ (u.squares p) (MC.tensorInterchange p g)
      ((congrArg₂ (SquareComm _ _) e' e').mp ((twistedPass_squareComm σ p g).comp (h₄.comp h₃)))
    have h₆ : (endOverId ψ (u.squares p)).hom ▷ MC.tensorHom (𝟙 _) g ≫
        (MC.tensorInterchange p g).hom = ξ.hom ▷ MC.tensorHom (𝟙 _) g ≫ (passSquare θ p g).hom := by
      simp [ξ, passSquare]
    exact (cancel_mono (passSquare θ p g).hom).1 (h₅.trans h₆)
  obtain ⟨x, hx⟩ := (bijective_leftMap₂_unit (C := MC) p p).2 ξ.hom
  obtain ⟨y, hy⟩ := (bijective_leftMap₂_unit (C := MC) p p).2 ξ.inv
  refine ⟨⟨x, y, ?_, ?_⟩, fun g => ?_⟩
  · refine (bijective_leftMap₂_unit (C := MC) p p).1 ((K.map₂_comp x y).trans ?_)
    exact (congrArg₂ (· ≫ ·) hx hy).trans (ξ.hom_inv_id.trans (K.map₂_id p).symm)
  · refine (bijective_leftMap₂_unit (C := MC) p p).1 ((K.map₂_comp y x).trans ?_)
    exact (congrArg₂ (· ≫ ·) hy hx).trans (ξ.inv_hom_id.trans (K.map₂_id p).symm)
  · refine (bijective_leftMap₂_unit (C := MC) (p ≫ g) (p ≫ g)).1 ?_
    refine (cancel_mono (K.mapComp p g).hom).1 ((cancel_epi (K.mapComp p g).inv).1 ?_)
    have h₃ : (K.mapComp p g).inv ≫ K.map₂ (x ▷ g) ≫ (K.mapComp p g).hom = K.map₂ x ▷ K.map g := by
      simp
    exact (hξ g).trans ((congrArg (· ▷ MC.tensorHom (𝟙 _) g) hx).symm.trans h₃.symm)

end FurtherProofs.EmergentFermions

end
