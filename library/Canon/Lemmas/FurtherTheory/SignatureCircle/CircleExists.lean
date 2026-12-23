/-
The circle pseudomonoid exists where closed 3-manifolds bound and signatures determine.
-/
import Canon.Lemmas.BordismPresentation.Model.Pentagon
import Canon.Lemmas.BordismPresentation.Model.SecondHexagonInput
import Canon.Lemmas.BordismPresentation.Model.Triangle
import Canon.Lemmas.BordismPresentation.Signature.Forget.CircleInput
import Canon.Lemmas.BordismPresentation.Signature.Forget.Paragraph
import Canon.Lemmas.BordismPresentation.Signature.HomExists
import Canon.Lemmas.BordismPresentation.Signature.Model.CellPredicate
import Canon.Lemmas.BordismPresentation.Signature.Model.CircleCells
import Canon.Lemmas.FurtherTheory.SignatureCircle.CellsExist
import Canon.Lemmas.FurtherTheory.SignatureCircle.ForcedWeights
import Canon.Lemmas.FurtherTheory.SignatureCircle.SignatureDetermines
import Canon.Lemmas.FurtherNotions.CirclePseudomonoid.BordismCells

/-!
# The circle pseudomonoid exists

Suppose that every closed oriented 3-manifold bounds and that the signature determines closed
oriented 4-manifolds up to bordism, as Rokhlin proved.  Then there is exactly one 2-cell of
signature weight zero over every class of bordisms, and the laws of a balanced pseudomonoid, which
hold for the classes of the cells of the circle, hold for the 2-cells of weight zero over them.

## Main results

* `FurtherTheory.SignatureCircle.exists_isCirclePseudomonoid`.
-/

open CategoryTheory Bicategory Bordism BordismB BordismB.CSig
open Bordism.ComponentwiseSignatureBordismBicategory.IsCirclePseudomonoid
open BordismPresentation BordismPresentation.Signature BordismPresentation.Model
open RibbonGen₁ RibbonGen₂
open scoped CategoryTheory.Prod Manifold ContDiff

noncomputable section

namespace FurtherTheory.SignatureCircle

variable {B : ComponentwiseSignatureBordismBicategory}

/-- The 2-cell has signature weight zero and is good at its target. -/
def IsGoodZero {a b : B.toSymMonBicat.carrier} {f g : a ⟶ b} (η : f ⟶ g) : Prop :=
  (B.hom₂ η).HasZeroSignature ∧ IsTargetGoodCell (B := B) η

/-- Where signatures determine, two 2-cells of weight zero are inverse as soon as their classes
are. -/
theorem comp_eq_id (h₄ : Function.Injective signatureHom) {a b : B.toSymMonBicat.carrier}
    {f g : a ⟶ b} {η : f ⟶ g} {θ : g ⟶ f} (hη : IsGoodZero (B := B) η)
    (hθ : (B.hom₂ θ).HasZeroSignature)
    (h : (B.hom₂ (η ≫ θ)).bordismClass = (B.hom₂ (𝟙 f)).bordismClass) : η ≫ θ = 𝟙 f :=
  B.hom₂.injective (WeightsDetermine.eq_of_hasZeroSignature (weightsDetermine h₄ _ _)
    (hasZeroSignature_comp_of_isTargetGood hη.1 hθ hη.2) (B.bicategoryCells.hom₂_id f) h)

section

variable (h₃ : ∀ M : ClosedOrientedManifold 3, BordismGroup.mk M = 0)
include h₃

/-- There is a 2-cell of weight zero over every class of bordisms. -/
theorem exists_cell_of_class {a b : B.toSymMonBicat.carrier} (f g : a ⟶ b)
    (C : TwoBordism.Class (B.hom f).bordism (B.hom g).bordism) :
    ∃ η : f ⟶ g, (B.hom₂ η).bordismClass = C ∧ (B.hom₂ η).HasZeroSignature := by
  obtain ⟨c, hc, hz⟩ := exists_hasZeroSignature h₃ (B.hom f) (B.hom g) C
  exact ⟨B.hom₂.symm c, by rw [Equiv.apply_symm_apply, hc], by rwa [Equiv.apply_symm_apply]⟩

/-- There is a 2-cell forwarded to a given 2-cell of the bordism bicategory. -/
theorem exists_cell_forwards {a b : B.toSymMonBicat.carrier}
    {X Y : (BordismBicat 1).carrier} {hx : (B.obj a).manifold = X} {hy : (B.obj b).manifold = Y}
    {f g : a ⟶ b} {f' g' : X ⟶ Y} (i : B.cells.bord hx hy f ≅ f')
    (j : B.cells.bord hx hy g ≅ g') (η' : f' ⟶ g') :
    ∃ η : f ⟶ g, B.cells.Forwards hx hy i j η η' := by
  suffices h : ∀ c : B.cells.bord hx hy f ⟶ B.cells.bord hx hy g,
      ∃ η : f ⟶ g, B.cells.forget hx hy η = c by
    obtain ⟨η, hη⟩ := h (i.hom ≫ η' ≫ j.inv)
    exact ⟨η, by rw [MonoidalCells.Forwards, hη]; simp⟩
  subst hx hy
  exact fun c => (exists_cell_of_class h₃ f g c).imp fun _ h => h.1

variable (h₄ : Function.Injective signatureHom)
include h₄

/-- A 2-cell of weight zero over the class of a mapping cylinder, between ends with the extension
property, is invertible, and its inverse has weight zero. -/
theorem exists_iso_of_isMappingCylinder {a b : B.toSymMonBicat.carrier} {f g : a ⟶ b}
    {η : f ⟶ g} (hz : (B.hom₂ η).HasZeroSignature)
    {ψ : (B.hom f).bordism.carrier → (B.hom g).bordism.carrier}
    (hψ : (B.hom₂ η).bordismClass.IsMappingCylinder ψ)
    [TietzeExtension.{0, 0} (B.hom f).bounding.carrier]
    [TietzeExtension.{0, 0} (B.hom g).bounding.carrier] :
    ∃ e : f ≅ g, e.hom = η ∧ HoldsBothWays (IsGoodZero (B := B)) e := by
  obtain ⟨P, -, hP⟩ := hψ.exists_eq_ofDiffeo
  obtain ⟨θ, hθ, hθz⟩ := exists_cell_of_class h₃ g f (TwoBordism.Class.ofDiffeo P.symm)
  have key : ∀ {u v : a ⟶ b} (x : u ⟶ v) (y : v ⟶ u) (Q : CollarDiffeo (B.hom u).bordism
      (B.hom v).bordism), (B.hom₂ x).bordismClass = TwoBordism.Class.ofDiffeo Q →
      (B.hom₂ y).bordismClass = TwoBordism.Class.ofDiffeo Q.symm →
      (B.hom₂ (x ≫ y)).bordismClass = (B.hom₂ (𝟙 u)).bordismClass := by
    intro u v x y Q hx hy
    refine ((B.cells.isVComp x y).eq_vcomp).trans ?_
    rw [hx, hy, TwoBordism.Class.vcomp_ofDiffeo_symm]
    exact (B.cells.hom₂_id u).symm
  have hP' : (B.hom₂ η).bordismClass = TwoBordism.Class.ofDiffeo P.symm.symm := by
    rw [hP]
    exact congrArg TwoBordism.Class.ofDiffeo (Subtype.ext (Diffeomorph.ext fun _ => rfl))
  have gη : IsGoodZero (B := B) η := ⟨hz, isTargetGoodCell_of_tietzeExtension η⟩
  have gθ : IsGoodZero (B := B) θ := ⟨hθz, isTargetGoodCell_of_tietzeExtension θ⟩
  exact ⟨⟨η, θ, comp_eq_id h₄ gη hθz (key η θ P hP hθ),
    comp_eq_id h₄ gθ hz (key θ η P.symm hθ hP')⟩, rfl, gη, gθ⟩

/-- The inverse of a good invertible 2-cell of weight zero has weight zero. -/
theorem holdsBothWays_isGoodZero {a b : B.toSymMonBicat.carrier} {f g : a ⟶ b} {e : f ≅ g}
    (hz : (B.hom₂ e.hom).HasZeroSignature)
    (hg : IsGoodCell (B := B) e.hom ∧ IsGoodCell (B := B) e.inv) :
    HoldsBothWays (IsGoodZero (B := B)) e := by
  obtain ⟨θ, hθ, zθ⟩ := exists_cell_of_class h₃ g f (B.hom₂ e.inv).bordismClass
  have ge : IsGoodZero (B := B) e.hom := ⟨hz, ((isGoodCell_iff _).1 hg.1).1⟩
  have h : e.hom ≫ θ = 𝟙 f := comp_eq_id h₄ ge zθ <| by
    refine ((B.cells.isVComp e.hom θ).eq_vcomp).trans ?_
    rw [hθ, ← (B.cells.isVComp e.hom e.inv).eq_vcomp, e.hom_inv_id]
  obtain rfl : θ = e.inv := by rw [← cancel_epi e.hom, h, e.hom_inv_id]
  exact ⟨ge, zθ, ((isGoodCell_iff _).1 hg.2).1⟩

/-- The 2-cells of weight zero good at their targets are closed under the operations. -/
theorem isCellClosed_isGoodZero :
    IsCellClosed B.toSymMonBicat (fun _ => True) (IsGoodZero (B := B)) := by
  have hid : ∀ {a b : B.toSymMonBicat.carrier} (f : a ⟶ b), IsGoodZero (B := B) (𝟙 f) :=
    fun f => ⟨B.bicategoryCells.hom₂_id f, ((isGoodCell_iff _).1 (isGoodCell_id f)).1⟩
  have hcomp : ∀ {a b c : B.toSymMonBicat.carrier} {f f' : a ⟶ b} {g g' : b ⟶ c} {η : f ⟶ f'}
      {θ : g ⟶ g'}, IsGoodZero (B := B) η → IsGoodZero (B := B) θ →
        (B.hom₂ ((η ▷ g) ≫ (f' ◁ θ))).HasZeroSignature := by
    intro a b c f f' g g' η θ hη hθ
    obtain ⟨x, y, z, hx, hy, hz, j, j', i, i', -, hg, -⟩ := B.bicategoryCells.isHComp η θ
    refine ⟨z, hz, fun U hU => ?_⟩
    simpa using isSignature_add_of_isTargetGood_horizontal (hη.2 x hx) (hθ.2 y hy) hg
      ⟨(U : Set _), U.2⟩ hU
      ((TwoClass.hasZeroSignature_mk_iff x).1 (hx.symm ▸ hη.1) _ (hU.preimage hg.1.1))
      ((TwoClass.hasZeroSignature_mk_iff y).1 (hy.symm ▸ hθ.1) _ (hU.preimage hg.1.2))
  have wR : ∀ {a b c : B.toSymMonBicat.carrier} {f g : a ⟶ b} {η : f ⟶ g} (h : b ⟶ c),
      IsGoodZero (B := B) η → IsGoodZero (B := B) (η ▷ h) := fun {_ _ _ _ _ _} h hη =>
    ⟨by simpa using hcomp hη (hid h), hη.2.whiskerRight h⟩
  have comp : ∀ {a b : B.toSymMonBicat.carrier} {f g h : a ⟶ b} {η : f ⟶ g} {θ : g ⟶ h},
      IsGoodZero (B := B) η → IsGoodZero (B := B) θ → IsGoodZero (B := B) (η ≫ θ) :=
    fun hη hθ => ⟨hasZeroSignature_comp_of_isTargetGood hη.1 hθ.1 hη.2, hη.2.comp hθ.2⟩
  have both : ∀ {a b : B.toSymMonBicat.carrier} {f g : a ⟶ b} {e : f ≅ g},
      (B.hom₂ e.hom).HasZeroSignature → IsGoodCell (B := B) e.hom ∧ IsGoodCell (B := B) e.inv →
        HoldsBothWays (IsGoodZero (B := B)) e :=
    fun hz hg => holdsBothWays_isGoodZero h₃ h₄ hz hg
  obtain ⟨zId, zComp, zAN, zAU, zP, -, -, -, -, z2, zBN, zBU, zH, zS⟩ := B.zeroWeightCells
  exact {
    id := hid
    comp := comp
    small_unit := trivial
    small_tensor := fun _ _ => trivial
    whiskerLeft := fun {_ _ _} f {_ _ _} _ hη =>
      ⟨by simpa using hcomp (hid f) hη, hη.2.whiskerLeft f⟩
    whiskerRight := fun {_ _ _ _ _ _} h _ hη => wR h hη
    tensor := fun hη hθ => ⟨hasZeroSignature_tensor hη.1 hθ.1, hη.2.tensor hθ.2⟩
    associator := fun f g h => both (B.bicategoryCells.associator f g h)
      (isGoodCell_associator f g h)
    leftUnitor := fun f => both (B.bicategoryCells.leftUnitor f) (isGoodCell_leftUnitor f)
    rightUnitor := fun f => both (B.bicategoryCells.rightUnitor f) (isGoodCell_rightUnitor f)
    tensorId := fun a b => both (zId a b) (isGoodCell_tensorId a b)
    tensorComp := fun f f' g g' => both (zComp f f' g g') (isGoodCell_tensorComp f f' g g')
    assocNat := fun f g h => both (zAN f g h) (isGoodCell_assocNat f g h)
    assocCounit := fun a b c => both (zAU a b c).2 (isGoodCell_assocUnit a b c).2
    pentagonator := fun a b c d => both (zP a b c d) (isGoodCell_pentagonator a b c d)
    middleUnitor := fun a b => both (z2 a b).2.1 (isGoodCell_twoUnitors a b).2.1
    braidingNat := fun f g => both (zBN f g) (isGoodCell_braidingNat f g)
    hexR := fun a b c => both (zH a b c).1 (isGoodCell_hexagonators a b c).1
    hexS := fun a b c => both (zH a b c).2 (isGoodCell_hexagonators a b c).2
    fullTwist := fun a b => by
      have h₁ := both (zS a b) (isGoodCell_syllepsis a b)
      have h₂ := both (zBU b a).2 (isGoodCell_braidingUnit b a).2
      exact ⟨comp (wR _ h₁.1) h₂.1, comp h₂.2 (wR _ h₁.2)⟩ }

end

/-- The comparisons of the generating 1-morphisms of the data `D` with those of an input `I`. -/
def genCmp {D : ModularObjectData B.toSymMonBicat} {I : BuildInput}
    (hx : (B.obj D.obj).manifold = circleObj)
    (em : B.cells.bord (B.cells.obj_tensor_eq hx hx) hx D.mul ≅ I.data.mul)
    (ec : B.cells.bord hx (B.cells.obj_tensor_eq hx hx) D.comul ≅ I.data.comul)
    (eu : B.cells.bord B.cells.obj_unit_eq hx D.unit ≅ I.data.unit)
    (ee : B.cells.bord hx B.cells.obj_unit_eq D.counit ≅ I.data.counit) :
    ∀ {a b : FreeMonoidalCategory PUnit.{1}} (x : RibbonGen₁.{0} a b),
      B.cells.bord (B.cells.obj_evalWord (o := fun _ => D.obj) (o' := fun _ => I.data.obj)
          (fun _ => hx) a) (B.cells.obj_evalWord (fun _ => hx) b) (dataHom D x) ≅
        dataHom I.data x
  | _, _, .pants => em
  | _, _, .copants => ec
  | _, _, .cup => eu
  | _, _, .cap => ee

variable (B) in
/-- **The circle pseudomonoid exists**, where closed 3-manifolds bound and signatures determine
closed 4-manifolds up to bordism. -/
theorem exists_isCirclePseudomonoid (h₃ : ∀ M : ClosedOrientedManifold 3, BordismGroup.mk M = 0)
    (h₄ : Function.Injective signatureHom) :
    ∃ P : BalancedPseudomonoid B.toSymMonBicat, B.IsCirclePseudomonoid P := by
  obtain ⟨A, m, u, ι, κ, hA, hAd, hmb, hub, hm, hu⟩ := exists_circle_data B
  obtain ⟨a, b, c, d, t, hcells⟩ := exists_isCircleCells_of_classes B.cells hA hm hu
  obtain ⟨α, hα, zα⟩ := exists_cell_of_class h₃ _ _ a
  obtain ⟨l, hl, zl⟩ := exists_cell_of_class h₃ _ _ b
  obtain ⟨r, hr, zr⟩ := exists_cell_of_class h₃ _ _ c
  obtain ⟨β, hβ, zβ⟩ := exists_cell_of_class h₃ _ _ d
  obtain ⟨θ, hθ, zθ⟩ := exists_cell_of_class h₃ _ _ t
  have hc := hcells α l r β θ hα hl hr hβ hθ
  obtain ⟨-, -, σ, δ, -, -, ⟨_, _, ⟨ψa, pa, -⟩, -⟩, ⟨_, _, ⟨ψl, pl, -⟩, -⟩,
    ⟨_, _, ⟨ψr, pr, -⟩, -⟩, ⟨_, _, ψb, -, pb, -⟩, ψt, pt, -⟩ := id hc
  -- the five cells are invertible: their ends have the extension property
  have := tietzeExtension_of_isDiscBounded hAd
  have := tietzeExtension_of_isBallBounded hmb
  have := tietzeExtension_of_isBallBounded hub
  have := tietzeExtension_hom_id hAd
  have := tietzeExtension_hom_tensor_comp m (𝟙 A) m
  have := tietzeExtension_hom_tensor_comp (𝟙 A) m m
  have := tietzeExtension_hom_tensor_comp u (𝟙 A) m
  have := tietzeExtension_hom_tensor_comp (𝟙 A) u m
  have := tietzeExtension_hom_assocApp_comp
    (B.toSymMonBicat.monoidal.tensorHom (𝟙 A) m ≫ m)
  have := tietzeExtension_hom_bApp_comp (a := A) (b := A) m
  have := tietzeExtension_hom_lApp (M := B) (a := A)
  have := tietzeExtension_hom_rApp (M := B) (a := A)
  obtain ⟨eα, rfl, gα⟩ := exists_iso_of_isMappingCylinder h₃ h₄ zα pa
  obtain ⟨el, rfl, gl⟩ := exists_iso_of_isMappingCylinder h₃ h₄ zl pl
  obtain ⟨er, rfl, gr⟩ := exists_iso_of_isMappingCylinder h₃ h₄ zr pr
  obtain ⟨eβ, rfl, gβ⟩ := exists_iso_of_isMappingCylinder h₃ h₄ zβ pb
  obtain ⟨eθ, rfl, gθ⟩ := exists_iso_of_isMappingCylinder h₃ h₄ zθ pt
  -- an input of the circle in the bordism bicategory, and further generators over its own
  obtain ⟨I, hI, em, eu, fα, fl, fr, fβ, fθ, -⟩ := hc.exists_forward_input B.cells hA
  have hom : ∀ (a b : B.toSymMonBicat.carrier) {X Y : (BordismBicat 1).carrier}
      (hx : (B.obj a).manifold = X) (hy : (B.obj b).manifold = Y) (S : X ⟶ Y),
      ∃ f : a ⟶ b, Nonempty (B.cells.bord hx hy f ≅ S) := by
    intro a b X Y hx hy S
    suffices h : ∃ f : a ⟶ b, B.cells.bord hx hy f = S from h.imp fun f hf => ⟨eqToIso hf⟩
    subst hx hy
    obtain ⟨h, hh⟩ := CSig.exists_hom (B.obj a) (B.obj b) S
    exact ⟨B.hom.symm h, (congrArg CSig.Hom.bordism (B.hom.apply_symm_apply h)).trans hh⟩
  obtain ⟨co, ⟨ec⟩⟩ := hom A (B.toSymMonBicat.monoidal.tensorObj A A) hA
    (B.cells.obj_tensor_eq hA hA) I.data.comul
  obtain ⟨ce, ⟨ee⟩⟩ := hom A B.toSymMonBicat.monoidal.tensorUnit.unit hA B.cells.obj_unit_eq
    I.data.counit
  let hAA := B.cells.obj_tensor_eq hA hA
  let i₁ := B.cells.idIso hAA
  let i₂ := B.cells.idIso hA
  let i₃ := B.cells.idIso B.cells.obj_unit_eq
  obtain ⟨x₁, f₁⟩ := exists_cell_forwards h₃ i₁ (B.cells.compCmp em ec) I.data.eta
  obtain ⟨x₂, f₂⟩ := exists_cell_forwards h₃ (B.cells.compCmp ec em) i₂ I.data.epsilon
  obtain ⟨x₃, f₃⟩ := exists_cell_forwards h₃ (B.cells.compCmp em ec) i₁ I.data.etaDagger
  obtain ⟨x₄, f₄⟩ := exists_cell_forwards h₃ i₂ (B.cells.compCmp ec em) I.data.epsilonDagger
  obtain ⟨x₅, f₅⟩ := exists_cell_forwards h₃ i₃ (B.cells.compCmp eu ee) I.data.nu
  obtain ⟨x₆, f₆⟩ := exists_cell_forwards h₃ (B.cells.compCmp ee eu) i₂ I.data.mu
  obtain ⟨x₇, f₇⟩ := exists_cell_forwards h₃ (B.cells.compCmp eu ee) i₃ I.data.nuDagger
  obtain ⟨x₈, f₈⟩ := exists_cell_forwards h₃ i₂ (B.cells.compCmp ee eu) I.data.muDagger
  let D : ModularObjectData B.toSymMonBicat :=
    ⟨A, m, co, u, ce, eα, el, er, eβ, eθ, x₁, x₂, x₃, x₄, x₅, x₆, x₇, x₈⟩
  have hF : ∀ {a b : FreeMonoidalCategory PUnit.{1}} {f g : BinarySentence RibbonGen₁.{0} a b}
      (x : RibbonGen₂ f g), B.cells.Forwards (B.cells.obj_evalWord (fun _ => hA) a)
        (B.cells.obj_evalWord (fun _ => hA) b)
        (B.cells.sentenceCmp (fun _ => hA) (fun e => genCmp (D := D) hA em ec eu ee e) f)
        (B.cells.sentenceCmp (fun _ => hA) (fun e => genCmp (D := D) hA em ec eu ee e) g)
        (dataHom₂ D x) (dataHom₂ I.data x) := fun x => match x with
    | .alpha => fα
    | .alphaInv => fα.inv
    | .lam => fl
    | .lamInv => fl.inv
    | .rho => fr
    | .rhoInv => fr.inv
    | .beta => fβ
    | .betaInv => fβ.inv
    | .theta => fθ
    | .thetaInv => fθ.inv
    | .eta => f₁
    | .epsilon => f₂
    | .etaDagger => f₃
    | .epsilonDagger => f₄
    | .nu => f₅
    | .mu => f₆
    | .nuDagger => f₇
    | .muDagger => f₈
  -- so the laws hold for the classes, and hence for the 2-cells of weight zero over them
  have hcls : ∀ {a b : FreeMonoidalCategory PUnit.{1}} {f g : BinarySentence RibbonGen₁.{0} a b}
      {p q : Paragraph RibbonGen₂.{0} f g}, dataValue I.data p = dataValue I.data q →
        (B.hom₂ (dataValue D p)).bordismClass = (B.hom₂ (dataValue D q)).bordismClass :=
    fun {_ _ _ _ p q} hpq => (B.cells.hom₂_evalParagraph_eq_iff (fun _ => hA)
      (fun e => genCmp (D := D) hA em ec eu ee e) hF p q).2 hpq
  have htw : (B.hom₂ (dataValue D (Paragraph.whiskerRight (.ofGen RibbonGen₂.theta.{0})
      RibbonGen₁.u))).bordismClass = (B.hom₂ (𝟙 (D.unit ≫ 𝟙 D.obj))).bordismClass := by
    rw [dataValue_twistUnit]
    have hx : (B.obj D.obj).manifold = circleObj := hA
    have h₁ : B.cells.Forwards B.cells.obj_unit_eq hx (B.cells.compCmp eu (B.cells.idIso hx))
        (B.cells.compCmp eu (B.cells.idIso hx)) (D.unit ◁ D.twist.hom) (𝟙 _) :=
      (MonoidalCells.Forwards.whiskerLeft eu fθ).trans (congrArg _ hI.twistUnit)
    exact (B.cells.forget_eq_iff).1 (MonoidalCells.Forwards.forget_eq h₁
      (MonoidalCells.Forwards.id _))
  exact ⟨(isCellClosed_isGoodZero h₃ h₄).balancedPseudomonoid (D := D) trivial
    (κ := fun f g => TwoBordism.Class (B.hom f).bordism (B.hom g).bordism)
    (fun η => (B.hom₂ η).bordismClass)
    (fun hη hη' h => B.hom₂.injective
      (WeightsDetermine.eq_of_hasZeroSignature (weightsDetermine h₄ _ _) hη.1 hη'.1 h))
    gα gl gr gβ gθ (hcls ((dataValue_pentagon_iff I.data).2 hI.pentagon))
    (hcls ((dataValue_triangle_iff I.data).2 hI.triangle))
    (hcls ((dataValue_hexagon_iff I.data).2 hI.hexagon))
    (hcls ((dataValue_hexagon'_iff I.data).2 hI.hexagon'))
    (hcls ((dataValue_balance_iff I.data).2 hI.balanceLaw)) htw,
    B.cells.isCirclePseudomonoid_iff_isCircleCells.2 ⟨hA, ι, κ, hc⟩, hAd, hmb, hub, gα.1.1, gl.1.1, gr.1.1,
    gβ.1.1, gθ.1.1⟩

end FurtherTheory.SignatureCircle
