/-
The value of a diagram of strands does not depend on the directions of its ribbons.
-/
import Canon.Lemmas.FurtherNotions.KirbyValue.AlikePlug
import Canon.Lemmas.FurtherNotions.KirbyValue.ReadValue
import Canon.Lemmas.Tangle.FramedExamples

/-!
# The value of a diagram of strands with other directions

In an enlargement of the category of Kirby tangles, one strand is its own dual, by the minimum and
the maximum in both directions.  So the value of a ribbon diagram whose ribbons have the colour of
one strand does not depend on the directions of the ribbons without free ends.

## Main results

* `FurtherNotions.KirbyValue.val_redirect`: the statement above, for diagrams without closed ribbons.
-/

open CategoryTheory MonoidalCategory RibbonGraphB RibbonGraphB.Diagram Set
open StatementNotions StatementNotions.KirbyReading
open Kirby Kirby.KirbyTangleCat FurtherNotions.KirbyPlug FurtherNotions.KirbyPlug.Enlargement

universe w

noncomputable section

namespace FurtherNotions.KirbyValue

attribute [local instance] rightRigidCategory Kirby.KirbyTangleCat.strandPairing

variable {E : Enlargement.{w} kirbyRings}

/-- A strand has the same dualities in both directions. -/
theorem isAlike_strand (b b' : Bool) :
    IsAlike E.twistIso ((⟨strand⟩ : E.Obj), b) ((⟨strand⟩ : E.Obj), b') := by
  have h (b : Bool) : IsAlike E.twistIso ((⟨strand⟩ : E.Obj), b) ((⟨strand⟩ : E.Obj), true) := by
    cases b
    · refine ⟨rfl, rfl, heq_of_eq ?_⟩
      have ext {P Q : E.Obj} (a b : ExactPairing P Q) (h : a.coevaluation' = b.coevaluation')
          (h' : a.evaluation' = b.evaluation') : a = b := by
        cases a
        cases b
        subst h h'
        rfl
      exact ext _ _ (twistedPairing_coevaluation_strand.trans coevaluation_strand.symm)
        (twistedPairing_evaluation_strand.trans evaluation_strand.symm)
    · exact ⟨rfl, rfl, HEq.rfl⟩
  exact ⟨(h b).1.trans (h b').1.symm, (h b).2.trans (h b').2.symm, (h b).3.trans (h b').3.symm⟩

section

variable {A B : Boundary E.Obj} {D : Diagram A B} {d : Fin D.graph.ribbons → Bool}
  (hD : ∀ r, D.colouring.ribbon r = (⟨strand⟩ : E.Obj))
  (hd : ∀ b, D.graph.IsFree b → d b.1 = D.graph.dir b.1)

/-- The diagrams cut with one width have the same value. -/
theorem presentedVal_cut_heq (hann : ∀ r, D.graph.annular r = false) {τ : D.TailSystem}
    (hτ : τ.IsSeparated) (hτ' : (redirectTails rfl hD hd τ).IsSeparated) {δ η : ℝ}
    (hf : τ.IsFine δ η) {A₁ A₂ : Boundary E.Obj} (h₁ : A₁.pts = A.pts ∪ τ.feet)
    (h₂ : A₂.pts = A.pts ∪ (redirectTails rfl hD hd τ).feet) (hA₁ : A₁.IsCentred)
    (hA₂ : A₂.IsCentred) (hB : B.IsCentred) :
    HEq (((redirectTails rfl hD hd τ).cutDiagram hτ' (isFine_redirect rfl hD hd hf) A₂
        h₂).presentedVal (E.isRibbon_twistIso isRibbon_twist) hA₂ hB)
      ((τ.cutDiagram hτ hf A₁ h₁).presentedVal (E.isRibbon_twistIso isRibbon_twist) hA₁ hB) := by
  set F := τ.cutDiagram hτ hf A₁ h₁ with hF
  set F' := (redirectTails rfl hD hd τ).cutDiagram hτ' (isFine_redirect rfl hD hd hf) A₂ h₂ with hF'
  have hc : IsColoured ⟨strand⟩ F := by
    rintro _ ⟨r, s, -, a, -, b, -, c, rfl⟩
    exact hD r
  have hc' : IsColoured ⟨strand⟩ F' := by
    rintro _ ⟨r, s, -, a, -, b, -, c, rfl⟩
    exact hD r
  obtain ⟨x, hx⟩ := exists_isReadAs (F.tangle rfl hA₁ hB) rfl rfl
  have hr (i : Fin D.graph.ribbons) (t : ℝ) : dirParam (!d i) t =
      dirParam (!D.graph.dir i) (TangleB.revParam (d i != D.graph.dir i) t) := by
    cases d i <;> cases D.graph.dir i <;> simp [dirParam, TangleB.revParam]
  have hT : F'.tangle rfl hA₂ hB = (F.tangle rfl hA₁ hB).reverse
      (fun i => d (F.graph.arcEquiv i).1 != D.graph.dir (F.graph.arcEquiv i).1) fun _ => false := by
    have h0 : ∀ j : Fin F.graph.numCircles, False := fun j => by
      have h := (F.graph.circleEquiv j).2
      exact Bool.false_ne_true ((hann _).symm.trans h)
    refine FramedTangleB.ext_of (TangleB.ext_of rfl rfl (fun i t => ?_) fun j => (h0 j).elim)
      (fun i t => ?_) fun j => (h0 j).elim
    · exact congrArg toBox ((congrFun (congrFun (cutStrand_redirect rfl hD hd τ δ)
        (F.graph.arcEquiv i).1) _).trans (congrArg (τ.cutStrand δ _) (hr _ t)))
    · exact congrArg toBoxL ((congrFun (congrFun (cutFraming_redirect rfl hD hd τ δ)
        (F.graph.arcEquiv i).1) _).trans (congrArg (τ.cutFraming δ _) (hr _ t)))
  exact (presentedVal_heq_of_isReadAs rfl hc' hA₂ hB (F'.isTangle_tangle rfl hA₂ hB)
    (hT ▸ hx.reverse _ _)).trans
      (presentedVal_heq_of_isReadAs rfl hc hA₁ hB (F.isTangle_tangle rfl hA₁ hB) hx).symm

/-- **The value of a diagram of strands does not depend on the directions** of the ribbons without
free ends, if no ribbon is closed. -/
theorem val_redirect (hann : ∀ r, D.graph.annular r = false) (hA : A.IsCentred)
    (hB : B.IsCentred) : (redirect D d rfl hD hd).val (E.isRibbon_twistIso isRibbon_twist) hA hB =
      D.val (E.isRibbon_twistIso isRibbon_twist) hA hB := by
  obtain ⟨K⟩ := D.nonempty_cutting
  have hτ := K.isClear.isSeparated
  have hfan := isFanClear_redirect rfl hD hd K.isFanClear
  have hτ' := hfan.isClear.isSeparated
  obtain ⟨p, hp, hf⟩ := TailSystem.exists_forall_isFine hτ
  have hδ : p.1 / 2 ∈ Ioo 0 p.1 := ⟨half_pos hp, half_lt_self hp⟩
  have hcut : K.tails.IsCut (K.tails.cutDiagram hτ (hf _ hδ) K.bottom K.isCut.pts_eq) :=
    ⟨K.isCut.pts_eq, p.1, fun δ h => ⟨_, TailSystem.hasStrands_cutDiagram hτ (hf δ h) _
      K.isCut.pts_eq⟩, p.1 / 2, hδ, TailSystem.hasStrands_cutDiagram hτ (hf _ hδ) _ K.isCut.pts_eq⟩
  let τ' := redirectTails rfl hD hd K.tails
  have hf' (δ : ℝ) (h : δ ∈ Ioo 0 p.1) : τ'.IsFine δ p.2 := isFine_redirect rfl hD hd (hf δ h)
  have hcut' : τ'.IsCut (τ'.cutDiagram hτ' (hf' _ hδ) (τ'.bottom hτ') rfl) :=
    ⟨rfl, p.1, fun δ h => ⟨_, TailSystem.hasStrands_cutDiagram hτ' (hf' δ h) _ rfl⟩, p.1 / 2, hδ,
      TailSystem.hasStrands_cutDiagram hτ' (hf' _ hδ) _ rfl⟩
  let K' : (redirect D d rfl hD hd).Cutting :=
    { tails := τ'
      order := K.order
      bottom := τ'.bottom hτ'
      diagram := τ'.cutDiagram hτ' (hf' _ hδ) (τ'.bottom hτ') rfl
      isFanClear := hfan
      isMonotone := K.isMonotone
      column_eq := K.column_eq
      isRightFooted := K.isRightFooted
      isFootOrder := K.isFootOrder
      isCut := hcut'
      colWord_bottom := τ'.colWord_eq K.isFootOrder K.isRightFooted rfl }
  have key {P Q : Boundary E.Obj} (F : Diagram P Q) (h0 : F.graph.coupons = 0)
      (hF : ∀ r, F.graph.annular r = false) (hP : P.IsCentred) (hQ : Q.IsCentred) :
      F.freeVal (E.isRibbon_twistIso isRibbon_twist) h0 hP hQ =
        F.presentedVal (E.isRibbon_twistIso isRibbon_twist) hP hQ := by
    rw [presentedVal_eq_val _ _ _ hF, val_eq_freeVal _ h0]
  rw [val_eq_cutting_val _ hann hA hB K,
    val_eq_cutting_val (D := redirect D d rfl hD hd) _ hann hA hB K', Cutting.val_eq,
    Cutting.val_eq, K.isCut.freeVal_eq _ hcut, key K'.diagram hcut'.coupons_eq_zero hann,
    key (K.tails.cutDiagram hτ (hf _ hδ) K.bottom K.isCut.pts_eq) hcut.coupons_eq_zero hann]
  exact eq_of_heq (heq_comp rfl
    (evalObj_redirect rfl hD hd isAlike_strand K'.colWord_bottom K.colWord_bottom) rfl
    (plugInsert_redirect_heq rfl hD hd isAlike_strand K.order _ _)
    (presentedVal_cut_heq hD hd hann hτ hτ' (hf _ hδ) K.isCut.pts_eq hcut'.pts_eq
      (K.isCut.isCentred hA) (hcut'.isCentred hA) hB))

end

end FurtherNotions.KirbyValue

end
