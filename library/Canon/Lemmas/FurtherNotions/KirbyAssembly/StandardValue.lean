/-
The values of relative 2-handlebodies in standard form.
-/
import Canon.Lemmas.FurtherNotions.KirbyAssembly.StandardLegs
import Canon.Lemmas.FurtherNotions.KirbyStack.Layers
import Canon.Lemmas.FurtherNotions.KirbyValue.StraightPositions
import Canon.Lemmas.FurtherNotions.RelativeHandlebody.FollowsStraight

/-!
# The value of the standard form

Every normal form of Kirby tangles is realised by a relative 2-handlebody whose value is the class
of the normal form, between identity diagrams.

## Main results

* `FurtherNotions.RelativeHandlebody.exists_isLayered_hasVal`: the value of an attaching link that
  follows legs.
* `FurtherNotions.KirbyHandles.NormalForm.exists_realises_hasVal`
-/

open CategoryTheory Kirby Kirby.KirbyTangleCat RibbonGraphB Set Skein
open scoped Manifold

noncomputable section

namespace FurtherNotions.RelativeHandlebody

open KirbyPlug KirbyPlug.Enlargement

attribute [local instance] KirbyValue.rightRigidCategory

variable {s t m n : ℕ} {k : ℕ → ℕ} {w : ℝ} {W : Handlebody s t}
  {b : Fin n → ℝ × ℝ → W.region.Front} {A B : KirbyTangleCat} {f : A ⟶ B}

/-- **The value of an attaching link that follows legs** consists of layers: between the rows of
coupons it is the value of the part of the picture between the legs. -/
theorem exists_isLayered_hasVal (hb : IsBandFamily (𝓡 3) b)
    (hlink : (W.link : Set W.region.Front) = bandSet b) (h : W.toOneHandlebody.HasLegs m k w b)
    (hf : ∀ {N : ℕ} {P Q : Boundary (KirbyFeet N)} (hP : P.IsCentred) (hQ : Q.IsCentred)
      (E : Diagram P Q), E.figure = slabFigure 1 (W.height - 2)
        (W.toOneHandlebody.IsPicturePoint (cutRadius fun _ => 1) b) (KirbyPlug.strands 1) ∅ →
          Arrow.mk (E.presentedVal (isRibbon_twistIso _ KirbyValue.isRibbon_twist) hP hQ) =
            Arrow.mk (incl f : (⟨A⟩ : KirbyFeet N) ⟶ ⟨B⟩)) :
    ∃ (N : ℕ) (F : (KirbyPlug.strands (2 * s) : KirbyFeet N) ⟶ KirbyPlug.strands (2 * t)),
      IsLayered s (List.ofFn fun i : Fin m => k i) t f F ∧ W.HasVal (contract F) := by
  have hc : (1 : ℝ) ∈ Ioo (1 / 2 : ℝ) 2 := by norm_num
  have hup : ∀ φ ∈ W.handles, IsUpright φ := fun φ hφ => by
    rw [h.handles_eq] at hφ
    obtain ⟨i, -, rfl⟩ := hφ
    exact isUpright_standardFoot _ _
  have hstr := h.followsLegs.isStraightUp hb h.handles_eq h.four_le_height hc
  obtain ⟨N, ι, hι, hι'⟩ := OneHandlebody.exists_numbering W.toOneHandlebody
  obtain ⟨u, hu⟩ := OneHandlebody.exists_plugColours (cutRadius fun _ => 1) b hι hι'
  obtain ⟨D, hD⟩ := hstr.1.exists_isDrawn hup rfl hu.isColouring
  exact ⟨N, _, h.isLayered hu hD hf, n, b, ⟨hb, hlink⟩, _, 1, .refl _, ⟨hc, hup, hstr⟩,
    N, ι, u, D, hu, hD, rfl⟩

end FurtherNotions.RelativeHandlebody

namespace FurtherNotions.KirbyHandles.NormalForm

open RelativeHandlebody KirbyPlug KirbyPlug.Enlargement

attribute [local instance] KirbyValue.rightRigidCategory

variable {s t : ℕ}

/-- **The value of the standard form**: every normal form is realised by a relative 2-handlebody
whose value is the class of the normal form, between identity diagrams. -/
theorem exists_realises_hasVal (x : NormalForm (2 * s) (2 * t)) : ∃ W : Handlebody s t,
    x.Realises W ∧ W.HasVal ((linear kirbyRings _).of (idClass s ≫ x.toHom ≫ idClass t)) := by
  obtain ⟨W, n, b, w, hW, hb, hlink, h, hf⟩ := x.exists_realises_hasLegs
  obtain ⟨N, F, ⟨a, b, c, ha, hb, hc, hn, hj, X, Y, Z, V, g, h, l, hg, hh, hl, hF⟩, hv⟩ :=
    exists_isLayered_hasVal hb hlink h hf
  have hk : (List.ofFn fun i : Fin x.states.length => x.legNumber i) = x.states.reverse := by
    refine List.ext_getElem (by simp) fun i h1 h2 => ?_
    simp [legNumber]
  rw [hk] at hb hg
  rw [← contract_standardForm x ha (by simpa using hb) hc hn hj hg hh hl hF]
  exact ⟨W, hW, hv⟩

end FurtherNotions.KirbyHandles.NormalForm

end
