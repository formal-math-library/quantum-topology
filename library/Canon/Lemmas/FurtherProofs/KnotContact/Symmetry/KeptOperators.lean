/-
Symmetries that keep the capping operator of a chord.
-/
import Canon.Lemmas.ContactCurves.ConormalDGA.CapSigns
import Canon.Lemmas.FurtherProofs.KnotContact.Symmetry.Signs

/-!
# Operators that a symmetry keeps

If a symmetry of a knot fixes a chord and keeps its capping operator, up to an even number of signs
on the equations, then a disc without negative punctures over this chord has the sign of its image.

## Main definition

* `KnotContact.KnotIsometry.Keeps σ C`: the symmetry `σ` keeps the operator `C`.

## Main result

* `KnotContact.KnotIsometry.hasSign_disc`: the sign of the image of a disc.
-/

open Set

noncomputable section

namespace KnotContact

theorem EndOperator.signRows_signRows (C : EndOperator) (e : Fin C.index → ℤˣ) :
    (C.signRows e).signRows e = C := by
  refine congrArg (fun f => (C.frame, C.potential, Sigma.mk C.index f)) ?_
  funext i ξ
  change ((e i : ℤ) : ℝ) * (((e i : ℤ) : ℝ) * C.forms i ξ) = C.forms i ξ
  rw [← mul_assoc, ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one,
    one_mul]

namespace KnotIsometry

variable {K : SpaceKnot} (σ : KnotSymmetry K) {J : Phase → Phase →L[ℝ] Phase}

/-- The symmetry `σ` keeps the operator `C`, up to an even number of signs on the equations. -/
def Keeps (C : EndOperator) : Prop :=
  ∃ e : Fin C.index → ℤˣ, ∏ i, e i = 1 ∧ C.conj σ.coordinates σ.frameSigns = C.signRows e

/-- **The sign of the image of a disc** without negative punctures, if the symmetry keeps the
capping operator. -/
theorem hasSign_disc {cap : ∀ c : ReebChord K, FramedCapping J c}
    {cap' : ∀ c : ReebChord K, FramedCapping (σ.carry J) c} {D : ConeDisc K J}
    (h0 : D.arity = 0) (hc : σ.chord D.positive = D.positive)
    (hcap : (cap' D.positive).toEndOperator = (cap D.positive).toEndOperator)
    (hσ : σ.Keeps (cap D.positive).toEndOperator) {s : ℤˣ} (h : D.HasFramedSign cap s) :
    (σ.disc D).HasFramedSign cap' s := by
  obtain ⟨e, he, hσ⟩ := hσ
  have hex (c' : ReebChord K) : ∃ C : FramedCapping (σ.carry J) c', ∀ c, σ.chord c = c' →
      C.toEndOperator = (cap c).toEndOperator.conj σ.coordinates σ.frameSigns := by
    obtain ⟨c, rfl⟩ := σ.bijective_chord.2 c'
    obtain ⟨C, hC⟩ := σ.exists_framedCapping (cap c)
    exact ⟨C, fun c₁ h1 => by rwa [σ.bijective_chord.1 h1]⟩
  choose cap₁ hcap₁ using hex
  obtain ⟨h1, h2⟩ := (ConeDisc.hasFramedSign_iff _ _ _).1
    ((σ.hasSign_disc_iff (fun c => hcap₁ _ c rfl) D s).2 h)
  refine (ConeDisc.hasFramedSign_iff _ _ _).2 ⟨h1, fun Q hQ => ?_⟩
  have h3 := h2 Q hQ
  have htop : (cap₁ (σ.disc D).positive).toEndOperator =
      (cap D.positive).toEndOperator.signRows e := (hcap₁ _ D.positive rfl).trans hσ
  rw [htop] at h3
  have h4 := h3.signRows e fun _ => 1
  rw [EndOperator.signRows_signRows] at h4
  have hempty : IsEmpty (Fin D.arity) := by
    rw [h0]
    infer_instance
  have h5 {c : ReebChord K} (h : c = D.positive) :
      (cap' c).toEndOperator = (cap D.positive).toEndOperator := h ▸ hcap
  exact Eq.mp (congr (congrArg₂ (fun top E => DiscProblem.HasSign _ top E Q) (h5 hc).symm
    (funext fun i => hempty.elim i)) ((congrArg (s * · * _) he).trans (by simp))) h4

end KnotIsometry

end KnotContact

end
