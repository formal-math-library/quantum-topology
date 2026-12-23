import Canon.Lemmas.FurtherNotions.FredholmK.CaptureExists
import Canon.Lemmas.FurtherNotions.FredholmK.Group

/-!
# The class of a second gradation in Karoubi's group

Over a compact space a second gradation that differs from the first one by compact operators has a
class in Karoubi's group, that of its compressions. The class is constant along paths, additive, and
zero if the gradations agree.

## Main definitions

* `FurtherNotions.TwistedHilbertBundle.SecondGradation.bandClass`: the class.
-/

noncomputable section

open KTheory Matrix Bundle
open scoped InnerProductSpace unitInterval

namespace FurtherNotions

namespace TwistedHilbertBundle

variable {τ : EquivariantTwist} {H : TwistedHilbertBundle τ}

namespace SecondGradation

/-- A band captures a path of second gradations with compact differences. -/
lemma exists_isBandMap [CompactSpace τ.space] [τ.kernel.FiniteIndex] {F : I → H.SecondGradation}
    (hc : Continuous fun p : I × τ.space => (F p.1).toFun p.2)
    (hk : ∀ t x, IsCompactOperator ((F t).diff x)) :
    ∃ (n : Type) (_ : Fintype n) (_ : DecidableEq n) (B : BandFrame τ n)
      (s : τ.space → Matrix n n ℂ) (u : τ.space → n → H.fiber),
      H.IsBandMap B s u ∧ ∀ t, (F t).IsCaptured u := by
  classical
  let +nondep : Fintype (τ.sym ⧸ τ.kernel) := Fintype.ofFinite _
  obtain ⟨r, f, hf, hF⟩ := H.exists_isCaptured hc hk
  exact ⟨_, _, _, _, _, _, H.isBandMap_inducedVectors hf, hF⟩

variable (η : H.SecondGradation) [CompactSpace τ.space] [τ.kernel.FiniteIndex]

/-- The compressions of a second gradation with compact differences have one class. -/
lemma exists_bandClass (hk : ∀ x, IsCompactOperator (η.diff x)) :
    ∃ a : KaroubiK τ, ∀ {n : Type} [Fintype n] [DecidableEq n] {B : BandFrame τ n}
      {s : τ.space → Matrix n n ℂ} {u : τ.space → n → H.fiber} (h : H.IsBandMap B s u)
      (hη : η.IsCaptured u), h.cls η hη = a := by
  obtain ⟨n, _, _, B, s, u, h, hη⟩ := exists_isBandMap (F := fun _ => η)
    (η.toFun.continuous.comp continuous_snd) fun _ => hk
  exact ⟨h.cls η (hη 0), fun h' hη' => IsBandMap.cls_eq η h' hη' h (hη 0)⟩

/-- The class in Karoubi's group of a second gradation with compact differences. -/
def bandClass (hk : ∀ x, IsCompactOperator (η.diff x)) : KaroubiK τ :=
  (η.exists_bandClass hk).choose

/-- Every compression has the class of the second gradation. -/
lemma bandClass_eq (hk : ∀ x, IsCompactOperator (η.diff x)) {n : Type} [Fintype n] [DecidableEq n]
    {B : BandFrame τ n} {s : τ.space → Matrix n n ℂ} {u : τ.space → n → H.fiber}
    (h : H.IsBandMap B s u) (hη : η.IsCaptured u) : η.bandClass hk = h.cls η hη :=
  ((η.exists_bandClass hk).choose_spec h hη).symm

/-- The class is constant along paths. -/
lemma bandClass_path {F : I → H.SecondGradation}
    (hc : Continuous fun p : I × τ.space => (F p.1).toFun p.2)
    (hk : ∀ t x, IsCompactOperator ((F t).diff x)) :
    (F 0).bandClass (hk 0) = (F 1).bandClass (hk 1) := by
  obtain ⟨n, _, _, B, s, u, h, hF⟩ := exists_isBandMap hc hk
  rw [bandClass_eq _ _ h (hF 0), bandClass_eq _ _ h (hF 1), h.cls_path hc hF]

/-- The class is zero if the gradations agree. -/
lemma bandClass_eq_zero (hk : ∀ x, IsCompactOperator (η.diff x)) (h0 : ∀ x, η.diff x = 0) :
    η.bandClass hk = 0 := by
  obtain ⟨n, _, _, B, s, u, h, hF⟩ := exists_isBandMap (F := fun _ => η)
    (η.toFun.continuous.comp continuous_snd) fun _ => hk
  have e : η.compress s u = s := funext fun x => by
    ext i j
    simp [compress, gram, h0]
  rw [bandClass_eq _ _ h (hF 0), IsBandMap.cls, signClass_congr h.sign _ h.sign (by
    rw [e, h.sign.flatField_eq]), signClass_self h.sign h.sign]

end SecondGradation

end TwistedHilbertBundle

end FurtherNotions

end
