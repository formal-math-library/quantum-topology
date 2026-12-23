import Canon.Lemmas.FurtherNotions.FredholmK.Rotation
import Canon.Lemmas.FurtherNotions.FredholmK.SplitVectors

/-!
# From Fredholm families to Karoubi's group

Over a compact space a family of odd Fredholm operators has the class of its second gradation in
Karoubi's group.

## Main definitions

* `FurtherNotions.FredholmK.toKaroubi`: the homomorphism.
-/

noncomputable section

open KTheory Matrix Bundle
open scoped InnerProductSpace unitInterval

namespace FurtherNotions

variable {τ : EquivariantTwist}

namespace TwistedHilbertBundle.OddFredholm

variable {H : TwistedHilbertBundle τ} (F : H.OddFredholm)

/-- The second gradation of a family. -/
abbrev second : H.SecondGradation := F.turned continuous_id' fun _ => rfl

/-- The second gradation differs from the first one by compact operators. -/
lemma isCompactOperator_diff_second (x : τ.space) : IsCompactOperator (F.second.diff x) := by
  rw [SecondGradation.diff, F.turned_id]
  exact F.isCompactOperator_rotated_sub x

/-- The second gradations of a continuous path of families are continuous. -/
lemma continuous_second {F : I → H.OddFredholm}
    (hF : Continuous fun p : I × τ.space => (F p.1).toFun p.2) :
    Continuous fun p : I × τ.space => (F p.1).second.toFun p.2 :=
  (((H.grading.continuous.comp continuous_snd).mul (continuous_cfc_operator hF
    (fun p => (F p.1).isSelfAdjoint p.2) (by fun_prop))).add (continuous_cfc_operator hF
      (fun p => (F p.1).isSelfAdjoint p.2) (by fun_prop))).neg

/-- Maps that carry the gradation and a family along carry the second gradation along. -/
lemma map_second {H' : TwistedHilbertBundle τ} {F' : H'.OddFredholm} {x : τ.space}
    {p : H.fiber →L[ℂ] H'.fiber} (hg : ∀ v, p (H.grading x v) = H'.grading x (p v))
    (hF : ∀ v, p (F.toFun x v) = F'.toFun x (p v)) (v : H.fiber) :
    p (F.second.toFun x v) = F'.second.toFun x (p v) := by
  have h {f : ℝ → ℝ} (hf : Continuous f) (v : H.fiber) :
      p (cfc f (F.toFun x) v) = cfc f (F'.toFun x) (p v) :=
    map_cfc_of_intertwine (F.isSelfAdjoint x) (F'.isSelfAdjoint x) (W := p.restrictScalars ℝ) hF hf
      v
  show p (-(H.grading x (cfc _ (F.toFun x) v) + cfc _ (F.toFun x) v)) =
    -(H'.grading x (cfc _ (F'.toFun x) (p v)) + cfc _ (F'.toFun x) (p v))
  rw [map_neg, map_add, hg, h (by fun_prop), h (by fun_prop)]

/-- The second gradation of a family of involutions is the first one. -/
lemma diff_second_eq_zero {x : τ.space} (h : F.toFun x * F.toFun x = 1) : F.second.diff x = 0 := by
  have hs : ∀ t ∈ spectrum ℝ (F.toFun x), t = 1 ∨ t = -1 := fun t ht => by
    have h2 := spectrum.pow_mem_pow _ 2 ht
    rw [sq (F.toFun x), h] at h2
    rcases subsingleton_or_nontrivial (H.fiber →L[ℂ] H.fiber) with hn | hn
    · simp [spectrum.of_subsingleton] at h2
    · rw [spectrum.one_eq] at h2
      exact sq_eq_one_iff.1 h2
  have h1 : cfc (fun t => Real.cos (Real.pi * t)) (F.toFun x) = -1 := by
    rw [← cfc_const_one ℝ (F.toFun x) (F.isSelfAdjoint x), ← cfc_neg]
    exact cfc_congr fun t ht => by rcases hs t ht with rfl | rfl <;> simp
  have h2 : cfc (fun t => Real.sin (Real.pi * t)) (F.toFun x) = 0 := by
    rw [← cfc_zero ℝ (F.toFun x)]
    exact cfc_congr fun t ht => by rcases hs t ht with rfl | rfl <;> simp
  show -(H.grading x * cfc _ (F.toFun x) + cfc _ (F.toFun x)) - H.grading x = 0
  rw [h1, h2]
  simp

end TwistedHilbertBundle.OddFredholm

/-- The projections of a direct sum. -/
lemma TwistedFredholm.IsDirectSum.exists_splitting {P Q R : TwistedFredholm τ}
    (h : P.IsDirectSum Q R) : ∃ S : P.bundle.Splitting Q.bundle R.bundle,
      (∀ x v, S.fst x (P.operator.toFun x v) = Q.operator.toFun x (S.fst x v)) ∧
      ∀ x v, S.snd x (P.operator.toFun x v) = R.operator.toFun x (S.snd x v) := by
  obtain ⟨f, hf, hop, hg, hF⟩ := h
  have hn (x : τ.space) (v : P.bundle.fiber) : ‖(f x v).fst‖ ^ 2 + ‖(f x v).snd‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [← WithLp.prod_norm_sq_eq_of_L2, (hf x).2]
  refine ⟨{
    fst := ⟨fun x => (WithLp.fstL 2 ℂ _ _).comp (f x), continuous_const.clm_comp f.continuous⟩
    snd := ⟨fun x => (WithLp.sndL 2 ℂ _ _).comp (f x), continuous_const.clm_comp f.continuous⟩
    norm_sq := hn
    surjective := fun x v₁ v₂ => ?_
    fst_op := fun e x v => congrArg WithLp.fst (hop e x v)
    snd_op := fun e x v => congrArg WithLp.snd (hop e x v)
    fst_grading := fun x v => congrArg WithLp.fst (hg x v)
    snd_grading := fun x v => congrArg WithLp.snd (hg x v) },
    fun x v => congrArg WithLp.fst (hF x v), fun x v => congrArg WithLp.snd (hF x v)⟩
  obtain ⟨v, hv⟩ := (hf x).1 (WithLp.toLp 2 (v₁, v₂))
  exact ⟨v, congrArg WithLp.fst hv, congrArg WithLp.snd hv⟩

namespace FredholmK

variable [CompactSpace τ.space] [τ.kernel.FiniteIndex]

/-- **The class of a Fredholm family in Karoubi's group.** -/
def toKaroubi : FredholmK τ →+ KaroubiK τ :=
  lift (fun P => P.operator.second.bandClass P.operator.isCompactOperator_diff_second)
    (by
      rintro _ _ ⟨H, F, hF, rfl, rfl⟩
      exact TwistedHilbertBundle.SecondGradation.bandClass_path
        (TwistedHilbertBundle.OddFredholm.continuous_second hF) fun t =>
          (F t).isCompactOperator_diff_second)
    (fun P Q R h => by
      obtain ⟨S, h₁, h₂⟩ := h.exists_splitting
      exact S.bandClass_eq_add
        (fun x => P.operator.map_second (S.fst_grading x) (h₁ x))
        (fun x => P.operator.map_second (S.snd_grading x) (h₂ x)) _ _ _)
    fun P h => TwistedHilbertBundle.SecondGradation.bandClass_eq_zero _ _ fun x =>
      P.operator.diff_second_eq_zero (h x)

/-- The values of the homomorphism. -/
lemma toKaroubi_mk (P : TwistedFredholm τ) : toKaroubi (mk P) =
    P.operator.second.bandClass P.operator.isCompactOperator_diff_second :=
  lift_mk _ _ _ _ P

end FredholmK

end FurtherNotions

end
