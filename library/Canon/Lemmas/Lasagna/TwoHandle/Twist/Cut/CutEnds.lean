/-
Both ends of the cut have the value of one strand with a ball on it.
-/
import Canon.Lemmas.Lasagna.TwoHandle.Twist.Cut.Ends
import Canon.Lemmas.Lasagna.TwoHandle.Twist.Cut.Ends.BandSide
import Canon.Lemmas.Lasagna.TwoHandle.Twist.Cut.Ends.FingerSide

/-!
# The equation of the ends of the cut

The band with a ball is an annulus born over the strand with the other ball; the finger with a
ball is a sphere beside that strand.  With `N - 1` dots on the first ball the relator of the
annulus makes both equal to the strand, with fewer dots both vanish, and these labels span all.

## Main results

* `Lasagna.cabledValue_eq_of_isDottedAnnulus`: the values of a dotted annulus.
* `Lasagna.TwistModel.cutEnds`: the ends of the cut are equal.
-/

open scoped Manifold ContDiff DirectSum
open Metric Set Function

noncomputable section

namespace Lasagna

universe v w

variable {R : Type w} [CommRing R] {N : ℕ} {m : ℕ}
  {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {k : (Fin m → ℕ) × (Fin m → ℕ)} {T : Knot.Tube L}

/-- **The values of a dotted annulus**: with fewer than `N - 1` dots zero, with `N - 1` dots the
class of the cable without it. -/
theorem cabledValue_eq_of_isDottedAnnulus (A : Theory.{v} R N) {i : Fin m}
    {E : Diagram (fun b : Option Unit => b.elim roundUnknot fun _ => cable T k)
      (cable T (addPair k i))}
    (hE : E.IsDottedAnnulus T i) (p q : ℤ × ℤ) (y : A.space roundUnknot p)
    (z : A.space (cable T k) q) :
    letI := optionOrder Unit
    let x := cabledValue A E (fun o : Option Unit => o.elim p fun _ => q) fun o => match o with
      | none => y
      | some () => z
    (p.1 = 0 → p.2 < (N : ℤ) - 1 → x = 0) ∧
      ∀ e : A.space roundUnknot (0, (N : ℤ) - 1), A.IsDot e → p = (0, (N : ℤ) - 1) → HEq y e →
        x = cableClass A T k (DirectSum.of (fun s => A.space (cable T k) s) q z) := by
  intro x
  set α : Fin m → ℤ := fun j => (k.1 j : ℤ) - k.2 j
  have hcls : ∀ (K : (Fin m → ℕ) × (Fin m → ℕ)) (hK : ∀ j, (K.1 j : ℤ) - K.2 j = α j)
      (s : ℤ × ℤ) (u : A.space (cable T K) s),
      cableClass A T K (DirectSum.of (fun s => A.space (cable T K) s) s u) =
        DirectSum.lof R (Fin m → ℤ) (fun β => CabledHomology A T β) α
          (CabledHomology.mk K hK s u) := fun K hK s u => by
    generalize α = β at hK ⊢
    obtain rfl : β = fun j => (K.1 j : ℤ) - K.2 j := funext fun j => (hK j).symm
    exact cableClass_of A T K s u
  have hkα : ∀ j, ((addPair k i).1 j : ℤ) - (addPair k i).2 j = α j :=
    (Multiplicity.addPair (⟨k, fun _ => rfl⟩ : Multiplicity α) i).2
  simp only [x, cabledValue_eq, hcls (addPair k i) hkα, hcls k (fun _ => rfl)]
  obtain ⟨p₁, p₂⟩ := p
  refine ⟨fun h0 hlt => ?_, fun e he hp hy => ?_⟩
  · cases h0
    refine (congrArg (DirectSum.lof R (Fin m → ℤ) (fun β => CabledHomology A T β) α) ?_).trans
      (map_zero _)
    exact (Submodule.Quotient.mk_eq_zero (Submodule.span R (cabledRelators A T α))).2
      (Submodule.subset_span (Or.inr (Or.inr
        ⟨⟨k, fun _ => rfl⟩, i, E, p₂, y, q, z, hlt, hE, rfl⟩)))
  · cases hp
    cases hy
    refine congrArg _ ?_
    symm
    exact (Submodule.Quotient.eq _).2 (Submodule.subset_span
      (Or.inr (Or.inl ⟨⟨k, fun _ => rfl⟩, i, E, e, q, z, he, hE, rfl⟩)))

namespace TwistModel

/-- **The ends of the cut.** -/
theorem cutEnds {A : Theory.{v} R N} (hA : A.IsNeckCutting) : CutEnds A T := by
  classical
  intro k a Φ hΦ p₀ q₀ b hb D G hD hG d v
  obtain ⟨P, hP, F, hF, hband⟩ := exists_bandSide A hΦ hb hD
  obtain ⟨P', hP', hfinger⟩ := exists_fingerSide A hA hΦ hb hG
  let _ := sumOrder Bool Unit
  let _ := optionOrder Unit
  obtain ⟨e, he, hspan⟩ := hA.exists_isDot
  -- fewer than `N - 1` dots, and `N - 1` dots
  have low : (d (.inl true)).1 = 0 → (d (.inl true)).2 < (N : ℤ) - 1 → ∀ v,
      cabledValue A D d v = cabledValue A G d v := fun h0 hlt v => by
    refine (hband d v h0).trans (Eq.trans ?_ ((hfinger d v h0).1 hlt).symm)
    exact (cabledValue_eq_of_isDottedAnnulus A hF _ _ _ _).1 h0 hlt
  have top : d (.inl true) = (0, (N : ℤ) - 1) → ∀ v, HEq (v (.inl true)) e →
      cabledValue A D d v = cabledValue A G d v := fun hd v hv => by
    have h0 : (d (.inl true)).1 = 0 := by rw [hd]
    refine (hband d v h0).trans
      (((cabledValue_eq_of_isDottedAnnulus A hF _ _ _ _).2 e he hd hv).trans
        (Eq.trans ?_ ((hfinger d v h0).2 e he hd hv).symm))
    rw [cabledValue_eq]
    exact congrArg (cableClass A T k) (hP.evaluate_eq A hP' (strandDeg d) (strandLabel A v)).symm
  rcases hspan _ (v (.inl true)) with ⟨h0, hlt⟩ | ⟨c, hc⟩
  · exact low h0 hlt v
  have hcoord := (DirectSum.of_eq_same (β := fun s => A.space roundUnknot s) (d (.inl true))
    (v (.inl true))).symm.trans ((congrArg (fun z => z (d (.inl true))) hc).trans
      (DirectSum.smul_apply c _ _))
  -- linearity in the label of the first ball
  have hlin : ∀ (r : R) (x : A.space (Sum.elim (fun _ : Bool => roundUnknot)
      (fun _ : Unit => cable T k) (.inl true)) (d (.inl true))), v (.inl true) = r • x →
      ∀ {K : (Fin m → ℕ) × (Fin m → ℕ)} (X : Diagram (Sum.elim (fun _ : Bool => roundUnknot)
        fun _ : Unit => cable T k) (cable T K)),
        cabledValue A X d v = r • cabledValue A X d (Function.update v (.inl true) x) :=
    fun r x hx K X => by
      have := cabledValue_update X d v (.inl true) r 0 x x
      rwa [zero_smul, add_zero, zero_smul, add_zero, ← hx, Function.update_eq_self] at this
  by_cases hd : d (.inl true) = (0, (N : ℤ) - 1)
  · obtain ⟨e', he'⟩ : ∃ e' : A.space roundUnknot (d (.inl true)), HEq e' e := by
      rw [hd]
      exact ⟨e, HEq.rfl⟩
    have hce : DirectSum.of (fun s => A.space roundUnknot s) (0, (N : ℤ) - 1) e
        (d (.inl true)) = e' := by
      generalize d (.inl true) = s at hd e' he' ⊢
      subst hd
      exact (DirectSum.of_eq_same _ _).trans (eq_of_heq he').symm
    have hx : v (.inl true) = c • e' := hcoord.trans (congrArg (c • ·) hce)
    rw [hlin c e' hx D, hlin c e' hx G, top hd _ ((heq_of_eq
      (Function.update_self (f := v) (Sum.inl true) _)).trans he')]
  · have hx : v (.inl true) = (0 : R) • v (.inl true) :=
      hcoord.trans ((congrArg (c • ·) (DirectSum.of_eq_of_ne _ _ _ hd)).trans
        ((smul_zero c).trans (zero_smul R _).symm))
    rw [hlin 0 _ hx D, hlin 0 _ hx G, zero_smul, zero_smul]

end TwistModel

end Lasagna

end
