/-
Parallels capped by discs in the lasagna algebras of weighted colourings.
-/
import Canon.Lasagna.CabledHomology
import Canon.Lemmas.Lasagna.WeightedColouring.Dots

/-!
# Capping off parallels

In the lasagna algebras of weighted colourings a class of a cable is a function of the colours of
its parallels.  Its sum with the weights of these colours is its value when every parallel is capped
by a disc.  Braids keep this sum, and a dotted annulus multiplies it by the value of its label on a
sphere, since the discs of the two new parallels make a sphere of the annulus.  So the relators of
the cabled homology have the value `0`.

## Main results

* `Lasagna.ColourWeights.capSum`, `Lasagna.ColourWeights.capValue`: the value of a class of one
  cable and of a sum of such classes.
* `Lasagna.ColourWeights.capValue_braidRelators`, `Lasagna.ColourWeights.capValue_dottedAnnulus`:
  the values of the images under braids and dotted annuli.
* `Lasagna.ColourWeights.noCopies_notMem_span`: relators of value `0` do not give the class `1` of
  the cable without copies.
-/

open scoped Manifold ContDiff Topology DirectSum
open Metric Set StatementNotions
open FloerLinks.ColouringTheory

noncomputable section

namespace Lasagna.ColourWeights

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : E4) 1) m} {T : Knot.Tube L}
  {k : (Fin m → ℕ) × (Fin m → ℕ)} {i : Fin m}

variable {C R : Type} [Fintype C] [CommRing R] {N : ℕ} (w : ColourWeights C R N)

variable (T k) in
/-- **The value of a class with all parallels capped by discs.** -/
def capSum : (LocallyConstant (cable T k).carrier C → R) →ₗ[R] R :=
  ∑ χ : Strand k → C, (∏ a, (w.weight (χ a) : R)) • LinearMap.proj ((colours T).symm χ)

/-- The value as a sum. -/
theorem capSum_apply (u : LocallyConstant (cable T k).carrier C → R) :
    w.capSum T k u = ∑ χ : Strand k → C, (∏ a, (w.weight (χ a) : R)) * u ((colours T).symm χ) := by
  simp [capSum, LinearMap.sum_apply]

/-- A permutation of the parallels keeps the value. -/
theorem capSum_relabel (σ : CablePerm k) (u : LocallyConstant (cable T k).carrier C → R) :
    w.capSum T k (fun c => u (relabel T σ c)) = w.capSum T k u := by
  rw [capSum_apply, capSum_apply]
  refine Fintype.sum_equiv (Equiv.arrowCongr σ.onStrands.symm (Equiv.refl C)) _ _ fun χ => ?_
  refine congrArg₂ (· * ·) (Equiv.prod_comp σ.onStrands fun a => (w.weight (χ a) : R)).symm
    (congrArg u ?_)
  simp [relabel]

/-- **A dotted annulus multiplies the value** by that of its label on a sphere. -/
theorem capSum_dottedAnnulus {E : Diagram (fun b : Option Unit => b.elim roundUnknot fun _ =>
      cable T k) (cable T (addPair k i))} (hE : E.IsDottedAnnulus T i)
    (u : ∀ b : Option Unit, LocallyConstant
      (b.elim roundUnknot fun _ => cable T k : SphereLink).carrier C → R) :
    w.capSum T (addPair k i) (w.weightedSum E u) =
      w.sphereValue (u none) * w.capSum T k (u (some ())) := by
  classical
  have hb : Function.Bijective (Sum.elim (Strand.old (k := k) i) (Strand.born k i)) := by
    refine ⟨Strand.old_injective.sumElim (fun b b' h => ?_) Strand.old_ne_born, fun e => ?_⟩
    · have := congrArg Strand.direction h
      rw [Strand.direction_born, Strand.direction_born] at this
      cases b <;> cases b' <;> first | rfl | norm_num at this
    · rcases Strand.old_or_born e with ⟨a, rfl⟩ | ⟨b, rfl⟩
      exacts [⟨.inl a, rfl⟩, ⟨.inr b, rfl⟩]
  have hprod : ∀ g : Strand (addPair k i) → R, ∏ a, g a =
      (∏ a, g (Strand.old i a)) * (g (Strand.born k i true) * g (Strand.born k i false)) :=
    fun g => by
      rw [← hb.prod_comp g, Fintype.prod_sum_type]
      simp
  refine (w.capSum_apply _).trans (Eq.trans ?_ (congrArg₂ (· * ·)
    (rfl : ∑ y, (w.weight y : R) * u none (LocallyConstant.const _ y) = w.sphereValue (u none))
    (w.capSum_apply (u (some ()))).symm))
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  refine (Fintype.sum_of_injective (fun p : C × (Strand k → C) => extendColours i p.1 p.2)
    (fun p q h => ?_) _ _ (fun ψ hψ => ?_) fun p => ?_).symm
  · refine Prod.ext ?_ (funext fun a => ?_)
    · simpa using congrFun h (Strand.born k i true)
    · simpa using congrFun h (Strand.old i a)
  · rw [w.weightedSum_dottedAnnulus hE, Equiv.apply_symm_apply,
      if_neg fun h => hψ ⟨(_, _), extendColours_eq h⟩, mul_zero]
  · rw [w.weightedSum_dottedAnnulus hE, Equiv.apply_symm_apply, hprod]
    simp only [extendColours_born, extendColours_old, if_pos]
    have hw := (w.weight p.1).mul_inv
    grind

variable (T) in
/-- **The value with all parallels capped** on the sum over the cables of a class. -/
def capValue (α : Fin m → ℤ) : CableSum w.theory T α →ₗ[R] R :=
  DirectSum.toModule R (Multiplicity α × (ℤ × ℤ)) R fun q =>
    (w.capSum T q.1.1).comp (w.part (cable T q.1.1) q.2).subtype

variable {α : Fin m → ℤ}

/-- The value of a class of one cable. -/
theorem capValue_of (c : Multiplicity α) (d : ℤ × ℤ) (v : w.theory.space (cable T c.1) d) :
    w.capValue T α (DirectSum.of (fun q : Multiplicity α × (ℤ × ℤ) =>
      w.theory.space (cable T q.1.1) q.2) (c, d) v) =
        w.capSum T c.1 (v : w.part (cable T c.1) d).1 :=
  DirectSum.toModule_lof R _ _

/-- **The relators of the braids have the value `0`.** -/
theorem capValue_braidRelators {r : CableSum w.theory T α} (hr : r ∈ braidRelators w.theory T α) :
    w.capValue T α r = 0 := by
  obtain ⟨c, b, E, d, v, hE, rfl⟩ := hr
  rw [map_sub, capValue_of, capValue_of, sub_eq_zero]
  refine (w.capSum_relabel b.perm _).symm.trans (congrArg _ ?_)
  exact ((w.coe_evaluation E (fun _ => d) fun _ => v).trans
    (funext fun c => w.weightedSum_braid hE _ c)).symm

/-- **The image of a class under a dotted annulus** has the value of the class times that of the
label of the ball on a sphere. -/
theorem capValue_dottedAnnulus {c : Multiplicity α} {E : Diagram (fun b : Option Unit =>
      b.elim roundUnknot fun _ => cable T c.1) (cable T (addPair c.1 i))}
    (hE : E.IsDottedAnnulus T i) {p d : ℤ × ℤ} (y : w.theory.space roundUnknot p)
    (v : w.theory.space (cable T c.1) d) :
    letI := optionOrder Unit
    w.capValue T α (DirectSum.of (fun q : Multiplicity α × (ℤ × ℤ) =>
        w.theory.space (cable T q.1.1) q.2)
      (c.addPair i, E.surface.degree N fun b : Option Unit => b.elim p fun _ => d)
      (w.theory.evaluate E (fun b : Option Unit => b.elim p fun _ => d) fun b => match b with
        | none => y
        | some () => v)) =
      w.sphereValue (y : w.part roundUnknot p).1 *
        w.capSum T c.1 (v : w.part (cable T c.1) d).1 :=
  (w.capValue_of (c.addPair i) _ _).trans ((congrArg (w.capSum T (addPair c.1 i))
    (w.coe_evaluation E _ _)).trans (w.capSum_dottedAnnulus hE _))

omit [Fintype C] in
variable (T) in
/-- The class of the cable without copies with the value `1`. -/
def noCopies : w.theory.space (cable T (0, 0)) 0 :=
  (⟨fun _ => 1, fun h => absurd rfl h, fun _ => by simp⟩ : w.part (cable T (0, 0)) 0)

/-- **The class of the cable without copies** is no combination of classes of value `0`. -/
theorem noCopies_notMem_span [Nontrivial R] {s : Set (CableSum w.theory T (0 : Fin m → ℤ))}
    (hs : ∀ r ∈ s, w.capValue T 0 r = 0) :
    DirectSum.of (fun q : Multiplicity (0 : Fin m → ℤ) × (ℤ × ℤ) =>
      w.theory.space (cable T q.1.1) q.2) (⟨(0, 0), fun _ => by simp⟩, 0) (w.noCopies T) ∉
        Submodule.span R s := fun h => by
  have h0 := (Submodule.span_le (p := LinearMap.ker (w.capValue T 0))).2 hs h
  have : IsEmpty (Strand ((0, 0) : (Fin m → ℕ) × (Fin m → ℕ))) :=
    ⟨fun ⟨_, x⟩ => x.elim (fun x => x.elim0) fun x => x.elim0⟩
  refine one_ne_zero (α := R) (Eq.trans ?_ ((w.capValue_of _ _ _).symm.trans h0))
  refine Eq.trans ?_ (w.capSum_apply _).symm
  simp [noCopies]

end Lasagna.ColourWeights

end
