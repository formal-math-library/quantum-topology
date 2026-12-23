/-
Numbers of discs with a condition that lie in a submanifold.
-/
import Canon.Lemmas.FurtherProofs.SeidelSmith.Signs.CrossedCount
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Dots.Sign
import Canon.Lemmas.Sutured.OrientationChange

/-!
# Dots in a submanifold

Let an injective map between manifolds carry the discs with a condition between two subsets of the
first onto those between two subsets of the second, with their signs.  Then the signed numbers of
these discs are the same, if they are finite.

## Main definitions and results

* `SeidelSmith.PointCondition.rigidMembers`: the isolated discs with the condition.
* `SeidelSmith.PointCondition.dotCount_eq_of_dotSign_eq`: the signed numbers.
* `SeidelSmith.PointCondition.dotCount_eq_of_differsAtGenerators`: signs of the common points.
-/

open Set Metric HeegaardFloer FloerAnalysis FloerAnalysis.Orientation Function
open EmbeddedKahler (IsCutOutWithIndex)
open scoped Manifold ContDiff

noncomputable section

namespace SeidelSmith.PointCondition

section Sum

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] (h : PointCondition d X)

/-- The isolated discs with the condition: those that are cut out with index two. -/
def rigidMembers (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) (Tα Tβ : Set X) (c : ℂ) (x y : X) :
    Set C(closedBall (0 : ℂ) 1, X) :=
  {u | ∃ φ : WhitneyClass Tα Tβ x y, u ∈ h.members J c φ ∧ IsCutOutWithIndex J φ u 2}

variable {h} {Tα Tβ : Set X} {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
  {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)} {o : CoherentOrientation 𝒥 Tα Tβ}
  {x y : ↥(Tα ∩ Tβ)} {φ : WhitneyClass Tα Tβ (x : X) y} {u : C(closedBall (0 : ℂ) 1, X)} {c : ℂ}

/-- A disc with a sign is cut out with index two. -/
theorem isCutOutWithIndex_of_dotSign_ne_zero (h0 : h.dotSign o J φ u ≠ 0) :
    IsCutOutWithIndex J φ u 2 := by
  have h1 : ∃ ε, h.HasDotSign o J φ u ε := by
    unfold dotSign at h0
    split_ifs at h0 with h₁ h₂
    exacts [⟨_, h₁⟩, ⟨_, h₂⟩, absurd rfl h0]
  obtain ⟨-, -, r, hr, hm, hl, hb, -⟩ := h1
  exact ⟨r, _, hr.1, fun p hp => (hm p hp).trans (Orientation.diskExtension_stripPoint_eq _ _).symm,
    hl, rfl, rfl, hb⟩

/-- The pairs of a class and a disc of it with the condition, with their signs. -/
def signAt (o : CoherentOrientation 𝒥 Tα Tβ) (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) (c : ℂ)
    (t : WhitneyClass Tα Tβ (x : X) y × C(closedBall (0 : ℂ) 1, X)) : ℤ :=
  (h.members J c t.1).indicator (h.dotSign o J t.1) t.2

/-- Finitely many isolated discs give finitely many signs. -/
theorem finite_support_signAt (hfin : (h.rigidMembers J Tα Tβ c x y).Finite) :
    (support (h.signAt (x := x) (y := y) o J c)).Finite := by
  refine Finite.of_injOn (f := Prod.snd) (fun t ht => ?_) (fun t ht t' ht' h12 => ?_) hfin
  · have h1 := mem_of_indicator_ne_zero ht
    exact ⟨t.1, h1, isCutOutWithIndex_of_dotSign_ne_zero (o := o) fun h0 => ht (by
      rw [signAt, indicator_of_mem h1, h0])⟩
  · have h1 := (mem_of_indicator_ne_zero ht).1.2.2.1
    have h2 := (mem_of_indicator_ne_zero ht').1.2.2.1
    obtain ⟨φ, u⟩ := t
    obtain ⟨φ', u'⟩ := t'
    obtain rfl : u = u' := h12
    exact Prod.ext (h1.symm.trans h2) rfl

/-- The number is the sum of the signs of all pairs. -/
theorem dotCount_eq_finsum (hfin : (support (h.signAt (x := x) (y := y) o J c)).Finite) :
    h.dotCount o J c x y = ∑ᶠ t, h.signAt (x := x) (y := y) o J c t := by
  rw [finsum_curry _ hfin]
  exact finsum_congr fun φ => finsum_mem_def _ _

/-- **Signs of the common points** change the numbers by these signs. -/
theorem dotCount_eq_of_differsAtGenerators (h : PointCondition d X)
    {o' : CoherentOrientation 𝒥 Tα Tβ} {f : ↥(Tα ∩ Tβ) → ℤˣ} (ho : DiffersAtGenerators o o' f)
    (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J) (c : ℂ) (x y : ↥(Tα ∩ Tβ)) :
    h.dotCount o' J c x y = (f x * f y : ℤˣ) * h.dotCount o J c x y := by
  have hd (φ : WhitneyClass Tα Tβ (x : X) y) (u) : h.dotSign o' J φ u =
      (f x * f y : ℤˣ) * h.dotSign o J φ u :=
    dotSign_eq_mul_of_hasSignRatio hJ fun K r hK hr b hb => ho φ K r b hK hr hb
  rcases Int.units_eq_one_or (f x * f y) with e | e <;>
    simp only [e, Units.val_one, Units.val_neg, one_mul, neg_mul] at hd ⊢ <;>
    simp only [dotCount, hd, finsum_neg_distrib]

end Sum

variable {d m : ℕ} {Z X : Type*} [TopologicalSpace Z] [ChartedSpace (Fin d → ℂ) Z]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ Z] [TopologicalSpace X] [ChartedSpace (Fin m → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin m → ℂ) ∞ X] {j : C(Z, X)} {J' : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) Z}
  {J : EndomorphismPath 𝓘(ℝ, Fin m → ℂ) X} {Aα Aβ : Set Z} {Tα Tβ : Set X}
  {𝒥' : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) Z)} {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin m → ℂ) X)}
  {o' : CoherentOrientation 𝒥' Aα Aβ} {o : CoherentOrientation 𝒥 Tα Tβ} {h' : PointCondition d Z}
  {h : PointCondition m X} {c : ℂ}

/-- **The signed numbers of discs with a condition agree** when an injective map carries the discs,
with their classes and signs, onto the discs. -/
theorem dotCount_eq_of_dotSign_eq {x y : ↥(Aα ∩ Aβ)} {x' y' : ↥(Tα ∩ Tβ)} (hj : Injective j)
    (hfin : (h'.rigidMembers J' Aα Aβ c x y).Finite ∨ (h.rigidMembers J Tα Tβ c x' y').Finite)
    {Φ : WhitneyClass Aα Aβ (x : Z) y → WhitneyClass Tα Tβ (x' : X) y'}
    (hmem : ∀ φ, ∀ w ∈ h'.members J' c φ, j.comp w ∈ h.members J c (Φ φ))
    (hdisc : ∀ ψ, ∀ u ∈ h.members J c ψ, ∃ φ, ∃ w ∈ h'.members J' c φ, j.comp w = u ∧ Φ φ = ψ)
    (hsign : ∀ φ, ∀ w ∈ h'.members J' c φ,
      h'.dotSign o' J' φ w = h.dotSign o J (Φ φ) (j.comp w)) :
    h'.dotCount o' J' c x y = h.dotCount o J c x' y' := by
  set F' := h'.signAt (x := x) (y := y) o' J' c with hF'
  set F := h.signAt (x := x') (y := y') o J c with hF
  set E := fun t : WhitneyClass Aα Aβ (x : Z) y × C(closedBall (0 : ℂ) 1, Z) =>
    (Φ t.1, j.comp t.2)
  have key : ∀ t, t.2 ∈ h'.members J' c t.1 → F' t = F (E t) := fun t ht => by
    rw [hF', hF, signAt, signAt, indicator_of_mem ht, indicator_of_mem (hmem t.1 t.2 ht)]
    exact hsign t.1 t.2 ht
  have hs : ∀ t ∈ support F', t.2 ∈ h'.members J' c t.1 := fun t ht => mem_of_indicator_ne_zero ht
  have hinj : InjOn E (support F') := by
    rintro ⟨φ, w⟩ ht ⟨φ', w'⟩ ht' h12
    obtain rfl : w = w' := ContinuousMap.ext fun z =>
      hj (DFunLike.congr_fun (congrArg Prod.snd h12) z)
    exact Prod.ext ((hs _ ht).1.2.2.1.symm.trans (hs _ ht').1.2.2.1) rfl
  have hmaps : MapsTo E (support F') (support F) := fun t ht => by
    rw [mem_support, ← key t (hs t ht)]
    exact ht
  have hsurj : SurjOn E (support F') (support F) := by
    rintro ⟨ψ, u⟩ ht
    obtain ⟨φ, w, hw, rfl, rfl⟩ := hdisc ψ u (mem_of_indicator_ne_zero ht)
    refine ⟨(φ, w), ?_, rfl⟩
    rw [mem_support, key _ hw]
    exact ht
  have hf : (support F).Finite := hfin.elim
    (fun h => ((finite_support_signAt h).image E).subset hsurj) finite_support_signAt
  rw [dotCount_eq_finsum hf, dotCount_eq_finsum (hf.of_injOn hmaps hinj),
    ← finsum_mem_support, ← finsum_mem_support F]
  exact finsum_mem_eq_of_bijOn E ⟨hmaps, hinj, hsurj⟩ fun t ht => key t (hs t ht)

end SeidelSmith.PointCondition
