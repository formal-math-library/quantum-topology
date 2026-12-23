import Canon.Lemmas.FurtherNotions.FredholmK.OneBundle.Calkin
import Canon.Lemmas.FurtherNotions.FredholmK.OneBundle.Doubling
import Canon.Lemmas.FurtherNotions.FredholmK.OneBundle.Even
import Canon.Lemmas.FurtherNotions.FredholmK.Stable
import Mathlib.Topology.Connected.PathConnected

/-!
# The Fredholm families on one bundle

## Main definitions

* `FurtherNotions.TwistedHilbertBundle.family`: the operators of the Fredholm families on a bundle, as a
  set of continuous functions.

## Main results

* `FurtherNotions.TwistedHilbertBundle.conj_mem_family`: even families that are unitary up to compact
  operators conjugate Fredholm families.
* `FurtherNotions.TwistedHilbertBundle.joinedIn_family`: Fredholm families that are equal up to compact
  operators are joined.
* `FurtherNotions.TwistedHilbertBundle.homotopic_iff_joinedIn`: over a compact space homotopies are
  paths.
-/

noncomputable section

open KTheory
open scoped InnerProductSpace unitInterval

namespace FurtherNotions

namespace TwistedHilbertBundle

variable {τ : EquivariantTwist} {H : TwistedHilbertBundle τ}
  {a b : C(τ.space, H.fiber →L[ℂ] H.fiber)}

variable (H) in
/-- The operators of the Fredholm families. -/
def family : Set C(τ.space, H.fiber →L[ℂ] H.fiber) := {a | ∃ F : H.OddFredholm, F.toFun = a}

lemma mem_family_iff : a ∈ H.family ↔ (∀ x, IsSelfAdjoint (a x)) ∧
    (∀ x v, a x (H.grading x v) = -H.grading x (a x v)) ∧ Calkin.mk _ _ a * Calkin.mk _ _ a = 1 ∧
    ∀ e x v, H.op e x (a x v) = ((τ.paritySign (τ.extension.ext.rightHom e) : ℤ) : ℂ) •
      a (τ.act (τ.extension.ext.rightHom e) x) (H.op e x v) := by
  rw [← map_mul, ← map_one (Calkin.mk _ _), Calkin.mk_eq_iff]
  constructor
  · rintro ⟨F, rfl⟩
    exact ⟨F.isSelfAdjoint, F.odd, F.isCompactOperator, F.op_toFun⟩
  · rintro ⟨h₁, h₂, h₃, h₄⟩
    exact ⟨⟨a, h₁, h₂, h₃, h₄⟩, rfl⟩

/-- Even families that are unitary up to compact operators conjugate Fredholm families. -/
lemma conj_mem_family (ha : a ∈ H.even) (hu : Calkin.mk _ _ a ∈ unitary _) (hb : b ∈ H.family) :
    a * b * star a ∈ H.family := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := mem_family_iff.1 hb
  replace ha : H.IsEven H a := ha
  have ha' : H.IsEven H (star a) := ha.adj
  refine mem_family_iff.2 ⟨fun x => (h₁ x).conjugate (a x), fun x v => ?_, ?_, fun e x v => ?_⟩
  · show a x (b x (star a x _)) = -H.grading x (a x (b x (star a x v)))
    rw [ha'.map_grading, h₂, map_neg, ha.map_grading]
  · rw [map_mul, map_mul, Calkin.mk_star, mul_assoc, mul_assoc, mul_assoc,
      mul_mul_eq (Unitary.star_mul_self_of_mem hu), one_mul, mul_mul_eq h₃, one_mul,
      Unitary.mul_star_self_of_mem hu]
  · show H.op e x (a x (b x (star a x v))) = _ • a _ (b _ (star a _ (H.op e x v)))
    rw [ha'.map_op, ← map_smul, ← h₄, ha.map_op]

/-- Fredholm families that are equal up to compact operators are joined. -/
lemma joinedIn_family (ha : a ∈ H.family) (hb : b ∈ H.family)
    (h : Calkin.mk _ _ a = Calkin.mk _ _ b) : JoinedIn H.family a b := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := mem_family_iff.1 ha
  obtain ⟨k₁, k₂, k₃, k₄⟩ := mem_family_iff.1 hb
  refine ⟨⟨⟨fun r : I => a + (r : ℝ) • (b - a), by fun_prop⟩, by ext x : 1; simp,
    by ext x : 1; simp⟩, fun r => mem_family_iff.2
      ⟨fun x => (h₁ x).add (.smul (.all (r : ℝ)) ((k₁ x).sub (h₁ x))), fun x v => ?_, ?_,
        fun e x v => ?_⟩⟩
  · simp [h₂, k₂]
    module
  · have e : Calkin.mk _ _ (a + (r : ℝ) • (b - a)) = Calkin.mk _ _ a :=
      Calkin.mk_eq_iff.2 fun x => by
        simpa using (Calkin.mk_eq_iff.1 h.symm x).smul (r : ℝ)
    exact (congrArg₂ (· * ·) e e).trans h₃
  · simp [h₄, k₄]
    module

/-- The block sum of two Fredholm families. -/
lemma diag_mem_family {s t : C(τ.space, H.fiber →L[ℂ] H.fiber)} (h : IsDoubling s t)
    (hs : H.IsEven H s) (ht : H.IsEven H t) (ha : a ∈ H.family) (hb : b ∈ H.family) :
    diag s t a b ∈ H.family := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := mem_family_iff.1 ha
  obtain ⟨k₁, k₂, k₃, k₄⟩ := mem_family_iff.1 hb
  have hs' : H.IsEven H (star s) := hs.adj
  have ht' : H.IsEven H (star t) := ht.adj
  refine mem_family_iff.2 ⟨fun x => ((h₁ x).conjugate (s x)).add ((k₁ x).conjugate (t x)),
    fun x v => ?_, ?_, fun e x v => ?_⟩
  · show s x (a x (star s x _)) + t x (b x (star t x _)) =
      -H.grading x (s x (a x (star s x v)) + t x (b x (star t x v)))
    rw [hs'.map_grading, ht'.map_grading, h₂, k₂, map_neg, map_neg, hs.map_grading, ht.map_grading,
      map_add, neg_add]
  · have h := h.map (Calkin.mk _ _) Calkin.mk_star
    have e := map_diag (s := s) (t := t) (a := a) (b := b) (Calkin.mk _ _) Calkin.mk_star
    exact (congrArg₂ (· * ·) e e).trans (by rw [h.diag_mul, h₃, k₃, h.diag_one])
  · show H.op e x (s x (a x (star s x v)) + t x (b x (star t x v))) =
      _ • (s _ (a _ (star s _ (H.op e x v))) + t _ (b _ (star t _ (H.op e x v))))
    rw [hs'.map_op, ht'.map_op, smul_add, ← map_smul, ← h₄, ← map_smul, ← k₄, hs.map_op, ht.map_op,
      map_add]

/-- Over a compact space homotopies of families are paths. -/
lemma homotopic_iff_joinedIn [CompactSpace τ.space] {F F' : H.OddFredholm} :
    TwistedFredholm.Homotopic ⟨H, F⟩ ⟨H, F'⟩ ↔ JoinedIn H.family F.toFun F'.toFun := by
  constructor
  · rintro ⟨H', G, hG, h₀, h₁⟩
    obtain ⟨rfl, h₀⟩ := TwistedFredholm.mk.inj h₀
    obtain rfl := eq_of_heq h₀
    obtain rfl := eq_of_heq (TwistedFredholm.mk.inj h₁).2
    exact ⟨⟨(⟨_, hG⟩ : C(I × τ.space, _)).curry, ContinuousMap.ext fun _ => rfl,
      ContinuousMap.ext fun _ => rfl⟩, fun t => ⟨G t, ContinuousMap.ext fun _ => rfl⟩⟩
  · rintro ⟨γ, hγ⟩
    choose G hG using hγ
    refine ⟨H, G, ?_, ?_, ?_⟩
    · simp only [hG]
      fun_prop
    · exact congrArg _ (OddFredholm.ext fun x => by rw [hG, γ.source])
    · exact congrArg _ (OddFredholm.ext fun x => by rw [hG, γ.target])

end TwistedHilbertBundle

end FurtherNotions
