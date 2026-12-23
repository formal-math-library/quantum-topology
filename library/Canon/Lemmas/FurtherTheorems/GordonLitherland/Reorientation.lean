/-
The signature of a link and the Euler numbers of its spanning surfaces when some components of the
link are reversed.
-/
import Canon.Lemmas.Diagram.ExistsDiagram
import Canon.Lemmas.Diagram.PresentsReorient
import Canon.Lemmas.GordonLitherland.Nudge
import Canon.Lemmas.GordonLitherland.SignatureGlue
import Canon.Lemmas.Knot.Signature.Components
import Canon.Lemmas.LinkPoly.KauffmanLink
import Mathlib.Algebra.BigOperators.Expect

/-!
# Reversing components of a link

When some components of a link `L` are reversed, the total linking number `lk (L)`, the signature
`σ (L)` and the Euler numbers `e (F, L)` of its spanning surfaces change, but `σ (L) + lk (L)` and
`e (F, L) + 2 lk (L)` do not; and `lk (L)` is zero on average.

## Main results

* `FurtherTheorems.GordonLitherland.isBoundaryEulerNumber_reorient`: the Euler numbers.
* `FurtherTheorems.GordonLitherland.isSignature_reorient`: the signature.
* `FurtherTheorems.GordonLitherland.expect_totalLinkingNumber_reorient`: the average.
-/

open scoped Manifold ContDiff Topology BigOperators
open Set Filter Knot

noncomputable section

namespace FurtherTheorems.GordonLitherland

variable {n : ℕ} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {F : Set (EuclideanSpace ℝ (Fin 3))}

/-- The framing of a component does not depend on its direction. -/
theorem curveLinkingNumber_flip {a b : ℝ → EuclideanSpace ℝ (Fin 3)}
    (ha : Function.Periodic a (2 * Real.pi)) (hb : Function.Periodic b (2 * Real.pi)) (c : Bool) :
    curveLinkingNumber (fun t => a (Link.flip c t)) (fun t => b (Link.flip c t)) =
      curveLinkingNumber a b := by
  have h := linkingIntegral_comp_cond ha hb c c
  have h1 : ((bif c then -1 else 1) * (bif c then -1 else 1) : ℝ) = 1 := by cases c <;> simp
  rw [h1, one_mul] at h
  rw [curveLinkingNumber, curveLinkingNumber, ← h]
  rfl

/-- The linking numbers of the components of a link with small parallel copies of them add up to the
framings of the components plus twice the total linking number. -/
theorem eventually_sum_curveLinkingNumber {w : Fin n → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hw : ∀ j, ContDiff ℝ ∞ (w j) ∧ Function.Periodic (w j) (2 * Real.pi)) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∑ i, ∑ j, curveLinkingNumber (L i) (fun t => L j t + δ • w j t) =
      ∑ i, curveLinkingNumber (L i) (fun t => L i t + δ • w i t) + 2 * L.totalLinkingNumber := by
  have hcross : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ i j, i ≠ j →
      curveLinkingNumber (L i) (fun t => L j t + δ • w j t) = L.linkingNumber i j :=
    eventually_all.2 fun i => eventually_all.2 fun j => by
      by_cases hij : i = j
      · exact Eventually.of_forall fun δ h => absurd hij h
      · refine ((Knot.GordonLitherland.eventually_curveLinkingNumber_push (L.contDiff i)
          (L.periodic i) (L.contDiff j) (L.periodic j) (hw j).1 (hw j).2
          fun s t => L.apply_ne_of_ne hij s t).filter_mono nhdsWithin_le_nhds).mono fun δ h _ => ?_
        rw [h.2, Link.linkingNumber, if_neg hij]
  filter_upwards [hcross] with δ hδ
  have hp : ∀ i j, curveLinkingNumber (L i) (fun t => L j t + δ • w j t) =
      (if i = j then curveLinkingNumber (L i) (fun t => L i t + δ • w i t) else 0) +
        ((if i < j then L.linkingNumber i j else 0) +
          (if j < i then L.linkingNumber j i else 0)) := fun i j => by
    rcases lt_trichotomy i j with h | h | h
    · simp [h, h.ne, h.not_gt, hδ i j h.ne]
    · subst h
      simp
    · simp [h, h.ne', h.not_gt, hδ i j h.ne', L.linkingNumber_symm j i]
  rw [Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hp i j]
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [Finset.sum_comm (f := fun i j => if j < i then L.linkingNumber j i else 0)]
  simp only [Link.totalLinkingNumber]
  ring

/-- **The Euler number when some components are reversed**: `e (F, L) + 2 lk (L)` is the same for
all orientations of the link. -/
theorem isBoundaryEulerNumber_reorient {e : ℤ} (he : L.IsBoundaryEulerNumber F e)
    (ε : Fin n → Bool) : (L.reorient ε).IsBoundaryEulerNumber F
      (e + 2 * L.totalLinkingNumber - 2 * (L.reorient ε).totalLinkingNumber) := by
  obtain ⟨hF, w, hw, hin, hev⟩ := he
  have hsmooth : ∀ c : Bool, ContDiff ℝ ∞ (Link.flip c) := fun c => by
    cases c
    · exact contDiff_id
    · exact contDiff_neg
  have hw' : ∀ j, ContDiff ℝ ∞ (fun t => w j (Link.flip (ε j) t)) ∧
      Function.Periodic (fun t => w j (Link.flip (ε j) t)) (2 * Real.pi) := fun j => by
    refine ⟨(hw j).1.comp (hsmooth _), fun t => ?_⟩
    cases ε j
    · exact (hw j).2 t
    · show w j (-(t + 2 * Real.pi)) = w j (-t)
      rw [neg_add, ← sub_eq_add_neg]
      exact (hw j).2.sub_eq (-t)
  have hcar : (L.reorient ε).carrier = L.carrier := by
    ext x
    simp only [Link.carrier, mem_iUnion, mem_range]
    exact exists_congr fun i => ⟨fun ⟨t, ht⟩ => ⟨_, ht⟩, fun ⟨t, ht⟩ =>
      ⟨Link.flip (ε i) t, by rw [← ht]; exact congrArg (L i) (Link.flip_flip _ _)⟩⟩
  refine ⟨by rwa [Link.IsSpanningSurface, hcar], fun j t => w j (Link.flip (ε j) t), hw',
    fun j t => ⟨(hin j _).1, fun c => ?_⟩, ?_⟩
  · have hd : deriv (L.reorient ε j) t =
        (bif ε j then -1 else 1 : ℝ) • deriv (L j) (Link.flip (ε j) t) := by
      show deriv (fun t => L j (Link.flip (ε j) t)) t = _
      cases ε j
      · simp [Link.flip]
      · simp only [Link.flip, cond_true]
        rw [deriv_comp_neg, neg_one_smul]
    rw [hd, smul_smul]
    exact (hin j _).2 _
  · filter_upwards [hev, eventually_sum_curveLinkingNumber (L := L) hw,
      eventually_sum_curveLinkingNumber (L := L.reorient ε) hw'] with δ h0 h1 h2
    have h3 : ∀ i, curveLinkingNumber (L.reorient ε i)
        (fun t => L.reorient ε i t + δ • w i (Link.flip (ε i) t)) =
        curveLinkingNumber (L i) (fun t => L i t + δ • w i t) := fun i =>
      curveLinkingNumber_flip (L.periodic i) (b := fun t => L i t + δ • w i t)
        (fun t => by simp only [L.periodic i t, (hw i).2 t]) (ε i)
    simp only [h3] at h2
    rw [h2]
    linarith

/-- **The signature when some components are reversed**: `σ (L) + lk (L)` is the same for all
orientations of a link. -/
theorem isSignature_reorient (hn : 0 < n) {σ : ℤ} (hσ : IsSignature L σ) (ε : Fin n → Bool) :
    IsSignature (L.reorient ε) (σ + L.totalLinkingNumber - (L.reorient ε).totalLinkingNumber) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  obtain ⟨⟨r, A, hA⟩, hall⟩ := hσ
  obtain ⟨D, hD⟩ := L.exists_isDiagramOf
  obtain ⟨P, o, hP⟩ := Diagram.PD.exists_presents D
  have hL : P.IsDiagramOf o L := ⟨D, hP, hD⟩
  obtain ⟨o', hL'⟩ := Skein.KauffmanSphere.isDiagramOf_reorient hL ε
  refine ⟨IsSeifertMatrix.exists_of_link hn _, fun r' A' hA' => ?_⟩
  have h := hA.signature_mul_two_eq_of_isDiagramOf hL
  have h' := hA'.signature_mul_two_eq_of_isDiagramOf hL'
  rw [hL.writhe_eq_selfWrithe_add] at h
  rw [hL'.writhe_eq_selfWrithe_add] at h'
  have h0 := hall r A hA
  simp only [IsSignature.seifertMatrixSignature] at h0 ⊢
  omega

/-- The total linking number is zero on average over the orientations of a link. -/
theorem expect_totalLinkingNumber_reorient (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) :
    𝔼 ε, ((L.reorient ε).totalLinkingNumber : ℚ) = 0 := by
  have h0 : ∀ i j : Fin n, i ≠ j → ∑ ε, (L.reorient ε).linkingNumber i j = 0 := fun i j hij => by
    have hu : Function.Involutive fun ε : Fin n → Bool => Function.update ε i (!ε i) :=
      fun ε => by simp
    have h := Equiv.sum_comp (hu.toPerm _) fun ε => (L.reorient ε).linkingNumber i j
    have h' : ∀ ε, (L.reorient (hu.toPerm _ ε)).linkingNumber i j =
        -(L.reorient ε).linkingNumber i j := fun ε => by
      simp only [Link.linkingNumber_reorient, Function.Involutive.coe_toPerm,
        Function.update_self, Function.update_of_ne hij.symm]
      cases ε i <;> simp
    simp only [h', Finset.sum_neg_distrib] at h
    omega
  have h : ∑ ε, (L.reorient ε).totalLinkingNumber = 0 := by
    simp only [Link.totalLinkingNumber]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ => ?_
    split_ifs with hij
    · exact h0 i j hij.ne
    · simp
  rw [Finset.expect_eq_sum_div_card, ← Int.cast_sum, h]
  simp

end FurtherTheorems.GordonLitherland
