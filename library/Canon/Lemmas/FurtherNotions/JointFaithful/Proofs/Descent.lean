/-
Skeins that act by zero on the space of a surface with coloured banded points.
-/
import Canon.Lemmas.FurtherNotions.JointFaithful.Proofs.Turnback
import Canon.Lemmas.FurtherNotions.PointAction.Proofs.MarkedRelators
import Canon.Lemmas.FurtherNotions.Proofs.MarkedPoints.Colours

/-!
# Skeins that act by zero

The skeins of a thickened surface without the centres of banded points act on the spaces `V_p` of
the surface with these points, one space for every colouring of the points.  They are also paired
with the 3-manifolds with tangles that the surface bounds on its two sides.  A turnback can be
pulled past a skein, and the ring round a banded point is the scalar of its colour on both.  So a
skein on which the rings act by the scalars of one colouring, and which acts by zero on the space of
this colouring, has only vanishing pairings, for all the colourings.

## Main definitions

* `FurtherNotions.JointFaithful.markedPairing`: the pairing, for skeins of the thickened surface without
  the centres.

## Main results

* `FurtherNotions.JointFaithful.markedPairing_eq_zero`: descent to fewer strands.
* `FurtherNotions.JointFaithful.markedPairing_mul_eq_zero`: skeins that act by zero.
-/

open scoped Manifold ContDiff
open BordismB Function Manifold Set WRT

noncomputable section

namespace FurtherNotions.JointFaithful

open PointAction MarkedPoints
open PointFilling (Test testValue)
open QuantumRep (punctured peripheralValue mem_colours mem_evenColours)
open Skein (SkeinModule SkeinAlgebra FramedLink)

variable {S : ExtendedSurface} {P : BandedPoints S} {p : ℕ} {A : ℂˣ}
  (hp : 3 ≤ p) (hA : orderOf A = 2 * p)

/-- The functional on the skeins of the thickened surface without the centres of the banded points,
between a 3-manifold with a tangle and a test manifold. -/
def markedPairing (t : Test P) (F : PointFilling P) :
    SkeinModule (markedOrientation P) ℂ A →ₗ[ℂ] ℂ :=
  (pairing hp hA t F).comp (offEquiv P A).symm.toLinearMap

/-- The pairing of the radical is zero. -/
theorem markedPairing_eq_zero_of_mem_radical [ConnectedSpace S.surface.carrier]
    (hP : (markedPoints P).Nonempty) (t : Test P) (F : PointFilling P)
    {x : SkeinModule (markedOrientation P) ℂ A}
    (hx : x ∈ QuantumRep.radical (markedOrientation P) A) : markedPairing hp hA t F x = 0 :=
  pairing_eq_zero_of_mem_radical hp hA hP t F (((offEquiv P A).apply_symm_apply x).symm ▸ hx)

/-- **Matrix coefficients** for the skeins of the thickened surface without the centres. -/
theorem exists_markedPairing_mul_eq (t : Test P)
    {z : SkeinAlgebra (S.surface.orientation.restrictOpens (punctured (markedPoints P))) ℂ A}
    (hz : ∀ F : PointFilling P, F.HasTurnback → markedPairing hp hA t F z = 0) :
    ∃ Y : PointStateSpace p A P →ₗ[ℂ] ℂ, ∀ (F : PointFilling P)
      (x : SkeinAlgebra (S.surface.orientation.restrictOpens (punctured (markedPoints P))) ℂ A),
      markedPairing hp hA t F (z * x) = Y (markedMap P hp hA x (PointStateSpace.mk p A F)) := by
  obtain ⟨z, rfl⟩ := (offEquiv P A).surjective z
  have h0 : ∀ F x, markedPairing hp hA t F (offEquiv P A x) = pairing hp hA t F x := fun F x =>
    congrArg (pairing hp hA t F) ((offEquiv P A).symm_apply_apply x)
  obtain ⟨Y, hY⟩ := exists_pairing_mul_eq hp hA t (z := z) fun F hF => (h0 F z).symm.trans (hz F hF)
  refine ⟨Y, fun F x => ?_⟩
  obtain ⟨x, rfl⟩ := (offEquiv P A).surjective x
  have h1 : offEquiv P A (z * x : SkeinAlgebra (S.surface.orientation.restrictOpens
      (punctured (intervalSet P))) ℂ A) = (offEquiv P A z * offEquiv P A x : SkeinAlgebra
        (S.surface.orientation.restrictOpens (punctured (markedPoints P))) ℂ A) :=
    SkeinModule.map_prodMap_id_mul (contMDiff_inclusion _) (inclusion_injective _)
      (SkeinModule.preserves_inclusion _ _) z x
  rw [← h1, h0, markedMap_offEquiv]
  exact hY F x

/-- Two strands less of a colour of the theory `V_p` are a colour of the theory. -/
theorem sub_two_mem_theoryColours {k : ℕ} (hk : k ∈ theoryColours p) : k - 2 ∈ theoryColours p := by
  rw [theoryColours] at hk ⊢
  split_ifs at hk ⊢ with h
  · have := mem_colours.1 hk
    exact mem_colours.2 (by omega)
  · have := mem_evenColours.1 hk
    exact mem_evenColours.2 ⟨this.1.tsub even_two, by omega⟩

/-- A colouring with two strands less at one point. -/
theorem update_sub_two {k : ℕ} {n : Fin k → ℕ} (hn : ∀ i, n i ∈ theoryColours p) {i : Fin k}
    (hi : 2 ≤ n i) : ∑ j, update n i (n i - 2) j < ∑ j, n j ∧
      ∀ j, update n i (n i - 2) j ∈ theoryColours p := by
  have h : ∀ j, j ≠ i → update n i (n i - 2) j = n j := fun j hj => update_of_ne hj _ _
  refine ⟨Finset.sum_lt_sum (fun j _ => ?_) ⟨i, Finset.mem_univ i, by rw [update_self]; omega⟩,
    fun j => ?_⟩
  · rcases eq_or_ne j i with rfl | hj
    exacts [(update_self j (n j - 2) n).trans_le (Nat.sub_le _ 2), (h j hj).le]
  · rcases eq_or_ne j i with rfl | hj
    exacts [(update_self j (n j - 2) n).symm ▸ sub_two_mem_theoryColours (hn j),
      (h j hj).symm ▸ hn j]

section

variable [ConnectedSpace S.surface.carrier] {g : ℕ}
  (hS : Surface.IsOfType S.surface.carrier g 0 0) (hP : (markedPoints P).Nonempty)
include hS hP

/-- **Different scalars.**  If the ring round a banded point multiplies the skein `z` by another
scalar than that of the colour of this point, modulo the radical, and the pairings of `z` with the
3-manifolds with a turnback vanish, then all its pairings vanish. -/
theorem markedPairing_eq_zero_of_ne (t : Test P)
    {z : SkeinAlgebra (S.surface.orientation.restrictOpens (punctured (markedPoints P))) ℂ A}
    (hturn : ∀ F : PointFilling P, F.HasTurnback → markedPairing hp hA t F z = 0) {i : Fin P.count}
    (hi : p = 4 → P.colour i ≤ 1) {μ : ℂ} (hμ : peripheralValue (A : ℂ) (P.colour i) ≠ μ)
    (hz : (pointClass S.surface.orientation A (markedPoints P) (P.interval i 0) -
      algebraMap ℂ _ μ) * z ∈ QuantumRep.radical (markedOrientation P) A) (F : PointFilling P) :
    markedPairing hp hA t F z = 0 := by
  obtain ⟨Y, hY⟩ := exists_markedPairing_mul_eq hp hA t hturn
  have h1 := hY F 1
  rw [mul_one, markedMap_one, Module.End.one_apply] at h1
  have h2 := hY F (pointClass S.surface.orientation A (markedPoints P) (P.interval i 0))
  rw [markedMap_pointClass hp hA hS i hi, LinearMap.smul_apply, map_smul, Module.End.one_apply,
    ← h1] at h2
  have h3 := markedPairing_eq_zero_of_mem_radical hp hA hP t F hz
  rw [sub_mul, (Subalgebra.mem_center_iff.1 (pointClass_mem_center S.surface.orientation A hS
    (finite_markedPoints P) (P.interval i 0)) z).symm, Algebra.algebraMap_eq_smul_one,
    smul_mul_assoc, one_mul] at h3
  have h4 := (map_sub (markedPairing hp hA t F) _ _).symm.trans h3
  rw [h2, map_smul, smul_eq_mul, smul_eq_mul, ← sub_mul] at h4
  exact (mul_eq_zero.1 h4).resolve_left (sub_ne_zero.2 hμ)

/-- **Descent.**  Let the ring round every banded point multiply the skein `z` by the scalar of the
colour of this point, modulo the radical.  Then the pairings of `z` vanish for all the colourings of
the points by colours of the theory with less than `N` strands, if for the given colouring they
vanish once they do so for all 3-manifolds with a turnback. -/
theorem markedPairing_eq_zero
    {z : SkeinAlgebra (S.surface.orientation.restrictOpens (punctured (markedPoints P))) ℂ A}
    (hz : ∀ i, (pointClass S.surface.orientation A (markedPoints P) (P.interval i 0) -
      algebraMap ℂ _ (peripheralValue (A : ℂ) (P.colour i))) * z ∈
        QuantumRep.radical (markedOrientation P) A)
    (hd : ∀ i, P.colour i ∈ theoryColours p) {N : ℕ}
    (hN : ∑ i, P.colour i < N →
      (∀ (t : Test P) F, F.HasTurnback → markedPairing hp hA t F z = 0) →
        ∀ (t : Test P) F, markedPairing hp hA t F z = 0)
    (n : Fin P.count → ℕ) (hn : ∀ i, n i ∈ theoryColours p) (hnN : ∑ i, n i < N)
    (t : Test { P with colour := n }) (F) : markedPairing hp hA t F z = 0 := by
  have hA' : IsPrimitiveRoot (A : ℂ) (2 * p) :=
    IsPrimitiveRoot.coe_units_iff.2 (hA ▸ IsPrimitiveRoot.orderOf A)
  induction hm : ∑ i, n i using Nat.strong_induction_on generalizing n with
  | h m ih =>
    subst hm
    have hturn : ∀ (t : Test { P with colour := n }) F, F.HasTurnback →
        markedPairing hp hA t F z = 0 := fun t F hF =>
      pairing_eq_zero_of_hasTurnback hp hA hF (fun i hi t' F' => by
        obtain ⟨h1, h2⟩ := update_sub_two hn hi
        exact ih _ h1 _ h2 (h1.trans hnN) t' F' rfl) t
    by_cases hnd : n = P.colour
    · subst hnd
      exact hN hnN hturn t F
    · obtain ⟨i, hi⟩ := ne_iff.1 hnd
      refine markedPairing_eq_zero_of_ne (P := { P with colour := n }) hp hA hS hP t (hturn t)
        (i := i) (fun h => ?_) (fun h => hi (injOn_peripheralValue hA' (hn i) (hd i) h)) (hz i) F
      have h2 := hn i
      rw [theoryColours, if_pos (h.symm ▸ by decide), mem_colours] at h2
      change n i ≤ 1
      omega

/-- **Skeins that act by zero.**  Let the colours of the banded points be colours of the theory, and
let `e` be a central element whose products with the relations of the operator space lie in the
radical.  If the skein `x` acts by zero on the space of the surface with these points, then all the
pairings of `e * x` vanish, for all the colourings of the points by colours of the theory. -/
theorem markedPairing_mul_eq_zero (c : ConnectedComponents ((𝓡 2).boundary S.surface.carrier) → ℕ)
    {d : S.surface.carrier → ℕ} (hd : ∀ i, d (P.interval i 0) = P.colour i)
    (hdp : ∀ i, P.colour i ∈ theoryColours p)
    {e : SkeinAlgebra (S.surface.orientation.restrictOpens (punctured (markedPoints P))) ℂ A}
    (he : ∀ x ∈ QuantumRep.relations (markedOrientation P) A c d,
      e * x ∈ QuantumRep.radical (markedOrientation P) A)
    (hec : e ∈ Subalgebra.center ℂ (SkeinAlgebra (S.surface.orientation.restrictOpens
      (punctured (markedPoints P))) ℂ A))
    {x : SkeinAlgebra (S.surface.orientation.restrictOpens (punctured (markedPoints P))) ℂ A}
    (hx : markedMap P hp hA x = 0) (n : Fin P.count → ℕ) (hn : ∀ i, n i ∈ theoryColours p)
    (t : Test { P with colour := n }) (F) : markedPairing hp hA t F (e * x) = 0 := by
  have hrel : ∀ i y, (pointClass S.surface.orientation A (markedPoints P) (P.interval i 0) -
      algebraMap ℂ _ (peripheralValue (A : ℂ) (P.colour i))) * (e * y) ∈
        QuantumRep.radical (markedOrientation P) A := fun i y => by
    rw [← mul_assoc, Subalgebra.mem_center_iff.1 hec, mul_assoc]
    refine he _ ?_
    rw [relations_eq _ A hS (finite_markedPoints P), ← hd]
    exact Submodule.mem_sup_right (Submodule.mem_iSup_of_mem (P.interval i 0)
      (Submodule.mem_iSup_of_mem ⟨i, rfl⟩ ⟨y, rfl⟩))
  refine markedPairing_eq_zero hp hA hS hP (fun i => hrel i x) hdp (fun _ _ t F => ?_) n hn
    (Nat.lt_succ_self _) t F
  obtain ⟨Y, hY⟩ := exists_markedPairing_mul_eq hp hA t (z := e) fun F hF =>
    pairing_eq_zero_of_hasTurnback hp hA hF (fun i hi t' F' => by
      obtain ⟨h1, h2⟩ := update_sub_two hdp hi
      exact markedPairing_eq_zero hp hA hS hP (z := e) (fun i => by simpa using hrel i 1) hdp
        (fun h => (lt_irrefl _ h).elim) _ h2 h1 t' F') t
  rw [hY, hx, LinearMap.zero_apply, map_zero]

end

end FurtherNotions.JointFaithful
