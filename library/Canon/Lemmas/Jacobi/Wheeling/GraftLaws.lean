import Canon.Lemmas.Jacobi.Wheeling.LegSpan
import Canon.Lemmas.Jacobi.Wheeling.GraftAt
import Canon.Lemmas.Jacobi.Wheeling.FuseSumJacobi

/-!
# The graft at a plain colour and the mergings of legs

Laws of `Jacobi.TangleSpace.graftAt`, the graft of an element with roots of a plain colour `r`
into the legs of a plain colour `c`, with respect to the sums of all mergings
`Jacobi.TangleSpace.fuseSum` at other colours and to the stacking product.

* A graft commutes with the sum of all mergings at two colours that are neither `c` nor `r`
  (`graftAt_fuseSum`).
* The sum of the grafts at the two colours of a sum of all mergings commutes with it
  (`graftAt_add_graftAt_fuseSum`): this is the Jacobi identity at the merged legs.
* The graft of a central element is a derivation of the product of elements without roots
  (`graftAt_mul`).

The grafted element must have no legs of the colours of the merging, which is expressed with
`Jacobi.TangleSpace.legSpan`.
-/

noncomputable section

namespace Jacobi

namespace TangleSpace

open TangleDiagram

variable {k : Type*} [CommRing k] {S : Type} {κ : S → SiteKind}
  [hκ : Fact (∀ t, κ t = SiteKind.interval ∨ κ t = SiteKind.asterisk)]

/-- The graft of an element without legs of the colour `c`, at `c`, is the sum of all mergings
of the roots into the legs of colour `c` on the product. -/
theorem graftAt_of_noLegs {c r : S} (hc : κ c = SiteKind.asterisk) (hr : κ r = SiteKind.asterisk)
    {G : TangleSpace k κ} (hG : G ∈ legSpan κ (fun n => n c = 0)) (Y : TangleSpace k κ) :
    graftAt κ c r hc hr G Y = fuseSum κ c r hc hr (G * Y) := by
  rw [graftAt_apply, fuseSum_eq_zero_of_mem_legSpan hc hr hG (fun n hn => Or.inr hn), zero_mul,
    sub_zero]

/-- A graft at the colour `c` with roots of colour `r` commutes with the sum of all mergings at
two colours `s`, `q` other than `c` and `r`, when the grafted element has no legs of the colours
`s` and `q`. -/
theorem graftAt_fuseSum {c r s q : S} (hc : κ c = SiteKind.asterisk)
    (hr : κ r = SiteKind.asterisk) (hs : κ s = SiteKind.asterisk) (hq : κ q = SiteKind.asterisk)
    (h1 : c ≠ s) (h2 : c ≠ q) (h3 : r ≠ s) (h4 : r ≠ q)
    {G : TangleSpace k κ} (hG : G ∈ legSpan κ (fun n => n s = 0 ∧ n q = 0))
    (Y : TangleSpace k κ) :
    graftAt κ c r hc hr G (fuseSum κ s q hs hq Y)
      = fuseSum κ s q hs hq (graftAt κ c r hc hr G Y) := by
  have hG' : fuseSum κ c r hc hr G ∈ legSpan κ (fun n => n s = 0 ∧ n q = 0) :=
    fuseSum_mem_legSpan hc hr hG fun n m hn _ hm => by
      rw [hm s (Ne.symm h3), hm q (Ne.symm h4)]; exact hn
  rw [graftAt_apply, graftAt_apply, map_sub, ← fuseSum_mul_of_mem_legSpan_left hs hq hG,
    ← fuseSum_mul_of_mem_legSpan_left hs hq hG', fuseSum_comm hc hr hs hq h1 h2 h3 h4]

/-- The sum of the grafts at the colours `s` and `q`, with roots of a third colour `r`, commutes
with the sum of all mergings of the legs of colour `q` into the legs of colour `s`, when the
grafted element has no legs of the colours `s` and `q`: the Jacobi identity at the merged
legs. -/
theorem graftAt_add_graftAt_fuseSum {s q r : S} (hs : κ s = SiteKind.asterisk)
    (hq : κ q = SiteKind.asterisk) (hr : κ r = SiteKind.asterisk)
    (hsq : s ≠ q) (hsr : s ≠ r) (hqr : q ≠ r)
    {G : TangleSpace k κ} (hG : G ∈ legSpan κ (fun n => n s = 0 ∧ n q = 0))
    (Y : TangleSpace k κ) :
    graftAt κ s r hs hr G (fuseSum κ s q hs hq Y) + graftAt κ q r hq hr G (fuseSum κ s q hs hq Y)
      = fuseSum κ s q hs hq (graftAt κ s r hs hr G Y + graftAt κ q r hq hr G Y) := by
  have hGs : G ∈ legSpan κ (fun n => n s = 0) := legSpan_mono (fun n hn => hn.1) hG
  have hGq : G ∈ legSpan κ (fun n => n q = 0) := legSpan_mono (fun n hn => hn.2) hG
  rw [graftAt_of_noLegs hs hr hGs, graftAt_of_noLegs hq hr hGq, graftAt_of_noLegs hs hr hGs,
    graftAt_of_noLegs hq hr hGq, ← fuseSum_mul_of_mem_legSpan_left hs hq hG,
    fuseSum_jacobi hs hq hr hsq hsr hqr]

/-- The sum of all mergings on a triple product whose outer factors have no legs of the merged
colour: the mergings into the legs of the last factor are those of the product of the last two
factors, multiplied by the first. -/
theorem fuseSum_mul_mul_of_mem_legSpan {s q : S} (hs : κ s = SiteKind.asterisk)
    (hq : κ q = SiteKind.asterisk) {A B : TangleSpace k κ}
    (hA : A ∈ legSpan κ (fun n => n q = 0)) (hB : B ∈ legSpan κ (fun n => n q = 0))
    (X : TangleSpace k κ) :
    fuseSum κ s q hs hq (A * X * B) - fuseSum κ s q hs hq (A * X) * B
      = A * (fuseSum κ s q hs hq (X * B) - fuseSum κ s q hs hq X * B) := by
  refine Submodule.span_induction
    (p := fun A _ => ∀ (B : TangleSpace k κ), B ∈ legSpan κ (fun n => n q = 0) →
      ∀ X : TangleSpace k κ, fuseSum κ s q hs hq (A * X * B) - fuseSum κ s q hs hq (A * X) * B
        = A * (fuseSum κ s q hs hq (X * B) - fuseSum κ s q hs hq X * B)) ?_ ?_ ?_ ?_ hA B hB X
  · rintro _ ⟨Y, hY, rfl⟩ B hB X
    refine Submodule.span_induction
      (p := fun B _ => ∀ X : TangleSpace k κ,
        fuseSum κ s q hs hq (of k κ Y * X * B) - fuseSum κ s q hs hq (of k κ Y * X) * B
          = of k κ Y * (fuseSum κ s q hs hq (X * B) - fuseSum κ s q hs hq X * B)) ?_ ?_ ?_ ?_ hB X
    · rintro _ ⟨Z, hZ, rfl⟩ X
      induction X using induction_on with
      | h0 => simp
      | hof X =>
        exact fuseSum_of_mul_of_mul_of κ s q hs hq Y X Z (List.length_eq_zero_iff.mp hY)
          (List.length_eq_zero_iff.mp hZ)
      | hadd x x' hx hx' =>
        simp only [mul_add, add_mul, map_add] at hx hx' ⊢
        rw [add_sub_add_comm, hx, hx', ← mul_add, add_sub_add_comm]
      | hsmul c x hx =>
        simp only [mul_smul_comm, smul_mul_assoc, map_smul] at hx ⊢
        rw [← smul_sub, hx, ← smul_sub, mul_smul_comm]
    · intro X
      simp
    · intro b b' _ _ hb hb' X
      simp only [mul_add, map_add] at hb hb' ⊢
      rw [add_sub_add_comm, hb, hb', ← mul_add, add_sub_add_comm]
    · intro c b _ hb X
      simp only [mul_smul_comm, map_smul] at hb ⊢
      rw [← smul_sub, hb, ← smul_sub, mul_smul_comm]
  · intro B _ X
    simp
  · intro a a' _ _ ha ha' B hB X
    simp only [add_mul, map_add] at ha ha' ⊢
    rw [add_sub_add_comm, ha B hB X, ha' B hB X]
  · intro c a _ ha B hB X
    simp only [smul_mul_assoc, map_smul] at ha ⊢
    rw [← smul_sub, ha B hB X]

/-- The graft of an element `G` that commutes with `A` is a derivation on the product of two
elements `A`, `B` without roots. -/
theorem graftAt_mul {c r : S} (hc : κ c = SiteKind.asterisk) (hr : κ r = SiteKind.asterisk)
    {G A B : TangleSpace k κ} (hA : A ∈ legSpan κ (fun n => n r = 0))
    (hB : B ∈ legSpan κ (fun n => n r = 0)) (hGA : G * A = A * G) :
    graftAt κ c r hc hr G (A * B)
      = graftAt κ c r hc hr G A * B + A * graftAt κ c r hc hr G B := by
  have key := fuseSum_mul_mul_of_mem_legSpan hc hr hA hB G
  have e1 : G * (A * B) = A * G * B := by rw [← mul_assoc, hGA]
  have e2 : fuseSum κ c r hc hr (A * G * B)
      = fuseSum κ c r hc hr (A * G) * B
        + A * (fuseSum κ c r hc hr (G * B) - fuseSum κ c r hc hr G * B) := by
    rw [← key]; abel
  rw [graftAt_apply, graftAt_apply, graftAt_apply, e1, e2, ← hGA, sub_mul, mul_assoc]
  abel

end TangleSpace

end Jacobi

end
