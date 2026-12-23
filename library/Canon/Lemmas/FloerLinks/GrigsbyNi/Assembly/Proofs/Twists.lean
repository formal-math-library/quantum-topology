/-
Lemmas only: small bounds of opposite twists from the tops of the grids with the axis.
-/
import Canon.Lemmas.FloerLinks.GrigsbyNi.Assembly.Proofs.Bounds
import Canon.Lemmas.FloerLinks.GrigsbyNi.Assembly.Proofs.Presented
import Canon.Lemmas.FloerLinks.GrigsbyNi.Slice.AxisGrowth
import Canon.Lemmas.FloerLinks.GrigsbyNi.Twisting.FullTwistWord

/-!
# Bounds from a braided form with twists

Let the closed strands turned `N` times be the pushed closed braids of a word followed by `N` full
twists of the cut strands, for every `N`.  Then the grids with the axis present the twisted
closures, their tops read the least bounds, and these add up to `2 (N n + 1) (n - 1)` for some
twist and its opposite.

## Main results

* `FloerLinks.GrigsbyNi.exists_bounds_of_twists`
-/

noncomputable section

open Set Metric Function Knot Braid.ClosedBraid Grid Grid.BraidGrid FloerLinks.Detection
  FloerLinks.GrigsbyNi.Twisting
open scoped Manifold ContDiff Real

namespace FloerLinks.GrigsbyNi

/-- **Bounds from a braided form with twists.** -/
theorem exists_bounds_of_twists {n m : ℕ} (E : StrandFamily n) (hn : 0 < n) (hnm : n ≤ m)
    {w : List (Fin (m - 1) × Bool)}
    (htw : ∀ N : ℤ, ∃ (f : Fin (Braid.ClosedBraid.numCycles E.next) → Fin m)
      (C K L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (Braid.ClosedBraid.numCycles E.next)),
      Braid.IsClosedBraidFrom (w ++ twistWord n m N) f C ∧
        (∀ i t, K i t = Braiding.pushMap ((m : ℝ) - n + 1 / 2) 0 (C i t)) ∧
        Seam.IsTubeLift L (fun j t => Seam.turn N (E.curve 0 (cycleMin E.next j)
          ((Function.minimalPeriod E.next (cycleMin E.next j) : ℝ) / (2 * π) * t))) ∧
        L.AnnularIsotopic K)
    (hcut : ∀ u : List (Fin (m - 1) × Bool), (∀ a ∈ u, a.1.val + 1 < n) →
      ∀ c, ∃ k : Fin m, (k : ℕ) < n ∧ (diagram (w ++ u) (crossings (w ++ u))).comp c =
        (diagram (w ++ u) (crossings (w ++ u))).comp (colIdx (w ++ u) (.left k)))
    (hone : ∀ u : List (Fin (m - 1) × Bool), (∀ a ∈ u, a.1.val + 1 < n) →
      HasOneMarkClass (w ++ u) n)
    {Bd : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (Braid.ClosedBraid.numCycles E.next + 1) → ℕ → Prop}
    (hE2 : ∀ (N : ℤ) (r : Bool) (L), IsTwistedClosure E N r L →
      ∃ (P : LayeredPresentation L) (a : ℕ),
        Bd L a ∧ (a : ℤ) ≤ P.doubleGrading - (Braid.ClosedBraid.numCycles E.next + 1 : ℕ))
    (hM : ∀ (N : ℤ) (r : Bool) (L), IsTwistedClosure E N r L → ∀ a, Bd L a →
      ∀ P : LayeredPresentation L,
        P.doubleGrading ≤ a + (Braid.ClosedBraid.numCycles E.next + 1 : ℕ))
    (hgrow : ∀ (N N' : ℤ) (r r' : Bool) (L L'), IsTwistedClosure E N r L →
      IsTwistedClosure E N' r' L' → ∀ a : ℕ, Bd L a → Bd L'
        (a + ((n : ℤ) * N' + (bif r' then -1 else 1) -
          ((n : ℤ) * N + (bif r then -1 else 1))).natAbs * (n - 1))) :
    ∃ N a b : ℕ, (∀ L, IsTwistedClosure E N false L → Bd L a) ∧
      (∀ L, IsTwistedClosure E (-(N : ℤ)) true L → Bd L b) ∧
      (a : ℤ) + b ≤ 2 * ((N * n + 1 : ℕ) : ℤ) * ((n : ℤ) - 1) := by
  have hgrid : ∀ (N : ℤ) (r : Bool), ∃ L, IsTwistedClosure E N r L ∧
      (axisDiagram (w ++ twistWord n m N) hnm (crossings _) (!r)).Presents L := fun N r => by
    obtain ⟨f, C, K, L, hC, hK, hL, hiso⟩ := htw N
    exact exists_isTwistedClosure_presents E N r hn hnm hC hK hL hiso
  refine exists_bounds_of_tops E (fun N r => (hgrid N r).imp fun _ h => h.1) hE2 hM hgrow
    fun x hx htop => ?_
  have hgrowth : ∀ N N' r r', (x N' r' : ℤ) ≤ x N r + |((n : ℤ) * N' +
      if r' then -1 else 1) - ((n : ℤ) * N + if r then -1 else 1)| * ((n : ℤ) - 1) :=
    fun N N' r r' => by
      have h := Int.ofNat_le.2 (hx N N' r r')
      rw [Nat.cast_add, Nat.cast_mul, Int.natCast_natAbs, Nat.cast_sub hn, Nat.cast_one] at h
      simpa only [Bool.cond_eq_ite] using h
  have htops : ∀ N r, ∃ g, 2 * g = (x N r : ℤ) + Fintype.card
        (axisDiagram (w ++ twistWord n m N) hnm (crossings _) (!r)).Component ∧
      ∀ S, (axisDiagram (w ++ twistWord n m N) hnm (crossings _) (!r)).IsTopTotalGrading ℚ
        (SignAssignment.sign S) Finset.univ g := fun N r => by
    obtain ⟨L, hL, hG⟩ := hgrid N r
    obtain ⟨S⟩ := nonempty_signAssignment (size (w ++ twistWord n m N) + 2)
    obtain ⟨g, -, hgx⟩ := htop N r _ ⟨L, hL, hG⟩ ℚ S
    refine ⟨g, by rw [hG.card_eq]; exact hgx, fun S' => ?_⟩
    obtain ⟨g', hg', hgx'⟩ := htop N r _ ⟨L, hL, hG⟩ ℚ S'
    obtain rfl : g = g' := by omega
    exact hg'
  obtain ⟨N₀, hN₀⟩ := exists_forall_axisTop_add_eq (hnm := hnm) hn hcut hone (twistWord n m)
    (fun N a ha => val_lt_of_mem_twistWord ha)
    (fun N => by rw [toAdd_exponentSum_twistWord hnm, mul_assoc]) (fun N r => (x N r : ℤ))
    hgrowth htops
  refine ⟨N₀, ?_⟩
  have h := hN₀ N₀ le_rfl
  push_cast at h ⊢
  linarith

end FloerLinks.GrigsbyNi

end
