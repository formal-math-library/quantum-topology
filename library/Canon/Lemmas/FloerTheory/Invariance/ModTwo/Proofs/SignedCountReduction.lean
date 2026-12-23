/-
The signed counts of a regular path reduce modulo two to the counts of discs.
-/
import Canon.Lemmas.FloerApplications.Signs.Marked.Proofs.SystemChange
import Canon.Lemmas.FloerApplications.Signs.Proofs.DiskSignUnit
import Canon.Lemmas.FloerTheory.HFInvariance.PointedMatching
import Canon.Lemmas.FloerAnalysis.Flavours.Proofs.PlusRelation
import Canon.Lemmas.FloerAnalysis.Flavours.Proofs.RegularLevels
import Canon.Lemmas.FloerAnalysis.Flavours.Proofs.SpinChain

/-!
# Signed counts modulo two

At a regular path every orbit of index one has a sign, which is odd, so the signed number of the
orbits of each multiplicity reduces modulo two to their number (Ozsváth and Szabó, *Holomorphic
disks and topological invariants for closed three-manifolds*, Section 4.1).

## Main results

* `FloerTheory.ModTwo.intCast_weightCount`: signs reduce to the number of points.
* `FloerTheory.ModTwo.intCast_tamedCount`: the counts of the complexes.
-/

open scoped Manifold ContDiff ENNReal
open Set HeegaardFloer FloerAnalysis FloerAnalysis.Degeneration FloerAnalysis.FlavourLevels

noncomputable section

namespace FloerTheory.ModTwo

/-- A weighted count with finitely many points of weight `1` or `-1` is their number modulo two. -/
theorem intCast_weightCount {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
    [Nonempty S] {d : ℕ} {α β : Fin d → Circle → S} {A : Gen α β → Gen α β → Type*}
    {f : ∀ x y, A x y → Cls α β x y} {w : ∀ x y, A x y → ℤ} {z : S} {x y : Gen α β} {n : ℤ}
    [Finite (DiscLevels.Counted f z x y n)]
    (hw : ∀ a : DiscLevels.Counted f z x y n, w x y a.1 = 1 ∨ w x y a.1 = -1) :
    ((DiscLevels.weightCount f w z x y n : ℤ) : ZMod 2) =
      Nat.card (DiscLevels.Counted f z x y n) := by
  have := Fintype.ofFinite (DiscLevels.Counted f z x y n)
  rw [DiscLevels.weightCount, finsum_eq_sum_of_fintype, Int.cast_sum,
    Finset.sum_congr rfl (g := fun _ => (1 : ZMod 2)) fun a _ => ?_, Finset.sum_const,
    nsmul_one, Finset.card_univ, Nat.card_eq_fintype_card]
  rcases hw a with e | e <;> rw [e] <;> decide

/-- A map that is not constant misses each point somewhere. -/
theorem exists_ne_const {α β : Type*} {u : α → β} {c : β} (h : ∃ z z', u z ≠ u z') :
    ∃ z, u z ≠ c := by
  obtain ⟨z, z', hz⟩ := h
  by_contra! hc
  exact hz (by rw [hc z, hc z'])

/-- **Signed counts reduce to the counts of discs** at a regular path, for every system. -/
theorem intCast_tamedCount {D : PointedDiagram} (hk : D.k = 1) {A : AnalyticData D}
    {J : PlusPath D} (hJ : IsPlusRegular A J) {S : Set D.Generator} (hS : HasDomainAntichain D S)
    (õ : TamedOrientations D) (m : Fin D.k) (a b : S) (n : ℤ) :
    (tamedCount õ m J S a b n : ZMod 2) = setCount D m J S a b n := by
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  obtain ⟨hJp, hreg⟩ := hJ
  obtain ⟨l, w, hw⟩ := A.exists_range_eq_marked
  rcases lt_or_ge n 0 with hn | hn
  · rw [setCount_of_neg m J S a b n hn]
    refine (congrArg _ (DiscLevels.weightCount_of_neg (fun x y t k hk' => ?_) _ _ hn)).trans
      Int.cast_zero
    obtain ⟨-, u, hu, -⟩ := t.2
    exact GLUA.isClassMultiplicity_nonneg A.toNearlySymmetricData hJp hu (D.w_notMem m) hk'
  have hfin := A.finite_levelDisc (by norm_num) ENNReal.ofNat_ne_top hJp hreg hk m hw hS a.2 b.2 n
  rw [setCount, DiscLevels.levelCount_eq_natCard D.isCurveFamily_lower D.isCurveFamily_upper
    D.crosses (D.w_notMem m) hn hfin]
  refine intCast_weightCount fun t => ?_
  obtain ⟨⟨⟨φ, hφ⟩, O, hO⟩, hn'⟩ := t
  exact FarFloer.Signs.diskSign_eq_one_or_of_isRegularDisc A (by norm_num) ENNReal.ofNat_ne_top
      (fun _ hK => FarFloer.Signs.isTamedPath_of_isPath (A := A) hK) õ hJp hφ
      (fun u hu => hreg _ _ φ u hu (exists_ne_const (GLUA.exists_ne_of_isMaslovIndex
        D.isCurveFamily_lower D.isCurveFamily_upper D.crosses a.1.2 hφ one_ne_zero hu.2.choose
          hu.2.choose_spec.1)))
      hO

end FloerTheory.ModTwo

end
