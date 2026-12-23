/-
One more perturbation of a pair of links of a cube.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Walls.JoinedTerms
import Canon.Lemmas.FurtherProofs.Orbifold.Walls.WallSlices
import Canon.Lemmas.FurtherProofs.SingularCube.PairChoices

/-!
# One more perturbation of a pair of links

The terms of the family between two links of a cube only depend on the perturbations of the pairs of
links in between.  The perturbation of both links themselves is added to the terms of the family
without it.

## Main results

* `FurtherProofs.Orbifold.Passage.HasCubeTerms.congr`: the perturbations which count.
* `FurtherProofs.Orbifold.Passage.HasCubeTerms.term_eq_add`: **one more perturbation**.
-/

open scoped Manifold
open Set
open SingularInstanton (differing)

noncomputable section

namespace FurtherProofs.Orbifold

open SingularCube

/-- The values are linear in the coefficients. -/
theorem TermSpace.value_add_smul {N : SliceDatum (𝓡 3)} (V : TermSpace N) {B}
    (hB : N.bundle.IsConnection B) (y : N.Slice) (c a b : ℝ) (x x' : SumSpace) :
    V.value (a + c * b) (x + c • x') B y = V.value a x B y + c • V.value b x' B y := by
  obtain ⟨_, hC⟩ := V.exists_hasSum ‖x‖₊
  obtain ⟨_, hC'⟩ := V.exists_hasSum ‖x'‖₊
  obtain ⟨S, -, hS⟩ := hC x le_rfl
  obtain ⟨S', -, hS'⟩ := hC' x' le_rfl
  have h1 := (hS B hB y).add ((hS' B hB y).const_smul c)
  have h2 : HasSum (fun k => ((x + c • x') k / V.weight k) • (V.term k).toFun B y)
      (S.toFun B y + c • S'.toFun B y) := by
    convert h1 using 2 with k
    rw [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_div, add_smul,
      mul_div_assoc, mul_smul]
  rw [value, value, value, h2.tsum_eq, (hS B hB y).tsum_eq, (hS' B hB y).tsum_eq]
  module

variable {n m : ℕ} {M : Type} [TopologicalSpace M]
  [OrbifoldSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) M] {T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M 4}
  {F : QuaternionBundle T} {r : ℝ} {S : (Fin n → Fin (m + 2)) → FloerSlice}
  {B : Set (Fin n → Fin (m + 2))} {K : ∀ v : B, Wall F (S v).datum r} {t : M → ℝ} {g : ℝ × ℝ → ℝ}
  {q : (Fin n → Fin (m + 2)) → M → ℝ} {R : ℝ} {v u : B} {V : ∀ s : B, TermSpace (S s).datum}
  {d d' : (Fin n → Fin 2) → (Fin n → Fin 2) → PairTerm n}

namespace IsClockCube

variable (h : IsClockCube t g q K)
include h

theorem resolution_inj : resolution v.1 = resolution u.1 ↔ v = u :=
  ⟨fun h1 => Subtype.ext (((resolution_le_iff (h.le_one v.2)).1 h1.le).antisymm
    ((resolution_le_iff (h.le_one u.2)).1 h1.ge)), fun h1 => h1 ▸ rfl⟩

theorem resolution_lt (huv : u < v) : resolution u.1 < resolution v.1 :=
  (resolution_mono huv.le).lt_of_ne fun h1 => huv.ne (h.resolution_inj.1 h1)

/-- The changes between two links are the pieces between their vertices. -/
theorem mem_changes_iff (huv : u < v) {x : Fin n × Fin (m + 1)} :
    x ∈ changes v.1 u.1 ↔ x.2 = 0 ∧ x.1 ∈ differing (resolution v.1) (resolution u.1) := by
  refine ⟨fun hx => ?_, fun ⟨h1, h2⟩ => ?_⟩
  · obtain ⟨h1, h2⟩ := mem_changes.1 hx
    have h3 := h.le_one v.2 x.1
    refine ⟨Fin.ext (show (x.2 : ℕ) = 0 by omega), mem_differing.2 ?_⟩
    simp only [resolution, ne_eq, Fin.ext_iff, Fin.val_zero]
    split_ifs <;> simp <;> omega
  · rw [← Prod.mk.eta (p := x), h1]
    exact mem_changes_of_mem_differing huv.le h2

/-- The times of the changes are those of the pieces. -/
theorem part_lastPieces (huv : u < v) (l : Times (changes v.1 u.1)) :
    part (changes v.1 u.1) (fun x => lastPieces l.1 x.1) = l := by
  refine (part_congr (c := 0) fun x hx => ?_).trans (part_coe l)
  rw [lastPieces, ← ((h.mem_changes_iff huv).1 hx).1, add_zero]

end IsClockCube

namespace Passage.HasCubeTerms

variable [T2Space M] [MeasurableSpace M] [BorelSpace M] {p : Passage (K v) (K u)}
  {P P' : Family p.bundle (Times (changes v.1 u.1))}

/-- The terms only depend on the perturbations of the pairs between both links. -/
theorem congr (h : p.HasCubeTerms R V d P)
    (hd : ∀ s r, resolution u.1 ≤ r → r < s → s ≤ resolution v.1 → d' s r = d s r) :
    p.HasCubeTerms R V d' P where
  term_eq hu hv l hl A hA q y hq hq' := (h.term_eq hu hv hl hA hq hq').trans (by
    rw [pairSum_eq_of_forall (resolution_mono hu) (resolution_mono hv) hd])
  term_eq_zero := h.term_eq_zero

/-- **The perturbation of both links** is added to the terms. -/
theorem term_eq_add (h : IsClockCube t g q K) (hr : 0 < r) (huv : u < v)
    (hP : p.HasCubeTerms R V d P) (hP' : p.HasCubeTerms R V d' P')
    (hd : ∀ s r, resolution u.1 ≤ r → r < s → s ≤ resolution v.1 →
      ¬(s = resolution v.1 ∧ r = resolution u.1) → d' s r = d s r)
    (h0 : d (resolution v.1) (resolution u.1) = 0) {D : Perturbation p.bundle}
    (hD : p.IsPairTerm V v u (d' (resolution v.1) (resolution u.1)).before
      (d' (resolution v.1) (resolution u.1)).after D) (l) {A} (hA : p.bundle.IsConnection A) :
    P'.term l A = P.term l A +
      (d' (resolution v.1) (resolution u.1)).coefficient (lastPieces l.1) • D.toFun A := by
  have huv' := h.resolution_lt huv
  -- the perturbation of both links vanishes off both collars
  have hD0 {x : p.part} (hv : r + 4 ≤ |(K v).place x|) (hu : r + 4 ≤ |(K u).place x|) :
      D.toFun A x = 0 := D.eq_zero fun hx => by
    rcases hD.isInside.support_subset hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hv.not_gt (abs_lt.2 ⟨by linarith, by linarith⟩)
    · exact hu.not_gt (abs_lt.2 ⟨by linarith, by linarith⟩)
  funext x
  rw [Pi.add_apply, Pi.smul_apply]
  by_cases hx : ∃ s : B, u ≤ s ∧ s ≤ v ∧ cylinderWeight R (resolution v.1) (resolution s.1)
      (resolution u.1) (lastPieces l.1) ≠ 0 ∧ |(K s).place x| < r + 4
  · obtain ⟨s, hus, hsv, hw, hs⟩ := hx
    obtain ⟨⟨a, y⟩, ha, hax⟩ : ∃ z ∈ (K s).map.source, (K s).map z = x :=
      ⟨_, (K s).map.map_target ((K s).mem_target_iff.2 hs),
        (K s).map.right_inv ((K s).mem_target_iff.2 hs)⟩
    have ha' : |a| < r + 4 := by rwa [← hax, (K s).place_map ha] at hs
    have hx' : (K s).map (a, y) ∈ p.part := hax ▸ x.2
    obtain rfl : ⟨(K s).map (a, y), hx'⟩ = x := Subtype.ext hax
    have hB := p.isConnection_wallSlice h hr hus hsv hA hx' ha'
    have hl (c e : ℝ) (x x' : SumSpace) : liftForm ((V s).value e (x + c • x')
        (p.wallSlice s A a) y) = liftForm ((V s).value e x (p.wallSlice s A a) y) +
          c • liftForm ((V s).value 0 x' (p.wallSlice s A a) y) := by
      have h3 := (V s).value_add_smul hB y c e 0 x x'
      rw [mul_zero, add_zero] at h3
      rw [h3]
      ext i : 1
      refine Fin.cases ?_ (fun _ => rfl) i
      exact ((zero_add _).trans (smul_zero c)).symm
    rw [hP'.term_eq hus hsv hw hA hx' ha', hP.term_eq hus hsv hw hA hx' ha']
    rcases hsv.eq_or_lt with rfl | hsv
    · rw [hD.eq_before hA hx' ha', pairSum_eq_add_before hd h0 huv', hl]
    rcases hus.eq_or_lt with rfl | hus
    · rw [hD.eq_after hA hx' ha', pairSum_eq_add_after hd h0 huv', hl]
    have h3 : (K s).map (a, y) ∈ (K s).core := (K s).target_subset ((K s).map.map_source ha)
    have h4 := (h.areApart hsv).le_place_of_mem_core h3
    have h5 := (h.areApart hus).place_le_of_mem_core h3
    rw [pairSum_eq_of_ne hd (h.resolution_lt hus) (h.resolution_lt hsv),
      hD0 (le_abs.2 (.inl (by linarith))) (le_abs.2 (.inr (by linarith))), smul_zero, add_zero]
  · have h1 (s : B) (hus : u ≤ s) (hsv : s ≤ v) (hw : cylinderWeight R (resolution v.1)
        (resolution s.1) (resolution u.1) (lastPieces l.1) ≠ 0) : r + 4 ≤ |(K s).place x| :=
      not_lt.1 fun h1 => hx ⟨s, hus, hsv, hw, h1⟩
    rw [hP'.term_eq_zero hA h1, hP.term_eq_zero hA h1, hD0 (h1 v huv.le le_rfl (by
      rw [cylinderWeight_self_left]; exact one_ne_zero)) (h1 u le_rfl huv.le (by
      rw [cylinderWeight_self_right]; exact one_ne_zero)), smul_zero, add_zero]

end Passage.HasCubeTerms

end FurtherProofs.Orbifold
