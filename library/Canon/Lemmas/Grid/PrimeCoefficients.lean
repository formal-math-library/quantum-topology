/-
Lemmas only: grid homology modulo a number vanishes where two integral groups vanish.
-/
import Canon.Grid.SignAssignment
import Canon.Lemmas.Grid.BlockedBoundary
import Canon.Lemmas.Grid.SignedCountOp
import Mathlib.Data.ZMod.Basic

/-!
# Grid homology with coefficients modulo a number

A chain modulo `p ≠ 0` lifts to an integral chain.  The boundary of the lift of a cycle is `p`
times a cycle, so if the integral groups of degrees `d` and `d - 1` vanish, the lift can be
corrected to an integral cycle and is a boundary
(`Grid.Diagram.subsingleton_gridHomology_zmod`).  So a nonzero group modulo `p` comes from a
nonzero integral group of the same Alexander grading
(`Grid.Diagram.exists_nontrivial_gridHomology_of_zmod`).
-/

namespace Grid.Diagram

variable {n : ℕ} (G : Diagram n) {p : ℕ}

/-- The reduction of integral chains commutes with the differential. -/
theorem mapRange_gridBoundary_castAddHom (k : Type*) [CommRing k] (S : SignAssignment n)
    (Z : Finset (Fin n)) (w : (Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ ℤ) :
    (G.gridBoundary ℤ S.sign Z w).mapRange (Int.castAddHom k) (map_zero _) =
      G.gridBoundary k S.sign Z (w.mapRange (Int.castAddHom k) (map_zero _)) := by
  classical
  rw [G.gridBoundary_eq ℤ _ Z (S.isSignFunction ℤ), G.gridBoundary_eq k _ Z (S.isSignFunction k)]
  induction w using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg =>
    rw [map_add, Finsupp.mapRange_add (map_add _), hf, hg, Finsupp.mapRange_add (map_add _),
      map_add]
  | single x a =>
    rw [Finsupp.mapRange_single, blockedBoundary_single, blockedBoundary_single,
      Finsupp.mapRange_finsetSum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finsupp.mapRange_single]
    simp

/-- **If the integral groups of degrees `d` and `d - 1` vanish, so does the group of degree `d`
modulo `p`.** -/
theorem subsingleton_gridHomology_zmod [NeZero p] (S : SignAssignment n) (Z : Finset (Fin n))
    {d : ℤ} (s : G.Component → ℚ) (h : Subsingleton (G.gridHomology ℤ S.sign Z d s))
    (h' : Subsingleton (G.gridHomology ℤ S.sign Z (d - 1) s)) :
    Subsingleton (G.gridHomology (ZMod p) S.sign Z d s) := by
  classical
  set red := fun w : (Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ ℤ =>
    w.mapRange (Int.castAddHom (ZMod p)) (map_zero _) with hred
  have hadd : ∀ a b, red (a - b) = red a - red b := fun a b =>
    map_sub (Finsupp.mapRange.addMonoidHom (Int.castAddHom (ZMod p))) a b
  have hzero : ∀ w, red w = 0 → ∀ x, (p : ℤ) ∣ w x := fun w hw x =>
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 (by simpa [red] using congrArg (fun f => f x) hw)
  have hp : (p : ℤ) ≠ 0 := Int.natCast_ne_zero.2 (NeZero.ne p)
  rw [gridHomology, Submodule.Quotient.subsingleton_iff, Submodule.eq_top_iff'] at h h'
  refine Submodule.Quotient.subsingleton_iff.2 (Submodule.eq_top_iff'.2 ?_)
  rintro ⟨v, hv, hvA⟩
  -- an integral lift of the same support
  let w : (Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ ℤ :=
    v.mapRange (fun a => (a.val : ℤ)) (by simp)
  have hw : red w = v := by
    ext x
    simp [red, w]
  have hwA : w ∈ G.gradedPiece ℤ Z d s :=
    (Finsupp.mem_supported' ℤ w).2 fun x hx => by
      simp [w, (Finsupp.mem_supported' (ZMod p) v).1 hvA x hx]
  -- its boundary is a multiple of an integral cycle
  have hdvd : ∀ x, (p : ℤ) ∣ G.gridBoundary ℤ S.sign Z w x := hzero _ (by
    rw [hred]
    simp only
    rw [G.mapRange_gridBoundary_castAddHom (ZMod p) S Z w]
    exact (congrArg _ hw).trans (LinearMap.mem_ker.1 hv))
  let u : (Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ ℤ :=
    (G.gridBoundary ℤ S.sign Z w).mapRange (fun a => a / p) (by simp)
  have hu : (p : ℤ) • u = G.gridBoundary ℤ S.sign Z w := by
    ext x
    simp [u, Int.mul_ediv_cancel' (hdvd x)]
  have huA : u ∈ G.gradedPiece ℤ Z (d - 1) s := by
    refine (Finsupp.mem_supported' ℤ u).2 fun x hx => ?_
    have := (Finsupp.mem_supported' ℤ _).1 (G.gridBoundary_mem_gradedPiece ℤ S.sign Z
      (d := d - 1) (by rwa [sub_add_cancel])) x hx
    simp [u, this]
  have hsq : G.gridBoundary ℤ S.sign Z (G.gridBoundary ℤ S.sign Z w) = 0 := by
    rw [G.gridBoundary_eq ℤ _ Z (S.isSignFunction ℤ)]
    exact LinearMap.congr_fun
      (G.blockedBoundary_comp_blockedBoundary_of_isSignFunction ℤ (S.isSignFunction ℤ) Z) w
  have huker : G.gridBoundary ℤ S.sign Z u = 0 := by
    rw [← hu, map_smul] at hsq
    exact (smul_eq_zero.1 hsq).resolve_left hp
  obtain ⟨t, ht, het⟩ := h' ⟨u, LinearMap.mem_ker.2 huker, huA⟩
  change G.gridBoundary ℤ S.sign Z t = u at het
  rw [sub_add_cancel] at ht
  -- the corrected lift is a boundary
  have hker : G.gridBoundary ℤ S.sign Z (w - (p : ℤ) • t) = 0 := by
    rw [map_sub, map_smul, het, hu, sub_self]
  obtain ⟨q, hq, heq⟩ := h ⟨w - (p : ℤ) • t, LinearMap.mem_ker.2 hker,
    Submodule.sub_mem _ hwA (Submodule.smul_mem _ _ ht)⟩
  change G.gridBoundary ℤ S.sign Z q = w - (p : ℤ) • t at heq
  refine ⟨red q, (Finsupp.mem_supported' (ZMod p) _).2 fun x hx => ?_, ?_⟩
  · simp [red, (Finsupp.mem_supported' ℤ q).1 hq x hx]
  · show G.gridBoundary (ZMod p) S.sign Z (red q) = v
    rw [← G.mapRange_gridBoundary_castAddHom (ZMod p) S Z q, heq]
    show red (w - (p : ℤ) • t) = v
    rw [hadd, hw, sub_eq_self]
    ext x
    simp [red]

/-- **Nonzero grid homology modulo `p` comes from nonzero integral grid homology of the same
Alexander grading.** -/
theorem exists_nontrivial_gridHomology_of_zmod [NeZero p] (S : SignAssignment n)
    (Z : Finset (Fin n)) {d : ℤ} (s : G.Component → ℚ)
    (h : Nontrivial (G.gridHomology (ZMod p) S.sign Z d s)) :
    ∃ e, Nontrivial (G.gridHomology ℤ S.sign Z e s) := by
  by_contra hc
  push Not at hc
  exact not_subsingleton _ (G.subsingleton_gridHomology_zmod (p := p) S Z s (hc d) (hc (d - 1)))

end Grid.Diagram
