import Canon.Lemmas.GarsideBaxter.Garside.GluedMeet
import Canon.Lemmas.GarsideBaxter.Garside.Horizontal.Directed

/-!
# The greatest horizontal divisor of an element with elliptic subspace

An element of `[1, c]` whose complement is not horizontal has a subspace on which a coordinate of
a rotation vanishes. The horizontal elements below it then have, in every component, no arc
through a simple on which that coordinate is positive, so they lie below one horizontal element,
and their maximum is the meet with that one.

* `GarsideBaxter.HorizontalSystem.exists_greatest_horizontal`: the greatest horizontal divisor,
  given the meets.
-/

namespace GarsideBaxter

open Module Submodule PreGerm

variable {B : Type*} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} {l : List B}
  (hl : l.Nodup) (hmem : ∀ b, b ∈ l) (hM : M.IsIrreducibleAffine)

namespace HorizontalSystem

variable {H : HorizontalSystem M l}

include hl hmem hM in
/-- An element of the interval that is no complement of a horizontal one has a greatest
horizontal divisor, as soon as it has meets with horizontal elements. -/
theorem exists_greatest_horizontal
    (hA : ∀ a : (coxeterBalanced M.toCoxeterSystem (M.toCoxeterSystem.wordProd l)).belowSet,
      (coxeterBalanced M.toCoxeterSystem (M.toCoxeterSystem.wordProd l)).toPreGerm.rc a ∉
        (H.splitting hl hmem hM).carrier → ∀ b, ∃ d,
      (coxeterBalanced M.toCoxeterSystem (M.toCoxeterSystem.wordProd l)).toPreGerm.Pre d a ∧
      (coxeterBalanced M.toCoxeterSystem (M.toCoxeterSystem.wordProd l)).toPreGerm.Pre d b ∧
      ∀ e, (coxeterBalanced M.toCoxeterSystem (M.toCoxeterSystem.wordProd l)).toPreGerm.Pre e a →
        (coxeterBalanced M.toCoxeterSystem (M.toCoxeterSystem.wordProd l)).toPreGerm.Pre e b →
        (coxeterBalanced M.toCoxeterSystem (M.toCoxeterSystem.wordProd l)).toPreGerm.Pre e d)
    (a : (coxeterBalanced M.toCoxeterSystem (M.toCoxeterSystem.wordProd l)).belowSet)
    (ha : (coxeterBalanced M.toCoxeterSystem (M.toCoxeterSystem.wordProd l)).toPreGerm.rc a ∉
      (H.splitting hl hmem hM).carrier) :
    ∃ h ∈ (H.splitting hl hmem hM).carrier,
      (coxeterBalanced M.toCoxeterSystem (M.toCoxeterSystem.wordProd l)).toPreGerm.Pre h a ∧
      ∀ h' ∈ (H.splitting hl hmem hM).carrier,
        (coxeterBalanced M.toCoxeterSystem (M.toCoxeterSystem.wordProd l)).toPreGerm.Pre h' a →
        (coxeterBalanced M.toCoxeterSystem (M.toCoxeterSystem.wordProd l)).toPreGerm.Pre h' h := by
  set G := (coxeterBalanced M.toCoxeterSystem (M.toCoxeterSystem.wordProd l)).toPreGerm
  have hker := finrank_ker_cartanForm_le_one_of_isIrreducibleAffine hM
  obtain ⟨n, s, hns⟩ := exists_coordAt_eq_zero_of_not_isHorizontalElement hl hmem hM a.2
    fun h => ha (show IsHorizontalElement M l _ by rwa [coe_rc_coxeterBalanced])
  -- in each component a simple outside the zero set
  have hout : ∀ O : H.Orbit, ∃ x ∈ O.1, x ∉ H.zeroSet n s := fun O => by
    obtain ⟨g, hg, hgO⟩ := Finset.mem_image.1 O.2
    have hgO' : g ∈ O.1 := by
      rw [← hgO]
      exact mem_orbit.2 ⟨hg, 0, rfl⟩
    by_cases hz : g ∈ H.zeroSet n s
    · obtain ⟨k, hk⟩ := (H.proper_zeroSet hmem hM hl n s).2 g hz
      exact ⟨_, (O.eq_orbit hgO') ▸ mem_orbit.2 ⟨H.iterate_mem hg k, k, rfl⟩, hk⟩
    · exact ⟨g, hgO', hz⟩
  choose x₀ hx₀ hx₀z using hout
  choose j hj hjO hbound using fun O => exists_bound_of_not_mem_arc hl hmem hM O (hx₀ O)
  -- their product bounds the horizontal divisors
  obtain ⟨z, hz, hzc⟩ := (H.splitting hl hmem hM).combine
    (fun i => i.elim G.one fun O => ⟨j O, (hj O).1⟩) fun i => by
      cases i with
      | none => exact (fixed_none_iff H hl hmem hM).2 rfl
      | some O => exact (fixed_some_iff H hl hmem hM).2 ⟨hj O, hjO O⟩
  obtain ⟨d, hdz, hda, hd⟩ := hA z ((H.splitting hl hmem hM).rc_not_mem hz) a
  obtain ⟨y, hy⟩ := hdz
  refine ⟨d, (H.splitting hl hmem hM).left_mem hy hz, hda, fun h' hh' hh'a => hd h' ?_ hh'a⟩
  refine (PreGerm.Horizontal.pre_iff_comp hh' hz).2 fun i => ?_
  rw [hzc i]
  cases i with
  | none =>
    rw [show (H.splitting hl hmem hM).comp none h' = G.one from rfl]
    exact ⟨G.one, G.one_isMul _⟩
  | some O =>
    obtain ⟨x, hx⟩ := hh'a
    have hle : intervalSpace M (h' : M.Group) ≤ intervalSpace M (a : M.Group) := by
      rw [← hx.1, intervalSpace_mul hl hmem hker (hx.1.symm ▸ a.2) (hx.1.symm ▸ hx.2)]
      exact le_sup_left
    obtain ⟨hc, hcs⟩ := comp_spec (H := H) hmem hl hM hh' O
    have he := H.coe_intervalComp_some hl hmem hM O hh'
    have hlen := hbound O _ hc (hcs.le.trans inf_le_right) fun e k hsub hsum hx₀' =>
      hx₀z O (H.arc_subset_zeroSet (hsub.trans O.subset) (hns _ (hle (hcs.le hsum).1)) hx₀')
    rw [← he] at hlen
    have hmul : ((H.intervalComp (some O) h' : _) : M.Group) *
        (((H.intervalComp (some O) h' : _) : M.Group)⁻¹ * j O) = j O :=
      mul_inv_cancel_left _ _
    exact ⟨⟨_, BalancedInterval.mem_belowSet_of_right
      (a := ((H.intervalComp (some O) h' : _) : M.Group)) (hmul.symm ▸ (hj O).1)
      (hmul.symm ▸ hlen)⟩, hmul, hlen⟩

end HorizontalSystem

end GarsideBaxter
