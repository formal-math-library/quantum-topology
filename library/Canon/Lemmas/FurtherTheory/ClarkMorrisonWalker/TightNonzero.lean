/-
Smoothings with potentials, and closed surfaces with dots that do not vanish.
-/
import Canon.Lemmas.ClarkMorrisonWalker.ClosedSpan
import Canon.Lemmas.ClarkMorrisonWalker.ColouredSurfaces
import Canon.Lemmas.ClarkMorrisonWalker.FaithfulScalars
import Canon.Lemmas.ClarkMorrisonWalker.PairCancel
import Canon.Lemmas.FurtherTheory.ClarkMorrisonWalker.CircleFlux
import Canon.Lemmas.FurtherTheory.ClarkMorrisonWalker.Tight

/-!
# Smoothings with potentials

The marks of a smoothing with a potential cancel in pairs, as those of the smoothings of states do.
A closed surface of degree zero with dots on all its components is spheres with one dot each, an odd
multiple of the empty surface, so that no multiple of it vanishes over the Gaussian integers at
`ω = i`.

## Main definitions and results

* `ClarkMorrisonWalker.PairCancel.HasPotential`
* `ClarkMorrisonWalker.DisCob.eq_zero_of_smul_closed`
-/

noncomputable section

namespace ClarkMorrisonWalker

open CategoryTheory Sum

variable {S T U : DisorientedSmoothing}

namespace DisorientedSurface

/-- Every component has a region with a dot. -/
def IsDotted (Y : DisorientedSurface S T) : Prop := ∀ k, ∃ r, Y.compOf r = k ∧ Y.dots r ≠ 0

variable {f : DisorientedSurface S T} {g : DisorientedSurface T U}

/-- A region has a dot if one of its pieces has. -/
theorem dots_comp_ne_zero {x : f.Region ⊕ g.Region} (h : Sum.elim f.dots g.dots x ≠ 0) :
    (f.comp g).dots (Quot.mk _ x) ≠ 0 := by
  classical
  let _ : Fintype (f.Region ⊕ g.Region) := Fintype.ofFinite _
  intro h0
  have h1 : fiberSum (Sum.elim f.dots g.dots) (Quot.mk _) (Quot.mk (f.RegionJoined g) x) = 0 := h0
  rw [fiberSum, finsum_eq_sum_of_fintype, Finset.sum_eq_zero_iff] at h1
  exact h (by simpa using h1 x (Finset.mem_univ _))

/-- Dots below are enough if every component above meets the middle. -/
theorem IsDotted.comp (hf : f.IsDotted) (hg : Function.Surjective g.lowerComp) :
    (f.comp g).IsDotted := by
  intro k
  obtain ⟨k, rfl⟩ := (f.componentComp g).symm.surjective k
  obtain ⟨j, rfl⟩ : ∃ j, Quot.mk _ (inl j) = k := by
    induction k using Quot.ind with | mk k => ?_
    rcases k with k | k
    · exact ⟨k, rfl⟩
    · obtain ⟨c, rfl⟩ := hg k
      exact ⟨f.upperComp c, Quot.sound ⟨c, rfl, rfl⟩⟩
  obtain ⟨r, rfl, hr⟩ := hf j
  exact ⟨Quot.mk _ (inl r), rfl, dots_comp_ne_zero (x := inl r) hr⟩

/-- Dots above are enough if every component below meets the middle. -/
theorem IsDotted.comp_left (hg : g.IsDotted) (hf : Function.Surjective f.upperComp) :
    (f.comp g).IsDotted := by
  intro k
  obtain ⟨k, rfl⟩ := (f.componentComp g).symm.surjective k
  obtain ⟨j, rfl⟩ : ∃ j, Quot.mk _ (inr j) = k := by
    induction k using Quot.ind with | mk k => ?_
    rcases k with k | k
    · obtain ⟨c, rfl⟩ := hf k
      exact ⟨g.lowerComp c, (Quot.sound ⟨c, rfl, rfl⟩).symm⟩
    · exact ⟨k, rfl⟩
  obtain ⟨r, rfl, hr⟩ := hg j
  exact ⟨Quot.mk _ (inr r), rfl, dots_comp_ne_zero (x := inr r) hr⟩

/-- A closed surface of degree zero with a dot on every component is spheres with one dot each. -/
theorem IsDotted.closedWeight_eq_one
    {Z : DisorientedSurface DisorientedSmoothing.empty DisorientedSmoothing.empty}
    (hZ : Z.IsDotted) (hdeg : Z.degree = 0) : Z.closedWeight = 1 := by
  classical
  let _ : Fintype Z.Region := Fintype.ofFinite _
  let _ : Fintype Z.Component := Fintype.ofFinite _
  have h₁ : ∀ k, 1 ≤ Z.dotsOn k := fun k => Nat.one_le_iff_ne_zero.2 fun h => by
    obtain ⟨r, hr, hd⟩ := hZ k
    rw [dotsOn, fiberSum, finsum_eq_sum_of_fintype, Finset.sum_eq_zero_iff] at h
    exact hd (by simpa [hr] using h r (Finset.mem_univ _))
  have h₂ : ∑ r, Z.dots r = ∑ k, Z.dotsOn k := by
    rw [← finsum_eq_sum_of_fintype, ← finsum_eq_sum_of_fintype]
    exact (finsum_fiberSum Z.dots Z.compOf).symm
  have h₃ := Z.eulerChar_add_le
  have h₄ : Z.eulerChar = 2 * ((∑ k, Z.dotsOn k : ℕ) : ℤ) := by
    rw [degree, finsum_eq_sum_of_fintype, ← Nat.cast_sum, h₂] at hdeg
    omega
  have h₅ : ∑ k : Z.Component, 1 ≤ ∑ k, Z.dotsOn k := Finset.sum_le_sum fun k _ => h₁ k
  have h₆ : ∑ k : Z.Component, 1 = ∑ k, Z.dotsOn k := by
    refine le_antisymm h₅ ?_
    rw [Nat.card_eq_fintype_card (α := Z.Component)] at h₃
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
    omega
  refine if_pos ⟨?_, fun k => ?_⟩
  · rw [h₄, ← h₆, Nat.card_eq_fintype_card]
    simp
  · exact ((Finset.sum_eq_sum_iff_of_le fun k _ => h₁ k).1 h₆ k (Finset.mem_univ _)).symm

end DisorientedSurface

namespace PairCancel

open DisorientedSurface SeamTurn

variable (x : S.Source × Bool) (hx : (S.interval x).2 = x.2)

/-- Functions of the regions with one value beside the seam of the pair take all their values at
the circles and the sides of the marks that stay. -/
theorem exists_rest {K : Type} (F : S.Circle ⊕ Merged x → K)
    (hF : F (inr (merge x x)) = F (inr (merge x (sourceSide x)))) (r : S.Circle ⊕ Merged x) :
    (∃ c : (cancel x hx).Circle,
        F (Sum.elim inl (fun _ => inr (merge x (sourceSide x))) c) = F r) ∨
      ∃ (s : (cancel x hx).Source) (i : Bool), F (inr (merge x (s.1, i))) = F r := by
  rcases r with c | y
  · exact .inl ⟨inl c, rfl⟩
  by_cases h : y.1.1 = x.1
  · have hy : F (inr (merge x (sourceSide x))) = F (inr y) := by
      by_cases hxy : y.1 = x
      · rw [← hF]
        exact congrArg (F ∘ inr) (Subtype.ext ((merge_self_val x hx).trans hxy.symm))
      · rw [eq_merge_sourceSide x hxy h]
    by_cases hB : sinkSide x = sourceSide x
    · exact .inl ⟨inr ⟨(), hB⟩, hy⟩
    · refine .inr ⟨⟨(sinkSide x).1, sinkSide_fst_ne x hx hB⟩, (sinkSide x).2, ?_⟩
      exact (congrArg (F ∘ inr) (merge_sinkSide x)).trans hy
  · exact .inr ⟨⟨y.1.1, h⟩, y.1.2, congrArg (F ∘ inr) (merge_val x y)⟩

/-- Every component of the cap meets both ends. -/
theorem connects_cap : (cap x hx).Connects := by
  let Y := cap x hx
  have side : ∀ (z : Y.Seam) (i : Bool), Y.seamComp z = Y.compOf (inr (merge x (stripOf z.1 i))) :=
    fun z i => (Y.compOf_side z i).symm
  refine ⟨Quot.ind fun r => ?_, Quot.ind fun r => ?_⟩
  · rcases r with c | y
    · exact ⟨Quot.mk _ (inl c), rfl⟩
    · exact ⟨Quot.mk _ (inr (inl y.1.1)), (side _ y.1.2).trans (congrArg (Y.compOf ∘ inr)
        ((merge_lowerSeam x hx (inl y.1.1) y.1.2).trans (merge_val x y)))⟩
  · let z : Y.Seam := ⟨inl x.1, inl_ne_inr⟩
    rcases exists_rest x hx Y.compOf ((side z x.2).symm.trans (side z !x.2)) r with
      ⟨c, hc⟩ | ⟨s, i, hs⟩
    · exact ⟨Quot.mk _ (inl c), Eq.trans (by rcases c with c | c <;> rfl) hc⟩
    · exact ⟨Quot.mk _ (inr (inl s)), (side _ i).trans hs⟩

/-- Every component of the cup meets both ends. -/
theorem connects_cup : (cup x hx).Connects := by
  let Y := cup x hx
  have side : ∀ (z : Y.Seam) (i : Bool), Y.seamComp z = Y.compOf (inr (merge x (stripOf z.1 i))) :=
    fun z i => (Y.compOf_side z i).symm
  refine ⟨Quot.ind fun r => ?_, Quot.ind fun r => ?_⟩
  · let z : Y.Seam := ⟨inr (snk x), inr_ne_inl⟩
    have h₁ : stripOf (inr (snk x)) x.2 = x := interval_symm_snk x hx
    have h₂ : merge x (stripOf (inr (snk x)) !x.2) = merge x (sourceSide x) := merge_sinkSide x
    rcases exists_rest x hx Y.compOf (by rw [← h₂, ← side z, side z x.2, h₁]) r with
      ⟨c, hc⟩ | ⟨s, i, hs⟩
    · exact ⟨Quot.mk _ (inl c), Eq.trans (by rcases c with c | c <;> rfl) hc⟩
    · exact ⟨Quot.mk _ (inr (inl s)), (side _ i).trans hs⟩
  · rcases r with c | y
    · exact ⟨Quot.mk _ (inl c), rfl⟩
    · exact ⟨Quot.mk _ (inr (inl y.1.1)), (side _ y.1.2).trans (congrArg (Y.compOf ∘ inr)
        ((merge_upperSeam x hx (inl y.1.1) y.1.2).trans (merge_val x y)))⟩

/-- The cap has Euler characteristic zero. -/
theorem eulerChar_cap : (cap x hx).eulerChar = 0 := by
  have h := degree_cap x hx
  rwa [degree, show (∑ᶠ r, ((cap x hx).dots r : ℤ)) = 0 from
    finsum_eq_zero_of_forall_eq_zero fun _ => rfl, mul_zero, sub_zero] at h

/-- The cup has Euler characteristic zero. -/
theorem eulerChar_cup : (cup x hx).eulerChar = 0 := by
  refine Eq.trans ?_ (eulerChar_cap x hx)
  rw [eulerChar, eulerChar, natCard_entry, natCard_entry, S.natCard_source,
    (cancel x hx).natCard_source, add_comm]
  rfl

/-- The sides of the marks have potentials: one higher on one side of each mark and constant along
each interval. -/
def HasPotential (S : DisorientedSmoothing) : Prop :=
  ∃ v : S.Mark × Bool → ℚ, (∀ m, v (m, true) = v (m, false) + 1) ∧
    ∀ y, v (inl y.1, y.2) = v (inr (S.interval y).1, (S.interval y).2)

/-- The highest side lies on an interval whose marks cancel. -/
theorem HasPotential.exists_interval (hS : HasPotential S) [Nonempty S.Source] :
    ∃ x, (S.interval x).2 = x.2 := by
  obtain ⟨v, hv, hi⟩ := hS
  obtain ⟨m, hm⟩ := Finite.exists_max fun m : S.Mark => v (m, true)
  have top : ∀ m' b, v (m', b) = v (m, true) → b = true := fun m' b h => by
    by_contra hb
    have h₁ := hm m'
    rw [Bool.eq_false_of_not_eq_true hb] at h
    rw [hv m'] at h₁
    linarith
  rcases m with s | t
  · exact ⟨(s, true), top _ _ (hi (s, true)).symm⟩
  · refine ⟨S.interval.symm (t, true), ?_⟩
    have h := hi (S.interval.symm (t, true))
    rw [Equiv.apply_symm_apply] at h ⊢
    exact (top _ _ h).symm

include hx in
/-- The potential restricts to the smoothing without the pair. -/
theorem HasPotential.cancel (hS : HasPotential S) : HasPotential (cancel x hx) := by
  obtain ⟨v, hv, hi⟩ := hS
  refine ⟨fun q => v (markOf x hx q.1, q.2), fun m => hv _, fun y => ?_⟩
  show v (inl y.1.1, y.2) = v (inr (toSink x (y.1.1, y.2)).1, (toSink x (y.1.1, y.2)).2)
  unfold toSink
  split_ifs with h
  · have e := eq_sinkSide x hx (y := (y.1.1, y.2)) y.1.2 h
    have h₁ := hi x
    rw [hx] at h₁
    have h₂ : v (inl x.1, !x.2) = v (inr (snk x), !x.2) := by
      have h₃ := hv (inl x.1)
      have h₄ := hv (inr (snk x))
      cases hb : x.2 <;> rw [hb] at h₁ <;> simp only [Bool.not_true, Bool.not_false] <;>
        (change v (inl x.1, _) = v (inr (snk x), _) at h₁) <;> linarith
    rw [hi (y.1.1, y.2), e, Equiv.apply_symm_apply, ← hi (sourceSide x)]
    exact h₂.symm
  · exact hi (y.1.1, y.2)

end PairCancel

namespace DisCob

open DisorientedSurface DottedDiscs PairCancel

/-- No multiple of spheres with one dot each vanishes. -/
theorem eq_zero_of_smul_closed
    {Z : DisorientedSurface DisorientedSmoothing.empty DisorientedSmoothing.empty}
    (hZ : Z.closedWeight = 1) {c : GaussianInt}
    (h : c • (ofSurface Z : (of _ : DisCob GaussianInt gaussianI) ⟶ of _) = 0) : c = 0 := by
  let _ : Algebra GaussianInt (ZMod 2) := gaussianModTwo.toAlgebra
  obtain ⟨z, hz⟩ := exists_eq_smul_id (R := GaussianInt) (ω := gaussianI) (ofSurface Z)
  have hz₀ : z ≠ 0 := by
    rintro rfl
    refine ofCobordism_notMem_ofDegree gaussianI one_ne_zero (DisorientedCobordism.mk Z) hZ ?_
    rw [show ofCobordism (DisorientedCobordism.mk Z) = 0 from hz.trans (zero_smul _ _)]
    exact Submodule.zero_mem _
  rw [hz, smul_smul, smul_id_empty_eq_zero_iff] at h
  exact (mul_eq_zero.1 h).resolve_right hz₀

/-- Without marks the circles are those without marks. -/
theorem natCard_endCycle [IsEmpty S.Source] [IsEmpty S.Sink] :
    Nat.card S.EndCycle = Nat.card S.Circle :=
  Nat.card_congr ⟨Quot.lift (Sum.elim id (Sum.elim isEmptyElim isEmptyElim))
      fun _ _ h => isEmptyElim h.choose.1,
    fun c => Quot.mk _ (inl c), Quot.ind fun p => by
      rcases p with c | s | t
      exacts [rfl, isEmptyElim s, isEmptyElim t], fun _ => rfl⟩

end DisCob

end ClarkMorrisonWalker

end
