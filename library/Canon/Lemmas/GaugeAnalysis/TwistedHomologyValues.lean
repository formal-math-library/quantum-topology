/-
Values of the differential and of the homology of twisted instanton data from counts of orbits.
-/
import Canon.Lemmas.GaugeAnalysis.TwistedExamples

/-!
# Values of the twisted differential and homology

The chain group of twisted data is presented by oriented points with a sign for each identification.
If the signs are coherent, one point of the quotient gives an infinite cyclic group, so without
trajectories the homology is `ℤ`.  Two points that one orbit joins with a sign give a differential
that is this sign times the end point, and the homology is zero.

## Main results

* `GaugeAnalysis.nonempty_signedQuotient_equiv_int`: one point with coherent signs gives `ℤ`.
* `GaugeAnalysis.zsmul_point_eq_zero_iff`: with coherent signs a point has infinite order.
* `GaugeAnalysis.twistedDifferential_eq_zero`: without trajectories the differential vanishes.
* `GaugeAnalysis.nonempty_twistedHomology_equiv_int`: one point without trajectories gives `ℤ`.
* `GaugeAnalysis.twistedDifferential_ne_zero`: one orbit to a point of infinite order is counted.
* `GaugeAnalysis.subsingleton_twistedHomology`: two points joined by one orbit give zero.
-/

noncomputable section

namespace GaugeAnalysis

open Set
open FarTopology.Excision InstantonWeb

section SignedQuotient

variable {α : Type*} {R : α → α → ℤ → Prop}

/-- A subgroup of a signed quotient that has all points is everything. -/
theorem mem_of_forall_point_mem {S : AddSubgroup (SignedQuotient R)}
    (h : ∀ p, SignedQuotient.point R p ∈ S) (z : SignedQuotient R) : z ∈ S := by
  induction z using QuotientAddGroup.induction_on with
  | _ z => ?_
  induction z using Finsupp.induction_linear with
  | zero => exact S.zero_mem
  | add x y hx hy => exact S.add_mem hx hy
  | single p n =>
    have : (QuotientAddGroup.mk (Finsupp.single p n) : SignedQuotient R) =
        n • SignedQuotient.point R p := by
      rw [SignedQuotient.point, ← QuotientAddGroup.mk_zsmul, Finsupp.smul_single, smul_eq_mul,
        mul_one]
    exact this ▸ S.zsmul_mem (h p) n

/-- Coherent signs give a homomorphism to `ℤ`. -/
theorem exists_hom_of_coherent {s : α → ℤ}
    (hs : ∀ p q ε, R p q ε → IsUnit ε → s p = ε * s q) :
    ∃ f : SignedQuotient R →+ ℤ, ∀ p, f (SignedQuotient.point R p) = s p := by
  let f : (α →₀ ℤ) →+ ℤ := Finsupp.liftAddHom fun p => zmultiplesHom ℤ (s p)
  have hle : signedRelations R ≤ f.ker := by
    refine (AddSubgroup.closure_le _).2 ?_
    rintro z ⟨p, q, ε, h, hε, rfl⟩
    simp only [f, SetLike.mem_coe, AddMonoidHom.mem_ker, map_sub,
      Finsupp.liftAddHom_apply_single, zmultiplesHom_apply, hs p q ε h hε, zsmul_eq_mul,
      Int.cast_id, one_mul, sub_self]
  exact ⟨QuotientAddGroup.lift _ f hle, fun p => by simp [SignedQuotient.point, f]⟩

/-- With coherent signs a point with a non-zero value has infinite order. -/
theorem zsmul_point_eq_zero_iff {s : α → ℤ}
    (hs : ∀ p q ε, R p q ε → IsUnit ε → s p = ε * s q) {p : α} (hp : s p ≠ 0) {n : ℤ} :
    n • SignedQuotient.point R p = 0 ↔ n = 0 := by
  refine ⟨fun h => ?_, fun h => by rw [h, zero_zsmul]⟩
  obtain ⟨f, hf⟩ := exists_hom_of_coherent hs
  have := congrArg f h
  rw [map_zsmul, hf, map_zero, zsmul_eq_mul] at this
  simpa [hp] using this

/-- If all oriented points stand for one point with coherent signs, their group is `ℤ`. -/
theorem nonempty_signedQuotient_equiv_int {s : α → ℤ}
    (hs : ∀ p q ε, R p q ε → IsUnit ε → s p = ε * s q) {p : α} (hp : IsUnit (s p))
    (hall : ∀ q, ∃ ε, IsUnit ε ∧ R q p ε) : Nonempty (SignedQuotient R ≃+ ℤ) := by
  obtain ⟨f, hf⟩ := exists_hom_of_coherent hs
  have hgen : ∀ z, z ∈ AddSubgroup.zmultiples (SignedQuotient.point R p) :=
    mem_of_forall_point_mem fun q =>
      let ⟨ε, hε, hq⟩ := hall q
      ⟨ε, (SignedQuotient.point_eq_zsmul hq hε).symm⟩
  refine ⟨AddEquiv.ofBijective f ⟨(injective_iff_map_eq_zero f).2 fun z hz => ?_, fun n => ?_⟩⟩
  · obtain ⟨n, rfl⟩ := hgen z
    rw [map_zsmul, hf, zsmul_eq_mul] at hz
    have hn : n = 0 := by simpa [hp.ne_zero] using hz
    simp [hn]
  · refine ⟨(n * s p) • SignedQuotient.point R p, ?_⟩
    rw [map_zsmul, hf, zsmul_eq_mul, Int.cast_id, mul_assoc, Int.isUnit_mul_self hp, mul_one]

end SignedQuotient

open TwistedFloerData

variable {X : TwistedLink} {φ : AddSubgroup (signClasses X.Y)} (a : TwistedFloerData X φ)

/-- When the count respects the relations, a point that no trajectory leaves goes to zero. -/
theorem twistedDifferential_point_eq_zero
    (hrel : ∀ p q ε, SamePoint (a := a) p q ε → IsUnit ε →
      countValue (SamePoint (a := a)) IsIncidence p = ε • countValue _ IsIncidence q)
    {p : a.OrientedPoint} (hend : ∀ O q σ, ¬ IsIncidence p O q σ) :
    a.differential (SignedQuotient.point _ p) = 0 := by
  rw [TwistedFloerData.differential, countHom_point hrel, countValue]
  exact finsum_eq_zero_of_forall_eq_zero fun O => dif_neg fun hv =>
    let ⟨_, ⟨q, σ, h, _⟩, _⟩ := hv; hend O q σ h

/-- Without trajectories of index one the differential vanishes. -/
theorem twistedDifferential_eq_zero (hnone : ∀ p O q σ, ¬ IsIncidence (a := a) p O q σ) :
    a.differential = 0 := by
  have h0 : ∀ p, countValue (SamePoint (a := a)) IsIncidence p = 0 := fun p =>
    finsum_eq_zero_of_forall_eq_zero fun O => dif_neg fun hv =>
      let ⟨_, ⟨q, σ, h, _⟩, _⟩ := hv; hnone p O q σ h
  refine AddMonoidHom.ext fun z => AddMonoidHom.mem_ker.1 (mem_of_forall_point_mem ?_ z)
  exact fun p => twistedDifferential_point_eq_zero a
    (fun p q ε _ _ => by rw [h0 p, h0 q, zsmul_zero]) (hnone p)

/-- Without trajectories of index one the homology is the chain group. -/
theorem nonempty_twistedHomology_equiv_chain
    (hnone : ∀ p O q σ, ¬ IsIncidence (a := a) p O q σ) : Nonempty (a.homology ≃+ a.Chain) := by
  have hd := twistedDifferential_eq_zero a hnone
  have hc : a.differential.ker = ⊤ := by simp [hd]
  have hb : a.differential.range.addSubgroupOf a.differential.ker = ⊥ := by simp [hd]
  exact ⟨(QuotientAddGroup.quotientAddEquivOfEq hb).trans (QuotientAddGroup.quotientBot.trans
    ((AddEquiv.addSubgroupCongr hc).trans AddSubgroup.topEquiv))⟩

/-- One point of the quotient with coherent signs and without trajectories of index one has the
homology `ℤ`. -/
theorem nonempty_twistedHomology_equiv_int {s : a.OrientedPoint → ℤ}
    (hs : ∀ p q ε, SamePoint p q ε → IsUnit ε → s p = ε * s q) {p : a.OrientedPoint}
    (hp : IsUnit (s p)) (hall : ∀ q, ∃ ε, IsUnit ε ∧ SamePoint q p ε)
    (hnone : ∀ p O q σ, ¬ IsIncidence (a := a) p O q σ) : Nonempty (a.homology ≃+ ℤ) := by
  obtain ⟨e⟩ := nonempty_twistedHomology_equiv_chain a hnone
  exact (nonempty_signedQuotient_equiv_int hs hp hall).map e.trans

variable {x y : a.OrientedPoint} {O : Set (ℝ → FrameOneForm a.atlas)} {σ : ℤ}

/-- If one orbit leaves `x` and ends at a point of infinite order, the differential is not zero. -/
theorem twistedDifferential_ne_zero
    (hrel : ∀ p q ε, SamePoint (a := a) p q ε → IsUnit ε →
      countValue (SamePoint (a := a)) IsIncidence p = ε • countValue _ IsIncidence q)
    (hσ : IsUnit σ) (hO : IsIncidence x O y σ)
    (hu : ∀ q' σ', IsIncidence x O q' σ' → IsUnit σ' →
      σ' • SignedQuotient.point (SamePoint (a := a)) q' = σ • SignedQuotient.point _ y)
    (honly : ∀ O' q' σ', IsIncidence x O' q' σ' → O' = O)
    (hy : ∀ n : ℤ, n • SignedQuotient.point (SamePoint (a := a)) y = 0 → n = 0) :
    a.differential ≠ 0 := fun h => hσ.ne_zero <| hy σ <| by
  rw [← differential_point_of_unique a hrel hσ hO hu honly, h, AddMonoidHom.zero_apply]

/-- If `x` and `y` are all the points of the quotient, `y` of infinite order, and one orbit, the
only one, runs from `x` to `y`, the homology is zero. -/
theorem subsingleton_twistedHomology
    (hrel : ∀ p q ε, SamePoint (a := a) p q ε → IsUnit ε →
      countValue (SamePoint (a := a)) IsIncidence p = ε • countValue _ IsIncidence q)
    (hσ : IsUnit σ) (hO : IsIncidence x O y σ)
    (hu : ∀ q' σ', IsIncidence x O q' σ' → IsUnit σ' →
      σ' • SignedQuotient.point (SamePoint (a := a)) q' = σ • SignedQuotient.point _ y)
    (honly : ∀ O' q' σ', IsIncidence x O' q' σ' → O' = O)
    (hend : ∀ O' q' σ', ¬ IsIncidence y O' q' σ')
    (hall : ∀ q, ∃ ε, IsUnit ε ∧ (SamePoint q x ε ∨ SamePoint q y ε))
    (hy : ∀ n : ℤ, n • SignedQuotient.point (SamePoint (a := a)) y = 0 → n = 0) :
    Subsingleton a.homology := by
  have hdx := differential_point_of_unique a hrel hσ hO hu honly
  have hdy := twistedDifferential_point_eq_zero a hrel hend
  have hgen : ∀ z : a.Chain, z ∈ AddSubgroup.zmultiples (SignedQuotient.point _ x) ⊔
      AddSubgroup.zmultiples (SignedQuotient.point _ y) :=
    mem_of_forall_point_mem fun q =>
      let ⟨ε, hε, h⟩ := hall q
      h.elim (fun h => AddSubgroup.mem_sup_left ⟨ε, (SignedQuotient.point_eq_zsmul h hε).symm⟩)
        fun h => AddSubgroup.mem_sup_right ⟨ε, (SignedQuotient.point_eq_zsmul h hε).symm⟩
  refine subsingleton_of_forall_eq 0 fun c => ?_
  induction c using QuotientAddGroup.induction_on with
  | _ c => ?_
  refine (QuotientAddGroup.eq_zero_iff c).2 (AddSubgroup.mem_addSubgroupOf.2 ?_)
  obtain ⟨_, ⟨m, rfl⟩, _, ⟨n, rfl⟩, hc⟩ := AddSubgroup.mem_sup.1 (hgen c.1)
  have hk := AddMonoidHom.mem_ker.1 c.2
  rw [← hc, map_add, map_zsmul, map_zsmul, hdx, hdy, zsmul_zero, add_zero, ← mul_zsmul] at hk
  have hm : m = 0 := by simpa [hσ.ne_zero] using hy _ hk
  refine ⟨(n * σ) • SignedQuotient.point _ x, ?_⟩
  rw [← hc, hm]
  simp only
  rw [zero_zsmul, zero_add, map_zsmul, hdx, ← mul_zsmul, mul_assoc,
    Int.isUnit_mul_self hσ, mul_one]

end GaugeAnalysis

end
