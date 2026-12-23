/-
The proper intervals of noncrossing partitions reduce to fewer points.
-/
import Canon.Lemmas.Braid.NoncrossingKreweras
import Canon.Lemmas.Combinatorics.NoncrossingIntervals
import Canon.Lemmas.Geometry.CATZero.RadialCATZero
import Canon.Lemmas.Geometry.OrthoschemeCone.ProductInterval
import Canon.Lemmas.Geometry.OrthoschemeCone.Transport

/-!
# Proper intervals of noncrossing partitions

An interval with a point alone at its top is an interval for one point fewer; one with more blocks
at its top is a product of two such; the self-duality turns the intervals up to the one block
into the others. So the cones of all proper intervals are CAT(0) when those for one point fewer
are.

## Main results

* `NoncrossingPartition.hasGeodesics_and_isCATZeroSet_univ_of_singleton`: a point alone at the top.
* `NoncrossingPartition.hasGeodesics_and_isCATZeroSet_univ_of_ne`: every proper interval.
* `NoncrossingPartition.hasGeodesics_and_isCATZeroSet_univ_succ`: the induction on the points.
-/

open Set Geometry Geometry.OrthoschemeCone

namespace NoncrossingPartition

variable {m : ℕ}

theorem rank_le_pred {n : ℕ} (z : NoncrossingPartition n) : z.rank ≤ n - 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have := z.rank_add_card
    omega
  have : Nonempty (Quotient z.1) := ⟨Quotient.mk _ ⟨0, hn⟩⟩
  have : 0 < Nat.card (Quotient z.1) := Nat.card_pos
  have := z.rank_add_card
  omega

/-- An interval with a point alone at its top has the cone of an interval for one point fewer. -/
theorem hasGeodesics_and_isCATZeroSet_univ_of_singleton [Fintype (NoncrossingPartition m)]
    [Fintype (NoncrossingPartition (m + 1))]
    (ih : ∀ a b : NoncrossingPartition m, a < b →
      Metric.HasGeodesics (OrthoschemeCone (m - 1) rank a b) ∧
        Metric.IsCATZeroSet (univ : Set (OrthoschemeCone (m - 1) rank a b)))
    {a b : NoncrossingPartition (m + 1)} (hab : a < b) {i : Fin (m + 1)}
    (hb : ∀ x, b.1 i x → x = i) :
    Metric.HasGeodesics (OrthoschemeCone m rank a b) ∧
      Metric.IsCATZeroSet (univ : Set (OrthoschemeCone m rank a b)) := by
  obtain ⟨f, hf, hrank⟩ := exists_equiv_removePoint hab.le hb
  have hfa : (f ⟨a, le_rfl, hab.le⟩).1 = removePoint i a := map_left_of_le_iff f hf hab.le
  have hlt : removePoint i a < removePoint i b := lt_of_le_of_ne (removePoint_mono i hab.le)
    fun e => hab.ne (by
      have h₁ := hrank ⟨a, le_rfl, hab.le⟩
      have h₂ := hrank ⟨b, hab.le, le_rfl⟩
      rw [hfa] at h₁
      rw [map_right_of_le_iff f hf hab.le, ← e, h₁] at h₂
      exact hab.le.eq_of_not_lt fun h => (strictMono_rank h).ne h₂)
  obtain ⟨e⟩ := nonempty_isometryEquiv_of_le_iff (N := m) (N' := m - 1) (r := rank) (r' := rank)
    (fun z => (rank_le_pred z).trans (by omega)) rank_le_pred hab.le f hf fun x => by
      have h₁ : (f ⟨a, le_rfl, hab.le⟩).1.rank = a.rank := hrank _
      rw [hfa] at h₁
      have := hrank x
      omega
  obtain ⟨hG, hC⟩ := ih _ _ hlt
  exact ⟨hG.of_isometryEquiv e.symm, hC.univ_of_isometryEquiv e.symm⟩

/-- The cone of a one-point interval is CAT(0). -/
theorem isCATZeroSet_univ_self [Fintype (NoncrossingPartition m)] {N : ℕ}
    (a : NoncrossingPartition m) :
    Metric.IsCATZeroSet (univ : Set (OrthoschemeCone N rank a a)) :=
  have h : ∀ p q : OrthoschemeCone N rank a a, p = q := fun p q => OrthoschemeCone.ext <|
    funext fun z => by
      have h0 : ∀ r : OrthoschemeCone N rank a a, r.weight z = 0 := fun r => by
        by_contra hz
        exact ((r.mem z hz).1.trans_le (r.mem z hz).2).false
      rw [h0 p, h0 q]
  { exists_midpoint := fun y _ z _ => ⟨y, trivial, by simp [h y z], by simp [h y z]⟩
    sq_dist_le := fun x _ y _ z _ w _ _ => by simp [h x w, h y w, h z w] }

/-- **Proper intervals reduce to fewer points.** If the cones of all intervals for `m` points are
geodesic and CAT(0), so are those of all intervals for `m + 1` points other than the whole. -/
theorem hasGeodesics_and_isCATZeroSet_univ_of_ne [Fintype (NoncrossingPartition m)]
    [Fintype (NoncrossingPartition (m + 1))]
    (ih : ∀ a b : NoncrossingPartition m, a < b →
      Metric.HasGeodesics (OrthoschemeCone (m - 1) rank a b) ∧
        Metric.IsCATZeroSet (univ : Set (OrthoschemeCone (m - 1) rank a b)))
    {a b : NoncrossingPartition (m + 1)} (hab : a < b)
    (hne : a ≠ discrete (m + 1) ∨ b ≠ indiscrete (m + 1)) :
    Metric.HasGeodesics (OrthoschemeCone m rank a b) ∧
      Metric.IsCATZeroSet (univ : Set (OrthoschemeCone m rank a b)) := by
  classical
  suffices key : ∀ a b : NoncrossingPartition (m + 1), a < b → b ≠ indiscrete (m + 1) →
      Metric.HasGeodesics (OrthoschemeCone m rank a b) ∧
        Metric.IsCATZeroSet (univ : Set (OrthoschemeCone m rank a b)) by
    by_cases hb : b = indiscrete (m + 1)
    · obtain ⟨k, hk, hkr⟩ := Braid.DualSimples.exists_dual_noncrossingPartition (n := m + 1)
        (Nat.succ_pos m)
      let f : Icc a b ≃ Icc (k b) (k a) := k.subtypeEquiv fun z =>
        ⟨fun h => ⟨(hk _ _).2 h.2, (hk _ _).2 h.1⟩, fun h => ⟨(hk _ _).1 h.2, (hk _ _).1 h.1⟩⟩
      have hlt : k b < k a := lt_of_le_of_ne ((hk _ _).2 hab.le) fun e =>
        hab.ne (k.injective e).symm
      have hka : k a ≠ indiscrete (m + 1) := fun e => hne.elim (fun h => h ?_) fun h => h hb
      · obtain ⟨e⟩ := nonempty_isometryEquiv_of_le_iff_ge (N := m) (N' := m) (r := rank)
          (r' := rank) strictMono_rank.monotone strictMono_rank.monotone rank_le_pred rank_le_pred
          hab f (fun x y => hk x.1 y.1) fun x => by
            have h₁ := hkr b
            have h₂ := hkr x.1
            show (k x.1).rank + x.1.rank = (k b).rank + b.rank
            omega
        obtain ⟨hG, hC⟩ := key _ _ hlt hka
        exact ⟨hG.of_isometryEquiv e.symm, hC.univ_of_isometryEquiv e.symm⟩
      · have h₁ := (hk (k.symm (indiscrete (m + 1))) (discrete (m + 1))).1
        refine (discrete_le a).antisymm' ?_
        rw [show a = k.symm (indiscrete (m + 1)) by rw [← e, Equiv.symm_apply_apply]]
        exact (hk (discrete (m + 1)) _).1 (by rw [Equiv.apply_symm_apply]; exact le_indiscrete _)
    · exact key a b hab hb
  intro a b hab hb
  by_cases hs : ∃ i, ∀ x, b.1 i x → x = i
  · obtain ⟨i, hi⟩ := hs
    exact hasGeodesics_and_isCATZeroSet_univ_of_singleton ih hab hi
  push Not at hs
  have hall : ¬ ∀ x, b.1 0 x := fun h => hb <| (le_indiscrete b).antisymm fun u v _ =>
    b.1.trans (b.1.symm (h u)) (h v)
  push Not at hall
  obtain ⟨y, hy⟩ := hall
  set S : Fin (m + 1) → Prop := fun u => b.1 0 u
  have hS : ∀ u v, b.1 u v → (S u ↔ S v) := fun u v h =>
    ⟨fun e => b.1.trans e h, fun e => b.1.trans e (b.1.symm h)⟩
  obtain ⟨f, hf, hrank⟩ := exists_equiv_keep hab.le hS
  have h₁ : ∀ x, (b.keep S).1 y x → x = y := fun x h =>
    h.elim Eq.symm fun h => absurd h.2.1 hy
  have h₂ : ∀ x, (b.keep fun u => ¬ S u).1 0 x → x = 0 := fun x h =>
    h.elim Eq.symm fun h => absurd (b.1.refl 0) h.2.1
  have hc : ∀ {c d : NoncrossingPartition (m + 1)} {i : Fin (m + 1)}, c ≤ d →
      (∀ x, d.1 i x → x = i) →
        Metric.IsCATZeroSet (univ : Set (OrthoschemeCone m rank c d)) := fun hcd hi => by
    rcases hcd.eq_or_lt with rfl | hlt
    exacts [isCATZeroSet_univ_self _,
      (hasGeodesics_and_isCATZeroSet_univ_of_singleton ih hlt hi).2]
  have hN : ∀ z : NoncrossingPartition (m + 1), z.rank ≤ m := rank_le_pred
  have h0 : (a.keep S).rank + (a.keep fun u => ¬ S u).rank = a.rank :=
    rank_keep_add_rank_keep fun u v h => hS u v (hab.le h)
  exact ⟨OrthoschemeCone.hasGeodesics strictMono_rank hN,
    isCATZeroSet_univ_of_prod strictMono_rank hN strictMono_rank hN strictMono_rank hN hab.le f hf
      (fun x => by
        have := hrank x
        omega)
      (hc (keep_mono S hab.le) h₁) (hc (keep_mono _ hab.le) h₂)⟩

/-- **One point more.** If the cones of all intervals for `m` points are geodesic and CAT(0) and
the slice of the whole lattice for `m + 1` points has no short loop, given its proper intervals,
then so are those of all intervals for `m + 1` points. -/
theorem hasGeodesics_and_isCATZeroSet_univ_succ [Fintype (NoncrossingPartition m)]
    [Fintype (NoncrossingPartition (m + 1))]
    (ih : ∀ a b : NoncrossingPartition m, a < b →
      Metric.HasGeodesics (OrthoschemeCone (m - 1) rank a b) ∧
        Metric.IsCATZeroSet (univ : Set (OrthoschemeCone (m - 1) rank a b)))
    (hloop : (∀ a b : NoncrossingPartition (m + 1), a < b →
        a ≠ discrete (m + 1) ∨ b ≠ indiscrete (m + 1) →
          Metric.HasGeodesics (OrthoschemeCone m rank a b) ∧
            Metric.IsCATZeroSet (univ : Set (OrthoschemeCone m rank a b))) →
      Metric.HasGeodesics (Slice m rank (discrete (m + 1)) (indiscrete (m + 1))) →
        ∀ θ ζ, ¬ (sliceRadial (a := discrete (m + 1)) (b := indiscrete (m + 1))
          strictMono_rank rank_le_pred).IsShortLoop θ ζ)
    {a b : NoncrossingPartition (m + 1)} (hab : a < b) :
    Metric.HasGeodesics (OrthoschemeCone m rank a b) ∧
      Metric.IsCATZeroSet (univ : Set (OrthoschemeCone m rank a b)) := by
  have hproper := fun a b h hne =>
    hasGeodesics_and_isCATZeroSet_univ_of_ne (a := a) (b := b) ih h hne
  by_cases hne : a ≠ discrete (m + 1) ∨ b ≠ indiscrete (m + 1)
  · exact hproper a b hab hne
  push Not at hne
  obtain ⟨rfl, rfl⟩ := hne
  have hr := strictMono_rank (n := m + 1)
  have hN : ∀ z : NoncrossingPartition (m + 1), z.rank ≤ m := rank_le_pred
  have := Slice.properSpace (a := discrete (m + 1)) (b := indiscrete (m + 1)) hr hN
  have hG := Slice.hasGeodesics hr hN hab
  refine ⟨OrthoschemeCone.hasGeodesics hr hN, isCATZeroSet_univ_of_slice hr hN hab ?_⟩
  exact Metric.RadialStructure.isCATZeroSet_univ_of_forall_not_isShortLoop
    (R := sliceRadial hr hN) hG (fun _ _ h => Slice.eq_of_dist_eq_zero hr hN h)
    (fun y hy => Slice.exists_isCATZeroSet_ball hr hN hab
      (fun v hav hvb => ⟨(hproper _ v hav (.inr hvb.ne)).2, (hproper v _ hvb (.inl hav.ne')).2⟩)
      fun e => hy.ne' (by rw [e, dist_self]))
    (hloop hproper hG)

end NoncrossingPartition
