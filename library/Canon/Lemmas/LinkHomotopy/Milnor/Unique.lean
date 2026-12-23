/-
Milnor's invariants of a string link are well defined for every sequence.
-/
import Canon.Lemmas.GroupTheory.MilnorCongruence.Indeterminacy
import Canon.Lemmas.LinkHomotopy.Milnor.Homology
import Canon.Lemmas.LinkHomotopy.Milnor.TwoLongitudes

/-!
# Milnor's invariants have one value

Two longitudes of a string differ by a power of its meridian, and the bottom meridians are free
modulo every term of the lower central series.  So the word for the longitude of framing zero is
unique modulo the term, and a Milnor invariant of a smooth string link has exactly one value, for
sequences with repetitions too.

## Main results

* `LinkHomotopy.longitudeWord_iff_inv_mul_mem`: the words for a longitude are one class.
* `LinkHomotopy.existsUnique_milnorInvariant`: the invariant has exactly one value.
-/

open Set Metric
open scoped unitInterval
open DiscStringLink (IsSmoothStringLink puncturedDisc IsArcSystem IsZeroFramedLongitudeWord
  IsMilnorInvariant)

noncomputable section

namespace LinkHomotopy

variable {n : ℕ} {p : Fin n → ℂ} {L : Fin n → ℝ → ℂ × ℝ} {b : puncturedDisc p}
  {a : Fin n → C(I, ℂ)} {j : Fin n}

/-- **The words for the longitude of framing zero are one class** modulo the term of the lower
central series. -/
theorem longitudeWord_iff_inv_mul_mem {k : ℕ} (hk : k ≠ 0) {w w' : FreeGroup (Fin n)}
    (h : IsZeroFramedLongitudeWord p b a L k j w) :
    IsZeroFramedLongitudeWord p b a L k j w' ↔
      w⁻¹ * w' ∈ (⊤ : Subgroup (FreeGroup (Fin n))).lowerCentralSeries k := by
  obtain ⟨hb, ha, hL, e, ι, K, τ, l, he, hι, hτ, hK0, hKe, hKm, hl, hw, hmem⟩ := h
  have hp : ∀ i, ‖p i‖ < 1 := fun i => (ha.2.1 i).2 ▸ ha.2.2.2.1 i 1 one_ne_zero
  set f := ((FundamentalGroup.map ι b).op).comp e with hf
  set φ := FreeGroup.lift fun i => Multiplicative.ofAdd (if i = j then (1 : ℤ) else 0)
  have hφ : ∀ g ∈ (⊤ : Subgroup (FreeGroup (Fin n))).lowerCentralSeries k, φ g = 1 := fun g hg =>
    Abelianization.commutator_subset_ker φ (by
      rw [← Subgroup.top_lowerCentralSeries_one]
      exact Subgroup.lowerCentralSeries_antitone _ (Nat.one_le_iff_ne_zero.2 hk) hg)
  constructor
  · rintro ⟨-, -, -, e', ι', K', τ', l', he', hι', hτ', hK0', hKe', hKm', hl', hw', hmem'⟩
    obtain rfl := Plane.isMeridianHom_unique ha he he'
    obtain rfl : ι = ι' := ContinuousMap.ext fun z => Subtype.ext ((hι z).trans (hι' z).symm)
    obtain ⟨Φ, hΦ, hΦl⟩ := exists_cocycle_of_hom (ι b) (fun x hx =>
      (isLocallyJoined_complement hL hp).exists_path isCompact_cylinder convex_cylinder (ι b).2 hx)
      (MonoidHom.id _)
    have hval : ∀ q : Path (ι b) (ι b), Φ _ _ (q.map continuous_subtype_val) =
        MulOpposite.op (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q)) := fun q =>
      hΦl _ fun t => (q t).2
    obtain ⟨r, τ₀, c, hr0, hr, hne, hτ₀, htail, hc, hec⟩ := he j
    obtain ⟨m, hm⟩ := longitude_mul_inv_mem_zpowers hL ha hΦ ⟨hK0, hKe, hKm⟩ ⟨hK0', hKe', hKm'⟩
      hτ hτ' (l.map continuous_subtype_val) (l'.map continuous_subtype_val)
      ((c.map ι.continuous).map continuous_subtype_val) hl hl' (fun t => (l t).2)
      (fun t => (l' t).2) hr0 hr hne hτ₀ htail (fun t => by rw [← hc]; exact hι (c t))
      fun t => (ι (c t)).2
    rw [hval, hval, hval] at hm
    have hfj : f (FreeGroup.of j) = MulOpposite.op (FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk (c.map ι.continuous))) := by
      rw [hf, MonoidHom.comp_apply, hec]
      rfl
    have hg : (FreeGroup.of j ^ m * w')⁻¹ * w ∈
        (⊤ : Subgroup (FreeGroup (Fin n))).lowerCentralSeries k := by
      rw [← comap_lowerCentralSeries_complement hL ha he ι hι k, Subgroup.mem_comap]
      convert Subgroup.mul_mem _ hmem' (Subgroup.inv_mem _ hmem) using 1
      rw [map_mul, map_inv, map_mul, map_zpow, hfj, show _ ^ m = _ * _ from hm]
      simp only [MonoidHom.comp_apply]
      group
    have hm0 : m = 0 := by
      have h := hφ _ hg
      rw [map_mul, map_inv, map_mul, hw, hw', map_zpow, FreeGroup.lift_apply_of, if_pos rfl,
        mul_one, mul_one, inv_eq_one, ← ofAdd_zsmul] at h
      simpa using h
    rw [hm0, zpow_zero, one_mul] at hg
    simpa using Subgroup.inv_mem _ hg
  · intro hg
    refine ⟨hb, ha, hL, e, ι, K, τ, l, he, hι, hτ, hK0, hKe, hKm, hl, ?_, ?_⟩
    · have h := hφ _ hg
      rw [map_mul, map_inv, hw, inv_one, one_mul] at h
      exact h
    · have h := hg
      rw [← comap_lowerCentralSeries_complement hL ha he ι hι k, Subgroup.mem_comap] at h
      convert Subgroup.mul_mem _ (Subgroup.inv_mem _ h) hmem using 1
      rw [map_mul, map_inv]
      simp only [MonoidHom.comp_apply]
      group

/-- **A Milnor invariant of a smooth string link has exactly one value**, for every non-empty
sequence, with or without repetitions. -/
theorem existsUnique_milnorInvariant (hb : ‖(b : ℂ)‖ = 1) (ha : IsArcSystem p b a)
    (hL : IsSmoothStringLink p L) {J : List (Fin n)} (hJ : J ≠ []) (j : Fin n) :
    ∃! μ, IsMilnorInvariant p b a L J j μ := by
  obtain ⟨μ, hμ⟩ := exists_isMilnorInvariant b hb ha hL hJ j
  refine ⟨μ, hμ, fun μ' hμ' => ?_⟩
  obtain ⟨-, w, hw, rfl⟩ := hμ
  obtain ⟨-, w', hw', rfl⟩ := hμ'
  have h := FreeGroup.dvd_magnusCoeff_mul_mem_sub (d := 0) w
    (FreeGroup.lowerCentralSeries_le_magnusCongruenceSubgroup (u := J) le_rfl
      ((longitudeWord_iff_inv_mul_mem (List.length_pos_iff.2 hJ).ne' hw).1 hw'))
  rw [mul_inv_cancel_left, zero_dvd_iff, sub_eq_zero] at h
  exact h

end LinkHomotopy

end
