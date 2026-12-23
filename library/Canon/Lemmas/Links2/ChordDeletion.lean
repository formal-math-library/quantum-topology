/-
The chord deletion operators: values, degree, coproduct and product.
-/
import Canon.Lemmas.ChordDiagram.CoproductLaws
import Canon.Lemmas.ChordDiagram.DeframingProjector
import Canon.Published2.ChordDeletion

/-!
# Values of the chord deletion operators

* `Published2.ChordDeletion.deletionSum_mk`, `Published2.ChordDeletion.chordDeletion_of`: the values
  on chord diagrams.
* `Published2.ChordDeletion.chordDeletion_eq`: omitting `m` chords is the coproduct followed by the
  functional that is `1` on the diagrams with `m` chords and `0` on the others.
* `Published2.ChordDeletion.chordDeletion_mem_degree`: it lowers the number of chords by `m`.
* `Published2.ChordDeletion.chordDeletion_one_mul`,
  `Published2.ChordDeletion.chordDeletion_one_pow`: omitting one chord is a derivation of the
  algebra of chord diagrams on a circle, and its `m`-th power is `m!` times the operator that omits
  `m` chords.
* `Published2.ChordDeletion.deframingProjector_eq_sum`: the deframing projector is the sum of the
  operators `(-Θ) ^ m · p^(m)`, where `p^(m)` omits `m` chords.
-/

noncomputable section

open scoped TensorProduct

namespace Published2.ChordDeletion

open ChordDiagram

variable (R : Type*) [CommRing R] {k : ℕ}

/-- The map `x ⊗ y ↦ c(y) x`, where `c` counts the diagrams with `m` chords. -/
def countOrder (k m : ℕ) : Space R k ⊗[R] Space R k →ₗ[R] Space R k :=
  (TensorProduct.rid R (Space R k)).toLinearMap ∘ₗ
    LinearMap.lTensor (Space R k) (Space.orderCount R k m)

/-- The sum, over the ways to omit `m` chords of a Gauss code, of the remaining codes is read off
from the coproduct. -/
theorem sum_restrict_eq (m : ℕ) {w : Fin k → List ℕ} (hw : IsCode w) :
    ∑ J ∈ (flat w).toFinset.powerset with ((flat w).toFinset \ J).card = m,
      Space.ofWords R (restrict w J) = countOrder R k m (comulWords R w) := by
  have h : ∀ J ∈ (flat w).toFinset.powerset, countOrder R k m (Space.ofWords R (restrict w J) ⊗ₜ[R]
      Space.ofWords R (restrict w ((flat w).toFinset \ J))) =
        if ((flat w).toFinset \ J).card = m then Space.ofWords R (restrict w J) else 0 := by
    intro J _
    rw [countOrder, LinearMap.comp_apply, LinearMap.lTensor_tmul,
      Space.ofWords_of_isCode R (hw.restrict ((flat w).toFinset \ J)), Space.orderCount_of,
      OnCircles.order_mk_restrict hw Finset.sdiff_subset]
    split_ifs <;> simp
  rw [comulWords, map_sum, Finset.sum_congr rfl h, ← Finset.sum_filter]

/-- The sum of the diagrams without `m` chords, for the diagram of a Gauss code. -/
theorem deletionSum_mk (m : ℕ) {w : Fin k → List ℕ} (hw : IsCode w) :
    deletionSum R m (OnCircles.mk w hw) =
      ∑ J ∈ (flat w).toFinset.powerset with ((flat w).toFinset \ J).card = m,
        Space.of R (OnCircles.mk (restrict w J) (hw.restrict J)) := by
  refine (OnCircles.lift_mk _ (fun w r hw => ?_) (fun w g hw hg => ?_) hw).trans
    (Finset.sum_congr rfl fun J _ => Space.ofWords_of_isCode R (hw.restrict J))
  · rw [sum_restrict_eq R m (hw.rotate r), sum_restrict_eq R m hw, comulWords_rotate]
  · rw [sum_restrict_eq R m (hw.map g hg), sum_restrict_eq R m hw, comulWords_map R w g hg]

/-- The sum of the diagrams without `m` chords is read off from the coproduct. -/
theorem deletionSum_eq (m : ℕ) (D : OnCircles k) :
    deletionSum R m D = countOrder R k m D.comulSum := by
  obtain ⟨w, hw, rfl⟩ := D.exists_mk
  rw [OnCircles.comulSum_mk R hw, ← sum_restrict_eq R m hw, deletionSum_mk]
  exact Finset.sum_congr rfl fun J _ => (Space.ofWords_of_isCode R (hw.restrict J)).symm

/-- The value of the chord deletion operator on the class of a chord diagram. -/
theorem chordDeletion_of (m : ℕ) (D : OnCircles k) :
    chordDeletion R k m (Space.of R D) = deletionSum R m D := by
  have h : Finsupp.linearCombination R (deletionSum R m (k := k)) =
      countOrder R k m ∘ₗ Finsupp.linearCombination R OnCircles.comulSum :=
    Finsupp.lhom_ext' fun D => LinearMap.ext_ring (by simp [deletionSum_eq])
  have h0 : fourTerm R k ≤ LinearMap.ker (Finsupp.linearCombination R (deletionSum R m (k := k))) :=
    h ▸ (OnCircles.fourTerm_le_ker_comulSum R).trans (LinearMap.ker_le_ker_comp _ _)
  refine (LinearMap.liftQOrZero_mk h0 _).trans ?_
  rw [Finsupp.linearCombination_single, one_smul]

/-- The value of the chord deletion operator on the class of a Gauss code. -/
theorem chordDeletion_ofWords (m : ℕ) {w : Fin k → List ℕ} (hw : IsCode w) :
    chordDeletion R k m (Space.ofWords R w) =
      ∑ J ∈ (flat w).toFinset.powerset with ((flat w).toFinset \ J).card = m,
        Space.ofWords R (restrict w J) := by
  rw [Space.ofWords_of_isCode R hw, chordDeletion_of, deletionSum_mk]
  exact Finset.sum_congr rfl fun J _ => (Space.ofWords_of_isCode R (hw.restrict J)).symm

/-- Omitting `m` chords is the coproduct followed by the functional that is `1` on the diagrams with
`m` chords and `0` on the others. -/
theorem chordDeletion_eq (m : ℕ) : chordDeletion R k m = countOrder R k m ∘ₗ comul R k :=
  Space.hom_ext fun D => by rw [chordDeletion_of, LinearMap.comp_apply, comul_of, deletionSum_eq]

/-- Omitting `m` chords lowers the number of chords by `m`. -/
theorem chordDeletion_mem_degree {m n : ℕ} {x : Space R k} (hx : x ∈ Space.degree R k (n + m)) :
    chordDeletion R k m x ∈ Space.degree R k n := by
  refine (Submodule.span_le (p := (Space.degree R k n).comap (chordDeletion R k m))).2 ?_ hx
  rintro _ ⟨D, hD, rfl⟩
  obtain ⟨w, hw, rfl⟩ := D.exists_mk
  rw [SetLike.mem_coe, Submodule.mem_comap, chordDeletion_of, deletionSum_mk]
  refine Submodule.sum_mem _ fun J hJ => Submodule.subset_span ⟨_, ?_, rfl⟩
  obtain ⟨hJ, hc⟩ := Finset.mem_filter.1 hJ
  have h : (flat w).toFinset.card = n + m := (OnCircles.order_mk_eq_card hw).symm.trans hD
  have h' := Finset.card_sdiff_add_card_eq_card (Finset.mem_powerset.1 hJ)
  change OnCircles.order _ = n
  rw [OnCircles.order_mk_restrict hw (Finset.mem_powerset.1 hJ)]
  omega

/-- The sum over the ways to keep all letters of a finite set but one is a sum over the letters. -/
theorem sum_card_sdiff_eq_one {M : Type*} [AddCommMonoid M] (S : Finset ℕ) (f : Finset ℕ → M) :
    ∑ J ∈ S.powerset with (S \ J).card = 1, f J = ∑ a ∈ S, f (S.erase a) := by
  refine (Finset.sum_nbij (fun a => S.erase a) ?_ (Finset.erase_injOn _) ?_ fun a _ => rfl).symm
  · intro a ha
    rw [Finset.mem_filter, Finset.mem_powerset, Finset.card_sdiff_of_subset
      (Finset.erase_subset _ _), Finset.card_erase_of_mem ha]
    have := Finset.card_pos.2 ⟨a, ha⟩
    exact ⟨Finset.erase_subset _ _, by omega⟩
  · intro J hJ
    obtain ⟨hJ, h1⟩ := Finset.mem_filter.1 hJ
    obtain ⟨a, ha⟩ := Finset.card_eq_one.1 h1
    refine ⟨a, (Finset.mem_sdiff.1 (ha.symm ▸ Finset.mem_singleton_self a)).1, ?_⟩
    change S.erase a = J
    rw [← Finset.sdiff_singleton_eq_erase, ← ha,
      Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.1 hJ)]

/-- Omitting one chord of the class of a Gauss code. -/
theorem chordDeletion_one_ofWords {w : Fin k → List ℕ} (hw : IsCode w) :
    chordDeletion R k 1 (Space.ofWords R w) =
      ∑ a ∈ (flat w).toFinset, Space.ofWords R (restrict w ((flat w).toFinset.erase a)) :=
  (chordDeletion_ofWords R 1 hw).trans (sum_card_sdiff_eq_one _ _)

/-- Omitting one chord is a derivation of the algebra of chord diagrams on a circle. -/
theorem chordDeletion_one_mul (x y : Space R 1) :
    chordDeletion R 1 1 (x * y) = chordDeletion R 1 1 x * y + x * chordDeletion R 1 1 y := by
  have h : (LinearMap.mul R (Space R 1)).compr₂ (chordDeletion R 1 1) =
      (LinearMap.mul R (Space R 1)).comp (chordDeletion R 1 1) +
        (LinearMap.mul R (Space R 1)).compl₂ (chordDeletion R 1 1) := by
    refine Space.hom_ext fun D => Space.hom_ext fun E => ?_
    obtain ⟨u, hu, rfl⟩ := D.exists_mk
    obtain ⟨v, hv, rfl⟩ := E.exists_mk
    have hf := two_mul_add_one_ne_two_mul
    rw [LinearMap.compr₂_apply, LinearMap.add_apply, LinearMap.add_apply, LinearMap.comp_apply,
      LinearMap.compl₂_apply, LinearMap.mul_apply', LinearMap.mul_apply', LinearMap.mul_apply',
      ← Space.ofWords_of_isCode R hu, ← Space.ofWords_of_isCode R hv,
      Space.ofWords_mul_ofWords R hu hv, chordDeletion_one_ofWords R (hu.sumWords 0 hv),
      chordDeletion_one_ofWords R hu, chordDeletion_one_ofWords R hv, toFinset_flat_sumWords,
      Finset.sum_union, Finset.sum_image, Finset.sum_image, Finset.sum_mul, Finset.mul_sum]
    · congr 1
      · refine Finset.sum_congr rfl fun a _ => ?_
        have h := image_union_image_sdiff injective_two_mul_add_one injective_two_mul hf
          (flat u).toFinset (flat v).toFinset {a} ∅
        rw [Finset.image_singleton, Finset.image_empty, Finset.union_empty, Finset.sdiff_empty,
          Finset.sdiff_singleton_eq_erase, Finset.sdiff_singleton_eq_erase] at h
        rw [h, restrict_sumWords, restrict_toFinset_flat,
          Space.ofWords_mul_ofWords R (hu.restrict _) hv]
      · refine Finset.sum_congr rfl fun a _ => ?_
        have h := image_union_image_sdiff injective_two_mul_add_one injective_two_mul hf
          (flat u).toFinset (flat v).toFinset ∅ {a}
        rw [Finset.image_singleton, Finset.image_empty, Finset.empty_union, Finset.sdiff_empty,
          Finset.sdiff_singleton_eq_erase, Finset.sdiff_singleton_eq_erase] at h
        rw [h, restrict_sumWords, restrict_toFinset_flat,
          Space.ofWords_mul_ofWords R hu (hv.restrict _)]
    · exact injective_two_mul.injOn
    · exact injective_two_mul_add_one.injOn
    · rw [Finset.disjoint_left]
      simp only [Finset.mem_image]
      rintro _ ⟨x, -, rfl⟩ ⟨y, -, hy⟩
      exact hf x y hy.symm
  exact LinearMap.congr_fun (LinearMap.congr_fun h x) y

/-- Omitting one chord `m` times gives every diagram with `m` chords omitted `m!` times. -/
theorem chordDeletion_one_pow (m : ℕ) :
    chordDeletion R k 1 ^ m = m.factorial • chordDeletion R k m := by
  refine Space.hom_ext fun D => ?_
  obtain ⟨w, hw, rfl⟩ := D.exists_mk
  rw [← Space.ofWords_of_isCode R hw, LinearMap.smul_apply, chordDeletion_ofWords R m hw]
  induction m generalizing w with
  | zero =>
    rw [Finset.sum_eq_single (flat w).toFinset, restrict_toFinset_flat]
    · simp
    · intro J hJ hne
      rw [Finset.mem_filter, Finset.mem_powerset, Finset.card_eq_zero,
        Finset.sdiff_eq_empty_iff_subset] at hJ
      exact absurd (Finset.Subset.antisymm hJ.1 hJ.2) hne
    · simp
  | succ m ih =>
    have h : ∀ a ∈ (flat w).toFinset, (chordDeletion R k 1 ^ m)
        (Space.ofWords R (restrict w ((flat w).toFinset.erase a))) = m.factorial •
          ∑ J ∈ ((flat w).toFinset.erase a).powerset with
            ((flat w).toFinset.erase a \ J).card = m, Space.ofWords R (restrict w J) := by
      intro a _
      rw [ih _ (hw.restrict _), toFinset_flat_restrict (Finset.erase_subset _ _)]
      refine congrArg _ (Finset.sum_congr rfl fun J hJ => ?_)
      rw [restrict_restrict_of_subset w (Finset.mem_powerset.1 (Finset.mem_filter.1 hJ).1)]
    rw [pow_succ, Module.End.mul_apply, chordDeletion_one_ofWords R hw, map_sum,
      Finset.sum_congr rfl h, ← Finset.smul_sum, Nat.factorial_succ, mul_comm, mul_smul]
    refine congrArg _ ?_
    rw [Finset.sum_comm' (t' := (flat w).toFinset.powerset.filter
        fun J => ((flat w).toFinset \ J).card = m + 1) (s' := fun J => (flat w).toFinset \ J),
      Finset.smul_sum]
    · refine Finset.sum_congr rfl fun J hJ => ?_
      rw [Finset.sum_const, (Finset.mem_filter.1 hJ).2]
    · intro a J
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_sdiff, Finset.subset_erase]
      have hs : (flat w).toFinset.erase a \ J = ((flat w).toFinset \ J).erase a := by
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_erase]
        tauto
      rw [hs]
      constructor
      · rintro ⟨ha, ⟨hJ, haJ⟩, hc⟩
        rw [Finset.card_erase_of_mem (Finset.mem_sdiff.2 ⟨ha, haJ⟩)] at hc
        have := Finset.card_pos.2 ⟨a, Finset.mem_sdiff.2 ⟨ha, haJ⟩⟩
        exact ⟨⟨ha, haJ⟩, hJ, by omega⟩
      · rintro ⟨⟨ha, haJ⟩, hJ, hc⟩
        rw [Finset.card_erase_of_mem (Finset.mem_sdiff.2 ⟨ha, haJ⟩), hc]
        exact ⟨ha, ⟨hJ, haJ⟩, rfl⟩

/-- The deframing projector on the chord diagrams with `n` chords is the sum over `m ≤ n` of the
operators `(-Θ) ^ m · p^(m)`, where `Θ` is the diagram with one chord and `p^(m)` omits `m` chords.
-/
theorem deframingProjector_eq_sum {n : ℕ} {x : Space R 1} (hx : x ∈ Space.degree R 1 n) :
    deframingProjector R x = ∑ m ∈ Finset.range (n + 1),
      (-Space.of R (OnCircles.mk ![[0, 0]] (by decide))) ^ m * chordDeletion R 1 m x := by
  set Θ := Space.of R (OnCircles.mk ![[0, 0]] (by decide))
  refine Submodule.span_induction (p := fun x _ => deframingProjector R x =
    ∑ m ∈ Finset.range (n + 1), (-Θ) ^ m * chordDeletion R 1 m x) ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨D, hD, rfl⟩
    obtain ⟨w, hw, rfl⟩ := D.exists_mk
    have hn : (flat w).toFinset.card = n := (OnCircles.order_mk_eq_card hw).symm.trans hD
    rw [deframingProjector_eq_deframe, deframe_of_mk_eq_sum_pow_mul R hw, (flat_fin_one w).symm,
      ← Finset.sum_fiberwise_of_maps_to (t := Finset.range (n + 1))
        (g := fun J => ((flat w).toFinset \ J).card)]
    · refine Finset.sum_congr rfl fun m _ => ?_
      rw [← Space.ofWords_of_isCode R hw, chordDeletion_ofWords R m hw, Finset.mul_sum]
      refine Finset.sum_congr rfl fun J hJ => ?_
      obtain ⟨hJ, hc⟩ := Finset.mem_filter.1 hJ
      rw [Finset.card_sdiff_of_subset (Finset.mem_powerset.1 hJ)] at hc
      have hr : (fun _ : Fin 1 => (flat w).filter (· ∈ J)) = restrict w J := by
        funext c
        rw [flat_fin_one, Subsingleton.elim c 0]
        rfl
      rw [hc, hr]
    · intro J _
      rw [Finset.mem_range, ← hn]
      exact Nat.lt_succ_of_le (Finset.card_le_card Finset.sdiff_subset)
  · simp
  · intro x y _ _ hx hy
    simp only [map_add, hx, hy, mul_add, Finset.sum_add_distrib]
  · intro r x _ hx
    simp only [map_smul, hx, mul_smul_comm, Finset.smul_sum]

end Published2.ChordDeletion

end
