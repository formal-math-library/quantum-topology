/-
The Ore set of the group algebra of an amenable group: two constructions.
-/
import Canon.Lemmas.Links2.InvariantMean.Measure
import Canon.Lemmas.RingTheory.OreFractionField
import Canon.Lemmas.TopologicalFour.LTwoSignature.PolyTorsionFree
import Canon.Published.GroupRing.OreSet

/-!
# The Ore set of the group algebra of an amenable group

`TopologicalFour.oreSet` inverts the nonzero elements of the group algebra of a group with Følner
sets, and `Published.GroupRing.oreSet` those of an amenable group. The groups with Følner sets are
the amenable ones. The two Ore sets choose common multiples in different ways, but they have the
same skew field of fractions.

## Main results

* `Published.Links.OreSet.hasFolnerSets_iff`: a group has Følner sets exactly when it is amenable.
* `Published.Links.OreSet.existsUnique_ringEquiv`: the two skew fields of fractions are isomorphic
  by exactly one isomorphism over the group algebra.
-/

open Filter MeasureTheory OreLocalization
open scoped ENNReal MonoidAlgebra nonZeroDivisors Pointwise symmDiff Topology

namespace Published.Links.OreSet

open GroupRing Published2 TopologicalFour

variable {G : Type*} [Group G]

/-- A group with Følner sets is amenable. -/
theorem isAmenable_of_hasFolnerSets (hG : HasFolnerSets G) : IsAmenable G := by
  classical
  choose F hF hFS using hG
  let _ : MeasurableSpace G := ⊤
  have : MeasurableSingletonClass G := ⟨fun _ => trivial⟩
  refine isAmenable_of_isFoelner (l := (atTop : Filter (Finset G × ℕ)))
    (F := fun i => F i.1 i.2) ⟨.of_forall fun _ => trivial, .of_forall fun i => ?_,
      .of_forall fun i => ?_, fun g => ?_⟩
  · simp [(hF i.1 i.2).ne_empty]
  · simp
  · have key : ∀ᶠ i : Finset G × ℕ in atTop,
        Measure.count ((g • (F i.1 i.2 : Set G)) ∆ F i.1 i.2) / Measure.count (F i.1 i.2 : Set G) ≤
          2 / (i.2 : ℝ≥0∞) := by
      filter_upwards [eventually_ge_atTop (({g, g⁻¹} : Finset G), 1)] with i hi
      have h1 := hFS i.1 i.2 g (hi.1 (by simp))
      have h2 := hFS i.1 i.2 g⁻¹ (hi.1 (by simp))
      have hs : (g • (F i.1 i.2 : Set G)) ∆ F i.1 i.2 ⊆
          (((F i.1 i.2).filter fun x => g * x ∉ F i.1 i.2).image (g * ·) ∪
            (F i.1 i.2).filter fun x => g⁻¹ * x ∉ F i.1 i.2 : Finset G) := by
        intro x hx
        rw [Set.mem_symmDiff, Set.mem_smul_set_iff_inv_smul_mem, smul_eq_mul] at hx
        simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe, Finset.mem_image,
          Finset.mem_filter] at hx ⊢
        rcases hx with hx | hx
        · exact .inl ⟨g⁻¹ * x, ⟨hx.1, by simpa using hx.2⟩, by simp⟩
        · exact .inr hx
      have h3 : i.2 * (((F i.1 i.2).filter fun x => g * x ∉ F i.1 i.2).image (g * ·) ∪
            (F i.1 i.2).filter fun x => g⁻¹ * x ∉ F i.1 i.2).card ≤ 2 * (F i.1 i.2).card := by
        refine (Nat.mul_le_mul_left _ ((Finset.card_union_le _ _).trans
          (Nat.add_le_add_right Finset.card_image_le _))).trans ?_
        rw [mul_add, two_mul]
        exact add_le_add h1 h2
      have h4 := (measure_mono hs).trans_eq (Measure.count_apply_finset _)
      rw [Measure.count_apply_finset]
      have hn : (i.2 : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 (Nat.pos_iff_ne_zero.1 hi.2)
      have hc : ((F i.1 i.2).card : ℝ≥0∞) ≠ 0 := by simp [(hF i.1 i.2).ne_empty]
      refine (ENNReal.div_le_div_right h4 _).trans ?_
      rw [ENNReal.div_le_iff hc (by simp), div_eq_mul_inv, mul_right_comm, ← div_eq_mul_inv,
        ENNReal.le_div_iff_mul_le (.inl hn) (by simp), mul_comm]
      exact_mod_cast h3
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ?_
      (.of_forall fun _ => zero_le) key
    have h := ENNReal.Tendsto.const_mul (a := 2) ENNReal.tendsto_inv_nat_nhds_zero (.inr (by simp))
    rw [mul_zero] at h
    rw [← prod_atTop_atTop_eq]
    exact (h.comp tendsto_snd).congr fun i => (div_eq_mul_inv _ _).symm

/-- An amenable group has Følner sets: otherwise the products of the finite sets with one finite set
would be at least twice as large, and by Hall's theorem the group would contain two disjoint copies
of itself. -/
theorem hasFolnerSets_of_isAmenable (hG : IsAmenable G) : HasFolnerSets G := by
  classical
  by_contra hS
  simp only [HasFolnerSets, not_forall, not_exists, not_and, not_le] at hS
  obtain ⟨S, N, hS⟩ := hS
  -- the products with one finite set are larger
  have h1 (F : Finset G) : (N + 1) * F.card ≤ N * (insert 1 S * F).card := by
    obtain rfl | hF := F.eq_empty_or_nonempty
    · simp
    obtain ⟨s, hs, h⟩ := hS F hF
    have h2 : F ∪ (F.filter fun x => s * x ∉ F).image (s * ·) ⊆ insert 1 S * F := by
      refine Finset.union_subset (fun x hx => ?_) fun x hx => ?_
      · exact Finset.mem_mul.2 ⟨1, by simp, x, hx, one_mul x⟩
      · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
        exact Finset.mul_mem_mul (Finset.mem_insert_of_mem hs) (Finset.mem_filter.1 hy).1
    have h3 : Disjoint F ((F.filter fun x => s * x ∉ F).image (s * ·)) := by
      refine Finset.disjoint_left.2 fun x hx hx' => ?_
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx'
      exact (Finset.mem_filter.1 hy).2 hx
    have h4 := Finset.card_le_card h2
    rw [Finset.card_union_of_disjoint h3, Finset.card_image_of_injective _ (mul_right_injective s)]
      at h4
    nlinarith
  have h2 (k : ℕ) (F : Finset G) : (N + 1) ^ k * F.card ≤ N ^ k * ((insert 1 S) ^ k * F).card := by
    induction k with
    | zero => simp
    | succ k ih =>
      have := h1 ((insert 1 S) ^ k * F)
      rw [← mul_assoc, ← pow_succ'] at this
      calc (N + 1) ^ (k + 1) * F.card = (N + 1) * ((N + 1) ^ k * F.card) := by ring
        _ ≤ (N + 1) * (N ^ k * ((insert 1 S) ^ k * F).card) := Nat.mul_le_mul_left _ ih
        _ = N ^ k * ((N + 1) * ((insert 1 S) ^ k * F).card) := by ring
        _ ≤ N ^ k * (N * ((insert 1 S) ^ (k + 1) * F).card) := Nat.mul_le_mul_left _ this
        _ = N ^ (k + 1) * ((insert 1 S) ^ (k + 1) * F).card := by ring
  have hN : 0 < N := Nat.pos_of_ne_zero fun h => by
    obtain ⟨s, -, h'⟩ := hS {1} (Finset.singleton_nonempty 1)
    simp [h] at h'
  have h3 (F : Finset G) : 2 * F.card ≤ ((insert 1 S) ^ N * F).card := by
    have hb : 2 * N ^ N ≤ (N + 1) ^ N := by
      have h : (0 : ℝ) < N := by exact_mod_cast hN
      have := one_add_mul_le_pow (a := (1 / N : ℝ)) (by linarith [div_pos one_pos h]) N
      rw [mul_one_div_cancel h.ne', one_add_one_eq_two, one_add_div h.ne', div_pow,
        le_div_iff₀ (pow_pos h N)] at this
      exact_mod_cast this
    refine Nat.le_of_mul_le_mul_left ?_ (pow_pos hN N)
    calc N ^ N * (2 * F.card) = 2 * N ^ N * F.card := by ring
      _ ≤ (N + 1) ^ N * F.card := Nat.mul_le_mul_right _ hb
      _ ≤ _ := h2 N F
  -- two disjoint copies of the group
  obtain ⟨f, hf, hfL⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective
    fun a : G × Bool => ((insert 1 S) ^ N).image (· * a.1)).1 fun A => by
      have h4 : (A.biUnion fun a => ((insert 1 S) ^ N).image (· * a.1)) =
          (insert 1 S) ^ N * A.image Prod.fst := by
        ext x
        simp only [Finset.mem_biUnion, Finset.mem_mul, Finset.mem_image]
        constructor
        · rintro ⟨a, ha, y, hy, rfl⟩
          exact ⟨y, hy, _, ⟨a, ha, rfl⟩, rfl⟩
        · rintro ⟨y, hy, _, ⟨a, ha, rfl⟩, rfl⟩
          exact ⟨a, ha, y, hy, rfl⟩
      have h5 : A ⊆ A.image Prod.fst ×ˢ Finset.univ := fun a ha =>
        Finset.mem_product.2 ⟨Finset.mem_image_of_mem _ ha, Finset.mem_univ _⟩
      rw [h4]
      refine ((Finset.card_le_card h5).trans_eq ?_).trans (h3 _)
      rw [Finset.card_product, mul_comm, Finset.card_univ, Fintype.card_bool]
  have hL (x : G) (b : Bool) : f (x, b) * x⁻¹ ∈ (insert 1 S) ^ N := by
    obtain ⟨l, hl, h⟩ := Finset.mem_image.1 (hfL (x, b))
    rw [← h, mul_inv_cancel_right]
    exact hl
  refine not_disjoint_range hG (φ := fun x => f (x, false)) (ψ := fun x => f (x, true))
    (fun x y h => by simpa using hf h) (fun x y h => by simpa using hf h) (fun x => hL x false)
    (fun x => hL x true) (Set.disjoint_left.2 ?_)
  rintro _ ⟨x, rfl⟩ ⟨y, h⟩
  simpa using hf h

/-- **Følner's criterion.** The groups with the Følner sets `TopologicalFour.HasFolnerSets` are the
amenable groups `Published2.IsAmenable`. -/
theorem hasFolnerSets_iff : HasFolnerSets G ↔ IsAmenable G :=
  ⟨isAmenable_of_hasFolnerSets, hasFolnerSets_of_isAmenable⟩

variable {k : Type*} [Field k]

/-- For a group with Følner sets, the skew fields of fractions of the group algebra for the Ore sets
`TopologicalFour.oreSet` and `Published.GroupRing.oreSet` are isomorphic by exactly one isomorphism
that respects the inclusions of the group algebra. -/
theorem existsUnique_ringEquiv (hG : HasFolnerSets G) [NoZeroDivisors k[G]] :
    ∃! Φ : @OreLocalization k[G] _ k[G]⁰ (TopologicalFour.oreSet hG) k[G] _ ≃+*
        OreField k (isAmenable_of_hasFolnerSets hG),
      ∀ t : k[G], Φ (@numeratorHom _ _ _ (TopologicalFour.oreSet hG) t) = toOreField _ t := by
  obtain ⟨Φ, hΦ⟩ := exists_algEquiv_of_oreSet (T := k[G]) (K := ℤ) (TopologicalFour.oreSet hG)
    (GroupRing.oreSet (R := k) (isAmenable_of_hasFolnerSets hG))
  refine ⟨Φ.toRingEquiv, hΦ, fun Ψ hΨ => ?_⟩
  let _ := TopologicalFour.oreSet (k := k) hG
  exact RingEquiv.toRingHom_injective (ringHom_ext fun t => (hΨ t).trans (hΦ t).symm)

end Published.Links.OreSet
