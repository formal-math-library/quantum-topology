/-
Singular points of pushed pairs gathered at one vertex.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.Ends.EndsMatch
import Canon.Lemmas.HandleCalculus.LineField.Proofs.PairsComplex
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Setting.FacetConnected

/-!
# One singular point

In a surface whose triangles outside a given family of faces are chained through their sides to
the star of a vertex, pushed pairs given on that family extend with this vertex as only singular
point: the star and then, along the chains, each further triangle with the side it is entered by
are removed, what is left carries pairs without singular points, and these are pulled back along
the retractions that put the removed faces back.

## Main results

* `HandleCalculus.LineField.exists_pairs_gathering`: the extension with one singular point.
-/

noncomputable section

open Set Topology Filter Geometry Geometry.SimplicialComplex Canon Canon.Ends

namespace HandleCalculus.LineField

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {K : SimplicialComplex ℝ V}

/-- A vertex lies in a face only as one of its vertices. -/
theorem mem_of_singleton_mem_faces {y : V} (hy : {y} ∈ K.faces) {t : Finset V} (ht : t ∈ K.faces)
    (hyt : y ∈ convexHull ℝ (t : Set V)) : y ∈ t :=
  Finset.singleton_subset_iff.1
    (face_subset_of_mem hy ht (openFace_singleton y ▸ mem_singleton y) hyt)

/-- The closed star of a vertex, less the vertex, retracts onto the faces off the vertex. -/
theorem exists_retraction_star [FiniteDimensional ℝ V] (hK : K.faces.Finite)
    {y : V} {A : Set (Finset V)}
    (hA : ∀ t, t ∈ A ↔ t ∈ K.faces ∧ y ∈ t) :
    ∃ r : V → V, ContinuousOn r ((⋃ t ∈ A, convexHull ℝ (t : Set V)) \ {y}) ∧
      MapsTo r ((⋃ t ∈ A, convexHull ℝ (t : Set V)) \ {y})
        ((⋃ t ∈ K.faces \ A, convexHull ℝ (t : Set V)) ∩ ⋃ t ∈ A, convexHull ℝ (t : Set V)) ∧
      ∀ z ∈ (⋃ t ∈ K.faces \ A, convexHull ℝ (t : Set V)) ∩
        ⋃ t ∈ A, convexHull ℝ (t : Set V), r z = z := by
  classical
  have hlt : ∀ t ∈ A, ∀ z ∈ convexHull ℝ (t : Set V), z ≠ y → 0 < 1 - bary K y z := by
    intro t ht z hz hne
    obtain ⟨htK, hyt⟩ := (hA t).1 ht
    obtain ⟨h0, -, h1, he⟩ := bary_spec htK hz
    rw [← Finset.add_sum_erase _ _ hyt] at h1 he
    have hpos : ∀ v ∈ t.erase y, 0 ≤ bary K v z := fun v _ => h0 v
    by_contra hle
    have hsum := Finset.sum_nonneg hpos
    have hrest := (Finset.sum_eq_zero_iff_of_nonneg hpos).1 (by linarith)
    rw [Finset.sum_eq_zero hrest, add_zero] at h1
    exact hne (by rw [← he, h1, one_smul,
      Finset.sum_eq_zero fun v hv => by rw [hrest v hv, zero_smul], add_zero])
  refine ⟨fun z => y + (1 - bary K y z)⁻¹ • (z - y), ?_, fun z hz => ?_, fun z hz => ?_⟩
  · have hsub : (⋃ t ∈ A, convexHull ℝ (t : Set V)) \ {y} ⊆ K.space := fun z hz => by
      obtain ⟨t, ht, hzt⟩ := mem_iUnion₂.1 hz.1
      exact K.convexHull_subset_space ((hA t).1 ht).1 hzt
    refine continuousOn_const.add (((continuousOn_const.sub
      ((continuousOn_bary hK y).mono hsub)).inv₀ fun z hz => ?_).smul
        (continuousOn_id.sub continuousOn_const))
    obtain ⟨t, ht, hzt⟩ := mem_iUnion₂.1 hz.1
    exact (hlt t ht z hzt hz.2).ne'
  · obtain ⟨t, ht, hzt⟩ := mem_iUnion₂.1 hz.1
    obtain ⟨htK, hyt⟩ := (hA t).1 ht
    obtain ⟨h0, -, h1, he⟩ := bary_spec htK hzt
    have hlt := hlt t ht z hzt hz.2
    rw [← Finset.add_sum_erase _ _ hyt] at h1 he
    have hr : y + (1 - bary K y z)⁻¹ • (z - y) =
        ∑ v ∈ t.erase y, ((1 - bary K y z)⁻¹ * bary K v z) • v := by
      have e : z - y = ∑ v ∈ t.erase y, bary K v z • v - (1 - bary K y z) • y := by
        nth_rw 1 [← he]
        module
      rw [e, smul_sub, smul_smul, inv_mul_cancel₀ hlt.ne', one_smul, Finset.smul_sum,
        add_sub_cancel]
      simp only [smul_smul]
    have hmem : y + (1 - bary K y z)⁻¹ • (z - y) ∈ convexHull ℝ (t.erase y : Set V) := by
      rw [hr]
      refine (convex_convexHull ℝ _).sum_mem (fun v _ => mul_nonneg (inv_nonneg.2 hlt.le) (h0 v))
        ?_ fun v hv => subset_convexHull ℝ _ hv
      rw [← Finset.mul_sum, show ∑ v ∈ t.erase y, bary K v z = 1 - bary K y z by linarith,
        inv_mul_cancel₀ hlt.ne']
    have hne : (t.erase y).Nonempty :=
      Finset.coe_nonempty.1 (convexHull_nonempty_iff.1 ⟨_, hmem⟩)
    refine ⟨mem_iUnion₂.2 ⟨t.erase y, ⟨K.down_closed htK (Finset.erase_subset _ _) hne,
      fun h => Finset.notMem_erase y t ((hA _).1 h).2⟩, hmem⟩, mem_iUnion₂.2 ⟨t, ht, ?_⟩⟩
    exact convexHull_mono (Finset.coe_subset.2 (Finset.erase_subset _ _)) hmem
  · obtain ⟨t, ⟨htK, htA⟩, hzt⟩ := mem_iUnion₂.1 hz.1
    have h0 := (bary_spec htK hzt).2.1 y fun hyt => htA ((hA t).2 ⟨htK, hyt⟩)
    simp [h0]

/-- A triangle retracts onto two of its sides. -/
theorem exists_retraction_sides [DecidableEq V] [FiniteDimensional ℝ V] (hK : K.faces.Finite)
    {a : Finset V} (ha : a ∈ K.faces) {p q x : V} (hpq : p ≠ q) (hpx : p ≠ x) (hqx : q ≠ x)
    (hae : a = {p, q, x}) :
    ∃ r : V → V, ContinuousOn r (convexHull ℝ (a : Set V)) ∧
      (∀ z ∈ convexHull ℝ (a : Set V), r z ∈ convexHull ℝ (a.erase p : Set V) ∨
        r z ∈ convexHull ℝ (a.erase q : Set V)) ∧
      ∀ t ∈ K.faces, ¬ (p ∈ t ∧ q ∈ t) → ∀ z ∈ convexHull ℝ (a : Set V),
        z ∈ convexHull ℝ (t : Set V) → r z = z := by
  refine ⟨fun z => z + min (bary K p z) (bary K q z) • (x + x - p - q),
    continuousOn_id.add ((ContinuousOn.mono (ContinuousOn.inf (continuousOn_bary hK p)
      (continuousOn_bary hK q)) (K.convexHull_subset_space ha)).smul continuousOn_const),
    fun z hz => ?_,
    fun t ht hpqt z hz hzt => ?_⟩
  · obtain ⟨h0, -, h1, he⟩ := bary_spec ha hz
    set m := min (bary K p z) (bary K q z)
    have hsum : ∀ F : V → ℝ, ∑ v ∈ a, F v = F p + (F q + F x) := fun F => by
      rw [hae, Finset.sum_insert (by simp [hpq, hpx]), Finset.sum_pair hqx]
    have hsum' : ∀ F : V → V, ∑ v ∈ a, F v = F p + (F q + F x) := fun F => by
      rw [hae, Finset.sum_insert (by simp [hpq, hpx]), Finset.sum_pair hqx]
    have key : ∀ c ∈ ({p, q} : Finset V), bary K c z = m →
        z + m • (x + x - p - q) ∈ convexHull ℝ (a.erase c : Set V) := by
      intro c hc hcm
      let w : V → ℝ := fun v => if v = x then bary K x z + 2 * m else bary K v z - m
      have hw0 : ∀ v ∈ a, 0 ≤ w v := fun v hv => by
        simp only [hae, Finset.mem_insert, Finset.mem_singleton] at hv
        have hm0 : 0 ≤ m := le_min (h0 p) (h0 q)
        rcases hv with rfl | rfl | rfl
        · simp only [w, hpx, if_false, sub_nonneg]
          exact min_le_left _ _
        · simp only [w, hqx, if_false, sub_nonneg]
          exact min_le_right _ _
        · simpa [w] using add_nonneg (h0 v) (mul_nonneg zero_le_two hm0)
      have hwc : w c = 0 := by
        have hcx : c ≠ x := by
          rcases Finset.mem_insert.1 hc with rfl | h
          · exact hpx
          · exact Finset.mem_singleton.1 h ▸ hqx
        simp [w, hcx, hcm]
      have hca : c ∈ a := by
        rw [hae]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hc ⊢
        tauto
      have hmem : ∑ v ∈ a.erase c, w v • v ∈ convexHull ℝ (a.erase c : Set V) := by
        refine (convex_convexHull ℝ _).sum_mem (fun v hv => hw0 v (Finset.mem_of_mem_erase hv)) ?_
          fun v hv => subset_convexHull ℝ _ hv
        rw [Finset.sum_erase _ hwc, hsum]
        rw [hsum] at h1
        simp only [w, hpx, hqx, if_false, if_true]
        linarith
      have hrw : ∑ v ∈ a.erase c, w v • v = z + m • (x + x - p - q) := by
        rw [Finset.sum_erase _ (by simp [hwc]), hsum']
        rw [hsum'] at he
        nth_rw 1 [← he]
        simp only [w, hpx, hqx, if_false, if_true]
        module
      exact hrw ▸ hmem
    rcases le_total (bary K p z) (bary K q z) with h | h
    · exact .inl (key p (by simp) (min_eq_left h).symm)
    · exact .inr (key q (by simp) (min_eq_right h).symm)
  · obtain ⟨h0, hout, -, -⟩ := bary_spec ht hzt
    have hm : min (bary K p z) (bary K q z) = 0 := by
      by_cases hp : p ∈ t
      · rw [hout q fun hq => hpqt ⟨hp, hq⟩, min_eq_right (h0 p)]
      · rw [hout p hp, min_eq_left (h0 q)]
    simp [hm]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {W X : Set E} {f : V → E}
  {B : Set V} {P₀ : V → ℝ → Sym2 E}

/-- **One singular point.**  Pushed pairs on a family of faces extend over a surface with a given
vertex as only singular point, when the triangles outside the family are chained through their
sides to the star of the vertex, which lies in one patch. -/
theorem exists_pairs_gathering [DecidableEq V] [FiniteDimensional ℝ V]
    (hK : K.IsCombinatorialManifoldWithBoundary 2)
    (htri : ∀ e ∈ K.faces, e.card = 2 → {w | w ∈ K.faces ∧ e ⊆ w ∧ w.card = 3}.ncard ≤ 2)
    (hXW : X ⊆ W) (hf : ContinuousOn f K.space) {F₀ : Set (Finset V)} (hF₀ : F₀ ⊆ K.faces)
    (hdown : ∀ t ∈ F₀, ∀ u ⊆ t, u.Nonempty → u ∈ F₀)
    (hpatch : ∀ t ∈ K.faces, t ∉ F₀ → Disjoint (convexHull ℝ (t : Set V)) B ∧
      ∃ g O, IsPatch W X g O ∧ MapsTo f (convexHull ℝ (t : Set V)) (O ∩ X))
    {y₀ : V} (hy₀ : {y₀} ∈ K.faces) (hy₀F : ∀ t ∈ K.faces, y₀ ∈ t → t ∉ F₀)
    (hstar : ∃ g O, IsPatch W X g O ∧
      ∀ t ∈ K.faces, y₀ ∈ t → MapsTo f (convexHull ℝ (t : Set V)) (O ∩ X))
    (hedge : ∀ e ∈ F₀, e.card = 2 → ∀ a ∈ K.faces, ∀ b ∈ K.faces, a.card = 3 → b.card = 3 →
      e ⊆ a → e ⊆ b → a ∉ F₀ → b ∉ F₀ → a = b)
    (hchain : ∀ t ∈ K.faces, t.card = 3 → t ∉ F₀ → ∃ t₀, y₀ ∈ t₀ ∧
      Relation.ReflTransGen (fun a b => b ∉ F₀ ∧ ShareFacet K 2 a b) t₀ t)
    (h₀ : ∀ y ∈ ⋃ t ∈ F₀, convexHull ℝ (t : Set V), y ∉ B →
      HasPairs W X f (⋃ t ∈ F₀, convexHull ℝ (t : Set V)) P₀ y) :
    ∃ P, EqOn P P₀ (⋃ t ∈ F₀, convexHull ℝ (t : Set V)) ∧
      ∀ y ∈ K.space, y ∉ B → y ≠ y₀ → HasPairs W X f K.space P y := by
  classical
  have hfin := hK.1
  have hclosed : ∀ F : Set (Finset V), F ⊆ K.faces →
      IsClosed (⋃ t ∈ F, convexHull ℝ (t : Set V)) := fun F hF ↦
    (hfin.subset hF).isClosed_biUnion fun t _ ↦ t.finite_toSet.isClosed_convexHull ℝ
  have hcard : ∀ t ∈ K.faces, t.card ≤ 3 := fun t ht =>
    card_le_of_isCombinatorialManifoldWithBoundary (m := 1) hK ht
  let hull : Set (Finset V) → Set V := fun D => ⋃ t ∈ K.faces \ D, convexHull ℝ (t : Set V)
  let Good : Set (Finset V) → Prop := fun D => ∀ Q : V → ℝ → Sym2 E,
    (∀ y ∈ hull D, y ∉ B → HasPairs W X f (hull D) Q y) →
      ∃ P, EqOn P Q (hull D) ∧ ∀ y ∈ K.space, y ∉ B → y ≠ y₀ → HasPairs W X f K.space P y
  let D₀ : Set (Finset V) := {t | t ∈ K.faces ∧ y₀ ∈ t}
  let 𝒟 : Set (Set (Finset V)) := {D | D ⊆ K.faces ∧ D₀ ⊆ D ∧ Disjoint D F₀ ∧
    (∀ t ∈ D, ∀ u ∈ K.faces, t ⊆ u → u ∈ D) ∧ Good D}
  -- the star of the vertex
  have hD₀ : D₀ ∈ 𝒟 := by
    refine ⟨fun t ht => ht.1, Subset.rfl, disjoint_left.2 fun t ht => hy₀F t ht.1 ht.2,
      fun t ht u hu htu => ⟨hu, htu ht.2⟩, fun Q hQ => ?_⟩
    obtain ⟨g, O, hg, hgO⟩ := hstar
    set T := ⋃ t ∈ D₀, convexHull ℝ (t : Set V) with hT
    have hTB : ∀ z ∈ T, z ∉ B := fun z hz => by
      obtain ⟨t, ht, hzt⟩ := mem_iUnion₂.1 hz
      exact disjoint_left.1 (hpatch t ht.1 (hy₀F t ht.1 ht.2)).1 hzt
    have hTsub : T ⊆ K.space := iUnion₂_subset fun t ht => K.convexHull_subset_space ht.1
    obtain ⟨r, hr, hrm, hrid⟩ := exists_retraction_star hfin (A := D₀) fun t => Iff.rfl
    obtain ⟨P, hP, h⟩ := exists_pairs_retract hg hXW (hclosed _ sdiff_subset)
      (hclosed D₀ fun t ht => ht.1) (hf.mono hTsub) (fun z hz => by
        obtain ⟨t, ht, hzt⟩ := mem_iUnion₂.1 hz
        exact hgO t ht.1 ht.2 hzt) hr hrm hrid (fun z hz => hTB z hz.2) hQ
    have hspace : hull D₀ ∪ T = K.space := by
      refine Subset.antisymm (union_subset (iUnion₂_subset fun t ht =>
        K.convexHull_subset_space ht.1) hTsub) fun z hz => ?_
      obtain ⟨t, ht, hzt⟩ := mem_space_iff.1 hz
      by_cases htD : t ∈ D₀
      exacts [.inr (mem_iUnion₂.2 ⟨t, htD, hzt⟩), .inl (mem_iUnion₂.2 ⟨t, ⟨ht, htD⟩, hzt⟩)]
    rw [hspace] at h
    exact ⟨P, hP, fun y hy hyB hy0 => h y hy hyB hy0⟩
  obtain ⟨D, ⟨hDK, hD₀D, hDF, hup, hgood⟩, hmax⟩ :=
    Set.Finite.exists_maximal (s := 𝒟) (hfin.powerset.subset fun D hD => hD.1) ⟨D₀, hD₀⟩
  -- every triangle outside the family is removed
  have hstep : ∀ a b, b ∉ F₀ → ShareFacet K 2 a b → a ∈ D → b ∈ D := by
    rintro a b hbF ⟨ha, hb, hac, hbc, hec⟩ haD
    by_contra hbD
    set e := a ∩ b with he
    have heK : e ∈ K.faces := K.down_closed ha Finset.inter_subset_left
      (Finset.card_pos.1 (by omega))
    have heD : e ∉ D := fun h => hbD (hup e h b hb Finset.inter_subset_right)
    have haF : a ∉ F₀ := disjoint_left.1 hDF haD
    have hab : a ≠ b := fun h => hbD (h ▸ haD)
    have heF : e ∉ F₀ := fun h => hab (hedge e h hec a ha b hb hac hbc Finset.inter_subset_left
      Finset.inter_subset_right haF hbF)
    have hup' : ∀ u ∈ K.faces, e ⊆ u → u = e ∨ u = a ∨ u = b := fun u hu heu => by
      rcases (Finset.card_le_card heu).eq_or_lt with h | h
      · exact .inl (Finset.eq_of_subset_of_card_le heu h.ge).symm
      · by_contra hne
        simp only [not_or] at hne
        have hle := htri e heK hec
        have h3 : ({u, a, b} : Set (Finset V)) ⊆ {w | w ∈ K.faces ∧ e ⊆ w ∧ w.card = 3} := by
          rintro w (rfl | rfl | rfl)
          exacts [⟨hu, heu, by have := hcard w hu; omega⟩, ⟨ha, Finset.inter_subset_left, hac⟩,
            ⟨hb, Finset.inter_subset_right, hbc⟩]
        have := ncard_le_ncard h3 (hfin.subset fun w hw => hw.1)
        rw [ncard_insert_of_notMem (by simp [hne.2.1, hne.2.2]), ncard_pair hab] at this
        omega
    set D' := insert b (insert e D) with hD'
    have hsubD : D ⊆ D' := (subset_insert _ _).trans (subset_insert _ _)
    refine hbD (hmax (y := D') ⟨?_, hD₀D.trans hsubD, ?_, ?_, fun Q hQ => ?_⟩ hsubD
      (mem_insert _ _))
    · exact insert_subset hb (insert_subset heK hDK)
    · exact disjoint_insert_left.2 ⟨hbF, disjoint_insert_left.2 ⟨heF, hDF⟩⟩
    · rintro t (rfl | rfl | ht) u hu htu
      · exact .inl (Finset.eq_of_subset_of_card_le htu (by have := hcard u hu; omega)).symm
      · rcases hup' u hu htu with rfl | rfl | rfl
        exacts [.inr (.inl rfl), .inr (.inr haD), .inl rfl]
      · exact .inr (.inr (hup t ht u hu htu))
    -- the triangle is put back with the side
    obtain ⟨p, q, hpq, hepq⟩ := Finset.card_eq_two.1 hec
    obtain ⟨x, hxb, hxe⟩ := Finset.exists_mem_notMem_of_card_lt_card (show e.card < b.card by omega)
    have hbe : b = {p, q, x} := by
      refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
      · have : e ⊆ b := Finset.inter_subset_right
        rw [hepq] at this
        simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff] at this ⊢
        exact ⟨this.1, this.2, hxb⟩
      · rw [hepq] at hxe
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hxe
        rw [hbc, Finset.card_insert_of_notMem (by simp [hpq, Ne.symm hxe.1]),
          Finset.card_pair (Ne.symm hxe.2)]
    have hpx : p ≠ x := fun h => hxe (h ▸ hepq ▸ Finset.mem_insert_self _ _)
    have hqx : q ≠ x := fun h => hxe (h ▸ hepq ▸ Finset.mem_insert_of_mem
      (Finset.mem_singleton_self _))
    obtain ⟨r, hr, hrm, hrid⟩ := exists_retraction_sides hfin hb hpq hpx hqx hbe
    obtain ⟨hbB, g, O, hg, hgO⟩ := hpatch b hb hbF
    have hside : ∀ c ∈ ({p, q} : Finset V),
        convexHull ℝ (b.erase c : Set V) ⊆ hull D' ∩ convexHull ℝ (b : Set V) := by
      intro c hc
      have hce : c ∈ e := hepq.symm ▸ hc
      have hcb : c ∈ b := (Finset.mem_inter.1 hce).2
      have hne : (b.erase c).Nonempty :=
        Finset.card_pos.1 (by rw [Finset.card_erase_of_mem hcb]; omega)
      refine subset_inter (subset_biUnion_of_mem (u := fun t : Finset V => convexHull ℝ (t : Set V))
        ⟨K.down_closed hb (Finset.erase_subset _ _) hne, ?_⟩)
        (convexHull_mono (Finset.coe_subset.2 (Finset.erase_subset _ _)))
      rintro (h | h | h)
      · exact Finset.notMem_erase c b (h.symm ▸ hcb)
      · exact Finset.notMem_erase c b (h.symm ▸ hce)
      · exact hbD (hup _ h b hb (Finset.erase_subset _ _))
    have hr' : MapsTo r (convexHull ℝ (b : Set V) \ {y₀})
        (hull D' ∩ convexHull ℝ (b : Set V)) := fun z hz => (hrm z hz.1).elim
      (fun h => hside p (by simp) h) fun h => hside q (by simp) h
    obtain ⟨Q', hQ', h⟩ := exists_pairs_retract hg hXW (hclosed _ sdiff_subset)
      (b.finite_toSet.isClosed_convexHull ℝ) (hf.mono (K.convexHull_subset_space hb)) hgO
      (hr.mono sdiff_subset) hr' (fun z hz => by
        obtain ⟨t, ⟨htK, htD⟩, hzt⟩ := mem_iUnion₂.1 hz.1
        refine hrid t htK (fun hpt => htD ?_) z hz.2 hzt
        rcases hup' t htK (hepq ▸ Finset.insert_subset hpt.1
          (Finset.singleton_subset_iff.2 hpt.2)) with rfl | rfl | rfl
        exacts [.inr (.inl rfl), .inr (.inr haD), .inl rfl])
      (fun z hz => disjoint_left.1 hbB hz.2) hQ
    have hunion : hull D' ∪ convexHull ℝ (b : Set V) = hull D := by
      refine Subset.antisymm (union_subset (biUnion_subset_biUnion_left (sdiff_subset_sdiff_right
        hsubD)) (subset_biUnion_of_mem (u := fun t : Finset V => convexHull ℝ (t : Set V))
          ⟨hb, hbD⟩)) fun z hz => ?_
      obtain ⟨t, ⟨htK, htD⟩, hzt⟩ := mem_iUnion₂.1 hz
      by_cases htD' : t ∈ D'
      · refine .inr (convexHull_mono (Finset.coe_subset.2 ?_) hzt)
        rcases htD' with rfl | rfl | h
        exacts [subset_rfl, Finset.inter_subset_right, absurd h htD]
      · exact .inl (mem_iUnion₂.2 ⟨t, ⟨htK, htD'⟩, hzt⟩)
    rw [hunion] at h
    obtain ⟨P, hP, hPh⟩ := hgood Q' fun y hy hyB => h y hy hyB fun hy0 => by
      obtain ⟨t, ⟨htK, htD⟩, hyt⟩ := mem_iUnion₂.1 hy
      exact htD (hD₀D ⟨htK, mem_of_singleton_mem_faces hy₀ htK (hy0 ▸ hyt)⟩)
    exact ⟨P, fun z hz => (hP (hunion ▸ .inl hz)).trans (hQ' hz), hPh⟩
  have htriD : ∀ t ∈ K.faces, t.card = 3 → t ∉ D → t ∈ F₀ := fun t ht htc htD => by
    by_contra htF
    obtain ⟨t₀, hy₀t, hc⟩ := hchain t ht htc htF
    suffices ∀ u, Relation.ReflTransGen (fun a b => b ∉ F₀ ∧ ShareFacet K 2 a b) t₀ u →
        u ∈ K.faces → u ∈ D from htD (this t hc ht)
    intro u hu
    induction hu with
    | refl => exact fun h => hD₀D ⟨h, hy₀t⟩
    | tail _ hab ih => exact fun _ => hstep _ _ hab.1 hab.2 (ih hab.2.1)
  -- what is left
  let L : SimplicialComplex ℝ V :=
    { faces := K.faces \ D
      isRelLowerSet_faces := fun t ht => ⟨K.nonempty_of_mem_faces ht.1, fun u hut hu =>
        ⟨K.down_closed ht.1 hut hu, fun h => ht.2 (hup u h t ht.1 hut)⟩⟩
      indep := fun ht => K.indep ht.1
      inter_subset_convexHull := fun hs ht => K.inter_subset_convexHull hs.1 ht.1 }
  obtain ⟨Q, S, hQ, hS, hS2, hQS⟩ := exists_pairs_complex (C := L) (B := B) (P₀ := P₀)
    (hfin.subset sdiff_subset) (fun t ht => hcard t ht.1) hXW
    (hf.mono (iUnion₂_subset fun t ht => K.convexHull_subset_space ht.1))
    (fun t ht => ⟨hF₀ ht, fun h => disjoint_left.1 hDF h ht⟩) hdown
    (fun t ht htF => hpatch t ht.1 htF) h₀
  have hSe : ∀ y, y ∉ S := fun y hy => by
    obtain ⟨hyL, hyn⟩ := hS hy
    obtain ⟨t, ht, hyt⟩ := mem_space_iff.1 hyL
    refine hS2 y hy t ht ?_ hyt
    by_contra hlt
    exact hyn (.inr (mem_iUnion₂.2 ⟨t, htriD t ht.1 (by have := hcard t ht.1; omega) ht.2, hyt⟩))
  obtain ⟨P, hP, h⟩ := hgood Q fun y hy hyB => hQS y hy hyB (hSe y)
  refine ⟨P, fun z hz => (hP ?_).trans (hQ hz), h⟩
  obtain ⟨t, ht, hzt⟩ := mem_iUnion₂.1 hz
  exact mem_iUnion₂.2 ⟨t, ⟨hF₀ ht, fun hd => disjoint_left.1 hDF hd ht⟩, hzt⟩

end HandleCalculus.LineField

end
