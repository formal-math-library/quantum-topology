/-
The horn of an elementary collapse.
-/
import Canon.Lemmas.HandleCalculus.Collapse.Adapted

/-!
# Horns

In an elementary collapse the removed simplex is swept out from the horn, its intersection with
what remains, along the direction from the apex to the centre of the free face.

* `HandleCalculus.exists_horn`: this description.
* `HandleCalculus.space_restrictFaces_convexHull`: the part in a face of a subdivided complex is
  a subcomplex.
-/

open Set Geometry Geometry.SimplicialComplex

namespace HandleCalculus

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- A point of a face of a subdivision that lies in a smaller face of the complex lies in a part
of that face inside the smaller one. -/
theorem exists_part_mem_convexHull {L : SimplicialComplex ℝ E} {w s : Finset E} (p : E → Prop)
    [DecidablePred p] (hw : w ∈ L.faces)
    (hsw : convexHull ℝ (s : Set E) ⊆ convexHull ℝ (w : Set E))
    {x : E} (hxs : x ∈ convexHull ℝ (s : Set E))
    (hxw : x ∈ convexHull ℝ ((w.filter p : Finset E) : Set E)) :
    ∃ s' ⊆ s, x ∈ convexHull ℝ (s' : Set E) ∧
      convexHull ℝ (s' : Set E) ⊆ convexHull ℝ ((w.filter p : Finset E) : Set E) := by
  classical
  obtain ⟨c₀, hc₀⟩ := exists_affineMap_weights L hw
  let c : E → E →ᵃ[ℝ] ℝ := fun z => (Finsupp.lapply z).toAffineMap.comp c₀
  have hv1 : ∀ z ∈ w, c₀ z = Finsupp.single z 1 := fun z hz => by
    have := hc₀ (Finsupp.single z 1)
      (subset_convexHull ℝ _ (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hz)))
    rwa [weightedSum_single, one_smul] at this
  have hc : ∀ z ∈ w, c z z = 1 ∧ ∀ u ∈ w, u ≠ z → c z u = 0 := fun z hz =>
    ⟨by simp [c, hv1 z hz], fun u hu huz => by simp [c, hv1 u hu, huz]⟩
  obtain ⟨a, ha0, ha1, hax⟩ := Finset.mem_convexHull'.1 hxs
  refine ⟨s.filter fun q => a q ≠ 0, Finset.filter_subset _ _, ?_,
    convexHull_min ?_ (convex_convexHull ℝ _)⟩
  · refine Finset.mem_convexHull'.2 ⟨a, fun v hv => ha0 v (Finset.mem_filter.1 hv).1, ?_, ?_⟩
    · rw [Finset.sum_filter_ne_zero, ha1]
    · rw [← hax]
      exact Finset.sum_filter_of_ne fun v _ h hw => h (by rw [hw, zero_smul])
  intro q hq
  obtain ⟨hqs, hqa⟩ := Finset.mem_filter.1 hq
  have hqw := hsw (subset_convexHull ℝ _ hqs)
  obtain ⟨hq0, hq1, hqx⟩ := coord_of_mem_convexHull hc hqw
  have hzero : ∀ z ∈ w, z ∉ w.filter p → c z q = 0 := by
    intro z hz hzp
    have e := coord_eq_zero_of_notMem hc (Finset.filter_subset p w) hxw hz hzp
    rw [← hax, affineMap_apply_sum_smul _ _ _ ha1] at e
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun u hu => mul_nonneg (ha0 u hu)
      ((coord_of_mem_convexHull hc (hsw (subset_convexHull ℝ _ hu))).1 z hz)).1 e q hqs
    exact (mul_eq_zero.1 h0).resolve_left hqa
  refine Finset.mem_convexHull'.2 ⟨fun z => c z q, fun z hz => hq0 z (Finset.mem_filter.1 hz).1,
    ?_, ?_⟩
  · rw [← hq1]
    exact Finset.sum_subset (Finset.filter_subset p w) hzero
  · refine (Finset.sum_subset (Finset.filter_subset p w) fun z hz hzp => ?_).trans hqx
    show c z q • z = 0
    rw [hzero z hz hzp, zero_smul]

/-- Faces of a subdivision of a subcomplex inside a face of the whole complex fill the part of
the polyhedron in that face. -/
theorem space_restrictFaces_convexHull {S L R : SimplicialComplex ℝ E} {σ : Finset E}
    (hσ : σ ∈ S.faces) (hLS : L.faces ⊆ S.faces)
    (href : ∀ s ∈ R.faces, ∃ t ∈ L.faces, convexHull ℝ (s : Set E) ⊆ convexHull ℝ (t : Set E)) :
    (restrictFaces R (fun s => convexHull ℝ (s : Set E) ⊆ convexHull ℝ (σ : Set E))
      fun _ _ hts hs => (convexHull_mono (Finset.coe_subset.2 hts)).trans hs).space =
      R.space ∩ convexHull ℝ (σ : Set E) := by
  classical
  ext x
  constructor
  · intro hx
    obtain ⟨s, ⟨hs, hsσ⟩, hxs⟩ := mem_space_iff.1 hx
    exact ⟨R.convexHull_subset_space hs hxs, hsσ hxs⟩
  · rintro ⟨hxR, hxσ⟩
    obtain ⟨s, hs, hxs⟩ := mem_space_iff.1 hxR
    obtain ⟨w, hw, hsw⟩ := href s hs
    have hxw : x ∈ convexHull ℝ ((w.filter (· ∈ σ) : Finset E) : Set E) := by
      rw [Finset.filter_mem_eq_inter, Finset.coe_inter]
      exact S.inter_subset_convexHull (hLS hw) hσ ⟨hsw hxs, hxσ⟩
    obtain ⟨s', hs', hxs', hsub⟩ := exists_part_mem_convexHull (· ∈ σ) hw hsw hxs hxw
    refine mem_space_iff.2 ⟨s', ⟨R.down_closed hs hs'
      (Finset.coe_nonempty.1 (convexHull_nonempty_iff.1 ⟨x, hxs'⟩)), hsub.trans ?_⟩, hxs'⟩
    exact convexHull_mono fun z hz => (Finset.mem_filter.1 hz).2

/-- **The horn of an elementary collapse.** The removed simplex `σ` consists of the segments in
the direction `d` over the horn `L.space ∩ σ`, of lengths given by `ℓ`; none of these lines meets
the horn twice, and the height of a point over the horn is the least value of finitely many
affine functionals. -/
theorem exists_horn {S L : SimplicialComplex ℝ E} (h : IsElementaryCollapse S L) :
    ∃ (σ : Finset E) (d : E) (ℓ : E →ᵃ[ℝ] ℝ) (F : Finset (E →ᵃ[ℝ] ℝ)),
      σ ∈ S.faces ∧ L.faces ⊆ S.faces ∧ F.Nonempty ∧
      S.space = L.space ∪ convexHull ℝ (σ : Set E) ∧
      (∀ x ∈ L.space ∩ convexHull ℝ (σ : Set E), ∀ x' ∈ L.space ∩ convexHull ℝ (σ : Set E),
        ∀ t : ℝ, x + t • d = x' → t = 0) ∧
      (∀ x ∈ L.space ∩ convexHull ℝ (σ : Set E), 0 ≤ ℓ x) ∧
      {z | ∃ x ∈ L.space ∩ convexHull ℝ (σ : Set E), ∃ t ∈ Icc 0 (ℓ x), z = x + t • d} =
        convexHull ℝ (σ : Set E) ∧
      ∀ x ∈ convexHull ℝ (σ : Set E), ∀ f ∈ F, (∀ g ∈ F, f x ≤ g x) →
        x + -f x • d ∈ L.space ∩ convexHull ℝ (σ : Set E) := by
  classical
  obtain ⟨σ, τ, hσ, hτ, hτσ, hcard, hfree, hL⟩ := h
  have hLS : L.faces ⊆ S.faces := hL ▸ sdiff_subset
  have hτne := S.nonempty_of_mem_faces hτ
  obtain ⟨v, hv⟩ := Finset.card_eq_one.1 (show (σ \ τ).card = 1 by
    rw [Finset.card_sdiff_of_subset hτσ]; omega)
  have hvmem : v ∈ σ ∧ v ∉ τ := Finset.mem_sdiff.1 (hv ▸ Finset.mem_singleton_self v)
  have hστ : ∀ z ∈ σ, z ≠ v → z ∈ τ := fun z hz hzv => by
    by_contra e
    exact hzv (Finset.mem_singleton.1 (hv ▸ Finset.mem_sdiff.2 ⟨hz, e⟩))
  have hσeq : σ = insert v τ := (Finset.insert_subset hvmem.1 hτσ).antisymm' fun z hz => by
    by_cases e : z = v
    · exact e ▸ Finset.mem_insert_self v τ
    · exact Finset.mem_insert_of_mem (hστ z hz e)
  -- barycentric coordinates
  obtain ⟨c₀, hc₀⟩ := exists_affineMap_weights S hσ
  let c : E → E →ᵃ[ℝ] ℝ := fun z => (Finsupp.lapply z).toAffineMap.comp c₀
  have hv1 : ∀ z ∈ σ, c₀ z = Finsupp.single z 1 := fun z hz => by
    have := hc₀ (Finsupp.single z 1)
      (subset_convexHull ℝ _ (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hz)))
    rwa [weightedSum_single, one_smul] at this
  have hc : ∀ z ∈ σ, c z z = 1 ∧ ∀ u ∈ σ, u ≠ z → c z u = 0 := fun z hz =>
    ⟨by simp [c, hv1 z hz], fun u hu huz => by simp [c, hv1 u hu, huz]⟩
  have hk : (0 : ℝ) < τ.card := by exact_mod_cast hτne.card_pos
  let d : E := ∑ z ∈ τ, (τ.card : ℝ)⁻¹ • z - v
  let δ : E → ℝ := fun z => if z = v then -1 else (τ.card : ℝ)⁻¹
  have hmove : ∀ x ∈ convexHull ℝ (σ : Set E), ∀ t : ℝ,
      (∀ z ∈ σ, c z (x + t • d) = c z x + t * δ z) ∧
      ((∀ z ∈ σ, 0 ≤ c z x + t * δ z) → x + t • d ∈ convexHull ℝ (σ : Set E)) := by
    intro x hx t
    obtain ⟨-, h1, hxe⟩ := coord_of_mem_convexHull hc hx
    have hs1 : ∑ z ∈ σ, (c z x + t * δ z) = 1 := by
      rw [Finset.sum_add_distrib, h1, ← Finset.mul_sum, hσeq, Finset.sum_insert hvmem.2,
        Finset.sum_congr rfl (g := fun _ => (τ.card : ℝ)⁻¹) fun z hz => if_neg fun e : z = v =>
          hvmem.2 (e ▸ hz), Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hk.ne']
      simp [δ]
    have hse : ∑ z ∈ σ, (c z x + t * δ z) • z = x + t • d := by
      have e2 : ∑ z ∈ σ, δ z • z = d := by
        rw [hσeq, Finset.sum_insert hvmem.2,
          Finset.sum_congr rfl (g := fun z => (τ.card : ℝ)⁻¹ • z) fun z hz => by
            rw [show δ z = _ from if_neg fun e : z = v => hvmem.2 (e ▸ hz)]]
        simp [δ, d]
        abel
      simp only [add_smul, mul_smul, Finset.sum_add_distrib, hxe, ← Finset.smul_sum, e2]
    refine ⟨fun z hz => ?_, fun hnn => ?_⟩
    · rw [← hse, (coord_apply_sum_smul hc subset_rfl hs1).1 z hz]
    · exact Finset.mem_convexHull'.2 ⟨_, hnn, hs1, hse⟩
  -- the horn
  have hhorn : ∀ x, x ∈ convexHull ℝ (σ : Set E) →
      (x ∈ L.space ↔ ∃ i ∈ τ, c i x = 0) := by
    intro x hx
    constructor
    · intro hxL
      obtain ⟨w, hw, hxw⟩ := mem_space_iff.1 hxL
      have hxi := S.inter_subset_convexHull hσ (hLS hw) ⟨hx, hxw⟩
      rw [← Finset.coe_inter] at hxi
      by_contra! e
      have hsub : τ ⊆ w := fun i hi => by
        by_contra hiw
        exact e i hi (coord_eq_zero_of_notMem hc Finset.inter_subset_left hxi (hτσ hi)
          fun h => hiw (Finset.mem_inter.1 h).2)
      rw [hL] at hw
      rcases hfree w hw.1 hsub with rfl | rfl
      · exact hw.2 (Or.inr rfl)
      · exact hw.2 (Or.inl rfl)
    · rintro ⟨i, hi, hix⟩
      obtain ⟨h0, h1, hxe⟩ := coord_of_mem_convexHull hc hx
      have hvi : v ∈ σ.erase i := Finset.mem_erase.2 ⟨fun e => hvmem.2 (e ▸ hi), hvmem.1⟩
      refine mem_space_iff.2 ⟨σ.erase i, ?_, Finset.mem_convexHull'.2
        ⟨fun z => c z x, fun z hz => h0 z (Finset.mem_of_mem_erase hz), ?_, ?_⟩⟩
      · rw [hL]
        refine ⟨S.down_closed hσ (Finset.erase_subset _ _) ⟨v, hvi⟩, ?_⟩
        rintro (e | e)
        · exact Finset.notMem_erase i σ (e.symm ▸ hτσ hi)
        · exact Finset.notMem_erase i σ ((e : σ.erase i = τ).symm ▸ hi)
      · rw [← h1, ← Finset.sum_erase_add σ _ (hτσ hi), hix, add_zero]
      · rw [← Finset.sum_erase_add σ _ (hτσ hi), hix, zero_smul, add_zero] at hxe
        exact hxe
  have hbase : ∀ x ∈ convexHull ℝ (σ : Set E), ∀ i ∈ τ, (∀ j ∈ τ, c i x ≤ c j x) →
      x + -((τ.card : ℝ) * c i x) • d ∈ L.space ∩ convexHull ℝ (σ : Set E) ∧
        0 ≤ (τ.card : ℝ) * c i x ∧
          (τ.card : ℝ) * c i x ≤ c v (x + -((τ.card : ℝ) * c i x) • d) := by
      intro x hx i hi hmin
      have h0 := (coord_of_mem_convexHull hc hx).1
      set m := (τ.card : ℝ) * c i x with hm
      have hm0 : 0 ≤ m := mul_nonneg hk.le (h0 i (hτσ hi))
      have hcz : ∀ z ∈ τ, c z x + -m * δ z = c z x - c i x := fun z hz => by
        rw [show δ z = _ from if_neg fun e : z = v => hvmem.2 (e ▸ hz), hm]
        rw [neg_mul, mul_comm (τ.card : ℝ) (c i x), mul_assoc, mul_inv_cancel₀ hk.ne', mul_one]
        ring
      obtain ⟨hcoord, hin⟩ := hmove x hx (-m)
      have hzσ : x + -m • d ∈ convexHull ℝ (σ : Set E) := hin fun z hz => by
        by_cases e : z = v
        · rw [e, show δ v = -1 from if_pos rfl]
          linarith [h0 v hvmem.1]
        · rw [hcz z (hστ z hz e)]
          linarith [hmin z (hστ z hz e)]
      refine ⟨⟨(hhorn _ hzσ).2 ⟨i, hi, ?_⟩, hzσ⟩, hm0, ?_⟩
      · rw [hcoord i (hτσ hi), hcz i hi, sub_self]
      · rw [hcoord v hvmem.1, show δ v = -1 from if_pos rfl]
        linarith [h0 v hvmem.1]
  have htrans : ∀ x ∈ L.space ∩ convexHull ℝ (σ : Set E),
      ∀ x' ∈ L.space ∩ convexHull ℝ (σ : Set E), ∀ t : ℝ, 0 < t → x + t • d ≠ x' := by
    intro x hx x' hx' t ht e
    obtain ⟨i, hi, hix⟩ := (hhorn x' hx'.2).1 hx'.1
    rw [← e, (hmove x hx.2 t).1 i (hτσ hi)] at hix
    have : δ i = (τ.card : ℝ)⁻¹ := if_neg fun e : i = v => hvmem.2 (e ▸ hi)
    rw [this] at hix
    have h0 := (coord_of_mem_convexHull hc hx.2).1 i (hτσ hi)
    have : 0 < t * (τ.card : ℝ)⁻¹ := by positivity
    linarith
  refine ⟨σ, d, c v, τ.image fun i => (τ.card : ℝ) • c i, hσ, hLS, hτne.image _, ?_, ?_,
    fun x hx => (coord_of_mem_convexHull hc hx.2).1 v hvmem.1, ?_, fun x hx f hf hmin => ?_⟩
  · refine (Set.Subset.antisymm ?_ ?_)
    · intro x hx
      obtain ⟨w, hw, hxw⟩ := mem_space_iff.1 hx
      by_cases e : w ∈ L.faces
      · exact Or.inl (L.convexHull_subset_space e hxw)
      · rw [hL] at e
        have : w = σ ∨ w = τ := by
          by_contra h
          exact e ⟨hw, h⟩
        rcases this with rfl | rfl
        · exact Or.inr hxw
        · exact Or.inr (convexHull_mono (Finset.coe_subset.2 hτσ) hxw)
    · refine union_subset (fun x hx => ?_) (S.convexHull_subset_space hσ)
      obtain ⟨w, hw, hxw⟩ := mem_space_iff.1 hx
      exact S.convexHull_subset_space (hLS hw) hxw
  · intro x hx x' hx' t e
    rcases lt_trichotomy t 0 with ht | ht | ht
    · exact absurd (by rw [← e]; module) (htrans x' hx' x hx (-t) (neg_pos.2 ht))
    · exact ht
    · exact absurd e (htrans x hx x' hx' t ht)
  · ext x
    constructor
    · rintro ⟨z, hz, t, ⟨ht0, ht1⟩, rfl⟩
      have hzσ := hz.2
      refine (hmove z hzσ t).2 fun i hi => ?_
      by_cases e : i = v
      · rw [e, show δ v = -1 from if_pos rfl]
        linarith
      · rw [show δ i = _ from if_neg e]
        have := (coord_of_mem_convexHull hc hzσ).1 i hi
        have : 0 ≤ t * (τ.card : ℝ)⁻¹ := mul_nonneg ht0 (inv_nonneg.2 hk.le)
        linarith
    · intro hx
      obtain ⟨i, hi, hmin⟩ := τ.exists_min_image (fun i => c i x) hτne
      obtain ⟨hmem, h0, h1⟩ := hbase x hx i hi hmin
      exact ⟨_, hmem, _, ⟨h0, h1⟩, by module⟩
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hf
    have hk' : ∀ j, ((τ.card : ℝ) • c j) x = (τ.card : ℝ) * c j x := fun j => rfl
    simp only [Finset.forall_mem_image, hk'] at hmin
    rw [hk']
    exact (hbase x hx i hi fun j hj => le_of_mul_le_mul_left (hmin hj) hk).1

end HandleCalculus
