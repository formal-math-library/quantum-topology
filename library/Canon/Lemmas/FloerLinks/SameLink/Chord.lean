/-
Straightening an arc across a region.
-/
import Canon.Lemmas.FloerLinks.SameLink.Crosscut
import Canon.Lemmas.FloerLinks.SameLink.Polygonal
import Canon.Lemmas.FloerLinks.SameLink.Regions

/-!
# Straightening an arc across a region

An arc across a region whose image lies in a polygonal graph is moved onto the chord between its
ends, which are kept.  Where it contains an over branch near a crossing, the image of the crossing
lies inside a straight edge.

## Main results

* `FloerLinks.SameLink.exists_moves_chord`.
-/

open Set Filter Topology AffineMap GlFoam FoamCat

namespace FloerLinks.SameLink

variable {D : DrawnDiagram} {c : Fin D.numCrossings} {s s' : ℝ} {u : ℝ × ℝ}

/-- A straight germ inside a polyline without false bends runs along one of the edges. -/
theorem exists_edge_of_eventually_mem {v : ℕ → ℝ × ℝ} {n : ℕ} (hv : IsSimplePolyline v n)
    (hbend : ∀ i, i + 2 ≤ n → det2 (v (i + 1) - v i) (v (i + 2) - v (i + 1)) ≠ 0) {x : ℝ × ℝ}
    (hu : u ≠ 0) (hmem : ∀ᶠ t in 𝓝 (0 : ℝ), x + t • u ∈ polyline v n) (h0 : x ≠ v 0)
    (hn : x ≠ v n) :
    ∃ i < n, x ∈ openSegment ℝ (v i) (v (i + 1)) ∧ ∃ t : ℝ, u = t • (v (i + 1) - v i) := by
  have hx : x ∈ polyline v n := by simpa using hmem.self_of_nhds
  simp only [polyline, mem_iUnion] at hx
  obtain ⟨i, hi, hxi⟩ := hx
  -- near `x` the polyline consists of the edges through `x`
  have hnear : ∀ᶠ y in 𝓝 x, ∀ j ∈ Finset.range n, y ∈ segment ℝ (v j) (v (j + 1)) →
      x ∈ segment ℝ (v j) (v (j + 1)) := by
    refine (Finset.range n).eventually_all.2 fun j _ => ?_
    by_cases hj : x ∈ segment ℝ (v j) (v (j + 1))
    · exact Eventually.of_forall fun _ _ => hj
    · have hcl : IsClosed (segment ℝ (v j) (v (j + 1))) := by
        rw [← convexHull_pair]
        exact ((toFinite {v j, v (j + 1)}).isCompact_convexHull ℝ).isClosed
      filter_upwards [hcl.isOpen_compl.mem_nhds hj] with y hy h'
      exact absurd h' hy
  have hlim : Tendsto (fun t : ℝ => x + t • u) (𝓝 0) (𝓝 x) := by
    simpa using (tendsto_const_nhds.add (tendsto_id.smul_const u) :
      Tendsto (fun t : ℝ => x + t • u) (𝓝 0) (𝓝 (x + (0 : ℝ) • u)))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (hmem.and (hlim.eventually hnear))
  have hmeet : ∀ t, |t| < δ → ∃ j < n, x ∈ segment ℝ (v j) (v (j + 1)) ∧
      x + t • u ∈ segment ℝ (v j) (v (j + 1)) := fun t ht => by
    obtain ⟨h1, h2⟩ := hball (show dist t 0 < δ by simpa using ht)
    simp only [polyline, mem_iUnion] at h1
    obtain ⟨j, hj, hjm⟩ := h1
    exact ⟨j, hj, h2 j (Finset.mem_range.2 hj) hjm, hjm⟩
  have hpar : ∀ j < n, ∀ t : ℝ, t ≠ 0 → x ∈ segment ℝ (v j) (v (j + 1)) →
      x + t • u ∈ segment ℝ (v j) (v (j + 1)) → ∃ k : ℝ, u = k • (v (j + 1) - v j) := by
    intro j _ t ht h1 h2
    rw [segment_eq_image_lineMap] at h1 h2
    obtain ⟨a, -, ha⟩ := h1
    obtain ⟨b, -, hb⟩ := h2
    refine ⟨t⁻¹ * (b - a), ?_⟩
    rw [mul_smul, eq_inv_smul_iff₀ ht]
    rw [← ha] at hb
    rw [eq_comm, ← add_right_inj (lineMap (v j) (v (j + 1)) a), ← hb, lineMap_apply_module',
      lineMap_apply_module']
    module
  have hδ2 : |δ / 2| < δ := by rw [abs_of_pos (half_pos hδ)]; linarith
  by_cases hopen : x ∈ openSegment ℝ (v i) (v (i + 1))
  · refine ⟨i, hi, hopen, ?_⟩
    obtain ⟨j, hj, hxj, hjm⟩ := hmeet (δ / 2) hδ2
    obtain rfl : j = i := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      · obtain ⟨rfl, hxv⟩ := hv.2 j i h hi ⟨hxj, hxi⟩
        exact hv.1 (j + 1) hi (left_mem_openSegment_iff.1 (hxv ▸ hopen))
      · obtain ⟨rfl, hxv⟩ := hv.2 i j h hj ⟨hxi, hxj⟩
        exact hv.1 i hi (right_mem_openSegment_iff.1 (hxv ▸ hopen))
    exact hpar j hj _ (half_pos hδ).ne' hxj hjm
  -- `x` is an inner vertex
  exfalso
  obtain ⟨k, hk0, hkn, rfl⟩ : ∃ k, 0 < k ∧ k < n ∧ x = v k := by
    rcases eq_or_ne x (v i) with hxv | hxv
    · rcases Nat.eq_zero_or_pos i with rfl | h
      · exact absurd hxv h0
      · exact ⟨i, h, hi, hxv⟩
    rcases eq_or_ne x (v (i + 1)) with hxv' | hxv'
    · rcases (Nat.succ_le_of_lt hi).eq_or_lt with h | h
      · exact absurd (hxv'.trans (congrArg v h)) hn
      · exact ⟨i + 1, i.succ_pos, h, hxv'⟩
    exact absurd (mem_openSegment_of_ne_left_right hxv.symm hxv'.symm hxi) hopen
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0.ne'
  have honly : ∀ j < n, v (m + 1) ∈ segment ℝ (v j) (v (j + 1)) → j = m ∨ j = m + 1 := by
    intro j hj hmj
    rcases lt_trichotomy j m with h | h | h
    · obtain ⟨rfl, hvv⟩ := hv.2 j m h (by omega) ⟨hmj, right_mem_segment ℝ _ _⟩
      exact absurd hvv.symm (hv.1 (j + 1) (by omega))
    · exact Or.inl h
    · rcases (Nat.succ_le_of_lt h).eq_or_lt with h' | h'
      · exact Or.inr h'.symm
      · obtain ⟨rfl, hvv⟩ := hv.2 (m + 1) j h' hj ⟨left_mem_segment ℝ _ _, hmj⟩
        exact absurd hvv (hv.1 (m + 1) (by omega))
  obtain ⟨j₁, hj₁, hv₁, hm₁⟩ := hmeet (δ / 2) hδ2
  obtain ⟨j₂, hj₂, hv₂, hm₂⟩ := hmeet (-(δ / 2)) (by rwa [abs_neg])
  have hne : j₁ ≠ j₂ := by
    rintro rfl
    have hmid : v (m + 1) ∈ openSegment ℝ (v j₁) (v (j₁ + 1)) := by
      rw [segment_eq_image_lineMap] at hm₁ hm₂
      obtain ⟨a, ha, ha'⟩ := hm₁
      obtain ⟨b, hb, hb'⟩ := hm₂
      have hab : a ≠ b := fun h => by
        have := add_left_cancel (ha'.symm.trans ((congrArg _ h).trans hb'))
        rw [neg_smul, eq_neg_iff_add_eq_zero, ← add_smul] at this
        exact (smul_ne_zero (by linarith) hu) this
      have hmid : v (m + 1) = lineMap (v j₁) (v (j₁ + 1)) ((a + b) / 2) := by
        have h2 : (2 : ℝ) • v (m + 1) = (2 : ℝ) • lineMap (v j₁) (v (j₁ + 1)) ((a + b) / 2) := by
          calc (2 : ℝ) • v (m + 1)
              = (v (m + 1) + (δ / 2) • u) + (v (m + 1) + (-(δ / 2)) • u) := by module
            _ = _ := by
              rw [← ha', ← hb', lineMap_apply_module', lineMap_apply_module',
                lineMap_apply_module']
              module
        exact smul_right_injective _ (two_ne_zero' ℝ) h2
      rw [openSegment_eq_image_lineMap]
      refine ⟨_, ?_, hmid.symm⟩
      rcases lt_or_gt_of_ne hab with h | h <;> constructor <;>
        linarith [ha.1, ha.2, hb.1, hb.2]
    rcases honly j₁ hj₁ hv₁ with rfl | rfl
    · exact hv.1 j₁ hj₁ (right_mem_openSegment_iff.1 hmid)
    · exact hv.1 (m + 1) hj₁ (left_mem_openSegment_iff.1 hmid)
  obtain ⟨k₁, hk₁⟩ := hpar j₁ hj₁ _ (half_pos hδ).ne' hv₁ hm₁
  obtain ⟨k₂, hk₂⟩ := hpar j₂ hj₂ _ (neg_ne_zero.2 (half_pos hδ).ne') hv₂ hm₂
  have hk : k₁ ≠ 0 ∧ k₂ ≠ 0 :=
    ⟨fun h => hu (by rw [hk₁, h, zero_smul]), fun h => hu (by rw [hk₂, h, zero_smul])⟩
  refine hbend m (by omega) ?_
  have key : ∀ p q : ℝ × ℝ, ∀ a b : ℝ, a ≠ 0 → b ≠ 0 → a • p = b • q → det2 p q = 0 := by
    intro p q a b ha _ h
    simp only [Prod.ext_iff, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h
    unfold det2
    refine mul_left_cancel₀ ha ?_
    linear_combination q.2 * h.1 - q.1 * h.2
  rcases honly j₁ hj₁ hv₁ with rfl | rfl <;> rcases honly j₂ hj₂ hv₂ with rfl | rfl
  · exact absurd rfl hne
  · exact key _ _ _ _ hk.1 hk.2 (hk₁.symm.trans hk₂)
  · exact key _ _ _ _ hk.2 hk.1 (hk₂.symm.trans hk₁)
  · exact absurd rfl hne

/-- An arc across a region, sent into a polygonal graph with its ends fixed, is moved onto the
chord between its ends. -/
theorem exists_moves_chord {P : List ((ℝ × ℝ) →ᵃ[ℝ] ℝ)} (hK : IsCompact (closedRegion P))
    {h : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} {γ : ℝ → ℝ × ℝ} (hγ : ContinuousOn γ (Icc 0 1))
    (hinj : InjOn γ (Icc 0 1)) {p q : ℝ × ℝ} (hp : p ∈ closedRegion P) (hpo : p ∉ openRegion P)
    (hq : q ∈ closedRegion P) (hqo : q ∉ openRegion P) (hopen : openSegment ℝ p q ⊆ openRegion P)
    (hp' : h (γ 0) = p) (hq' : h (γ 1) = q)
    (hin : ∀ r ∈ Ioo (0 : ℝ) 1, h (γ r) ∈ openRegion P) {X : Set (ℝ × ℝ)} (hX : IsSegmentUnion X)
    (hγX : ∀ r ∈ Icc (0 : ℝ) 1, h (γ r) ∈ X)
    (hdir : ∀ c s s', CrossesAt D c s s' → ∃ u, IsOverDirection D h c s u)
    (hcr : ∀ c s s', CrossesAt D c s s' →
      (∀ᶠ r in 𝓝 s, h (point D (D.overEdge c) r) ∉ openRegion P) ∨
      h (point D (D.overEdge c) s) ∈ openRegion P ∧ (point D (D.overEdge c) s ∈ γ '' Icc 0 1 →
        ∀ᶠ r in 𝓝 s, point D (D.overEdge c) r ∈ γ '' Icc 0 1)) :
    ∃ h', MovesWithin D (openRegion P) h h' ∧ h' '' (γ '' Icc 0 1) = segment ℝ p q := by
  classical
  obtain ⟨v, n, hv, hv0, hvn, hpoly, hbend⟩ := exists_reduced_polyline hX
    (h.continuous.comp_continuousOn hγ) (h.injective.comp_injOn hinj) hγX
  simp only [Function.comp_apply, hp', hq'] at hv0 hvn
  obtain ⟨o, ho⟩ : (openRegion P).Nonempty := ⟨_, hin _ ⟨one_half_pos, one_half_lt_one⟩⟩
  have hint := interior_closedRegion ho
  let sc := fun c => overParam D c
  choose uc huc using fun c => hdir c (sc c) _ (point_overParam c)
  let G : Set ((ℝ × ℝ) × (ℝ × ℝ)) := {g | ∃ c, h (point D (D.overEdge c) (sc c)) ∈ openRegion P ∧
    (h (point D (D.overEdge c) (sc c)), uc c) = g}
  have hG : G.Finite := (finite_range fun c => (h (point D (D.overEdge c) (sc c)), uc c)).subset
    fun g ⟨c, _, hc⟩ => ⟨c, hc⟩
  have hin' : ∀ x ∈ polyline v n, x ≠ p → x ≠ q → x ∈ interior (closedRegion P) := by
    intro x hx hxp hxq
    rw [hpoly] at hx
    obtain ⟨r, hr, rfl⟩ := hx
    rw [hint]
    refine hin r ⟨hr.1.lt_of_ne fun h' => hxp ?_, hr.2.lt_of_ne fun h' => hxq ?_⟩
    · rw [← h']; exact hp'
    · rw [h']; exact hq'
  have hedge : ∀ g ∈ G, g.1 ∈ polyline v n →
      ∃ i < n, g.1 ∈ openSegment ℝ (v i) (v (i + 1)) ∧ ∃ t : ℝ, g.2 = t • (v (i + 1) - v i) := by
    intro g ⟨c, hc, hg⟩ hmem
    subst hg
    have hne : ∀ x ∉ openRegion P, h (point D (D.overEdge c) (sc c)) ≠ x :=
      fun x hx h' => hx (h' ▸ hc)
    refine exists_edge_of_eventually_mem hv hbend ((huc c).ne_zero h.injective) ?_
      (hv0.symm ▸ hne p hpo) (hvn.symm ▸ hne q hqo)
    refine (huc c).eventually_of (p := (· ∈ polyline v n)) h.continuous h.injective ?_
    rcases hcr c (sc c) _ (point_overParam c) with hoff | ⟨-, harc⟩
    · exact absurd hc hoff.self_of_nhds
    · rw [hpoly] at hmem ⊢
      obtain ⟨r, hr, hrc⟩ := hmem
      filter_upwards [harc ⟨r, hr, h.injective hrc⟩] with r' hr'
      rw [image_comp]
      exact mem_image_of_mem h hr'
  obtain ⟨l, hl, hfix, hgerm, himage⟩ := exists_straighten_crosscut (convex_closedRegion P) hK
    (mem_frontier_closedRegion ho hp hpo) (mem_frontier_closedRegion ho hq hqo)
    (hint.symm ▸ hopen) hv hv0 hvn hin' hG
    (fun g ⟨c, hc, hg⟩ => by rw [← hg, hint]; exact hc) hedge
  rw [hint] at hfix
  obtain ⟨h', hmove, hh'⟩ := exists_movesWithin (D := D) h hl hfix fun c s s' hx => by
    rw [(eq_params_of_crossesAt hx).1]
    rcases hcr c (sc c) _ (point_overParam c) with hoff | ⟨hO, -⟩
    · exact Or.inl hoff
    · exact Or.inr fun u hu j => (huc c).isStraightAt h.injective hu
        (hgerm _ ⟨c, hO, rfl⟩ j)
  refine ⟨h', hmove, ?_⟩
  rw [← himage, hpoly, image_image, image_image]
  exact image_congr fun r _ => hh' (γ r)

end FloerLinks.SameLink
