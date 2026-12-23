/-
The crossings of rounded polygons with flat discs.
-/
import Canon.Lemmas.Diagram.PolygonRounding
import Canon.Lemmas.Knot.PolygonChain.Isotopy
import Canon.Lemmas.FurtherProofs.HaydenSundberg.FlatSite
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Pattern.CrossingWord

/-!
# The crossings of a rounded polygon

The edges of a polygon are horizontal, away from the heights of some flat rings, or vertical.  So
the word of the crossings with the discs of the rings can be read off the vertices.

## Main definitions

* `FurtherProofs.HaydenSundberg.edgeWord`: the crossings of an edge.

## Main results

* `FurtherProofs.HaydenSundberg.hasCrossings_vertical`: a curve on a vertical line.
* `FurtherProofs.HaydenSundberg.exists_hasCrossings_mollify`: a rounded polygon.
-/

noncomputable section

open Set Metric Topology Function Knot Knot.PolygonChain Diagram

namespace FurtherProofs.HaydenSundberg

namespace HasCrossings

variable {M ι : Type*} {κ : ι → ℂ × ℝ → M} {c : ℝ → M} {a b : ℝ} {w : List (ι × Bool)}

/-- A curve run through backwards has the inverse word. -/
theorem reverse (h : HasCrossings κ c a b w) :
    HasCrossings κ (fun t => c (-t)) (-b) (-a) (w.map fun p => (p.1, !p.2)).reverse := by
  have hI : ∀ {a b t : ℝ}, t ∈ Icc (-b) (-a) → -t ∈ Icc a b := fun ht =>
    ⟨le_neg_of_le_neg ht.2, neg_le_of_neg_le ht.1⟩
  induction h with
  | off h => exact .off fun t ht => h _ (hI ht)
  | up i h ha hb => exact .down i (fun t ht => h _ (hI ht)) (by rwa [neg_neg]) (by rwa [neg_neg])
  | down i h ha hb => exact .up i (fun t ht => h _ (hI ht)) (by rwa [neg_neg]) (by rwa [neg_neg])
  | append hab hbd _ _ ihv ihw =>
    rw [List.map_append, List.reverse_append]
    exact .append (neg_le_neg hbd) (neg_le_neg hab) ihw ihv

/-- The crossings do not depend on the parameter. -/
theorem of_comp {g : ℝ → ℝ} (hg : StrictMono g) (hg' : Continuous g)
    (h : HasCrossings κ (fun t => c (g t)) a b w) : HasCrossings κ c (g a) (g b) w := by
  have hI : ∀ {a b : ℝ} {P : M → Prop}, (∀ t ∈ Icc a b, P (c (g t))) →
      ∀ t ∈ Icc (g a) (g b), P (c t) := fun h t ht => by
    obtain ⟨s, hs, rfl⟩ :=
      intermediate_value_Icc (hg.le_iff_le.1 (ht.1.trans ht.2)) hg'.continuousOn ht
    exact h s hs
  induction h with
  | off h => exact .off (hI (P := fun y => y ∉ ⋃ i, siteDisc κ i) h)
  | up i h ha hb => exact .up i (hI h) ha hb
  | down i h ha hb => exact .down i (hI h) ha hb
  | append hab hbd _ _ ihv ihw => exact .append (hg.monotone hab) (hg.monotone hbd) ihv ihw

end HasCrossings

/-- Space. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-! ### Curves on vertical lines -/

/-- The place of a vertical line in the disc of a flat site. -/
def linePlace (c a : Fin 3 → ℝ) (p q : ℝ) : ℂ := ⟨(p - c 0) / a 0, (q - c 1) / a 1⟩

/-- The points of a set placed by a flat site. -/
theorem mem_image_flatSite {c a : Fin 3 → ℝ} (ha : ∀ j, 0 < a j) {S : Set (ℂ × ℝ)} {x : E3} :
    x ∈ flatSite c a '' S ↔ (linePlace c a (x 0) (x 1), (x 2 - c 2) / a 2) ∈ S :=
  Set.ext_iff.1 ((flatSiteDiffeomorph c fun j => (ha j).ne').toEquiv.image_eq_preimage_symm S) x

variable {r : ℕ} {c a : Fin r → Fin 3 → ℝ}

/-- **A curve that goes up a vertical line** crosses the discs over which it lies in the order of
their heights. -/
theorem hasCrossings_vertical (ha : ∀ i j, 0 < a i j) {x : ℝ → E3} {s t p q : ℝ} (hst : s ≤ t)
    (hc : ContinuousOn (fun τ => x τ 2) (Icc s t)) (hm : MonotoneOn (fun τ => x τ 2) (Icc s t))
    (h0 : ∀ τ ∈ Icc s t, x τ 0 = p) (h1 : ∀ τ ∈ Icc s t, x τ 1 = q) {l : List (Fin r)}
    (hl : l.Pairwise fun i j => c i 2 < c j 2)
    (hin : ∀ i ∈ l, ‖linePlace (c i) (a i) p q‖ < 1 ∧ x s 2 < c i 2 ∧ c i 2 < x t 2)
    (hout : ∀ i ∉ l, 1 < ‖linePlace (c i) (a i) p q‖ ∨ c i 2 < x s 2 ∨ x t 2 < c i 2) :
    HasCrossings (fun i => flatSite (c i) (a i)) x s t (l.map fun i => (i, true)) := by
  have hdisc : ∀ i, ∀ τ ∈ Icc s t, x τ ∈ siteDisc (fun i => flatSite (c i) (a i)) i →
      ‖linePlace (c i) (a i) p q‖ ≤ 1 ∧ x τ 2 = c i 2 := fun i τ hτ h => by
    obtain ⟨h2, h3⟩ := (mem_image_flatSite (ha i)).1 h
    rw [h0 τ hτ, h1 τ hτ] at h2
    exact ⟨mem_closedBall_zero_iff.1 h2, sub_eq_zero.1
      ((div_eq_zero_iff.1 (mem_singleton_iff.1 h3)).resolve_right (ha i 2).ne')⟩
  induction l generalizing s with
  | nil =>
    refine .off fun τ hτ hmem => ?_
    obtain ⟨i, hi⟩ := mem_iUnion.1 hmem
    obtain ⟨h2, h3⟩ := hdisc i τ hτ hi
    have h4 := hm ⟨le_rfl, hst⟩ hτ hτ.1
    have h5 := hm hτ ⟨hst, le_rfl⟩ hτ.2
    simp only at h4 h5
    rcases hout i (by simp) with h | h | h <;> linarith
  | cons i l ih =>
    obtain ⟨hil, hl⟩ := List.pairwise_cons.1 hl
    obtain ⟨hi1, hi2, hi3⟩ := hin i (by simp)
    -- a height between the first disc and the next one
    obtain ⟨μ, hμ1, hμ2, hμ3⟩ : ∃ μ, c i 2 < μ ∧ μ < x t 2 ∧ ∀ j ∈ l, μ < c j 2 := by
      have h2 : ∀ᶠ μ in 𝓝[>] (c i 2), μ < x t 2 :=
        eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds hi3)
      have h3 : ∀ᶠ μ in 𝓝[>] (c i 2), ∀ j ∈ {j | j ∈ l}, μ < c j 2 :=
        (Filter.eventually_all_finite l.finite_toSet).2 fun j hj =>
          eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds (hil j hj))
      exact (eventually_mem_nhdsWithin.and (h2.and h3)).exists
    obtain ⟨u, hu, rfl⟩ := intermediate_value_Icc hst hc ⟨(hi2.trans hμ1).le, hμ2.le⟩
    simp only at hμ1 hμ2 hμ3
    have hsu : Icc s u ⊆ Icc s t := Icc_subset_Icc_right hu.2
    have hut : Icc u t ⊆ Icc s t := Icc_subset_Icc_left hu.1
    have hlow : ∀ τ ∈ Icc s u, x s 2 ≤ x τ 2 ∧ x τ 2 ≤ x u 2 := fun τ hτ =>
      ⟨hm ⟨le_rfl, hst⟩ (hsu hτ) hτ.1, hm (hsu hτ) hu hτ.2⟩
    refine HasCrossings.append (v := [(i, true)]) hu.1 hu.2
      (.up i (fun τ hτ => ⟨?_, fun hmem => ?_⟩) ((mem_image_flatSite (ha i)).2 ?_)
        ((mem_image_flatSite (ha i)).2 ?_))
      (ih hu.2 (hc.mono hut) (hm.mono hut) (fun τ hτ => h0 τ (hut hτ)) (fun τ hτ => h1 τ (hut hτ))
        hl (fun j hj => ⟨(hin j (by simp [hj])).1, hμ3 j hj, (hin j (by simp [hj])).2.2⟩)
        (fun j hj => ?_) fun j τ hτ => hdisc j τ (hut hτ))
    · refine (mem_image_flatSite (ha i)).2 ⟨?_, trivial⟩
      rw [h0 τ (hsu hτ), h1 τ (hsu hτ)]
      exact mem_ball_zero_iff.2 hi1
    · obtain ⟨j, hj, hj'⟩ := mem_iUnion₂.1 hmem
      obtain ⟨h2, h3⟩ := hdisc j τ (hsu hτ) hj'
      by_cases hjl : j ∈ l
      · linarith [hμ3 j hjl, (hlow τ hτ).2]
      · rcases hout j (by simp [hjl, mem_compl_singleton_iff.1 hj]) with h | h | h <;>
          linarith [hlow τ hτ]
    · exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hi2.le) (ha i 2).le
    · exact div_pos (sub_pos.2 hμ1) (ha i 2)
    · by_cases hji : j = i
      · exact hji ▸ Or.inr (Or.inl hμ1)
      · exact (hout j (by simp [hj, hji])).imp_right
          (Or.imp_left fun h => h.trans_le (hlow u ⟨hu.1, le_rfl⟩).1)

/-! ### Edges with integer ends -/

variable {c : Fin r → Point} {R : Fin r → ℤ} {o : List (Fin r)}

/-- Round flat sites of height one with integer centres and radii. -/
def roundSite (c : Fin r → Point) (R : Fin r → ℤ) (i : Fin r) : ℂ × ℝ → E3 :=
  flatSite ![(c i).1, (c i).2.1, (c i).2.2] ![R i, R i, 1]

/-- The rings of the list `o` whose discs a vertical edge crosses. -/
def edgeRings (c : Fin r → Point) (R : Fin r → ℤ) (o : List (Fin r)) (p q : Point) :
    List (Fin r) :=
  o.filter fun i => (p.1 - (c i).1) ^ 2 + (p.2.1 - (c i).2.1) ^ 2 < R i ^ 2 ∧
    min p.2.2 q.2.2 < (c i).2.2 ∧ (c i).2.2 < max p.2.2 q.2.2

/-- The crossings of a vertical edge with the discs of the rings, which the list `o` contains in the
order of their heights. -/
def edgeWord (c : Fin r → Point) (R : Fin r → ℤ) (o : List (Fin r)) (p q : Point) :
    List (Fin r × Bool) :=
  if p.2.2 ≤ q.2.2 then (edgeRings c R o p q).map fun i => (i, true)
  else ((edgeRings c R o p q).map fun i => (i, false)).reverse

/-- The edge from `p` to `q` is horizontal and not at the height of a ring, or it is vertical, ends
at other heights than those of the rings, and passes each disc near its centre or not at all. -/
def EdgePasses (c : Fin r → Point) (R : Fin r → ℤ) (o : List (Fin r)) (p q : Point) : Prop :=
  (∀ i, p.2.2 ≠ (c i).2.2 ∧ q.2.2 ≠ (c i).2.2) ∧ (p.2.2 = q.2.2 ∨
    (p.1 = q.1 ∧ p.2.1 = q.2.1) ∧
      ((edgeRings c R o p q).Pairwise fun i j => (c i).2.2 < (c j).2.2) ∧
      ∀ i, R i ^ 2 < (p.1 - (c i).1) ^ 2 + (p.2.1 - (c i).2.1) ^ 2 ∨
        i ∈ o ∧ 20 * ((p.1 - (c i).1) ^ 2 + (p.2.1 - (c i).2.1) ^ 2) < 9 * R i ^ 2)

instance (p q : Point) : Decidable (EdgePasses c R o p q) := by
  unfold EdgePasses
  infer_instance

theorem sq_norm_linePlace (c : Point) {R : ℤ} (x y : ℤ) :
    ‖linePlace ![c.1, c.2.1, c.2.2] ![R, R, 1] x y‖ ^ 2 =
      ((x - c.1) ^ 2 + (y - c.2.1) ^ 2 : ℤ) / (R ^ 2 : ℤ) := by
  rw [← Complex.normSq_eq_norm_sq, linePlace, Complex.normSq_mk]
  push_cast
  show ((x : ℝ) - c.1) / R * ((x - c.1) / R) + (y - c.2.1) / R * ((y - c.2.1) / R) = _
  ring

theorem norm_linePlace_lt_one (c : Point) {R : ℤ} (hR : 0 < R) {x y : ℤ}
    (h : (x - c.1) ^ 2 + (y - c.2.1) ^ 2 < R ^ 2) :
    ‖linePlace ![c.1, c.2.1, c.2.2] ![R, R, 1] x y‖ < 1 := by
  rw [← sq_lt_one_iff₀ (norm_nonneg _), sq_norm_linePlace,
    div_lt_one (by exact_mod_cast pow_pos hR 2)]
  exact_mod_cast h

theorem one_lt_norm_linePlace (c : Point) {R : ℤ} (hR : 0 < R) {x y : ℤ}
    (h : R ^ 2 < (x - c.1) ^ 2 + (y - c.2.1) ^ 2) :
    1 < ‖linePlace ![c.1, c.2.1, c.2.2] ![R, R, 1] x y‖ := by
  rw [← one_lt_sq_iff₀ (norm_nonneg _), sq_norm_linePlace,
    one_lt_div (by exact_mod_cast pow_pos hR 2)]
  exact_mod_cast h

theorem roundSite_pos (hR : ∀ i, 0 < R i) (i : Fin r) (j : Fin 3) :
    (0 : ℝ) < (![R i, R i, 1] : Fin 3 → ℝ) j := by
  have : (0 : ℝ) < R i := by exact_mod_cast hR i
  fin_cases j <;> simp [this]

/-- A curve that goes up a vertical edge, except near its ends. -/
theorem hasCrossings_edge_up (hR : ∀ i, 0 < R i) {p q : Point} (h : EdgePasses c R o p q)
    (hpq : p.2.2 < q.2.2) {x : ℝ → E3} {k ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1 / 2)
    (hq : ρ * (q.2.2 - p.2.2 : ℤ) < 1)
    (hx : ∀ τ ∈ Icc (k + ρ) (k + 1 - ρ),
      x τ = AffineMap.lineMap (point 1 p) (point 1 q) (τ - k)) :
    HasCrossings (roundSite c R) x (k + ρ) (k + 1 - ρ)
      ((edgeRings c R o p q).map fun i => (i, true)) := by
  obtain ⟨hne, h | ⟨⟨hp1, hp2⟩, hpw, hi⟩⟩ := h
  · exact absurd h hpq.ne
  have hpq' : (0 : ℝ) < (q.2.2 - p.2.2 : ℤ) := by exact_mod_cast sub_pos.2 hpq
  have hz : ∀ τ ∈ Icc (k + ρ) (k + 1 - ρ), x τ 2 = p.2.2 + (τ - k) * (q.2.2 - p.2.2 : ℤ) :=
    fun τ hτ => by
      rw [hx τ hτ, AffineMap.lineMap_apply_module]
      simp
      ring
  have hab : k + ρ ≤ k + 1 - ρ := by linarith
  have hs := hz _ ⟨le_rfl, hab⟩
  have ht := hz _ ⟨hab, le_rfl⟩
  -- the heights of the rings are whole
  have hlow : ∀ i, p.2.2 < (c i).2.2 → x (k + ρ) 2 < (c i).2.2 := fun i hi => by
    have h1 : (p.2.2 : ℝ) + 1 ≤ (c i).2.2 := by exact_mod_cast hi
    rw [hs, show k + ρ - k = ρ by ring]
    linarith
  have hhigh : ∀ i, (c i).2.2 < q.2.2 → (c i).2.2 < x (k + 1 - ρ) 2 := fun i hi => by
    have h1 : ((c i).2.2 : ℝ) + 1 ≤ q.2.2 := by exact_mod_cast hi
    rw [ht, show k + 1 - ρ - k = 1 - ρ by ring, sub_mul, one_mul]
    push_cast at hq ⊢
    linarith
  refine hasCrossings_vertical (c := fun i => ![(c i).1, (c i).2.1, (c i).2.2])
    (a := fun i => ![R i, R i, 1]) (p := p.1) (q := p.2.1) (roundSite_pos hR) hab ?_ ?_ ?_ ?_ ?_ ?_
    ?_
  · exact ContinuousOn.congr (by fun_prop) hz
  · intro τ hτ τ' hτ' h
    simp only [hz τ hτ, hz τ' hτ']
    gcongr
  · intro τ hτ
    rw [hx τ hτ, AffineMap.lineMap_apply_module]
    simp [← hp1]
    ring
  · intro τ hτ
    rw [hx τ hτ, AffineMap.lineMap_apply_module]
    simp [← hp2]
    ring
  · exact hpw.imp fun h => by simpa using h
  · intro i hi
    obtain ⟨-, h⟩ := List.mem_filter.1 hi
    simp only [min_eq_left hpq.le, max_eq_right hpq.le, decide_eq_true_eq] at h
    exact ⟨norm_linePlace_lt_one _ (hR i) h.1, hlow i h.2.1, hhigh i h.2.2⟩
  · intro i h
    rcases hi i with h1 | ⟨ho, h1⟩
    · exact Or.inl (one_lt_norm_linePlace _ (hR i) h1)
    · have h2 : ¬ (p.2.2 < (c i).2.2 ∧ (c i).2.2 < q.2.2) := fun h2 => h (List.mem_filter.2 ⟨ho, by
        simp only [min_eq_left hpq.le, max_eq_right hpq.le, decide_eq_true_eq]
        exact ⟨by nlinarith [hR i], h2⟩⟩)
      right
      rcases (hne i).1.lt_or_gt with h3 | h3
      · right
        have h4 : (q.2.2 : ℝ) < (c i).2.2 := by
          exact_mod_cast (not_lt.1 fun h4 => h2 ⟨h3, h4⟩).lt_of_ne (hne i).2
        refine lt_of_le_of_lt ?_ h4
        rw [ht, show k + 1 - ρ - k = 1 - ρ by ring]
        push_cast at hpq' ⊢
        nlinarith
      · left
        have h4 : ((c i).2.2 : ℝ) < p.2.2 := by exact_mod_cast h3
        refine h4.trans_le ?_
        rw [hs, show k + ρ - k = ρ by ring]
        nlinarith

/-- A curve off the heights of the rings does not meet the discs. -/
theorem hasCrossings_of_ne (hR : ∀ i, 0 < R i) {x : ℝ → E3} {s t : ℝ}
    (h : ∀ τ ∈ Icc s t, ∀ i, x τ 2 ≠ (c i).2.2) : HasCrossings (roundSite c R) x s t [] := by
  refine .off fun τ hτ hmem => ?_
  obtain ⟨i, hi⟩ := mem_iUnion.1 hmem
  have h3 := ((mem_image_flatSite (roundSite_pos hR i)).1 hi).2
  exact h τ hτ i (by simpa [sub_eq_zero] using h3)

theorem edgeRings_comm {p q : Point} (h1 : p.1 = q.1) (h2 : p.2.1 = q.2.1) :
    edgeRings c R o p q = edgeRings c R o q p := by
  rw [edgeRings, h1, h2, min_comm, max_comm, edgeRings]

theorem EdgePasses.symm {p q : Point} (h : EdgePasses c R o p q) : EdgePasses c R o q p :=
  ⟨fun i => (h.1 i).symm, h.2.imp Eq.symm fun ⟨⟨h1, h2⟩, h3, h4⟩ =>
    ⟨⟨h1.symm, h2.symm⟩, edgeRings_comm h1 h2 ▸ h3, by rwa [← h1, ← h2]⟩⟩

/-- A curve on an edge, except near its ends. -/
theorem hasCrossings_edge (hR : ∀ i, 0 < R i) {p q : Point} (h : EdgePasses c R o p q)
    {x : ℝ → E3} {k ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1 / 2) (hq : ρ * |((q.2.2 - p.2.2 : ℤ) : ℝ)| < 1)
    (hx : ∀ τ ∈ Icc (k + ρ) (k + 1 - ρ),
      x τ = AffineMap.lineMap (point 1 p) (point 1 q) (τ - k)) :
    HasCrossings (roundSite c R) x (k + ρ) (k + 1 - ρ) (edgeWord c R o p q) := by
  rcases lt_trichotomy p.2.2 q.2.2 with hpq | hpq | hpq
  · rw [edgeWord, if_pos hpq.le]
    exact hasCrossings_edge_up hR h hpq hρ hρ'
      ((mul_le_mul_of_nonneg_left (le_abs_self _) hρ.le).trans_lt hq) hx
  · have : edgeRings c R o p q = [] := List.filter_eq_nil_iff.2 fun i _ => by
      simp only [hpq, min_self, max_self, decide_eq_true_eq, not_and, not_lt]
      exact fun _ h => h.le
    rw [edgeWord, if_pos hpq.le, this]
    refine hasCrossings_of_ne hR fun τ hτ i h1 => (h.1 i).1 ?_
    rw [hx τ hτ, AffineMap.lineMap_apply_module] at h1
    simp [← hpq] at h1
    have h2 : (p.2.2 : ℝ) = (c i).2.2 := by linarith
    exact_mod_cast h2
  · rw [edgeWord, if_neg hpq.not_ge]
    obtain ⟨h2, h3⟩ := (h.2.resolve_left hpq.ne').1
    have h1 := (hasCrossings_edge_up hR h.symm hpq hρ hρ' (x := fun t => x (-t)) (k := -(k + 1))
      (lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ hρ.le) hq) fun τ hτ => ?_).reverse
    · rw [← edgeRings_comm h2 h3, List.map_map] at h1
      convert h1 using 2
      · simp
      · ring
      · ring
      · rfl
    · push_cast
      rw [abs_sub_comm]
      exact le_abs_self _
    · rw [hx _ ⟨by linarith [hτ.2], by linarith [hτ.1]⟩, ← AffineMap.lineMap_apply_one_sub]
      congr 1
      ring

/-! ### Rounded polygons -/

variable {m : ℕ} {v : Fin (m + 1) → Point}

/-- The crossings of a polygon with the discs of the rings. -/
def polygonWord (c : Fin r → Point) (R : Fin r → ℤ) (o : List (Fin r)) (v : Fin (m + 1) → Point) :
    List (Fin r × Bool) :=
  (List.finRange (m + 1)).flatMap fun k => edgeWord c R o (v k) (v (k + 1))

/-- The path around a polygon on the edge from a vertex. -/
theorem polygonRun_natCast (u : Fin (m + 1) → E3) (k : ℕ) {t : ℝ} (ht : t ∈ Icc (k : ℝ) (k + 1)) :
    polygonRun u t =
      AffineMap.lineMap (u (polygonEdgeAt m k)) (u (polygonEdgeAt m k + 1)) (t - k) := by
  have h := polygonRun_of_floor_le u (k : ℝ) (x := t) (by simpa using ht.1) (by simpa using ht.2)
  rwa [Int.floor_natCast] at h

/-- The polygon passes the discs of the rings near their centres. -/
theorem sq_norm_lt_of_edgePasses (hR : ∀ i, 0 < R i)
    (h : ∀ k, EdgePasses c R o (v k) (v (k + 1))) {i : Fin r} {t : ℝ} {w : ℂ} (hw : ‖w‖ ≤ 1)
    (he : polygonLoop (fun k => point 1 (v k)) t = roundSite c R i (w, 0)) : ‖w‖ ^ 2 < 9 / 20 := by
  rw [polygonLoop, polygonRun_eq, AffineMap.lineMap_apply_module] at he
  generalize polygonEdgeAt m (t * (m + 1) / (2 * Real.pi)) = k at he
  generalize Int.fract (t * (m + 1) / (2 * Real.pi)) = s at he
  have h0 := congrArg (· 0) he
  have h1 := congrArg (· 1) he
  have h2 := congrArg (· 2) he
  obtain ⟨h3, h4 | ⟨⟨h4, h5⟩, -, h6⟩⟩ := h k
  · simp [roundSite, flatSite, ← h4] at h2
    have h5 : ((v k).2.2 : ℝ) = (c i).2.2 := by linarith
    exact absurd (by exact_mod_cast h5) (h3 i).1
  · simp [roundSite, flatSite, ← h4, ← h5] at h0 h1
    have hR' : (0 : ℝ) < R i := by exact_mod_cast hR i
    obtain rfl :
        w = linePlace ![(c i).1, (c i).2.1, (c i).2.2] ![R i, R i, 1] (v k).1 (v k).2.1 := by
      refine Complex.ext ?_ ?_ <;> simp [linePlace] <;> field_simp <;> linarith
    rcases h6 i with h6 | ⟨-, h6⟩
    · exact absurd hw (one_lt_norm_linePlace _ (hR i) h6).not_ge
    · rw [sq_norm_linePlace, div_lt_div_iff₀ (by exact_mod_cast pow_pos (hR i) 2) (by norm_num)]
      exact_mod_cast (by linarith)

/-- **The crossings of a rounded polygon** can be read off its vertices. -/
theorem exists_hasCrossings_mollify (hR : ∀ i, 0 < R i)
    (h : ∀ k, EdgePasses c R o (v k) (v (k + 1))) :
    ∃ η, 0 < η ∧ ∀ φ : ContDiffBump (0 : ℝ), φ.rOut ≤ η → ∃ s,
      HasCrossings (roundSite c R) (mollify φ (polygonLoop fun k => point 1 (v k))) s
        (s + 2 * Real.pi) (polygonWord c R o v) := by
  set u : Fin (m + 1) → E3 := fun k => point 1 (v k) with hu
  obtain ⟨Λ, hΛ0, hΛ⟩ : ∃ Λ : ℝ, 0 ≤ Λ ∧ ∀ i, ‖u (i + 1) - u i‖ ≤ Λ :=
    ⟨∑ i, ‖u (i + 1) - u i‖, Finset.sum_nonneg fun i _ => norm_nonneg _, fun i =>
      Finset.single_le_sum (f := fun i => ‖u (i + 1) - u i‖) (fun i _ => norm_nonneg _)
        (Finset.mem_univ i)⟩
  obtain ⟨ρ, hρ, hρ', hΛρ⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 / 2 ∧ 2 * (Λ * ρ) < 1 := by
    refine ⟨1 / (2 * Λ + 3), by positivity, ?_, ?_⟩
    · exact one_div_lt_one_div_of_lt two_pos (by linarith)
    · rw [← mul_assoc, mul_one_div, div_lt_one (by positivity)]
      linarith
  have hm : (0 : ℝ) < m + 1 := by positivity
  refine ⟨ρ * (2 * Real.pi) / (m + 1), by positivity, fun φ hφ => ⟨polygonAngle m (-ρ), ?_⟩⟩
  have hφ' : φ.rOut * ((m : ℝ) + 1) / (2 * Real.pi) ≤ ρ := by
    rw [div_le_iff₀ Real.two_pi_pos]
    exact (le_div_iff₀ hm).1 hφ
  have hcoord : ∀ a b : E3, |a 2 - b 2| ≤ ‖a - b‖ := fun a b => PiLp.norm_apply_le (a - b) 2
  -- near a vertex the curve is not at the height of a ring
  have hnear : ∀ (k : ℕ) (τ : ℝ), |τ - k| ≤ ρ → ∀ i,
      mollify φ (polygonLoop u) (polygonAngle m τ) 2 ≠ (c i).2.2 := fun k τ hτ i he => by
    have h1 := norm_mollify_polygonLoop_sub_le φ u hΛ hΛ0 (hρ'.le.trans (by norm_num)) hφ'
      (polygonAngle m τ)
    have h2 := norm_polygonRun_sub_le_abs u hΛ (hτ.trans (hρ'.le.trans (by norm_num)))
    rw [polygonLoop_polygonAngle] at h1
    rw [polygonRun_natCast u k (t := k) ⟨le_rfl, by linarith⟩, sub_self,
      AffineMap.lineMap_apply_zero] at h2
    have h3 := (hcoord _ _).trans ((norm_sub_le_norm_sub_add_norm_sub _ (polygonRun u τ) _).trans
      (add_le_add h1 (h2.trans (mul_le_mul_of_nonneg_left hτ hΛ0))))
    rw [he, hu, point_two, one_mul] at h3
    have h4 : ((|(c i).2.2 - (v (polygonEdgeAt m k)).2.2| : ℤ) : ℝ) < (1 : ℤ) := by
      push_cast
      linarith
    exact ((h _).1 i).1 (sub_eq_zero.1 (Int.abs_lt_one_iff.1 (Int.cast_lt.1 h4))).symm
  have key (k : ℕ) : HasCrossings (roundSite c R)
      (fun τ => mollify φ (polygonLoop u) (polygonAngle m τ)) (-ρ) (k - ρ) ((List.range k).flatMap
        fun j : ℕ => edgeWord c R o (v (polygonEdgeAt m j)) (v (polygonEdgeAt m j + 1))) := by
    induction k with
    | zero =>
      refine hasCrossings_of_ne hR fun τ hτ => hnear 0 τ (abs_le.2 ?_)
      simp only [Nat.cast_zero, zero_sub, sub_zero] at hτ ⊢
      exact ⟨hτ.1, hτ.2.trans (by linarith)⟩
    | succ k ih =>
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, Nat.cast_succ]
      refine .append (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]) (by linarith) ih
        (.append (v := []) (b := k + ρ) (by linarith) (by linarith) (hasCrossings_of_ne hR
          fun τ hτ => hnear k τ (abs_le.2 ⟨by linarith [hτ.1], by linarith [hτ.2]⟩)) ?_)
      refine hasCrossings_edge hR (h _) hρ hρ' ?_ fun τ hτ => ?_
      · have h1 := (hcoord _ _).trans (hΛ (polygonEdgeAt m k))
        rw [hu, point_two, point_two, one_mul, one_mul] at h1
        push_cast
        linarith [mul_le_mul_of_nonneg_left h1 hρ.le, mul_nonneg hΛ0 hρ.le]
      · have hfl : ⌊τ⌋ = (k : ℤ) := Int.floor_eq_iff.2
          ⟨by push_cast; linarith [hτ.1], by push_cast; linarith [hτ.2]⟩
        rw [mollify_polygonLoop_eq φ u hφ', polygonLoop_polygonAngle, polygonRun_natCast u k]
        · exact ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
        · rw [Int.fract, hfl]
          exact ⟨by push_cast; linarith [hτ.1], by push_cast; linarith [hτ.2]⟩
  have h1 := (key (m + 1)).of_comp (polygonAngle_strictMono m) (by unfold polygonAngle; fun_prop)
  convert h1 using 1
  · have h2 := polygonAngle_add_int_mul m (-ρ) 1
    rw [Int.cast_one, one_mul, one_mul] at h2
    rw [← h2]
    congr 1
    push_cast
    ring
  · rw [← List.map_coe_finRange_eq_range, List.flatMap_map]
    refine List.flatMap_congr fun k _ => ?_
    have h3 := polygonEdgeAt_natCast_add k (s := 0) ⟨le_rfl, one_pos⟩
    rw [add_zero] at h3
    rw [h3]

end FurtherProofs.HaydenSundberg

end
