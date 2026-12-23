/-
Labels of the regions that a cycle of triangles cuts out of space.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.RegionLabels.Level
import Canon.Lemmas.LinkPoly.FoamEvaluation.RightHandSides

/-!
# Labels of the regions of a triangulated complex in space

The triangles of a complex in space cut its complement into regions.  When the triangles carry
coefficients that form a cycle, the regions have labels that change by the coefficient from one side
of a triangle to the other.  Around an edge this says that two neighbouring triangles have the same
label on the sides that face each other: the sector between them is connected and misses the
complex.

## Main result

* `GlFoam.exists_regionLabels`: the labels below and above the triangles.
-/

namespace GlFoam

open Triangulation Set Filter Topology

namespace RegionLabels

section Edge

variable {T : ℕ} {p : Fin T → Fin 3 → (ℝ × ℝ) × ℝ} {v w : (ℝ × ℝ) × ℝ} {s : Fin T × Fin 3}

theorem height_side (s : Fin T × Fin 3) (x : (ℝ × ℝ) × ℝ) : height (p s.1) x =
    det3 (head p s - tail p s) (p s.1 (s.2 + 2) - tail p s) (x - tail p s) := by
  obtain ⟨t, k⟩ := s
  fin_cases k <;>
    simp only [Fin.isValue, zero_add, Fin.mk_one, Fin.reduceFinMk, Fin.zero_eta, height, tail, head,
      show (1 : Fin 3) + 1 = 2 from rfl, show (2 : Fin 3) + 1 = 0 from rfl,
      show (1 : Fin 3) + 2 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl, det3,
      Prod.fst_sub, Prod.snd_sub] <;> ring

theorem tail_head_of_edge (h : edge p s = s(v, w)) :
    tail p s = v ∧ head p s = w ∨ tail p s = w ∧ head p s = v := by
  simpa [edge] using h

/-- The height over a triangle along an edge, by the direction of its side. -/
theorem height_of_edge (h : edge p s = s(v, w)) (x : (ℝ × ℝ) × ℝ) : height (p s.1) x =
    (if tail p s = v then 1 else -1) * det3 (w - v) (p s.1 (s.2 + 2) - v) (x - v) := by
  rw [height_side]
  split_ifs with hv
  · have hw : head p s = w := by
      rcases tail_head_of_edge h with h | h
      · exact h.2
      · rw [h.2, ← hv, h.1]
    rw [hv, hw, one_mul]
  · obtain ⟨h₁, h₂⟩ := (tail_head_of_edge h).resolve_left fun h => hv h.1
    rw [h₁, h₂]
    simp only [det3, Prod.fst_sub, Prod.snd_sub]
    ring

/-- A point of a triangle lies in the half plane of the triangle at each of its edges. -/
theorem exists_of_mem_convexHull (h : edge p s = s(v, w)) {x : (ℝ × ℝ) × ℝ}
    (hx : x ∈ convexHull ℝ (range (p s.1))) :
    ∃ τ ρ : ℝ, 0 ≤ ρ ∧ x - v = τ • (w - v) + ρ • (p s.1 (s.2 + 2) - v) := by
  refine convexHull_min (t := {x | ∃ τ ρ : ℝ, 0 ≤ ρ ∧ x - v = τ • (w - v) +
    ρ • (p s.1 (s.2 + 2) - v)}) ?_ ?_ hx
  · have hv : ∃ τ ρ : ℝ, 0 ≤ ρ ∧ v - v = τ • (w - v) + ρ • (p s.1 (s.2 + 2) - v) :=
      ⟨0, 0, le_rfl, by simp⟩
    have hw : ∃ τ ρ : ℝ, 0 ≤ ρ ∧ w - v = τ • (w - v) + ρ • (p s.1 (s.2 + 2) - v) :=
      ⟨1, 0, le_rfl, by simp⟩
    have hc : ∃ τ ρ : ℝ, 0 ≤ ρ ∧ p s.1 (s.2 + 2) - v = τ • (w - v) + ρ • (p s.1 (s.2 + 2) - v) :=
      ⟨0, 1, zero_le_one, by simp⟩
    rintro _ ⟨k, rfl⟩
    have hk : k = s.2 ∨ k = s.2 + 1 ∨ k = s.2 + 2 := by omega
    rcases hk with rfl | rfl | rfl
    · rcases tail_head_of_edge h with h | h
      · exact h.1 ▸ hv
      · exact h.1 ▸ hw
    · rcases tail_head_of_edge h with h | h
      · exact h.2 ▸ hw
      · exact h.2 ▸ hv
    · exact hc
  · rintro x ⟨τ, ρ, hρ, hx⟩ y ⟨τ', ρ', hρ', hy⟩ a b ha hb hab
    refine ⟨a * τ + b * τ', a * ρ + b * ρ', by positivity, ?_⟩
    have e : a • x + b • y - v = a • (x - v) + b • (y - v) := by
      rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hab, one_smul]
    rw [e, hx, hy]
    module

/-- Near the midpoint of an edge a triangle along it fills its half plane. -/
theorem eventually_mem_face (hD : ∀ t, det3 (p t 0) (p t 1) (p t 2) ≠ 0)
    (h : edge p s = s(v, w)) : ∀ᶠ x in 𝓝 ((2 : ℝ)⁻¹ • (v + w)), ∀ τ ρ : ℝ, 0 < ρ →
      x - v = τ • (w - v) + ρ • (p s.1 (s.2 + 2) - v) → x ∈ face (p s.1) := by
  set D := det3 (p s.1 0) (p s.1 1) (p s.1 2) with hDdef
  have hpos : 0 < D * D := mul_self_pos.2 (hD s.1)
  have hμ : (2 : ℝ)⁻¹ • (v + w) = (2 : ℝ)⁻¹ • (tail p s + head p s) := by
    rcases tail_head_of_edge h with h | h
    · rw [h.1, h.2]
    · rw [h.1, h.2, add_comm]
  have hside := det3_side_eq (p := p) s
  rw [← hDdef] at hside
  have h₁ : ∀ᶠ x in 𝓝 ((2 : ℝ)⁻¹ • (v + w)), 0 < D * det3 (head p s) (p s.1 (s.2 + 2)) x := by
    refine eventually_pos (continuous_const.mul (continuous_det3 _ _)) ?_
    have e : D * det3 (head p s) (p s.1 (s.2 + 2)) ((2 : ℝ)⁻¹ • (v + w)) = 2⁻¹ * (D * D) := by
      rw [hμ]
      nth_rewrite 3 [← hside]
      simp only [det3, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
      ring
    rw [e]
    positivity
  have h₂ : ∀ᶠ x in 𝓝 ((2 : ℝ)⁻¹ • (v + w)), 0 < D * det3 (p s.1 (s.2 + 2)) (tail p s) x := by
    refine eventually_pos (continuous_const.mul (continuous_det3 _ _)) ?_
    have e : D * det3 (p s.1 (s.2 + 2)) (tail p s) ((2 : ℝ)⁻¹ • (v + w)) = 2⁻¹ * (D * D) := by
      rw [hμ]
      nth_rewrite 3 [← hside]
      simp only [det3, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
      ring
    rw [e]
    positivity
  refine (h₁.and h₂).mono fun x hx τ ρ hρ hxv => ⟨fun k => ?_, ?_⟩
  · have hk : k = s.2 ∨ k = s.2 + 1 ∨ k = s.2 + 2 := by omega
    rcases hk with rfl | rfl | rfl
    · exact hx.1
    · have e₁ : s.2 + 1 + 1 = s.2 + 2 := by omega
      have e₂ : s.2 + 1 + 2 = s.2 := by omega
      rw [e₁, e₂]
      exact hx.2
    · have e₁ : s.2 + 2 + 1 = s.2 := by omega
      have e₂ : s.2 + 2 + 2 = s.2 + 1 := by omega
      rw [e₁, e₂]
      have e : det3 (p s.1 s.2) (p s.1 (s.2 + 1)) x = ρ * D := by
        rw [← hside, eq_add_of_sub_eq hxv]
        rcases tail_head_of_edge h with h | h
        · rw [← h.1, ← h.2]
          simp only [det3, tail, head, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
            Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
          ring
        · rw [← h.1, ← h.2]
          simp only [det3, tail, head, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
            Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
          ring
      rw [e, mul_left_comm]
      exact mul_pos hρ hpos
  · rw [height_of_edge h, hxv]
    simp only [det3, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, Prod.fst_sub,
      Prod.snd_sub, smul_eq_mul]
    ring

/-- Near the midpoint of an edge there are only the triangles along it. -/
theorem eventually_exists_side (hD : ∀ t, det3 (p t 0) (p t 1) (p t 2) ≠ 0)
    (hmeet : ∀ t t', convexHull ℝ (range (p t)) ∩ convexHull ℝ (range (p t')) ⊆
      convexHull ℝ (range (p t) ∩ range (p t'))) (h : edge p s = s(v, w)) :
    ∀ᶠ x in 𝓝 ((2 : ℝ)⁻¹ • (v + w)), ∀ t, x ∈ convexHull ℝ (range (p t)) →
      ∃ r, r.1 = t ∧ edge p r = s(v, w) := by
  refine eventually_all.2 fun t => ?_
  by_cases hμ : (2 : ℝ)⁻¹ • (v + w) ∈ convexHull ℝ (range (p t))
  · refine Eventually.of_forall fun x _ => ?_
    have hμs : (2 : ℝ)⁻¹ • (v + w) = (2 : ℝ)⁻¹ • (tail p s + head p s) := by
      rcases tail_head_of_edge h with h | h
      · rw [h.1, h.2]
      · rw [h.1, h.2, add_comm]
    have hμ' : (2 : ℝ)⁻¹ • (v + w) ∈ convexHull ℝ (range (p s.1)) := by
      rw [hμs, smul_add]
      exact (convex_convexHull ℝ _) (subset_convexHull ℝ _ (mem_range_self s.2))
        (subset_convexHull ℝ _ (mem_range_self (s.2 + 1))) (by positivity) (by positivity)
        (by norm_num)
    have hint := hmeet s.1 t ⟨hμ', hμ⟩
    have hDs := hD s.1
    rw [← det3_side_eq (p := p) s] at hDs
    have h₁ : tail p s ∈ range (p t) := by
      by_contra hk
      have h0 := det3_eq_zero_of_notMem hint hk
      refine hDs ?_
      have e : det3 (p s.1 (s.2 + 1)) (p s.1 (s.2 + 2)) ((2 : ℝ)⁻¹ • (v + w)) =
          2⁻¹ * det3 (tail p s) (head p s) (p s.1 (s.2 + 2)) := by
        rw [hμs]
        simp only [det3, tail, head, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
          smul_eq_mul]
        ring
      linarith
    have h₂ : head p s ∈ range (p t) := by
      by_contra hk
      have h0 := det3_eq_zero_of_notMem hint hk
      have e₁ : s.2 + 1 + 1 = s.2 + 2 := by omega
      have e₂ : s.2 + 1 + 2 = s.2 := by omega
      rw [e₁, e₂] at h0
      refine hDs ?_
      have e : det3 (p s.1 (s.2 + 2)) (p s.1 s.2) ((2 : ℝ)⁻¹ • (v + w)) =
          2⁻¹ * det3 (tail p s) (head p s) (p s.1 (s.2 + 2)) := by
        rw [hμs]
        simp only [det3, tail, head, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
          smul_eq_mul]
        ring
      linarith
    obtain ⟨i, hi⟩ := h₁
    obtain ⟨j, hj⟩ := h₂
    have hij : i ≠ j := fun e => by
      have e' : s.2 = s.2 + 1 := injective_of_det3_ne_zero (hD s.1) (hi.symm.trans (e ▸ hj))
      omega
    have hj' : j = i + 1 ∨ i = j + 1 := by omega
    rcases hj' with rfl | rfl
    · exact ⟨(t, i), rfl, by rw [← h, edge, edge, ← hi, ← hj]; rfl⟩
    · exact ⟨(t, j), rfl, by rw [← h, edge, edge, ← hi, ← hj, Sym2.eq_swap]; rfl⟩
  · exact (((finite_range (p t)).isClosed_convexHull ℝ).isOpen_compl.mem_nhds hμ : _ ∈ 𝓝 _) |>
      Filter.mem_of_superset <| fun x hx hx' => absurd hx' hx

theorem rightHandOrder_of_smul {d u y u' : (ℝ × ℝ) × ℝ} {τ ρ : ℝ} (hρ : 0 ≤ ρ)
    (h : RightHandOrder d u (τ • d + ρ • y) u') : RightHandOrder d u y u' := by
  have h₁ : det3 d u (τ • d + ρ • y) = ρ * det3 d u y := by
    simp only [det3, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
    ring
  have h₂ : det3 d (τ • d + ρ • y) u' = ρ * det3 d y u' := by
    simp only [det3, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
    ring
  rw [RightHandOrder, h₁, h₂] at h
  have key : ∀ r : ℝ, 0 < ρ * r → 0 < r := fun r hr =>
    not_le.1 fun h' => (mul_nonpos_of_nonneg_of_nonpos hρ h').not_gt hr
  exact h.imp (fun h => ⟨key _ h.1, key _ h.2⟩) (Or.imp (fun h => ⟨key _ h.1, h.2⟩)
    fun h => ⟨h.1, key _ h.2⟩)

/-- The order seen from the other end of the axis. -/
theorem rightHandOrder_reverse {v w a b c : (ℝ × ℝ) × ℝ} :
    RightHandOrder (v - w) (c - w) (b - w) (a - w) ↔
      RightHandOrder (w - v) (a - v) (b - v) (c - v) := by
  have key : ∀ a b : (ℝ × ℝ) × ℝ, det3 (v - w) (b - w) (a - w) = det3 (w - v) (a - v) (b - v) :=
    fun a b => by
      simp only [det3, Prod.fst_sub, Prod.snd_sub]
      ring
  simp only [RightHandOrder, key]
  tauto

theorem convex_setOf_det3_pos (a b c : (ℝ × ℝ) × ℝ) : Convex ℝ {x | 0 < det3 a b (x - c)} := by
  have h : {x | 0 < det3 a b (x - c)} = {x | det3 a b c < det3 a b x} := by
    ext x
    rw [mem_ofPred_eq, mem_ofPred_eq, (isLinearMap_det3 _ _).map_sub, sub_pos]
  rw [h]
  exact convex_halfSpace_gt (isLinearMap_det3 a b) _

/-- The part of a small ball between two half planes around an axis is connected. -/
theorem isPreconnected_sector (d u u' v : (ℝ × ℝ) × ℝ) {ε : ℝ} (hε : 0 < ε) (r : ℝ) :
    IsPreconnected (Metric.ball (v + r • d) ε ∩ {x | RightHandOrder d u (x - v) u'}) := by
  set B := Metric.ball (v + r • d) ε
  have hB : Convex ℝ B := convex_ball _ _
  have h₁ := hB.inter (convex_setOf_det3_pos d u v)
  have h₂ := hB.inter (convex_setOf_det3_pos u' d v)
  have hrot : ∀ x, det3 d (x - v) u' = det3 u' d (x - v) := fun x => det3_rotate u' d (x - v)
  by_cases hC : 0 < det3 d u' u
  · have hset : B ∩ {x | RightHandOrder d u (x - v) u'} =
        B ∩ {x | 0 < det3 d u (x - v)} ∪ B ∩ {x | 0 < det3 u' d (x - v)} := by
      ext x
      simp only [RightHandOrder, hrot, mem_inter_iff, mem_union, mem_ofPred_eq]
      tauto
    have hlim : Tendsto (fun η : ℝ => v + r • d - η • (u + u')) (𝓝[>] 0) (𝓝 (v + r • d)) := by
      have h : Continuous fun η : ℝ => v + r • d - η • (u + u') := by fun_prop
      have h' := h.tendsto 0
      rw [zero_smul, sub_zero] at h'
      exact h'.mono_left nhdsWithin_le_nhds
    obtain ⟨η, hηB, hη⟩ := ((hlim.eventually (Metric.ball_mem_nhds _ hε)).and
      eventually_mem_nhdsWithin).exists
    have hη' : 0 < η * det3 d u' u := mul_pos hη hC
    rw [hset]
    refine h₁.isPreconnected.union (v + r • d - η • (u + u')) ⟨hηB, ?_⟩ ⟨hηB, ?_⟩
      h₂.isPreconnected
    · rw [mem_ofPred_eq]
      have e : det3 d u (v + r • d - η • (u + u') - v) = η * det3 d u' u := by
        simp only [det3, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, Prod.fst_sub,
          Prod.snd_sub, smul_eq_mul]
        ring
      rwa [e]
    · rw [mem_ofPred_eq]
      have e : det3 u' d (v + r • d - η • (u + u') - v) = η * det3 d u' u := by
        simp only [det3, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, Prod.fst_sub,
          Prod.snd_sub, smul_eq_mul]
        ring
      rwa [e]
  · have hset : B ∩ {x | RightHandOrder d u (x - v) u'} =
        B ∩ {x | 0 < det3 d u (x - v)} ∩ (B ∩ {x | 0 < det3 u' d (x - v)}) := by
      ext x
      simp only [RightHandOrder, hrot, mem_inter_iff, mem_ofPred_eq]
      tauto
    rw [hset]
    exact (h₁.inter h₂).isPreconnected

theorem fst_ne_of_edge_eq (hD : ∀ t, det3 (p t 0) (p t 1) (p t 2) ≠ 0) {s' : Fin T × Fin 3}
    (h : edge p s = edge p s') (hne : s ≠ s') : s.1 ≠ s'.1 := by
  obtain ⟨t, i⟩ := s
  obtain ⟨t', j⟩ := s'
  rintro rfl
  have hinj := injective_of_det3_ne_zero (hD t)
  refine hne (Prod.ext rfl ?_)
  rcases tail_head_of_edge h with h | h
  · exact hinj h.1
  · have h₁ : i = j + 1 := hinj h.1
    have h₂ : i + 1 = j := hinj h.2
    omega

/-- Two triangles along an edge do not leave it in the same half plane. -/
theorem not_same_half_plane (hD : ∀ t, det3 (p t 0) (p t 1) (p t 2) ≠ 0)
    (htri : Function.Injective fun t => Finset.univ.image (p t))
    (hmeet : ∀ t t', convexHull ℝ (range (p t)) ∩ convexHull ℝ (range (p t')) ⊆
      convexHull ℝ (range (p t) ∩ range (p t')))
    {s' : Fin T × Fin 3} (hs : edge p s = s(v, w)) (hs' : edge p s' = s(v, w)) (hne : s ≠ s')
    {τ ρ : ℝ} (hρ : 0 < ρ) :
    p s'.1 (s'.2 + 2) - v ≠ τ • (w - v) + ρ • (p s.1 (s.2 + 2) - v) := by
  intro h
  have hlim : Tendsto (fun η : ℝ => (2 : ℝ)⁻¹ • (v + w) + η • (p s'.1 (s'.2 + 2) - v)) (𝓝[>] 0)
      (𝓝 ((2 : ℝ)⁻¹ • (v + w))) := by
    have h : Continuous fun η : ℝ => (2 : ℝ)⁻¹ • (v + w) + η • (p s'.1 (s'.2 + 2) - v) := by
      fun_prop
    have h' := h.tendsto 0
    rw [zero_smul, add_zero] at h'
    exact h'.mono_left nhdsWithin_le_nhds
  obtain ⟨η, ⟨h₁, h₂⟩, hη⟩ := ((hlim.eventually ((eventually_mem_face hD hs).and
    (eventually_mem_face hD hs'))).and eventually_mem_nhdsWithin).exists
  have hη' : 0 < η := hη
  refine notMem_convexHull_of_mem_face hD htri hmeet
    (fst_ne_of_edge_eq hD (hs.trans hs'.symm) hne).symm
    (h₁ (2⁻¹ + η * τ) (η * ρ) (by positivity) ?_)
    (mem_convexHull_of_mem_face (h₂ 2⁻¹ η hη ?_))
  · rw [h]
    module
  · module

/-- Just after a triangle along an edge comes the sector between it and any other one. -/
theorem exists_mem_face_forward (hD : ∀ t, det3 (p t 0) (p t 1) (p t 2) ≠ 0)
    (htri : Function.Injective fun t => Finset.univ.image (p t))
    (hmeet : ∀ t t', convexHull ℝ (range (p t)) ∩ convexHull ℝ (range (p t')) ⊆
      convexHull ℝ (range (p t) ∩ range (p t')))
    {s' : Fin T × Fin 3} (hs : edge p s = s(v, w)) (hs' : edge p s' = s(v, w)) (hne : s ≠ s')
    {N : Set ((ℝ × ℝ) × ℝ)} (hN : N ∈ 𝓝 ((2 : ℝ)⁻¹ • (v + w))) :
    ∃ z ∈ face (p s.1), z ∈ N ∧ ∀ᶠ x in 𝓝 z, 0 < det3 (w - v) (p s.1 (s.2 + 2) - v) (x - v) →
      RightHandOrder (w - v) (p s.1 (s.2 + 2) - v) (x - v) (p s'.1 (s'.2 + 2) - v) := by
  have hlim : Tendsto (fun η : ℝ => (2 : ℝ)⁻¹ • (v + w) + η • (p s.1 (s.2 + 2) - v)) (𝓝[>] 0)
      (𝓝 ((2 : ℝ)⁻¹ • (v + w))) := by
    have h : Continuous fun η : ℝ => (2 : ℝ)⁻¹ • (v + w) + η • (p s.1 (s.2 + 2) - v) := by
      fun_prop
    have h' := h.tendsto 0
    rw [zero_smul, add_zero] at h'
    exact h'.mono_left nhdsWithin_le_nhds
  obtain ⟨η, ⟨h₁, h₂⟩, hη⟩ := ((hlim.eventually ((eventually_mem_face hD hs).and
    hN)).and eventually_mem_nhdsWithin).exists
  refine ⟨_, h₁ 2⁻¹ η hη (by module), h₂, ?_⟩
  set d := w - v
  set u := p s.1 (s.2 + 2) - v with hu
  set u' := p s'.1 (s'.2 + 2) - v with hu'
  rcases lt_trichotomy (det3 d u u') 0 with h | h | h
  · refine Eventually.of_forall fun x hx => Or.inr (Or.inr ⟨?_, hx⟩)
    rw [det3_swap d u u']
    exact neg_pos.2 h
  · refine Eventually.of_forall fun x hx => Or.inl ⟨hx, ?_⟩
    by_contra hx'
    have hcr := det3_smul_eq d u (x - v) u'
    rw [h, zero_smul, add_zero] at hcr
    have hd : det3 (x - v) d u' = -det3 d (x - v) u' := by
      unfold det3
      ring
    have hsol : u' = ((det3 d u (x - v))⁻¹ * det3 u (x - v) u') • d +
        ((det3 d u (x - v))⁻¹ * det3 (x - v) d u') • u := by
      rw [mul_smul, mul_smul, ← smul_add, ← hcr, inv_smul_smul₀ hx.ne']
    refine not_same_half_plane hD htri hmeet hs hs' hne ?_ hsol
    refine mul_pos (inv_pos.2 hx) (lt_of_le_of_ne (by rw [hd]; linarith) fun h0 => ?_)
    rw [← h0, mul_zero, zero_smul, add_zero] at hsol
    refine hD s'.1 ?_
    have e : p s'.1 (s'.2 + 2) = u' + v := (sub_add_cancel _ _).symm
    rw [← det3_side_eq (p := p) s', e, hsol]
    rcases tail_head_of_edge hs' with h | h
    · rw [h.1, h.2]
      simp only [d, det3, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, Prod.fst_sub,
        Prod.snd_sub, smul_eq_mul]
      ring
    · rw [h.1, h.2]
      simp only [d, det3, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, Prod.fst_sub,
        Prod.snd_sub, smul_eq_mul]
      ring
  · have hev : ∀ᶠ x in 𝓝 ((2 : ℝ)⁻¹ • (v + w) + η • u), 0 < det3 d (x - v) u' := by
      have hc : Continuous fun x => det3 d (x - v) u' := by
        unfold det3
        fun_prop
      refine eventually_pos hc ?_
      have e : det3 d ((2 : ℝ)⁻¹ • (v + w) + η • u - v) u' = η * det3 d u u' := by
        simp only [d, det3, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, Prod.fst_sub,
          Prod.snd_sub, smul_eq_mul]
        ring
      rw [e]
      exact mul_pos hη h
    exact hev.mono fun x hx hx' => Or.inl ⟨hx', hx⟩

/-- In every neighbourhood of the midpoint of an edge there is a point just after a triangle along
it, in the sector up to any other one, with the label of that side of the triangle. -/
theorem exists_label_forward {A : Type*} {f : (ℝ × ℝ) × ℝ → A} {below above : Fin T → A}
    (hD : ∀ t, det3 (p t 0) (p t 1) (p t 2) ≠ 0)
    (htri : Function.Injective fun t => Finset.univ.image (p t))
    (hmeet : ∀ t t', convexHull ℝ (range (p t)) ∩ convexHull ℝ (range (p t')) ⊆
      convexHull ℝ (range (p t) ∩ range (p t')))
    (hf : ∀ t, ∀ z ∈ face (p t), ∀ᶠ x in 𝓝 z,
      (0 < height (p t) x → f x = above t) ∧ (height (p t) x < 0 → f x = below t))
    {s' : Fin T × Fin 3} (hs : edge p s = s(v, w)) (hs' : edge p s' = s(v, w)) (hne : s ≠ s')
    {N : Set ((ℝ × ℝ) × ℝ)} (hNo : IsOpen N) (hN : (2 : ℝ)⁻¹ • (v + w) ∈ N) :
    ∃ x ∈ N, RightHandOrder (w - v) (p s.1 (s.2 + 2) - v) (x - v) (p s'.1 (s'.2 + 2) - v) ∧
      f x = if tail p s = v then above s.1 else below s.1 := by
  obtain ⟨z, hz, hzN, hz'⟩ := exists_mem_face_forward hD htri hmeet hs hs' hne (hNo.mem_nhds hN)
  have hσ : (if tail p s = v then (1 : ℝ) else -1) ≠ 0 := by
    split_ifs <;> norm_num
  obtain ⟨x, hx, hxN, hx', hxa, hxb⟩ := ((frequently_height_pos (hD s.1) hz.2 hσ).and_eventually
    ((hNo.eventually_mem hzN).and (hz'.and (hf s.1 z hz)))).exists
  have hpos : 0 < det3 (w - v) (p s.1 (s.2 + 2) - v) (x - v) := by
    rw [height_of_edge hs] at hx
    split_ifs at hx <;> linarith
  refine ⟨x, hxN, hx' hpos, ?_⟩
  split_ifs with h
  · exact hxa (by rw [if_pos h, one_mul] at hx; exact hx)
  · exact hxb (by rw [if_neg h, neg_one_mul, neg_pos] at hx; exact hx)

/-- The theorem for a space whose origin is in general position. -/
theorem exists_regionLabels_of_det3_ne_zero {A : Type*} [AddCommGroup A] {m : Fin T → A}
    (hD : ∀ t, det3 (p t 0) (p t 1) (p t 2) ≠ 0)
    (htri : Function.Injective fun t => Finset.univ.image (p t))
    (hmeet : ∀ t t', convexHull ℝ (range (p t)) ∩ convexHull ℝ (range (p t')) ⊆
      convexHull ℝ (range (p t) ∩ range (p t')))
    (hm : ∀ v w, ∑ s with tail p s = v ∧ head p s = w, m s.1 =
      ∑ s with tail p s = w ∧ head p s = v, m s.1) :
    ∃ below above : Fin T → A, (∀ t, above t = below t + m t) ∧
      ∀ v w s s', s ≠ s' → edge p s = s(v, w) → edge p s' = s(v, w) →
        (∀ r, edge p r = s(v, w) → ¬ RightHandOrder (w - v) (p s.1 (s.2 + 2) - v)
          (p r.1 (r.2 + 2) - v) (p s'.1 (s'.2 + 2) - v)) →
        (if tail p s = v then above s.1 else below s.1) =
          if tail p s' = v then below s'.1 else above s'.1 := by
  choose below above hab hlab using exists_label_sides (m := m) hD htri hmeet hm
  refine ⟨below, above, hab, fun v w s s' hne hs hs' hemp => ?_⟩
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 (eventually_exists_side hD hmeet hs)
  have hμ : v + (2 : ℝ)⁻¹ • (w - v) = (2 : ℝ)⁻¹ • (v + w) := by module
  have hpre := isPreconnected_sector (w - v) (p s.1 (s.2 + 2) - v) (p s'.1 (s'.2 + 2) - v) v hε 2⁻¹
  rw [hμ] at hpre
  have hoff : ∀ x ∈ Metric.ball ((2 : ℝ)⁻¹ • (v + w)) ε ∩ {x | RightHandOrder (w - v)
      (p s.1 (s.2 + 2) - v) (x - v) (p s'.1 (s'.2 + 2) - v)},
      ∀ t, x ∉ convexHull ℝ (range (p t)) := by
    rintro x ⟨hx, hx'⟩ t hxt
    obtain ⟨r, rfl, hr⟩ := hball x hx t hxt
    obtain ⟨τ, ρ, hρ, e⟩ := exists_of_mem_convexHull hr hxt
    rw [mem_ofPred_eq, e] at hx'
    exact hemp r hr (rightHandOrder_of_smul hρ hx')
  obtain ⟨x, hxN, hx, hxl⟩ := exists_label_forward hD htri hmeet hlab hs hs' hne Metric.isOpen_ball
    (Metric.mem_ball_self hε)
  obtain ⟨y, hyN, hy, hyl⟩ := exists_label_forward hD htri hmeet hlab (hs'.trans Sym2.eq_swap)
    (hs.trans Sym2.eq_swap) hne.symm Metric.isOpen_ball
    (by rw [add_comm]; exact Metric.mem_ball_self hε)
  have hy' : RightHandOrder (w - v) (p s.1 (s.2 + 2) - v) (y - v) (p s'.1 (s'.2 + 2) - v) :=
    rightHandOrder_reverse.1 hy
  have key := eq_of_isPreconnected hpre
    (fun x hx => eventually_label_eq_label hD hm (hoff x hx)) ⟨hxN, hx⟩ ⟨hyN, hy'⟩
  have hne' : tail p s' ≠ head p s' := fun e => by
    have h : s'.2 = s'.2 + 1 := injective_of_det3_ne_zero (hD s'.1) e
    omega
  rw [← hxl, key, hyl]
  rcases tail_head_of_edge hs' with ⟨h, h'⟩ | ⟨h, h'⟩
  · rw [if_pos h, if_neg fun e => hne' (e.trans h'.symm)]
  · rw [if_pos h, if_neg fun e => hne' (e.trans h'.symm)]

end Edge

/-- The determinant with two sides of a triangle is not identically zero. -/
theorem exists_det3_ne_zero {a : Fin 3 → (ℝ × ℝ) × ℝ} (ha : AffineIndependent ℝ a) :
    ∃ x, det3 (a 1 - a 0) (a 2 - a 0) x ≠ 0 := by
  set u := a 1 - a 0 with hu
  set v := a 2 - a 0 with hv
  have key : ∀ r t : ℝ, r • u + t • v = 0 → r = 0 ∧ t = 0 := fun r t h => by
    have h' := affineIndependent_iff.1 ha Finset.univ ![-r - t, r, t]
      (by simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          ring) (by
        rw [Fin.sum_univ_three, ← h]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hu, hv]
        module)
    exact ⟨h' 1 (Finset.mem_univ _), h' 2 (Finset.mem_univ _)⟩
  by_contra h
  push Not at h
  have h₁ := h ((1, 0), 0)
  have h₂ := h ((0, 1), 0)
  have h₃ := h ((0, 0), 1)
  simp only [det3, mul_zero, mul_one, zero_sub, sub_zero, add_zero] at h₁ h₂ h₃
  have e₁ := key v.1.1 (-u.1.1) (by ext <;> simp <;> linarith)
  have e₂ := key v.1.2 (-u.1.2) (by ext <;> simp <;> linarith)
  have e₃ := key v.2 (-u.2) (by ext <;> simp <;> linarith)
  have hu0 : u = 0 := by
    ext
    · simpa using e₁.2
    · simpa using e₂.2
    · simpa using e₃.2
  exact one_ne_zero (key 1 0 (by rw [hu0, smul_zero, zero_smul, add_zero])).1

/-- Some point lies on none of the planes of the triangles. -/
theorem exists_height_ne_zero {T : ℕ} {p : Fin T → Fin 3 → (ℝ × ℝ) × ℝ}
    (haff : ∀ t, AffineIndependent ℝ (p t)) : ∃ q, ∀ t, height (p t) q ≠ 0 := by
  have key : ∀ t, IsOpen {x | height (p t) x ≠ 0} ∧ Dense {x | height (p t) x ≠ 0} := fun t => by
    have h₁ := PL.isOpen_and_dense_setOf_sub_notMem (p t 0)
      ((isLinearMap_det3 (p t 1 - p t 0) (p t 2 - p t 0)).mk' _).ker
    have h₂ : ((isLinearMap_det3 (p t 1 - p t 0) (p t 2 - p t 0)).mk' _).ker ≠ ⊤ := fun e => by
      obtain ⟨x, hx⟩ := exists_det3_ne_zero (haff t)
      exact hx (LinearMap.mem_ker.1 (e ▸ Submodule.mem_top (x := x)))
    simpa [h₂, height] using h₁
  obtain ⟨q, hq⟩ := (dense_iInter_of_isOpen (fun t => (key t).1) fun t => (key t).2).nonempty
  exact ⟨q, fun t => mem_iInter.1 hq t⟩

end RegionLabels

open RegionLabels in
/-- **Labels of the regions of a triangulated complex in space.**  Let the triangles of a complex in
space carry coefficients that form a cycle: along every edge the coefficients of the sides in one
direction add up to those in the other.  Then the regions of its complement can be labelled in such
a way that the label above a triangle, on the side from which its corners turn by the right hand, is
the one below it plus its coefficient.  In terms of the triangles: they have labels `below` and
`above` with this difference, and two sides of an edge with no other one between them, in the order
of the right-hand rule about the edge, have the same label on the sides that face each other. -/
theorem exists_regionLabels {A : Type*} [AddCommGroup A] {T : ℕ}
    {vertex : Fin T → Fin 3 → (ℝ × ℝ) × ℝ} (haff : ∀ t, AffineIndependent ℝ (vertex t))
    (htri : Function.Injective fun t => Finset.univ.image (vertex t))
    (hmeet : ∀ t t', convexHull ℝ (Set.range (vertex t)) ∩ convexHull ℝ (Set.range (vertex t')) ⊆
      convexHull ℝ (Set.range (vertex t) ∩ Set.range (vertex t')))
    (m : Fin T → A)
    (hm : ∀ v w, ∑ s with tail vertex s = v ∧ head vertex s = w, m s.1 =
      ∑ s with tail vertex s = w ∧ head vertex s = v, m s.1) :
    ∃ below above : Fin T → A, (∀ t, above t = below t + m t) ∧
      ∀ v w s s', s ≠ s' → edge vertex s = s(v, w) → edge vertex s' = s(v, w) →
        (∀ r, edge vertex r = s(v, w) → ¬ RightHandOrder (w - v) (vertex s.1 (s.2 + 2) - v)
          (vertex r.1 (r.2 + 2) - v) (vertex s'.1 (s'.2 + 2) - v)) →
        (if tail vertex s = v then above s.1 else below s.1) =
          if tail vertex s' = v then below s'.1 else above s'.1 := by
  obtain ⟨q, hq⟩ := exists_height_ne_zero haff
  set p : Fin T → Fin 3 → (ℝ × ℝ) × ℝ := fun t k => vertex t k - q
  have hrange : ∀ t, range (p t) = (· - q) '' range (vertex t) := fun t => by
    rw [← range_comp]
    rfl
  have hhull : ∀ S : Set ((ℝ × ℝ) × ℝ), convexHull ℝ ((· - q) '' S) = (· - q) '' convexHull ℝ S :=
    fun S => ((AffineMap.id ℝ ((ℝ × ℝ) × ℝ) - AffineMap.const ℝ _ q).image_convexHull S).symm
  have hinj : Function.Injective fun x : (ℝ × ℝ) × ℝ => x - q := sub_left_injective
  have hsums : ∀ v w, ∑ s with tail p s = v ∧ head p s = w, m s.1 =
      ∑ s with tail vertex s = v + q ∧ head vertex s = w + q, m s.1 := fun v w =>
    Finset.sum_congr (Finset.filter_congr fun s _ => and_congr sub_eq_iff_eq_add sub_eq_iff_eq_add)
      fun _ _ => rfl
  have hD : ∀ t, det3 (p t 0) (p t 1) (p t 2) ≠ 0 := fun t => by
    have e : det3 (p t 0) (p t 1) (p t 2) = -height (vertex t) q := by
      simp only [p, height, det3, Prod.fst_sub, Prod.snd_sub]
      ring
    rw [e]
    exact neg_ne_zero.2 (hq t)
  have htri' : Function.Injective fun t => Finset.univ.image (p t) := fun t t' e => htri <| by
    refine Finset.image_injective hinj ?_
    rw [Finset.image_image, Finset.image_image]
    exact e
  have hmeet' : ∀ t t', convexHull ℝ (range (p t)) ∩ convexHull ℝ (range (p t')) ⊆
      convexHull ℝ (range (p t) ∩ range (p t')) := fun t t' => by
    rw [hrange, hrange, hhull, hhull, ← image_inter hinj, ← image_inter hinj, hhull]
    exact image_mono (hmeet t t')
  obtain ⟨below, above, hab, h⟩ := exists_regionLabels_of_det3_ne_zero hD htri' hmeet' fun v w =>
    (hsums v w).trans ((hm _ _).trans (hsums w v).symm)
  refine ⟨below, above, hab, fun v w s s' hne hs hs' hemp => ?_⟩
  have hedge : ∀ r, edge p r = s(v - q, w - q) ↔ edge vertex r = s(v, w) := fun r =>
    (Sym2.map.injective hinj).eq_iff (a := edge vertex r) (b := s(v, w))
  have hthird : ∀ r : Fin T × Fin 3, p r.1 (r.2 + 2) - (v - q) = vertex r.1 (r.2 + 2) - v :=
    fun r => sub_sub_sub_cancel_right _ _ _
  have key := h (v - q) (w - q) s s' hne ((hedge s).2 hs) ((hedge s').2 hs') fun r hr => by
    rw [hthird, hthird, hthird, sub_sub_sub_cancel_right]
    exact hemp r ((hedge r).1 hr)
  have htail : ∀ r, tail p r = v - q ↔ tail vertex r = v := fun r => sub_left_inj
  simpa only [htail] using key

end GlFoam
