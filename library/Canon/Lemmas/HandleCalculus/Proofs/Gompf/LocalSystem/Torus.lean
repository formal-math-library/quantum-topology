/-
A torus with two independent maps to the circle in the complement of a compact set in a chart.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Wall.SumMoves
import Canon.Lemmas.Manifold.InteriorChart

/-!
# A torus in the complement of a wall

In the product of two planes a torus is surrounded by a wall with a door.  The two angles of the
torus extend over the inside of the wall, and, since they are small at the door, also over the
outside.  So every open set of a connected manifold of dimension four contains a compact set, with
connected complement, such that a torus in the complement has two independent maps to the circle.

## Main results

* `HandleCalculus.Gompf.isConnected_compl_torusWall`: the complement of the wall is connected.
* `HandleCalculus.Gompf.exists_torus`: the torus in a manifold.
-/

open Set Function Topology
open HandleCalculus.Wall (ClosedFour)
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.Gompf

/-- The distance from the torus of the points with both absolute values equal to two. -/
def torusDist (p : ℂ × ℂ) : ℝ := max |‖p.1‖ - 2| |‖p.2‖ - 2|

/-- The wall around the torus: the points at distance one outside the door, where both real parts
are positive. -/
def torusWall : Set (ℂ × ℂ) := {p | torusDist p = 1 ∧ (p.1.re ≤ 0 ∨ p.2.re ≤ 0)}

theorem continuous_torusDist : Continuous torusDist := by
  unfold torusDist
  fun_prop

theorem norm_le_torusDist (p : ℂ × ℂ) : ‖p‖ ≤ torusDist p + 2 := by
  refine max_le ?_ ?_
  · have := (le_abs_self (‖p.1‖ - 2)).trans (le_max_left _ |‖p.2‖ - 2|)
    change ‖p.1‖ - 2 ≤ torusDist p at this
    linarith
  · have := (le_abs_self (‖p.2‖ - 2)).trans (le_max_right |‖p.1‖ - 2| _)
    change ‖p.2‖ - 2 ≤ torusDist p at this
    linarith

theorem isCompact_torusWall : IsCompact torusWall := by
  refine (isCompact_closedBall (0 : ℂ × ℂ) 3).of_isClosed_subset ?_ fun p hp => ?_
  · exact (isClosed_eq continuous_torusDist continuous_const).inter
      ((isClosed_le (Complex.continuous_re.comp continuous_fst) continuous_const).union
        (isClosed_le (Complex.continuous_re.comp continuous_snd) continuous_const))
  · have := norm_le_torusDist p
    rw [hp.1] at this
    rw [mem_closedBall_zero_iff]
    linarith

/-- A complex number with positive real part stays so when its argument shrinks. -/
theorem re_norm_mul_exp_pos {z : ℂ} (hz : 0 < z.re) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    0 < ((‖z‖ : ℂ) * Complex.exp ((t * z.arg : ℝ) * Complex.I)).re := by
  have h0 : z ≠ 0 := fun h => by simp [h] at hz
  have h1 : |z.arg| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hz)
  have h2 : |t * z.arg| < Real.pi / 2 := by
    rw [abs_mul, abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) ht.2).trans_lt h1
  rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  exact mul_pos (norm_pos_iff.2 h0) (Real.cos_pos_of_mem_Ioo (abs_lt.1 h2))

/-- The complement of the wall is connected. -/
theorem isConnected_compl_torusWall : IsConnected torusWallᶜ := by
  have hreal : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → ((a : ℂ), (b : ℂ)) ∈ torusWallᶜ := by
    rintro a b ha hb ⟨h1, h2⟩
    have h3 : |a - 2| ≤ 1 ∧ |b - 2| ≤ 1 := by
      have := max_le_iff.1 h1.le
      simpa [abs_of_nonneg ha, abs_of_nonneg hb] using this
    rw [abs_le, abs_le] at h3
    simp only [Complex.ofReal_re] at h2
    rcases h2 with h2 | h2 <;> linarith [h3.1.1, h3.2.1]
  refine IsPathConnected.isConnected ⟨((0 : ℝ), (0 : ℝ)), hreal 0 0 le_rfl le_rfl, fun p hp => ?_⟩
  refine (JoinedIn.ofLine (f := fun t : ℝ => (((t * ‖p.1‖ : ℝ) : ℂ), ((t * ‖p.2‖ : ℝ) : ℂ)))
    (y := ((‖p.1‖ : ℂ), (‖p.2‖ : ℂ))) (by fun_prop) (by simp) (by simp) ?_).trans
    (JoinedIn.ofLine (f := fun t : ℝ => ((‖p.1‖ : ℂ) * Complex.exp ((t * p.1.arg : ℝ) * Complex.I),
      (‖p.2‖ : ℂ) * Complex.exp ((t * p.2.arg : ℝ) * Complex.I))) (by fun_prop) (by simp)
      (by simp [Complex.norm_mul_exp_arg_mul_I]) ?_)
  · rintro _ ⟨t, ht, rfl⟩
    exact hreal _ _ (mul_nonneg ht.1 (norm_nonneg _)) (mul_nonneg ht.1 (norm_nonneg _))
  · rintro _ ⟨t, ht, rfl⟩ ⟨h1, h2⟩
    have h3 : torusDist p = 1 := by
      rw [← h1]
      simp only [torusDist, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_real, norm_norm,
        mul_one]
    have h4 : 0 < p.1.re ∧ 0 < p.2.re := by
      by_contra h
      exact hp ⟨h3, by rwa [not_and_or, not_lt, not_lt] at h⟩
    exact h2.elim (re_norm_mul_exp_pos h4.1 ht).not_ge (re_norm_mul_exp_pos h4.2 ht).not_ge

variable {X : Type*} [TopologicalSpace X] [T2Space X] {j : ℂ × ℂ → X}

/-- A compact set with connected complement in a chart has connected complement. -/
theorem isConnected_compl_image [ConnectedSpace X] (hj : IsOpenEmbedding j) {K : Set (ℂ × ℂ)}
    (hK : IsCompact K) (hc : IsConnected Kᶜ) : IsConnected (j '' K)ᶜ := by
  have hsub : j '' Kᶜ ⊆ (j '' K)ᶜ := (image_compl_subset hj.injective)
  have hopen : IsOpen (j '' K)ᶜ := (hK.image hj.continuous).isClosed.isOpen_compl
  have key : ∀ A B : Set X, IsOpen A → IsOpen B → (j '' K)ᶜ ⊆ A ∪ B → (j '' K)ᶜ ∩ (A ∩ B) = ∅ →
      j '' Kᶜ ⊆ A → (j '' K)ᶜ ⊆ A := by
    intro A B hA hB hAB hdisj hV
    have h1 : (univ : Set X) ⊆ (A ∩ (j '' K)ᶜ ∪ range j) ∨
        (univ : Set X) ⊆ B ∩ (j '' K)ᶜ := by
      refine isPreconnected_iff_subset_of_disjoint.1 isPreconnected_univ _ _
        ((hA.inter hopen).union hj.isOpen_range) (hB.inter hopen) (fun x _ => ?_) ?_
      · by_cases hx : x ∈ j '' K
        · exact Or.inl (Or.inr (image_subset_range _ _ hx))
        · exact (hAB hx).elim (fun h => Or.inl (Or.inl ⟨h, hx⟩)) fun h => Or.inr ⟨h, hx⟩
      · rw [univ_inter, eq_empty_iff_forall_notMem]
        rintro x ⟨h1 | ⟨p, rfl⟩, h2⟩
        · exact (hdisj.le ⟨h1.2, h1.1, h2.1⟩ : x ∈ (∅ : Set X))
        · have hp : p ∉ K := fun h => h2.2 (mem_image_of_mem j h)
          exact (hdisj.le ⟨h2.2, hV (mem_image_of_mem j hp), h2.1⟩ : j p ∈ (∅ : Set X))
    rcases h1 with h1 | h1
    · intro x hx
      rcases h1 (mem_univ x) with h | ⟨p, rfl⟩
      · exact h.1
      · exact hV (mem_image_of_mem j fun h => hx (mem_image_of_mem j h))
    · obtain ⟨p, hp⟩ := hc.nonempty
      exact (hdisj.le ⟨(h1 (mem_univ (j p))).2, hV (mem_image_of_mem j hp),
        (h1 (mem_univ (j p))).1⟩ : j p ∈ (∅ : Set X)).elim
  refine ⟨(hc.nonempty.image j).mono hsub, isPreconnected_iff_subset_of_disjoint.2
    fun A B hA hB hAB hdisj => ?_⟩
  refine (isPreconnected_iff_subset_of_disjoint.1 (hc.isPreconnected.image j
    hj.continuous.continuousOn) A B hA hB (hsub.trans hAB)
    (subset_empty_iff.1 ((inter_subset_inter_left _ hsub).trans hdisj.le))).imp
    (key A B hA hB hAB hdisj) (key B A hB hA (by rwa [union_comm]) (by rwa [inter_comm B A]))

/-- A function on the chart without zeros near the torus, whose real part is not negative at the
door, gives a map of the complement of the wall to the circle. -/
theorem exists_circleMap (hj : IsOpenEmbedding j) {q : ℂ × ℂ → ℂ} (hq : Continuous q)
    (h0 : ∀ p, torusDist p ≤ 1 → q p ≠ 0)
    (h1 : ∀ p ∉ torusWall, torusDist p = 1 → 0 ≤ (q p).re) :
    ∃ u : C(((j '' torusWall)ᶜ : Set X), Circle), ∀ (p : ℂ × ℂ) (hp : j p ∉ j '' torusWall),
      torusDist p ≤ 1 → ((u ⟨j p, hp⟩ : Circle) : ℂ) = q p / ‖q p‖ := by
  have hext : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℂ × ℂ → E),
      Continuous f → Continuous (extend j (fun p => max 0 (2 - torusDist p) • f p) 0) := by
    intro E _ _ f hf
    have hs : HasCompactSupport fun p => max 0 (2 - torusDist p) • f p := by
      refine HasCompactSupport.intro (isCompact_closedBall (0 : ℂ × ℂ) 4) fun p hp => ?_
      rw [mem_closedBall_zero_iff, not_le] at hp
      have := norm_le_torusDist p
      rw [max_eq_left (by linarith), zero_smul]
    refine continuous_of_tsupport fun x h => ?_
    obtain ⟨y, -, rfl⟩ := hs.tsupport_extend_zero_subset hj.continuous h
    rw [← hj.continuousAt_iff, extend_comp hj.injective]
    exact ((continuous_const.max (continuous_const.sub continuous_torusDist)).smul hf).continuousAt
  have hN := hext (fun _ => (1 : ℝ)) continuous_const
  have hA := hext q hq
  have hB := hext (fun p => ((|(q p).re| : ℝ) : ℂ) + (q p).im * Complex.I - 1) (by fun_prop)
  set N : X → ℝ := extend j (fun p => max 0 (2 - torusDist p) • (1 : ℝ)) 0
  set A : X → ℂ := extend j (fun p => max 0 (2 - torusDist p) • q p) 0
  set B : X → ℂ := extend j (fun p => max 0 (2 - torusDist p) •
    (((|(q p).re| : ℝ) : ℂ) + (q p).im * Complex.I - 1)) 0
  have hNj : ∀ p, N (j p) = max 0 (2 - torusDist p) := fun p => by
    simp only [N, hj.injective.extend_apply, smul_eq_mul, mul_one]
  have hAj : ∀ p, A (j p) = max 0 (2 - torusDist p) • q p := fun p =>
    hj.injective.extend_apply _ _ _
  have hBj : ∀ p, B (j p) = max 0 (2 - torusDist p) •
      (((|(q p).re| : ℝ) : ℂ) + (q p).im * Complex.I - 1) := fun p =>
    hj.injective.extend_apply _ _ _
  let F : ((j '' torusWall)ᶜ : Set X) → ℂ := fun x => if 1 ≤ N x then A x else 1 + B x
  have hF : Continuous F := by
    refine Continuous.if_le (hA.comp continuous_subtype_val)
      (continuous_const.add (hB.comp continuous_subtype_val)) continuous_const
      (hN.comp continuous_subtype_val) fun x hx => ?_
    obtain ⟨p, hp⟩ : (x : X) ∈ range j := by
      by_contra h
      exact one_ne_zero (hx.trans (extend_apply' _ _ _ h))
    rw [← hp, hNj] at hx
    have h2 : torusDist p = 1 := by
      rcases max_choice 0 (2 - torusDist p) with h | h <;> rw [h] at hx <;> linarith
    have h3 := h1 p (fun h => x.2 (hp ▸ mem_image_of_mem j h)) h2
    rw [← hp, hAj, hBj, ← hx, abs_of_nonneg h3, Complex.re_add_im, one_smul, one_smul,
      add_sub_cancel]
  have hF0 : ∀ x, F x ≠ 0 := by
    intro x
    by_cases hx : (x : X) ∈ range j
    · obtain ⟨p, hp⟩ := hx
      simp only [F, ← hp, hNj, hAj, hBj]
      split_ifs with h
      · have h2 : torusDist p ≤ 1 := by
          rcases le_max_iff.1 h with h | h <;> linarith
        exact smul_ne_zero (by linarith) (h0 p h2)
      · intro h2
        have h3 := congrArg Complex.re h2
        simp at h3
        rw [not_le] at h
        nlinarith [le_max_left 0 (2 - torusDist p), abs_nonneg (q p).re]
    · have h2 : N x = 0 := extend_apply' _ _ _ hx
      have h3 : B x = 0 := extend_apply' _ _ _ hx
      simp [F, h2, h3, zero_lt_one.not_ge]
  refine ⟨⟨fun x => ⟨F x / ‖F x‖, ?_⟩, ?_⟩, fun p hp h => ?_⟩
  · refine mem_sphere_zero_iff_norm.2 ?_
    rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 (hF0 x))]
  · refine continuous_induced_rng.2 ?_
    exact hF.div (Complex.continuous_ofReal.comp hF.norm) fun x => by simpa using hF0 x
  · have h2 : (1 : ℝ) ≤ max 0 (2 - torusDist p) := le_max_of_le_right (by linarith)
    change F ⟨j p, hp⟩ / ‖F ⟨j p, hp⟩‖ = _
    have h3 : max 0 (2 - torusDist p) ≠ 0 := by linarith
    simp only [F, hNj, hAj, if_pos h2, Complex.real_smul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (zero_le_one.trans h2), Complex.ofReal_mul]
    exact mul_div_mul_left _ _ (Complex.ofReal_ne_zero.2 h3)

/-- **A torus outside a wall.**  A manifold with a chart onto the product of two planes contains,
inside the chart, a compact set with connected complement, such that the complement contains a
torus with two independent maps to the circle. -/
theorem exists_torus_of_isOpenEmbedding [ConnectedSpace X] (hj : IsOpenEmbedding j) :
    ∃ (L : Set X) (u v : C((Lᶜ : Set X), Circle)) (t : C(Circle × Circle, (Lᶜ : Set X))),
      IsCompact L ∧ L ⊆ range j ∧ IsConnected Lᶜ ∧ (∀ p, u (t p) = p.1) ∧ ∀ p, v (t p) = p.2 := by
  obtain ⟨u, hu⟩ := exists_circleMap (q := Prod.fst) hj continuous_fst (fun p hp h => by
    have h2 := (le_max_left _ _).trans hp
    norm_num [h] at h2) fun p hp h => (not_le.1 fun h2 => hp ⟨h, Or.inl h2⟩).le
  obtain ⟨v, hv⟩ := exists_circleMap (q := Prod.snd) hj continuous_snd (fun p hp h => by
    have h2 := (le_max_right _ _).trans hp
    norm_num [h] at h2) fun p hp h => (not_le.1 fun h2 => hp ⟨h, Or.inr h2⟩).le
  have ht : ∀ p : Circle × Circle, torusDist ((2 : ℝ) • (p.1 : ℂ), (2 : ℝ) • (p.2 : ℂ)) = 0 := by
    intro p
    simp [torusDist, Circle.norm_coe]
  have ht' : ∀ p : Circle × Circle, j ((2 : ℝ) • (p.1 : ℂ), (2 : ℝ) • (p.2 : ℂ)) ∉
      j '' torusWall := by
    rintro p ⟨q, hq, h⟩
    rw [hj.injective h] at hq
    exact zero_ne_one ((ht p).symm.trans hq.1)
  refine ⟨j '' torusWall, u, v, ⟨fun p => ⟨_, ht' p⟩, ?_⟩, isCompact_torusWall.image hj.continuous,
    image_subset_range _ _, isConnected_compl_image hj isCompact_torusWall
      isConnected_compl_torusWall, fun p => ?_, fun p => ?_⟩
  · refine Continuous.subtype_mk (hj.continuous.comp ?_) _
    fun_prop
  · refine Circle.ext ((hu _ (ht' p) (by rw [ht]; exact zero_le_one)).trans ?_)
    simp [Circle.norm_coe]
  · refine Circle.ext ((hv _ (ht' p) (by rw [ht]; exact zero_le_one)).trans ?_)
    simp [Circle.norm_coe]

/-- Every nonempty open set of a connected closed four-manifold contains a compact set with
connected complement, such that the complement contains a torus with two independent maps to the
circle. -/
theorem exists_torus (N : ClosedFour) [ConnectedSpace N.carrier] {O : Set N.carrier}
    (hO : IsOpen O) (hne : O.Nonempty) :
    ∃ (L : Set N.carrier) (u v : C((Lᶜ : Set N.carrier), Circle))
      (t : C(Circle × Circle, (Lᶜ : Set N.carrier))),
      IsCompact L ∧ L ⊆ O ∧ IsConnected Lᶜ ∧ (∀ p, u (t p) = p.1) ∧ ∀ p, v (t p) = p.2 := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨e, -, -, hsub, ht, -⟩ := Manifold.exists_openPartialHomeomorph_of_isInteriorPoint
    (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 4))) (Wall.isInteriorPoint x)
    (hO.mem_nhds hx)
  let L : (ℂ × ℂ) ≃L[ℝ] EuclideanSpace ℝ (Fin 4) := ContinuousLinearEquiv.ofFinrankEq (by
    rw [Module.finrank_prod, Complex.finrank_real_complex, finrank_euclideanSpace_fin])
  obtain ⟨K, u, v, t, hK, hKO, h⟩ := exists_torus_of_isOpenEmbedding
    ((e.symm.isOpenEmbedding ht).comp L.toHomeomorph.isOpenEmbedding)
  refine ⟨K, u, v, t, hK, hKO.trans ?_, h⟩
  rintro _ ⟨p, rfl⟩
  exact hsub (e.map_target (ht ▸ mem_univ _))

end HandleCalculus.Gompf
