/-
The local groups of a three-orbifold with vertices.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.NearlyDouble
import Canon.Lemmas.FurtherProofs.Orbifold.VertexPairs.Axes
import Canon.Lemmas.FurtherProofs.Orbifold.Zeros.NearStratum

/-!
# The local group of a vertex

In a chart of an orbifold in which the moves are linear, these are a group of rotations.  In a
three-orbifold with isolated vertices, where the local groups have order four, the group of a vertex
consists of the even sign changes in an orthonormal basis.

## Main results

* `FurtherProofs.Orbifold.IsLinearChart.exists_group`: the group of the moves.
* `FurtherProofs.Orbifold.IsLinearChart.card_dvd`: its order.
* `FurtherProofs.Orbifold.IsLinearChart.eq_zero_of_isNearlyDouble`: vertices are isolated.
* `FurtherProofs.Orbifold.IsLinearChart.exists_signs`: the group of a vertex.
-/

open scoped Manifold Topology
open Filter Metric Set

namespace FurtherProofs.Orbifold.IsLinearChart

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*}
  [TopologicalSpace X] [OrbifoldSpace I X] {n : ℕ} {T : MetricFrame I X n} {k : T.cover.Index}
  {p : EuclideanSpace ℝ (Fin n) → T.cover.piece k} {r : T.cover.piece k → EuclideanSpace ℝ (Fin n)}
  {R θ : ℝ} {s : Finset (Move I X)}
  {L : Move I X → EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)}

/-- The points over one point of the orbifold differ by moves. -/
theorem proj_eq_iff (h : IsLinearChart T k p r R θ s L) {a b : EuclideanSpace ℝ (Fin n)}
    (ha : a ∈ ball 0 R) (hb : b ∈ ball 0 R) :
    proj (p b : Cover I X) = proj (p a : Cover I X) ↔ ∃ m ∈ s, L m a = b := by
  constructor
  · intro e
    obtain ⟨m, hm, h1 : move m (p a) = p b⟩ := h.isUniformized.surjOn ⟨a, ha, rfl⟩ ⟨⟨b, hb, rfl⟩, e⟩
    exact ⟨m, hm, h.eq_of_val_eq (by simpa using ha) hb ((h.apply_isometry hm ha).trans h1)⟩
  · rintro ⟨m, hm, rfl⟩
    rw [h.apply_isometry hm ha, proj_move m (h.isUniformized.subset_source hm ⟨a, ha, rfl⟩)]

/-- **The local group**: the isometries which give the moves are a group, with as many elements as
there are moves. -/
theorem exists_group [I.Boundaryless] (h : IsLinearChart T k p r R θ s L) :
    ∃ G : Subgroup (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)),
      (∀ g, g ∈ G ↔ ∃ m ∈ s, L m = g) ∧ Nat.card G = s.card := by
  have hb {a : EuclideanSpace ℝ (Fin n)} (ha : a ∈ ball 0 R)
      (g : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) : g a ∈ ball 0 R := by
    simpa using ha
  have hL {m} (hm : m ∈ s) {a} (ha : a ∈ ball 0 R) :
      proj (p (L m a) : Cover I X) = proj (p a : Cover I X) :=
    (h.proj_eq_iff ha (hb ha _)).2 ⟨m, hm, rfl⟩
  refine ⟨{ carrier := {g | ∃ m ∈ s, L m = g}, mul_mem' := ?_, one_mem' := ?_, inv_mem' := ?_ },
    fun g => Iff.rfl, ?_⟩
  · rintro _ _ ⟨m, hm, rfl⟩ ⟨m', hm', rfl⟩
    exact h.exists_isometry_eq fun z hz => (hL hm (hb hz _)).trans (hL hm' hz)
  · exact h.exists_isometry_eq fun z hz => rfl
  · rintro _ ⟨m, hm, rfl⟩
    refine h.exists_isometry_eq fun z hz => (hL hm (hb hz _)).symm.trans ?_
    congr 3
    exact (L m).apply_symm_apply z
  · have hinj : InjOn L s := by
      obtain ⟨z, hz, hz'⟩ := closure_nonempty_iff.1 ⟨_, h.subset_closure (mem_ball_self h.pos)⟩
      intro m hm m' hm' e
      refine h.isUniformized.injOn ⟨z, hz, rfl⟩ hz' hm hm' ?_
      show move m (p z) = move m' (p z)
      rw [← h.apply_isometry hm hz, ← h.apply_isometry hm' hz, e]
    rw [← ncard_coe_finset, ← hinj.ncard_image]
    rfl

/-- **The order of the local group** at a point which all moves keep is their number. -/
theorem card_dvd [I.Boundaryless] (h : IsLinearChart T k p r R θ s L)
    {a : EuclideanSpace ℝ (Fin n)} (ha : a ∈ ball 0 R) (hL : ∀ m ∈ s, L m a = a) {q : ℕ}
    (hq : HasOrderAt I q (p a : Cover I X)) : s.card ∣ q := by
  have hW := h.isUniformized
  obtain ⟨V, hV, hVW, h1⟩ := hq _ (hW.isOpen.mem_nhds ⟨a, ha, rfl⟩)
  have h2 : ∀ᶠ u in 𝓝 (p a : Cover I X), ∀ m ∈ s, move m u ∈ V :=
    (Finset.eventually_all s).2 fun m hm => by
      have h3 := (move m).continuousAt (hW.subset_source hm ⟨a, ha, rfl⟩)
      rw [ContinuousAt, ← h.apply_isometry hm ha, hL m hm] at h3
      exact h3 hV
  obtain ⟨u, hu, hr⟩ := dense_regular.inter_nhds_nonempty (inter_mem h2 hV)
  have h3 := h1 u hr.2 hu
  rwa [subset_antisymm (inter_subset_inter_left _ hVW) fun z hz => ⟨?_, hz.2⟩, ncard,
    hW.encard_eq (hVW hr.2) hu, ENat.toNat_natCast] at h3
  obtain ⟨m, hm, rfl⟩ := hW.surjOn (hVW hr.2) hz
  exact hr.1 m hm

/-- If there are at most two moves, the local groups in the chart have order at most two. -/
theorem isDoubleAt (h : IsLinearChart T k p r R θ s L) (hs : s.card ≤ 2)
    {a : EuclideanSpace ℝ (Fin n)} (ha : a ∈ ball 0 R) : IsDoubleAt I (p a : Cover I X) := by
  refine ⟨_, h.isUniformized.isOpen.mem_nhds ⟨a, ha, rfl⟩, fun u hu => ?_⟩
  refine (encard_le_encard (h.isUniformized.surjOn hu)).trans ((encard_image_le _ _).trans ?_)
  rw [encard_coe_eq_coe_finsetCard]
  exact_mod_cast hs

/-- If there are at most two moves, only one of them is not the identity. -/
theorem eq_one_or_eq [I.Boundaryless] (h : IsLinearChart T k p r R θ s L) (hs : s.card ≤ 2)
    {m m' : Move I X} (hm : m ∈ s) (hm1 : L m ≠ 1) (hm' : m' ∈ s) : L m' = 1 ∨ L m' = L m := by
  obtain ⟨e, he, he1⟩ := h.exists_isometry_eq (a := 1) fun z hz => rfl
  by_contra! h1
  refine hs.not_gt (Finset.two_lt_card.2 ⟨e, he, m, hm, m', hm', ?_, ?_, ?_⟩)
  · rintro rfl
    exact hm1 he1
  · rintro rfl
    exact h1.1 he1
  · rintro rfl
    exact h1.2 rfl

variable [I.Boundaryless] [IsNearlyDouble I X]

/-- There are one, two or four moves at the centre of the chart. -/
theorem card_eq_four (h : IsLinearChart T k p r R θ s L) (hp : ¬IsDoubleAt I (p 0 : Cover I X)) :
    s.card = 4 := by
  have h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ ball 0 R := mem_ball_self h.pos
  have h1 := h.card_dvd h0 (fun m _ => map_zero _) (IsNearlyDouble.hasOrder _)
  have h2 : 2 < s.card := by
    by_contra h2
    exact hp (h.isDoubleAt (not_lt.1 h2) h0)
  have h3 := Nat.le_of_dvd (by norm_num) h1
  interval_cases s.card <;> omega

/-- **Vertices are isolated**: if there are more than two moves, they keep only the centre. -/
theorem eq_zero_of_isNearlyDouble (h : IsLinearChart T k p r R θ s L) (hs : 2 < s.card)
    {v : EuclideanSpace ℝ (Fin n)} (hv : ∀ m ∈ s, L m v = v) : v = 0 := by
  by_contra hv0
  obtain ⟨P, hP, hPd⟩ := IsNearlyDouble.exists_finite (I := I) (X := X)
  have hb {t : ℝ} (ht : t ∈ Ioo 0 (R / ‖v‖)) : t • v ∈ ball 0 R := by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg ht.1.le]
    exact (lt_div_iff₀ (norm_pos_iff.2 hv0)).1 ht.2
  refine infinite_of_injOn_mapsTo (f := fun t : ℝ => proj (p (t • v) : Cover I X))
    (s := Ioo 0 (R / ‖v‖)) (t := P) (fun t ht t' ht' e => ?_) (fun t ht => ?_)
    (Ioo_infinite (div_pos h.pos (norm_pos_iff.2 hv0))) hP
  · obtain ⟨m, hm, h1⟩ := (h.proj_eq_iff (hb ht') (hb ht)).1 e
    rw [map_smul, hv m hm] at h1
    exact (smul_left_injective ℝ hv0 h1).symm
  · by_contra h1
    have h2 := h.card_dvd (hb ht) (fun m hm => by rw [map_smul, hv m hm])
      (hasOrderAt_two_iff.2 (hPd _ h1))
    exact hs.not_ge (Nat.le_of_dvd two_pos h2)

/-- **The local group of a vertex** of a three-orbifold consists of the even sign changes in an
orthonormal basis. -/
theorem exists_signs {T : MetricFrame I X 3} {k : T.cover.Index}
    {p : EuclideanSpace ℝ (Fin 3) → T.cover.piece k}
    {r : T.cover.piece k → EuclideanSpace ℝ (Fin 3)} {R θ : ℝ} {s : Finset (Move I X)}
    {L : Move I X → EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)}
    (h : IsLinearChart T k p r R θ s L) (hp : ¬IsDoubleAt I (p 0 : Cover I X)) :
    ∃ b : OrthonormalBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)),
      (∀ m ∈ s, ∃ ε : Fin 3 → ℤˣ, ∏ i, ε i = 1 ∧ ∀ i, L m (b i) = ((ε i : ℤ) : ℝ) • b i) ∧
      ∀ ε : Fin 3 → ℤˣ, ∏ i, ε i = 1 → ∃ m ∈ s, ∀ i, L m (b i) = ((ε i : ℤ) : ℝ) • b i := by
  obtain ⟨G, hG, hGs⟩ := h.exists_group
  have hs := h.card_eq_four hp
  obtain ⟨b, hb, hb'⟩ := exists_signs_of_card_eq_four (by simp) (hGs.trans hs) (fun g hg => by
    obtain ⟨m, hm, rfl⟩ := (hG g).1 hg
    exact h.det_isometry hm) fun v hv =>
      h.eq_zero_of_isNearlyDouble (by omega) fun m hm => hv _ ((hG _).2 ⟨m, hm, rfl⟩)
  refine ⟨b, fun m hm => hb _ ((hG _).2 ⟨m, hm, rfl⟩), fun ε hε => ?_⟩
  obtain ⟨g, hg, h1⟩ := hb' ε hε
  obtain ⟨m, hm, rfl⟩ := (hG g).1 hg
  exact ⟨m, hm, h1⟩

end FurtherProofs.Orbifold.IsLinearChart
