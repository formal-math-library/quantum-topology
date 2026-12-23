/-
Normal arcs in a face of a tetrahedron as paths in the tetrahedron.
-/
import Canon.Published2.NormalArc

/-!
# Normal arcs in a face as paths

A face of the tetrahedron is a copy of the standard triangle.  A normal arc in it is the image of an
embedded path between inner points of two edges of the face.
-/

namespace Published3

open Published2.NormalArc

/-- The coordinates of a point of the face opposite `a` at the corners of this face. -/
theorem map_succAbove_apply (a : Fin 4) (x : stdSimplex ℝ (Fin 3)) (k : Fin 3) :
    stdSimplex.map a.succAbove x (a.succAbove k) = x k := by
  rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply,
    Finset.sum_eq_single_of_mem k (by simp) fun c hc hne =>
      (hne (Fin.succAbove_right_injective (Finset.mem_filter.1 hc).2)).elim]

/-- The coordinate of a point of the face opposite `a` at `a`. -/
theorem map_succAbove_self (a : Fin 4) (x : stdSimplex ℝ (Fin 3)) :
    stdSimplex.map a.succAbove x a = 0 := by
  rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
  exact Finset.sum_eq_zero fun c hc => absurd (Finset.mem_filter.1 hc).2 (Fin.succAbove_ne a c)

/-- The points of the tetrahedron with coordinate zero at `a` form the face opposite `a`. -/
theorem exists_map_succAbove {a : Fin 4} {x : stdSimplex ℝ (Fin 4)} (hx : x a = 0) :
    ∃ y : stdSimplex ℝ (Fin 3), (∀ k, y k = x (a.succAbove k)) ∧
      stdSimplex.map a.succAbove y = x := by
  have hsum : ∑ k, x (a.succAbove k) = 1 := by
    have h := stdSimplex.sum_eq_one x
    rwa [Fin.sum_univ_succAbove _ a, hx, zero_add] at h
  refine ⟨⟨fun k => x (a.succAbove k), fun k => x.2.1 _, hsum⟩, fun k => rfl,
    DFunLike.ext _ _ fun i => ?_⟩
  rcases Fin.eq_self_or_eq_succAbove a i with rfl | ⟨k, rfl⟩
  exacts [(map_succAbove_self _ _).trans hx.symm, map_succAbove_apply _ _ _]

/-- A point of the unit interval is an end or lies between the ends. -/
theorem eq_zero_or_eq_one_or_mem_Ioo (t : unitInterval) : t = 0 ∨ t = 1 ∨ t ∈ Set.Ioo 0 1 := by
  rcases unitInterval.nonneg'.eq_or_lt with h | h
  · exact .inl h.symm
  · exact .inr (unitInterval.le_one'.eq_or_lt.imp_right fun h' => ⟨h, h'⟩)

/-- A set is a normal arc in the face opposite `a` and has no point on the edge opposite `b` if and
only if it is the image of an embedded path in this face between inner points of its two edges
at `b`. -/
theorem exists_isNormalArc_iff {a b : Fin 4} {E : Set (stdSimplex ℝ (Fin 4))} :
    ((∃ A, IsNormalArc A ∧ stdSimplex.map a.succAbove '' A = E) ∧ ∀ x ∈ E, x b ≠ 0) ↔
      ∃ c d : Fin 4, [a, b, c, d].Nodup ∧
        ∃ γ : C(unitInterval, stdSimplex ℝ (Fin 4)), Function.Injective γ ∧ Set.range γ = E ∧
          (∀ i, γ 0 i = 0 ↔ i = a ∨ i = d) ∧ (∀ i, γ 1 i = 0 ↔ i = a ∨ i = c) ∧
          ∀ t ∈ Set.Ioo 0 1, ∀ i, γ t i = 0 ↔ i = a := by
  have hzero (x : stdSimplex ℝ (Fin 3)) (i : Fin 4) : stdSimplex.map a.succAbove x i = 0 ↔
      i = a ∨ ∃ k, i = a.succAbove k ∧ x k = 0 := by
    rcases Fin.eq_self_or_eq_succAbove a i with rfl | ⟨k, rfl⟩
    · exact iff_of_true (map_succAbove_self _ _) (.inl rfl)
    · simp only [map_succAbove_apply, Fin.succAbove_ne, Fin.succAbove_right_inj, false_or]
      exact ⟨fun h => ⟨k, rfl, h⟩, fun ⟨_, h, h'⟩ => h ▸ h'⟩
  constructor
  · rintro ⟨⟨_, ⟨γ, hγ, rfl, hb, i, j, hij, hi, hj⟩, rfl⟩, hE⟩
    have h0 (k) : stdSimplex.map a.succAbove (γ 0) k = 0 ↔ k = a ∨ k = a.succAbove i := by
      simp only [hzero, hi, exists_eq_right]
    have h1 (k) : stdSimplex.map a.succAbove (γ 1) k = 0 ↔ k = a ∨ k = a.succAbove j := by
      simp only [hzero, hj, exists_eq_right]
    have hb0 := (h0 b).not.1 (hE _ ⟨_, ⟨0, rfl⟩, rfl⟩)
    have hb1 := (h1 b).not.1 (hE _ ⟨_, ⟨1, rfl⟩, rfl⟩)
    refine ⟨a.succAbove j, a.succAbove i, ?_, ⟨fun t => stdSimplex.map a.succAbove (γ t),
      (stdSimplex.continuous_map _).comp hγ.continuous⟩, fun s t e => hγ.injective ?_,
      Set.range_comp (stdSimplex.map a.succAbove) γ, h0, h1, fun t ht k => ?_⟩
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨⟨fun e => hb0 (.inl e.symm), (Fin.succAbove_ne _ _).symm, (Fin.succAbove_ne _ _).symm⟩,
        ⟨fun e => hb1 (.inr e), fun e => hb0 (.inr e)⟩,
        fun e => hij (Fin.succAbove_right_injective e).symm, not_false, List.nodup_nil⟩
    · refine DFunLike.ext _ _ fun k => ?_
      rw [← map_succAbove_apply a, ← map_succAbove_apply a]
      exact DFunLike.congr_fun e _
    · refine (hzero _ _).trans (or_iff_left ?_)
      rintro ⟨k, -, hk⟩
      exact ((hb t).1 ⟨k, hk⟩).elim ht.1.ne' ht.2.ne
  · rintro ⟨c, d, h, γ, hγ, rfl, h0, h1, ht⟩
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at h
    have ha (t) : γ t a = 0 := by
      rcases eq_zero_or_eq_one_or_mem_Ioo t with rfl | rfl | h'
      exacts [(h0 a).2 (.inl rfl), (h1 a).2 (.inl rfl), (ht t h' a).2 rfl]
    choose δ hδ hδγ using fun t => exists_map_succAbove (ha t)
    obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq (Ne.symm h.1.2.2)
    obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq (Ne.symm h.1.2.1)
    have hδc : Continuous δ := by
      refine continuous_induced_rng.2 (continuous_pi fun k => ?_)
      exact (((continuous_apply (a.succAbove k)).comp continuous_subtype_val).comp
        γ.continuous).congr fun t => (hδ t k).symm
    have hδi : Function.Injective δ := fun s t e => hγ ((hδγ s).symm.trans (e ▸ hδγ t))
    have h0' (k) : δ 0 k = 0 ↔ k = i := by
      rw [hδ, h0, ← hi, Fin.succAbove_right_inj]
      exact or_iff_right (Fin.succAbove_ne _ _)
    have h1' (k) : δ 1 k = 0 ↔ k = j := by
      rw [hδ, h1, ← hj, Fin.succAbove_right_inj]
      exact or_iff_right (Fin.succAbove_ne _ _)
    refine ⟨⟨_, ⟨δ, (hδc.isClosedEmbedding hδi).isEmbedding, rfl, fun t => ?_, i, j, ?_, h0', h1'⟩,
      ?_⟩, ?_⟩
    · rcases eq_zero_or_eq_one_or_mem_Ioo t with rfl | rfl | h'
      · exact iff_of_true ⟨i, (h0' i).2 rfl⟩ (.inl rfl)
      · exact iff_of_true ⟨j, (h1' j).2 rfl⟩ (.inr rfl)
      · refine iff_of_false (fun ⟨k, hk⟩ => ?_) fun e => e.elim h'.1.ne' h'.2.ne
        exact Fin.succAbove_ne _ _ ((ht t h' _).1 ((hδ t k).symm.trans hk))
    · rintro rfl
      exact h.2.2.1 (hj.symm.trans hi)
    · rw [← Set.range_comp]
      exact congrArg Set.range (funext hδγ)
    · rintro _ ⟨t, rfl⟩ hb
      rcases eq_zero_or_eq_one_or_mem_Ioo t with rfl | rfl | h'
      exacts [((h0 b).1 hb).elim (Ne.symm h.1.1) h.2.1.2,
        ((h1 b).1 hb).elim (Ne.symm h.1.1) h.2.1.1, Ne.symm h.1.1 ((ht t h' b).1 hb)]

end Published3
