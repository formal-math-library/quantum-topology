import Canon.Lemmas.BlobComplex.Interior
import Canon.Lemmas.TopManifold.Boundary

/-!
# Expanding a small ball in a manifold

Let a ball `P` be a piece of a gluing decomposition of a manifold `M`.  A small ball inside of `P`
is expanded to the whole of `P`, by a homotopy of maps of `M` to itself that starts at the identity
and fixes the boundary of `M` and the rest of the pieces.

## Main definitions

* `Published.Links.BlobSkein.shrink c`: the embedding of a normed space as the open ball of
  radius `c`.

## Main results

* `Published.Links.BlobSkein.exists_expansion`: the homotopy.
-/

open Set Topology Metric TopManifold

noncomputable section

namespace Published.Links.BlobSkein

section NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {c s : ℝ} {u v : E}

/-- The embedding of a normed space as the open ball of radius `c`. -/
def shrink (c : ℝ) (v : E) : E := (c / (1 + ‖v‖)) • v

theorem continuous_shrink : Continuous (shrink c : E → E) :=
  (continuous_const.div (by fun_prop) fun v => by positivity).smul continuous_id

theorem norm_shrink (hc : 0 ≤ c) (v : E) : ‖shrink c v‖ = c * (‖v‖ / (1 + ‖v‖)) := by
  rw [shrink, norm_smul, Real.norm_of_nonneg (by positivity)]
  ring

theorem norm_shrink_le (hc : 0 ≤ c) (v : E) : ‖shrink c v‖ ≤ c := by
  rw [norm_shrink hc]
  exact mul_le_of_le_one_right hc ((div_le_one (by positivity)).2 (by linarith [norm_nonneg v]))

theorem shrink_injective (hc : 0 < c) : Function.Injective (shrink c : E → E) := fun v w h => by
  have h1 : ‖v‖ / (1 + ‖v‖) = ‖w‖ / (1 + ‖w‖) := by
    have := congrArg norm h
    rwa [norm_shrink hc.le, norm_shrink hc.le, mul_right_inj' hc.ne'] at this
  have hv := norm_nonneg v
  have hw := norm_nonneg w
  have h2 : ‖v‖ = ‖w‖ := by
    rw [div_eq_div_iff (by positivity) (by positivity)] at h1
    linarith
  rw [shrink, shrink, h2] at h
  exact smul_right_injective E (by positivity : c / (1 + ‖w‖) ≠ 0) h

/-- At time `s` the ball is expanded by a factor that depends on the distance from the centre. -/
def expand (c s : ℝ) (u : E) : E := (max ‖u‖ (1 - s + s * (c - ‖u‖)))⁻¹ • u

omit [NormedSpace ℝ E] in
theorem max_norm_pos (hc : 0 < c) (hs : s ∈ Icc (0 : ℝ) 1) (u : E) :
    0 < max ‖u‖ (1 - s + s * (c - ‖u‖)) := by
  obtain h | h := (norm_nonneg u).eq_or_lt
  · refine lt_max_of_lt_right ?_
    rw [← h, sub_zero]
    obtain h0 | h0 := hs.1.eq_or_lt
    · simp [← h0]
    · nlinarith [hs.2, mul_pos h0 hc]
  · exact lt_max_of_lt_left h

theorem norm_expand (hc : 0 < c) (hs : s ∈ Icc (0 : ℝ) 1) (u : E) :
    ‖expand c s u‖ = ‖u‖ / max ‖u‖ (1 - s + s * (c - ‖u‖)) := by
  rw [expand, norm_smul, norm_inv, Real.norm_of_nonneg (max_norm_pos hc hs u).le, inv_mul_eq_div]

theorem norm_expand_le (hc : 0 < c) (hs : s ∈ Icc (0 : ℝ) 1) (u : E) : ‖expand c s u‖ ≤ 1 := by
  rw [norm_expand hc hs]
  exact (div_le_one (max_norm_pos hc hs u)).2 (le_max_left _ _)

theorem expand_zero (hu : ‖u‖ ≤ 1) : expand c 0 u = u := by
  simp [expand, hu]

theorem expand_of_norm_eq_one (hc : c ≤ 1) (hs : s ∈ Icc (0 : ℝ) 1) (hu : ‖u‖ = 1) :
    expand c s u = u := by
  have : 1 - s + s * (c - 1) ≤ 1 := by nlinarith [hs.1, hs.2]
  rw [expand, hu, max_eq_left this, inv_one, one_smul]

theorem expand_shrink (hc : 0 < c) (hv : ‖v‖ ≤ 1) : expand c 1 (shrink c v) = v := by
  have h0 := norm_nonneg v
  have h1 : 1 - 1 + 1 * (c - ‖shrink c v‖) = c / (1 + ‖v‖) := by
    rw [norm_shrink hc.le]
    field_simp
    ring
  have h2 : ‖shrink c v‖ ≤ c / (1 + ‖v‖) := by
    rw [norm_shrink hc.le, ← mul_div_assoc]
    gcongr
    exact mul_le_of_le_one_right hc.le hv
  rw [expand, h1, max_eq_right h2, shrink, smul_smul, inv_mul_cancel₀ (by positivity), one_smul]

/-- At the end the points outside the small ball lie on the unit sphere. -/
theorem norm_expand_one (hc : 0 < c) (hu : u ∉ shrink c '' ball (0 : E) 1) :
    ‖expand c 1 u‖ = 1 := by
  have hs : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have key : c - ‖u‖ ≤ ‖u‖ := not_lt.1 fun h => hu <| by
    have h0 := norm_nonneg u
    have h1 : 0 < c - ‖u‖ := h0.trans_lt h
    have h2 : ‖(c - ‖u‖)⁻¹ • u‖ = ‖u‖ / (c - ‖u‖) := by
      rw [norm_smul, norm_inv, Real.norm_of_nonneg h1.le, inv_mul_eq_div]
    refine ⟨(c - ‖u‖)⁻¹ • u, ?_, ?_⟩
    · rw [mem_ball_zero_iff, h2]
      exact (div_lt_one h1).2 h
    · rw [shrink, h2, smul_smul]
      convert one_smul ℝ u
      field_simp
      ring
  have h0 : 0 < ‖u‖ := by linarith
  rw [norm_expand hc hs, max_eq_left (by linarith), div_self h0.ne']

theorem continuous_expand (hc : 0 < c) :
    Continuous fun p : unitInterval × E => expand c p.1 p.2 := by
  refine Continuous.smul (Continuous.inv₀ (by fun_prop) fun p => ?_) continuous_snd
  exact (max_norm_pos hc p.1.2 p.2).ne'

end NormedSpace

variable {n : ℕ} {P R M : BlobComplex.Manifold (n + 1)} {c : ℝ}

/-- **A small ball in a piece is expanded.**  Let the ball `P` and the manifold `R` be the pieces of
a gluing decomposition of `M`.  There is a homotopy of maps of `M` to itself that starts at the
identity, fixes the boundary of `M` and ends with a map that expands a small ball in `P` to all of
`P`.  Outside of the small ball the values of the last map come from `R` and from the boundary of
`P`. -/
theorem exists_expansion (ψ : P ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
    (h : BlobComplex.GluingSequence (P.sum R) M) (hc : 0 < c) (hc1 : c ≤ 1) :
    ∃ H : C(unitInterval × M, M), (∀ m, H (0, m) = m) ∧
      (∀ t, ∀ m ∈ boundary (n + 1) M, H (t, m) = m) ∧
      (∀ q q' : P, (ψ q').1 = shrink c (ψ q).1 → H (1, h.proj (.inl q')) = h.proj (.inl q)) ∧
      ∀ m, (∃ q' : P, (ψ q').1 ∈ shrink c '' ball 0 1 ∧ h.proj (.inl q') = m) ∨
        (∃ q ∈ boundary (n + 1) P, H (1, m) = h.proj (.inl q)) ∨
          ∃ r, H (1, m) = h.proj (.inr r) := by
  have hψ (q : P) : q ∈ boundary (n + 1) P ↔ ‖(ψ q).1‖ = 1 := by
    rw [← mem_boundary_iff_of_isOpenEmbedding (n := n + 1) ψ.isOpenEmbedding q, boundary_closedBall]
    simp
  -- the homotopy on the pieces
  let e (p : unitInterval × P) : P :=
    ψ.symm ⟨expand c p.1 (ψ p.2).1, mem_closedBall_zero_iff.2 (norm_expand_le hc p.1.2 _)⟩
  have he : Continuous e := ψ.symm.continuous.comp (((continuous_expand hc).comp
    (continuous_fst.prodMk (continuous_subtype_val.comp
      (ψ.continuous.comp continuous_snd)))).subtype_mk _)
  have he1 {t q} (hq : q ∈ boundary (n + 1) P) : e (t, q) = q :=
    ψ.symm_apply_eq.2 (Subtype.ext (expand_of_norm_eq_one hc1 t.2 ((hψ q).1 hq)))
  let G : C(unitInterval × P.sum R, M) :=
    ⟨fun p => h.proj (Sum.elim (fun q => .inl (e (p.1, q))) .inr p.2), by
      refine h.proj.continuous.comp ((Homeomorph.prodSumDistrib (X := unitInterval) (Y := P)
        (Z := R)).symm.isQuotientMap.continuous_iff.2 (continuous_sum_dom.2 ⟨?_, ?_⟩))
      · exact continuous_inl.comp he
      · exact continuous_inr.comp continuous_snd⟩
  have hG1 {t x} (hx : x ∈ boundary (n + 1) (P.sum R)) : G (t, x) = h.proj x := by
    rcases x with q | r
    · exact congrArg (fun q => h.proj (.inl q))
        (he1 ((BlobComplex.Manifold.inl_mem_boundarySet q).1 hx))
    · rfl
  let π : C(unitInterval × P.sum R, unitInterval × M) := ⟨Prod.map id h.proj, by fun_prop⟩
  have hπ : IsQuotientMap π := π.continuous.isClosedMap.isQuotientMap π.continuous
    (Function.surjective_id.prodMap h.proj_surjective)
  have hG : Function.FactorsThrough G π := by
    rintro ⟨t, x⟩ ⟨t', y⟩ hxy
    obtain ⟨ht, hxy⟩ := Prod.ext_iff.1 hxy
    obtain rfl : t = t' := ht
    have hxy : h.proj x = h.proj y := hxy
    by_cases hx : x ∈ boundary (n + 1) (P.sum R)
    · by_cases hy : y ∈ boundary (n + 1) (P.sum R)
      · exact (hG1 hx).trans (hxy.trans (hG1 hy).symm)
      · rw [h.eq_of_proj_eq hy hxy.symm]
    · rw [h.eq_of_proj_eq hx hxy]
  let H := hπ.lift G hG
  have hH (t x) : H (t, h.proj x) = G (t, x) := ContinuousMap.congr_fun (hπ.lift_comp G hG) (t, x)
  refine ⟨H, fun m => ?_, fun t m hm => ?_, fun q q' hq => ?_, fun m => ?_⟩
  · obtain ⟨x, rfl⟩ := h.proj_surjective m
    rw [hH]
    rcases x with q | r
    · exact congrArg (fun q => h.proj (.inl q)) (ψ.symm_apply_eq.2 (Subtype.ext
        (expand_zero (mem_closedBall_zero_iff.1 (ψ q).2))))
    · rfl
  · obtain ⟨x, rfl⟩ := h.proj_surjective m
    rw [hH]
    exact hG1 (not_not.1 fun hx => h.proj_notMem_boundary hx hm)
  · refine (hH _ _).trans (congrArg (fun q => h.proj (.inl q))
      (ψ.symm_apply_eq.2 (Subtype.ext ?_)))
    show expand c 1 (ψ q').1 = _
    rw [hq, expand_shrink hc (mem_closedBall_zero_iff.1 (ψ q).2)]
  · obtain ⟨x, rfl⟩ := h.proj_surjective m
    rcases x with q | r
    · by_cases hq : (ψ q).1 ∈ shrink c '' ball 0 1
      · exact .inl ⟨q, hq, rfl⟩
      · refine .inr (.inl ⟨e (1, q), (hψ _).2 ?_, hH _ _⟩)
        rw [ψ.apply_symm_apply]
        exact norm_expand_one hc hq
    · exact .inr (.inr ⟨r, hH _ _⟩)

end Published.Links.BlobSkein

end
