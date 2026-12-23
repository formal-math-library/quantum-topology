/-
The monomials in a Cuntz family.
-/
import Canon.Published2.CuntzAlgebra.Gauge

/-!
# Monomials in a Cuntz family

The monomials `v μ * star (v ν)` in a Cuntz family `v` span a left ideal of the `*`-algebra that the
family generates, so those in the generators of the Cuntz algebra span a dense subspace. The closure
of the span of the monomials of degree `k` is the spectral subspace of degree `k`: the averages
`(x + exp (-i t k) γ_t x) / 2` fix the spectral subspace, do not increase the norm, and for a
suitable time `t` kill a given monomial of another degree.
-/

noncomputable section

namespace Published2

section Monomials

variable {R ι A G : Type*} [Semiring R] [Semiring A] [Module R A] [StarRing A] [AddCommGroup G]
  {v : ι → A} {w : ι → G} {k : G}

theorem monomial_mem (μ ν : List ι) :
    (μ.map v).prod * star (ν.map v).prod ∈
      monomialSpan R v w ((μ.map w).sum - (ν.map w).sum) :=
  Submodule.subset_span ⟨μ, ν, rfl, rfl⟩

theorem mul_mem_monomialSpan [SMulCommClass R A A] (i : ι) {x : A} (hx : x ∈ monomialSpan R v w k) :
    v i * x ∈ monomialSpan R v w (w i + k) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨μ, ν, rfl, rfl⟩ := hx
    refine Submodule.subset_span ⟨i :: μ, ν, ?_, ?_⟩
    · rw [List.map_cons, List.sum_cons, add_sub_assoc]
    · rw [List.map_cons, List.prod_cons, mul_assoc]
  | zero => rw [mul_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
  | smul c x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ c hx

theorem star_mul_mem_monomialSpan [Fintype ι] [SMulCommClass R A A] (hv : IsCuntzFamily v) (i : ι)
    {x : A} (hx : x ∈ monomialSpan R v w k) : star (v i) * x ∈ monomialSpan R v w (k - w i) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨μ, ν, rfl, rfl⟩ := hx
    rcases μ with _ | ⟨j, μ⟩
    · refine Submodule.subset_span ⟨[], ν ++ [i], ?_, ?_⟩
      · simp only [List.map_nil, List.sum_nil, List.map_append, List.map_cons, List.sum_append,
          List.sum_cons]
        abel
      · simp
    · rw [show ((j :: μ).map v).prod = v j * (μ.map v).prod from List.prod_cons, mul_assoc,
        ← mul_assoc]
      rcases eq_or_ne i j with rfl | hij
      · rw [hv.star_mul_self, one_mul]
        refine Submodule.subset_span ⟨μ, ν, ?_, rfl⟩
        rw [List.map_cons, List.sum_cons]
        abel
      · rw [hv.star_mul_of_ne hij, zero_mul]
        exact zero_mem _
  | zero => rw [mul_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
  | smul c x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ c hx

/-- For a Cuntz family the degrees of monomials add up. -/
theorem mul_mem_monomialSpan_add [Fintype ι] [SMulCommClass R A A] [IsScalarTower R A A]
    (hv : IsCuntzFamily v) {l : G} {x y : A} (hx : x ∈ monomialSpan R v w k)
    (hy : y ∈ monomialSpan R v w l) : x * y ∈ monomialSpan R v w (k + l) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨μ, ν, rfl, rfl⟩ := hx
    have h1 (ν : List ι) (l : G) (y : A) (hy : y ∈ monomialSpan R v w l) :
        star (ν.map v).prod * y ∈ monomialSpan R v w (l - (ν.map w).sum) := by
      induction ν generalizing l y with
      | nil => simpa using hy
      | cons i ν ih =>
        have := ih _ _ (star_mul_mem_monomialSpan hv i hy)
        simpa [mul_assoc, sub_sub] using this
    have h2 (μ : List ι) (l : G) (y : A) (hy : y ∈ monomialSpan R v w l) :
        (μ.map v).prod * y ∈ monomialSpan R v w ((μ.map w).sum + l) := by
      induction μ with
      | nil => simpa using hy
      | cons i μ ih => simpa [mul_assoc, add_assoc] using mul_mem_monomialSpan i ih
    rw [mul_assoc, sub_add_eq_add_sub, add_sub_assoc]
    exact h2 _ _ _ (h1 _ _ _ hy)
  | zero => rw [zero_mul]; exact zero_mem _
  | add x y _ _ hx hy => rw [add_mul]; exact add_mem hx hy
  | smul c x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hx

end Monomials

namespace CuntzAlgebra

universe u

variable {ι : Type u} [Fintype ι]

/-- The monomials in the generators span a dense subspace of the Cuntz algebra. -/
theorem dense_monomialSpan :
    Dense (monomialSpan ℂ (gen : ι → CuntzAlgebra ι) (0 : ι → ℤ) 0 : Set (CuntzAlgebra ι)) := by
  let m : FreeStarAlgebra ι →⋆ₐ[ℂ] CuntzAlgebra ι :=
    UniversalCStarAlgebra.mk (isBoundedRelations ι)
  suffices h : ∀ a, m a ∈ monomialSpan ℂ (gen : ι → CuntzAlgebra ι) (0 : ι → ℤ) 0 from
    (UniversalCStarAlgebra.denseRange_mk (isBoundedRelations ι)).mono (Set.range_subset_iff.2 h)
  intro a
  induction a using FreeStarAlgebra.induction with
  | word p =>
    induction p using FreeMonoid.inductionOn' with
    | one => exact Submodule.subset_span ⟨[], [], by simp, by simp⟩
    | of_mul g p hp =>
      obtain ⟨i, b⟩ := g
      rw [map_mul, map_mul]
      fin_cases b
      · simpa using! mul_mem_monomialSpan i hp
      · have h := star_mul_mem_monomialSpan isCuntzFamily_gen i hp
        have h1 : star (gen i) = m (FreeStarAlgebra.word (.of (i, 1))) := by
          rw [← FreeStarAlgebra.star_gen, map_star]
          rfl
        rw [h1] at h
        simpa using! h
  | add a b ha hb => rw [map_add]; exact add_mem ha hb
  | smul c a ha => rw [map_smul]; exact Submodule.smul_mem _ c ha

theorem gaugeAction_gen (w : ι → ℝ) (t : ℝ) (i : ι) :
    gaugeAction w t (gen i) = (Circle.exp (t * w i) : ℂ) • (gen i : CuntzAlgebra ι) :=
  lift_gen _ i

theorem gaugeAction_add (w : ι → ℝ) (s t : ℝ) : gaugeAction w (s + t) = (gaugeAction w s).comp (gaugeAction w t) :=
  hom_ext fun i => by
    rw [StarAlgHom.comp_apply, gaugeAction_gen, gaugeAction_gen, map_smul, gaugeAction_gen, smul_smul, add_mul,
      Circle.exp_add, Circle.coe_mul, mul_comm]

theorem gaugeAction_zero (w : ι → ℝ) : gaugeAction w 0 = StarAlgHom.id ℂ (CuntzAlgebra ι) :=
  hom_ext fun i => by
    rw [gaugeAction_gen, zero_mul, Circle.exp_zero, Circle.coe_one, one_smul]
    rfl

theorem norm_gaugeAction_le (w : ι → ℝ) (t : ℝ) (x : CuntzAlgebra ι) : ‖gaugeAction w t x‖ ≤ ‖x‖ :=
  NonUnitalStarAlgHom.norm_apply_le (gaugeAction w t) x

theorem continuous_gaugeAction (w : ι → ℝ) (t : ℝ) : Continuous (gaugeAction w t) :=
  AddMonoidHomClass.continuous_of_bound (gaugeAction w t) 1 fun x =>
    (norm_gaugeAction_le w t x).trans (one_mul _).ge

/-- The product of two homogeneous elements is homogeneous. -/
theorem mul_mem_spectralSubspace {w : ι → ℝ} {k l : ℝ} {x y : CuntzAlgebra ι}
    (hx : x ∈ spectralSubspace w k) (hy : y ∈ spectralSubspace w l) :
    x * y ∈ spectralSubspace w (k + l) := fun t => by
  rw [map_mul, hx t, hy t, smul_mul_smul_comm, mul_add, Circle.exp_add, Circle.coe_mul]

/-- The adjoint of a homogeneous element is homogeneous. -/
theorem star_mem_spectralSubspace {w : ι → ℝ} {k : ℝ} {x : CuntzAlgebra ι}
    (hx : x ∈ spectralSubspace w k) : star x ∈ spectralSubspace w (-k) := fun t => by
  rw [map_star, hx t, star_smul, mul_neg, Circle.exp_neg, Circle.coe_inv_eq_conj, Complex.star_def]

theorem gen_mem_spectralSubspace (w : ι → ℝ) (i : ι) : gen i ∈ spectralSubspace w (w i) :=
  fun t => gaugeAction_gen w t i

theorem prod_mem_spectralSubspace (w : ι → ℝ) :
    ∀ μ : List ι, (μ.map gen).prod ∈ spectralSubspace w (μ.map w).sum
  | [] => fun t => by simp
  | i :: μ => by
    simpa using mul_mem_spectralSubspace (gen_mem_spectralSubspace w i)
      (prod_mem_spectralSubspace w μ)

/-- The monomials of degree `k` lie in the spectral subspace of degree `k`. -/
theorem monomialSpan_le_spectralSubspace (w : ι → ℝ) (k : ℝ) :
    monomialSpan ℂ gen w k ≤ spectralSubspace w k := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨μ, ν, rfl, rfl⟩
  rw [sub_eq_add_neg]
  exact mul_mem_spectralSubspace (prod_mem_spectralSubspace w μ)
    (star_mem_spectralSubspace (prod_mem_spectralSubspace w ν))

/-- The gauge action is continuous in the time. -/
theorem continuous_gaugeAction_apply (w : ι → ℝ) (x : CuntzAlgebra ι) :
    Continuous fun t => gaugeAction w t x := by
  have h : IsClosed {x : CuntzAlgebra ι | Continuous fun t => gaugeAction w t x} := by
    refine isClosed_of_closure_subset fun x hx => ?_
    refine continuous_of_uniform_approx_of_continuous fun U hU => ?_
    obtain ⟨ε, hε, hU⟩ := Metric.mem_uniformity_dist.1 hU
    obtain ⟨y, hy, hxy⟩ := Metric.mem_closure_iff.1 hx ε hε
    refine ⟨fun t => gaugeAction w t y, hy, fun t => hU ?_⟩
    rw [dist_eq_norm, ← map_sub]
    exact (norm_gaugeAction_le w t _).trans_lt (by rwa [← dist_eq_norm])
  refine h.closure_subset_iff.2 (fun y hy => ?_) (dense_monomialSpan x)
  change Continuous fun t => gaugeAction w t y
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨μ, ν, -, rfl⟩ := hy
    have h1 := monomialSpan_le_spectralSubspace w _ (monomial_mem (R := ℂ) (w := w) μ ν)
    refine Continuous.congr ?_ fun t => (h1 t).symm
    have : Continuous fun t : ℝ => (Circle.exp (t * ((μ.map w).sum - (ν.map w).sum)) : ℂ) := by
      simp only [Circle.coe_exp]
      fun_prop
    exact this.smul continuous_const
  | zero => simpa using continuous_const
  | add y z _ _ hy hz => simp only [map_add]; exact hy.add hz
  | smul c y _ hy => simp only [map_smul]; exact hy.const_smul c

/-- The average of the identity and the gauge automorphism at the time `t` turned back by `t k`. -/
def average (w : ι → ℝ) (k t : ℝ) : Module.End ℂ (CuntzAlgebra ι) :=
  (2⁻¹ : ℂ) • (1 + (Circle.exp (-(t * k)) : ℂ) • (gaugeAction w t).toAlgHom.toLinearMap)

theorem average_apply (w : ι → ℝ) (k t : ℝ) (x : CuntzAlgebra ι) :
    average w k t x = (2⁻¹ : ℂ) • (x + (Circle.exp (-(t * k)) : ℂ) • gaugeAction w t x) :=
  rfl

theorem average_apply_of_mem {w : ι → ℝ} {d : ℝ} (k t : ℝ) {x : CuntzAlgebra ι}
    (hx : x ∈ spectralSubspace w d) :
    average w k t x = (2⁻¹ * (1 + Circle.exp (t * (d - k))) : ℂ) • x := by
  rw [average_apply, hx t, smul_smul, ← Circle.coe_mul, ← Circle.exp_add, mul_smul, add_smul,
    one_smul, mul_sub, neg_add_eq_sub]

theorem average_apply_self {w : ι → ℝ} {k : ℝ} (t : ℝ) {x : CuntzAlgebra ι}
    (hx : x ∈ spectralSubspace w k) : average w k t x = x := by
  rw [average_apply_of_mem k t hx, sub_self, mul_zero, Circle.exp_zero, Circle.coe_one]
  norm_num

theorem norm_average_le (w : ι → ℝ) (k t : ℝ) (x : CuntzAlgebra ι) : ‖average w k t x‖ ≤ ‖x‖ := by
  rw [average_apply, norm_smul]
  have h1 := norm_gaugeAction_le w t x
  have h2 := norm_add_le x ((Circle.exp (-(t * k)) : ℂ) • gaugeAction w t x)
  rw [norm_smul, Circle.norm_coe, one_mul] at h2
  rw [norm_inv, RCLike.norm_ofNat]
  linarith

theorem commute_average (w : ι → ℝ) (k s t : ℝ) : Commute (average w k s) (average w k t) := by
  have h : Commute (gaugeAction w s).toAlgHom.toLinearMap (gaugeAction w t).toAlgHom.toLinearMap :=
    LinearMap.ext fun x => by
      change gaugeAction w s (gaugeAction w t x) = gaugeAction w t (gaugeAction w s x)
      rw [← StarAlgHom.comp_apply, ← StarAlgHom.comp_apply, ← gaugeAction_add, ← gaugeAction_add, add_comm]
  exact (((Commute.one_left _).add_left (((Commute.one_right _).add_right
    (h.smul_right _)).smul_left _)).smul_left _).smul_right _

/-- Averages over suitable times send a combination of monomials to a combination of monomials of
degree `k`. -/
theorem exists_average_mem (w : ι → ℝ) (k : ℝ) {y : CuntzAlgebra ι}
    (hy : y ∈ monomialSpan ℂ (gen : ι → CuntzAlgebra ι) (0 : ι → ℤ) 0) :
    ∃ l : List ℝ, (l.map (average w k)).prod y ∈ monomialSpan ℂ gen w k := by
  have fixed : ∀ (l : List ℝ) {x : CuntzAlgebra ι}, x ∈ monomialSpan ℂ gen w k →
      (l.map (average w k)).prod x ∈ monomialSpan ℂ gen w k := by
    intro l x hx
    induction l with
    | nil => exact hx
    | cons t l ih =>
      rw [List.map_cons, List.prod_cons, Module.End.mul_apply,
        average_apply_self t (monomialSpan_le_spectralSubspace w k ih)]
      exact ih
  induction hy using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨μ, ν, -, rfl⟩ := hx
    have h := monomial_mem (R := ℂ) (v := (gen : ι → CuntzAlgebra ι)) (w := w) μ ν
    set d := (μ.map w).sum - (ν.map w).sum
    rcases eq_or_ne d k with hd | hd
    · exact ⟨[], hd ▸ h⟩
    · refine ⟨[Real.pi / (d - k)], ?_⟩
      rw [List.map_singleton, List.prod_singleton, average_apply_of_mem k _
        (monomialSpan_le_spectralSubspace w d h), div_mul_cancel₀ _ (sub_ne_zero.2 hd)]
      simp
  | zero => exact ⟨[], zero_mem _⟩
  | add x y _ _ hx hy =>
    obtain ⟨l, hl⟩ := hx
    obtain ⟨m, hm⟩ := hy
    refine ⟨l ++ m, ?_⟩
    have hc : Commute (l.map (average w k)).prod (m.map (average w k)).prod := by
      refine Commute.list_prod_left _ _ fun a ha => Commute.list_prod_right _ _ fun b hb => ?_
      obtain ⟨s, -, rfl⟩ := List.mem_map.1 ha
      obtain ⟨t, -, rfl⟩ := List.mem_map.1 hb
      exact commute_average w k s t
    rw [List.map_append, List.prod_append, map_add]
    refine add_mem ?_ (fixed l hm)
    rw [hc.eq]
    exact fixed m hl
  | smul c x _ hx =>
    obtain ⟨l, hl⟩ := hx
    exact ⟨l, by rw [map_smul]; exact Submodule.smul_mem _ c hl⟩

/-- The spectral subspace of degree `k` is the closure of the span of the monomials of degree
`k`. -/
theorem closure_monomialSpan (w : ι → ℝ) (k : ℝ) :
    closure (monomialSpan ℂ gen w k : Set (CuntzAlgebra ι)) = spectralSubspace w k := by
  refine (closure_minimal (monomialSpan_le_spectralSubspace w k) ?_).antisymm fun x hx => ?_
  · change IsClosed {x | ∀ t : ℝ, gaugeAction w t x = (Circle.exp (t * k) : ℂ) • x}
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun t => isClosed_eq (continuous_gaugeAction w t) (continuous_const_smul _)
  · refine Metric.mem_closure_iff.2 fun ε hε => ?_
    obtain ⟨y, hy, hxy⟩ := Metric.mem_closure_iff.1 (dense_monomialSpan x) ε hε
    obtain ⟨l, hl⟩ := exists_average_mem w k hy
    refine ⟨_, hl, ?_⟩
    have h1 : (l.map (average w k)).prod x = x ∧
        ∀ z, ‖(l.map (average w k)).prod z‖ ≤ ‖z‖ := by
      clear hl
      induction l with
      | nil => exact ⟨rfl, fun z => le_rfl⟩
      | cons t l ih =>
        rw [List.map_cons, List.prod_cons]
        exact ⟨by rw [Module.End.mul_apply, ih.1, average_apply_self t hx],
          fun z => (norm_average_le w k t _).trans (ih.2 z)⟩
    calc dist x ((l.map (average w k)).prod y) = ‖(l.map (average w k)).prod (x - y)‖ := by
          rw [map_sub, h1.1, dist_eq_norm]
      _ ≤ ‖x - y‖ := h1.2 _
      _ < ε := by rwa [← dist_eq_norm]

end CuntzAlgebra

end Published2
