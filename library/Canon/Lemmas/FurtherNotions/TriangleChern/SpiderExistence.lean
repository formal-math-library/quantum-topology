/-
Dual spider numbers exist.
-/
import Canon.Lemmas.NegativeDefiniteFilling.SpinC.Translates
import Canon.Lemmas.NegativeDefiniteFilling.SpinC.TransverseTriple
import Canon.Lemmas.FurtherNotions.TriangleChern.BandTranslation
import Canon.Lemmas.FurtherNotions.TriangleChern.CrossingExistence
import Canon.Lemmas.FurtherNotions.TriangleChern.CrossingNumber
import Canon.Lemmas.FurtherNotions.TriangleChern.SpiderCentre

/-!
# Dual spider numbers exist

Every dual spider whose centre is carried off the circles has a dual spider number: its legs cross
the translates of the circles a number of times, and this number is the same for all small times.
Every class of triangles has a triangle with such a centre.

## Main results

* `FurtherNotions.TriangleChern.exists_isDualSpiderNumber`: the dual spider number of a spider.
* `FurtherNotions.TriangleChern.exists_representative_isDualSpiderNumber`: that of a class.
-/

noncomputable section

open Set Metric Filter Function HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
  FloerAnalysis.TransverseField SymmetricProductSpace
open scoped Topology Manifold ContDiff Real

namespace FurtherNotions.TriangleChern

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ} {γ : Circle → S}
  {Γ : ℝ → Circle → S}

/-- A point off the curve is off its translates by small times. -/
theorem IsLeftTranslation.eventually_notMem [T2Space S] (h : IsLeftTranslation γ Γ) {p : S}
    (hp : p ∉ range γ) : ∀ᶠ s in 𝓝 (0 : ℝ), p ∉ range (Γ s) := by
  have hev : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ u ∈ (univ : Set Circle), Γ s u ≠ p := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun u _ => ?_
    exact h.continuous.continuousAt.eventually_ne (by
      simpa [h.apply_zero] using fun e => hp ⟨u, e⟩)
  exact hev.mono fun s hs ⟨u, hu⟩ => hs u trivial hu

variable [RiemannSurface S] [Nonempty S]

/-- **The crossing numbers of a leg.**  A path of tuples from one off the circles of a family to one
of their torus crosses the translates of the circles a number of times that does not depend on the
small time. -/
theorem exists_forall_hasCrossingNumber [CompactSpace S] {e : Fin d → Circle → S} {z : S}
    (he : IsAttachingFamily e z) {A B : SymmetricProductSpace S d} (T : Path A B)
    (hA : ∀ p ∈ points A, p ∉ Manifold3.circleSet e) (hB : B ∈ torus (range ∘ e)) :
    ∃ e' : Fin d → ℝ → Circle → S, (∀ k, IsLeftTranslation (e k) (e' k)) ∧
      ∃ n : Fin d → ℤ, ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ k, HasCrossingNumber T (e' k s) (n k) := by
  obtain ⟨e', hleft, hfam⟩ := exists_isLeftTranslation he.1 he.2.1
  refine ⟨e', hleft, ?_⟩
  have hAe : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ k, ∀ p ∈ points A, p ∉ range (e' k s) := by
    obtain ⟨q, rfl⟩ := mk_surjective A
    have h : ∀ k i, ∀ᶠ s in 𝓝 (0 : ℝ), q i ∉ range (e' k s) := fun k i =>
      (hleft k).eventually_notMem fun hq => hA _ (mem_points_mk.2 ⟨i, rfl⟩) (mem_iUnion.2 ⟨k, hq⟩)
    filter_upwards [eventually_all.2 fun k => eventually_all.2 (h k)] with s hs k p hp
    obtain ⟨i, rfl⟩ := mem_points_mk.1 hp
    exact hs k i
  obtain ⟨δ, hδ, hδA⟩ := Metric.eventually_nhds_iff.1 hAe
  set s₀ : ℝ := min (δ / 2) (1 / 2)
  have hs₀ : 0 < s₀ := lt_min (half_pos hδ) (by norm_num)
  have hIoo : ∀ s ∈ Ioc 0 s₀, s ∈ Ioo (0 : ℝ) 1 := fun s hs =>
    ⟨hs.1, hs.2.trans_lt ((min_le_right _ _).trans_lt (by norm_num))⟩
  have offA : ∀ s ∈ Ioc 0 s₀, ∀ k, ∀ p ∈ points A, p ∉ range (e' k s) := fun s hs =>
    hδA (by
      rw [Real.dist_eq, sub_zero, abs_of_pos hs.1]
      exact hs.2.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hδ)))
  have offB : ∀ s ∈ Ioc 0 s₀, ∀ k, ∀ p ∈ points B, p ∉ range (e' k s) := by
    intro s hs k p hp
    obtain ⟨q, hq, rfl⟩ := hB
    obtain ⟨i, rfl⟩ := mem_points_mk.1 hp
    exact disjoint_left.1 ((hfam s (hIoo s hs)).2 i k) (hq i)
  have hcont : ∀ k, Continuous fun z : ℝ × ℝ => e' k z.1 (Circle.exp z.2) := fun k =>
    (hleft k).continuous.comp (by fun_prop : Continuous fun z : ℝ × ℝ => (z.1, Circle.exp z.2))
  refine ⟨fun k => passNumber T.extend fun _ => loopAt (e' k s₀) 0, ?_⟩
  filter_upwards [Ioc_mem_nhdsGT hs₀] with s hs k
  obtain ⟨n, hn⟩ := exists_hasCrossingNumber (hfam s (hIoo s hs)).1 k T (offA s hs k) (offB s hs k)
  have e := hn.eq_passNumber ((hfam s (hIoo s hs)).1.continuous k) 0
  have hseg : ∀ r ∈ Icc (0 : ℝ) 1, s + r * (s₀ - s) ∈ Ioc 0 s₀ := fun r hr =>
    ⟨by nlinarith [hs.1, hs.2, hr.1], by nlinarith [hs.2, hr.2]⟩
  have key := passNumber_eq_of_homotopy (H := fun z => T.extend z.1)
    (Δ := fun z => loopAt (e' k (s + z.2 * (s₀ - s))) 0)
    ⟨(T.continuous_extend.comp continuous_fst).continuousOn, ?_, fun z _ => loopAt_zero_eq _ _⟩
    (fun r hr t _ h => offA _ (hseg r hr) k (loopAt _ 0 t) (by simpa using h) ⟨_, rfl⟩)
    (fun r hr t _ h => offB _ (hseg r hr) k (loopAt _ 0 t) (by simpa using h) ⟨_, rfl⟩)
  · simp only [zero_mul, add_zero, one_mul, add_sub_cancel] at key
    rwa [← key, ← e]
  · exact ((hcont k).comp (by fun_prop : Continuous fun a : (ℝ × ℝ) × ℝ =>
      (s + a.1.2 * (s₀ - s), 0 + a.2 * (2 * π)))).continuousOn

/-- **Dual spider numbers exist** for every triangle and every dual spider whose centre is carried
off the circles. -/
theorem exists_isDualSpiderNumber {a b c : Fin d → Circle → S} {z : S} (h : IsPointedTriple a b c z)
    {x y v : SymmetricProductSpace S d} {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    (hu : IsWhitneyTriangle (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v u)
    {D : DualSpider} (hD : ∀ p ∈ points (u D.centre), p ∈ offTriple a b c) (P : S → ℤ)
    (ja jb jc : Fin d → ℤ) : ∃ σ, IsDualSpiderNumber a b c u D P ja jb jc σ := by
  have : CompactSpace S := h.1.compactSpace
  obtain ⟨-, -, -, huA, huB, huC⟩ := hu
  obtain ⟨a', ha', na, hna⟩ := exists_forall_hasCrossingNumber h.2.1 (D.legA.map u.continuous)
    (fun p hp hpa => hD p hp (Or.inl (Or.inl hpa))) (huA _ D.footA_mem.1 D.footA_mem.2)
  obtain ⟨b', hb', nb, hnb⟩ := exists_forall_hasCrossingNumber h.2.2.1 (D.legB.map u.continuous)
    (fun p hp hpb => hD p hp (Or.inl (Or.inr hpb)))
    (huB _ D.footB_mem.1 D.footB_mem.2.1 D.footB_mem.2.2)
  obtain ⟨c', hc', nc, hnc⟩ := exists_forall_hasCrossingNumber h.2.2.2.1 (D.legC.map u.continuous)
    (fun p hp hpc => hD p hp (Or.inr hpc)) (huC _ D.footC_mem.1 D.footC_mem.2.1 D.footC_mem.2.2)
  refine ⟨tupleSum P (u D.centre) + ∑ k, ja k * na k + ∑ k, jb k * nb k + ∑ k, jc k * nc k, hD, a',
    b', c', ha', hb', hc', ?_⟩
  filter_upwards [hna, hnb, hnc] with s hsa hsb hsc
  exact ⟨na, nb, nc, hsa, hsb, hsc, rfl⟩

/-- The straight path from the centre of the disk to a point. -/
def ray (w : closedBall (0 : ℂ) 1) :
    Path (⟨0, mem_closedBall_self zero_le_one⟩ : closedBall (0 : ℂ) 1) w where
  toFun t := ⟨(t : ℝ) • (w : ℂ), mem_closedBall_zero_iff.2 (by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg t.2.1]
    exact mul_le_one₀ t.2.2 (norm_nonneg _) (mem_closedBall_zero_iff.1 w.2))⟩
  continuous_toFun := Continuous.subtype_mk (by fun_prop) _
  source' := by simp
  target' := by simp

/-- The point of the unit circle with the given coordinates. -/
theorem norm_eq_one_of_sq {x y : ℝ} (h : x ^ 2 + y ^ 2 = 1) : ‖(⟨x, y⟩ : ℂ)‖ = 1 := by
  rw [Complex.norm_eq_sqrt_sq_add_sq, h, Real.sqrt_one]

/-- The dual spider with the centre of the disk and straight legs. -/
def straightSpider : DualSpider where
  centre := ⟨0, mem_closedBall_self zero_le_one⟩
  norm_centre_lt := by simp
  footA := ⟨1, by simp⟩
  footA_mem := by simp
  legA := ray _
  footB := ⟨⟨-3 / 5, -4 / 5⟩, mem_closedBall_zero_iff.2 (norm_eq_one_of_sq (by norm_num)).le⟩
  footB_mem := ⟨norm_eq_one_of_sq (by norm_num), by norm_num, by norm_num⟩
  legB := ray _
  footC := ⟨⟨-3 / 5, 4 / 5⟩, mem_closedBall_zero_iff.2 (norm_eq_one_of_sq (by norm_num)).le⟩
  footC_mem := ⟨norm_eq_one_of_sq (by norm_num), by norm_num, by norm_num⟩
  legC := ray _

omit [Nonempty S] in
/-- The points off the circles of a triple are dense. -/
theorem dense_offTriple {a b c : Fin d → Circle → S} {z : S} (h : IsPointedTriple a b c z) :
    Dense (offTriple a b c) := by
  have ha := Diag.isCurveFamily_of_isSmoothEmbedding h.2.1.1 h.2.1.2.1
  have hb := Diag.isCurveFamily_of_isSmoothEmbedding h.2.2.1.1 h.2.2.1.2.1
  have hc := Diag.isCurveFamily_of_isSmoothEmbedding h.2.2.2.1.1 h.2.2.2.1.2.1
  rw [offTriple, compl_union, compl_union]
  exact ((dense_compl_iUnion_range ha).inter_of_isOpen_left (dense_compl_iUnion_range hb)
    (isOpen_offFamily ha)).inter_of_isOpen_left (dense_compl_iUnion_range hc)
      ((isOpen_offFamily ha).inter (isOpen_offFamily hb))

/-- **Every class of triangles has dual spider numbers**: some triangle of the class carries the
centre of the disk off the circles, and the straight dual spider has a number for it. -/
theorem exists_representative_isDualSpiderNumber {a b c : Fin d → Circle → S} {z : S}
    (h : IsPointedTriple a b c z) {x y v : SymmetricProductSpace S d}
    (ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v)
    (P : S → ℤ) (ja jb jc : Fin d → ℤ) :
    ∃ (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d))
      (hu : IsWhitneyTriangle (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v u)
      (σ : ℤ), Quot.mk _ ⟨u, hu⟩ = ψ ∧ IsDualSpiderNumber a b c u straightSpider P ja jb jc σ := by
  obtain ⟨u, hu, e, hc⟩ := exists_representative_centre (dense_offTriple h) ψ
  obtain ⟨σ, hσ⟩ := exists_isDualSpiderNumber h hu (D := straightSpider) hc P ja jb jc
  exact ⟨u, hu, σ, e, hσ⟩

end FurtherNotions.TriangleChern
