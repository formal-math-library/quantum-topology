import Canon.Knot.Peripheral
import Canon.Lemmas.FundamentalGroup.SolidTorusFilling
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

/-!
# Tube maps and tubes

A tube map is an open embedding of `S¹ × ℂ`, with the circle read at an angle. Its restriction to
the closed solid torus `S¹ × D²` is a tube of its core in the sense of `Knot.IsTube`, and every
subset with a tube in that sense is the core of a tube map, whose discs lie in the discs of the
tube.

## Main results

* `Published3.Links.TubeMap.isTubeMap_comp_exp_iff`
* `Published3.Links.TubeMap.exists_isTube_of_isTubeMap`
* `Published3.Links.TubeMap.exists_isTubeMap_of_isTube`
* `Published3.Links.TubeMap.exists_isTubeMap_iff_exists_isTube`
-/

open Set Topology FundamentalGroup

namespace Published3.Links.TubeMap

variable {M : Type*} [TopologicalSpace M]

/-- Reading the circle factor at an angle is an open quotient map of `ℝ × ℂ` onto `S¹ × ℂ`. -/
private theorem isOpenQuotientMap_exp_prodMap :
    IsOpenQuotientMap (Prod.map Circle.exp (id : ℂ → ℂ)) :=
  IsOpenQuotientMap.prodMap ⟨Circle.exp_surjective, Circle.exp.continuous,
    isLocalHomeomorph_circleExp.isOpenMap⟩ IsOpenQuotientMap.id

/-- A map of `S¹ × ℂ`, with the circle read at an angle, is a tube map if and only if it is an open
embedding. -/
theorem isTubeMap_comp_exp_iff (f : Circle × ℂ → M) :
    IsTubeMap (fun p : ℝ × ℂ => f (Circle.exp p.1, p.2)) ↔ IsOpenEmbedding f := by
  have hq := isOpenQuotientMap_exp_prodMap
  constructor
  · intro h
    refine .of_continuous_injective_isOpenMap (hq.isQuotientMap.continuous_iff.2 h.continuous) ?_
      fun U hU => ?_
    · rintro ⟨z, w⟩ ⟨z', w'⟩ he
      obtain ⟨s, rfl⟩ := Circle.exp_surjective z
      obtain ⟨s', rfl⟩ := Circle.exp_surjective z'
      obtain ⟨rfl, k, hk⟩ := h.injective s s' w w' he
      exact Prod.ext (Circle.exp_eq_exp.2 ⟨k, by linarith⟩) rfl
    · have := h.isOpenMap _ (hU.preimage hq.continuous)
      rwa [show (fun p : ℝ × ℂ => f (Circle.exp p.1, p.2)) = f ∘ Prod.map Circle.exp id from rfl,
        image_comp, image_preimage_eq _ hq.surjective] at this
  · intro h
    refine ⟨h.continuous.comp hq.continuous, h.isOpenMap.comp hq.isOpenMap, fun s w => ?_,
      fun s s' w w' he => ?_⟩
    · simp only [Circle.exp_add_two_pi]
    · have := Prod.ext_iff.1 (h.injective he)
      obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 this.1
      exact ⟨this.2, k, by linarith⟩

/-- Every tube map is an open embedding of `S¹ × ℂ`, with the circle read at an angle. -/
theorem exists_isOpenEmbedding_of_isTubeMap {ν : ℝ × ℂ → M} (h : IsTubeMap ν) :
    ∃ f : Circle × ℂ → M, IsOpenEmbedding f ∧ ∀ s w, f (Circle.exp s, w) = ν (s, w) := by
  have key : ∀ (s : ℝ) (w : ℂ), ν (Complex.arg (Circle.exp s), w) = ν (s, w) := fun s w => by
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp s))
    rw [hk, h.apply_add_int_mul]
  refine ⟨fun p => ν (Complex.arg p.1, p.2), (isTubeMap_comp_exp_iff _).1 ?_, key⟩
  simpa only [key] using h

/-- The restriction of a tube map to the closed solid torus is a tube of its core. -/
theorem exists_isTube_of_isTubeMap {ν : ℝ × ℂ → M} (h : IsTubeMap ν) :
    ∃ τ : Circle × Metric.closedBall (0 : ℂ) 1 → M, Knot.IsTube (range fun s : ℝ => ν (s, 0)) τ ∧
      ∀ s w, τ (Circle.exp s, w) = ν (s, w) := by
  obtain ⟨f, hf, hν⟩ := exists_isOpenEmbedding_of_isTubeMap h
  refine ⟨fun p => f (p.1, p.2), ⟨hf.isEmbedding.comp
    (IsEmbedding.id.prodMap IsEmbedding.subtypeVal), ?_, ?_⟩, fun s w => hν s w⟩
  · ext x
    constructor
    · rintro ⟨⟨z, w⟩, hw, rfl⟩
      obtain ⟨s, rfl⟩ := Circle.exp_surjective z
      exact ⟨s, (hν s 0).symm.trans (congrArg (fun v => f (Circle.exp s, v)) (Eq.symm hw))⟩
    · rintro ⟨s, rfl⟩
      exact ⟨(Circle.exp s, ⟨0, by simp⟩), rfl, hν s 0⟩
  · refine Filter.mem_of_superset ((hf.isOpenMap _ (isOpen_univ.prod
      (Metric.isOpen_ball (x := (0 : ℂ)) (ε := 1)))).mem_nhdsSet.2 ?_) ?_
    · rintro _ ⟨s, rfl⟩
      exact ⟨(Circle.exp s, 0), ⟨trivial, by simp⟩, hν s 0⟩
    · rintro _ ⟨p, hp, rfl⟩
      exact ⟨(p.1, ⟨p.2, Metric.ball_subset_closedBall hp.2⟩), rfl⟩

/-- A subset with a tube is the core of a tube map whose discs lie in the discs of the tube. -/
theorem exists_isTubeMap_of_isTube {K : Set M} {τ : Circle × Metric.closedBall (0 : ℂ) 1 → M}
    (h : Knot.IsTube K τ) :
    ∃ ν : ℝ × ℂ → M, IsTubeMap ν ∧ (range fun s : ℝ => ν (s, 0)) = K ∧
      ∀ s w, ∃ v, ν (s, w) = τ (Circle.exp s, v) := by
  obtain ⟨hτ, rfl, hn⟩ := h
  have hK := subset_interior_iff_mem_nhdsSet.2 hn
  obtain ⟨u, v, -, hv, hu, h0, huv⟩ := generalized_tube_lemma (isCompact_univ (X := Circle))
    (isCompact_singleton (x := (⟨0, by simp⟩ : Metric.closedBall (0 : ℂ) 1)))
    (isOpen_interior.preimage hτ.continuous) fun p hp =>
      hK ⟨p, congrArg Subtype.val (mem_singleton_iff.1 hp.2), rfl⟩
  obtain ⟨ε, hε, hεv⟩ := Metric.isOpen_iff.1 hv _ (singleton_subset_iff.1 h0)
  have hδ : 0 < min ε 1 := lt_min hε one_pos
  have hφ : IsOpenEmbedding (OpenPartialHomeomorph.univBall (0 : ℂ) (min ε 1)) :=
    OpenPartialHomeomorph.isOpenEmbedding _ (OpenPartialHomeomorph.univBall_source _ _)
  have hr : range (OpenPartialHomeomorph.univBall (0 : ℂ) (min ε 1)) =
      Metric.ball 0 (min ε 1) := by
    rw [← OpenPartialHomeomorph.univBall_target _ hδ, ← image_univ,
      ← OpenPartialHomeomorph.univBall_source (0 : ℂ) (min ε 1),
      OpenPartialHomeomorph.image_source_eq_target]
  have hm : ∀ w, OpenPartialHomeomorph.univBall (0 : ℂ) (min ε 1) w ∈ Metric.closedBall (0 : ℂ) 1 :=
    fun w => Metric.ball_subset_closedBall
      (Metric.ball_subset_ball (min_le_right _ _) (hr ▸ mem_range_self w))
  let φ : ℂ → Metric.closedBall (0 : ℂ) 1 := fun w => ⟨_, hm w⟩
  have hφ' : IsOpenEmbedding φ := by
    refine ⟨.of_comp (hφ.continuous.subtype_mk _) continuous_subtype_val hφ.isEmbedding, ?_⟩
    convert (Metric.isOpen_ball (x := (0 : ℂ)) (ε := min ε 1)).preimage
      (continuous_subtype_val (p := (· ∈ Metric.closedBall (0 : ℂ) 1)))
    rw [← hr]
    ext w
    exact exists_congr fun x => Subtype.ext_iff
  have hg := (IsOpenEmbedding.id (X := Circle)).prodMap hφ'
  obtain ⟨V, hV, hVg⟩ := hτ.isInducing.isOpen_iff.1 hg.isOpen_range
  have hgU : range (Prod.map (id : Circle → Circle) φ) ⊆ τ ⁻¹' interior (range τ) := by
    rintro _ ⟨⟨z, w⟩, rfl⟩
    refine huv ⟨hu trivial, hεv ?_⟩
    exact Metric.ball_subset_ball (min_le_left _ _) (hr ▸ mem_range_self w)
  have hf : IsOpenEmbedding (τ ∘ Prod.map (id : Circle → Circle) φ) := by
    refine ⟨hτ.comp hg.isEmbedding, ?_⟩
    convert hV.inter (isOpen_interior (s := range τ))
    rw [range_comp]
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨(hVg ▸ hp : p ∈ τ ⁻¹' V), hgU hp⟩
    · rintro ⟨hx, hx'⟩
      obtain ⟨p, rfl⟩ := interior_subset hx'
      exact ⟨p, hVg ▸ (show p ∈ τ ⁻¹' V from hx), rfl⟩
  refine ⟨_, (isTubeMap_comp_exp_iff _).2 hf, ?_, fun s w => ⟨φ w, rfl⟩⟩
  have hφ0 : φ 0 = ⟨0, by simp⟩ := Subtype.ext (OpenPartialHomeomorph.univBall_apply_zero _ _)
  ext x
  constructor
  · rintro ⟨s, rfl⟩
    exact ⟨(Circle.exp s, φ 0), congrArg Subtype.val hφ0, rfl⟩
  · rintro ⟨⟨z, w⟩, hw, rfl⟩
    obtain ⟨s, rfl⟩ := Circle.exp_surjective z
    exact ⟨s, congrArg (fun v => τ (Circle.exp s, v)) (hφ0.trans (Subtype.ext (Eq.symm hw)))⟩

/-- A subset of a space is the core of a tube map if and only if it has a tube. -/
theorem exists_isTubeMap_iff_exists_isTube (K : Set M) :
    (∃ ν : ℝ × ℂ → M, IsTubeMap ν ∧ (range fun s : ℝ => ν (s, 0)) = K) ↔
      ∃ τ : Circle × Metric.closedBall (0 : ℂ) 1 → M, Knot.IsTube K τ := by
  constructor
  · rintro ⟨ν, hν, rfl⟩
    exact (exists_isTube_of_isTubeMap hν).imp fun _ hτ => hτ.1
  · rintro ⟨τ, hτ⟩
    exact (exists_isTubeMap_of_isTube hτ).imp fun _ hν => ⟨hν.1, hν.2.1⟩

end Published3.Links.TubeMap
