/-
The self-crossings of a path of a planar surface, read among rays.
-/
import Canon.Lemmas.FurtherTheory.GoldmanTuraev.BasedLoops.CrossingFormula
import Canon.Lemmas.FurtherTheory.GoldmanTuraev.BasedLoops.SelfWords

/-!
# Words of self-crossings

An immersed arc that crosses itself transversally has finitely many self-crossings.  Each of them
cuts a free loop off a path from the side point to the base point, and among upward rays this loop
has the letters between the two parameters, and the rest of the path the other ones.

## Main results

* `FurtherTheory.GoldmanTuraev.finite_self_crossings`.
* `FurtherTheory.GoldmanTuraev.coords_element_of_arcCrossings`: the word of the path.
* `FurtherTheory.GoldmanTuraev.selfCrossingSum_eq_mapDomain`: the words of its self-crossings.
-/

open Set Filter Topology
open scoped unitInterval RealInnerProductSpace
open FreeGroup (mk)
open Diagram (planeDet)

noncomputable section

namespace FurtherTheory.GoldmanTuraev

open _root_.GoldmanTuraev _root_.GoldmanTuraev.Gap _root_.GoldmanTuraev.PlanarSurface

/-- An arc with a continuous velocity that does not vanish is injective near every parameter. -/
theorem eventually_injOn_of_velocity {X X' : ℝ → EuclideanSpace ℝ (Fin 2)} (hX : Continuous X)
    (hX' : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt X (X' t) t) (hc : ContinuousOn X' (Icc 0 1)) {a : ℝ}
    (ha : a ∈ Icc (0 : ℝ) 1) (hne : X' a ≠ 0) :
    ∃ r > 0, InjOn X (Metric.ball a r ∩ Icc 0 1) := by
  have h : ∀ᶠ t in 𝓝[Icc 0 1] a, 0 < ⟪X' a, X' t⟫ :=
    (continuousWithinAt_const.inner ((hc a ha))).eventually_const_lt
      (real_inner_self_pos.2 hne)
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhdsWithin_iff.1 h
  refine ⟨r, hr, (strictMonoOn_of_deriv_pos (f := fun t => ⟪X' a, X t⟫)
    ((convex_ball a r).inter (convex_Icc 0 1)) (by fun_prop) fun t ht => ?_).injOn.of_comp⟩
  rw [interior_inter, Metric.isOpen_ball.interior_eq, interior_Icc] at ht
  have hd := (hasDerivAt_const t (X' a)).inner ℝ (hX' t ht.2)
  rw [inner_zero_left, add_zero] at hd
  rw [hd.deriv]
  exact hsub ⟨ht.1, Ioo_subset_Icc_self ht.2⟩

/-- **An immersed arc that crosses itself transversally has finitely many self-crossings.** -/
theorem finite_self_crossings {X X' : ℝ → EuclideanSpace ℝ (Fin 2)} (hX : Continuous X)
    (hX' : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt X (X' t) t) (hc : ContinuousOn X' (Icc 0 1))
    (hne : ∀ t ∈ Icc (0 : ℝ) 1, X' t ≠ 0)
    (hcross : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, s ≠ t → X s = X t →
      s ∈ Ioo (0 : ℝ) 1 ∧ planeDet (X' s) (X' t) ≠ 0) :
    {z : ℝ × ℝ | z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ∧ z.1 < z.2 ∧ X z.1 = X z.2}.Finite := by
  set D := {z : ℝ × ℝ | z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ∧ z.1 < z.2 ∧ X z.1 = X z.2}
  refine Set.Finite.subset (s := (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ∩ D) ?_ fun z hz => ⟨hz.1, hz⟩
  refine (isCompact_Icc.prod isCompact_Icc).induction_on (p := fun s => (s ∩ D).Finite) (by simp)
    (fun s t hst ht => ht.subset (inter_subset_inter_left _ hst))
    (fun s t hs ht => by rw [union_inter_distrib_right]; exact hs.union ht) fun z hz => ?_
  by_cases hz' : z.1 = z.2
  · obtain ⟨r, hr, hinj⟩ := eventually_injOn_of_velocity hX hX' hc hz.1 (hne _ hz.1)
    refine ⟨Metric.ball z.1 r ×ˢ Metric.ball z.1 r, mem_nhdsWithin_of_mem_nhds (prod_mem_nhds
      (Metric.ball_mem_nhds _ hr) (hz' ▸ Metric.ball_mem_nhds _ hr)), finite_empty.subset ?_⟩
    exact fun p hp => hp.2.2.1.ne (hinj ⟨hp.1.1, hp.2.1.1⟩ ⟨hp.1.2, hp.2.1.2⟩ hp.2.2.2)
  · have h : ∀ᶠ p in 𝓝[≠] z, X p.1 ≠ X p.2 := by
      by_cases he : X z.1 = X z.2
      · obtain ⟨h1, hd⟩ := hcross _ hz.1 _ hz.2 hz' he
        exact eventually_ne_of_planeDet_ne_zero (hX' _ h1)
          (hX' _ (hcross _ hz.2 _ hz.1 (Ne.symm hz') he.symm).1) hd
      · exact ((isOpen_ne_fun (hX.comp continuous_fst) (hX.comp continuous_snd)).eventually_mem
          he).filter_mono nhdsWithin_le_nhds
    refine ⟨{p | p ≠ z → X p.1 ≠ X p.2}, mem_nhdsWithin_of_mem_nhds
      (eventually_nhdsWithin_iff.1 h), (finite_singleton z).subset fun p hp => ?_⟩
    exact not_not.1 fun hpz => hp.1 hpz hp.2.2.2

variable {n : ℕ}

/-- The element of an arc between two parameters is the word of the letters between them. -/
theorem ArcCrossings.hol_between {R : Rays n} {X : ℝ → EuclideanSpace ℝ (Fin 2)}
    {w : List (Letter n)} (c : ArcCrossings R X w) (f : C(ℝ, R.space)) (hf : ∀ t, (f t).1 = X t)
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ w.length) {s t : ℝ} (hs : s ∈ Ioo (c.time i) (c.time (i + 1)))
    (ht : t ∈ Ioo (c.time j) (c.time (j + 1))) :
    R.hol f s t = R.toPi (FreeGroup.mk ((w.drop i).take (j - i))) := by
  refine mul_left_cancel (a := R.hol f 0 s) ?_
  rw [R.hol_trans, c.hol_zero f hf hj (Ioo_subset_Ioc_self ht) (c.mem_slit_of_mem_gap hj ht),
    c.hol_zero f hf (hij.trans hj) (Ioo_subset_Ioc_self hs)
      (c.mem_slit_of_mem_gap (hij.trans hj) hs), ← map_mul, FreeGroup.mul_mk, ← List.take_add,
    Nat.add_sub_cancel' hij]

variable {P : PlanarSurface n} {θ δ : ℝ} (B : BaseRays P θ)
  {γ : Path (P.sidePoint δ) P.basePoint} (hν : ∀ t, (B.map (P.sideArc δ t)).1 ∈ B.rays.slit)
  {w : List (Letter n)} (c : ArcCrossings B.rays (fun t => place P θ (γ.extend t)) w)

include hν

include c in
/-- The word of a path from the side point to the base point. -/
theorem coords_element_of_arcCrossings :
    B.coords (element ((P.sideArc δ).symm.trans γ)) = mk w := by
  let f : C(ℝ, B.rays.space) := B.map.comp ⟨γ.extend, γ.continuous_extend⟩
  refine B.rays.toPi_injective ?_
  rw [B.coords_element, B.word_trans, B.word_symm, B.word_eq_one _ hν, inv_one, one_mul,
    ← c.hol_all f fun t => B.map_apply _]
  exact toPi_word_subpath B γ (fun _ => rfl) 0 1 γ fun t => by simp [Path.subpath]

/-- **The words of the self-crossings.**  Each of them cuts off the letters between its two
parameters, which lie in the gaps `idx`. -/
theorem selfCrossingSum_eq_mapDomain (K : Type*) [Field K] (Z : Finset (ℝ × ℝ))
    (hZ : ∀ z, z ∈ Z ↔ z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ∧ z.1 < z.2 ∧
      place P θ (γ.extend z.1) = place P θ (γ.extend z.2)) {idx : ℝ → ℕ}
    (hidx : ∀ z ∈ Z, (idx z.1 ≤ w.length ∧ z.1 ∈ Ioo (c.time (idx z.1)) (c.time (idx z.1 + 1))) ∧
      idx z.2 ≤ w.length ∧ z.2 ∈ Ioo (c.time (idx z.2)) (c.time (idx z.2 + 1))) :
    selfCrossingSum K γ =
      Finsupp.mapDomain (Prod.map (classMap B.coords.symm.toMonoidHom) B.coords.symm)
        (∑ z ∈ Z, ((SignType.sign
          (planeDet (turn θ (velocity γ z.1)) (turn θ (velocity γ z.2))) : ℤ) : K) •
            cutLoop K w (idx z.1) (idx z.2)) := by
  let f : C(ℝ, B.rays.space) := B.map.comp ⟨γ.extend, γ.continuous_extend⟩
  have hf : ∀ t, (f t).1 = place P θ (γ.extend t) := fun t => B.map_apply _
  have hZ' : ∀ s t : I, ((s : ℝ), (t : ℝ)) ∈ Z ↔ s < t ∧ γ s = γ t := fun s t => by
    rw [hZ, (place P θ).injective.eq_iff, Path.extend_extends', Path.extend_extends',
      Subtype.coe_inj]
    exact and_iff_right ⟨s.2, t.2⟩
  have key : ∀ (s t : I) (hst : s < t) (he : γ s = γ t),
      B.word ((γ.subpath s t).cast rfl he) = mk ((w.drop (idx s)).take (idx t - idx s)) ∧
      B.coords (element ((P.sideArc δ).symm.trans
        ((initialPart γ s).trans ((finalPart γ t).cast he rfl)))) =
          mk (w.take (idx s)) * mk (w.drop (idx t)) := fun s t hst he => by
    obtain ⟨⟨hi, hs⟩, hj, ht⟩ := hidx _ ((hZ' s t).2 ⟨hst, he⟩)
    have hle : idx s ≤ idx t := Nat.lt_succ_iff.1
      (c.strictMono.lt_iff_lt.1 (hs.1.trans ((Subtype.coe_lt_coe.2 hst).trans ht.2)))
    refine ⟨B.rays.toPi_injective ?_, B.rays.toPi_injective ?_⟩
    · rw [← c.hol_between f hf hle hj hs ht]
      exact toPi_word_subpath B γ (fun _ => rfl) s t _ fun _ => rfl
    · rw [B.coords_element, B.word_trans, B.word_trans, B.word_symm, B.word_eq_one _ hν, inv_one,
        one_mul, map_mul, map_mul, ← c.hol_one f hf hj ht,
        ← c.hol_zero f hf hi (Ioo_subset_Ioc_self hs) (c.mem_slit_of_mem_gap hi hs)]
      exact congrArg₂ (· * ·) (toPi_word_subpath B γ (fun _ => rfl) 0 s _ fun _ => rfl)
        (toPi_word_subpath B γ (fun _ => rfl) t 1 _ fun _ => rfl)
  let E : {z : I × I // z.1 < z.2 ∧ γ z.1 = γ z.2} ≃ Z :=
    { toFun := fun z => ⟨(z.1.1, z.1.2), (hZ' _ _).2 z.2⟩
      invFun := fun z =>
        ⟨(⟨z.1.1, ((hZ _).1 z.2).1.1⟩, ⟨z.1.2, ((hZ _).1 z.2).1.2⟩), (hZ' _ _).1 z.2⟩
      left_inv := fun z => rfl
      right_inv := fun z => rfl }
  have : Fintype {z : I × I // z.1 < z.2 ∧ γ z.1 = γ z.2} := Fintype.ofEquiv Z E.symm
  rw [selfCrossingSum, finsum_eq_sum_of_fintype, Finsupp.mapDomain_finsetSum,
    ← Finset.sum_coe_sort Z]
  refine Fintype.sum_equiv E _ _ fun z => ?_
  obtain ⟨h1, h2⟩ := key _ _ z.2.1 z.2.2
  rw [B.freeClassOf_eq, h1, B.coords.eq_symm_apply.2 h2, planeDet_turn, cutLoop,
    Finsupp.smul_single_one, Finsupp.mapDomain_single]
  rfl

end FurtherTheory.GoldmanTuraev

end
