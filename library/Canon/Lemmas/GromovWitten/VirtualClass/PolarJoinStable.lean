/-
Every stable polar map is a function on a stable curve joined with spheres.
-/
import Canon.Lemmas.GromovWitten.VirtualClass.RootVector
import Canon.Lemmas.StableMappingClass.Moduli.Contraction.MarkedTails

/-!
# Stable polar maps are joins

The components of a stable polar map that are not stable as components of its curve are spheres with
one pole and one branch of a node.  Without them the curve is a stable curve, the map is a function
on it with poles, and on the spheres it is a polynomial.

## Main results

* `GromovWitten.exists_isPolarJoin_of_isStable`
-/

open Function Set Filter Topology OnePoint StableMappingClass.Moduli StableMappingClass.Recon
open Canon.Models.RiemannSphereOnePoint
open scoped Manifold

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

namespace GromovWitten

variable {n : ℕ} {μ : Fin n → ℕ}

/-- An unstable component has a pole. -/
theorem PolarMap.IsStable.exists_mark_mem {P : PolarMap μ} {g : ℕ} (hP : P.IsStable g)
    {x : P.curve.carrier} (hx : 2 * Surface.genus (connectedComponent x) +
      (P.curve.specialSet ∩ connectedComponent x).ncard ≤ 2) :
    ∃ k, P.curve.mark k ∈ connectedComponent x := by
  have : LocallyConnectedSpace P.curve.carrier := ChartedSpace.locallyConnectedSpace ℂ _
  by_contra! h
  have hfin : ∀ y ∈ connectedComponent x, P.toFun y ≠ ∞ := fun y hy hi => by
    obtain ⟨k, rfl⟩ := (P.toFun_eq_infty_iff _).1 hi
    exact h k hy
  refine absurd (hP.stable x fun y hy => ?_) (not_lt.2 hx)
  have h1 : FixedMaps.coordinate (P.toFun y) = FixedMaps.coordinate (P.toFun x) :=
    MDifferentiableOn.apply_eq_of_isPreconnected_isCompact_isOpen (I := 𝓘(ℂ))
      (f := fun y => FixedMaps.coordinate (P.toFun y)) (fun y hy =>
        (FixedMaps.mdifferentiableAt_coordinate (P.mdifferentiable y)
          (hfin y hy)).mdifferentiableWithinAt) isPreconnected_connectedComponent
      isClosed_connectedComponent.isCompact isOpen_connectedComponent hy mem_connectedComponent
  rw [← FixedMaps.coe_coordinate (hfin y hy), h1,
    FixedMaps.coe_coordinate (hfin x mem_connectedComponent)]

variable {g N : ℕ} {z : ∀ C : StableNodalCurve g n, Fin n → C.carrier → ℂ}

/-- **Every stable polar map arises** from a function with polar parts. -/
theorem exists_isPolarJoin_of_isStable (hg : 2 < 2 * g + n) (hz : IsMarkCoordinates N z)
    {P : PolarMap μ} (hP : P.IsStable g) {t : Fin n → ℂ} (ht : ∀ k, P.IsRootVector k (t k)) :
    ∃ (C : StableNodalCurve g n) (x : ∀ i, ℂ × (Fin (μ i - 1) → ℂ)) (f : C.carrier → ℂ)
      (i : C.carrier → P.curve.carrier) (j : Fin n → OnePoint ℂ → P.curve.carrier),
        IsPolarFunction C (polarParts x (z C)) f ∧ IsPolarJoin C x f P t i j := by
  classical
  have := hP.connected
  obtain ⟨C, c, T, b, h⟩ := P.curve.exists_isTailed hg hP.genus_eq fun x => hP.exists_mark_mem
  have hbr : ∀ k ∈ T, b k ∈ P.curve.branchSet := fun k hk =>
    P.curve.mem_branchSet_iff_exists_pair.2 ⟨_, h.nodePairs_eq.symm.subset (.inr ⟨k, hk, rfl⟩),
      Sym2.mem_mk_right _ _⟩
  have hbm : ∀ k ∈ T, ∀ l, b k ≠ P.curve.mark l := fun k hk l hl => by
    obtain ⟨p, hp⟩ := hbr k hk
    exact P.curve.mark_ne_branch l p (hl.symm.trans hp.symm)
  have hmT : ∀ k ∈ T, ∀ l, P.curve.mark l ∈ connectedComponent (P.curve.mark k) → l = k :=
    fun k hk l hl => by
      have h1 : P.curve.mark l ∈ ({b k, P.curve.mark k} : Set P.curve.carrier) :=
        h.special_eq k hk ▸ ⟨.inr (mem_range_self l), hl⟩
      exact P.curve.injective_mark (h1.resolve_left (hbm k hk l).symm)
  have hKc : ∀ k ∈ T, ∀ y, c y ∉ connectedComponent (P.curve.mark k) := fun k hk y hy =>
    (h.compl_range_eq.symm.subset (mem_iUnion₂.2 ⟨k, hk, hy⟩)) (mem_range_self y)
  have hc1 : ∀ y, curveDeriv c y 1 ≠ 0 := fun y hy => one_ne_zero
    (injective_curveDeriv h.mdifferentiable h.isOpenEmbedding y (hy.trans (map_zero _).symm))
  -- the poles on the curve
  have hpole : ∀ y, P.toFun (c y) = ∞ → ∃ k ∉ T, C.mark k = y := fun y hy => by
    obtain ⟨k, hk⟩ := (P.toFun_eq_infty_iff _).1 hy
    have hkT : k ∉ T := fun hkT => hKc k hkT y (hk ▸ mem_connectedComponent)
    exact ⟨k, hkT, h.isOpenEmbedding.injective ((h.mark_eq k hkT).symm.trans hk)⟩
  have hd : ∀ y, (∀ k ∉ T, C.mark k ≠ y) →
      MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun y => FixedMaps.coordinate (P.toFun (c y))) y := fun y hy =>
    FixedMaps.mdifferentiableAt_coordinate ((P.mdifferentiable _).comp y (h.mdifferentiable y))
      fun hi => let ⟨k, hk, hky⟩ := hpole y hi; hy k hk hky
  have hmarks : ∀ y, ∀ᶠ y' in 𝓝[≠] y, ∀ k, C.mark k ≠ y' := fun y => by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (((finite_range C.mark).sdiff
      (t := {y})).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl), self_mem_nhdsWithin]
      with y' hy' hne k hk using hy' ⟨⟨k, hk⟩, hne⟩
  have key : ∀ k, ∃ (x : ℂ × (Fin (μ k - 1) → ℂ)) (s : OnePoint ℂ → P.curve.carrier)
      (H : C.carrier → ℂ), (x.1 = 0 ↔ k ∈ T) ∧
      (k ∈ T → MDifferentiable 𝓘(ℂ) 𝓘(ℂ) s ∧ IsOpenEmbedding s ∧
        range s = connectedComponent (P.curve.mark k) ∧ s ((0 : ℂ) : OnePoint ℂ) = b k ∧
        s ∞ = P.curve.mark k ∧
        t k = curveDeriv (fun w : ℂ => s (sphereInv (w : OnePoint ℂ))) (0 : ℂ) 1 ∧
        ∀ w : ℂ, P.toFun (s w) =
          ((polarPolynomial (μ k) x.2).eval w + FixedMaps.coordinate (P.toFun (b k)) : ℂ)) ∧
      (k ∉ T → t k = curveDeriv c (C.mark k) x.1 ∧ MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) H (C.mark k) ∧
        ∀ᶠ y in 𝓝[≠] C.mark k, FixedMaps.coordinate (P.toFun (c y)) =
          polarPart (polarPolynomial (μ k) x.2) x.1 (z C k) y + H y) := fun k => by
    by_cases hk : k ∈ T
    · obtain ⟨s, a, hs⟩ := (ht k).exists_polynomial (h.genus_eq_zero k hk) (hmT k hk) (b := b k)
        ((h.special_eq k hk).symm.subset (mem_insert _ _)).2 (hbm k hk k)
      exact ⟨(0, a), s, 0, by simpa using hk, fun _ => hs, fun h => absurd hk h⟩
    · have hu : t k / curveDeriv c (C.mark k) 1 ≠ 0 := div_ne_zero (ht k).ne_zero (hc1 _)
      have hlin : ∀ (L : ℂ →L[ℂ] ℂ) v, L v = v * L 1 := fun L v => by
        rw [← smul_eq_mul, ← _root_.map_smul, smul_eq_mul, mul_one]
      have hv : curveDeriv c (C.mark k) (t k / curveDeriv c (C.mark k) 1) = t k := by
        rw [hlin, div_mul_cancel₀ _ (hc1 _)]
      obtain ⟨a, H, hH, ha⟩ := exists_eq_polarPart (P.order_pos k) hu (hz.mdifferentiableAt C k)
        (hz.apply_mark C k) ((hz.curveDeriv_mark C k).trans_ne one_ne_zero)
        (F := fun y => FixedMaps.coordinate (P.toFun (c y)))
        ((hmarks _).mono fun y hy => hd y fun l _ => hy l) (by
          have h1 := (ht k).tendsto (h.mark_eq k hk).symm (h.mdifferentiable _) (hc1 _)
            (hz.mdifferentiableAt C k).self_of_nhds (hz.apply_mark C k) hv
          rwa [hlin (curveDeriv (z C k) _), hz.curveDeriv_mark, mul_one] at h1)
      exact ⟨(_, a), fun _ => b k, H, iff_of_false hu hk, fun h => absurd h hk,
        fun _ => ⟨hv.symm, hH, ha⟩⟩
  choose x s H hx hs hH using key
  let f : C.carrier → ℂ := fun y =>
    if hy : ∃ k ∉ T, C.mark k = y then H hy.choose y else FixedMaps.coordinate (P.toFun (c y))
  have hfm : ∀ k ∉ T, f (C.mark k) = H k (C.mark k) := fun k hk => by
    have hy : ∃ l ∉ T, C.mark l = C.mark k := ⟨k, hk, rfl⟩
    simp only [f, dif_pos hy, C.injective_mark hy.choose_spec.2]
  have hf : ∀ y, (∀ k ∉ T, C.mark k ≠ y) → f y = FixedMaps.coordinate (P.toFun (c y)) :=
    fun y hy => dif_neg fun ⟨k, hk, hky⟩ => hy k hk hky
  have hfd : ∀ y, (∀ k ∉ T, C.mark k ≠ y) → MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f y := fun y hy => by
    refine (hd y hy).congr_of_eventuallyEq (eventuallyEq_nhds_of_eventuallyEq_nhdsNE ?_ (hf y hy))
    filter_upwards [hmarks y] with y' hy' using hf y' fun k _ => hy' k
  have hmT' : ∀ k ∈ T, ∀ l ∉ T, C.mark l ≠ C.mark k := fun k hk l hl h =>
    hl (C.injective_mark h ▸ hk)
  have hnode : ∀ {y y'}, s(y, y') ∈ P.curve.nodePairs → P.toFun y = P.toFun y' := by
    rintro y y' ⟨l, hl⟩
    rcases Sym2.eq_iff.1 hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [P.toFun_node l, (P.toFun_node l).symm]
  refine ⟨C, x, f, c, s, ⟨fun y hy => hfd y fun k _ => hy k, fun k => ?_, fun k => ?_⟩,
    ⟨⟨h.mdifferentiable, h.isOpenEmbedding⟩, fun k hk => ⟨(hs k ((hx k).1 hk)).1,
      (hs k ((hx k).1 hk)).2.1⟩, ?_, fun y hy => ?_, fun k hk w => ?_, fun w => ?_, fun k hk => ?_,
      fun k hk => ?_, fun k hk => ?_, fun k hk => ?_⟩⟩
  · have hb1 : ∀ y ∈ C.branchSet, f y = FixedMaps.coordinate (P.toFun (c y)) := fun y hy =>
      hf y fun l _ hl => mark_notMem_branchSet C l (hl ▸ hy)
    rw [hb1 _ (.inl (mem_range_self k)), hb1 _ (.inr (mem_range_self k)),
      hnode (h.nodePairs_eq.symm.subset (.inl ⟨_, ⟨k, rfl⟩, rfl⟩))]
  · by_cases hk : k ∈ T
    · refine (hfd _ (hmT' k hk)).congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
      simp [polarParts, polarPart, (hx k).2 hk, eval_zero_polarPolynomial (P.order_pos k)]
    · obtain ⟨-, hHd, hHe⟩ := hH k hk
      refine hHd.congr_of_eventuallyEq (eventuallyEq_nhds_of_eventuallyEq_nhdsNE ?_ ?_)
      · filter_upwards [hHe, hmarks _] with y hy hy'
        rw [hf y fun l _ => hy' l, hy, polarParts, add_sub_cancel_left]
      · simp [hfm k hk, polarParts, polarPart, hz.apply_mark,
          eval_zero_polarPolynomial (P.order_pos k)]
  · refine ⟨h.isOpenEmbedding.injective.sumElim ?_ fun y p hy => ?_, fun y => ?_⟩
    · rintro ⟨⟨k, hk⟩, w⟩ ⟨⟨l, hl⟩, w'⟩ (hw : s k w = s l w')
      have h1 := (hs k ((hx k).1 hk)).2.2.1.subset (mem_range_self w)
      have h2 := (hs l ((hx l).1 hl)).2.2.1.subset (mem_range_self w')
      obtain rfl : k = l := hmT l ((hx l).1 hl) k (by
        rw [connectedComponent_eq h2, ← hw, ← connectedComponent_eq h1]
        exact mem_connectedComponent)
      rw [(hs k ((hx k).1 hk)).2.1.injective hw]
    · have hpT := (hx p.1).1 p.1.2
      exact hKc _ hpT y (hy ▸ (hs _ hpT).2.2.1.subset (mem_range_self p.2))
    · by_cases hy : y ∈ range c
      · obtain ⟨y, rfl⟩ := hy
        exact ⟨.inl y, rfl⟩
      · obtain ⟨k, hk, hyk⟩ := mem_iUnion₂.1 (h.compl_range_eq.subset hy)
        obtain ⟨w, rfl⟩ := (hs k hk).2.2.1.symm.subset hyk
        exact ⟨.inr (⟨k, (hx k).2 hk⟩, w), rfl⟩
  · have hy' : ∀ k ∉ T, C.mark k ≠ y := fun k hk => hy k fun h0 => hk ((hx k).1 h0)
    rw [hf y hy', FixedMaps.coe_coordinate fun hi => ?_]
    obtain ⟨k, hk, hky⟩ := hpole y hi
    exact hy' k hk hky
  · have hkT := (hx k).1 hk
    rw [(hs k hkT).2.2.2.2.2.2 w, hf _ (hmT' k hkT),
      hnode (h.nodePairs_eq.symm.subset (.inr ⟨k, hkT, rfl⟩))]
  · rw [h.nodePairs_eq]
    refine or_congr Iff.rfl (exists_congr fun k => ?_)
    rw [hx, eq_comm]
    exact and_congr_right fun hk => by rw [(hs k hk).2.2.2.1]
  · exact h.mark_eq k fun hkT => hk ((hx k).2 hkT)
  · exact (hs k ((hx k).1 hk)).2.2.2.2.1.symm
  · exact (hH k fun hkT => hk ((hx k).2 hkT)).1
  · exact (hs k ((hx k).1 hk)).2.2.2.2.2.1

end GromovWitten

end
