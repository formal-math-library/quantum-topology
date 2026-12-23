/-
The page crossings of the second book of a twist are a boundary if those of the first are one.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.TwistStep.Proofs.LensCycles
import Canon.Lemmas.FurtherProofs.ContactClass.TwistStep.Proofs.WindowComparison
import Canon.Lemmas.FurtherProofs.ContactClass.TwistStep.Proofs.WindowTriangles
import Canon.Lemmas.FurtherProofs.ContactClass.TwistStep.SlowLenses
import Canon.Lemmas.FurtherProofs.ContactClass.TwistStep.TwistTriple

/-!
# The step of a twist

Two open books that differ by a twist have diagrams on one surface with common lower circles.  For
small slopes the lower circles and the upper circles of the two books form a triple in which the
crossings of the upper circles are a cycle and one triangle leads from the crossings over the page
of the first book to those of the second.  So the latter are a boundary if the former are one.

## Main results

* `FurtherProofs.ContactClass.IsTwistSurface.mk_mem_level`,
  `FurtherProofs.ContactClass.IsTwistSurface.mk_mem_slow`: the crossings over the pages.
* `FurtherProofs.ContactClass.IsTwistSurface.exists_shift`,
  `FurtherProofs.ContactClass.IsTwistSurface.inter_eq_empty`: no point is on three circles.
* `FurtherProofs.ContactClass.IsTwistSurface.eventually_hasWindowTriangles`: the small triangles.
* `FurtherProofs.ContactClass.IsTwistSurface.eventually_mem_range`: the comparison.
-/

open Set Filter HeegaardFloer Manifold3 FarFloer.Based
open FloerAnalysis hiding MultiDiagram MultiAnalyticData
open FloerTheory.BorderedUniqueness (IsRegularBothWays)
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace FurtherProofs.ContactClass

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ}
  {a : Fin d → Circle → S} {G : Fin d → ℝ × ℝ → S} {B : ℝ × ℝ → S} {Q : Set S} {i₀ : Fin d}
  {κ ε k : ℝ} {z : S}

/-- The crossings of the lower circles with the slowly climbing ones. -/
theorem IsTwistSurface.lower_crossAngle (h : IsTwistSurface a G B Q i₀ κ z)
    (hε : ε ∈ Ico (0 : ℝ) (1 / 16)) (hk : k ∈ Ioo (-(1 / 16) : ℝ) (1 / 16)) (i : Fin d) :
    a i (Circle.exp (crossAngle κ ε k)) =
      G i (crossAngle κ ε k, slowHeight κ ε k (crossAngle κ ε k)) := by
  obtain ⟨h1, h2⟩ := crossAngle_spec h.height_mem hε hk
  rw [h.lower_apply i _ (Real.sin_pos_of_pos_of_lt_pi h1.1 h1.2).le, slowHeight]
  congr 2
  linarith

/-- The crossings over the page of the first book are a generator. -/
theorem IsTwistSurface.mk_mem_level (h : IsTwistSurface a G B Q i₀ κ z) :
    SymmetricProductSpace.mk (fun i => G i (crossAngle κ 0 0, κ)) ∈
      torus (range ∘ a) ∩ torus (range ∘ levelCircles G κ) := by
  have := h.lower_crossAngle (ε := 0) (k := 0) ⟨le_rfl, by norm_num⟩ ⟨by norm_num, by norm_num⟩
  simp only [slowHeight, zero_mul, add_zero] at this
  exact ⟨⟨_, fun i => ⟨_, this i⟩, rfl⟩, ⟨_, fun i => ⟨_, h.level_exp i _⟩, rfl⟩⟩

/-- The crossings over the page of the second book are a generator. -/
theorem IsTwistSurface.mk_mem_slow (h : IsTwistSurface a G B Q i₀ κ z)
    (hs : IsSlowTwist G B i₀ κ ε k) : SymmetricProductSpace.mk (fun i =>
      G i (crossAngle κ ε k, slowHeight κ ε k (crossAngle κ ε k))) ∈
        torus (range ∘ a) ∩ torus (range ∘ slowCircles G B i₀ κ ε k) := by
  have hε : ε ∈ Ico (0 : ℝ) (1 / 16) := ⟨hs.slope_mem.1.le, hs.slope_mem.2⟩
  obtain ⟨h1, -⟩ := crossAngle_spec h.height_mem hε hs.shift_mem
  exact ⟨⟨_, fun i => ⟨_, h.lower_crossAngle hε hs.shift_mem i⟩, rfl⟩, ⟨_, fun i =>
    ⟨_, h.slow_exp_of_sin i (Or.inr (Real.sin_pos_of_pos_of_lt_pi h1.1 h1.2).le)⟩, rfl⟩⟩

/-- No point is on circles of all three families, if the crossings of the upper circles off the
page are not on lower circles. -/
theorem IsTwistSurface.inter_eq_empty (h : IsTwistSurface a G B Q i₀ κ z)
    (hs : IsSlowTwist G B i₀ κ ε k) (hoff : ∀ i ≠ i₀, G i (-Real.arccos k, κ) ∉ circleSet a) :
    circleSet a ∩ circleSet (levelCircles G κ) ∩ circleSet (slowCircles G B i₀ κ ε k) = ∅ := by
  refine eq_empty_of_forall_notMem fun x ⟨⟨ha, hb⟩, hc⟩ => ?_
  obtain ⟨i, u, rfl⟩ := mem_iUnion.1 hb
  obtain ⟨j, v, hv⟩ := mem_iUnion.1 hc
  obtain ⟨s, rfl⟩ := Circle.exp_surjective u
  obtain ⟨t, rfl⟩ := Circle.exp_surjective v
  obtain ⟨rfl, hcos, ⟨m, rfl⟩, h0⟩ := h.exists_of_mem_inter hs hv.symm
  rw [h.level_exp, (h.isBand i).periodic_int] at ha
  have hk : |k| < 1 := abs_lt.2 ⟨by linarith [hs.shift_mem.1], hs.shift_mem.2.trans_le
      (by norm_num)⟩
  rcases lt_or_ge 0 (Real.sin t) with ht | ht
  · have := (h.mem_lower_iff i ht h.abs_level_lt).1 ha
    linarith [h.height_mem.1, hs.shift_mem.1]
  · have hi : i ≠ i₀ := fun hi => ht.not_gt (h0 hi)
    have hsin : Real.sin t ≠ 0 := fun h1 => by
      have := Real.sin_sq_add_cos_sq t
      rw [h1, hcos] at this
      nlinarith [sq_abs k, abs_nonneg k]
    obtain ⟨l, hl⟩ := exists_eq_add_of_cos_eq (s := Real.arccos k) (t := -t)
      (by rw [Real.cos_neg, hcos, Real.cos_arccos ((abs_lt.1 hk).1.le)
        ((abs_lt.1 hk).2.le)]) (by
        rw [Real.sin_arccos]
        exact Real.sqrt_pos.2 (by nlinarith [sq_abs k, abs_nonneg k])) (by
        rw [Real.sin_neg]
        exact neg_pos.2 (lt_of_le_of_ne ht hsin))
    refine hoff i hi ?_
    rwa [show t = -Real.arccos k + ((-l : ℤ) : ℝ) * (2 * π) by push_cast; linarith,
      (h.isBand i).periodic_int] at ha

variable [RiemannSurface S] [Nonempty S] {M N : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  [TopologicalSpace N] [T2Space N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {o : Manifold.Orientation (𝓡 3) M} {o' : Manifold.Orientation (𝓡 3) N}
  {θ : S → M} {θ' : S → N} {H₁ H₂ : Set M} {H₁' H₂' : Set N}

omit [Nonempty S] in
/-- For some small shift the crossings of the upper circles off the page are not on lower
circles. -/
theorem IsTwistSurface.exists_shift (h : IsTwistSurface a G B Q i₀ κ z)
    (hb : IsComplexHeegaardDiagram o d 1 H₁ H₂ (fun i : Fin (d + 1 - 1) => θ ∘ a i)
      (fun i : Fin (d + 1 - 1) => θ ∘ levelCircles G κ i) (fun _ => θ z) θ) {δ : ℝ} (hδ : 0 < δ)
    (hδ' : δ ≤ 1) : ∃ k ∈ Ioo (-δ) δ, ∀ i, G i (-Real.arccos k, κ) ∉ circleSet a := by
  let P := pairDiagram i₀.pos hb
  have hfin := finite_curves_inter P.isCurveFamily_lower P.isCurveFamily_upper P.crosses
  have hfin : ∀ i, {k ∈ Ioo (-δ) δ | G i (-Real.arccos k, κ) ∈ circleSet a}.Finite := fun i => by
    refine Finite.of_injOn (f := fun k => G i (-Real.arccos k, κ)) (fun k hk => ?_)
      (fun k hk k' hk' he => ?_) hfin
    · exact ⟨hk.2, mem_iUnion.2 ⟨i, Circle.exp (-Real.arccos k), h.level_exp i _⟩⟩
    have h1 : ∀ {r : ℝ}, r ∈ Ioo (-δ) δ → r ∈ Icc (-1 : ℝ) 1 := fun {r} hr =>
      ⟨by linarith [hr.1], by linarith [hr.2]⟩
    have h2 := (h.isBand i).eq_of_abs_lt h.abs_level_lt h.abs_level_lt he (abs_lt.2
      ⟨by linarith [Real.arccos_nonneg k', Real.arccos_le_pi k, Real.pi_pos],
        by linarith [Real.arccos_nonneg k, Real.arccos_le_pi k', Real.pi_pos]⟩)
    exact Real.arccos_injOn (h1 hk.1) (h1 hk'.1) (neg_injective (congrArg Prod.fst h2))
  obtain ⟨k, hk, hk'⟩ := ((Ioo_infinite (show -δ < δ by linarith)).sdiff
    (finite_iUnion hfin)).nonempty
  exact ⟨k, hk, fun i hi => hk' (mem_iUnion.2 ⟨i, hk, hi⟩)⟩

/-- For small slopes there are small triangles in the windows over the page. -/
theorem IsTwistSurface.eventually_hasWindowTriangles (h : IsTwistSurface a G B Q i₀ κ z)
    (hk : k ∈ Ioo (-(1 / 16) : ℝ) (1 / 16))
    (hoff : ∀ i ≠ i₀, G i (-Real.arccos k, κ) ∉ circleSet a)
    (hb : IsComplexHeegaardDiagram o d 1 H₁ H₂ (fun i : Fin (d + 1 - 1) => θ ∘ a i)
      (fun i : Fin (d + 1 - 1) => θ ∘ levelCircles G κ i) (fun _ => θ z) θ) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (hs : IsSlowTwist G B i₀ κ ε k)
      (hc : IsComplexHeegaardDiagram o' d 1 H₁' H₂' (fun i : Fin (d + 1 - 1) => θ' ∘ a i)
        (fun i : Fin (d + 1 - 1) => θ' ∘ slowCircles G B i₀ κ ε k i) (fun _ => θ' z) θ'),
      ∃ K, HasWindowTriangles (tripleOfDiagrams i₀.pos hb hc (h.crosses_level_slow hs)
        (h.inter_eq_empty hs hoff)) G 0 π
        ![fun _ => Real.arccos k, fun _ => crossAngle κ 0 0, fun _ => crossAngle κ ε k] K := by
  have : ConnectedSpace S := (pairDiagram i₀.pos hb).isOfType.connectedSpace
  have ha := Diag.isCurveFamily_of_isSmoothEmbedding
    (pairDiagram i₀.pos hb).lower_isSmoothEmbedding (pairDiagram i₀.pos hb).lower_disjoint
  filter_upwards [eventually_all.2 fun i =>
    h.eventually_exists_triangle hk ha (pairDiagram i₀.pos hb).transverse i] with ε htri hs hc
  choose K E Φ Ψ χ hR hΨ₁ hΨ₂ hΨ₃ hsub using fun i => htri i hs
  exact ⟨K, fun i => ⟨E i, Φ i, Ψ i, χ i, hR i, hΨ₁ i, hΨ₂ i, hΨ₃ i⟩, hsub⟩

/-- **The step of a twist.**  For small slopes the page crossings of the second pair of families
are a boundary if those of the first pair are one. -/
theorem IsTwistSurface.eventually_mem_range (h : IsTwistSurface a G B Q i₀ κ z)
    (hk : k ∈ Ioo (-(1 / 16) : ℝ) (1 / 16))
    (hoff : ∀ i ≠ i₀, G i (-Real.arccos k, κ) ∉ circleSet a)
    (hb : IsComplexHeegaardDiagram o d 1 H₁ H₂ (fun i : Fin (d + 1 - 1) => θ ∘ a i)
      (fun i : Fin (d + 1 - 1) => θ ∘ levelCircles G κ i) (fun _ => θ z) θ) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (hs : IsSlowTwist G B i₀ κ ε k)
      (hc : IsComplexHeegaardDiagram o' d 1 H₁' H₂' (fun i : Fin (d + 1 - 1) => θ' ∘ a i)
        (fun i : Fin (d + 1 - 1) => θ' ∘ slowCircles G B i₀ κ ε k i) (fun _ => θ' z) θ'),
      let T := tripleOfDiagrams i₀.pos hb hc (h.crosses_level_slow hs) (h.inter_eq_empty hs hoff)
      ∀ (Δ : MultiAnalyticData T)
      (x : ↥(torus (range ∘ a) ∩ torus (range ∘ levelCircles G κ)))
      (v : ↥(torus (range ∘ a) ∩ torus (range ∘ slowCircles G B i₀ κ ε k))),
      x.1 = SymmetricProductSpace.mk (fun i => G i (crossAngle κ 0 0, κ)) →
      v.1 = SymmetricProductSpace.mk (fun i =>
        G i (crossAngle κ ε k, slowHeight κ ε k (crossAngle κ ε k))) →
      ∃ O ∈ 𝓝 (complexStructurePath (SymmetricProductSpace S d)),
        ∃ O' ∈ 𝓝 (complexStructurePath (SymmetricProductSpace S d)),
        ∀ J ∈ O, ∀ J' ∈ O', (Δ.pairData 0 1 (by decide)).IsPath J →
          (Δ.pairData 0 2 (by decide)).IsPath J' →
          IsRegularBothWays (T.pair 0 1 (by decide)) J →
          IsRegularBothWays (T.pair 0 2 (by decide)) J' →
          Finsupp.single x 1 ∈ LinearMap.range (hatFloerDifferential SymmetricProductSpace.mk
            (range ∘ a) (range ∘ levelCircles G κ) (fun _ : Fin 1 => z) (fun _ => z) J) →
          Finsupp.single v 1 ∈ LinearMap.range (hatFloerDifferential SymmetricProductSpace.mk
            (range ∘ a) (range ∘ slowCircles G B i₀ κ ε k) (fun _ : Fin 1 => z) (fun _ => z)
            J') := by
  have : CompactSpace S := (pairDiagram i₀.pos hb).isOfType.compactSpace
  filter_upwards [h.eventually_hasWindowTriangles (o' := o') (θ' := θ') (H₁' := H₁') (H₂' := H₂')
    hk hoff hb] with ε htri hs hc
  intro T Δ x v hx hv
  obtain ⟨K, hT⟩ := htri hs hc
  -- the crossings of the upper circles are a cycle
  have hmeet : ∀ i, slowCircles G B i₀ κ ε k i (Circle.exp (Real.arccos k)) =
      levelCircles G κ i (Circle.exp (Real.arccos k)) := fun i => by
    rw [h.level_exp, h.slow_exp_of_sin i (Or.inr (Real.sin_arccos k ▸ Real.sqrt_nonneg _)),
      (slowHeight_eq_iff hs.slope_mem.1.ne').2 (Real.cos_arccos (le_trans (by norm_num) hk.1.le)
        (hk.2.le.trans (by norm_num)))]
  let y : T.Generator 1 2 := ⟨SymmetricProductSpace.mk fun i =>
    levelCircles G κ i (Circle.exp (Real.arccos k)), ⟨_, fun i => mem_range_self _, rfl⟩,
    ⟨_, fun i => ⟨_, hmeet i⟩, rfl⟩⟩
  have hpre : IsPreconnected (circleSet (levelCircles G κ))ᶜ := by
    have hz : z ∈ (circleSet (levelCircles G κ))ᶜ := T.w_notMem 0 1
    rw [show (circleSet (levelCircles G κ))ᶜ =
      connectedComponentIn (circleSet (levelCircles G κ))ᶜ z from
        Subset.antisymm (fun p hp => ?_) (connectedComponentIn_subset _ _)]
    · exact isPreconnected_connectedComponentIn
    · obtain ⟨_, hm, -⟩ := T.component 1 p hp
      have hm : z ∈ connectedComponentIn (circleSet (levelCircles G κ))ᶜ p := hm
      rw [← connectedComponentIn_eq hm]
      exact mem_connectedComponentIn hp
  by_contra hG
  obtain ⟨n, t, hn, hq, hq'⟩ := h.exists_lensTable hs hpre (T.isCurveFamily_curve 1)
    (T.isCurveFamily_curve 2)
  obtain ⟨O, hO, hO0, O', hO', hO0', hrange⟩ := IsTripleWindow.exists_open_mem_range (N := T)
    (m := 0) (h.isTripleWindow hs) (fun j i s r _ hr => h.basepoint_ne i (s, r) hr) hT Δ
    (Δ.pairData 0 1 (by decide)) (Δ.pairData 0 2 (by decide)) subset_rfl subset_rfl
    (x := x) (θ := y) (v := v) (hx.trans (congrArg _ (funext fun i => by
      change _ = a i (Circle.exp (crossAngle κ 0 0))
      rw [h.lower_crossAngle ⟨le_rfl, by norm_num⟩ ⟨by norm_num, by norm_num⟩, slowHeight,
        zero_mul, add_zero]))) rfl
    (hv.trans (congrArg _ (funext fun i =>
      (h.lower_crossAngle ⟨hs.slope_mem.1.le, hs.slope_mem.2⟩ hs.shift_mem i).symm))) fun O hO => by
      obtain ⟨J, hJO, hJ, hJr, hJ0⟩ := exists_path_of_lensTable (D := T.pair 1 2 (by decide)) rfl hn
        t hq hq' (Δ.pairData 1 2 (by decide)) hO
      exact ⟨J, hJO, hJ, hJr, by rw [hJ0]; rfl⟩
  exact hG ⟨O, hO.mem_nhds hO0, O', hO'.mem_nhds hO0', hrange⟩

end FurtherProofs.ContactClass

end
