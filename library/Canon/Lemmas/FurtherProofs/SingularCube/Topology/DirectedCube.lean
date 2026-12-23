/-
The cube of resolutions of a link diagram, directed by a checkerboard colouring.
-/
import Canon.Lemmas.Diagram.PlaneLift
import Canon.Lemmas.Diagram.PlaneNatural
import Canon.Lemmas.Diagram.PlaneSymmetry
import Canon.Lemmas.InstantonFloer.CubeExample.Saddle
import Canon.Lemmas.FurtherProofs.SingularCube.Topology.Directed

/-!
# The directed cube of resolutions of a link diagram

Every link diagram has a cube of resolutions, and its links without crossings can be directed as
the boundary of the black regions of a checkerboard colouring.

## Main results

* `FurtherProofs.SingularCube.exists_isColouredSystem`: charts at the crossings of a diagram.
* `FurtherProofs.SingularCube.IsColouredSystem.isCheckerboardOriented`: the smoothings in the
  charts are the directed cube of resolutions.
-/

open Set Filter Topology Diagram Metric
open scoped Manifold
open InstantonFloer.CubeExample

noncomputable section

namespace FurtherProofs.SingularCube

variable {N : ℕ} {D : PlaneDiagram N} {P : PD} {o : P.Orientation} {comp : P.Dart → Fin N}
  {par : P.Dart → ℝ}

/-- **Charts at the crossings of a diagram.**  Their shadows keep away from given points that are no
crossings. -/
theorem exists_isColouredSystem (hM : P.IsMarking o D comp par) {ι : Type*} [Finite ι]
    {a : ι → EuclideanSpace ℝ (Fin 2)} (ha : ∀ e, a e ∉ D.crossings) :
    ∃ (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) N)
      (c : EuclideanSpace ℝ (Fin 2) → Bool)
      (φ : P.Crossing → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (σ : P.Crossing → ℝ), IsColouredSystem D K c φ σ ∧
        (∀ i, vertProj (φ i 0) = D (comp (i, 0)) (par (i, 0))) ∧
          ∀ e, a e ∉ closure (⋃ i, range fun q => vertProj (φ i q)) := by
  obtain ⟨K, hK⟩ := D.exists_isProjectionOf
  have hbij := hM.2.2.2.2.1
  set x : P.Crossing → EuclideanSpace ℝ (Fin 2) := fun i => D (comp (i, 0)) (par (i, 0))
  obtain ⟨ε, hεa, hε⟩ : ∃ ε : ℝ, (∀ i e, ε < dist (a e) (x i)) ∧ 0 < ε := by
    have h : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i e, ε < dist (a e) (x i) :=
      eventually_all.2 fun i => eventually_all.2 fun e => nhdsWithin_le_nhds
        (eventually_lt_nhds (dist_pos.2 fun h => ha e (h ▸ hbij.mapsTo (mem_univ i))))
    exact (h.and self_mem_nhdsWithin).exists
  obtain ⟨φ, hφ, h0, hd⟩ := exists_isChartSystem hK (fun i => hbij.mapsTo (mem_univ i))
    (injOn_univ.1 hbij.injOn) hε
  obtain ⟨c, σ, h⟩ := hφ.exists_isColouredSystem hK fun y hy => by
    obtain ⟨i, -, hi⟩ := hbij.surjOn hy
    exact ⟨i, (h0 i).trans hi⟩
  refine ⟨K, c, φ, σ, h, h0, fun e he => ?_⟩
  rw [closure_iUnion_of_finite] at he
  obtain ⟨i, hi⟩ := mem_iUnion.1 he
  exact (hεa i e).not_ge (closure_minimal (range_subset_iff.2 fun q => (hd i q).le)
    isClosed_closedBall hi)

variable {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) N}
  {c : EuclideanSpace ℝ (Fin 2) → Bool}
  {φ : P.Crossing → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {σ : P.Crossing → ℝ}

variable {n : (P.Crossing → ZMod 3) → ℕ}
  {link : ∀ v, Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) (n v)}

/-- **The smoothings in the charts are the cube of resolutions.** -/
theorem IsColouredSystem.isResolutionCube (h : IsColouredSystem D K c φ σ)
    (hlink : ∀ v, (link v).carrier = smoothing K φ v) {D' : PlaneDiagram (n fun _ => 2)}
    {comp' : P.Dart → Fin (n fun _ => 2)} {par' : P.Dart → ℝ} (hM : P.IsMarking o D' comp' par')
    (hD : D'.IsProjectionOf (link fun _ => 2))
    (h0 : ∀ i, vertProj (φ i 0) = D' (comp' (i, 0)) (par' (i, 0))) :
    P.IsResolutionCube o link φ := by
  have hcar : (link fun _ => 2).carrier = K.carrier :=
    (hlink _).trans h.isChartSystem.isBallSystem.smoothing_self
  have hs := h.isChartSystem
  refine ⟨D', comp', par', fun _ j => Knot.saddleTurn j '' innerArcs, hM, hD, fun i => ?_,
    fun i => ⟨(hs.isCrossingChart i).isOrientedBall, ?_⟩, fun i j hij => ?_,
    fun i j => isBallIsotopic_innerArcs j, fun v i => ?_, fun v w => ?_, fun i => ?_⟩
  · rw [← h0]
    exact mem_image_of_mem _ (mem_image_of_mem _ fun k => by simp)
  · intro p t ht
    obtain ⟨a, ha, hsh⟩ := (hs.isCrossingChart i).exists_shift
    rw [hsh]
    refine ⟨?_, by simpa using mul_pos ha ht⟩
    ext k
    fin_cases k <;> simp [vertProj]
  · refine disjoint_left.2 ?_
    rintro _ ⟨p, -, rfl⟩ ⟨q, -, hq⟩
    exact hij (hs.eq_of_apply_eq hq).1.symm
  · ext x
    constructor
    · rintro ⟨hx, q, hq, rfl⟩
      rw [hlink, hs.mem_smoothing_iff] at hx
      exact mem_image_of_mem _ ((mem_image_innerArcs _ _).2 ⟨mem_closedBall_zero_iff.1 hq, hx⟩)
    · rintro ⟨q, hq, rfl⟩
      obtain ⟨h1, h3⟩ := (mem_image_innerArcs _ _).1 hq
      exact ⟨by rwa [hlink, hs.mem_smoothing_iff],
        mem_image_of_mem _ (mem_closedBall_zero_iff.2 h1)⟩
  · ext x
    refine and_congr_left fun hx => ?_
    rw [hlink, hlink, mem_smoothing_iff_of_notMem v hx,
      mem_smoothing_iff_of_notMem w hx]
  · ext x
    refine and_congr_right fun hx => ⟨?_, ?_⟩
    · rintro ⟨_, ⟨q, hq, rfl⟩, hqx⟩
      rw [hcar] at hx
      obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hx
      have hc := hs.isCrossingChart i
      obtain ⟨p, hp, hpq, hKp⟩ := hc.exists_mem_longArcs h.isProjectionOf (p := (q 1, q 2))
        ((h.isProjectionOf.1 j t).trans (hqx.symm.trans (hc.vertProj_apply q)))
      have h3 : p 2 = q 2 := congrArg Prod.snd hpq
      exact ⟨p, mem_closedBall_zero_iff.2 ((norm_le_one_iff_of_mem_longArcs hp).2
        (h3 ▸ hq 2)), hKp.symm⟩
    · rintro ⟨q, hq, rfl⟩
      have hc := hs.isCrossingChart i
      rw [hcar, hc.mem_iff] at hx
      have h3 := (norm_le_one_iff_of_mem_longArcs hx).1 (mem_closedBall_zero_iff.1 hq)
      have h4 : |q 1| ≤ (√3)⁻¹ := by
        rcases (mem_longArcs_iff q).1 hx with ⟨h4, -⟩ | ⟨h4, -⟩ <;> rw [h4]
        · exact h3
        · rwa [abs_neg]
      refine ⟨φ i !₂[0, q 1, q 2], mem_image_of_mem _ fun k => ?_, ?_⟩
      · fin_cases k
        · simp
        · exact h4
        · exact h3
      · rw [hc.vertProj_apply, hc.vertProj_apply q]
        simp

/-- If one of the two directions has black on its left, then the two sides have different
colours. -/
theorem exists_ne_of_hasBlackLeft {c : EuclideanSpace ℝ (Fin 2) → Bool}
    {x v : EuclideanSpace ℝ (Fin 2)} {τ : ℝ} (hτ : τ ≠ 0) (h : HasBlackLeft c x (τ • v)) :
    ∃ ε > (0 : ℝ), ∀ r ∈ Ioo 0 ε, c (x + r • leftTurn v) ≠ c (x - r • leftTurn v) := by
  rcases hτ.lt_or_gt with h0 | h0
  · obtain ⟨ε, hε, H⟩ := h.smul (inv_pos.2 (neg_pos.2 h0))
    refine ⟨ε, hε, fun r hr => ?_⟩
    have h1 := H r hr
    rw [smul_smul, inv_neg, neg_mul, inv_mul_cancel₀ hτ, leftTurn_smul, neg_one_smul, smul_neg,
      sub_neg_eq_add, ← sub_eq_add_neg] at h1
    rw [h1.1, h1.2]
    exact Bool.false_ne_true
  · obtain ⟨ε, hε, H⟩ := h.smul (inv_pos.2 h0)
    refine ⟨ε, hε, fun r hr => ?_⟩
    have h1 := H r hr
    rw [smul_smul, inv_mul_cancel₀ hτ, one_smul] at h1
    rw [h1.1, h1.2]
    exact Bool.false_ne_true.symm

/-- **The directed smoothings are the cube of resolutions, directed by the colouring.** -/
theorem IsColouredSystem.isCheckerboardOriented (h : IsColouredSystem D K c φ σ)
    (hcube : P.IsResolutionCube o link φ) (hlink : ∀ v, (link v).carrier = smoothing K φ v)
    (hdir : ∀ v, (∀ i, v i ≠ 2) → ∀ k s, IsDirectedAt c φ σ (link v k) 1 s) :
    IsCheckerboardOriented P o link φ := by
  have hcar : (link fun _ => 2).carrier = K.carrier :=
    (hlink _).trans h.isChartSystem.isBallSystem.smoothing_self
  refine ⟨hcube, c, fun x hx => h.isColouring.eventually_eq fun i t ht => hx ?_,
    fun j s hs => ?_, fun v hv k s hks => ?_⟩
  · rw [hcar]
    exact ⟨K i t, mem_iUnion.2 ⟨i, mem_range_self t⟩, (h.isProjectionOf.1 i t).symm.trans ht⟩
  · obtain ⟨i, d, ρ, hd, hρ, H⟩ := Knot.Link.exists_deriv_eq_smul_of_carrier_diff_subset K
      (link fun _ => 2) isClosed_empty (by rw [hcar]; exact sdiff_subset) (notMem_empty (_ : _))
        (k := j) (u₀ := s)
    obtain ⟨t, a, ha, h1, h2⟩ := H s (by rwa [sub_self, abs_zero])
    have hsame : ∀ i' t', D i' t' = D i t → SameParam i' i t' t := fun i' t' he => by
      obtain ⟨j', s', hjs⟩ := mem_iUnion.1 (hcar.symm ▸ mem_iUnion.2 ⟨i', mem_range_self t'⟩ :
        K i' t' ∈ (link fun _ => 2).carrier)
      refine K.injective (hjs.symm.trans ((hs j' s' ?_).trans h1))
      rw [hjs, h1, ← h.isProjectionOf.1, ← h.isProjectionOf.1, he]
    have h3 : vertProj (deriv (link (fun _ => 2) j) s) = (d * a) • deriv (D i) t := by
      rw [h2, funext (h.isProjectionOf.1 i),
        deriv_vertProj_comp ((K.contDiff i).differentiable (by simp) t)]
      exact vertProjL.map_smul _ _
    have h4 : vertProj (link (fun _ => 2) j s) = D i t := by rw [h1, h.isProjectionOf.1]
    have hda : d * a ≠ 0 := mul_ne_zero (by rcases hd with rfl | rfl <;> norm_num) ha.ne'
    rw [h3, h4]
    rcases h.isColouring.hasBlackLeft_or hsame with h5 | h5
    · refine exists_ne_of_hasBlackLeft (inv_ne_zero hda) ?_
      rwa [smul_smul, inv_mul_cancel₀ hda, one_smul]
    · refine exists_ne_of_hasBlackLeft (neg_ne_zero.2 (inv_ne_zero hda)) ?_
      rwa [neg_smul, smul_smul, inv_mul_cancel₀ hda, one_smul]
  · obtain ⟨ε, hε, H⟩ := (hdir v hv k s).1 hks
    refine ⟨ε, hε, fun r hr => ?_⟩
    rw [one_smul] at H
    exact H r hr

/-- A code without crossings does not see the directions of the components. -/
theorem isMarking_reorient [IsEmpty P.Crossing] (hM : P.IsMarking o D comp par)
    (b : Fin N → Bool) : P.IsMarking o (D.reorient b) comp par := by
  have hd : IsEmpty P.Dart := inferInstance
  refine ⟨hd.elim, isEmptyElim, isEmptyElim, isEmptyElim, ?_, hd.elim, ?_⟩
  · have h := hM.2.2.2.2.1.image_eq
    rw [univ_eq_empty_iff.2 inferInstance, image_empty] at h
    rw [univ_eq_empty_iff.2 inferInstance, D.crossings_reorient, ← h]
    exact bijOn_empty _
  · rw [hM.2.2.2.2.2.2]
    refine Nat.card_congr (Equiv.subtypeEquivRight fun i => ?_)
    rw [D.crossings_reorient]
    refine ⟨fun h t => h _, fun h t => ?_⟩
    have h1 := h (PlaneDiagram.flipParam (b i) t)
    cases hb : b i <;> simpa [PlaneDiagram.reorient, PlaneDiagram.flipParam, hb] using h1

/-- **The directed cube of resolutions of a diagram**, with a chart at each crossing.  The shadows
of the charts keep away from given points that are no crossings. -/
theorem exists_directedCube (hM : P.IsMarking o D comp par) {ι : Type*} [Finite ι]
    {a : ι → EuclideanSpace ℝ (Fin 2)} (ha : ∀ e, a e ∉ D.crossings) :
    ∃ (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) N)
      (c : EuclideanSpace ℝ (Fin 2) → Bool)
      (φ : P.Crossing → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (σ : P.Crossing → ℝ) (n : (P.Crossing → ZMod 3) → ℕ)
      (link : ∀ v, Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) (n v)),
      IsColouredSystem D K c φ σ ∧ (∀ i, vertProj (φ i 0) = D (comp (i, 0)) (par (i, 0))) ∧
        (∀ e, a e ∉ closure (⋃ i, range fun q => vertProj (φ i q))) ∧
          (∀ v, (link v).carrier = smoothing K φ v) ∧
            (∀ v, (∀ i, v i ≠ 2) → ∀ k s, IsDirectedAt c φ σ (link v k) 1 s) ∧
              IsCheckerboardOriented P o link φ := by
  obtain ⟨K, c, φ, σ, h, h0, ha'⟩ := exists_isColouredSystem hM ha
  have key : ∀ v : P.Crossing → ZMod 3,
      ∃ x : Σ m, Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m,
        x.2.carrier = smoothing K φ v ∧
          ((∀ i, v i ≠ 2) → ∀ k s, IsDirectedAt c φ σ (x.2 k) 1 s) ∧
            (v = (fun _ => 2) → ∃ (D' : PlaneDiagram x.1) (comp' : P.Dart → Fin x.1)
              (par' : P.Dart → ℝ), P.IsMarking o D' comp' par' ∧ D'.IsProjectionOf x.2 ∧
                ∀ i, vertProj (φ i 0) = D' (comp' (i, 0)) (par' (i, 0))) := by
    intro v
    have hK := h.isChartSystem.isBallSystem.smoothing_self
    by_cases hv : v = fun _ => 2
    · subst hv
      rcases isEmpty_or_nonempty P.Crossing with he | ⟨⟨i⟩⟩
      · obtain ⟨b, hb⟩ := h.exists_reorient hK.symm isEmptyElim
        exact ⟨⟨N, K.reorient b⟩, (K.carrier_reorient b).trans hK.symm,
          fun _ => hb, fun _ => ⟨D.reorient b, comp, par, isMarking_reorient hM b,
            h.isProjectionOf.reorient b, isEmptyElim⟩⟩
      · exact ⟨⟨N, K⟩, hK.symm, fun h2 => absurd rfl (h2 i),
          fun _ => ⟨D, comp, par, hM, h.isProjectionOf, h0⟩⟩
    · by_cases hv2 : ∀ i, v i ≠ 2
      · obtain ⟨m, L, hL, hdir⟩ := h.exists_directed hv2
        exact ⟨⟨m, L⟩, hL, fun _ => hdir, fun h2 => absurd h2 hv⟩
      · obtain ⟨m, L, hL⟩ := h.isChartSystem.isBallSystem.exists_link v
        exact ⟨⟨m, L⟩, hL, fun h2 => absurd h2 hv2, fun h2 => absurd h2 hv⟩
  choose F hF hdir hD using key
  obtain ⟨D', comp', par', hM', hD', h0'⟩ := hD _ rfl
  exact ⟨K, c, φ, σ, fun v => (F v).1, fun v => (F v).2, h, h0, ha', hF, hdir,
    h.isCheckerboardOriented (h.isResolutionCube hF hM' hD' h0') hF hdir⟩

end FurtherProofs.SingularCube
