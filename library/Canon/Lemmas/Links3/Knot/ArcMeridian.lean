/-
The meridians of the arcs of a link seen from above: uniqueness, existence, constancy along arcs.
-/
import Canon.Published3.Knot.ArcMeridian
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
# Meridians of arcs

A link of `ℝ³` is seen from above.

* `Published3.IsArcMeridian.unique`: the meridian of the arc through a point of the link does not
  depend on the arrow under the arc nor on the way there and back.
* `Published3.exists_isArcMeridian`: every arc has a meridian, at every base point that is seen from
  above.
* `Published3.IsArcMeridian.eq_of_forall_mem_uIcc`: the meridian is the same at all points of an
  arc.

The region seen from above is contractible (`Published3.contractibleSpace_isSeenFromAbove`), so the
ways there and back do not matter; the class of the loop does not change when the arrow moves with
its ends in this region (`Published3.homotopic_of_square`); and short arrows under a strand,
transverse to it, can be moved into each other (`Published3.eventually_isSeenFromAbove`).
-/

open scoped Manifold unitInterval
open Diagram Topology

namespace Published3

variable {n : ℕ}
  {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}

theorem exists_height_bound
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) :
    ∃ H : ℝ, ∀ i t, L i t 2 < H := by
  obtain ⟨H, hH⟩ := (L.isCompact_carrier.image
    (f := fun p : EuclideanSpace ℝ (Fin 3) => p 2) (by fun_prop)).bddAbove
  refine ⟨H + 1, fun i t => ?_⟩
  have : L i t 2 ≤ H := hH ⟨L i t, Set.mem_iUnion.2 ⟨i, t, rfl⟩, rfl⟩
  linarith

/-- The region seen from above is contractible: lift it over the link. -/
theorem contractibleSpace_isSeenFromAbove
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) :
    ContractibleSpace {p // IsSeenFromAbove L p} := by
  obtain ⟨H, hH⟩ := exists_height_bound L
  -- a point is seen from above if it is higher than a visible one on the same vertical line
  have h1 : ∀ (p : EuclideanSpace ℝ (Fin 3)) (z : ℝ), IsSeenFromAbove L p → p 2 ≤ z →
      IsSeenFromAbove L !₂[p 0, p 1, z] := by
    intro p z hp hz i t h
    exact (hp i t h).trans_le hz
  have h2 : ∀ p : EuclideanSpace ℝ (Fin 3), H ≤ p 2 → IsSeenFromAbove L p :=
    fun p hp i t _ => (hH i t).trans_le hp
  let r : C({p // IsSeenFromAbove L p}, {p // IsSeenFromAbove L p}) :=
    { toFun := fun p => ⟨!₂[p.1 0, p.1 1, max (p.1 2) H], h1 p.1 _ p.2 (le_max_left _ _)⟩
      continuous_toFun := by fun_prop }
  have F1 : ContinuousMap.Homotopy (ContinuousMap.id _) r :=
    { toFun := fun x => ⟨!₂[x.2.1 0, x.2.1 1, x.2.1 2 + x.1 * (max (x.2.1 2) H - x.2.1 2)],
        h1 x.2.1 _ x.2.2 (by
          have := mul_nonneg x.1.2.1 (sub_nonneg.2 (le_max_left (x.2.1 2) H))
          linarith)⟩
      continuous_toFun := by fun_prop
      map_zero_left := fun p => by
        ext k
        fin_cases k <;> simp
      map_one_left := fun p => by
        ext k
        fin_cases k <;> simp [r] }
  have F2 : ContinuousMap.Homotopy r (ContinuousMap.const _ ⟨!₂[0, 0, H], h2 _ le_rfl⟩) :=
    { toFun := fun x => ⟨!₂[(1 - x.1) * x.2.1 0, (1 - x.1) * x.2.1 1,
          H + (1 - x.1) * (max (x.2.1 2) H - H)], h2 _ (by
          have := mul_nonneg (sub_nonneg.2 x.1.2.2) (sub_nonneg.2 (le_max_right (x.2.1 2) H))
          show H ≤ H + (1 - (x.1 : ℝ)) * (max (x.2.1 2) H - H)
          linarith)⟩
      continuous_toFun := by fun_prop
      map_zero_left := fun p => by
        ext k
        fin_cases k <;> simp [r]
      map_one_left := fun p => by
        ext k
        fin_cases k <;> simp }
  rw [contractible_iff_id_nullhomotopic]
  exact ⟨_, ⟨F1.trans F2⟩⟩

theorem IsSeenFromAbove.mem_complement {p : EuclideanSpace ℝ (Fin 3)} (h : IsSeenFromAbove L p) :
    p ∈ L.complement := by
  rw [L.mem_complement]
  rintro i t rfl
  exact lt_irrefl _ (h i t rfl)

/-- Two points that are seen from above are joined by a path in the region seen from above. -/
theorem exists_path_isSeenFromAbove {p q : L.complement} (hp : IsSeenFromAbove L p)
    (hq : IsSeenFromAbove L q) : ∃ a : Path p q, ∀ s, IsSeenFromAbove L (a s) := by
  have := contractibleSpace_isSeenFromAbove L
  let a := PathConnectedSpace.somePath (⟨p, hp⟩ : {p // IsSeenFromAbove L p}) ⟨q, hq⟩
  let ι : C({p // IsSeenFromAbove L p}, L.complement) :=
    ⟨fun p => ⟨p.1, p.2.mem_complement⟩, by fun_prop⟩
  exact ⟨a.map ι.continuous, fun s => (a s).2⟩

/-- Two paths with the same ends in the region seen from above are homotopic in the complement of
the link. -/
theorem homotopic_of_isSeenFromAbove {p q : L.complement} (a b : Path p q)
    (ha : ∀ s, IsSeenFromAbove L (a s)) (hb : ∀ s, IsSeenFromAbove L (b s)) : a.Homotopic b := by
  have := contractibleSpace_isSeenFromAbove L
  let ι : C({p // IsSeenFromAbove L p}, L.complement) :=
    ⟨fun p => ⟨p.1, p.2.mem_complement⟩, by fun_prop⟩
  have hp : IsSeenFromAbove L p := by simpa using ha 0
  have hq : IsSeenFromAbove L q := by simpa using ha 1
  let a' : Path (⟨p, hp⟩ : {p // IsSeenFromAbove L p}) ⟨q, hq⟩ :=
    { toFun := fun s => ⟨a s, ha s⟩
      continuous_toFun := by fun_prop
      source' := by simp
      target' := by simp }
  let b' : Path (⟨p, hp⟩ : {p // IsSeenFromAbove L p}) ⟨q, hq⟩ :=
    { toFun := fun s => ⟨b s, hb s⟩
      continuous_toFun := by fun_prop
      source' := by simp
      target' := by simp }
  exact (SimplyConnectedSpace.paths_homotopic a' b').map ι

/-- Two loops that consist of a middle part and of a way there and back in the region seen from
above are homotopic if one middle part can be deformed to the other with its ends in this region. -/
theorem homotopic_of_square {x p q p' q' : L.complement} (a : Path x p) (b : Path p q)
    (c : Path q x) (a' : Path x p') (b' : Path p' q') (c' : Path q' x)
    (ha : ∀ s, IsSeenFromAbove L (a s)) (hc : ∀ s, IsSeenFromAbove L (c s))
    (ha' : ∀ s, IsSeenFromAbove L (a' s)) (hc' : ∀ s, IsSeenFromAbove L (c' s))
    (F : C(I × I, L.complement)) (h0 : ∀ s, F (0, s) = b s) (h1 : ∀ s, F (1, s) = b' s)
    (hl : ∀ u, IsSeenFromAbove L (F (u, 0))) (hr : ∀ u, IsSeenFromAbove L (F (u, 1))) :
    (a.trans (b.trans c)).Homotopic (a'.trans (b'.trans c')) := by
  obtain rfl : F (0, 0) = p := by rw [h0, b.source]
  obtain rfl : F (0, 1) = q := by rw [h0, b.target]
  obtain rfl : F (1, 0) = p' := by rw [h1, b'.source]
  obtain rfl : F (1, 1) = q' := by rw [h1, b'.target]
  let l : Path (F (0, 0)) (F (1, 0)) :=
    { toFun := fun u => F (u, 0)
      continuous_toFun := by fun_prop
      source' := rfl
      target' := rfl }
  let r : Path (F (0, 1)) (F (1, 1)) :=
    { toFun := fun u => F (u, 1)
      continuous_toFun := by fun_prop
      source' := rfl
      target' := rfl }
  have key : (b.trans r).Homotopic (l.trans b') := by
    let f : C(I, L.complement) := ⟨fun s => F (0, s), by fun_prop⟩
    let g : C(I, L.complement) := ⟨fun s => F (1, s), by fun_prop⟩
    let H : f.Homotopy g :=
      { toFun := F
        continuous_toFun := F.continuous
        map_zero_left := fun _ => rfl
        map_one_left := fun _ => rfl }
    have h := Path.Homotopic.map_trans_evalAt H Path.id
    have e1 : Path.id.map (map_continuous f) = b := Path.ext (funext h0)
    have e2 : Path.id.map (map_continuous g) = b' := Path.ext (funext h1)
    rw [e1, e2] at h
    exact h
  have hal : (a.trans l).Homotopic a' := by
    refine homotopic_of_isSeenFromAbove _ _ (fun s => ?_) ha'
    rw [Path.trans_apply]
    split_ifs
    · exact ha _
    · exact hl _
  have hrc : (r.trans c').Homotopic c := by
    refine homotopic_of_isSeenFromAbove _ _ (fun s => ?_) hc
    rw [Path.trans_apply]
    split_ifs
    · exact hr _
    · exact hc' _
  rw [← Path.Homotopic.Quotient.eq] at key hal hrc ⊢
  simp only [Path.Homotopic.Quotient.mk_trans] at key hal hrc ⊢
  rw [← hrc, ← hal, ← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk b), key]
  simp only [Path.Homotopic.Quotient.trans_assoc]

/-- The velocity of a component of a link is periodic. -/
theorem periodic_deriv (i : Fin n) : Function.Periodic (deriv (L i)) (2 * Real.pi) := fun s => by
  rw [← deriv_comp_add_const]
  exact congrArg (fun f => deriv f s) (funext (L.periodic i))

/-- A component of a link in `ℝ³` has a velocity at every parameter. -/
theorem hasDerivAt_link (i : Fin n) (s : ℝ) : HasDerivAt (L i) (deriv (L i) s) s :=
  ((L.contDiff i).differentiable (by simp) s).hasDerivAt

/-- The velocity of the vertical projection of a component of a link is the projection of the
velocity. -/
theorem deriv_vertProj_link (i : Fin n) (s : ℝ) :
    deriv (fun r => vertProj (L i r)) s = vertProj (deriv (L i) s) := by
  let P : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := vertProj
      map_add' := fun p q => by ext k; fin_cases k <;> simp [vertProj]
      map_smul' := fun c p => by ext k; fin_cases k <;> simp [vertProj] }
  exact (P.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_link i s)).deriv

/-- The determinant of the horizontal velocity of a component with a fixed vector is the derivative
of a function of the parameter. -/
theorem hasDerivAt_planeDet (i : Fin n) (d : EuclideanSpace ℝ (Fin 3)) (s : ℝ) :
    HasDerivAt (fun r => planeDet (vertProj (L i r)) (vertProj d))
      (planeDet (vertProj (deriv (L i) s)) (vertProj d)) s := by
  have h := hasDerivAt_link (L := L) i s
  have hk (k : Fin 3) : HasDerivAt (fun r => L i r k) (deriv (L i) s k) s :=
    (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt s h
  simpa [planeDet, vertProj] using ((hk 0).mul_const (d 1)).fun_sub ((hk 1).mul_const (d 0))

/-- Near a strand the vertical projection is injective, and its other points are not reached in a
direction `D` transverse to the strand. -/
theorem eventually_eq_of_vertProj_eq {K : Type*} [TopologicalSpace K] {i j : Fin n} {t : K → ℝ}
    {D : K → EuclideanSpace ℝ (Fin 3)} (ht : Continuous t) (hD : Continuous D)
    (hdet : ∀ u, 0 < planeDet (vertProj (deriv (L i) (t u))) (vertProj (D u))) {u₀ : K} {s₀ : ℝ}
    (hP : L j s₀ = L i (t u₀)) :
    ∀ᶠ z : K × ℝ in 𝓝 (u₀, s₀), ∀ r : ℝ,
      vertProj (L j z.2) = vertProj (L i (t z.1) + r • D z.1) → L j z.2 = L i (t z.1) := by
  obtain ⟨rfl, k, hk⟩ := L.injective hP
  -- near the strand the determinant with `D u` is an increasing function of the parameter
  have hG : Continuous fun z : ℝ × K =>
      planeDet (vertProj (deriv (L j) z.1)) (vertProj (D z.2)) := by
    have := (L.contDiff j).continuous_deriv (by simp)
    unfold planeDet vertProj
    fun_prop
  have hs₀ : t u₀ + k * (2 * Real.pi) = s₀ := by linarith
  have hpos : 0 < planeDet (vertProj (deriv (L j) s₀)) (vertProj (D u₀)) := by
    rw [← hs₀, (periodic_deriv j).int_mul k (t u₀)]
    exact hdet u₀
  obtain ⟨V, hV, U, hU, hVU⟩ := mem_nhds_prod_iff.1
    ((hG.tendsto (s₀, u₀)).eventually (lt_mem_nhds hpos))
  obtain ⟨ε, hε, hεV⟩ := Metric.mem_nhds_iff.1 hV
  have hmono (u : K) (hu : u ∈ U) : StrictMonoOn
      (fun r => planeDet (vertProj (L j r)) (vertProj (D u))) (Metric.ball s₀ ε) := by
    refine strictMonoOn_of_deriv_pos (convex_ball s₀ ε)
      (fun r _ => (hasDerivAt_planeDet j (D u) r).continuousAt.continuousWithinAt) fun r hr => ?_
    rw [(hasDerivAt_planeDet j (D u) r).deriv]
    exact hVU (Set.mk_mem_prod (hεV (interior_subset hr)) hu)
  have e1 : ∀ᶠ z : K × ℝ in 𝓝 (u₀, s₀), z.2 ∈ Metric.ball s₀ ε :=
    continuous_snd.continuousAt.eventually (Metric.ball_mem_nhds _ hε)
  have e2 : ∀ᶠ z : K × ℝ in 𝓝 (u₀, s₀), z.1 ∈ U := continuous_fst.continuousAt.eventually hU
  have e3 : ∀ᶠ z : K × ℝ in 𝓝 (u₀, s₀), t z.1 + k * (2 * Real.pi) ∈ Metric.ball s₀ ε :=
    (show Continuous fun z : K × ℝ => t z.1 + k * (2 * Real.pi) by
      fun_prop).continuousAt.eventually (hs₀ ▸ Metric.ball_mem_nhds _ hε)
  filter_upwards [e1, e2, e3] with ⟨u, s⟩ h1 h2 h3 r hz
  have hper : L j (t u + k * (2 * Real.pi)) = L j (t u) := (L.periodic j).int_mul k (t u)
  have c0 : L j s 0 = L j (t u) 0 + r * D u 0 := by
    simpa [vertProj] using congrArg (fun p => p 0) hz
  have c1 : L j s 1 = L j (t u) 1 + r * D u 1 := by
    simpa [vertProj] using congrArg (fun p => p 1) hz
  have hs : s = t u + k * (2 * Real.pi) := by
    refine (hmono u h2).injOn h1 h3 ?_
    simp only [planeDet, vertProj, hper, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [c0, c1]
    ring
  rw [hs, hper]

/-- A property of all points of a link near a compact set of parameters. -/
theorem eventually_forall_link {K : Type*} [TopologicalSpace K] [CompactSpace K]
    {P : ℝ → K → Fin n → ℝ → Prop}
    (hP : ∀ r u j s s', L j s = L j s' → P r u j s → P r u j s')
    (h : ∀ u₀ j, ∀ s₀ : ℝ, ∀ᶠ z : (ℝ × K) × ℝ in 𝓝 ((0, u₀), s₀), P z.1.1 z.1.2 j z.2) :
    ∀ᶠ r in 𝓝 (0 : ℝ), ∀ u j s, P r u j s := by
  have h1 : ∀ u₀ : K, ∀ᶠ z : ℝ × K in 𝓝 (0, u₀), ∀ j, ∀ s ∈ Set.Icc 0 (2 * Real.pi),
      P z.1 z.2 j s := fun u₀ => Filter.eventually_all.2 fun j =>
    isCompact_Icc.eventually_forall_of_forall_eventually fun s₀ _ => h u₀ j s₀
  have h2 := isCompact_univ.eventually_forall_of_forall_eventually (x₀ := (0 : ℝ))
    (P := fun r u => ∀ j, ∀ s ∈ Set.Icc 0 (2 * Real.pi), P r u j s) fun u₀ _ => h1 u₀
  filter_upwards [h2] with r hr u j s
  obtain ⟨s', hs', he⟩ := (L.periodic j).exists_mem_Ico₀ Real.two_pi_pos s
  exact hP r u j s' s he.symm (hr u (Set.mem_univ u) j s' (Set.Ico_subset_Icc_self hs'))

/-- Short arrows under a strand, transverse to it and depending continuously on a parameter `u`:
their points other than the one under the strand are seen from above. -/
theorem eventually_isSeenFromAbove {K : Type*} [TopologicalSpace K] [CompactSpace K] (i : Fin n)
    {t : K → ℝ} {B D : K → EuclideanSpace ℝ (Fin 3)} (ht : Continuous t) (hB : Continuous B)
    (hD : Continuous D) (hproj : ∀ u, vertProj (B u) = vertProj (L i (t u)))
    (honly : ∀ u j s, vertProj (L j s) = vertProj (B u) → B u 2 ≤ L j s 2 → L j s = L i (t u))
    (hdet : ∀ u, 0 < planeDet (vertProj (deriv (L i) (t u))) (vertProj (D u))) :
    ∀ᶠ r in 𝓝 (0 : ℝ), ∀ u, r ≠ 0 → IsSeenFromAbove L (B u + r • D u) := by
  have hv : Continuous vertProj := by unfold vertProj; fun_prop
  have hLc : ∀ k, Continuous (L k) := fun k => (L.contDiff k).continuous
  suffices h : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ u j s, r ≠ 0 → vertProj (L j s) = vertProj (B u + r • D u) →
      L j s 2 < (B u + r • D u) 2 by
    filter_upwards [h] with r hr u hr0 j s using hr u j s hr0
  refine eventually_forall_link (L := L) (fun r u j s s' he h => by rwa [← he]) fun u₀ j s₀ => ?_
  have hz0 : B u₀ + (0 : ℝ) • D u₀ = B u₀ := by simp
  by_cases hP : L j s₀ = L i (t u₀)
  · have hc : Filter.Tendsto (fun z : (ℝ × K) × ℝ => (z.1.2, z.2)) (𝓝 ((0, u₀), s₀))
        (𝓝 (u₀, s₀)) := (show Continuous fun z : (ℝ × K) × ℝ => (z.1.2, z.2) by fun_prop).tendsto _
    filter_upwards [hc.eventually (eventually_eq_of_vertProj_eq ht hD hdet hP)] with
      ⟨⟨r, u⟩, s⟩ h1 hr hz
    exfalso
    simp only at h1 hr hz
    have b0 : B u 0 = L i (t u) 0 := congrArg (fun p => p 0) (hproj u)
    have b1 : B u 1 = L i (t u) 1 := congrArg (fun p => p 1) (hproj u)
    have h2 : L j s = L i (t u) := h1 r (hz.trans (by
      ext k
      fin_cases k <;> simp [vertProj, b0, b1]))
    rw [h2] at hz
    have c0 : L i (t u) 0 = B u 0 + r * D u 0 := by
      simpa [vertProj] using congrArg (fun p => p 0) hz
    have c1 : L i (t u) 1 = B u 1 + r * D u 1 := by
      simpa [vertProj] using congrArg (fun p => p 1) hz
    have d0 : D u 0 = 0 := (mul_eq_zero.1 (by linarith : r * D u 0 = 0)).resolve_left hr
    have d1 : D u 1 = 0 := (mul_eq_zero.1 (by linarith : r * D u 1 = 0)).resolve_left hr
    have := hdet u
    simp [planeDet, vertProj, d0, d1] at this
  · by_cases hvp : vertProj (L j s₀) = vertProj (B u₀)
    · have hlt : L j s₀ 2 < B u₀ 2 := by
        by_contra hle
        exact hP (honly u₀ j s₀ hvp (not_lt.1 hle))
      have h1 : Filter.Tendsto (fun z : (ℝ × K) × ℝ => L j z.2 2) (𝓝 ((0, u₀), s₀))
          (𝓝 (L j s₀ 2)) :=
        (show Continuous fun z : (ℝ × K) × ℝ => L j z.2 2 by fun_prop).tendsto _
      have h2 : Filter.Tendsto (fun z : (ℝ × K) × ℝ => (B z.1.2 + z.1.1 • D z.1.2) 2)
          (𝓝 ((0, u₀), s₀)) (𝓝 ((B u₀ + (0 : ℝ) • D u₀) 2)) :=
        (show Continuous fun z : (ℝ × K) × ℝ => (B z.1.2 + z.1.1 • D z.1.2) 2 by
          fun_prop).tendsto _
      rw [hz0] at h2
      filter_upwards [h1.eventually_lt h2 hlt] with z hz _ _ using hz
    · have h1 : ContinuousAt (fun z : (ℝ × K) × ℝ => vertProj (L j z.2)) ((0, u₀), s₀) :=
        (show Continuous fun z : (ℝ × K) × ℝ => vertProj (L j z.2) by fun_prop).continuousAt
      have h2 : ContinuousAt (fun z : (ℝ × K) × ℝ => vertProj (B z.1.2 + z.1.1 • D z.1.2))
          ((0, u₀), s₀) :=
        (show Continuous fun z : (ℝ × K) × ℝ => vertProj (B z.1.2 + z.1.1 • D z.1.2) by
          fun_prop).continuousAt
      have h3 := (h1.ne_iff_eventually_ne h2).1 (by simpa only [hz0] using hvp)
      filter_upwards [h3] with z hz _ hz'
      exact absurd hz' hz

/-- The horizontal vector that points to the left of a vector `v`, seen from above. -/
def leftNormal (v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) := !₂[-v 1, v 0, 0]

/-- The left normal of a vector that is not vertical points to its left. -/
theorem planeDet_leftNormal_pos {v : EuclideanSpace ℝ (Fin 3)} (hv : vertProj v ≠ 0) :
    0 < planeDet (vertProj v) (vertProj (leftNormal v)) := by
  have h : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
    by_contra! h
    exact hv (by ext k; fin_cases k <;> simp [vertProj, h.1, h.2])
  have h2 : planeDet (vertProj v) (vertProj (leftNormal v)) = v 0 ^ 2 + v 1 ^ 2 := by
    simp [planeDet, vertProj, leftNormal]
    ring
  rw [h2]
  rcases h with h | h
  · have := sq_pos_of_ne_zero h
    positivity
  · have := sq_pos_of_ne_zero h
    positivity

/-- Under a strand with no other point of the link on it or above it, the points at a small depth
have no other point of the link above them. -/
theorem eventually_eq_of_above {K : Type*} [TopologicalSpace K] [CompactSpace K] (i : Fin n)
    {t : K → ℝ} (ht : Continuous t) (hreg : ∀ u, vertProj (deriv (L i) (t u)) ≠ 0)
    (htop : ∀ u j s, vertProj (L j s) = vertProj (L i (t u)) → L i (t u) 2 ≤ L j s 2 →
      L j s = L i (t u)) :
    ∀ᶠ h in 𝓝 (0 : ℝ), ∀ u j s, vertProj (L j s) = vertProj (L i (t u)) →
      L i (t u) 2 - h ≤ L j s 2 → L j s = L i (t u) := by
  have hv : Continuous vertProj := by unfold vertProj; fun_prop
  have hLc : ∀ k, Continuous (L k) := fun k => (L.contDiff k).continuous
  refine eventually_forall_link (L := L) (fun r u j s s' he h => by rwa [← he]) fun u₀ j s₀ => ?_
  by_cases hP : L j s₀ = L i (t u₀)
  · have hc : Filter.Tendsto (fun z : (ℝ × K) × ℝ => (z.1.2, z.2)) (𝓝 ((0, u₀), s₀))
        (𝓝 (u₀, s₀)) := (show Continuous fun z : (ℝ × K) × ℝ => (z.1.2, z.2) by fun_prop).tendsto _
    have hD : Continuous fun u => leftNormal (deriv (L i) (t u)) := by
      have := (L.contDiff i).continuous_deriv (by simp)
      unfold leftNormal
      fun_prop
    filter_upwards [hc.eventually (eventually_eq_of_vertProj_eq ht hD
      (fun u => planeDet_leftNormal_pos (hreg u)) hP)] with ⟨⟨r, u⟩, s⟩ h1 hz _
    exact h1 0 (by simpa using hz)
  · by_cases hvp : vertProj (L j s₀) = vertProj (L i (t u₀))
    · have hlt : L j s₀ 2 < L i (t u₀) 2 - 0 := by
        by_contra hle
        exact hP (htop u₀ j s₀ hvp (by simpa using hle))
      have h1 : Filter.Tendsto (fun z : (ℝ × K) × ℝ => L j z.2 2) (𝓝 ((0, u₀), s₀))
          (𝓝 (L j s₀ 2)) :=
        (show Continuous fun z : (ℝ × K) × ℝ => L j z.2 2 by fun_prop).tendsto _
      have h2 : Filter.Tendsto (fun z : (ℝ × K) × ℝ => L i (t z.1.2) 2 - z.1.1)
          (𝓝 ((0, u₀), s₀)) (𝓝 (L i (t u₀) 2 - 0)) :=
        (show Continuous fun z : (ℝ × K) × ℝ => L i (t z.1.2) 2 - z.1.1 by fun_prop).tendsto _
      filter_upwards [h1.eventually_lt h2 hlt] with z hz _ hle
      exact absurd hz (not_lt.2 hle)
    · have h1 : ContinuousAt (fun z : (ℝ × K) × ℝ => vertProj (L j z.2)) ((0, u₀), s₀) :=
        (show Continuous fun z : (ℝ × K) × ℝ => vertProj (L j z.2) by fun_prop).continuousAt
      have h2 : ContinuousAt (fun z : (ℝ × K) × ℝ => vertProj (L i (t z.1.2))) ((0, u₀), s₀) :=
        (show Continuous fun z : (ℝ × K) × ℝ => vertProj (L i (t z.1.2)) by fun_prop).continuousAt
      filter_upwards [(h1.ne_iff_eventually_ne h2).1 hvp] with z hz hz'
      exact absurd hz' hz

/-- The middle part of a loop: the element `g` is the class of a loop that runs along the straight
arrow from `B - r D` to `B + r D`, and outside of it in the region seen from above. -/
def IsArrowClass (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (B D : EuclideanSpace ℝ (Fin 3)) (r : ℝ) {x : L.complement}
    (g : FundamentalGroup L.complement x) : Prop :=
  ∃ (p q : L.complement) (a : Path x p) (b : Path p q) (c : Path q x),
    (∀ s, IsSeenFromAbove L (a s)) ∧ (∀ s, IsSeenFromAbove L (c s)) ∧
    (∀ s : I, (b s : EuclideanSpace ℝ (Fin 3)) = B + ((2 * s - 1) * r) • D) ∧
    g = FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (a.trans (b.trans c)))

/-- Arrows of a continuous family under a strand have one class when they are short. -/
theorem eventually_eq_of_isArrowClass (i : Fin n) {t : I → ℝ} {B D : I → EuclideanSpace ℝ (Fin 3)}
    (ht : Continuous t) (hB : Continuous B) (hD : Continuous D)
    (hproj : ∀ u, vertProj (B u) = vertProj (L i (t u))) (hlow : ∀ u, B u 2 < L i (t u) 2)
    (honly : ∀ u j s, vertProj (L j s) = vertProj (B u) → B u 2 ≤ L j s 2 → L j s = L i (t u))
    (hdet : ∀ u, 0 < planeDet (vertProj (deriv (L i) (t u))) (vertProj (D u)))
    {x : L.complement} (g g' : FundamentalGroup L.complement x) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), IsArrowClass L (B 0) (D 0) r g → IsArrowClass L (B 1) (D 1) r g' →
      g = g' := by
  have h := eventually_isSeenFromAbove i ht hB hD hproj honly hdet
  obtain ⟨ε, hε, hεr⟩ := Metric.eventually_nhds_iff.1 h
  filter_upwards [Ioo_mem_nhdsGT hε] with r hr
  have hseen : ∀ u : I, ∀ s : I, (s : ℝ) ≠ 1 / 2 →
      IsSeenFromAbove L (B u + ((2 * (s : ℝ) - 1) * r) • D u) := by
    intro u s hs
    refine hεr ?_ u (mul_ne_zero (fun h0 => hs (by linarith)) hr.1.ne')
    rw [Real.dist_eq, sub_zero, abs_mul, abs_of_pos hr.1]
    have : |2 * (s : ℝ) - 1| ≤ 1 := abs_le.2 ⟨by linarith [s.2.1], by linarith [s.2.2]⟩
    calc |2 * (s : ℝ) - 1| * r ≤ 1 * r := by gcongr; exact hr.1.le
      _ < ε := by linarith [hr.2]
  have hmem : ∀ u : I, ∀ s : I, B u + ((2 * (s : ℝ) - 1) * r) • D u ∈ L.complement := by
    intro u s
    by_cases hs : (s : ℝ) = 1 / 2
    · rw [hs, L.mem_complement]
      intro j v hv
      have hv' : L j v = B u := by simpa using hv
      have h1 := honly u j v (by rw [hv']) (by rw [hv'])
      have h2 := hlow u
      rw [← h1, hv'] at h2
      exact lt_irrefl _ h2
    · exact (hseen u s hs).mem_complement
  rintro ⟨p, q, a, b, c, ha, hc, hb, rfl⟩ ⟨p', q', a', b', c', ha', hc', hb', rfl⟩
  refine congrArg FundamentalGroup.fromPath (Path.Homotopic.Quotient.eq.2 ?_)
  refine homotopic_of_square a b c a' b' c' ha hc ha' hc'
    ⟨fun z => ⟨B z.1 + ((2 * (z.2 : ℝ) - 1) * r) • D z.1, hmem z.1 z.2⟩, by fun_prop⟩
    (fun s => Subtype.ext (hb s).symm) (fun s => Subtype.ext (hb' s).symm)
    (fun u => hseen u 0 (by norm_num)) (fun u => hseen u 1 (by norm_num))

/-- The meridian of an arc is the class of every short piece of its arrow around the point under the
strand. -/
theorem IsArcMeridian.exists_isArrowClass {i : Fin n} {t : ℝ} {x : L.complement}
    {g : FundamentalGroup L.complement x} (h : IsArcMeridian L i t g) :
    ∃ B D : EuclideanSpace ℝ (Fin 3), vertProj B = vertProj (L i t) ∧ B 2 < L i t 2 ∧
      (∀ j s, vertProj (L j s) = vertProj B → B 2 ≤ L j s 2 → L j s = L i t) ∧
      0 < planeDet (vertProj (deriv (L i) t)) (vertProj D) ∧
      ∀ᶠ r in 𝓝[>] (0 : ℝ), IsArrowClass L B D r g := by
  obtain ⟨p, q, a, b, c, ha, hc, hb, ⟨⟨s₀, hs₀, hB, hlow⟩, honly, hdet⟩, rfl⟩ := h
  refine ⟨_, _, hB, hlow, honly s₀ ⟨hs₀.1.le, hs₀.2.le⟩, hdet, ?_⟩
  -- the points of the arrow other than the one under the strand are seen from above
  have hseen : ∀ s ∈ Set.Icc (0 : ℝ) 1, s ≠ s₀ →
      IsSeenFromAbove L (AffineMap.lineMap (p : EuclideanSpace ℝ (Fin 3)) q s) := by
    intro s hs hne j v hv
    by_contra hle
    have h1 := honly s hs j v hv (not_lt.1 hle)
    rw [h1, ← hB] at hv
    have h0 : (q.1 0 - p.1 0) = 0 := by
      have := congrArg (fun z => z 0) hv
      simp only [vertProj, AffineMap.lineMap_apply] at this
      simp at this
      exact this.resolve_left hne.symm
    have h1 : (q.1 1 - p.1 1) = 0 := by
      have := congrArg (fun z => z 1) hv
      simp only [vertProj, AffineMap.lineMap_apply] at this
      simp at this
      exact this.resolve_left hne.symm
    simp [planeDet, vertProj, h0, h1] at hdet
  filter_upwards [Ioo_mem_nhdsGT (lt_min hs₀.1 (sub_pos.2 hs₀.2))] with r hr
  have hr1 : r < s₀ := hr.2.trans_le (min_le_left _ _)
  have hr2 : r < 1 - s₀ := hr.2.trans_le (min_le_right _ _)
  have hr0 : 0 < r := hr.1
  have hmem : ∀ u s : I, (1 - (u : ℝ)) * s + u * (s₀ + (2 * s - 1) * r) ∈ I := by
    intro u s
    have h1 : s₀ + (2 * (s : ℝ) - 1) * r ∈ I :=
      ⟨by nlinarith [s.2.1, s.2.2], by nlinarith [s.2.1, s.2.2]⟩
    exact (convex_Icc (0 : ℝ) 1) s.2 h1 (sub_nonneg.2 u.2.2) u.2.1 (by ring)
  let F : C(I × I, L.complement) :=
    ⟨fun z => b ⟨(1 - (z.1 : ℝ)) * z.2 + z.1 * (s₀ + (2 * z.2 - 1) * r), hmem z.1 z.2⟩, by fun_prop⟩
  have hF : ∀ u s : I, (F (u, s) : EuclideanSpace ℝ (Fin 3)) =
      AffineMap.lineMap (p : EuclideanSpace ℝ (Fin 3)) q
        ((1 - (u : ℝ)) * s + u * (s₀ + (2 * s - 1) * r)) := fun u s => hb _
  have hl : ∀ u, IsSeenFromAbove L (F (u, 0)) := by
    intro u
    rw [hF]
    refine hseen _ (hmem u 0) (ne_of_lt ?_)
    simp only [Set.Icc.coe_zero]
    nlinarith [u.2.1, u.2.2]
  have hr : ∀ u, IsSeenFromAbove L (F (u, 1)) := by
    intro u
    rw [hF]
    refine hseen _ (hmem u 1) (ne_of_gt ?_)
    simp only [Set.Icc.coe_one]
    nlinarith [u.2.1, u.2.2]
  have h0 : ∀ s, F (0, s) = b s := fun s => congrArg b (Subtype.ext (by simp))
  let l : Path p (F (1, 0)) :=
    { toFun := fun u => F (u, 0)
      continuous_toFun := by fun_prop
      source' := by rw [h0, b.source]
      target' := rfl }
  let c' : Path (F (1, 1)) q :=
    { toFun := fun u => F (σ u, 1)
      continuous_toFun := by fun_prop
      source' := by simp
      target' := by rw [unitInterval.symm_one, h0, b.target] }
  let b' : Path (F (1, 0)) (F (1, 1)) :=
    { toFun := fun s => F (1, s)
      continuous_toFun := by fun_prop
      source' := rfl
      target' := rfl }
  have ha' : ∀ s, IsSeenFromAbove L ((a.trans l) s) := by
    intro s
    rw [Path.trans_apply]
    split_ifs
    · exact ha _
    · exact hl _
  have hc' : ∀ s, IsSeenFromAbove L ((c'.trans c) s) := by
    intro s
    rw [Path.trans_apply]
    split_ifs
    · exact hr _
    · exact hc _
  refine ⟨_, _, a.trans l, b', c'.trans c, ha', hc', fun s => ?_, ?_⟩
  · change (F (1, s) : EuclideanSpace ℝ (Fin 3)) = _
    rw [hF]
    simp only [Set.Icc.coe_one, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
    module
  · exact congrArg FundamentalGroup.fromPath (Path.Homotopic.Quotient.eq.2
      (homotopic_of_square a b c _ b' _ ha hc ha' hc' F h0 (fun _ => rfl) hl hr))

/-- **The meridian of an arc is unique**: two meridians of the arc through a point of the link, at
the same base point, are equal. -/
theorem IsArcMeridian.unique {i : Fin n} {t : ℝ} {x : L.complement}
    {g g' : FundamentalGroup L.complement x} (h : IsArcMeridian L i t g)
    (h' : IsArcMeridian L i t g') : g = g' := by
  obtain ⟨B, D, hB, hlow, honly, hdet, hg⟩ := h.exists_isArrowClass
  obtain ⟨B', D', hB', hlow', honly', hdet', hg'⟩ := h'.exists_isArrowClass
  have hpB (k : Fin 2) : vertProj B k = vertProj (L i t) k := by rw [hB]
  have hpB' (k : Fin 2) : vertProj B' k = vertProj (L i t) k := by rw [hB']
  have b0 : B 0 = L i t 0 := hpB 0
  have b1 : B 1 = L i t 1 := hpB 1
  have b0' : B' 0 = L i t 0 := hpB' 0
  have b1' : B' 1 = L i t 1 := hpB' 1
  have hp : ∀ u : I, vertProj ((1 - (u : ℝ)) • B + (u : ℝ) • B') = vertProj (L i t) := by
    intro u
    ext k
    fin_cases k
    · simp [vertProj, b0, b0']
      ring
    · simp [vertProj, b1, b1']
      ring
  have key := eventually_eq_of_isArrowClass i (t := fun _ => t)
    (B := fun u => (1 - (u : ℝ)) • B + (u : ℝ) • B')
    (D := fun u => (1 - (u : ℝ)) • D + (u : ℝ) • D') continuous_const (by fun_prop) (by fun_prop)
    hp (fun u => ?_) (fun u j s hs hle => ?_) (fun u => ?_) g g'
  · obtain ⟨r, h1, h2, h3⟩ := (hg.and (hg'.and key)).exists
    exact h3 (by simpa using h1) (by simpa using h2)
  · exact convex_Iio (L i t 2) hlow hlow' (sub_nonneg.2 u.2.2) u.2.1 (sub_add_cancel _ _)
  · rw [hp u] at hs
    rcases le_total (B 2) (B' 2) with h1 | h1
    · exact honly j s (hs.trans hB.symm) (le_trans (convex_Ici (B 2) (Set.mem_Ici.2 le_rfl) h1
        (sub_nonneg.2 u.2.2) u.2.1 (sub_add_cancel _ _)) hle)
    · exact honly' j s (hs.trans hB'.symm) (le_trans (convex_Ici (B' 2) h1 (Set.mem_Ici.2 le_rfl)
        (sub_nonneg.2 u.2.2) u.2.1 (sub_add_cancel _ _)) hle)
  · have h1 := convex_Ioi (0 : ℝ) hdet hdet' (sub_nonneg.2 u.2.2) u.2.1 (sub_add_cancel _ _)
    refine lt_of_lt_of_eq h1 ?_
    simp [planeDet, vertProj]
    ring

/-- Over a continuous family of points under a strand, short arrows give meridians of the arc. -/
theorem eventually_exists_isArrowClass (i : Fin n) {t : I → ℝ}
    {B D : I → EuclideanSpace ℝ (Fin 3)} (ht : Continuous t) (hB : Continuous B) (hD : Continuous D)
    (hproj : ∀ u, vertProj (B u) = vertProj (L i (t u))) (hlow : ∀ u, B u 2 < L i (t u) 2)
    (honly : ∀ u j s, vertProj (L j s) = vertProj (B u) → B u 2 ≤ L j s 2 → L j s = L i (t u))
    (hdet : ∀ u, 0 < planeDet (vertProj (deriv (L i) (t u))) (vertProj (D u)))
    {x : L.complement} (hx : IsSeenFromAbove L x) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ u, ∃ g : FundamentalGroup L.complement x,
      IsArrowClass L (B u) (D u) r g ∧ IsArcMeridian L i (t u) g := by
  obtain ⟨ε, hε, hεr⟩ := Metric.eventually_nhds_iff.1
    (eventually_isSeenFromAbove i ht hB hD hproj honly hdet)
  filter_upwards [Ioo_mem_nhdsGT hε] with r hr u
  have hr0 : 0 < r := hr.1
  have hseen : ∀ s ∈ Set.Icc (0 : ℝ) 1, s ≠ 1 / 2 →
      IsSeenFromAbove L (B u + ((2 * s - 1) * r) • D u) := by
    intro s hs hs2
    refine hεr ?_ u (mul_ne_zero (fun h0 => hs2 (by linarith)) hr.1.ne')
    rw [Real.dist_eq, sub_zero, abs_mul, abs_of_pos hr.1]
    have : |2 * s - 1| ≤ 1 := abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩
    calc |2 * s - 1| * r ≤ 1 * r := by gcongr
      _ < ε := by linarith [hr.2]
  have hmem : ∀ s : I, B u + ((2 * (s : ℝ) - 1) * r) • D u ∈ L.complement := by
    intro s
    by_cases hs : (s : ℝ) = 1 / 2
    · rw [hs, L.mem_complement]
      intro j v hv
      have hv' : L j v = B u := by simpa using hv
      have h1 := honly u j v (by rw [hv']) (by rw [hv'])
      have h2 := hlow u
      rw [← h1, hv'] at h2
      exact lt_irrefl _ h2
    · exact (hseen s s.2 hs).mem_complement
  -- the arrow
  let b : C(I, L.complement) := ⟨fun s => ⟨_, hmem s⟩, by fun_prop⟩
  have hb0 : IsSeenFromAbove L (b 0) := hseen 0 ⟨le_rfl, zero_le_one⟩ (by norm_num)
  have hb1 : IsSeenFromAbove L (b 1) := hseen 1 ⟨zero_le_one, le_rfl⟩ (by norm_num)
  -- the way there and the way back
  obtain ⟨a, ha⟩ := exists_path_isSeenFromAbove hx hb0
  obtain ⟨c, hc⟩ := exists_path_isSeenFromAbove hb1 hx
  let b' : Path (b 0) (b 1) := ⟨b, rfl, rfl⟩
  have hline : ∀ s : ℝ, AffineMap.lineMap (b 0 : EuclideanSpace ℝ (Fin 3)) (b 1) s =
      B u + ((2 * s - 1) * r) • D u := by
    intro s
    simp only [b, ContinuousMap.coe_mk, Set.Icc.coe_zero, Set.Icc.coe_one, AffineMap.lineMap_apply,
      vsub_eq_sub, vadd_eq_add]
    module
  refine ⟨_, ⟨_, _, a, b', c, ha, hc, fun s => rfl, rfl⟩, _, _, a, b', c, ha, hc,
    fun s => (hline s).symm, ⟨⟨1 / 2, by norm_num, ?_, ?_⟩, fun s hs j v hv hle => ?_, ?_⟩, rfl⟩
  · rw [hline]
    simpa using hproj u
  · rw [hline]
    simpa using hlow u
  · rw [hline] at hv hle
    by_cases hs2 : s = 1 / 2
    · rw [hs2] at hv hle
      exact honly u j v (by simpa using hv) (by simpa using hle)
    · exact absurd (hseen s hs hs2 j v hv) (not_lt.2 hle)
  · have h1 : (b 1 : EuclideanSpace ℝ (Fin 3)) - b 0 = (2 * r) • D u := by
      simp only [b, ContinuousMap.coe_mk, Set.Icc.coe_zero, Set.Icc.coe_one]
      module
    rw [h1]
    have h2 : planeDet (vertProj (deriv (L i) (t u))) (vertProj ((2 * r) • D u)) =
        2 * r * planeDet (vertProj (deriv (L i) (t u))) (vertProj (D u)) := by
      simp [planeDet, vertProj]
      ring
    rw [h2]
    exact mul_pos (by positivity) (hdet u)

/-- **The meridian is constant along an arc.**  Let no point of a strand between two parameters lie
under another point of the link, and let the strand be nowhere vertical there.  Then the meridians
of the arc through the two points are equal. -/
theorem IsArcMeridian.eq_of_forall_mem_uIcc {i : Fin n} {t₁ t₂ : ℝ}
    (hreg : ∀ t ∈ Set.uIcc t₁ t₂, vertProj (deriv (L i) t) ≠ 0)
    (htop : ∀ t ∈ Set.uIcc t₁ t₂, ∀ j s, vertProj (L j s) = vertProj (L i t) → L i t 2 ≤ L j s 2 →
      L j s = L i t) {x : L.complement} {g₁ g₂ : FundamentalGroup L.complement x}
    (h₁ : IsArcMeridian L i t₁ g₁) (h₂ : IsArcMeridian L i t₂ g₂) : g₁ = g₂ := by
  have hx : IsSeenFromAbove L x := by
    obtain ⟨p, q, a, b, c, ha, -⟩ := h₁
    simpa using ha 0
  let t : I → ℝ := fun u => AffineMap.lineMap t₁ t₂ (u : ℝ)
  have ht : Continuous t := by
    simp only [t, AffineMap.lineMap_apply]
    fun_prop
  have hmem : ∀ u, t u ∈ Set.uIcc t₁ t₂ := fun u => by
    rw [← segment_eq_uIcc, segment_eq_image_lineMap]
    exact ⟨u, u.2, rfl⟩
  obtain ⟨h, hh0, hh⟩ := ((eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0)).and
    ((eventually_eq_of_above i ht (fun u => hreg _ (hmem u)) fun u => htop _ (hmem u)).filter_mono
      nhdsWithin_le_nhds)).exists
  have hL := (L.contDiff i).continuous
  have hL' := (L.contDiff i).continuous_deriv (by simp)
  let B : I → EuclideanSpace ℝ (Fin 3) := fun u => L i (t u) - !₂[0, 0, h]
  let D : I → EuclideanSpace ℝ (Fin 3) := fun u => leftNormal (deriv (L i) (t u))
  have hB : Continuous B := by fun_prop
  have hD : Continuous D := by
    simp only [D, leftNormal]
    fun_prop
  have hproj : ∀ u, vertProj (B u) = vertProj (L i (t u)) := fun u => by simp [B, vertProj]
  have hlow : ∀ u, B u 2 < L i (t u) 2 := fun u => by simpa [B] using hh0
  have honly : ∀ u j s, vertProj (L j s) = vertProj (B u) → B u 2 ≤ L j s 2 →
      L j s = L i (t u) := fun u j s h1 h2 => hh u j s (h1.trans (hproj u)) (by simpa [B] using h2)
  have hdet : ∀ u, 0 < planeDet (vertProj (deriv (L i) (t u))) (vertProj (D u)) :=
    fun u => planeDet_leftNormal_pos (hreg _ (hmem u))
  obtain ⟨r, h3, h4⟩ := ((eventually_exists_isArrowClass i ht hB hD hproj hlow honly hdet hx).and
    (eventually_eq_of_isArrowClass i ht hB hD hproj hlow honly hdet g₁ g₂)).exists
  obtain ⟨g, hg, hg'⟩ := h3 0
  obtain ⟨g', hg2, hg2'⟩ := h3 1
  have e1 : t 0 = t₁ := by simp [t]
  have e2 : t 1 = t₂ := by simp [t]
  rw [e1] at hg'
  rw [e2] at hg2'
  rw [← hg'.unique h₁, ← hg2'.unique h₂] at h4 ⊢
  exact h4 hg hg2

/-- **Every arc has a meridian.**  If no other point of the link lies on or above the point `L i t`,
and the strand is not vertical there, the arc through this point has a meridian at every base point
that is seen from above. -/
theorem exists_isArcMeridian {i : Fin n} {t : ℝ} (hreg : vertProj (deriv (L i) t) ≠ 0)
    (htop : ∀ j s, vertProj (L j s) = vertProj (L i t) → L i t 2 ≤ L j s 2 → L j s = L i t)
    {x : L.complement} (hx : IsSeenFromAbove L x) :
    ∃ g : FundamentalGroup L.complement x, IsArcMeridian L i t g := by
  obtain ⟨h, hh0, hh⟩ := ((eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0)).and
    ((eventually_eq_of_above (K := I) i (continuous_const (y := t)) (fun _ => hreg)
      fun _ => htop).filter_mono nhdsWithin_le_nhds)).exists
  have hproj : vertProj (L i t - !₂[0, 0, h]) = vertProj (L i t) := by simp [vertProj]
  obtain ⟨r, h3⟩ := (eventually_exists_isArrowClass i (t := fun _ => t)
    (B := fun _ => L i t - !₂[0, 0, h]) (D := fun _ => leftNormal (deriv (L i) t))
    continuous_const continuous_const continuous_const (fun _ => hproj)
    (fun _ => by simpa using hh0)
    (fun u j s h1 h2 => hh u j s (h1.trans hproj) (by simpa using h2))
    (fun _ => planeDet_leftNormal_pos hreg) hx).exists
  obtain ⟨g, -, hg⟩ := h3 0
  exact ⟨g, hg⟩

end Published3
