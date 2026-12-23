/-
Smooth closed curves that meet transversally cross.
-/
import Canon.Goldman.LoopBracket
import Canon.Lemmas.Links2.Surface.CurvePosition

/-!
# Transversal intersections of smooth curves are crossings

* `crossAt_of_linearIndependent`: two smooth simple closed curves of a surface cross at a common
  point at which their velocities are linearly independent.
-/

open Set Topology Filter
open scoped Manifold ContDiff

noncomputable section

namespace Published2.CurvePosition

/-- The plane of the charts as a product. -/
private def planeEquiv : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℝ × ℝ :=
  (EuclideanSpace.equiv (Fin 2) ℝ).trans (ContinuousLinearEquiv.finTwoArrow ℝ ℝ)

/-- Two vectors of the plane are linearly independent when their determinant does not vanish. -/
private theorem det_ne_zero {v w : EuclideanSpace ℝ (Fin 2)} (h : LinearIndependent ℝ ![v, w]) :
    (planeEquiv v).1 * (planeEquiv w).2 - (planeEquiv v).2 * (planeEquiv w).1 ≠ 0 := by
  intro h0
  have key := LinearIndependent.pair_iff.1 h
  have hz : ∀ a b : ℝ, a * (planeEquiv v).1 + b * (planeEquiv w).1 = 0 →
      a * (planeEquiv v).2 + b * (planeEquiv w).2 = 0 → a = 0 ∧ b = 0 := fun a b h1 h2 =>
    key a b (planeEquiv.injective (by
      rw [map_add, map_smul, map_smul, map_zero]
      exact Prod.ext h1 h2))
  obtain ⟨h1, h2⟩ := hz (planeEquiv w).2 (-(planeEquiv v).2) (by linarith) (by ring)
  obtain ⟨h3, h4⟩ := hz (planeEquiv w).1 (-(planeEquiv v).1) (by ring) (by linarith)
  exact one_ne_zero (hz 1 0 (by simp [neg_eq_zero.1 h4]) (by simp [neg_eq_zero.1 h2])).1

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]

/-- The preferred chart at a point, with values in the product. -/
private def planeChart (p : S) : OpenPartialHomeomorph S (ℝ × ℝ) :=
  (chartAt (EuclideanSpace ℝ (Fin 2)) p).trans planeEquiv.toHomeomorph.toOpenPartialHomeomorph

/-- In the preferred chart at one of its points a smooth closed curve has its velocity as
derivative. -/
private theorem hasStrictDerivAt_planeChart [IsManifold (𝓡 2) ∞ S]
    (α : C^∞⟮𝓡 1, Circle; 𝓡 2, S⟯) {s : Circle} {p : S} (hp : α s = p) :
    HasStrictDerivAt (fun u : ℝ => planeChart p (α (s * Circle.exp u)))
      (planeEquiv (Goldman.circleVelocity α s)) 0 := by
  subst hp
  have hsm : ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ fun u : ℝ => α (s * Circle.exp u) :=
    α.contMDiff.comp (contMDiff_const.mul contMDiff_circleExp)
  have h0 : α (s * Circle.exp 0) = α s := by simp
  have h1 : ContDiffAt ℝ ∞ (fun u : ℝ => extChartAt (𝓡 2) (α s) (α (s * Circle.exp u))) 0 :=
    (ContMDiffAt.comp (0 : ℝ) (h0 ▸ contMDiffAt_extChartAt (n := ∞)) hsm.contMDiffAt).contDiffAt
  let D : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (fun u : ℝ => α (s * Circle.exp u)) 0
  have h2 : HasFDerivAt (fun u : ℝ => extChartAt (𝓡 2) (α s) (α (s * Circle.exp u))) D 0 := by
    have := (hsm.mdifferentiableAt (by simp) (x := 0)).hasMFDerivAt.2
    rw [modelWithCornersSelf_coe, range_id, writtenInExtChartAt, h0] at this
    exact hasFDerivWithinAt_univ.1 this
  exact planeEquiv.hasStrictFDerivAt.comp_hasStrictDerivAt 0
    (h1.hasStrictDerivAt' h2.hasDerivAt (by simp))

omit [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] in
/-- In coordinates in which a simple closed curve is locally an axis, it is locally the zero set of
the other coordinate: here `i` runs along the axis, `d` is the coordinate of the axis and `c` the
other one. -/
private theorem eventually_mem_range_iff [T2Space S] {α : Circle → S} (hc : Continuous α)
    (hα : Function.Injective α) {s : Circle} {χ : OpenPartialHomeomorph S (ℝ × ℝ)}
    (hs : α s ∈ χ.source) (h0 : χ (α s) = 0) {i : ℝ → ℝ × ℝ} {c d : ℝ × ℝ → ℝ} (hd : Continuous d)
    (hd0 : d 0 = 0) (hci : ∀ u, c (i u) = 0) (hid : ∀ q, c q = 0 → i (d q) = q)
    (h : ∀ᶠ u in 𝓝 (0 : ℝ), χ (α (s * Circle.exp u)) = i u) :
    ∀ᶠ y in 𝓝 (α s), y ∈ range α ↔ c (χ y) = 0 := by
  have hu : Continuous fun u : ℝ => α (s * Circle.exp u) := by fun_prop
  have h1 : ∀ᶠ s' in 𝓝 s, c (χ (α s')) = 0 := by
    have hm : map (fun u : ℝ => s * Circle.exp u) (𝓝 0) = 𝓝 s := by
      have := ((Homeomorph.mulLeft s).isLocalHomeomorph.comp isLocalHomeomorph_circleExp).map_nhds_eq 0
      simpa [Function.comp_def] using this
    rw [← hm, eventually_map]
    filter_upwards [h] with u hu
    rw [hu, hci]
  rw [(hc.isClosedEmbedding hα).isInducing.nhds_eq_comap, eventually_comap] at h1
  have h2 : ∀ᶠ y in 𝓝 (α s), χ (α (s * Circle.exp (d (χ y)))) = i (d (χ y)) ∧
      α (s * Circle.exp (d (χ y))) ∈ χ.source := by
    have ht : Tendsto (fun y => d (χ y)) (𝓝 (α s)) (𝓝 0) := by
      have := hd.continuousAt.comp (χ.continuousAt hs)
      rwa [ContinuousAt, Function.comp_apply, h0, hd0] at this
    refine ht.eventually (h.and (hu.continuousAt.eventually (χ.open_source.mem_nhds ?_)))
    simpa using hs
  filter_upwards [h1, h2, χ.open_source.mem_nhds hs] with y hy1 hy2 hy
  refine ⟨?_, fun hy0 => ⟨_, χ.injOn hy2.2 hy (hy2.1.trans (hid _ hy0))⟩⟩
  rintro ⟨s', rfl⟩
  exact hy1 s' rfl

/-- Two smooth simple closed curves of a surface cross at a common point at which their velocities
are linearly independent. -/
theorem crossAt_of_linearIndependent [T2Space S] [IsManifold (𝓡 2) ∞ S]
    (α β : C^∞⟮𝓡 1, Circle; 𝓡 2, S⟯) (hα : Function.Injective α) (hβ : Function.Injective β)
    {s t : Circle} (h : α s = β t)
    (hli : LinearIndependent ℝ ![Goldman.circleVelocity α s, Goldman.circleVelocity β t]) :
    CrossAt (range α) (range β) (α s) := by
  set p := α s with hp
  have hps : p ∈ (planeChart p).source := by simp [planeChart]
  have hf := hasStrictDerivAt_planeChart α hp.symm
  have hg := hasStrictDerivAt_planeChart β h.symm
  set f : ℝ → ℝ × ℝ := fun u => planeChart p (α (s * Circle.exp u)) with hfdef
  set g : ℝ → ℝ × ℝ := fun u => planeChart p (β (t * Circle.exp u)) with hgdef
  have hf0 : f 0 = planeChart p p := by simp [hfdef, ← hp]
  have hg0 : g 0 = planeChart p p := by simp [hgdef, ← h]
  set u := planeEquiv (Goldman.circleVelocity α s)
  set v := planeEquiv (Goldman.circleVelocity β t)
  -- the coordinates whose axes are the two curves
  set Φ : ℝ × ℝ → ℝ × ℝ := fun q => f q.1 + g q.2 - planeChart p p with hΦ
  have hΦd : HasStrictFDerivAt Φ (Surface.planeFrame u v (det_ne_zero hli) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))
      ((0, 0) : ℝ × ℝ) := by
    have h1 : HasStrictFDerivAt (fun q : ℝ × ℝ => f q.1)
        ((ContinuousLinearMap.toSpanSingleton ℝ u).comp (ContinuousLinearMap.fst ℝ ℝ ℝ))
        ((0, 0) : ℝ × ℝ) :=
      HasStrictFDerivAt.comp (f := Prod.fst) ((0, 0) : ℝ × ℝ) hf hasStrictFDerivAt_fst
    have h2 : HasStrictFDerivAt (fun q : ℝ × ℝ => g q.2)
        ((ContinuousLinearMap.toSpanSingleton ℝ v).comp (ContinuousLinearMap.snd ℝ ℝ ℝ))
        ((0, 0) : ℝ × ℝ) :=
      HasStrictFDerivAt.comp (f := Prod.snd) ((0, 0) : ℝ × ℝ) hg hasStrictFDerivAt_snd
    rw [show (Surface.planeFrame u v (det_ne_zero hli) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) =
      (ContinuousLinearMap.toSpanSingleton ℝ u).comp (ContinuousLinearMap.fst ℝ ℝ ℝ) +
        (ContinuousLinearMap.toSpanSingleton ℝ v).comp (ContinuousLinearMap.snd ℝ ℝ ℝ) from by
      ext <;> simp [Surface.planeFrame_apply]]
    exact (h1.add h2).sub_const (planeChart p p)
  set e := hΦd.toOpenPartialHomeomorph Φ with he
  have he0 : ((0, 0) : ℝ × ℝ) ∈ e.source := hΦd.mem_toOpenPartialHomeomorph_source
  have heΦ : ∀ q, e q = Φ q := fun q => rfl
  have hep : e (0, 0) = planeChart p p := by simp [heΦ, hΦ, hf0, hg0]
  let χ := (planeChart p).trans e.symm
  have hχ : p ∈ χ.source := by
    refine ⟨hps, ?_⟩
    change planeChart p p ∈ e.target
    exact hep ▸ e.map_source he0
  have hχ0 : χ p = 0 := by
    change e.symm (planeChart p p) = 0
    rw [← hep, e.left_inv he0]
    rfl
  refine LocalCrossing.exists_crossOnce_of_chart χ hχ hχ0 ?_ ?_
  · refine eventually_mem_range_iff (i := fun u => (u, 0)) (d := Prod.fst) (c := Prod.snd)
      α.contMDiff.continuous hα hχ hχ0 continuous_fst rfl (fun _ => rfl)
      (fun q hq => Prod.ext rfl hq.symm) ?_
    have hi : Continuous fun u : ℝ => ((u, 0) : ℝ × ℝ) := by fun_prop
    filter_upwards [hi.continuousAt.eventually (e.open_source.mem_nhds he0)] with u hu
    have h1 : e (u, 0) = planeChart p (α (s * Circle.exp u)) := by simp [heΦ, hΦ, hg0, hfdef]
    change e.symm (planeChart p (α (s * Circle.exp u))) = _
    rw [← h1, e.left_inv hu]
  · rw [h] at hχ hχ0 ⊢
    refine eventually_mem_range_iff (i := fun u => (0, u)) (d := Prod.snd) (c := Prod.fst)
      β.contMDiff.continuous hβ hχ hχ0 continuous_snd rfl (fun _ => rfl)
      (fun q hq => Prod.ext hq.symm rfl) ?_
    have hi : Continuous fun u : ℝ => ((0, u) : ℝ × ℝ) := by fun_prop
    filter_upwards [hi.continuousAt.eventually (e.open_source.mem_nhds he0)] with u hu
    have h1 : e (0, u) = planeChart p (β (t * Circle.exp u)) := by simp [heΦ, hΦ, hf0, hgdef]
    change e.symm (planeChart p (β (t * Circle.exp u))) = _
    rw [← h1, e.left_inv hu]

end Published2.CurvePosition
