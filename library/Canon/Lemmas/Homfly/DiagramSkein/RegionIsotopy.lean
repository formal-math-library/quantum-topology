/-
Isotopy, in an open subset of the plane, of the diagrams along a family of links.
-/
import Canon.Lemmas.Diagram.FamilyIsotopy
import Canon.Lemmas.Homfly.DiagramSkein.Basic
import Canon.Lemmas.Manifold.AvoidCurves

/-!
# Isotopy of link diagrams in an open subset of the plane

As long as the projections of a moving link are plane diagrams with all their curves in an open
subset `U` of the plane, the diagrams are isotopic in `U`.  For the plane itself this is
`Diagram.numberedIsotopic_of_family`.  Here the diffeomorphisms that carry the curves along are cut
off inside `U`, which is possible for short times; the diagrams are then joined by finitely many
short isotopies.

## Main results

* `Homfly.IsotopicIn.refl`, `Homfly.IsotopicIn.symm`, `Homfly.IsotopicIn.trans`: isotopy in a subset
  of the plane is an equivalence relation.
* `Homfly.eventually_exists_isotopy_in`: isotopy extension with support in `U`, for short times.
* `Homfly.isotopicIn_of_family`: the diagrams of a family of links are isotopic in `U`.
-/

open Set Function Filter Topology Diagram
open scoped ContDiff Manifold

namespace Homfly

variable {U : Set (EuclideanSpace ℝ (Fin 2))} {n : ℕ} {D D' D'' : PlaneDiagram n}

/-- A diagram is isotopic to itself. -/
theorem IsotopicIn.refl (U : Set (EuclideanSpace ℝ (Fin 2))) (D : PlaneDiagram n) :
    IsotopicIn U D D :=
  ⟨fun _ => Diffeomorph.refl _ _ _, 1, fun _ => id, contDiff_snd, fun _ => rfl, fun _ _ _ => rfl,
    fun _ => isCircleReparam_id, fun _ _ => ⟨rfl, Iff.rfl⟩⟩

/-- Isotopy of diagrams is symmetric. -/
theorem IsotopicIn.symm (h : IsotopicIn U D D') : IsotopicIn U D' D := by
  obtain ⟨ψ, σ, φ, hψ, hψ0, hψU, hφ, h⟩ := h
  refine ⟨fun t => (ψ 1).symm.trans (ψ (1 - t)), σ.symm, fun i => invFun (φ (σ.symm i)), ?_,
    fun p => ?_, fun u p hp => ?_, fun i => (hφ _).invFun, fun i t => ?_⟩
  · exact hψ.comp ((contDiff_const.sub contDiff_fst).prodMk
      ((contMDiff_iff_contDiff.1 (ψ 1).symm.contMDiff).comp contDiff_snd))
  · simp
  · have h1 : (ψ 1).symm p = p := by simpa [hψU 1 p hp] using (ψ 1).symm_apply_apply p
    simp [h1, hψU _ p hp]
  · have h1 := h (σ.symm i) (invFun (φ (σ.symm i)) t)
    rw [(hφ _).apply_invFun, Equiv.apply_symm_apply] at h1
    exact ⟨by simp [← h1.1, hψ0], h1.2.symm⟩

/-- Isotopy of diagrams is transitive. -/
theorem IsotopicIn.trans (h : IsotopicIn U D D') (h' : IsotopicIn U D' D'') :
    IsotopicIn U D D'' := by
  obtain ⟨ψ, σ, φ, hψ, hψ0, hψU, hφ, h⟩ := h
  obtain ⟨θ, τ, χ, hθ, hθ0, hθU, hχ, h'⟩ := h'
  refine ⟨fun t => (ψ t).trans (θ t), σ * τ, fun i => φ (τ i) ∘ χ i,
    hθ.comp (contDiff_fst.prodMk hψ), fun p => by simp [hψ0, hθ0],
    fun u p hp => by simp [hψU u p hp, hθU u p hp], fun i => (hφ _).comp (hχ i), fun i t => ?_⟩
  exact ⟨by simpa [(h _ _).1] using (h' i t).1, (h _ _).2.trans (h' i t).2⟩

/-- **The overcrossings stay.** The projections of the links `F v` keep their double points at
constant parameters `φ v`.  Then they keep their overcrossings there. -/
theorem isOver_of_forall_eq {F : ℝ → Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    {D : ℝ → PlaneDiagram n}
    (hD : ∀ v, (D v).IsProjectionOf (F v)) {φ : ℝ → Fin n → ℝ → ℝ}
    (hφ : ∀ v i, IsCircleReparam (φ v i)) (hF : ∀ i t, Continuous fun v => F v i (φ v i t))
    (hconst : ∀ v w i j s t, D v i (φ v i s) = D v j (φ v j t) → D w i (φ w i s) = D w j (φ w j t))
    {v : ℝ} (w : ℝ) {i : Fin n} {s : ℝ} (h : (D v).IsOver i (φ v i s)) :
    (D w).IsOver i (φ w i s) := by
  obtain ⟨j, y, hy, hne⟩ := (D v).isOver_crossing h
  obtain ⟨t, rfl⟩ := (hφ v j).surjective y
  rw [sameParam_reparam_iff (hφ v)] at hne
  have hne' : ∀ x, ¬ SameParam i j (φ x i s) (φ x j t) := fun x => by
    rwa [sameParam_reparam_iff (hφ x)]
  have heq : ∀ x, D x i (φ x i s) = D x j (φ x j t) := fun x => hconst v x i j s t hy
  rw [(hD v).2 i j _ _ (heq v) (hne' v)] at h
  rw [(hD w).2 i j _ _ (heq w) (hne' w)]
  have hc : ∀ i t, Continuous fun x => F x i (φ x i t) 2 := fun i t =>
    (EuclideanSpace.proj (2 : Fin 3)).continuous.comp (hF i t)
  by_contra hw
  obtain ⟨x, hx⟩ := mem_range_of_exists_le_of_exists_ge ((hc i s).sub (hc j t))
    ⟨w, sub_nonpos.2 (not_lt.1 hw)⟩ ⟨v, (sub_pos.2 h).le⟩
  refine hne' x ((F x).injective (eq_of_vertProj_eq_of_height_eq ?_ (sub_eq_zero.1 hx)))
  rw [← (hD x).1, ← (hD x).1, heq]

/-- **Isotopy extension in an open subset of the plane.** The curves `H v` start at the diagram `D`
in the open set `U` and keep its double points.  For `v` near zero a smooth isotopy of the plane
that moves only points of `U` carries `D` onto `H v`. -/
theorem eventually_exists_isotopy_in (hU : IsOpen U) (hDU : ∀ i t, D i t ∈ U)
    {H : ℝ → Fin n → ℝ → EuclideanSpace ℝ (Fin 2)}
    (hH : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => H q.1 i q.2)
    (hper : ∀ v i, Periodic (H v i) (2 * Real.pi)) (hH0 : ∀ i t, H 0 i t = D i t)
    (hconst : ∀ v i j s t, D i s = D j t → H v i s = H v j t) :
    ∀ᶠ v in 𝓝 0, ∃ ψ : ℝ → EuclideanSpace ℝ (Fin 2) ≃ₘ[ℝ] EuclideanSpace ℝ (Fin 2),
      ContDiff ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin 2) => ψ p.1 p.2) ∧ (∀ p, ψ 0 p = p) ∧
      (∀ u, ∀ p ∉ U, ψ u p = p) ∧ ∀ i t, ψ 1 (D i t) = H v i t := by
  obtain ⟨E, hE, hED⟩ := exists_contDiff_extension_of_crossings (γ := D) D.contDiff D.periodic
    D.deriv_ne_zero (fun i j s t h hne => D.transversal h hne)
    (fun i j k s t r h h' => D.no_triple h h') (P := ℝ) (Φ := H) hH hper hconst
  obtain ⟨χ, C, hχ, hC, hCU, hχ1, hχ0⟩ := Manifold.exists_cutoff_of_isCompact
    (Knot.isCompact_iUnion_range_of_periodic (fun i => (D.contDiff i).continuous) D.periodic) hU
    (iUnion_subset fun i => range_subset_iff.2 (hDU i))
  -- the displacement, cut off
  let K : ℝ × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun p =>
    χ p.2 • (E p - E (0, p.2))
  have hK : ContDiff ℝ ∞ K :=
    (hχ.comp contDiff_snd).smul (hE.sub (hE.comp (contDiff_const.prodMk contDiff_snd)))
  have hK0 : ∀ v x, x ∉ C → K (v, x) = 0 := fun v x hx => by simp [K, hχ0 x hx]
  obtain ⟨δ, hδ, hLip⟩ := SmoothPerturbation.exists_forall_lipschitzWith hK hC hK0 (u₀ := 0)
    (fun x => by simp [K]) (c := 1 / 2) (by norm_num)
  filter_upwards [Metric.ball_mem_nhds 0 hδ] with v hv
  have hτ : ∀ s, |v * Real.smoothTransition s - 0| < δ := fun s => by
    rw [sub_zero, abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg s)]
    exact (mul_le_of_le_one_right (abs_nonneg v) (Real.smoothTransition.le_one s)).trans_lt
      (by simpa using hv)
  refine ⟨fun s => SmoothPerturbation.diffeomorph (fun x => K (v * Real.smoothTransition s, x))
    (hLip _ (hτ s)) (by norm_num) (hK.comp (contDiff_const.prodMk contDiff_id)), ?_, fun p => ?_,
    fun u p hp => ?_, fun i t => ?_⟩
  · exact contDiff_snd.add (hK.comp ((contDiff_const.mul
      (Real.smoothTransition.contDiff.comp contDiff_fst)).prodMk contDiff_snd))
  · simp [SmoothPerturbation.diffeomorph_apply, K]
  · simp [SmoothPerturbation.diffeomorph_apply, hK0 _ p fun h => hp (hCU h)]
  · have h1 : χ (D i t) = 1 := hχ1 _ (mem_iUnion.2 ⟨i, mem_range_self t⟩)
    simp [SmoothPerturbation.diffeomorph_apply, K, h1, hED, hH0]

/-- Diagrams along a family of links are isotopic in `U` to the diagram of a given time, near that
time. -/
theorem eventually_isotopicIn (hU : IsOpen U) (F : ℝ → Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
    (hF : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => F p.1 i p.2) (D : ℝ → PlaneDiagram n)
    (hD : ∀ u, (D u).IsProjectionOf (F u)) {u₀ : ℝ} (hin : ∀ i t, D u₀ i t ∈ U) :
    ∀ᶠ u in 𝓝 u₀, IsotopicIn U (D u₀) (D u) := by
  have hDF : ∀ u i t, vertProj (F u i t) = D u i t := fun u i t => ((hD u).1 i t).symm
  have hG : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => D p.1 i p.2 := fun i => by
    simpa only [comp_def, hDF] using contDiff_vertProj.comp (hF i)
  obtain ⟨δ, hδ, Φ, hΦ0, hΦ, hconst, hsmooth⟩ := exists_reparam_family (T := univ)
    (G := fun u => D u) hG (fun u => (D u).periodic) (u₀ := u₀)
    (by simpa only [hDF] using Reidemeister.isGeneric_of_isProjectionOf (hD u₀))
    (fun u _ i j s t h hne => (D u).transversal h hne)
  -- the times near `u₀`, parametrized by all real numbers
  set c : ℝ → ℝ := fun v => u₀ + δ / 2 * Real.sin v with hc_def
  have hc : ∀ v, |c v - u₀| < δ := fun v => by
    rw [hc_def, add_sub_cancel_left, abs_mul, abs_of_pos (half_pos hδ)]
    exact (mul_le_of_le_one_right (half_pos hδ).le (Real.abs_sin_le_one v)).trans_lt
      (half_lt_self hδ)
  have hc0 : c 0 = u₀ := by simp [hc_def]
  have hcs : ContDiff ℝ ∞ c := contDiff_const.add (contDiff_const.mul Real.contDiff_sin)
  have hcn : map c (𝓝 0) = 𝓝 u₀ := by
    have h : HasStrictDerivAt c (δ / 2 * Real.cos 0) 0 :=
      ((Real.hasStrictDerivAt_sin 0).const_mul (δ / 2)).const_add u₀
    rw [h.map_nhds_eq (by simpa using hδ.ne'), hc0]
  have hq : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => (c q.1, Φ (c q.1) i q.2) := fun i =>
    (hcs.comp contDiff_fst).prodMk (contDiff_iff_contDiffAt.2 fun q =>
      (hsmooth (c q.1) (mem_univ _) (hc q.1) i q.2).comp (f := fun q : ℝ × ℝ => (c q.1, q.2)) q
        ((hcs.comp contDiff_fst).prodMk contDiff_snd).contDiffAt)
  have hover : ∀ v w i s, (D (c v)).IsOver i (Φ (c v) i s) → (D (c w)).IsOver i (Φ (c w) i s) :=
    fun v w i s => isOver_of_forall_eq (F := fun v => F (c v)) (D := fun v => D (c v))
      (φ := fun v => Φ (c v)) (fun v => hD (c v)) (fun v => hΦ _ (hc v))
      (fun i t => (hF i).continuous.comp ((hq i).continuous.comp (Continuous.prodMk_left t)))
      (fun v w i j s t h => (hconst _ (hc w) i j s t).2 ((hconst _ (hc v) i j s t).1 h)) w
  simp only [← hcn, eventually_map]
  filter_upwards [eventually_exists_isotopy_in hU hin (H := fun v i t => D (c v) i (Φ (c v) i t))
    (fun i => (hG i).comp (hq i)) (fun v i t => by
      simp only [(hΦ _ (hc v) i).2.1, (D (c v)).periodic i _])
    (fun i t => by rw [hc0, hΦ0])
    (fun v i j s t h => (hconst _ (hc v) i j s t).2 h)] with v ⟨ψ, hψ, hψ0, hψU, hψ1⟩
  refine ⟨ψ, 1, fun i => invFun (Φ (c v) i), hψ, hψ0, hψU, fun i => (hΦ _ (hc v) i).invFun,
    fun i t => ?_⟩
  have h1 := hψ1 i (invFun (Φ (c v) i) t)
  have h2 := hover 0 v i (invFun (Φ (c v) i) t)
  have h3 := hover v 0 i (invFun (Φ (c v) i) t)
  rw [(hΦ _ (hc v) i).apply_invFun, hc0, hΦ0] at h2 h3
  rw [(hΦ _ (hc v) i).apply_invFun] at h1
  exact ⟨h1, h2, h3⟩

/-- **Diagrams along a family of links are isotopic.** Let `G u` be a smooth family of links whose
vertical projections at the times `u` of `[a, b]` are plane diagrams `D u` in the open subset `U` of
the plane.  Then `D a` and `D b` are isotopic in `U`. -/
theorem isotopicIn_of_family (hU : IsOpen U) (G : ℝ → Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
    (hG : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => G p.1 i p.2) {a b : ℝ} (hab : a ≤ b)
    (D : ℝ → PlaneDiagram n) (hD : ∀ u ∈ Icc a b, (D u).IsProjectionOf (G u))
    (hin : ∀ u ∈ Icc a b, ∀ i t, D u i t ∈ U) : IsotopicIn U (D a) (D b) := by
  -- the times of the interval, parametrized by all real numbers
  set τ : ℝ → ℝ := fun v => a + (b - a) * Real.smoothTransition v with hτ_def
  have hτ : ∀ v, τ v ∈ Icc a b := fun v => by
    have h := mul_nonneg (sub_nonneg.2 hab) (Real.smoothTransition.nonneg v)
    have h' := mul_le_of_le_one_right (sub_nonneg.2 hab) (Real.smoothTransition.le_one v)
    exact ⟨by simpa [hτ_def] using h, by simp only [hτ_def]; linarith⟩
  have hτs : ContDiff ℝ ∞ τ :=
    contDiff_const.add (contDiff_const.mul Real.smoothTransition.contDiff)
  have hsymm : Std.Symm fun u v => IsotopicIn U (D (τ u)) (D (τ v)) := ⟨fun _ _ h => h.symm⟩
  have h := PreconnectedSpace.induction₂ (fun u v => IsotopicIn U (D (τ u)) (D (τ v)))
    (fun u => eventually_isotopicIn hU (fun v => G (τ v))
      (fun i => (hG i).comp ((hτs.comp contDiff_fst).prodMk contDiff_snd)) (fun v => D (τ v))
      (fun v => hD _ (hτ v)) (hin _ (hτ u)))
    ⟨fun _ _ _ h h' => h.trans h'⟩ 0 1
  simpa [hτ_def] using h

end Homfly
