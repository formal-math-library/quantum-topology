/-
Homotopic transverse fields along a link are turned into each other by an isotopy fixing the link.
-/
import Canon.Lemmas.Knot.TubeCoordinates
import Canon.Lemmas.Knot.TubeExistence
import Canon.Lemmas.Lasagna.Twist.Reduction.Extension
import Canon.Lemmas.Manifold.FieldTurn

/-!
# Homotopic framings

Two smooth fields along a link of `ℝ³` which are joined by a continuous path of fields that are
nowhere tangent to the link are taken into each other by an isotopy of space which fixes the link
and is supported near it: the disc coordinate of a tube has the link for its zero set, and the path
may be chosen smooth.

## Main result

* `Knot.Link.exists_supportedFamily_turning`: the isotopy.
-/

open Set Function Filter
open scoped ContDiff Topology Manifold

noncomputable section

namespace Knot

/-- The space. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

variable {n : ℕ} {L : Link (𝓡 3) (R3) n}

namespace Tube

variable (T : Tube L)

/-- The disc coordinate of all components together. -/
private def coord (x : R3) : ℂ :=
  ∑ i, T.discCoordE i x

private theorem eventually_coord (i : Fin n) (p : ℝ × ℂ) :
    T.coord =ᶠ[𝓝 (T i p)] T.discCoordE i := by
  filter_upwards [(T.isOpen_range i).mem_nhds (mem_range_self p)] with x hx
  obtain ⟨q, rfl⟩ := hx
  refine Finset.sum_eq_single i (fun j _ hj => ?_) fun h => absurd (Finset.mem_univ i) h
  refine dif_neg ?_
  rintro ⟨r, hr⟩
  exact hj (T.injective (s := r.1) (w := r.2) (t := q.1) (w' := q.2) hr).1

private theorem fderiv_coord (i : Fin n) (p v : ℝ × ℂ) :
    fderiv ℝ T.coord (T i p) (fderiv ℝ (T i) p v) = v.2 := by
  rw [(T.eventually_coord i p).fderiv_eq, T.fderiv_discCoordE_apply]

private theorem contDiffOn_coord : ContDiffOn ℝ ∞ T.coord (⋃ i, range (T i)) := fun x hx => by
  obtain ⟨i, p, rfl⟩ := mem_iUnion.1 hx
  exact (((T.contDiffOn_discCoordE i).contDiffAt
    ((T.isOpen_range i).mem_nhds (mem_range_self p))).congr_of_eventuallyEq
      (T.eventually_coord i p)).contDiffWithinAt

/-- The differential of the disc coordinate has no kernel but the direction of the link. -/
private theorem fderiv_coord_ne_zero (i : Fin n) (t : ℝ) {v : R3}
    (hv : ∀ a : ℝ, v ≠ a • deriv (L i) t) : fderiv ℝ T.coord (L i t) v ≠ 0 := by
  obtain ⟨⟨a, w⟩, rfl⟩ : ∃ u, fderiv ℝ (T i) (t, 0) u = v := by
    have h := (T.mfderiv_self_bijective i (t, 0)).2 v
    rwa [mfderiv_eq_fderiv] at h
  rw [← T.core i t, T.fderiv_coord]
  rintro rfl
  refine hv a ?_
  have h : HasDerivAt (fun s : ℝ => T i (s, 0)) (fderiv ℝ (T i) (t, 0) ((1 : ℝ), (0 : ℂ))) t :=
    (((T.contDiff_apply i).differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id t).prodMk (hasDerivAt_const t (0 : ℂ)))
  rw [show (fun s : ℝ => T i (s, 0)) = L i from funext (T.core i)] at h
  rw [h.deriv, ← map_smul]
  simp

end Tube

/-- **Homotopic framings are turned into each other** by an isotopy which fixes the link. -/
theorem Link.exists_supportedFamily_turning {O : Set R3} (hO : IsOpen O) (hLO : L.carrier ⊆ O)
    {V₀ V₁ : R3 → R3} (hV₀ : ContDiff ℝ ∞ V₀) (hV₁ : ContDiff ℝ ∞ V₁) {N : ℝ → R3 → R3}
    (hN : ContinuousOn (uncurry N) (Icc (0 : ℝ) 1 ×ˢ L.carrier)) (h₀ : EqOn (N 0) V₀ L.carrier)
    (h₁ : EqOn (N 1) V₁ L.carrier)
    (hne : ∀ s ∈ Icc (0 : ℝ) 1, ∀ i t (a : ℝ), N s (L i t) ≠ a • deriv (L i) t) :
    ∃ Θ : ℝ → R3 → R3, Manifold.IsSupportedFamily O Θ ∧ (∀ t, ∀ x ∈ L.carrier, Θ t x = x) ∧
      ∀ x ∈ L.carrier, fderiv ℝ (Θ 1) x (V₀ x) = V₁ x := by
  obtain ⟨T⟩ := Tube.nonempty L
  have hTs := T.contDiff_apply
  have hP := L.isCompact_carrier
  have hW : IsOpen (⋃ i, range (T i)) := isOpen_iUnion T.isOpen_range
  have hmem : ∀ x ∈ L.carrier, ∃ i t, L i t = x := fun x hx => by
    simpa [Link.carrier] using hx
  have hPW : L.carrier ⊆ ⋃ i, range (T i) := fun x hx => by
    obtain ⟨i, t, rfl⟩ := hmem x hx
    exact mem_iUnion.2 ⟨i, (t, 0), T.core i t⟩
  have hA : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ L.carrier, fderiv ℝ T.coord x (N s x) ≠ 0 :=
    fun s hs x hx => by
      obtain ⟨i, t, rfl⟩ := hmem x hx
      exact T.fderiv_coord_ne_zero i t (hne s hs i t)
  have hAc : ContinuousOn (fderiv ℝ T.coord) L.carrier :=
    (T.contDiffOn_coord.continuousOn_fderiv_of_isOpen hW (by simp)).mono hPW
  -- the dual fields
  have hdual : ∀ w : ℂ, ∃ ν : R3 → R3, ContDiff ℝ ∞ ν ∧
      ∀ x ∈ L.carrier, fderiv ℝ T.coord x (ν x) = w := fun w => by
    obtain ⟨ν, hν, h⟩ := Lasagna.exists_contDiff_extension (c := fun i => L i)
      (V := fun i t => fderiv ℝ (T i) (t, 0) (0, w))
      (fun i => contMDiff_iff_contDiff.1 (L.contMDiff i)) L.periodic L.deriv_ne_zero
      (fun i j s t h => L.injective h) (fun i => (((hTs i).fderiv_right le_rfl).comp
        (contDiff_id.prodMk contDiff_const)).clm_apply contDiff_const)
      fun i t => by
        have h : (fun p : ℝ × ℂ => T i (p + (2 * Real.pi, 0))) = T i := funext fun p => by
          rw [← T.periodic i p.1 p.2]
          exact congrArg (T i) (Prod.ext rfl (add_zero _))
        have h' := fderiv_comp_add_right (𝕜 := ℝ) (f := T i) (x := (t, 0)) (2 * Real.pi, 0)
        rw [h] at h'
        simp only [h', Prod.mk_add_mk, add_zero]
    refine ⟨ν, hν, fun x hx => ?_⟩
    obtain ⟨i, t, rfl⟩ := hmem x hx
    rw [h, ← T.core i t, T.fderiv_coord]
  obtain ⟨ν₁, hν₁, h1⟩ := hdual 1
  obtain ⟨ν₂, hν₂, h2⟩ := hdual Complex.I
  -- the path is made smooth
  set K : Set (ℝ × R3) := Icc (0 : ℝ) 1 ×ˢ L.carrier with hK
  have hKc : IsClosed K := isClosed_Icc.prod hP.isClosed
  let C : ℝ × R3 → Set R3 := fun q =>
    {w | q ∈ K → ‖fderiv ℝ T.coord q.2 w - fderiv ℝ T.coord q.2 (N q.1 q.2)‖ <
      ‖fderiv ℝ T.coord q.2 (N q.1 q.2)‖ ∧ (q.1 = 0 → w = V₀ q.2) ∧ (q.1 = 1 → w = V₁ q.2)}
  have hC : ∀ q, Convex ℝ (C q) := fun q w hw w' hw' a b ha hb hab hq => by
    obtain ⟨⟨e1, e2, e3⟩, f1, f2, f3⟩ := And.intro (hw hq) (hw' hq)
    refine ⟨?_, fun e => by rw [e2 e, f2 e, ← add_smul, hab, one_smul],
      fun e => by rw [e3 e, f3 e, ← add_smul, hab, one_smul]⟩
    rw [map_add, map_smul, map_smul]
    exact mem_ball_iff_norm.1 (convex_ball _ _ (mem_ball_iff_norm.2 e1) (mem_ball_iff_norm.2 f1)
      ha hb hab)
  have hnear : ∀ q ∈ K, ∀ g : ℝ × R3 → R3, Continuous g → g q = N q.1 q.2 → ∀ᶠ r in 𝓝 q, r ∈ K →
        ‖fderiv ℝ T.coord r.2 (g r) - fderiv ℝ T.coord r.2 (N r.1 r.2)‖ <
          ‖fderiv ℝ T.coord r.2 (N r.1 r.2)‖ := fun q hq g hg e => by
    have hs : ContinuousOn (fun r => fderiv ℝ T.coord r.2) K :=
      hAc.comp continuousOn_snd fun r hr => hr.2
    refine eventually_nhdsWithin_iff.1 (((hs.clm_apply hg.continuousOn).sub
      (hs.clm_apply hN)).norm.continuousWithinAt hq |>.eventually_lt
        ((hs.clm_apply hN).norm.continuousWithinAt hq) ?_)
    show ‖fderiv ℝ T.coord q.2 (g q) - fderiv ℝ T.coord q.2 (N q.1 q.2)‖ < _
    rw [e, sub_self, norm_zero]
    exact norm_pos_iff.2 (hA _ hq.1 _ hq.2)
  obtain ⟨N', hN'⟩ := exists_contMDiffMap_forall_mem_convex_of_local 𝓘(ℝ, ℝ × R3)
    (n := ⊤) hC fun q => by
      by_cases hq : q ∈ K
      · have hs : ∀ g : ℝ × R3 → R3, ContDiff ℝ ∞ g →
            (∀ᶠ r in 𝓝 q, g r ∈ C r) → ∃ U ∈ 𝓝 q, ∃ g : ℝ × R3 → R3,
              ContMDiffOn 𝓘(ℝ, ℝ × R3) 𝓘(ℝ, R3) ∞ g U ∧ ∀ y ∈ U, g y ∈ C y := fun g hg h =>
          ⟨_, h, g, hg.contMDiff.contMDiffOn, fun _ => id⟩
        rcases eq_or_ne q.1 0 with e | e
        · refine hs (fun r => V₀ r.2) (hV₀.comp contDiff_snd) ?_
          filter_upwards [hnear q hq _ (hV₀.continuous.comp continuous_snd)
              (by rw [e]; exact (h₀ hq.2).symm),
            continuous_fst.continuousAt.eventually_ne (e.trans_ne zero_ne_one)] with r hr hr1 hrK
          exact ⟨hr hrK, fun _ => rfl, fun h => absurd h hr1⟩
        rcases eq_or_ne q.1 1 with e' | e'
        · refine hs (fun r => V₁ r.2) (hV₁.comp contDiff_snd) ?_
          filter_upwards [hnear q hq _ (hV₁.continuous.comp continuous_snd)
              (by rw [e']; exact (h₁ hq.2).symm),
            continuous_fst.continuousAt.eventually_ne e] with r hr hr1 hrK
          exact ⟨hr hrK, fun h => absurd h hr1, fun _ => rfl⟩
        · refine hs (fun _ => N q.1 q.2) contDiff_const ?_
          filter_upwards [hnear q hq _ continuous_const rfl,
            continuous_fst.continuousAt.eventually_ne e,
            continuous_fst.continuousAt.eventually_ne e'] with r hr hr1 hr2 hrK
          exact ⟨hr hrK, fun h => absurd h hr1, fun h => absurd h hr2⟩
      · exact ⟨Kᶜ, hKc.isOpen_compl.mem_nhds hq, 0, contMDiffOn_const, fun r hr h => absurd h hr⟩
  have hN's : ContDiff ℝ ∞ N' := N'.contMDiff.contDiff
  have hd : ∀ x ∈ L.carrier, HasFDerivAt T.coord (fderiv ℝ T.coord x) x := fun x hx =>
    ((T.contDiffOn_coord.contDiffAt (hW.mem_nhds (hPW hx))).differentiableAt (by simp)).hasFDerivAt
  have hre : ∀ x ∈ L.carrier, ∀ v, fderiv ℝ (fun x => (T.coord x).re) x v =
      (fderiv ℝ T.coord x v).re := fun x hx v =>
    DFunLike.congr_fun (Complex.reCLM.hasFDerivAt.comp x (hd x hx)).fderiv v
  have him : ∀ x ∈ L.carrier, ∀ v, fderiv ℝ (fun x => (T.coord x).im) x v =
      (fderiv ℝ T.coord x v).im := fun x hx v =>
    DFunLike.congr_fun (Complex.imCLM.hasFDerivAt.comp x (hd x hx)).fderiv v
  obtain ⟨Θ, hΘ, hfix, hd⟩ := Manifold.exists_supportedFamily_turning hO hP hLO hW hPW
    (F₁ := fun x => (T.coord x).re) (F₂ := fun x => (T.coord x).im)
    (Complex.reCLM.contDiff.comp_contDiffOn T.contDiffOn_coord)
    (Complex.imCLM.contDiff.comp_contDiffOn T.contDiffOn_coord)
    hν₁.contDiffOn hν₂.contDiffOn (fun x hx => by
      obtain ⟨i, t, rfl⟩ := hmem x hx
      rw [← T.core i t, (T.eventually_coord i (t, 0)).eq_of_nhds, T.discCoordE_apply]
      exact ⟨rfl, rfl⟩)
    (fun x hx => by rw [hre x hx, him x hx, h1 x hx]; simp)
    (fun x hx => by rw [hre x hx, him x hx, h2 x hx]; simp) (N := fun s x => N' (s, x))
    hN's.contDiffOn fun s hs x hx => by
      rw [hre x hx, him x hx]
      by_contra! h
      have h0 : fderiv ℝ T.coord x (N' (s, x)) = 0 := Complex.ext h.1 h.2
      have := (hN' (s, x) ⟨hs, hx⟩).1
      rw [h0, zero_sub, norm_neg] at this
      exact lt_irrefl _ this
  refine ⟨Θ, hΘ, hfix, fun x hx => ?_⟩
  rw [← (hN' (0, x) ⟨⟨le_rfl, zero_le_one⟩, hx⟩).2.1 rfl,
    ← (hN' (1, x) ⟨⟨zero_le_one, le_rfl⟩, hx⟩).2.2 rfl]
  exact hd x hx

end Knot

end
