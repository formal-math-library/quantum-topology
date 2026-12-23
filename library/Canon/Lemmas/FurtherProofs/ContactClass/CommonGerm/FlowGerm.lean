/-
Two flows across a common hypersurface are carried to one another near a compact piece of it.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.CommonGerm.GermIsotopy

/-!
# Common germs of two flows

Two smooth flows `H`, `H'` of a closed manifold cross the zero set of a function `u` from the
negative to the positive side along a compact piece `A` of it, and `u` is the time along `H'`.
Then an isotopy with support near `A`, which fixes the points of the zero set near `A`, carries
the short pieces of the orbits of `H'` through these points to those of `H`.

The germ of the isotopy is `x ↦ H (s u(x)) (H' (-s u(x)) x)`.

## Main results

* `Manifold.exists_isotopy_flow_eq`: the isotopy.
-/

open Set Filter Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

omit [T2Space M] [IsManifold 𝓘(ℝ, E) ∞ M] in
/-- The germ that carries one flow to another has bijective differentials. -/
theorem bijective_mfderiv_flowGerm {H H' : ℝ → M → M}
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ fun p : ℝ × M => H p.1 p.2)
    (hH' : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ fun p : ℝ × M => H' p.1 p.2)
    (hH0 : ∀ x, H 0 x = x) (hH'0 : ∀ x, H' 0 x = x) {u : M → ℝ} {x : M}
    (hu : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) u x) (hux : u x = 0)
    (hu' : HasDerivAt (fun t => u (H' t x)) 1 0) {k : ℝ} (hk : 0 < k)
    (huH : HasDerivAt (fun t => u (H t x)) k 0) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    Bijective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun y => H (s * u y) (H' (-(s * u y)) y)) x) := by
  set I := 𝓘(ℝ, E)
  set J := 𝓘(ℝ, ℝ).prod I
  have hHx : ∀ K : ℝ → M → M, ContMDiff J I ∞ (fun p : ℝ × M => K p.1 p.2) → ∀ y t,
      MDifferentiableAt 𝓘(ℝ, ℝ) I (fun a => K a y) t := fun K hK y t =>
    (hK.comp (contMDiff_id.prodMk contMDiff_const)).mdifferentiableAt (by simp)
  let d : E →L[ℝ] ℝ := mfderiv I 𝓘(ℝ, ℝ) u x
  -- the derivative of `u` along a curve through the point
  have hdc : ∀ {c : ℝ → M}, MDifferentiableAt 𝓘(ℝ, ℝ) I c 0 → c 0 = x → ∀ {r : ℝ},
      HasDerivAt (fun t => u (c t)) r 0 → d (mfderiv 𝓘(ℝ, ℝ) I c 0 (1 : ℝ)) = r := by
    rintro c hc rfl r hr
    have h1 := hu.hasMFDerivAt.comp 0 hc.hasMFDerivAt
    have h2 := hasMFDerivAt_unique h1 hr.hasFDerivAt.hasMFDerivAt
    have h3 := congrArg (fun L : ℝ →L[ℝ] ℝ => L 1) h2
    exact h3.trans (by simp)
  let v : E := mfderiv 𝓘(ℝ, ℝ) I (fun a => H a x) 0 (1 : ℝ)
  let v' : E := mfderiv 𝓘(ℝ, ℝ) I (fun a => H' a x) 0 (1 : ℝ)
  have hv : d v = k := hdc (hHx H hH x 0) (hH0 x) huH
  have hv' : d v' = 1 := hdc (hHx H' hH' x 0) (hH'0 x) hu'
  -- the germ as a composition
  let K : ℝ × (ℝ × M) → M := fun p => H p.1 (H' p.2.1 p.2.2)
  have hK : ContMDiff (𝓘(ℝ, ℝ).prod J) I ∞ K :=
    hH.comp (contMDiff_fst.prodMk (hH'.comp contMDiff_snd))
  let m : M → ℝ × (ℝ × M) := fun y => (s * u y, (-(s * u y), y))
  have hmx : m x = (0, (0, x)) := by simp [m, hux]
  have hsu : HasMFDerivAt I 𝓘(ℝ, ℝ) (fun y => s * u y) x (s • d) :=
    (hu.hasMFDerivAt.const_smul s :)
  have hm : HasMFDerivAt I (𝓘(ℝ, ℝ).prod J) m x
      ((s • d).prod ((-(s • d)).prod (ContinuousLinearMap.id ℝ E))) :=
    hsu.prodMk (hsu.neg.prodMk (hasMFDerivAt_id x))
  have hD : ∀ w : E, mfderiv I I (fun y => H (s * u y) (H' (-(s * u y)) y)) x w =
      (s * d w) • v + (-(s * d w) • v' + w) := by
    intro w
    have h1 : HasMFDerivAt (𝓘(ℝ, ℝ).prod J) I K (m x)
        (mfderiv (𝓘(ℝ, ℝ).prod J) I K (0, (0, x))) := by
      rw [hmx]
      exact (hK.mdifferentiableAt (by simp)).hasMFDerivAt
    have h2 := congrArg (fun L : E →L[ℝ] E => L w) (h1.comp x hm).mfderiv
    refine h2.trans ((mfderiv_prod_eq_add_apply (hK.mdifferentiableAt (by simp))).trans ?_)
    have e1 : (fun a => K (a, (0, x))) = fun a => H a x := funext fun a => by simp [K, hH'0]
    have e2 : (fun q : ℝ × M => K (0, q)) = fun q => H' q.1 q.2 := funext fun q => by simp [K, hH0]
    have hlin : ∀ (L : ℝ →L[ℝ] E) (c : ℝ), L c = c • L 1 := fun L c => by
      rw [← map_smul, smul_eq_mul, mul_one]
    refine congrArg₂ (· + ·) ?_ ?_
    · show (mfderiv 𝓘(ℝ, ℝ) I (fun a => K (a, (0, x))) 0 : ℝ →L[ℝ] E) (s * d w) = _
      rw [e1]
      exact hlin _ _
    · show (mfderiv J I (fun q : ℝ × M => K (0, q)) (0, x) : ℝ × E →L[ℝ] E) (-(s * d w), w) = _
      rw [e2]
      refine (mfderiv_prod_eq_add_apply (hH'.mdifferentiableAt (by simp))).trans
        (congrArg₂ (· + ·) (hlin _ _) ?_)
      have e3 : (fun y : M => H' 0 y) = id := funext hH'0
      show (mfderiv I I (fun y : M => H' 0 y) x : E →L[ℝ] E) w = w
      rw [e3, mfderiv_id]
      rfl
  let D : E →L[ℝ] E := mfderiv I I (fun y => H (s * u y) (H' (-(s * u y)) y)) x
  have hinj : Injective D := (injective_iff_map_eq_zero D).2 fun w hw => by
    have h1 : (s * d w) • v + (-(s * d w) • v' + w) = 0 := (hD w).symm.trans hw
    have h2 := congrArg d h1
    simp only [map_add, map_smul, hv, hv', smul_eq_mul, map_zero] at h2
    have h3 : d w * ((1 - s) + s * k) = 0 := by linarith
    have h4 : 0 < (1 - s) + s * k := by
      rcases hs.2.lt_or_eq with h | h
      · nlinarith [hs.1, mul_nonneg hs.1 hk.le]
      · rw [h]
        linarith
    have h5 : d w = 0 := (mul_eq_zero.1 h3).resolve_right h4.ne'
    simpa [h5] using h1
  exact ⟨hinj, LinearMap.surjective_of_injective (f := D.toLinearMap) hinj⟩

omit [FiniteDimensional ℝ E] [T2Space M] [IsManifold 𝓘(ℝ, E) ∞ M] in
/-- If two functions have the same sign near a point, and one is the time along the flow `H`
through the point, the other the time along the flow `H'` near it, then the other function grows
along `H` at a positive rate. -/
theorem deriv_pos_of_sign_eq {H H' : ℝ → M → M}
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ fun p : ℝ × M => H p.1 p.2)
    (hH' : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ fun p : ℝ × M => H' p.1 p.2)
    (hH0 : ∀ x, H 0 x = x) (hH'0 : ∀ x, H' 0 x = x) {u v : M → ℝ} {x : M}
    (hu : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) u x) (hv : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) v x)
    (hux : u x = 0) (hvH : ∀ᶠ t in 𝓝 (0 : ℝ), v (H t x) = t)
    (huH' : ∀ᶠ p in 𝓝 ((0 : ℝ), x), u (H' p.1 p.2) = u p.2 + p.1)
    (hsign : ∀ᶠ y in 𝓝 x, SignType.sign (u y) = SignType.sign (v y)) :
    0 < deriv (fun t => u (H t x)) 0 := by
  set I := 𝓘(ℝ, E)
  set J := 𝓘(ℝ, ℝ).prod I
  have hHx : HasMFDerivAt 𝓘(ℝ, ℝ) I (fun a => H a x) 0 (mfderiv 𝓘(ℝ, ℝ) I (fun a => H a x) 0) :=
    ((hH.comp (contMDiff_id.prodMk contMDiff_const)).mdifferentiableAt (by simp)).hasMFDerivAt
  have hHt : Tendsto (fun t => H t x) (𝓝 0) (𝓝 x) := by
    simpa only [hH0] using hHx.continuousAt.tendsto
  let g : ℝ → ℝ := fun t => u (H t x)
  have hg : HasDerivAt g (deriv g 0) 0 := by
    have hu' : MDifferentiableAt I 𝓘(ℝ, ℝ) u (H 0 x) := by rwa [hH0]
    exact (mdifferentiableAt_iff_differentiableAt.1
      (hu'.comp 0 hHx.mdifferentiableAt)).hasDerivAt
  have hg0 : g 0 = 0 := by simp [g, hH0, hux]
  have hsg : ∀ᶠ t in 𝓝 (0 : ℝ), SignType.sign (g t) = SignType.sign t := by
    filter_upwards [hHt.eventually hsign, hvH] with t ht ht' using ht.trans (congrArg _ ht')
  have hnn : 0 ≤ deriv g 0 := by
    refine ge_of_tendsto (hasDerivAt_iff_tendsto_slope.1 hg) ?_
    filter_upwards [nhdsWithin_le_nhds hsg] with t ht
    rw [slope_def_field, hg0, sub_zero, sub_zero]
    rcases lt_trichotomy t 0 with h | rfl | h
    · rw [sign_neg h, sign_eq_neg_one_iff] at ht
      exact div_nonneg_of_nonpos ht.le h.le
    · simp
    · rw [sign_pos h, sign_eq_one_iff] at ht
      exact div_nonneg ht.le h.le
  refine hnn.lt_of_ne fun h0 => ?_
  -- otherwise the orbit of `H`, projected along `H'`, is a curve of zeros with the same velocity
  rw [← h0] at hg
  let c : ℝ → M := fun t => H' (-g t) (H t x)
  have hm : HasMFDerivAt 𝓘(ℝ, ℝ) J (fun t => (-g t, H t x)) 0
      ((-ContinuousLinearMap.toSpanSingleton ℝ (0 : ℝ)).prod
        (mfderiv 𝓘(ℝ, ℝ) I (fun a => H a x) 0)) :=
    (hg.hasFDerivAt.hasMFDerivAt.neg).prodMk hHx
  have hm0 : (-g 0, H 0 x) = (0, x) := by simp [hg0, hH0]
  have hc : HasMFDerivAt 𝓘(ℝ, ℝ) I c 0 (mfderiv 𝓘(ℝ, ℝ) I (fun a => H a x) 0) := by
    have h1 : HasMFDerivAt J I (fun p : ℝ × M => H' p.1 p.2) (-g 0, H 0 x)
        (mfderiv J I (fun p : ℝ × M => H' p.1 p.2) (0, x)) := by
      rw [hm0]
      exact (hH'.mdifferentiableAt (by simp)).hasMFDerivAt
    refine (h1.comp 0 hm).congr_mfderiv (ContinuousLinearMap.ext_ring ?_)
    let w : E := mfderiv 𝓘(ℝ, ℝ) I (fun a => H a x) 0 (1 : ℝ)
    have h2 : (mfderiv J I (fun p : ℝ × M => H' p.1 p.2) (0, x) : ℝ × E →L[ℝ] E) (0, w) = w := by
      refine (mfderiv_prod_eq_add_apply (hH'.mdifferentiableAt (by simp))).trans ?_
      have e3 : (fun y : M => H' 0 y) = id := funext hH'0
      show (mfderiv 𝓘(ℝ, ℝ) I (fun a => H' a x) 0 : ℝ →L[ℝ] E) 0 +
        (mfderiv I I (fun y : M => H' 0 y) x : E →L[ℝ] E) w = w
      rw [e3, mfderiv_id, map_zero, zero_add]
      rfl
    refine Eq.trans ?_ h2
    refine congrArg (mfderiv J I (fun p : ℝ × M => H' p.1 p.2) (0, x) : ℝ × E →L[ℝ] E)
      (Prod.ext ?_ rfl)
    show (-ContinuousLinearMap.toSpanSingleton ℝ (0 : ℝ) : ℝ →L[ℝ] ℝ) 1 = 0
    simp
  have hcx : c 0 = x := by simp [c, hg0, hH0, hH'0]
  have hct : Tendsto c (𝓝 0) (𝓝 x) := by simpa only [hcx] using hc.continuousAt.tendsto
  have hmt : Tendsto (fun t => (-g t, H t x)) (𝓝 0) (𝓝 ((0 : ℝ), x)) := by
    simpa only [hm0] using hm.continuousAt.tendsto
  have hvc : ∀ᶠ t in 𝓝 (0 : ℝ), v (c t) = 0 := by
    filter_upwards [hct.eventually hsign, hmt.eventually huH'] with t h1 h2
    have h3 : u (c t) = 0 := h2.trans (add_neg_cancel (g t))
    rw [h3, sign_zero, eq_comm, sign_eq_zero_iff] at h1
    exact h1
  have hcomp : ∀ {γ : ℝ → M}, γ 0 = x →
      HasMFDerivAt 𝓘(ℝ, ℝ) I γ 0 (mfderiv 𝓘(ℝ, ℝ) I (fun a => H a x) 0) → ∀ {r : ℝ},
      HasDerivAt (fun t => v (γ t)) r 0 →
      (mfderiv I 𝓘(ℝ, ℝ) v x : E →L[ℝ] ℝ) (mfderiv 𝓘(ℝ, ℝ) I (fun a => H a x) 0 (1 : ℝ)) = r := by
    intro γ hγ0 hγ r hr
    have h1 : HasMFDerivAt I 𝓘(ℝ, ℝ) v (γ 0) (mfderiv I 𝓘(ℝ, ℝ) v x) := by
      rw [hγ0]
      exact hv.hasMFDerivAt
    have h2 := hasMFDerivAt_unique (h1.comp 0 hγ) hr.hasFDerivAt.hasMFDerivAt
    exact (congrArg (fun L : ℝ →L[ℝ] ℝ => L 1) h2).trans (by simp)
  have e1 := hcomp hcx hc ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hvc)
  have e2 := hcomp (hH0 x) hHx ((hasDerivAt_id (0 : ℝ)).congr_of_eventuallyEq hvH)
  exact one_ne_zero (α := ℝ) (e2.symm.trans e1)

/-- **Two flows across a common hypersurface.**  The flow `H` crosses the zero set of `u` upwards
at the points of the compact set `A`, and `u` is the time along the flow `H'`.  Then an isotopy,
fixed off the open set `O ⊇ A` and at the zeros of `u` near `A`, carries the short pieces of the
orbits of `H'` at these zeros to those of `H`. -/
theorem exists_isotopy_flow_eq [CompactSpace M] {H H' : ℝ → M → M}
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ fun p : ℝ × M => H p.1 p.2)
    (hH' : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ fun p : ℝ × M => H' p.1 p.2)
    (hH0 : ∀ x, H 0 x = x) (hH'0 : ∀ x, H' 0 x = x)
    (hH'add : ∀ s t x, H' (s + t) x = H' s (H' t x)) {u : M → ℝ} {A O : Set M}
    (hA : IsCompact A) (hO : IsOpen O) (hAO : A ⊆ O)
    (hu : ∀ᶠ x in 𝓝ˢ A, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ u x) (hu0 : ∀ x ∈ A, u x = 0)
    (hu' : ∀ᶠ p in 𝓝ˢ (({0} : Set ℝ) ×ˢ A), u (H' p.1 p.2) = u p.2 + p.1)
    (huH : ∀ x ∈ A, 0 < deriv (fun t => u (H t x)) 0) :
    ∃ ψ : ℝ → M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M, IsCompactlySupportedIsotopy 𝓘(ℝ, E) ψ ∧
      (∀ t, ∀ x ∉ O, ψ t x = x) ∧ (∀ᶠ x in 𝓝ˢ A, u x = 0 → ∀ t, ψ t x = x) ∧
      ∀ᶠ p in 𝓝ˢ (({0} : Set ℝ) ×ˢ A), u p.2 = 0 → ψ 1 (H' p.1 p.2) = H p.1 p.2 := by
  set I := 𝓘(ℝ, E)
  set J := 𝓘(ℝ, ℝ).prod I
  let F : ℝ × M → M := fun p => H (p.1 * u p.2) (H' (-(p.1 * u p.2)) p.2)
  have hF0 : ∀ s, ∀ x, u x = 0 → F (s, x) = x := fun s x hx => by
    simp [F, hx, hH0, hH'0]
  have hF : ∀ᶠ p in 𝓝ˢ (Icc (0 : ℝ) 1 ×ˢ A), ContMDiffAt J I ∞ F p := by
    have hsnd : MapsTo Prod.snd (Icc (0 : ℝ) 1 ×ˢ A) A := fun p hp => hp.2
    filter_upwards [(continuous_snd.tendsto_nhdsSet hsnd).eventually hu] with p hp
    have h1 : ContMDiffAt J 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × M => p.1 * u p.2) p :=
      contMDiffAt_fst.mul (hp.comp p contMDiffAt_snd)
    exact (hH _).comp p (h1.prodMk ((hH' _).comp p (h1.neg.prodMk contMDiffAt_snd)))
  have hux : ∀ x ∈ A, MDifferentiableAt I 𝓘(ℝ, ℝ) u x := fun x hx =>
    (hu.self_of_nhdsSet x hx).mdifferentiableAt (by simp)
  have hder : ∀ x ∈ A, HasDerivAt (fun t => u (H' t x)) 1 0 := fun x hx => by
    refine ((hasDerivAt_id (0 : ℝ)).const_add (u x)).congr_of_eventuallyEq ?_
    exact ((Continuous.prodMk_left x).tendsto (0 : ℝ)).eventually
      (nhds_le_nhdsSet (show ((0 : ℝ), x) ∈ ({0} : Set ℝ) ×ˢ A from ⟨rfl, hx⟩) hu')
  obtain ⟨ψ, τ, hψ, hψO, -, hτ1, -, hψF⟩ := exists_isotopy_extending_germ hA hO hF
    (Eventually.of_forall fun x => by simp [F, hH0, hH'0])
    (fun s _ x hx y hy h => by simpa only [hF0 s x (hu0 x hx), hF0 s y (hu0 y hy)] using h)
    (fun s hs x hx => bijective_mfderiv_flowGerm hH hH' hH0 hH'0 (hux x hx) (hu0 x hx)
      (hder x hx) (huH x hx) (differentiableAt_of_deriv_ne_zero (huH x hx).ne').hasDerivAt hs)
    fun s _ x hx => by simpa only [hF0 s x (hu0 x hx)] using hAO hx
  refine ⟨ψ, hψ, hψO, hψF.mono fun x hx hx0 t => (hx t).trans (hF0 _ x hx0), ?_⟩
  have hH'A : ∀ᶠ p in 𝓝ˢ (({0} : Set ℝ) ×ˢ A), ∀ t, ψ t (H' p.1 p.2) = F (τ t, H' p.1 p.2) := by
    refine (hH'.continuous.tendsto_nhdsSet ?_).eventually hψF
    rintro ⟨t, x⟩ ⟨rfl, hx⟩
    simpa only [hH'0] using hx
  filter_upwards [hH'A, hu'] with p hp hp' h0
  rw [hp 1, hτ1]
  show H (1 * u (H' p.1 p.2)) (H' (-(1 * u (H' p.1 p.2))) (H' p.1 p.2)) = H p.1 p.2
  rw [hp', h0, one_mul, zero_add, ← hH'add, neg_add_cancel, hH'0]

end Manifold
