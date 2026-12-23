/-
The border of a disk with a small sphere spliced in is a framing.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.DiskSign
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Insertion.Compose
import Canon.Lemmas.HeegaardFloer.SphereSplicing.Convergence
import Canon.Lemmas.HeegaardFloer.SphereSplicing.Division

/-!
# Framings of disks with a small sphere spliced in

Let `r'` be `r` with a sphere spliced in at a small scale, and `M` the field that exhibits this as a
sphere sum.  A framing of the operator of `r`, carried by `M`, and the values at the zeros of `M`
are a framing of that of `r'`.  A right-hand side is solved on the plane of the sphere near the
zeros and comes through `M` elsewhere; a solution of the homogeneous equation comes through `M` when
its values at the zeros vanish.

## Main results

* `HeegaardFloer.SphereSplicing.IsSplice.exists_operator_add_fieldMul`: the solution near the zeros.
* `HeegaardFloer.SphereSplicing.IsSplice.isFraming_sphereSumBorder`: the framing.
-/

open scoped Manifold ContDiff Topology
open Set Filter SingularInstanton FloerAnalysis FloerAnalysis.Orientation

noncomputable section

namespace HeegaardFloer.SphereSplicing

section Border

variable {d n : ℕ} {D' : (ℝ × ℝ → Fin d → ℂ) → ℝ × ℝ → Fin d → ℂ} {b : StripBorder d}
  {M : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {Q : (ℝ × ℝ → Fin d → ℂ) → Fin b.n → ℝ}
  {p : Fin n → ℝ × ℝ} {v : Fin n → (Fin d → ℂ) →L[ℝ] ℂ}

/-- The equation extended by the border of a sum with spheres. -/
theorem extend_sphereSumBorder_iff (u : ℝ × ℝ → Fin d → ℂ) (x : Fin b.m → ℝ)
    (f : ℝ × ℝ → Fin d → ℂ) (y : Fin (b.n + n * 2) → ℝ) :
    Border.extend D' (StripRep.sphereSumBorder b M Q p v).ψ (StripRep.sphereSumBorder b M Q p v).Q
        (StripRep.sphereSumBorder b M Q p v).M (u, fun j : Fin (b.m + 0 * 2) => x j) = (f, y) ↔
      D' u + ∑ j, x j • fieldMul M (b.ψ j) = f ∧
      Q u + b.M.mulVec x = (fun i => y (Fin.castAdd (n * 2) i)) ∧
      ∀ k, v k (u (p k)) = ⟨y (Fin.natAdd b.n (finProdFinEquiv (k, 0))),
        y (Fin.natAdd b.n (finProdFinEquiv (k, 1)))⟩ := by
  set g := StripRep.sphereSumBorder b M Q p v
  have h1 : (Border.extend D' g.ψ g.Q g.M (u, fun j : Fin (b.m + 0 * 2) => x j)).1 =
      D' u + ∑ j, x j • fieldMul M (b.ψ j) :=
    congrArg (D' u + ·) (Finset.sum_congr rfl fun j _ =>
      congrArg (x j • ·) (sphereSumBorder_ψ_left b M Q p v j))
  have h2 : ∀ i, (Border.extend D' g.ψ g.Q g.M (u, fun j : Fin (b.m + 0 * 2) => x j)).2
      (Fin.castAdd (n * 2) i) = (Q u + b.M.mulVec x) i := fun i => by
    show g.Q u (Fin.castAdd (n * 2) i) +
      ∑ j : Fin (b.m + 0 * 2), g.M (Fin.castAdd (n * 2) i) j * x j = Q u i + ∑ j, b.M i j * x j
    exact congrArg₂ (· + ·) (sphereSumBorder_Q_left b M Q p v u i) (Finset.sum_congr rfl fun j _ =>
      congrArg (· * x j) (sphereSumBorder_M_left b M Q p v i j))
  have h3 : ∀ i, (Border.extend D' g.ψ g.Q g.M (u, fun j : Fin (b.m + 0 * 2) => x j)).2
      (Fin.natAdd b.n i) = if (i.modNat : ℕ) = 0 then (v i.divNat (u (p i.divNat))).re
        else (v i.divNat (u (p i.divNat))).im := fun i => by
    show g.Q u (Fin.natAdd b.n i) + ∑ j : Fin (b.m + 0 * 2), g.M (Fin.natAdd b.n i) j * x j = _
    exact (congrArg₂ (· + ·) (sphereSumBorder_Q_right b M Q p v u i) (Finset.sum_eq_zero fun j _ =>
      (congrArg (· * x j) (sphereSumBorder_M_right b M Q p v i j)).trans (zero_mul _))).trans
        (add_zero _)
  have e1 : ∀ (k : Fin n) (j : Fin 2),
      (finProdFinEquiv (k, j)).divNat = k ∧ (finProdFinEquiv (k, j)).modNat = j := fun k j => by
    rw [← Prod.mk.injEq]
    exact finProdFinEquiv.symm_apply_apply (k, j)
  have h4 : ∀ k : Fin n, (Border.extend D' g.ψ g.Q g.M (u, fun j : Fin (b.m + 0 * 2) => x j)).2
      (Fin.natAdd b.n (finProdFinEquiv (k, 0))) = (v k (u (p k))).re := fun k => by
    rw [h3, (e1 k 0).1, (e1 k 0).2]
    rfl
  have h5 : ∀ k : Fin n, (Border.extend D' g.ψ g.Q g.M (u, fun j : Fin (b.m + 0 * 2) => x j)).2
      (Fin.natAdd b.n (finProdFinEquiv (k, 1))) = (v k (u (p k))).im := fun k => by
    rw [h3, (e1 k 1).1, (e1 k 1).2]
    rfl
  refine ⟨fun h => ⟨h1.symm.trans (congrArg Prod.fst h), funext fun i =>
    (h2 i).symm.trans (congrFun (congrArg Prod.snd h) _), fun k => Complex.ext
      ((h4 k).symm.trans (congrFun (congrArg Prod.snd h) _))
      ((h5 k).symm.trans (congrFun (congrArg Prod.snd h) _))⟩,
    fun ⟨hf, ha, hb⟩ => Prod.ext (h1.trans hf) (funext fun i => ?_)⟩
  change Fin (b.n + n * 2) at i
  induction i using Fin.addCases with
  | left i => exact (h2 i).trans (congrFun ha i)
  | right i =>
    obtain ⟨⟨k, j⟩, rfl⟩ := finProdFinEquiv.surjective i
    fin_cases j
    · exact (h4 k).trans (congrArg Complex.re (hb k))
    · exact (h5 k).trans (congrArg Complex.im (hb k))

/-- A border of a sum with spheres is a framing when its equations have solutions and the
homogeneous ones no others than zero. -/
theorem isFraming_sphereSumBorder_of_solutions
    (hD : IsLinearMap ℝ fun u : sectionSubmodule d => D' u) (hp : ∀ k, p k ∈ strip)
    (hψ : ∀ j, fieldMul M (b.ψ j) ∈ stripTargets d) (hQ : ∀ i, (fun u => Q u i) ∈ stripForms d)
    (hex : ∀ f ∈ stripTargets d, ∀ (y : Fin b.n → ℝ) (z : Fin n → ℂ), ∃ u ∈ stripSections d,
      ∃ x : Fin b.m → ℝ, D' u + ∑ j, x j • fieldMul M (b.ψ j) = f ∧ Q u + b.M.mulVec x = y ∧
        ∀ k, v k (u (p k)) = z k)
    (huniq : ∀ u ∈ stripSections d, ∀ x : Fin b.m → ℝ, D' u + ∑ j, x j • fieldMul M (b.ψ j) = 0 →
      Q u + b.M.mulVec x = 0 → (∀ k, v k (u (p k)) = 0) → u = 0 ∧ x = 0) :
    (StripRep.sphereSumBorder b M Q p v).IsFraming D' (stripSections d) (stripTargets d)
      (stripForms d) := by
  have hforms : ∀ i : Fin (b.n + n * 2),
      (fun u => (StripRep.sphereSumBorder b M Q p v).Q u i) ∈ stripForms d := fun i => by
    induction i using Fin.addCases with
    | left i => simpa only [sphereSumBorder_Q_left] using hQ i
    | right i =>
      simp only [sphereSumBorder_Q_right]
      by_cases hi : (i.modNat : ℕ) = 0
      · simp only [if_pos hi]
        exact ⟨p i.divNat, Complex.reCLM.comp (v i.divNat), hp _, rfl⟩
      · simp only [if_neg hi]
        exact ⟨p i.divNat, Complex.imCLM.comp (v i.divNat), hp _, rfl⟩
  refine ⟨fun j => ?_, hforms, fun u _ w _ => funext fun i => ?_, fun c u _ => funext fun i => ?_,
    fun f hf y => ?_⟩
  · exact (sphereSumBorder_ψ_left b M Q p v j).symm ▸ hψ j
  · obtain ⟨q, ℓ, -, he⟩ := hforms i
    exact (congrFun he (u + w)).trans ((map_add ℓ _ _).trans
      (congrArg₂ (· + ·) (congrFun he u).symm (congrFun he w).symm))
  · obtain ⟨q, ℓ, -, he⟩ := hforms i
    exact (congrFun he (c • u)).trans ((map_smul ℓ _ _).trans
      (congrArg (c • ·) (congrFun he u).symm))
  · obtain ⟨u, hu, x, h1, h2, h3⟩ := hex f hf (fun i => y (Fin.castAdd (n * 2) i)) fun k =>
      ⟨y (Fin.natAdd b.n (finProdFinEquiv (k, 0))), y (Fin.natAdd b.n (finProdFinEquiv (k, 1)))⟩
    refine ⟨(u, x), ⟨hu, (extend_sphereSumBorder_iff u x f y).2 ⟨h1, h2, h3⟩⟩, ?_⟩
    rintro ⟨u', x' : Fin b.m → ℝ⟩ ⟨hu', hx'⟩
    obtain ⟨h1', h2', h3'⟩ := (extend_sphereSumBorder_iff u' x' f y).1 hx'
    have hQs : Q (u' - u) = Q u' - Q u := funext fun i => by
      obtain ⟨q, ℓ, -, he⟩ := hQ i
      exact (congrFun he (u' - u)).trans ((map_sub ℓ _ _).trans
        (congrArg₂ (· - ·) (congrFun he u').symm (congrFun he u).symm))
    have hDs : D' (u' - u) = D' u' - D' u := hD.map_sub ⟨u', hu'⟩ ⟨u, hu⟩
    obtain ⟨e1, e2⟩ := huniq (u' - u) ((sectionSubmodule d).sub_mem hu' hu) (x' - x) (by
      simp only [hDs, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]
      rw [sub_add_sub_comm, h1, h1', sub_self]) (by
      rw [hQs, Matrix.mulVec_sub, sub_add_sub_comm, h2, h2', sub_self]) fun k => by
      rw [Pi.sub_apply, map_sub, h3, h3', sub_self]
    exact Prod.ext (sub_eq_zero.1 e1) (sub_eq_zero.1 e2)

end Border

section Splice

variable {d n : ℕ} [NeZero d] {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X} {x y : X} {φ φ' : WhitneyClass Tα Tβ x y}
  {r r' : StripRep d X} {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {S : C(OnePoint ℂ, X)}
  {a : Fin n → ℂ} {c : ℝ × ℝ} {ρ R ε : ℝ} {N : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}

/-- A cut-off on a disc of the plane. -/
theorem exists_planeCutoff {t t' : ℝ} (ht : 0 < t) (h : t < t') : ∃ θ : ℂ → ℝ, ContDiff ℝ ∞ θ ∧
    (∀ z, ‖z‖ ≤ t → θ z = 1) ∧ ∀ z, t' ≤ ‖z‖ → θ z = 0 :=
  let θ : ContDiffBump (0 : ℂ) := ⟨t, t', ht, h⟩
  ⟨θ, θ.contDiff, fun z hz => θ.one_of_mem_closedBall (by simpa using hz),
    fun z hz => θ.zero_of_le_dist (by simpa using hz)⟩

omit [NeZero d] in
/-- A section that is smooth on a disc is smooth when it is cut off on a smaller one. -/
theorem contDiff_planeCutoff_smul {θ : ℂ → ℝ} (hθ : ContDiff ℝ ∞ θ) {t t' : ℝ} (ht : t < t')
    (h0 : ∀ z, t ≤ ‖z‖ → θ z = 0) {η : ℂ → Fin d → ℂ} (hη : ContDiffOn ℝ ∞ η {z | ‖z‖ < t'}) :
    ContDiff ℝ ∞ fun z => θ z • η z := by
  refine contDiff_iff_contDiffAt.2 fun z => ?_
  rcases lt_or_ge ‖z‖ t' with hz | hz
  · exact hθ.contDiffAt.smul (hη.contDiffAt
      ((isOpen_lt continuous_norm continuous_const).mem_nhds hz))
  · refine (contDiffAt_const (c := (0 : Fin d → ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds (ht.trans_le hz)]
      with w hw
    rw [h0 w (le_of_lt hw), zero_smul]

/-- Radii between those of the small disc and of the large one. -/
theorem exists_radii (hR : R * ε < ρ) (hε : 0 < ε) (hρ : 0 < ρ) : ∃ t : ℕ → ℝ, StrictMono t ∧
    0 < t 0 ∧ R < t 0 ∧ ∀ i, t i * ε < ρ := by
  have h1 : max R 0 < ρ / ε := max_lt ((lt_div_iff₀ hε).2 hR) (by positivity)
  have h2 : 0 < ρ / ε - max R 0 := sub_pos.2 h1
  refine ⟨fun i => ρ / ε - (ρ / ε - max R 0) / (i + 2), strictMono_nat_of_lt_succ fun i => ?_, ?_,
    ?_, fun i => ?_⟩
  · refine sub_lt_sub_left (div_lt_div_of_pos_left h2 (by positivity) ?_) _
    push_cast
    linarith
  · have := le_max_right R 0
    simp only [Nat.cast_zero, zero_add]
    linarith
  · have := le_max_left R 0
    simp only [Nat.cast_zero, zero_add]
    linarith
  · rw [← lt_div_iff₀ hε]
    exact sub_lt_self _ (by positivity)

variable (h : IsSplice J r r' S (fun z => ∏ k, (z - a k)) c ρ R ε N)
  (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J) (hr : r.IsOver φ) (hr' : r'.IsOver φ')
  (hc : IsNode J r c ρ) (ha : Function.Injective a) (haR : ∀ k, ‖a k‖ < R) (hε : 0 < ε)
  (hR : R * ε < ρ)
include h hJ hr hr' hc ha haR hε hR

/-- **A right-hand side is solved near the zeros**, with given coordinates there, and the rest comes
through the field. -/
theorem IsSplice.exists_operator_add_fieldMul {f : ℝ × ℝ → Fin d → ℂ} (hf : f ∈ stripTargets d)
    (y : Fin n → ℂ) : ∃ u ∈ stripSections d, ∃ g ∈ stripTargets d,
      r'.operator J u + fieldMul (sumField r r' (fun z => ∏ k, (z - a k)) c ρ ε N) g = f ∧
        ∀ k, firstCoordinate N (unzoom c ε (a k)) (u (unzoom c ε (a k))) = y k := by
  set M := sumField r r' (fun z => ∏ k, (z - a k)) c ρ ε N
  have hS := h.isSphereSum hJ hr hr' hc ha haR hε hR
  have hZ := isZeroMap_of_isSphereSum hr hr' hS
  obtain ⟨t, ht, ht0, htR, htρ⟩ := exists_radii hR hε hc.pos
  obtain ⟨θ, hθ, hθ1, hθ0⟩ := exists_planeCutoff ht0 (ht zero_lt_one)
  have hsub : ∀ z ∈ {z : ℂ | ‖z‖ < t 2}, StripRep.distFrom c (unzoom c ε z) < ρ :=
    fun z (hz : ‖z‖ < t 2) => by
      rw [distFrom_unzoom c hε]
      nlinarith [htρ 2]
  -- the solution on the plane of the sphere
  obtain ⟨ζ, hζ, hζf, hζy⟩ := exists_sphereSolution ha (d := d) (f := fun z => θ z • ε •
    Ring.inverse (N (unzoom c ε z)) (f (unzoom c ε z))) ⟨contDiff_planeCutoff_smul hθ
      (ht one_lt_two) hθ0 (((h.contDiffOn_inverse hc hf.2.1).mono hsub).const_smul ε),
      HasCompactSupport.intro (isCompact_closedBall 0 (t 1)) fun z hz => by
        rw [hθ0 z (by simpa using hz : t 1 < ‖z‖).le, zero_smul]⟩ y
  have hθζ : ContDiff ℝ ∞ fun z => θ z • ζ z := hθ.smul hζ.1
  obtain ⟨hu, hu0⟩ := inner_mem_stripSections (r := r') (J := J) h.contDiffOn hc.interior hε (htρ 1)
    hθζ fun z hz => by rw [hθ0 z hz, zero_smul]
  -- its value under the operator
  set E : ℂ → Fin d → ℂ := fun z => ε⁻¹ • sphereOperator (fun z => θ z • ζ z) z
  have hE0 : ∀ z, t 2 ≤ ‖z‖ → E z = 0 := fun z hz => by
    have h1 : (fun z => θ z • ζ z) =ᶠ[𝓝 z] fun _ => 0 := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds
        ((ht one_lt_two).trans_le hz)] with w hw
      rw [hθ0 w (le_of_lt hw), zero_smul]
    simp [E, sphereOperator, h1.fderiv_eq]
  have hEop : r'.operator J (fun q => N q (θ (zoom c ε q) • ζ (zoom c ε q))) =
      fun q => N q (E (zoom c ε q)) := by
    funext q
    rcases lt_or_ge (StripRep.distFrom c q) ρ with hq | hq
    · exact (h.operator_near _ hθζ q hq).trans (map_smul (N q) _ _).symm
    · rw [hu0 q hq, hE0, map_zero]
      rw [norm_zoom c q hε, le_div_iff₀ hε]
      exact (htρ 2).le.trans hq
  have hEs := (inner_mem_stripSections (r := r') (J := J) h.contDiffOn hc.interior hε (htρ 2)
    ((contDiff_sphereOperator hθζ).const_smul ε⁻¹) hE0).1
  -- the rest vanishes near the zeros
  have hf' := (targetSubmodule d).sub_mem hf hEs.1
  have hf0 : ∀ q, ‖zoom c ε q‖ < t 0 → f q - N q (E (zoom c ε q)) = 0 := fun q hz => by
    have hq : StripRep.distFrom c q < ρ := by
      rw [norm_zoom c q hε, div_lt_iff₀ hε] at hz
      exact hz.trans (htρ 0)
    have h1 : (fun z => θ z • ζ z) =ᶠ[𝓝 (zoom c ε q)] ζ := by
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hz] with w hw
      rw [hθ1 w (le_of_lt hw), one_smul]
    have h2 : E (zoom c ε q) = Ring.inverse (N q) (f q) := by
      simp only [E, sphereOperator_congr h1, hζf, hθ1 _ hz.le, one_smul, inv_smul_smul₀ hε.ne',
        unzoom_zoom c hε.ne']
    rw [h2, sub_eq_zero]
    exact (DFunLike.congr_fun (Ring.mul_inverse_cancel _
      (ContinuousLinearMap.isUnit_iff_bijective.2 (h.bijective q hq))) (f q)).symm
  have hak : ∀ k, ‖zoom c ε (unzoom c ε (a k))‖ < t 0 := fun k => by
    rw [zoom_unzoom c hε.ne']
    exact (haR k).trans htR
  set g : ℝ × ℝ → Fin d → ℂ := fun q => Ring.inverse (M q) (f q - N q (E (zoom c ε q)))
  have hMg : fieldMul M g = fun q => f q - N q (E (zoom c ε q)) := funext fun q => by
    rw [fieldMul_apply]
    by_cases h0 : f q - N q (E (zoom c ε q)) = 0
    · simp only [g, h0, map_zero]
    · refine DFunLike.congr_fun (Ring.mul_inverse_cancel _
        (hZ.isUnit (by_contra fun hq => h0 (hf'.1 q hq)) ?_)) _
      rintro ⟨k, rfl⟩
      exact h0 (hf0 _ (hak k))
  refine ⟨_, hu, g, mem_stripTargets_of_fieldMul hr hr' hS (fun q hq => ?_) (fun k => ?_)
    (hMg ▸ hf'), ?_, fun k => ?_⟩
  · exact (congrArg (fun w => Ring.inverse (M q) w) (hf'.1 q hq)).trans (map_zero _)
  · refine (contDiffAt_const (c := (0 : Fin d → ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [(contDiff_zoom c ε).continuous.norm.continuousAt.eventually
      (gt_mem_nhds (hak k))] with q hq
    exact (congrArg (fun w => Ring.inverse (M q) w) (hf0 q hq)).trans (map_zero _)
  · rw [hEop, hMg]
    exact funext fun q => add_sub_cancel _ _
  · have hq := hsub (a k) ((haR k).trans (htR.trans (ht zero_lt_two)))
    refine (congrFun (DFunLike.congr_fun (Ring.inverse_mul_cancel _
      (ContinuousLinearMap.isUnit_iff_bijective.2 (h.bijective _ hq))) _) 0).trans ?_
    rw [zoom_unzoom c hε.ne', hθ1 _ ((haR k).trans htR).le, one_smul]
    exact hζy k

/-- **A framing of a disk gives one of the disk with a small sphere spliced in.** -/
theorem IsSplice.isFraming_sphereSumBorder {b : StripBorder d}
    (hb : b.IsFraming (r.operator J) (stripSections d) (stripTargets d) (stripForms d))
    {Q : (ℝ × ℝ → Fin d → ℂ) → Fin b.n → ℝ} (hQ : ∀ i, (fun u => Q u i) ∈ stripForms d)
    (hQM : ∀ ξ ∈ stripSections d,
      Q (fieldMul (sumField r r' (fun z => ∏ k, (z - a k)) c ρ ε N) ξ) = b.Q ξ) :
    (StripRep.sphereSumBorder b (sumField r r' (fun z => ∏ k, (z - a k)) c ρ ε N) Q
      (fun k => unzoom c ε (a k)) fun k => firstCoordinate N (unzoom c ε (a k))).IsFraming
        (r'.operator J) (stripSections d) (stripTargets d) (stripForms d) := by
  set M := sumField r r' (fun z => ∏ k, (z - a k)) c ρ ε N
  have hS := h.isSphereSum hJ hr hr' hc ha haR hε hR
  have hZ := isZeroMap_of_isSphereSum hr hr' hS
  have hlin := isLinearMap_operator r' J
  have hQadd : ∀ u w, Q (u + w) = Q u + Q w := fun u w => funext fun i => by
    obtain ⟨q, ℓ, -, he⟩ := hQ i
    exact (congrFun he (u + w)).trans ((map_add ℓ _ _).trans
      (congrArg₂ (· + ·) (congrFun he u).symm (congrFun he w).symm))
  have hsum : ∀ x : Fin b.m → ℝ, ∑ j, x j • b.ψ j ∈ targetSubmodule d := fun x =>
    Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hb.1 j)
  have hMsum : ∀ x : Fin b.m → ℝ, ∑ j, x j • fieldMul M (b.ψ j) = fieldMul M (∑ j, x j • b.ψ j) :=
    fun x => by simp only [map_sum, map_smul]
  refine isFraming_sphereSumBorder_of_solutions hlin (fun k => prod_mono Ioo_subset_Icc_self
    Subset.rfl (hZ.interior k)) (fun j => hZ.mapsTo_targets _ (hb.1 j)) hQ
    (fun f hf y z => ?_) fun u hu x h1 h2 h3 => ?_
  · obtain ⟨u, hu, g, hg, hf, hz⟩ :=
      h.exists_operator_add_fieldMul hJ hr hr' hc ha haR hε hR hf z
    obtain ⟨⟨κ, x⟩, ⟨hκ, hκx⟩, -⟩ := hb.2.2.2.2 g hg (y - Q u)
    obtain ⟨e1, e2⟩ := Prod.mk.inj hκx
    have hMκ := hZ.mapsTo_sections κ hκ
    refine ⟨u + fieldMul M κ, (sectionSubmodule d).add_mem hu hMκ, x, ?_, ?_, fun k => ?_⟩
    · rw [show r'.operator J (u + fieldMul M κ) = r'.operator J u + fieldMul M (r.operator J κ) from
        (hlin.map_add ⟨u, hu⟩ ⟨_, hMκ⟩).trans (congrArg _ (hZ.operator_comp κ hκ)), add_assoc,
        hMsum, ← map_add, show r.operator J κ + ∑ j, x j • b.ψ j = g from e1, hf]
    · rw [hQadd, hQM κ hκ, add_assoc, show b.Q κ + b.M.mulVec x = _ from e2, add_sub_cancel]
    · rw [Pi.add_apply, map_add, hz]
      exact (congrArg _ ((hS.eq_zero_iff k _).2 ⟨_, rfl⟩)).trans (add_zero _)
  · obtain ⟨κ, hκ, rfl⟩ := h.exists_fieldMul_eq hJ hr hr' hc ha haR hε hR hu
      ((targetSubmodule d).neg_mem (hsum x)) (by
        rw [map_neg, ← hMsum]
        exact eq_neg_of_add_eq_zero_left h1) h3
    set e : ℝ × ℝ → Fin d → ℂ := r.operator J κ + ∑ j, x j • b.ψ j
    have hMe : fieldMul M e = 0 := by
      rw [map_add, ← hMsum]
      exact (congrArg (· + _) (hZ.operator_comp κ hκ).symm).trans h1
    have he : ∀ q ∉ range fun k => unzoom c ε (a k), e q = 0 := fun q hq => by
      by_cases hqs : q ∈ strip
      · exact (hS.bijective q hqs hq).1 ((congrFun hMe q).trans (map_zero (M q)).symm)
      · simp [e, StripRep.operator, hqs, (hb.1 _).1 q hqs]
    have he0 : e = 0 := by
      funext q
      by_cases hq : q ∈ range fun k => unzoom c ε (a k)
      swap
      · exact he q hq
      obtain ⟨k, rfl⟩ := hq
      have hec : ContinuousAt e (unzoom c ε (a k)) :=
        ((continuousOn_operator hr hJ hκ.1.2.1).add (hsum x).2.1.continuousOn).continuousAt
          (mem_of_superset ((isOpen_Ioo.prod isOpen_univ).mem_nhds (hZ.interior k))
            (prod_mono Ioo_subset_Icc_self Subset.rfl))
      have hne := mem_closure_iff_nhdsWithin_neBot.1
        (((finite_range fun k => unzoom c ε (a k)).countable.dense_compl ℝ) (unzoom c ε (a k)))
      exact tendsto_nhds_unique (hec.tendsto.mono_left
        (nhdsWithin_le_nhds (s := (range fun k => unzoom c ε (a k))ᶜ)))
        (tendsto_const_nhds.congr' (eventually_mem_nhdsWithin.mono fun q hq => (he q hq).symm))
    obtain ⟨w, -, hw⟩ := hb.2.2.2.2 0 (targetSubmodule d).zero_mem 0
    have hQ0 : b.Q 0 = 0 := by simpa using hb.2.2.2.1 0 0 (sectionSubmodule d).zero_mem
    have hD0 : r.operator J 0 = 0 := (isLinearMap_operator r J).map_zero
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj ((hw (κ, x) ⟨hκ, Prod.ext he0
      ((congrArg (· + _) (hQM κ hκ).symm).trans h2)⟩).trans
        (hw (0, 0) ⟨(sectionSubmodule d).zero_mem, Prod.ext (by simp [Border.extend, hD0])
          (by simp [Border.extend, hQ0])⟩).symm)
    exact ⟨map_zero _, rfl⟩

end Splice

end HeegaardFloer.SphereSplicing
