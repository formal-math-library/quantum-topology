/-
Lines of fold points, and maps made of two families of functions of one variable.
-/
import Canon.Lemmas.Links3.Manifold3.PlaneMapExamples
import Canon.Published3.Manifold3.PlaneMap

/-!
# Lines of fold points, and maps made of two families

A map of a 3-manifold to the plane maps the line of fold points through a fold point to a regular
arc, whose tangent is the image of the differential.  On the two halves of `ℝ³` without the plane
`y = 0` one can take the maps of two families of functions of one variable.

## Main results

* `Published3.PlaneMap.HasForm.exists_line`: the line of fold points and the tangent of its image.
* `Published3.PlaneMap.range_mfderiv_familyMap`: this tangent for a family of functions.
* `Published3.PlaneMap.mem_singularPoints_twoFamilies_iff`: the singular points of two families.
-/

open Filter Set
open scoped Manifold ContDiff Topology

namespace Published3.PlaneMap

section General

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {F F' : M → ℝ × ℝ} {x : M}

/-- The form of a map near a point depends only on the map near the point. -/
theorem HasForm.congr {G : ℝ × ℝ × ℝ → ℝ × ℝ} (h : HasForm F x G) (e : F' =ᶠ[𝓝 x] F) :
    HasForm F' x G := by
  obtain ⟨κ, η, hκ, rfl, hη, hη0, he⟩ := h
  refine ⟨κ, η, hκ, rfl, hη, hη0.trans e.self_of_nhds.symm, ?_⟩
  filter_upwards [he, hκ.contMDiffAt.continuousAt.eventually e] with p h1 h2
  exact h2.trans h1

/-- A local diffeomorphism after a translation. -/
theorem isLocalDiffeomorphAt_add {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace N] [ChartedSpace H N] {f : V → N} {a : V}
    (h : IsLocalDiffeomorphAt 𝓘(ℝ, V) I ∞ f a) :
    IsLocalDiffeomorphAt 𝓘(ℝ, V) I ∞ (fun p => f (a + p)) 0 := by
  let τ : V ≃ₘ⟮𝓘(ℝ, V), 𝓘(ℝ, V)⟯ V :=
    { Equiv.addLeft a with
      contMDiff_toFun := (contDiff_const.add contDiff_id).contMDiff
      contMDiff_invFun := (contDiff_const.add contDiff_id).contMDiff }
  have h0 : τ 0 = a := add_zero a
  rw [← h0] at h
  exact IsLocalDiffeomorphAt.comp (hf := τ.isLocalDiffeomorph 0) (hg := h)

/-- **The line of fold points** through a point at which the map is `(u, v, w) ↦ (u, Q (v, w))`: the
image of the line is an arc whose tangent is the image of the differential. -/
theorem HasForm.exists_line {Q : ℝ × ℝ → ℝ} (h : HasForm F x fun p => (p.1, Q p.2))
    (hQ : HasFDerivAt Q (0 : ℝ × ℝ →L[ℝ] ℝ) 0) (hQ0 : Q 0 = 0) :
    ∃ (c : ℝ → M) (w : ℝ × ℝ), c 0 = x ∧ ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 3) ∞ c 0 ∧
      (∀ᶠ t in 𝓝 0, HasForm F (c t) fun p => (p.1, Q p.2)) ∧ w ≠ 0 ∧
      HasDerivAt (F ∘ c) w 0 ∧
      range (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) F x) = range fun t : ℝ => t • w := by
  obtain ⟨κ, η, hκ, rfl, hη, hη0, he⟩ := h
  have hκs : ∀ᶠ p in 𝓝 (0 : ℝ × ℝ × ℝ), IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) ∞ κ p := by
    obtain ⟨Ψ, h0, he⟩ := hκ
    filter_upwards [Ψ.open_source.mem_nhds h0] with p hp using ⟨Ψ, hp, he⟩
  have hηs : ∀ᶠ q in 𝓝 (0 : ℝ × ℝ), IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ η q := by
    obtain ⟨Ψ, h0, he⟩ := hη
    filter_upwards [Ψ.open_source.mem_nhds h0] with p hp using ⟨Ψ, hp, he⟩
  have h3 : Tendsto (fun t : ℝ => ((t, 0) : ℝ × ℝ × ℝ)) (𝓝 0) (𝓝 0) :=
    Continuous.tendsto (by fun_prop) 0
  have h2 : Tendsto (fun t : ℝ => ((t, 0) : ℝ × ℝ)) (𝓝 0) (𝓝 0) :=
    Continuous.tendsto (by fun_prop) 0
  obtain ⟨L, hL, hLi⟩ := exists_hasFDerivAt_injective hη
  have hG : HasFDerivAt (fun p : ℝ × ℝ × ℝ => (p.1, Q p.2))
      ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod 0) 0 := by
    have h4 : HasFDerivAt (fun p : ℝ × ℝ × ℝ => Q p.2)
        ((0 : ℝ × ℝ →L[ℝ] ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) 0 :=
      HasFDerivAt.comp (0 : ℝ × ℝ × ℝ) (f := fun p : ℝ × ℝ × ℝ => p.2) hQ hasFDerivAt_snd
    rw [ContinuousLinearMap.zero_comp] at h4
    exact hasFDerivAt_fst.prodMk h4
  refine ⟨fun t => κ (t, 0), L (1, 0), rfl, ?_, ?_, ?_, ?_, ?_⟩
  · have h4 : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ (fun t : ℝ => ((t, 0) : ℝ × ℝ × ℝ)) 0 :=
      (contDiff_id.prodMk contDiff_const).contMDiff.contMDiffAt
    exact ContMDiffAt.comp (0 : ℝ) (g := κ) hκ.contMDiffAt h4
  · filter_upwards [h3.eventually hκs, h2.eventually hηs, h3.eventually he.eventually_nhds]
      with t k1 k2 k3
    refine ⟨fun p => κ ((t, 0) + p), fun q => η ((t, 0) + q), isLocalDiffeomorphAt_add k1, by simp,
      isLocalDiffeomorphAt_add k2, ?_, ?_⟩
    · have h4 := k3.self_of_nhds
      rw [h4]
      simp [hQ0]
    · have h4 : Tendsto (fun p : ℝ × ℝ × ℝ => (t, (0 : ℝ × ℝ)) + p) (𝓝 0) (𝓝 (t, 0)) := by
        simpa using (continuous_const_add (t, (0 : ℝ × ℝ))).tendsto 0
      filter_upwards [h4.eventually k3] with p hp
      simpa using hp
  · exact fun h0 => one_ne_zero (congrArg Prod.fst (hLi (h0.trans (map_zero L).symm)))
  · have h4 : HasDerivAt (fun t : ℝ => ((t, 0) : ℝ × ℝ)) (1, 0) 0 :=
      (hasDerivAt_id _).prodMk (hasDerivAt_const _ _)
    refine (HasFDerivAt.comp_hasDerivAt (0 : ℝ) (f := fun t : ℝ => ((t, 0) : ℝ × ℝ)) hL
      h4).congr_of_eventuallyEq ?_
    filter_upwards [h3.eventually he] with t ht
    simpa [hQ0] using ht
  · have hG0 : ((0 : ℝ × ℝ × ℝ).1, Q (0 : ℝ × ℝ × ℝ).2) = 0 := Prod.ext rfl hQ0
    rw [← hG0] at hη hL
    have h4 := mfderiv_param (G := fun p => (p.1, Q p.2)) hκ hη hG.differentiableAt he
    rw [hL.hasMFDerivAt.mfderiv, hG.fderiv] at h4
    have h5 : ∀ v : ℝ × ℝ × ℝ, L (v.1, 0) = v.1 • L (1, 0) := fun v => by
      rw [← map_smul]
      simp
    ext w
    constructor
    · rintro ⟨v, rfl⟩
      obtain ⟨u, rfl⟩ := (hκ.mfderivToContinuousLinearEquiv (by simp)).surjective v
      exact ⟨u.1, (h5 u).symm.trans (h4 u).symm⟩
    · rintro ⟨t, rfl⟩
      exact ⟨_, (h4 (t, 0)).trans (h5 (t, 0))⟩

/-- The line of fold points through a fold point. -/
theorem exists_line_of_isFold (h : IsDefiniteFold F x ∨ IsIndefiniteFold F x) :
    ∃ (c : ℝ → M) (w : ℝ × ℝ), c 0 = x ∧ ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 3) ∞ c 0 ∧
      (∀ᶠ t in 𝓝 0, IsDefiniteFold F (c t) ∨ IsIndefiniteFold F (c t)) ∧ w ≠ 0 ∧
      HasDerivAt (F ∘ c) w 0 ∧
      range (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) F x) = range fun t : ℝ => t • w := by
  have e1 : HasFDerivAt (fun q : ℝ × ℝ => q.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) 0 := hasFDerivAt_fst
  have e2 : HasFDerivAt (fun q : ℝ × ℝ => q.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) 0 := hasFDerivAt_snd
  have h1 : HasFDerivAt (fun q : ℝ × ℝ => q.1 ^ 2 + q.2 ^ 2) (0 : ℝ × ℝ →L[ℝ] ℝ) 0 := by
    simpa using (HasFDerivAt.pow e1 2).fun_add (HasFDerivAt.pow e2 2)
  have h2 : HasFDerivAt (fun q : ℝ × ℝ => q.1 * q.2) (0 : ℝ × ℝ →L[ℝ] ℝ) 0 := by
    simpa using HasFDerivAt.fun_mul e1 e2
  rcases h with h | h
  · obtain ⟨c, w, hc, hcs, hf, hw⟩ := HasForm.exists_line (Q := fun q => q.1 ^ 2 + q.2 ^ 2) h h1
      (by simp)
    exact ⟨c, w, hc, hcs, hf.mono fun t => Or.inl, hw⟩
  · obtain ⟨c, w, hc, hcs, hf, hw⟩ := HasForm.exists_line (Q := fun q => q.1 * q.2) h h2 (by simp)
    exact ⟨c, w, hc, hcs, hf.mono fun t => Or.inr, hw⟩

end General

section Families

variable {H K : ℝ × ℝ → ℝ} {q : EuclideanSpace ℝ (Fin 3)}

/-- At a critical point of the function `y ↦ H (x, y)` of a family the tangent of the graphic has
the slope of `x ↦ H (x, y)`. -/
theorem range_mfderiv_familyMap (hH : ContDiff ℝ ∞ H) {m : ℝ}
    (h1 : HasDerivAt (fun s => H (s, q 1)) m (q 0)) (h2 : HasDerivAt (fun t => H (q 0, t)) 0 (q 1))
    (hz : q 2 = 0) :
    range (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (familyMap H) q) = {w : ℝ × ℝ | w.2 = m * w.1} := by
  have hp (i : Fin 3) : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) => q i)
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) q :=
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt
  have hd : HasFDerivAt H (fderiv ℝ H (q 0, q 1)) (q 0, q 1) :=
    (hH.differentiable (by simp) _).hasFDerivAt
  have e1 : fderiv ℝ H (q 0, q 1) (1, 0) = m :=
    (HasFDerivAt.comp_hasDerivAt (q 0) (f := fun s => (s, q 1)) hd
      ((hasDerivAt_id _).prodMk (hasDerivAt_const _ _))).unique h1
  have e2 : fderiv ℝ H (q 0, q 1) (0, 1) = 0 :=
    (HasFDerivAt.comp_hasDerivAt (q 1) (f := fun t => (q 0, t)) hd
      ((hasDerivAt_const _ _).prodMk (hasDerivAt_id _))).unique h2
  have e3 : ∀ v : ℝ × ℝ, fderiv ℝ H (q 0, q 1) v = m * v.1 := fun v => by
    have h3 : v = v.1 • (1, 0) + v.2 • (0, 1) := by simp
    conv_lhs => rw [h3]
    rw [map_add, map_smul, map_smul, e1, e2, smul_zero, add_zero, smul_eq_mul, mul_comm]
  have h4 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) => H (q 0, q 1))
      (m • (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)) q := by
    refine (HasFDerivAt.comp q (f := fun q : EuclideanSpace ℝ (Fin 3) => (q 0, q 1)) hd
      ((hp 0).prodMk (hp 1))).congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    exact e3 (v 0, v 1)
  have h5 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) => q 2 ^ 2)
      (0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) q := by
    simpa [hz] using HasFDerivAt.pow (hp 2) 2
  have h6 : HasFDerivAt (familyMap H) _ q := (hp 0).prodMk (h4.fun_add h5)
  rw [h6.hasMFDerivAt.mfderiv]
  ext w
  constructor
  · rintro ⟨(v : EuclideanSpace ℝ (Fin 3)), rfl⟩
    exact add_zero (m * v 0)
  · intro hw
    refine ⟨!₂[w.1, 0, 0], Prod.ext rfl ?_⟩
    show m * w.1 + 0 = w.2
    rw [add_zero, hw]

/-- The map of the family `H` on the half-space `y > 0` and of the family `K` on its complement. -/
noncomputable def twoFamilies (H K : ℝ × ℝ → ℝ) (q : EuclideanSpace ℝ (Fin 3)) : ℝ × ℝ :=
  if 0 < q 1 then familyMap H q else familyMap K q

theorem twoFamilies_of_pos (H K : ℝ × ℝ → ℝ) (hq : 0 < q 1) :
    twoFamilies H K =ᶠ[𝓝 q] familyMap H := by
  have h : Continuous fun q : EuclideanSpace ℝ (Fin 3) => q 1 := by fun_prop
  filter_upwards [(isOpen_lt continuous_const h).mem_nhds hq] with r hr using if_pos hr

theorem twoFamilies_of_neg (H K : ℝ × ℝ → ℝ) (hq : q 1 < 0) :
    twoFamilies H K =ᶠ[𝓝 q] familyMap K := by
  have h : Continuous fun q : EuclideanSpace ℝ (Fin 3) => q 1 := by fun_prop
  filter_upwards [(isOpen_lt h continuous_const).mem_nhds hq] with r hr
    using if_neg (not_lt.2 hr.le)

theorem contMDiffOn_twoFamilies (hH : ContDiff ℝ ∞ H) (hK : ContDiff ℝ ∞ K) :
    ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ × ℝ) ∞ (twoFamilies H K) {q | q 1 ≠ 0} := fun q hq => by
  rcases lt_or_gt_of_ne hq with h | h
  · exact ((contMDiff_familyMap hK).contMDiffAt.congr_of_eventuallyEq
      (twoFamilies_of_neg H K h)).contMDiffWithinAt
  · exact ((contMDiff_familyMap hH).contMDiffAt.congr_of_eventuallyEq
      (twoFamilies_of_pos H K h)).contMDiffWithinAt

/-- **The singular points of two families** with the value `0` are those of the one with `y > 0` and
those of the other one with `y < 0`. -/
theorem mem_singularPoints_twoFamilies_iff :
    q ∈ singularPoints (twoFamilies H K) {q | q 1 ≠ 0} ∩ twoFamilies H K ⁻¹' {0} ↔
      0 < q 1 ∧ q ∈ Manifold.criticalSet (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (familyMap H) ∧ familyMap H q = 0 ∨
        q 1 < 0 ∧ q ∈ Manifold.criticalSet (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (familyMap K) ∧ familyMap K q = 0 := by
  have h1 : ∀ {F G : EuclideanSpace ℝ (Fin 3) → ℝ × ℝ}, F =ᶠ[𝓝 q] G →
      (q ∈ Manifold.criticalSet (𝓡 3) 𝓘(ℝ, ℝ × ℝ) F ∧ F q = 0 ↔
        q ∈ Manifold.criticalSet (𝓡 3) 𝓘(ℝ, ℝ × ℝ) G ∧ G q = 0) := fun h => by
    show ¬ Function.Surjective (mfderiv _ _ _ _) ∧ _ ↔ ¬ Function.Surjective (mfderiv _ _ _ _) ∧ _
    rw [h.mfderiv_eq, h.self_of_nhds]
  constructor
  · rintro ⟨⟨hq, hc⟩, h0⟩
    rcases lt_or_gt_of_ne hq with h | h
    · exact Or.inr ⟨h, (h1 (twoFamilies_of_neg H K h)).1 ⟨hc, h0⟩⟩
    · exact Or.inl ⟨h, (h1 (twoFamilies_of_pos H K h)).1 ⟨hc, h0⟩⟩
  · rintro (⟨h, hc⟩ | ⟨h, hc⟩)
    · obtain ⟨h2, h3⟩ := (h1 (twoFamilies_of_pos H K h)).2 hc
      exact ⟨⟨h.ne', h2⟩, h3⟩
    · obtain ⟨h2, h3⟩ := (h1 (twoFamilies_of_neg H K h)).2 hc
      exact ⟨⟨h.ne, h2⟩, h3⟩

/-- A family of functions of `y` with one critical point `c`, of the value `m x`. -/
noncomputable def parabolas (c a m : ℝ) (p : ℝ × ℝ) : ℝ :=
  a * (p.2 - c) ^ 2 + m * p.1

theorem contDiff_parabolas (c a m : ℝ) : ContDiff ℝ ∞ (parabolas c a m) := by
  unfold parabolas
  fun_prop

theorem hasDerivAt_parabolas (c a m s t : ℝ) : HasDerivAt (fun t => parabolas c a m (s, t))
    ((fun p : ℝ × ℝ => 2 * a * (p.2 - c)) (s, t)) t := by
  refine ((((hasDerivAt_id t).sub_const c).fun_pow 2).const_mul a
    |>.add_const (m * s)).congr_deriv ?_
  simp
  ring

/-- The singular points with the value `0`: only the critical point for `x = 0`. -/
theorem mem_criticalSet_parabolas_iff {c a : ℝ} (ha : a ≠ 0) (m : ℝ) :
    (q ∈ Manifold.criticalSet (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (familyMap (parabolas c a m)) ∧
      familyMap (parabolas c a m) q = 0) ↔ q = !₂[0, c, 0] := by
  rw [mem_criticalSet_familyMap_iff (contDiff_parabolas c a m)
    (hasDerivAt_parabolas c a m (q 0) (q 1))]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    have h4 : q 1 - c = 0 := by simpa [ha] using h1
    ext i
    fin_cases i
    exacts [congrArg Prod.fst h3, sub_eq_zero.1 h4, h2]
  · rintro rfl
    simp [familyMap, parabolas]

/-- The critical points are fold points. -/
theorem hasForm_parabolas (c m : ℝ) {a : ℝ} :
    (0 < a → IsDefiniteFold (familyMap (parabolas c a m)) !₂[0, c, 0]) ∧
      (a < 0 → IsIndefiniteFold (familyMap (parabolas c a m)) !₂[0, c, 0]) := by
  have h1 : HasDerivAt (fun t : ℝ => 2 * a * (t - c)) (2 * a) c := by
    simpa using ((hasDerivAt_id c).sub_const c).const_mul (2 * a)
  exact ⟨fun ha => hasForm_familyMap_of_pos (q := !₂[0, c, 0]) (H' := fun p => 2 * a * (p.2 - c))
      (contDiff_parabolas c a m) (hasDerivAt_parabolas c a m) (by simp) h1 (by linarith) rfl,
    fun ha => hasForm_familyMap_of_neg (q := !₂[0, c, 0]) (H' := fun p => 2 * a * (p.2 - c))
      (contDiff_parabolas c a m) (hasDerivAt_parabolas c a m) (by simp) h1 (by linarith) rfl⟩

/-- The tangent of the graphic has the slope `m`. -/
theorem range_mfderiv_parabolas (c a m : ℝ) :
    range (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (familyMap (parabolas c a m)) !₂[0, c, 0]) =
      {w : ℝ × ℝ | w.2 = m * w.1} := by
  refine range_mfderiv_familyMap (contDiff_parabolas c a m) ?_ ?_ rfl
  · have h1 := ((hasDerivAt_id (0 : ℝ)).const_mul m).const_add (a * (c - c) ^ 2)
    rw [mul_one] at h1
    exact h1
  · simpa using hasDerivAt_parabolas c a m 0 c

/-- The tangents of the graphic of two families. -/
theorem range_mfderiv_twoParabolas (a b m n : ℝ) :
    range (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (twoFamilies (parabolas 1 a m) (parabolas (-1) b n))
      !₂[0, 1, 0]) = {w : ℝ × ℝ | w.2 = m * w.1} ∧
    range (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (twoFamilies (parabolas 1 a m) (parabolas (-1) b n))
      !₂[0, -1, 0]) = {w : ℝ × ℝ | w.2 = n * w.1} := by
  rw [← range_mfderiv_parabolas 1 a m, ← range_mfderiv_parabolas (-1) b n,
    (twoFamilies_of_pos _ _ (by simp)).mfderiv_eq, (twoFamilies_of_neg _ _ (by simp)).mfderiv_eq]
  exact ⟨rfl, rfl⟩

/-- Two lines of extrema with the value `0` at the points `(0, 1, 0)` and `(0, -1, 0)`. -/
theorem singularPoints_twoParabolas {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (m n : ℝ) :
    singularPoints (twoFamilies (parabolas 1 a m) (parabolas (-1) b n)) {q | q 1 ≠ 0} ∩
      twoFamilies (parabolas 1 a m) (parabolas (-1) b n) ⁻¹' {0} = {!₂[0, 1, 0], !₂[0, -1, 0]} := by
  ext q
  rw [mem_singularPoints_twoFamilies_iff, mem_criticalSet_parabolas_iff ha,
    mem_criticalSet_parabolas_iff hb]
  constructor
  · exact Or.imp And.right And.right
  · rintro (rfl | rfl)
    exacts [Or.inl ⟨by simp, rfl⟩, Or.inr ⟨by simp, rfl⟩]

/-- The two lines of extrema consist of fold points. -/
theorem isFold_twoParabolas {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (m n : ℝ) :
    (IsDefiniteFold (twoFamilies (parabolas 1 a m) (parabolas (-1) b n)) !₂[0, 1, 0] ∨
      IsIndefiniteFold (twoFamilies (parabolas 1 a m) (parabolas (-1) b n)) !₂[0, 1, 0]) ∧
    (IsDefiniteFold (twoFamilies (parabolas 1 a m) (parabolas (-1) b n)) !₂[0, -1, 0] ∨
      IsIndefiniteFold (twoFamilies (parabolas 1 a m) (parabolas (-1) b n)) !₂[0, -1, 0]) := by
  have h1 := twoFamilies_of_pos (q := !₂[0, 1, 0]) (parabolas 1 a m) (parabolas (-1) b n) (by simp)
  have h2 := twoFamilies_of_neg (q := !₂[0, -1, 0]) (parabolas 1 a m) (parabolas (-1) b n) (by simp)
  exact ⟨(lt_or_gt_of_ne ha).symm.imp (fun h => ((hasForm_parabolas 1 m).1 h).congr h1)
      fun h => ((hasForm_parabolas 1 m).2 h).congr h1,
    (lt_or_gt_of_ne hb).symm.imp (fun h => ((hasForm_parabolas (-1) n).1 h).congr h2)
      fun h => ((hasForm_parabolas (-1) n).2 h).congr h2⟩

end Families

end Published3.PlaneMap
