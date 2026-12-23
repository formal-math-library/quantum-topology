/-
Circles on a face of a lens have dual ones that bound in the lens.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Flips.Proofs.CrossingCircles
import Canon.Lemmas.FurtherProofs.FloerNaturality.Flips.Proofs.LensArcs
import Canon.Lemmas.FurtherProofs.FloerNaturality.Flips.Proofs.LensFoldings
import Canon.Lemmas.FurtherProofs.FloerNaturality.Flips.Proofs.MovedDiscs

/-!
# Dual circles on the boundary of a lens

A circle of a surface is crossed once by another one, and that one can be chosen so that it crosses
the hole of a lens along a diameter. The rest of it is an arc, and the double of the arc is a circle
on the boundary of the lens which bounds in the lens.

## Main results

* `FurtherProofs.FloerNaturality.SideReading.Lens.exists_dual`: the dual circle.
-/

noncomputable section

open CategoryTheory Set Metric Topology Canon FloerAnalysis FurtherTheory.FloerNaturality
open scoped Manifold ContDiff

universe u v

namespace FurtherProofs.FloerNaturality

/-- A round hole can be turned such that the basepoint is off the first axis. -/
theorem IsRoundHole.exists_turn {F : BasedSurface} {e : F → ℝ}
    {d : EuclideanSpace ℝ (Fin 2) → F} {c : ℝ} (h : IsRoundHole e d c)
    {y : EuclideanSpace ℝ (Fin 2)} (hy : y ≠ 0) :
    ∃ d₁, IsRoundHole e d₁ c ∧ ∀ x, d₁ (EuclideanSpace.single 0 x) ≠ d y := by
  obtain ⟨A, hA⟩ : ∃ A : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2),
      ∀ x, A (EuclideanSpace.single 0 x) ≠ y := by
    by_cases h1 : y 1 = 0
    · refine ⟨LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap 0 1), fun x hx => hy ?_⟩
      have h0 : y 0 = 0 := by simp [← hx]
      ext i
      fin_cases i
      exacts [h0, h1]
    · exact ⟨.refl ℝ _, fun x hx => h1 (by simp [← hx])⟩
  have hb : d ∘ A '' closedBall 0 1 = d '' closedBall 0 1 := by
    rw [image_comp, A.image_closedBall, map_zero]
  refine ⟨d ∘ A, ⟨h.mem_Ioo, fun x => ?_, h.injective.comp A.injective, fun x => ?_,
    fun z hz => ?_⟩, fun x hx => hA x (h.injective hx)⟩
  · exact (A.toContinuousLinearEquiv.toDiffeomorph.isLocalDiffeomorph x).comp _ _
      (h.isLocalDiffeomorph _)
  · rw [hb, h.le_iff]
  · rw [Function.comp_apply, h.apply_eq _ (by simpa using hz), A.norm_map]

variable {X : BasedThreeManifold} {C : Type u} [Category.{v} C] {S : SideFunctor X C}
  {T : BendTheory C} {V : BasedSide X} {R : SideReading S T}

/-- A change of parameter by a translation. -/
private theorem isParameterChange_add (x : ℝ) :
    SimpleClosedCurve.IsParameterChange fun t => x + t where
  contDiff := by fun_prop
  deriv_ne_zero t := by simp
  exists_shift := ⟨1, .inl rfl, fun t => by push_cast; ring⟩

/-- **Dual circles.** A circle on the pushed face of the lens is crossed once by a circle that
bounds in the lens. -/
theorem SideReading.Lens.exists_dual (L : R.Lens V) {d : EuclideanSpace ℝ (Fin 2) → R.surface V}
    {c : ℝ} (hd : IsRoundHole L.height d c) {u : R.surface V → R.surface L.side}
    (hu : ∀ x, c < L.height x →
      R.incl L.side (u x) = L.flow (2 + 2 * L.height x) (R.incl V x))
    {K : Set (R.surface V)} (hK : IsCompact K) (h : K ⊆ {x | c < L.height x})
    (hc : IsConnected Kᶜ) {γ : SimpleClosedCurve (𝓡 2) (R.surface V)} (hγ : γ.range ⊆ K)
    {γ' : SimpleClosedCurve (𝓡 2) (R.surface L.side)} (hγ' : ∀ t, γ' t = u (γ t)) {s : ℝ}
    (hs : γ s ∉ closure (K \ γ.range)) :
    ∃ δ : SimpleClosedCurve (𝓡 2) (R.surface L.side), (R.surface L.side).point ∉ δ.range ∧
      (T.upper (R.pair L.side)).Bounds δ ∧ γ'.IsTransverse δ ∧ δ.range ∩ u '' K = {γ' s} := by
  have hcI := hd.mem_Ioo
  have hf := L.isFold.half_lt_apply (s := 1) (by norm_num)
  have hf' := L.isFold.apply_one_le
  obtain ⟨β₀, hβ₀, hKβ⟩ := exists_crossing (R.surface V).surface.orientation hK.isClosed
    hc.isPreconnected hγ hs
  obtain ⟨t₁, ht₁⟩ := (hKβ.ge rfl).2
  have ht₀ : β₀ (t₁ + 1 / 2) ∉ K := fun h1 => by
    obtain ⟨n, hn⟩ := β₀.injective_mod _ _ ((hKβ.le ⟨h1, t₁ + 1 / 2, rfl⟩).trans ht₁.symm)
    have h2 : (((-2 * n : ℤ)) : ℝ) = ((1 : ℤ) : ℝ) := by push_cast; linarith
    have h3 := Int.cast_injective h2
    omega
  -- the round hole
  obtain ⟨w, hw, hwp⟩ : (R.surface V).point ∈ d '' closedBall 0 1 :=
    (hd.le_iff _).1 (by rw [L.isLensHeight.apply_point]; linarith [hcI.1])
  have hw0 : w ≠ 0 := fun h0 => by
    have h1 := hd.apply_eq w hw
    rw [hwp, L.isLensHeight.apply_point, h0, norm_zero] at h1
    linarith [hcI.2]
  obtain ⟨d₁, hd₁, hd₁w⟩ := hd.exists_turn hw0
  rw [hwp] at hd₁w
  obtain ⟨r, hr, hr2, -, -⟩ := hd₁.exists_radius (b := -L.fold 1)
    ⟨by linarith [hcI.2], by linarith [hcI.1]⟩
  have hr1 : r < 1 := by nlinarith [hr.1, hr.2, hcI.1]
  -- the circle through the hole
  obtain ⟨g, ε, hgK, hε, hgd, hgb⟩ := exists_diameter (R.surface V).surface.orientation hK.isClosed
    hc.isPreconnected hd₁.isLocalDiffeomorph hd₁.injective
    (fun y hy h1 => ((hd₁.le_iff _).2 ⟨y, hy, rfl⟩).not_gt (h h1)) β₀ ht₀
  set t₀ := t₁ + 1 / 2
  have hpar := isParameterChange_add (t₀ + ε * r)
  set β := (β₀.mapDiffeomorph g).reparam _ hpar
  have hβ : ∀ t, β t = g (β₀ (t₀ + ε * r + t)) := fun t => rfl
  have hβr : β.range = g '' β₀.range :=
    ((β₀.mapDiffeomorph g).range_reparam hpar).trans (range_comp g β₀)
  have hεr : ε * r < 1 / 2 := by nlinarith [hε.1, hε.2, hr.1]
  have hεr0 : 0 < ε * r := mul_pos hε.1 hr.1
  -- the height of the circle in the hole
  have hβd : ∀ x ∈ Icc (-1 : ℝ) 1, ∀ m : ℤ, β (ε * (x - r) + m) = d₁ (EuclideanSpace.single 0 x) :=
    fun x hx m => by
      have h1 := β₀.periodic.int_mul m (t₀ + ε * x)
      rw [mul_one] at h1
      rw [hβ, ← hgd x hx, ← h1]
      ring_nf
  have hβh : ∀ x ∈ Icc (-1 : ℝ) 1, ∀ m : ℤ,
      L.height (β (ε * (x - r) + m)) = -L.fold 1 - 5 / 4 * (r ^ 2 - x ^ 2) := fun x hx m => by
    rw [hβd x hx, hd₁.apply_eq _ (mem_closedBall_zero_iff.2 (by simpa using abs_le.2 hx)), hr2]
    simp
    ring
  have hβx : ∀ t, L.height (β t) ≤ c → ∃ x ∈ Icc (-1 : ℝ) 1, ∃ m : ℤ, t = ε * (x - r) + m :=
    fun t ht => by
      obtain ⟨x, hx, m, hm⟩ := hgb _ ((hd₁.le_iff _).1 ht)
      exact ⟨x, hx, m, by linarith⟩
  have h1 : (R.surface V).point ∉ β.range := by
    rintro ⟨t, ht⟩
    obtain ⟨x, hx, m, rfl⟩ := hβx t (by
      rw [show β t = _ from ht, L.isLensHeight.apply_point]
      exact hcI.1.le)
    exact hd₁w x ((hβd x hx m).symm.trans ht)
  have h2 : ∀ t, L.height (β t) = -L.fold 1 → deriv (fun s => L.height (β s)) t ≠ 0 :=
    fun t ht h3 => by
      obtain ⟨x, hx, m, rfl⟩ := hβx t (by rw [ht]; linarith [hcI.1])
      rw [hβh x hx] at ht
      have hx1 : |x| < 1 := (sq_lt_one_iff_abs_lt_one x).1 (by nlinarith [hr.1])
      have h4 := (((L.isLensHeight.isMorseFunction.1.comp β.contMDiff_toFun).contDiff.differentiable
        (by simp) (ε * (x - r) + m)).hasDerivAt.comp x
          ((((hasDerivAt_id' x).sub_const r).const_mul ε).add_const (m : ℝ)))
      have h5 : HasDerivAt (fun x => -L.fold 1 - 5 / 4 * (r ^ 2 - x ^ 2)) (5 / 2 * x) x :=
        (((((hasDerivAt_id' x).pow 2).const_sub _).const_mul (5 / 4)).const_sub _).congr_deriv
          (by ring)
      have h6 := (h5.congr_of_eventuallyEq (Filter.mem_of_superset (Icc_mem_nhds (abs_lt.1 hx1).1
        (abs_lt.1 hx1).2) fun y hy => hβh y hy m)).unique h4
      erw [h3, zero_mul] at h6
      nlinarith [hr.1]
  have h3 : ∀ t ∈ Ico (0 : ℝ) 1, (-L.fold 1 ≤ L.height (β t) ↔ t ≤ 1 - 2 * (ε * r)) :=
    fun t ht => by
      constructor
      · refine fun h4 => le_of_not_gt fun h5 => ?_
        have h6 : |(t - 1) / ε + r| < r := by
          have h7 := (lt_div_iff₀ hε.1 (a := -2 * r) (b := t - 1)).2 (by linarith)
          have h8 := div_neg_of_neg_of_pos (sub_neg.2 ht.2) hε.1
          exact abs_lt.2 ⟨by linarith, by linarith⟩
        have h7 := hβh ((t - 1) / ε + r) (abs_le.1 (h6.trans hr1).le) 1
        rw [add_sub_cancel_right, mul_div_cancel₀ _ hε.1.ne', Int.cast_one, sub_add_cancel] at h7
        nlinarith [sq_lt_sq' (abs_lt.1 h6).1 (abs_lt.1 h6).2]
      · refine fun h4 => le_of_not_gt fun h5 => ?_
        obtain ⟨x, hx, m, rfl⟩ := hβx t (by linarith [hcI.1])
        rw [hβh x hx] at h5
        have h6 := abs_lt.1 (abs_lt_of_sq_lt_sq (a := x) (b := r) (by linarith) hr.1.le)
        have h7 : 0 < ε * (r - x) := mul_pos hε.1 (by linarith)
        have h8 : 0 < ε * (r + x) := mul_pos hε.1 (by linarith)
        have h9 : (0 : ℝ) < m := by linarith [ht.1]
        have h10 : (m : ℝ) < 1 := by linarith
        have h11 : 0 < m := Int.cast_pos.1 h9
        have h12 : m < 1 := by exact_mod_cast h10
        omega
  obtain ⟨δ, hδw, hδr, hδ, hδt⟩ := L.exists_double h1 h2 ⟨by linarith, by linarith⟩ h3
  have hγK : ∀ t, γ t ∈ K := fun t => hγ ⟨t, rfl⟩
  have hT : ∀ x ∈ K, 2 + 2 * L.height x ∈ Icc (-4 : ℝ) 4 := fun x hx =>
    ⟨by linarith [hcI.1, show c < L.height x from h hx], by linarith [(L.isLensHeight.mem_Icc x).2]⟩
  have hKβ' : ∀ x ∈ K, x ∈ β.range → x = γ s := fun x hx hxβ => by
    rw [hβr] at hxβ
    obtain ⟨y, hy, hyx⟩ := hxβ
    exact hKβ.le ⟨hx, g.injective (hyx.trans (hgK x hx).symm) ▸ hy⟩
  refine ⟨δ, hδw, hδ, hδt (γ := γ) (fun t => hcI.1.trans (h (hγK t)))
    (fun t => by rw [hγ', hu _ (h (hγK t))]) ?_, Subset.antisymm ?_ ?_⟩
  · exact (isTransverse_image (u := g) (γ' := γ) (δ' := β₀.mapDiffeomorph g)
      (fun x _ => g.isLocalDiffeomorph x) g.injective.injOn (fun t => (hgK _ (hγK t)).symm)
      (fun t => rfl) hβ₀).of_range_eq rfl ((β₀.mapDiffeomorph g).range_reparam hpar)
  · rintro _ ⟨hy, x, hx, rfl⟩
    rw [hδr] at hy
    obtain ⟨x', hx', t, ht, hxt⟩ := hy
    rw [hu x (h hx)] at hxt
    obtain rfl := (L.eq_of_flow_eq hxt).2
    rw [hKβ' x hx hx', ← hγ', mem_singleton_iff]
  · rintro _ rfl
    refine ⟨?_, γ s, hγK s, (hγ' s).symm⟩
    rw [hδr]
    refine ⟨γ s, ?_, _, hT _ (hγK s), by rw [hγ', hu _ (h (hγK s))]⟩
    rw [hβr, ← hgK _ (hγK s)]
    exact mem_image_of_mem _ ⟨t₁, ht₁⟩

end FurtherProofs.FloerNaturality

end
