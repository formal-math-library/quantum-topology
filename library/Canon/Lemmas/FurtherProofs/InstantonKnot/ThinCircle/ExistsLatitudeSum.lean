/-
Existence of the sums along the circles of latitude.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.ThinCircle.LatitudeSum
import Canon.Lemmas.FurtherProofs.InstantonKnot.ThinCircle.PlaneSide
import Canon.Lemmas.FurtherProofs.InstantonKnot.ThinCircle.SumFamily

/-!
# Existence of the sums along the circles of latitude

A sum of a cylinder and the projective plane along the circle in the middle has a family of metrics
and perturbations, one for each circle of latitude: a motion of the plane takes the circle in the
middle to the others, and the metrics of the plane are moved back along it.

## Main result

* `FurtherProofs.InstantonKnot.CircleSum.exists_latitudeSum`
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold Kirby

noncomputable section

namespace FurtherProofs.InstantonKnot.CircleSum

open Circuit

variable {N : SliceDatum (𝓡 3)} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] [T2Space M] [SigmaCompactSpace M]
  [BoundarylessManifold I M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {W : F.Cobordism (fun _ : Fin 1 => N) fun _ : Fin 1 => N} {b w r : ℝ}
  {ψ : ℝ → ProjectivePlane ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ ProjectivePlane}

/-- **Sums along the circles of latitude.**  A sum of a cylinder and the projective plane along the
circle in the middle has metrics and terms for all circles. -/
theorem exists_latitudeSum
    (S : CircleSum N.Slice ProjectivePlane M (latitudeMap (1 / 2)) Real.pi)
    (hS : N.bundle.toMetricBundle.cylinder.IsIdentification F.toMetricBundle S.outer)
    (hS' : latitudeFrame.IsPositive T S.inner) {V : ProjectivePlane → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    (hmul : ∀ x p q, V x (p * q) = V x p * V x q)
    (hV : latitudeBundle.IsCovered F.toMetricBundle S.inner V)
    (hW : ∀ p, (W.endAt (.inl 0)).map p = S.outer (p.1 - 1, p.2))
    (hW' : ∀ p, (W.endAt (.inr 0)).map p = S.outer (p.1 + 1, p.2))
    (h2 : S.size 2 < 1) (hb : S.size 2 < b)
    (hN : DependsOn N.term.majorant.toFun (S.tube '' {p | ‖p.2‖ ≤ b})ᶜ)
    (hψ : IsLatitudeMotion ψ (4 * w)) (h0 : 0 < w) (hw : w < 1 / 32)
    (hF : ∀ t ∈ Ioo (0 : ℝ) 1, ∃ G, IsFrozen t w G) (hSw : S.radius 2 < w / 4)
    (hr : S.radius 0 < r) (hr' : r < S.radius 1) :
    ∃ (hu : IsClosed (latitudeMap (1 / 2) '' {v | ‖v.2‖ ≤ r})) (D : LatitudeSum W),
      D.width = w ∧ D.sum = S.shrink le_rfl (S.strictMono_size (by decide)) hr.le hr' hu ∧
        (∀ c, ∀ C ⊆ (latitudeMap (1 / 2) '' {v | ‖v.2‖ ≤ w})ᶜ,
          (D.family c).IsOff (D.sum.inner '' C)) ∧
        (∀ c, (D.family c).IsInside
          (S.inner '' (latitudeMap (1 / 2) '' {v | ‖v.2‖ ≤ S.radius 2})ᶜ)) ∧
        ∃ r₀ > 0, r₀ < r ∧ ∃ (hu₀ : IsClosed (latitudeMap (1 / 2) '' {v | ‖v.2‖ ≤ r₀}))
          (f : (Fin 3 → ℝ) → ℝ), D.IsJoined (S.inner.restrOpen _ hu₀.isOpen_compl) V
            fun p => f fun j => share j p := by
  obtain ⟨r₀, hr₀, hr₀'⟩ := exists_between hr
  obtain ⟨r₁, hr₁, hr₁'⟩ := exists_between hr₀'
  have hr₀0 : 0 < r₀ := S.radius_pos.trans hr₀
  have hrw : r < w / 4 := hr'.trans ((S.strictMono_radius (by decide)).trans hSw)
  obtain ⟨T₁, F₁, g, G, U, hu₀, k1, k2, k3, k4, k5, k7, k6⟩ := S.exists_isLatitude hS' hmul hV hψ h0
    hw hF hr₀ (by linarith)
  have hu : IsClosed (latitudeMap (1 / 2) '' {v | ‖v.2‖ ≤ r}) := by
    rw [← (k4 0).1]
    exact ((U 0).isCompact_core Real.pi_pos (by norm_num) (by linarith)).isClosed
  let S₁ := S.shrink le_rfl (S.strictMono_size (by decide)) hr₀.le (hr₀'.trans hr') hu₀
  have ha : ContDiff ℝ ∞ fun s : ℝ => latitudeScale s.sigmoid := by
    have h3 : ContDiff ℝ ∞ Real.sigmoid := contDiff_sigmoid.of_le le_top
    exact (contDiff_const.mul h3).mul (contDiff_const.sub h3)
  -- the cut-off function
  let d (x : Fin 3 → ℝ) : ℝ := (1 / 2 - x 1) ^ 2 + x 2
  let f (x : Fin 3 → ℝ) : ℝ := Real.smoothTransition ((d x - r₁ ^ 2) / (r ^ 2 - r₁ ^ 2))
  have hr₁0 : r₁ ^ 2 < r ^ 2 := pow_lt_pow_left₀ hr₁' (by linarith) two_ne_zero
  have hd : ContMDiff (𝓡 4) 𝓘(ℝ) ∞ fun p : ProjectivePlane => d fun j => share j p :=
    ((contMDiff_const.sub (contMDiff_share 1)).pow 2).add (contMDiff_share 2)
  have hcore {r : ℝ} (h0 : 0 ≤ r) (hr : r < 1 / 8) (p : ProjectivePlane) :
      p ∉ latitudeMap (1 / 2) '' {v | ‖v.2‖ ≤ r} ↔ r ^ 2 < d fun j => share j p := by
    rw [latitudeMap_image_eq h0 hr, mem_ofPred_eq, not_le]
  have hf : tsupport (fun p : ProjectivePlane => f fun j => share j p) ⊆ S₁.inner.source := by
    refine (closure_minimal (t := {p : ProjectivePlane | r₁ ^ 2 ≤ d fun j => share j p})
      (fun p hp => ?_) (isClosed_le continuous_const hd.continuous)).trans fun p hp => ?_
    · by_contra h6
      exact hp (Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.2 (not_le.1 h6).le) (sub_nonneg.2 hr₁0.le)))
    · exact S₁.source_inner.ge ((hcore hr₀0.le (by linarith) p).2
        ((pow_lt_pow_left₀ hr₁ hr₀0.le two_ne_zero).trans_le hp))
  obtain ⟨G', Q, h6, h3, h4, h5⟩ := S₁.exists_family (R := w)
    (hS.restrOpen (S.isTube.isClosed_tubeBox _).isOpen_compl) k6 hW hW' h2 hb hN U k4 k1 k2 k5 ha
    Real.pi_pos (by linarith) (hSw.trans (by linarith)) hr₀' hr' hu
    (φ := fun p => f fun j => share j p)
    (Real.smoothTransition.contDiff.contMDiff.comp ((hd.sub contMDiff_const).div_const _))
    (fun p => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩) hf fun p hp =>
      Real.smoothTransition.one_of_one_le ((one_le_div (sub_pos.2 hr₁0)).2 (sub_le_sub_right
        ((hcore (by linarith) (by linarith) p).1 hp).le _))
  have : Nonempty (Family F ℝ) := ⟨(h3 1 one_pos).choose⟩
  choose! P hP using h3
  have hmax (c : ℝ) : 0 < (if 0 < c then c else 1) := by split_ifs <;> positivity
  refine ⟨hu, {
    sum := S₁.shrink le_rfl (S₁.strictMono_size (by decide)) hr₀'.le hr' hu
    width := w
    width_lt := hw
    radius_lt := hSw
    motion := ψ
    isLatitudeMotion := hψ
    frame := T₁
    bundle := F₁
    planeMetric := G
    gauge := g
    isLatitude := k3
    tube := U
    map_tube := fun s => (k4 s).1
    gauge_tube := fun s => (k4 s).2
    metric := G'
    family := fun c => P (if 0 < c then c else 1)
    metric_family := fun c => (hP _ (hmax c)).1
    fixedTerm := Q
    isOver := fun c => (hP _ (hmax c)).2.1
    isSplit := fun {c} hc s => by
      have h := (hP c hc).2.2.2.2 s
      simpa only [if_pos hc] using h
    isSplit_fixedTerm := h4
    metric_congr := fun s s' x hx => h5 s s' x hx }, rfl,
      S.shrink_shrink le_rfl _ hr₀.le _ hu₀ le_rfl _ hr₀'.le hr' hu,
      fun c => (hP _ (hmax c)).2.2.1, fun c => (hP _ (hmax c)).2.2.2.1, r₀, hr₀0, hr₀', hu₀, f, k6,
      fun v hp => k7 _ hp.2 v, k2, fun s _ hp => (h6 s).1 _ hp, fun s _ hx => (h6 s).2 _ hx⟩

end FurtherProofs.InstantonKnot.CircleSum
