/-
The identifications of the lines over classes commute with the transports.
-/
import Canon.Lemmas.ChernSimons.Prequantum.Transport
import Canon.Lemmas.FurtherTheory.ChernSimons.Prequantum.DescentFrames
import Canon.Lemmas.FurtherTheory.ChernSimons.Prequantum.GaugeFamily
import Canon.Lemmas.FurtherTheory.ChernSimons.Prequantum.LineLifts
import Canon.Lemmas.FurtherTheory.ChernSimons.Prequantum.Stabilisers

/-!
# Lifts and transports over the classes

Along two smooth paths in `𝒜♭_*` with the same classes the identifications of the lines commute,
near every time, with the transports: locally a smooth family of gauge transformations joins the
paths. With the properties of lifts and transports this gives the data of the descent of the line
bundle.

## Main results

* `ChernSimons.exists_transport_comp_gaugeLiftMap`
* `ChernSimons.StarModuli.lineData_gaugeLiftMap`
-/

open Bundle MulOpposite Set Manifold
open scoped Manifold ContDiff

noncomputable section

namespace ChernSimons

open SurfaceBundle

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [T2Space G] [SecondCountableTopology G] [CompactSpace G]
  [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [IsTopologicalGroup G]
  {EG BG : Type} [TopologicalSpace EG] [TopologicalSpace BG] [MulAction G EG] {ξ : EG → BG}
  {lam : AlgebraicTopology.singularCohomologyB ℤ BG ℤ 4} {D : UniversalData I G ξ lam}
  {P : SurfaceBundle I G}

omit [SecondCountableTopology G] in
/-- Near every time, the identifications of the lines along two smooth paths in `𝒜♭_*` with the
same classes commute with the transports. -/
theorem exists_transport_comp_gaugeLiftMap {γ γ' : ℝ → flatStar D P}
    (hγ : P.IsSmoothFamily fun t => (γ t).1) (hγ' : P.IsSmoothFamily fun t => (γ' t).1)
    (h : ∀ t, StarModuli.mk D P (γ' t) = StarModuli.mk D P (γ t)) (t₀ : ℝ) :
    ∃ ε > (0 : ℝ), ∀ a ∈ Metric.ball t₀ ε, ∀ b ∈ Metric.ball t₀ ε, ∀ T T',
      IsTransport D P (fun t => (γ t).1) a b T → IsTransport D P (fun t => (γ' t).1) a b T' →
        T.comp (gaugeLiftMap (γ' a) (γ a)) = (gaugeLiftMap (γ' b) (γ b)).comp T' := by
  obtain ⟨O, hO, ht₀, φ, hφ, hpull⟩ := exists_gaugeFamily hγ' hγ (fun t => (γ' t).2.1)
    (fun t => (γ t).2.1) (fun t => StarModuli.exists_gauge (h t).symm) t₀
    fun θ hθ => ((γ t₀).2.2.1 θ).1 hθ
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hO t₀ ht₀
  let f : ContDiffBump t₀ := ⟨δ / 4, δ / 2, by linarith, by linarith⟩
  let r : ℝ → ℝ := fun t => t₀ + f t * (t - t₀)
  have hr : ContDiff ℝ ∞ r := contDiff_const.add (f.contDiff.mul (contDiff_id.sub contDiff_const))
  have hrO : ∀ t, r t ∈ O := fun t => hball <| by
    show dist (t₀ + f t * (t - t₀)) t₀ < δ
    rw [Real.dist_eq, add_sub_cancel_left, abs_mul, abs_of_nonneg f.nonneg]
    by_cases ht : t ∈ Metric.ball t₀ (δ / 2)
    · rw [Metric.mem_ball, Real.dist_eq] at ht
      calc f t * |t - t₀| ≤ 1 * |t - t₀| := mul_le_mul_of_nonneg_right f.le_one (abs_nonneg _)
        _ < δ := by linarith
    · rw [f.zero_of_le_dist (by simpa [Metric.mem_ball] using ht), zero_mul]
      exact hδ
  refine ⟨δ / 4, by linarith, fun a ha b hb => ?_⟩
  have hid : ∀ t ∈ Metric.ball t₀ (δ / 4), r t = t := fun t ht => by
    show t₀ + f t * (t - t₀) = t
    rw [f.one_of_mem_closedBall (Metric.ball_subset_closedBall ht)]
    ring
  have key : ∀ a' b', r a = a' → r b = b' → ∀ T T',
      IsTransport D P (fun t => (γ t).1) a' b' T → IsTransport D P (fun t => (γ' t).1) a' b' T' →
        T.comp (gaugeLiftMap (γ' a') (γ a')) = (gaugeLiftMap (γ' b') (γ b')).comp T' := by
    rintro _ _ rfl rfl T T' hT hT'
    obtain ⟨Ψa, hΨa, -⟩ := exists_isGaugeLift D (hpull (r a) (hrO a))
    obtain ⟨Ψb, hΨb, -⟩ := exists_isGaugeLift D (hpull (r b) (hrO b))
    rw [gaugeLiftMap_eq (hpull _ (hrO a)) hΨa, gaugeLiftMap_eq (hpull _ (hrO b)) hΨb]
    have hsm : ContMDiff (𝓘(ℝ, ℝ).prod P.IQ) P.IQ ∞
        fun z : ℝ × P.bundle.E => (φ (r z.1)).toDiffeomorph z.2 :=
      hφ.comp_contMDiff ((hr.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)
        fun z => ⟨hrO z.1, Set.mem_univ _⟩
    obtain ⟨K, k, hK, -⟩ := SurfaceBundle.exists_classifyingFamily (D := D) (hγ.comp hr)
    obtain ⟨K', k', hK', -⟩ := SurfaceBundle.exists_classifyingFamily (D := D) (hγ'.comp hr)
    exact (IsTransport.comp_isGaugeLift_of_flat (γ := fun t => (γ' (r t)).1)
      (γ' := fun t => (γ (r t)).1) (fun t => (γ' (r t)).2.1) (Φ := fun t => φ (r t)) hsm
      (fun t => hpull _ (hrO t)) ⟨K', hK'⟩ ⟨K, hK⟩ (hT'.reparam hγ' hr) (hT.reparam hγ hr)
      hΨa hΨb).symm
  exact key a b (hid a ha) (hid b hb)

omit [SecondCountableTopology G] in
variable (D P) in
/-- The identifications of the lines over the classes have the properties that the descent
uses. -/
theorem StarModuli.lineData_gaugeLiftMap : StarModuli.LineData D P gaugeLiftMap where
  isometry _ _ := isIsometry_gaugeLiftMap
  refl := gaugeLiftMap_self
  trans _ _ _ h h' := (gaugeLiftMap_comp h h').symm
  exists_transport _ hγ a b := (exists_isTransport hγ a b).imp fun _ hT => ⟨hT.1, hT.2.2⟩
  transport_comp _ hγ _ _ _ _ _ _ h h' h'' := h.comp_eq hγ h' h''
  transport_reparam _ hγ _ hr _ _ _ _ h h' := h.reparam_eq hγ hr h'
  transport_lift _ _ hγ hγ' h := exists_transport_comp_gaugeLiftMap hγ hγ' h

end ChernSimons
