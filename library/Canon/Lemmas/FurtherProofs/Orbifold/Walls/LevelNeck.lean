/-
The place of a wall is the level of a neck.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.NestedNecks
import Canon.Lemmas.FurtherProofs.Orbifold.Metrics.Agree
import Canon.Lemmas.FurtherProofs.Orbifold.Walls.Basic

/-!
# Walls are necks

`Wall.exists_isLevelNeck`: the place of a wall, in another scale, is the level of a neck.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type} [TopologicalSpace M]
  [OrbifoldSpace I M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {N : FloerSlice} {r δ : ℝ}

/-- **Walls are necks.** -/
theorem Wall.exists_isLevelNeck (w : Wall F N.datum r) (hδ : 0 < δ) (hδr : δ ≤ r + 4) :
    ∃ c : OpenPartialHomeomorph (ℝ × N.Space) M,
      IsLevelNeck F N c (fun _ => .refl ℝ ℍ[ℝ]) (fun x => w.place x / δ) ∧
        ∀ p, c p = w.map (δ * p.1, p.2) := by
  obtain ⟨σ, hσs, -, hσ, hσ'⟩ := PropertyP.exists_smooth_inverse (f := fun t => δ * t)
    (isOpen_Ioo (a := (-1 : ℝ)) (b := 1)) (convex_Ioo _ _) (by fun_prop) fun t _ => by
      simpa using hδ
  have h1 := (MetricBundle.AgreesAlong.refl N.bundle.toMetricBundle).prod (τ := σ)
    (by rw [hσ]; fun_prop) hσ' fun t _ => by simpa [hσ] using hδ
  have h2 : N.bundle.cylinder.AgreesAlong (F.stretch w.metric).toMetricBundle w.map :=
    ⟨w.isIdentification.toIsIdentification.isPositive, w.isIdentification.isCovered⟩
  have h3 := (h1.trans h2).trans (F.toMetricBundle.agreesAlong_stretch w.metric)
  have hs {t : ℝ} (ht : t ∈ Ioo (-1) 1) (y : N.Space) : (δ * t, y) ∈ w.map.source := by
    rw [w.source_eq]
    constructor
    · constructor <;> nlinarith [ht.1, ht.2]
    · trivial
  have hσ1 {p : ℝ × N.Space} (hp : p.1 ∈ Ioo (-1) 1) :
      w.place (w.map (σ p.1, p.2)) = δ * p.1 := by
    rw [hσ]
    exact w.place_map (hs hp p.2)
  let c := ((σ.prod (.refl N.Space)).trans w.map).trans (.refl M)
  have hc (p) : c p = w.map (δ * p.1, p.2) := congrArg (fun t => w.map (t, p.2)) (congrFun hσ p.1)
  have hcs : c.source = Ioo (-1) 1 ×ˢ univ := by
    ext p
    refine ⟨fun hp => hσs ▸ hp.1.1, fun hp => ⟨⟨⟨hσs.ge hp.1, trivial⟩, ?_⟩, trivial⟩⟩
    show (σ p.1, p.2) ∈ w.map.source
    rw [hσ]
    exact hs hp.1 p.2
  have hcp {p : ℝ × N.Space} (hp : p.1 ∈ Ioo (-1) 1) : w.place (c p) / δ = p.1 := by
    rw [hc, w.place_map (hs hp p.2), mul_div_cancel_left₀ _ hδ.ne']
  refine ⟨c, ?_, hc⟩
  exact {
    isPositive := h3.isPositive
    map_mul := fun _ _ _ => rfl
    isCovered := h3.isCovered
    source_eq := hcs
    continuous := w.continuous_place.div_const δ
    apply_neck := fun t y ht => hcp (p := (t, y)) ht
    mem_target := fun x hx => by
      have h4 : x ∈ w.map.target := w.mem_target_iff.2 (abs_lt.2 ⟨by
        linarith [(lt_div_iff₀ hδ).1 hx.1], by linarith [(div_lt_iff₀ hδ).1 hx.2]⟩)
      obtain ⟨p, hp, rfl⟩ := w.map.image_source_eq_target.ge h4
      rw [w.place_map hp] at hx
      have h5 := c.map_source (hcs.ge (⟨hx, trivial⟩ : (p.1 / δ, p.2) ∈ Ioo (-1) 1 ×ˢ univ))
      rwa [hc, mul_div_cancel₀ _ hδ.ne'] at h5 }

end FurtherProofs.Orbifold
