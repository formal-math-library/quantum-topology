/-
The closed manifold in the bordism of an excision.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Join.Proofs.TubeNeck
import Canon.Lemmas.FurtherProofs.Orbifold.Join.Basic
import Canon.Lemmas.FurtherProofs.Orbifold.Join.Polar
import Canon.Lemmas.FurtherProofs.TightWeb.Proofs.SumSlices

/-!
# The part of the closed manifold

The cylinder over the closed manifold without the tubes round the tori is the copy of a bordism over
manifolds.

## Main result

* `FurtherProofs.TightWeb.IsHopfSum.exists_isIsomorphism`
-/

open Set Topology
open scoped Manifold ContDiff Quaternion

namespace FurtherProofs.TightWeb

open Orbifold OrbifoldSpace
open FarTopology.Excision (torusAngles)
open InstantonKnot.Join (far collarTube earlyEnd isOpenEmbedding_collar tubeNeck)
open Join (tube polar)
open Manifold (FlatTorus)

/-- **The part of the closed manifold** is the copy of a bordism over manifolds. -/
theorem IsHopfSum.exists_isIsomorphism {ι Y : Type}
    [OrbifoldSpace (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)]
    {T₀ : MetricFrame (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 3}
    {F₀ : QuaternionBundle T₀} [TopologicalSpace Y] [OrbifoldSpace (𝓡 3) Y]
    {T : MetricFrame (𝓡 3) Y 3} {F : QuaternionBundle T} {A K : InstantonKnot.FloerSlice}
    {P : A.Space → Matrix (Fin 2) (Fin 2) ℂ} {U : ι → (Circle × Circle) × ℝ → A.Space}
    {a : A.Space → Y}
    {b : ι → OpenPartialHomeomorph (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) Y}
    {u : Bool → OpenPartialHomeomorph (ℝ × Σ _ : ι, Circle × Circle) Y}
    (hY : IsHopfSum F₀ A.marked.orientation P U F a b u) (hs : IsSharp (𝓡 3) Y)
    (hP : ∀ i p, P (U i p) = torusLine p.1)
    {u₀ : ι → FlatTorus 2 × ℝ → A.Space} (hu : ∀ i, IsOpenEmbedding (u₀ i))
    (hu' : ∀ i s x, u₀ i (s, x) = U i (torusAngles s, x)) {N L : FloerSlice}
    {φ : A.Space ≃ₜ N.Space} {φ' : K.Space ≃ₜ L.Space} {e : K.Space ≃ₜ FlatTorus 2 × Circle}
    {R₀ : InstantonKnot.Bordism (Sum.elim (fun _ : Unit => A) fun _ : ι => K)
      (Sum.elim (fun _ : Unit => A) InstantonKnot.noSlice)}
    {T₁ : InstantonKnot.MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × A.Space) 4} {c V}
    (hT : T₁.IsOriented (Manifold3.realLine.prod A.marked.orientation))
    (hR₀ : R₀.IsLined T₁ (fun x => P x.2) (⋃ i, collarTube (u₀ i) '' {x | ‖x.2‖ ≤ 1})ᶜ
      (Sum.rec (fun _ x => (x.1 - far, x.2))
        fun i => earlyEnd (tubeNeck (isOpenEmbedding_collar (hu i)) e))
      (Sum.rec (fun _ x => (x.1 + far, x.2)) fun k => k.elim) c V)
    {R₁ R : Bordism (Sum.elim (fun _ : Unit => N) fun _ : ι => L)
      (Sum.elim (fun _ : Unit => N) noSlice)} {Φ : R₀.Space ≃ₜ R₁.Space}
    (hΦ : R₁.bundle.IsWindow R₀.bundle.toMetricBundle Φ)
    (hr : (regular : Set (Cover (𝓘(ℝ, ℝ).prod (𝓡 3)) R₁.Space)) = univ)
    (hin : ∀ i p, p.1 < 0 → R₁.incoming i (p.1, (Sum.rec (fun _ => φ) (fun _ => φ') i :
      (Sum.elim (fun _ : Unit => A) (fun _ : ι => K) i).Space ≃ₜ
        (Sum.elim (fun _ : Unit => N) (fun _ : ι => L) i).Space) p.2) = Φ (R₀.incoming i p))
    (hout : ∀ k p, 0 < p.1 → R₁.outgoing k (p.1, (Sum.rec (fun _ => φ) (fun k => k.elim) k :
      (Sum.elim (fun _ : Unit => A) InstantonKnot.noSlice k).Space ≃ₜ
        (Sum.elim (fun _ : Unit => N) noSlice k).Space) p.2) = Φ (R₀.outgoing k p)) {d S}
    (hR : R.IsPart F.cylinder
      {q | (∃ (_ : Unit) (x : N.Space), a (φ.symm x) = q.2) ∧
        ∀ p, tube (u true) p = q → 1 < ‖toPlane p‖}
      (Sum.rec (fun _ p => (p.1 - far, a (φ.symm p.2)))
        fun i p => tube (u true) (polar true (torusCopy φ' e i) ((1 - p.1)⁻¹, p.2)))
      (Sum.rec (fun _ p => (p.1 + far, a (φ.symm p.2))) fun i => i.elim)
      (Sum.rec (fun _ p => (A.turn P (φ.symm p.2)).symm) fun _ p => torusCopyMark φ' e p.2)
      (Sum.rec (fun _ p => (A.turn P (φ.symm p.2)).symm) fun i => i.elim) d S) :
    ∃ j W, R₁.IsIsomorphism R j W := by
  obtain ⟨TZ, FZ, hTZ, hFZ, hw⟩ := hY.isWindow
  obtain ⟨y⟩ : Nonempty A.Space := inferInstance
  have : Nonempty R₀.Space := ⟨R₀.incoming (.inl ()) (0, y)⟩
  have hp : T₁.IsPositive TZ.cylinder (.refl (ℝ × A.Space)) :=
    hT.isPositive hTZ.cylinder contMDiff_id.contMDiffOn contMDiff_id.contMDiffOn
      fun x _ => Manifold.Orientation.preservesAt_id _ _
  obtain ⟨c', S', h1⟩ := Bordism.exists_isPart_of_isLined (F := F.cylinder) hΦ hr hin hout hR₀ hp
    hFZ.cylinder hw.cylinder (hw.cylinder.mem_regular hs.prod)
  have hU : Prod.map id a '' (⋃ i, collarTube (u₀ i) '' {x | ‖x.2‖ ≤ 1})ᶜ =
      {q | (∃ (_ : Unit) (x : N.Space), a (φ.symm x) = q.2) ∧
        ∀ p, tube (u true) p = q → 1 < ‖toPlane p‖} := by
    ext ⟨t, y⟩
    constructor
    · rintro ⟨⟨t, z⟩, hz, h2⟩
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h2
      refine ⟨⟨(), φ z, congrArg a (φ.symm_apply_apply z)⟩, ?_⟩
      rintro ⟨t, r, i, c⟩ h3
      by_contra! h4
      obtain ⟨rfl, h5⟩ := Prod.ext_iff.1 h3
      refine hz (mem_iUnion.2 ⟨i, (torusAngles.symm c, ⟨r, t⟩), h4, Prod.ext rfl ?_⟩)
      refine (hu' i _ r).trans (hw.isOpenEmbedding.injective ?_)
      rw [torusAngles.apply_symm_apply, ← hY.apply_true]
      exact h5
    · rintro ⟨⟨-, x, rfl⟩, h2⟩
      refine ⟨(t, φ.symm x), fun h3 => ?_, rfl⟩
      obtain ⟨i, ⟨s, w⟩, hw, h4⟩ := mem_iUnion.1 h3
      obtain ⟨rfl, h5⟩ := Prod.ext_iff.1 h4
      exact (h2 (w.im, w.re, ⟨i, torusAngles s⟩) (Prod.ext rfl ((hY.apply_true _ i _).trans
        (congrArg a ((hu' i s w.re).symm.trans h5))))).not_ge hw
  rw [hU] at h1
  obtain ⟨W, hW⟩ := h1.isIsomorphism_of_eqOn hR le_rfl
    (Sum.rec (fun _ _ _ => rfl) fun i p _ => Prod.ext rfl
      ((congrArg a (hu' i _ _)).trans (hY.apply_true _ i _).symm))
    (Sum.rec (fun _ _ _ => rfl) fun i => i.elim)
    (Sum.rec (fun _ _ _ _ => rfl) fun i z _ _ => congrArg (fun Q => (K.turn Q _).symm)
      (funext fun y => (congrArg P (hu' i _ _)).trans (hP i _)))
    (Sum.rec (fun _ _ _ _ => rfl) fun i => i.elim)
  exact ⟨_, W, hW⟩

end FurtherProofs.TightWeb
