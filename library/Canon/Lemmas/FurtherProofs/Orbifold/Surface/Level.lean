/-
Bundles of surfaces near graphs near which they stand still.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Surface.Slice
import Canon.Lemmas.FurtherProofs.Orbifold.Surface.Total

/-!
# Graphs in surfaces

A surface in the product of the line with a 3-manifold may stand still near the graph of a function.
There each bundle of the surface is isomorphic to the cylinder over a bundle of the link.

## Main result

* `FurtherProofs.Orbifold.Ground.IsTotal.exists_isCovered_graph`
-/

open scoped Manifold ContDiff Quaternion
open Set

noncomputable section

namespace FurtherProofs.Orbifold

open InstantonKnot.Join OrbifoldSpace

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y] {G : Ground Y} {C : ConeStructure (𝓡 3) Y}
  {D : ConeStructure (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × Y)}

/-- **Cylinders along graphs** near which a surface stands still. -/
theorem Ground.IsTotal.exists_isCovered_graph
    {T : MetricFrame 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold D) 4} {F : QuaternionBundle T}
    (hF : G.IsTotal F) (hD : (univ ×ˢ closure G.region : Set (ℝ × Y)) ⊆ G.link.stillSet D)
    {S : MetricFrame (𝓡 3) (ConeManifold C) 3} {B : QuaternionBundle S} (hB : G.IsLink B)
    {g : Y → ℝ} (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g) {s a : ℝ} (hs : 0 < s)
    (hC : ∀ p : ℝ × Y, |p.1 - g p.2| ≤ s * a → p ∈ C.stillSet D) :
    ∃ (c : OpenPartialHomeomorph (ℝ × ConeManifold C) (ConeManifold D))
      (n : ℝ × ConeManifold C → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]), c.source = Ioo (-a) a ×ˢ univ ∧
        (∀ p : ℝ × Y, c p = (g p.2 + s * p.1, p.2)) ∧ S.cylinder.IsPositive T c ∧
          (∀ x p q, n x (p * q) = n x p * n x q) ∧ B.cylinder.IsCovered F.toMetricBundle c n := by
  obtain ⟨T', F', hF', h1⟩ := exists_isTotal_agreesAt hD (κ := Unit) (C := fun _ => C)
    (fun _ => hB) (A := fun _ => {p | |p.1 - g p.2| ≤ s * a})
    (fun _ => isClosed_le (continuous_fst.sub (hg.continuous.comp continuous_snd)).abs
      continuous_const) (fun _ => hC) Subsingleton.pairwise
  have h2 : T'.IsPositive T (.refl _) :=
    MetricFrame.isPositive_of_over (S := G.base.cylinder)
      (r := (Homeomorph.refl (ℝ × Y) : ConeManifold D ≃ₜ ℝ × Y))
      (r' := (Homeomorph.refl (ℝ × Y) : ConeManifold D ≃ₜ ℝ × Y)) (fun _ _ => rfl)
      (fun y _ => (ConeManifold.contMDiff_proj y).mdifferentiableAt (by simp)) hF.isPositiveOver
      hF'.isPositiveOver fun x _ => ⟨_, isLift_refl x⟩
  obtain ⟨V, hV, hVF, -⟩ := hF'.exists_isCovered hF h2
    ⟨fun _ h => h, fun _ _ => ⟨id, contDiff_id, fun t => (deriv_id t).symm ▸ one_pos,
      .of_forall fun _ => rfl⟩⟩ (Q := Empty) (N := Empty.elim) (c := fun q => q.elim)
    (d := fun q => q.elim) (fun q => q.elim) (fun q => q.elim) (fun q => q.elim) (fun q => q.elim)
    (O := ∅) (fun _ h => h.elim) fun q => q.elim
  let h : C(ConeManifold C, ℝ) := ⟨g, hg.continuous⟩
  have hh : IsSmoothFunction (𝓡 3) h := hg.comp ConeManifold.contMDiff_proj
  let e : ℝ × ConeManifold C ≃ₜ ConeManifold D := Homeomorph.refl (ℝ × Y)
  let c : OpenPartialHomeomorph (ℝ × ConeManifold C) (ConeManifold D) :=
    ((graphLine h hs).trans e).toOpenPartialHomeomorph.restrOpen (Ioo (-a) a ×ˢ univ)
      (isOpen_Ioo.prod isOpen_univ)
  have h3 : B.cylinder.AgreesAlong F'.toMetricBundle c := .of_forall fun p hp => by
    have h4 : |h p.2 + s * p.1 - g p.2| ≤ s * a := by
      have h5 : p.1 ∈ Ioo (-a) a := hp.2.1
      rw [show h p.2 = g p.2 from rfl, add_sub_cancel_left, abs_mul, abs_of_pos hs]
      exact mul_le_mul_of_nonneg_left (abs_lt.2 h5).le hs.le
    exact (hB.agreesAt_cylinder hF' (h1 () (graphLine h hs p) h4)).comp
      ((B.toMetricBundle.agreesAlong_graphLine hh hs).agreesAt (mem_univ p))
  have h4 := h3.isPositive.trans h2
  have h5 := h3.isCovered.trans hVF
  rw [OpenPartialHomeomorph.trans_refl] at h4 h5
  exact ⟨c, _, univ_inter _, fun _ => rfl, h4, fun p => hV _, h5⟩

end FurtherProofs.Orbifold
