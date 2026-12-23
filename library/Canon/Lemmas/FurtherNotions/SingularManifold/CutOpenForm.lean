import Canon.Lemmas.FurtherNotions.SingularManifold.Distance
import Canon.Lemmas.FurtherNotions.SingularManifold.Glued
import Canon.Lemmas.FurtherNotions.SingularManifold.Links

/-!
# Spaces glued from a tuple have it as their cut-open form

A space with strata and maps from cones that is glued from the strata of a member of a vertex tuple
has this member as its cut-open form when its open strata are embedded as those of the member and
its maps are near the strata the cones on the walls.

## Main results

* `CobordismSingularities.StratifiedFrames.IsGluedFrom.isCutOpen`: this criterion.
-/

open Bundle HigherBord Set Topology

open scoped ContDiff Manifold

namespace CobordismSingularities.StratifiedFrames

variable {n k m : ℕ} {K : Fin n → ℕ} {X : StructuredSingularityDatum n k} {M : Type}
  [TopologicalSpace M]

/-- A space glued from the strata of a member of a vertex tuple has it as its cut-open form when the
open strata are embedded smoothly with their structures and the maps from the cones are near the
strata the cones on the walls. -/
theorem IsGluedFrom.isCutOpen {S : ConeMaps X M} {p : X.toStructuredShape.Tuple m K 0} {β : Fin m}
    {φ : M ≃ₜ ConeSpace.Space (p.isConfiguration_pointSets β) k}
    (hS : S.toStratifiedFrames.IsGluedFrom p β φ)
    (hΦ : ∀ j, ∃ (r : ℕ) (Φ : S.Stratum j → (Fin r → ℝ) × (Fin n → ℝ)),
      ContMDiff (𝓡 (n - (j : ℕ))) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) ∞ Φ ∧ ∀ x : S.Stratum j,
        (φ x.1).point = (extendZero r (Φ x).1, (Φ x).2, ExtSimplex.vertex 0) ∧
        ∀ v : TangentSpace (𝓡 (n - (j : ℕ))) x,
          (((extendZero r (Φ x).1, (Φ x).2, ExtSimplex.vertex 0),
              (extendZero r
                  (mfderiv (𝓡 (n - (j : ℕ))) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) Φ x v).1,
                (mfderiv (𝓡 (n - (j : ℕ))) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) Φ x v).2)),
            S.frame j ⟨x, v⟩) ∈ p.strata j β)
    {w : (Fin n → ℝ) × ExtSimplex 0 → ℝ}
    (hw : ∀ i, ConeSpace.IsCollarHeight (P := p.pointSets β) (B := boxFamily p.intervals) i w)
    {δ : M → ℝ} (hδ : Continuous δ) (h0 : ∀ x, 0 < δ x) (hδw : ∀ x, δ x ≤ w (φ x).point.2)
    (hcone : ∀ i (z : S.Links i) r, 0 ≤ r → r < δ z.param →
      φ (S.cone i (r, z)) = ConeSpace.cone (hw i) (r, hS.linksHomeo i z)) :
    S.IsCutOpen p β (φ.trans (GluedSpace.homeoSpace (p.isConfiguration_pointSets β)).symm) := by
  refine ⟨fun j => ?_, fun i j => ⟨fun s => δ s.1, hδ.comp continuous_subtype_val,
    fun s => h0 s.1, fun x y q t hy hφ hq r hr hrδ => ?_⟩⟩
  · obtain ⟨r, Φ, hs, hΦ⟩ := hΦ j
    refine ⟨r, Φ, hs, fun x => ⟨?_, (hΦ x).2⟩⟩
    have h1 : ∀ j' (_ : (φ x.1).idx = j') y (_ : (φ x.1).point = y), ∃ hy,
        (φ.trans (GluedSpace.homeoSpace (p.isConfiguration_pointSets β)).symm) x.1 =
          .mk j' ⟨y, hy⟩ := by
      rintro _ rfl _ rfl
      exact ⟨(φ x.1).mem, rfl⟩
    exact h1 j ((hS.codim_eq x.1).symm.trans x.2) _ (hΦ x).1
  · have h1 : (φ x.1.2).point = (y, t) := by
      have h2 : (φ x.1.2).idx = i.succ := (hS.codim_eq _).symm.trans x.1.2.2
      have h3 := GluedSpace.eq_of_mk_eq (P := p.pointSets β) (x := ⟨_, (φ x.1.2).mem⟩)
        (fun i' hi' => (φ x.1.2).offWalls i' hi' i'.isLt) (Fin.le_def.1 h2.le) hφ
      exact congrArg (fun a : Σ j, p.pointSets β j => a.2.1) h3
    have h2 := StructuredSingularityDatum.of_mem_walls hq
    have h3 : q (radialCoord k i) = 0 :=
      (congrArg (ConeSpace.radial i) h2.2).trans (StructuredSingularityDatum.radial_wallMap h2.1).1
    have h4 : ConeSpace.setRadial i r (X.wallMap p β i j ((φ x.1.2).point, x.1.1)) =
        (Pi.single (radialCoord k i) r + q, t) := by
      rw [h1, ← h2.2]
      refine Prod.ext (funext fun c => ?_) rfl
      by_cases hc : c = radialCoord k i
      · subst hc
        simp [ConeSpace.setRadial, h3]
      · simp [ConeSpace.setRadial, hc]
    have h5 := hS.cone_toWall (hw i) x hr (hrδ.trans_le (hδw _))
    rw [h4] at h5
    obtain ⟨hm, hc⟩ := h5
    exact ⟨hm, (Homeomorph.symm_apply_eq _).2 (((hcone i (.mk j x) r hr hrδ).trans hc).trans
      (GluedSpace.homeoSpace_mk _ (linkCodim j) ⟨_, hm⟩).symm)⟩

end CobordismSingularities.StratifiedFrames
