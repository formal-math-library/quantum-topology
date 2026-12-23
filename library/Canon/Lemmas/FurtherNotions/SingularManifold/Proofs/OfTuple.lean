import Canon.Lemmas.FurtherNotions.SingularManifold.CutOpenForm
import Canon.Lemmas.FurtherNotions.SingularManifold.Proofs.SmoothCone
import Canon.Lemmas.FurtherNotions.SingularManifold.Width

/-!
# The bordisms of a singularity datum are manifolds with singularities

Gluing the cut-open strata of a member of a vertex tuple gives a manifold with singularities in the
sense of Definition 4.3.2 of Lurie, of which the member is the cut-open form.

## Main results

* `CobordismSingularities.exists_isSingularManifold`: the manifold with singularities.
-/

open HigherBord

namespace CobordismSingularities

variable {n k m : ℕ} {K : Fin n → ℕ} {X : StructuredSingularityDatum n k}

/-- **Every member of a vertex tuple is the cut-open form of a manifold with singularities**, the
space glued from its strata, with the collars of the walls as the maps from the cones. -/
theorem exists_isSingularManifold (p : X.toStructuredShape.Tuple m K 0) (β : Fin m) :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : T2Space M) (S : ConeMaps X M)
      (φ : M ≃ₜ GluedSpace (p.pointSets β)), S.IsSingularManifold ∧ S.IsCutOpen p β φ := by
  have h := p.isConfiguration_pointSets β
  obtain ⟨S₀, hg, hp⟩ := exists_stratifiedFrames p β
  obtain ⟨w, hwc, hw0, hw, hcol, hnest⟩ := p.exists_width β
  let S : ConeMaps X (ConeSpace.Space h k) :=
    { S₀ with
      width := fun x => w (ConeSpace.time h x)
      continuous_width := hwc.comp_continuous (ConeSpace.continuous_time h) (ConeSpace.time_mem h)
      width_pos := fun x => hw0 _ (ConeSpace.time_mem h x)
      cone := fun i q => ConeSpace.cone (hw i) (q.1, hg.linksHomeo i q.2) }
  have hS : S.IsGlued hw (Homeomorph.refl _) hg.linksHomeo :=
    hg.isGlued hw (fun _ => rfl) fun _ _ => rfl
  have hwall : ∀ (i : Fin k) (j : Fin ((i : ℕ) + 1)) (x : S.linkPoints i j) (q : ℕ → ℝ),
      ((((x.1.2.1.point, 0), (x.1.1, 0)), (q, 0)) : WallGraph n 0) ∈ p.walls i j β →
      ∃ hq, (hg.linksHomeo i (.mk j x)).1.1 =
        ConeSpace.glue h ⟨⟨linkCodim j, Nat.le_of_lt_succ j.isLt⟩, (q, x.1.2.1.point.2), hq⟩ := by
    intro i j x q hq
    have h1 := (StructuredSingularityDatum.of_mem_walls hq).2
    exact ⟨(congrArg (· ∈ _) h1).mpr (hg.linkPiece i ⟨j, x⟩).2.2,
      ConeSpace.glue_congr h rfl h1.symm⟩
  refine ⟨_, _, ConeSpace.t2Space h, S, _, ⟨hS.isConical, fun i j hne => ?_, hS.isNestedNear,
    hS.isNestedCone hcol hnest (fun j s => ?_) hwall⟩, hg.isCutOpen (S := S) (fun j => ?_) hw
      S.continuous_width S.width_pos (fun _ => le_rfl) fun _ _ _ _ _ => rfl⟩
  · obtain ⟨r, Φ, hΦ⟩ := hp (linkCodim j)
    obtain ⟨r', Ψ, hΨ⟩ := hp i.succ
    exact hS.exists_isSmoothCone (hcol i j) (hwall i j) hΦ hΨ hne
  · obtain ⟨z, hz, h1, h2⟩ := hg.hasLabel j s
    exact ⟨z, hz, congrArg Prod.fst h1, h2⟩
  · obtain ⟨r, Φ, hΦ⟩ := hp j
    exact ⟨r, Φ, hΦ.contMDiff, fun x => ⟨hΦ.point_eq x, fun v =>
      hΦ.point_eq x ▸ (hΦ.mem_strata_iff x _ _).2 ⟨v, rfl, rfl⟩⟩⟩

end CobordismSingularities
