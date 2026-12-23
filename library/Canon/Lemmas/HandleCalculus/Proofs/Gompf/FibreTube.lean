/-
The part of a four-manifold over a disc has a tube of normal directions.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Diagram.TubeOrientation
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.FibreSurface
import Canon.Lemmas.Manifold.GluedManifold
import Canon.Lemmas.Manifold.RegularLevelTube.NormalTube

/-!
# The tube of the surface over a disc

Let a map of closed oriented four-manifolds be regular over a disc.  The part of its source over a
smaller disc is an oriented surface with a positive tube, whose normal directions go to those of the
disc.

## Main results

* `HandleCalculus.Gompf.IsRegularFibre.exists_fibreTube`: the surface and its tube.
-/

open Set Function Filter Topology Metric
open HandleCalculus.Wall (ClosedFour squash squash_zero norm_squash_lt injective_squash
  isLocalDiffeomorph_squash)
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.Gompf

variable {M N : ClosedFour} {f : C(M.carrier, N.carrier)} {φ : CellModel 2 2 → N.carrier}

/-- **The surface over a disc and its tube.** -/
theorem IsRegularFibre.exists_fibreTube (h : IsRegularFibre f φ) (hφ : IsCellTube N φ) (R : ℝ) :
    ∃ (F : Type) (_ : TopologicalSpace F) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) F)
      (_ : IsManifold (𝓡 2) ∞ F) (o : Manifold.Orientation (𝓡 2) F)
      (t : F × EuclideanSpace ℝ (Fin 2) → M.carrier),
      IsLocalDiffeomorph ((𝓡 2).prod (𝓡 2)) (𝓡∂ 4) ∞ t ∧ Injective t ∧
      (o.prod (Manifold.Orientation.euclidean 2)).Preserves M.orientation t ∧
      range (fun p => t (p, 0)) = f ⁻¹' (φ '' {p | ‖p.1‖ < R ∧ p.2 = 0}) ∧
      ∃ ε > 0, ∀ p v, ∃ x, f (t (p, v)) = φ (x, squash ε v) := by
  obtain ⟨F, h1, h2, h3, -, ι, hι, hr, hιs, hιd⟩ := h.exists_surface hφ
  -- the coordinate along the disc
  let ρ : F → EuclideanSpace ℝ (Fin 2) := fun z => (invFun φ (f (ι z))).1
  have hρ : ∀ z, f (ι z) = φ (ρ z, 0) := fun z => by
    obtain ⟨p, hp, he⟩ := hr.subset (mem_range_self z)
    simp only [ρ, ← he, leftInverse_invFun hφ.injective p]
    rw [← show p.2 = 0 from hp]
  have hρc : Continuous ρ := continuous_fst.comp (hφ.continuousOn_invFun.comp_continuous
    (f.continuous.comp hι.continuous) fun z => ⟨_, (hρ z).symm⟩)
  have hK : IsCompact {z | ‖ρ z‖ ≤ R} := by
    rw [hι.isCompact_iff]
    convert (((((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) R).prod
      (isCompact_singleton (x := (0 : EuclideanSpace ℝ (Fin 2))))).image
        hφ.isLocalDiffeomorph.contMDiff.continuous).isClosed.preimage f.continuous).isCompact)
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨(ρ z, 0), ⟨mem_closedBall_zero_iff.2 hz, rfl⟩, (hρ z).symm⟩
    · rintro ⟨⟨x, v⟩, ⟨hx, rfl : v = 0⟩, he⟩
      obtain ⟨z, rfl⟩ := hr.superset (show f y ∈ φ '' {p | p.2 = 0} from ⟨(x, 0), rfl, he⟩)
      rw [hρ, hφ.injective.eq_iff] at he
      obtain rfl : x = ρ z := congrArg Prod.fst he
      exact ⟨z, mem_closedBall_zero_iff.1 hx, rfl⟩
  have hu : ∀ z, ∀ᶠ y in 𝓝 (ι z), ContMDiffAt (𝓡∂ 4) (𝓡 2) ∞ (fun y => (invFun φ (f y)).2) y :=
    fun z => by
    filter_upwards [(h _ (hr.subset (mem_range_self z))).1, (hφ.isOpen_range.preimage
      f.continuous).mem_nhds (show f (ι z) ∈ range φ from ⟨_, (hρ z).symm⟩)] with y hy ⟨p, hp⟩
    have h4 := (hφ.isLocalDiffeomorphAt_invFun p).contMDiffAt
    rw [hp] at h4
    exact contMDiffAt_snd.comp y (h4.comp y hy)
  obtain ⟨τ, hτ, hτ0, ε, hε, hτi, hτd⟩ := Manifold.exists_normalTube (I := 𝓡∂ 4)
    (fun x => Wall.isInteriorPoint x) (by simp) hιs hιd hι.injective
    (u := fun y => (invFun φ (f y)).2) (fun z => by
      rw [hρ, leftInverse_invFun hφ.injective]) hK (fun z _ => hu z)
    (fun z _ => (h _ (hr.subset (mem_range_self z))).2) (hφ.isOpen_range.preimage f.continuous)
    fun z _ => ⟨_, (hρ z).symm⟩
  let U : TopologicalSpace.Opens F := ⟨{z | ‖ρ z‖ < R}, isOpen_lt hρc.norm continuous_const⟩
  let t : U × EuclideanSpace ℝ (Fin 2) → M.carrier := τ ∘ Prod.map Subtype.val (squash ε)
  have hm : ∀ q : U × EuclideanSpace ℝ (Fin 2),
      Prod.map Subtype.val (squash ε) q ∈ {z | ‖ρ z‖ ≤ R} ×ˢ ball 0 ε := fun q =>
    ⟨show ‖ρ q.1‖ ≤ R from le_of_lt q.1.2, mem_ball_zero_iff.2 (norm_squash_lt hε _)⟩
  have ht : IsLocalDiffeomorph ((𝓡 2).prod (𝓡 2)) (𝓡∂ 4) ∞ t := fun q =>
    IsLocalDiffeomorphAt.comp _ _ ((Manifold.isLocalDiffeomorph_subtype_val U q.1).prodMap
      (isLocalDiffeomorph_squash hε q.2)) (hτd _ (hm q)).1
  have : LocallyConnectedSpace U :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) U
  obtain ⟨o, ho⟩ := exists_orientation_preserves_prod M.orientation ht
    (Nat.even_mul.2 (.inr even_two))
  refine ⟨U, inferInstance, inferInstance, inferInstance, o, t, ht, fun q q' hq => ?_, ho, ?_, ε,
    hε, fun p v => ?_⟩
  · exact (Subtype.val_injective.prodMap (injective_squash hε)) (hτi (hm q) (hm q') hq)
  · ext y
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨(ρ z, 0), ⟨z.2, rfl⟩, by simp [t, squash_zero, hτ0, hρ]⟩
    · rintro ⟨⟨x, v⟩, ⟨hx, rfl : v = 0⟩, he⟩
      obtain ⟨z, rfl⟩ := hr.superset (show f y ∈ φ '' {p | p.2 = 0} from ⟨(x, 0), rfl, he⟩)
      rw [hρ, hφ.injective.eq_iff] at he
      obtain rfl : x = ρ z := congrArg Prod.fst he
      exact ⟨⟨z, hx⟩, by simp [t, squash_zero, hτ0]⟩
  · obtain ⟨-, ⟨q, hq⟩, h4⟩ := hτd _ (hm (p, v))
    refine ⟨q.1, hq.symm.trans (congrArg φ (Prod.ext rfl ?_))⟩
    rw [← hq, leftInverse_invFun hφ.injective] at h4
    exact h4

end HandleCalculus.Gompf
