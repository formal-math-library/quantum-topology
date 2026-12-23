/-
A thickened punctured surface as the inside of a compact 3-manifold, with its mapping classes.
-/
import Canon.Lemmas.Manifold.MovePoints
import Canon.Lemmas.FurtherNotions.ColouredCylinder.Inside
import Canon.Lemmas.FurtherNotions.ColouredCylinder.RegionMap
import Canon.Lemmas.FurtherNotions.ColouredCylinder.Representative
import Canon.Lemmas.FurtherNotions.ColouredCylinder.RoundedBody
import Canon.Lemmas.FurtherNotions.PointAction.CylinderMap
import Canon.Lemmas.QuantumRep.Thickened

/-!
# The rounded handlebody of a punctured surface

Let `S` be a connected closed surface with finitely many marked points, at least one.  The thickened
punctured surface `(S ∖ M) × ℝ` is the inside of a connected compact 3-manifold `H` with connected
boundary `T`.  Every mapping class of `(S, M)` has a representative `f` for which `f × id` extends
over `H`, and moves a collar of `T` along a diffeomorphism of `T`.

## Main results

* `FurtherNotions.ColouredCylinder.exists_roundedHandlebody`
-/

open scoped Manifold ContDiff Topology
open BordismB Manifold Set Filter Metric
open FurtherNotions.PointAction (cylinderMap cylinderDiffeomorph_cylinderMap preserves_cylinderMap)

noncomputable section

namespace FurtherNotions.ColouredCylinder

variable {S : ClosedOrientedManifold 2}

/-- The diffeomorphism `id × f` of the cylinder at a height. -/
theorem cylinderMap_cylinderPoint (f : S.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.carrier) (t : ℝ)
    (x : S.carrier) : cylinderMap f (CGP.cylinderPoint S t x) = CGP.cylinderPoint S t (f x) := by
  refine (cylinderDiffeomorph S).injective ((cylinderDiffeomorph_cylinderMap f _).trans ?_)
  rw [CGP.cylinderDiffeomorph_cylinderPoint]
  exact (CGP.cylinderDiffeomorph_cylinderPoint S t (f x)).symm

/-- The diffeomorphism `id × f` keeps the height function when `f` keeps `u`. -/
theorem roundHeight_cylinderMap {f : S.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.carrier} {u : S.carrier → ℝ}
    (hf : ∀ x, u (f x) = u x) (z : (cylinder S).carrier) :
    roundHeight S u (cylinderMap f z) = roundHeight S u z := by
  rw [roundHeight, cylinderDiffeomorph_cylinderMap, hf, roundHeight]

namespace PlaneSystem

variable {M : Set S.carrier} (D : PlaneSystem S M)

/-- The height vanishes somewhere. -/
theorem exists_height_eq_zero (hM : M.Nonempty) : ∃ x, D.height x = 0 := by
  obtain ⟨p, hp⟩ := hM
  refine ⟨D.disc p (EuclideanSpace.single 0 (1 / 2)), ?_⟩
  rw [D.height_disc hp, rim_eq_zero_iff, PiLp.norm_single]
  norm_num

/-- The part of the surface at heights not below zero is connected. -/
theorem isPreconnected_height [ConnectedSpace S.carrier] (hM : M.Finite) :
    IsPreconnected {x | 0 ≤ D.height x} := by
  obtain ⟨r, hrd, -, -, hrr, -, -⟩ := D.exists_shrink hM
  have h1 : IsPreconnected (univ \ M) := isPreconnected_diff_finite (I := 𝓡 2) (by
    rw [rank_eq_card_basis (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis]
    simp) isOpen_univ isPreconnected_univ (fun _ _ => BoundarylessManifold.isInteriorPoint) hM
  have h2 : IsPreconnected {x | 0 < D.height x} := hrr ▸ (compl_eq_univ_sdiff M ▸ h1).image r
    fun x hx => (hrd x hx).contMDiffAt.continuousAt.continuousWithinAt
  refine h2.subset_closure (fun x (hx : 0 < D.height x) => hx.le) fun x hx => ?_
  rcases (show 0 ≤ D.height x from hx).lt_or_eq with hx | hx
  · exact subset_closure hx
  · obtain ⟨p, hp, v, -, rfl⟩ := D.exists_of_mem_discs (R := 2) (by
      by_contra h
      rw [D.height_of_notMem h] at hx
      exact zero_ne_one hx)
    rw [D.height_disc hp, eq_comm, rim_eq_zero_iff] at hx
    have hc : Continuous fun s : ℝ => D.disc p (s • v) :=
      (D.isLocalDiffeomorph_disc p).contMDiff.continuous.comp (by fun_prop)
    refine mem_closure_of_tendsto (b := 𝓝[>] (1 : ℝ)) (f := fun s : ℝ => D.disc p (s • v))
      (tendsto_nhdsWithin_of_tendsto_nhds (by simpa using hc.tendsto 1)) ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs : 1 < s)
    rw [D.height_disc hp, rim_pos_iff, norm_smul, mul_pow, hx, Real.norm_eq_abs, sq_abs]
    nlinarith

end PlaneSystem

/-- **The rounded handlebody** of a punctured surface, with the extensions of the mapping
classes. -/
theorem exists_roundedHandlebody (S : ClosedOrientedManifold 2) [ConnectedSpace S.carrier]
    {M : Set S.carrier} (hM : M.Finite) (hMn : M.Nonempty) :
    ∃ (T : ClosedOrientedManifold 2) (H : BordismB (ClosedOrientedManifold.empty 2) T)
      (ι : QuantumRep.punctured M × ℝ → H.carrier),
      ConnectedSpace T.carrier ∧ ConnectedSpace H.carrier ∧
      IsInside (Skein.thickenedOrientation (S.orientation.restrictOpens (QuantumRep.punctured M)))
        H ι ∧
      ∀ φ : Surface.Mod S.orientation M, ∃ f : Surface.diffeoGroup S.orientation M,
        (QuotientGroup.mk f : Surface.Mod S.orientation M) = φ ∧
        ∃ g : T.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.carrier, T.orientation.Preserves T.orientation g ∧
          ∀ K : Set (QuantumRep.punctured M × ℝ), IsCompact K →
            ∃ F : H.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ H.carrier,
              H.orientation.Preserves H.orientation F ∧
              (∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × T.carrier, halfLineCoord p.1 < ε →
                F (H.outCollar p) = H.outCollar (p.1, g p.2)) ∧
              ∀ q ∈ K, F (ι q) = ι (QuantumRep.thickenedHomeo f.1 f.2.2 q) := by
  obtain ⟨D⟩ := nonempty_planeSystem S hM
  have hu := D.contMDiff_height hM
  obtain ⟨T, H, j, hj, hint⟩ := exists_isOutgoingRegion_round hu D.height_le_one
    fun x hx => D.not_isCriticalPoint_height hx
  obtain ⟨r, hrd, hro, hri, hrr, -, hrf⟩ := D.exists_shrink hM
  have hmem : ∀ x : QuantumRep.punctured M, (x : S.carrier) ∉ M := fun x hx =>
    x.2 (subset_closure hx)
  have hval : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ (Subtype.val : QuantumRep.punctured M → S.carrier) :=
    isLocalDiffeomorph_subtype_val _
  have hrs : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ fun x : QuantumRep.punctured M => r x := fun x =>
    IsLocalDiffeomorphAt.comp (𝓡 2) S.carrier (hval x) (hrd x (hmem x))
  obtain ⟨ι, hι, hιi, hιo, hιr, hιj⟩ := exists_thickening_round hu D.height_le_one hj hint
    (N := QuantumRep.punctured M) (o := S.orientation.restrictOpens (QuantumRep.punctured M))
    (r := fun x => r x) hrs.contMDiff (fun x y e => Subtype.ext (hri (hmem x) (hmem y) e))
    (fun x => (hro x (hmem x)).comp (S.orientation.restrictOpens_preserves _ x)
      ((hrd x (hmem x)).mdifferentiableAt (by simp)) ((hval x).mdifferentiableAt (by simp))) (by
      rw [← hrr]
      ext y
      constructor
      · rintro ⟨x, rfl⟩
        exact ⟨x, hmem x, rfl⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨⟨x, fun h => hx (hM.isClosed.closure_eq ▸ h)⟩, rfl⟩)
  obtain ⟨hHc, hTc⟩ := connectedSpace_round hu.continuous D.height_le_one hj hint
    (D.isPreconnected_height hM) (D.exists_height_eq_zero hMn)
  refine ⟨T, H, ι, hTc, hHc, ⟨hι, hιi, hιo, hιr⟩, fun φ => ?_⟩
  obtain ⟨f, hf, hfD⟩ := D.exists_isAdapted hM φ
  let f' : S.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.carrier := ⟨f.1.toEquiv, f.2.1.1.1, f.2.1.1.2.1⟩
  obtain ⟨g, hg, hgF⟩ := exists_collared_diffeomorph hj (cylinderMap f')
    (preserves_cylinderMap f' f.2.1.1.2.2) (by
      have h : ∀ z, roundHeight S D.height (cylinderMap f' z) = roundHeight S D.height z :=
        roundHeight_cylinderMap hfD.height_apply
      refine Subset.antisymm (image_subset_iff.2 fun z hz => (h z).ge.trans' hz) fun z hz =>
        ⟨(cylinderMap f').symm z, ?_, (cylinderMap f').apply_symm_apply z⟩
      rw [mem_ofPred_eq, ← h, Diffeomorph.apply_symm_apply]
      exact hz)
  refine ⟨f, hf, g, hg, fun K hK => ?_⟩
  obtain ⟨F, hF, hFc, hFK⟩ := hgF (ι '' K) (by
    rintro _ ⟨q, -, rfl⟩
    exact hιr.le (mem_range_self q)) (hK.image hι.contMDiff.continuous)
  refine ⟨F, hF, hFc, fun q hq => hj.injective ?_⟩
  have h : r (f.1 q.1) = f' (r q.1) := hrf f.1 hfD q.1 (hmem q.1)
  refine (hFK _ (mem_image_of_mem ι hq)).trans (Eq.trans ?_ (hιj _).symm)
  change _ = roundMap S D.height (r (f.1 q.1), q.2)
  rw [hιj, h, roundMap, cylinderMap_cylinderPoint, roundMap, roundLevel, roundLevel,
    show D.height (f' (r q.1)) = D.height (r q.1) from hfD.height_apply _]

end FurtherNotions.ColouredCylinder
