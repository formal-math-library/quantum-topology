/-
The flat disc and a linear map that turns it over.
-/
import Canon.Lemmas.Lasagna.EmptyFilling
import Canon.Lemmas.Lasagna.FlatDisc
import Canon.Lemmas.Lasagna.Transport.Pushforward
import Canon.Lemmas.Manifold.Orientation.EuclideanLinear

/-!
# A linear map of `ℝ⁴` that turns the flat disc over

The linear map `(x₀, x₁, x₂, x₃) ↦ (x₁, x₀, x₃, x₂)` preserves the orientation of `ℝ⁴` and maps
the flat disc onto itself.  It exchanges the two orders of a basis of the plane of the disc and
moves the field `e₂` to `e₃`.  The disc with its field is recorded here as a surface, with the
differential of a linear map on tangent vectors.

## Main results

* `FoamCat.CarriedDisc.surface`: the disc with the field `e₂`.
* `FoamCat.CarriedDisc.flip`, `FoamCat.CarriedDisc.preserves_flip`: the map and its orientation.
* `FoamCat.CarriedDisc.flip_image_discFrames`: it reverses the order of the positive bases.
* `FoamCat.CarriedDisc.tangentMap_linear`: tangent vectors under a linear map.
* `FoamCat.CarriedDisc.surfaceAlong`: the disc with another constant field, for the comparison
  with images in which a part of the data has been forgotten.
-/

open scoped Manifold ContDiff
open Lasagna Lasagna.FlatDisc Metric Module

noncomputable section

namespace FoamCat.CarriedDisc

/-- The flat disc with the field `e₂`. -/
def surface : Surface (𝓡 4) (EuclideanSpace ℝ (Fin 4)) :=
  ⟨_, _, _, _, Kirby.UnknotZeroTrace.Disc, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, Kirby.UnknotZeroTrace.Disc.orientation, disc, discField,
    contMDiff_disc, disc_injective, mfderiv_disc_injective, contMDiff_discField, fun _ => rfl,
    discField_ne, rfl, rfl, rfl, rfl⟩

/-- The positive bases of the flat disc. -/
theorem surface_frames : surface.frames = discFrames := frames_eq

/-- The framing of the flat disc. -/
theorem surface_normal : surface.normal = Set.range discField := rfl

/-- The flat disc has points. -/
theorem surface_carrier_nonempty : surface.carrier.Nonempty :=
  ⟨_, Kirby.UnknotZeroTrace.Disc.mk 0 (by simp), rfl⟩

/-- The differential of a linear map moves the base point and the vector by the map. -/
theorem tangentMap_linear (L : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))
    (p : TangentBundle (𝓡 4) (EuclideanSpace ℝ (Fin 4))) :
    tangentMap (𝓡 4) (𝓡 4) L p = ⟨L p.proj, L p.2⟩ := by
  obtain ⟨x, v⟩ := p
  refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
  change mfderiv (𝓡 4) (𝓡 4) L x v = L v
  rw [mfderiv_eq_fderiv, L.fderiv]
  rfl

/-- The map `(x₀, x₁, x₂, x₃) ↦ (x₂, x₃, x₁, x₀)`, whose square is `flip`. -/
def quarter : EuclideanSpace ℝ (Fin 4) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 4) where
  toFun x := !₂[x 2, x 3, x 1, x 0]
  invFun x := !₂[x 3, x 2, x 0, x 1]
  map_add' x y := by ext i; fin_cases i <;> simp
  map_smul' c x := by ext i; fin_cases i <;> simp
  left_inv x := by ext i; fin_cases i <;> simp
  right_inv x := by ext i; fin_cases i <;> simp

/-- The map `(x₀, x₁, x₂, x₃) ↦ (x₁, x₀, x₃, x₂)`. -/
def flip : EuclideanSpace ℝ (Fin 4) ≃L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  (quarter.trans quarter).toContinuousLinearEquiv

theorem flip_apply (x : (EuclideanSpace ℝ (Fin 4))) : flip x = !₂[x 1, x 0, x 3, x 2] := by
  ext i
  fin_cases i <;> simp [flip, quarter]

theorem flip_flip (x : (EuclideanSpace ℝ (Fin 4))) : flip (flip x) = x := by
  rw [flip_apply, flip_apply]
  ext i
  fin_cases i <;> simp

/-- `flip` preserves the orientation of `ℝ⁴`. -/
theorem preserves_flip :
    (Manifold.Orientation.euclidean 4).Preserves (Manifold.Orientation.euclidean 4) flip := by
  refine Manifold.Orientation.euclidean_preserves_of_det_pos flip ?_
  change 0 < LinearMap.det
    ((quarter.trans quarter : EuclideanSpace ℝ (Fin 4) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) :
      EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4))
  rw [LinearEquiv.coe_trans, LinearMap.det_comp]
  exact mul_self_pos.2 quarter.isUnit_det'.ne_zero

/-- The exchange of the two coordinates of the plane of the disc. -/
def exchange (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) := !₂[x 1, x 0]

theorem exchange_exchange (x : EuclideanSpace ℝ (Fin 2)) : exchange (exchange x) = x := by
  ext i
  fin_cases i <;> simp [exchange]

theorem norm_exchange (x : EuclideanSpace ℝ (Fin 2)) : ‖exchange x‖ = ‖x‖ := by
  simp [exchange, EuclideanSpace.norm_eq, Fin.sum_univ_two, add_comm]

/-- On the plane of the disc `flip` exchanges the two coordinates. -/
theorem flip_plane (x : EuclideanSpace ℝ (Fin 2)) : flip (plane x) = plane (exchange x) := by
  rw [plane_apply, plane_apply, flip_apply]
  ext i
  fin_cases i <;> simp [exchange]

/-- `flip` sends `e₂` to `e₃`. -/
theorem flip_normalVector : flip normalVector = EuclideanSpace.single (3 : Fin 4) (1 : ℝ) := by
  rw [flip_apply]
  ext i
  fin_cases i <;> simp [normalVector]

/-- `flip` maps the disc onto itself. -/
theorem flip_image_carrier : flip '' surface.carrier = surface.carrier := by
  have h : ∀ x ∈ surface.carrier, flip x ∈ surface.carrier := by
    rintro _ ⟨s, rfl⟩
    exact ⟨Kirby.UnknotZeroTrace.Disc.mk (exchange s.val)
        ((norm_exchange _).trans_le (Kirby.UnknotZeroTrace.Disc.norm_val_le s)),
      (congrArg plane (Kirby.UnknotZeroTrace.Disc.val_mk _ _)).trans (flip_plane _).symm⟩
  exact Set.Subset.antisymm (Set.image_subset_iff.2 h) fun x hx => ⟨_, h x hx, flip_flip x⟩

/-- `flip` carries the positive bases of the disc to the same bases in the other order. -/
theorem flip_image_discFrames :
    Prod.map (tangentMap (𝓡 4) (𝓡 4) flip) (tangentMap (𝓡 4) (𝓡 4) flip) '' discFrames =
      Prod.swap '' discFrames := by
  have hT : ∀ x u : EuclideanSpace ℝ (Fin 2),
      tangentMap (𝓡 4) (𝓡 4) flip (⟨plane x, plane u⟩ :
        TangentBundle (𝓡 4) (EuclideanSpace ℝ (Fin 4))) =
        ⟨plane (exchange x), plane (exchange u)⟩ := fun x u => by
    refine (tangentMap_linear
      (flip : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) _).trans ?_
    exact Bundle.TotalSpace.ext (flip_plane x) (heq_of_eq (flip_plane u))
  ext p
  constructor
  · rintro ⟨_, ⟨x, u, v, hx, hd, rfl⟩, rfl⟩
    refine ⟨_, ⟨exchange x, exchange v, exchange u, (norm_exchange x).trans_le hx, ?_, rfl⟩, ?_⟩
    · simp [exchange]
      linarith
    · simp [Prod.map, hT]
  · rintro ⟨_, ⟨x, u, v, hx, hd, rfl⟩, rfl⟩
    refine ⟨_, ⟨exchange x, exchange v, exchange u, (norm_exchange x).trans_le hx, ?_, rfl⟩, ?_⟩
    · simp [exchange]
      linarith
    · simp only [Prod.map, hT, Prod.swap_prod_mk]
      exact Prod.ext
        (Bundle.TotalSpace.ext (congrArg plane (exchange_exchange x))
          (heq_of_eq (congrArg plane (exchange_exchange v))))
        (Bundle.TotalSpace.ext (congrArg plane (exchange_exchange x))
          (heq_of_eq (congrArg plane (exchange_exchange u))))

/-- The disc, its bases taken in the other order, is another surface. -/
theorem swap_discFrames_ne : Prod.swap '' discFrames ≠ discFrames := fun h => by
  have hm : ((⟨plane 0, plane !₂[1, 0]⟩, ⟨plane 0, plane !₂[0, 1]⟩) :
      TangentBundle (𝓡 4) (EuclideanSpace ℝ (Fin 4)) ×
        TangentBundle (𝓡 4) (EuclideanSpace ℝ (Fin 4))) ∈ discFrames :=
    ⟨0, !₂[1, 0], !₂[0, 1], by simp, by simp, rfl⟩
  obtain ⟨_, ⟨x, u, v, -, hd, rfl⟩, e⟩ := h.symm.subset hm
  simp only [Prod.swap_prod_mk, Prod.mk.injEq] at e
  have hu : u = !₂[0, 1] := plane_injective (eq_of_heq (Bundle.TotalSpace.mk.inj e.2).2)
  have hv : v = !₂[1, 0] := plane_injective (eq_of_heq (Bundle.TotalSpace.mk.inj e.1).2)
  subst hu hv
  norm_num at hd

/-- The image of the disc under `flip`: the same points, the other orientation, the field `e₃`. -/
def flipped : Surface (𝓡 4) (EuclideanSpace ℝ (Fin 4)) := Surface.push flip.toDiffeomorph surface

theorem flipped_carrier : flipped.carrier = surface.carrier := flip_image_carrier

theorem flipped_frames : flipped.frames = Prod.swap '' discFrames := by
  change Prod.map (tangentMap (𝓡 4) (𝓡 4) flip) (tangentMap (𝓡 4) (𝓡 4) flip) ''
    surface.frames = _
  rw [surface_frames, flip_image_discFrames]

theorem flipped_normal : flipped.normal =
    Set.range fun s => (⟨flip (disc s), EuclideanSpace.single (3 : Fin 4) (1 : ℝ)⟩ :
      TangentBundle (𝓡 4) (EuclideanSpace ℝ (Fin 4))) := by
  change tangentMap (𝓡 4) (𝓡 4) flip '' Set.range discField = _
  rw [← Set.range_comp]
  refine congrArg Set.range (funext fun s => ?_)
  exact (tangentMap_linear
    (flip : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) _).trans
    (Bundle.TotalSpace.ext rfl (heq_of_eq flip_normalVector))

/-- The framing of the image disc is the field `e₃`, that of the disc the field `e₂`. -/
theorem flipped_normal_ne : flipped.normal ≠ surface.normal := fun h => by
  rw [flipped_normal] at h
  obtain ⟨t, ht⟩ := h.subset ⟨Kirby.UnknotZeroTrace.Disc.mk 0 (by simp), rfl⟩
  have h2 := congrArg (fun z : EuclideanSpace ℝ (Fin 4) => z 2)
    (eq_of_heq (Bundle.TotalSpace.mk.inj ht).2)
  simp [normalVector] at h2

/-- The unit ball followed by `flip`. -/
def flippedBall : Ball (Manifold.Orientation.euclidean 4) :=
  (Ball.affine 0 1 one_pos).push flip.toDiffeomorph preserves_flip

theorem flippedBall_apply (p : (EuclideanSpace ℝ (Fin 4))) : flippedBall.toFun p = flip p := by
  simp [flippedBall, Ball.push, Ball.affine]

/-- The disc with the constant field `w`, for a vector `w` outside the plane of the disc. -/
def surfaceAlong (w : EuclideanSpace ℝ (Fin 4)) (hw : ∀ x, plane x ≠ w) :
    Surface (𝓡 4) (EuclideanSpace ℝ (Fin 4)) :=
  ⟨_, _, _, _, Kirby.UnknotZeroTrace.Disc, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, Kirby.UnknotZeroTrace.Disc.orientation, disc,
    fun s => ⟨disc s, w⟩, contMDiff_disc, disc_injective, mfderiv_disc_injective, fun s => by
      rw [Bundle.contMDiffAt_totalSpace]
      refine ⟨contMDiff_disc s, ?_⟩
      exact contMDiffAt_const (c := w) |>.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun x => by simp),
    fun _ => rfl,
    fun s u e => hw _ (((eq_of_heq (Bundle.TotalSpace.mk.inj e).2).trans (mfderiv_disc s u)).symm),
    rfl, rfl, rfl, rfl⟩

theorem surfaceAlong_carrier (w : (EuclideanSpace ℝ (Fin 4))) (hw : ∀ x, plane x ≠ w) :
    (surfaceAlong w hw).carrier = surface.carrier := rfl

theorem surfaceAlong_frames (w : (EuclideanSpace ℝ (Fin 4))) (hw : ∀ x, plane x ≠ w) :
    (surfaceAlong w hw).frames = discFrames := frames_eq

theorem surfaceAlong_normal (w : (EuclideanSpace ℝ (Fin 4))) (hw : ∀ x, plane x ≠ w) :
    (surfaceAlong w hw).normal =
      Set.range fun s => (⟨disc s, w⟩ : TangentBundle (𝓡 4) (EuclideanSpace ℝ (Fin 4))) := rfl

/-- `e₃` is outside the plane of the disc. -/
theorem plane_ne_single_three (x : EuclideanSpace ℝ (Fin 2)) :
    plane x ≠ EuclideanSpace.single (3 : Fin 4) (1 : ℝ) := fun h => by
  rw [plane_apply] at h
  simpa using congrArg (fun z : (EuclideanSpace ℝ (Fin 4)) => z 3) h

/-- The disc with the field `e₃` has the framing of the image of the disc under `flip`. -/
theorem surfaceAlong_single_three_normal :
    (surfaceAlong _ plane_ne_single_three).normal = flipped.normal := by
  rw [flipped_normal, surfaceAlong_normal]
  have h : ∀ s, ∃ t, disc t = flip (disc s) := fun s =>
    flip_image_carrier.subset (Set.mem_image_of_mem flip (Set.mem_range_self s))
  refine Set.Subset.antisymm ?_ ?_ <;> rintro _ ⟨s, rfl⟩
  · obtain ⟨t, ht⟩ := h s
    exact ⟨t, Bundle.TotalSpace.ext ((congrArg flip ht).trans (flip_flip _)) HEq.rfl⟩
  · obtain ⟨t, ht⟩ := h s
    exact ⟨t, Bundle.TotalSpace.ext ht HEq.rfl⟩

/-- The first vectors of the positive bases of the disc are those of the negative bases. -/
theorem fst_image_swap_discFrames :
    Prod.fst '' (Prod.swap '' discFrames) = Prod.fst '' discFrames := by
  ext p
  constructor
  · rintro ⟨_, ⟨_, ⟨x, u, v, hx, hd, rfl⟩, rfl⟩, rfl⟩
    exact ⟨_, ⟨x, v, -u, hx, by simp; linarith, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨x, u, v, hx, hd, rfl⟩, rfl⟩
    exact ⟨_, ⟨_, ⟨x, -v, u, hx, by simp; linarith, rfl⟩, rfl⟩, rfl⟩

/-- The base points of the positive bases of the disc are those of the negative bases. -/
theorem proj_image_swap_discFrames :
    Prod.map Bundle.TotalSpace.proj Bundle.TotalSpace.proj '' (Prod.swap '' discFrames) =
      Prod.map Bundle.TotalSpace.proj Bundle.TotalSpace.proj '' discFrames := by
  ext p
  constructor
  · rintro ⟨_, ⟨_, ⟨x, u, v, hx, hd, rfl⟩, rfl⟩, rfl⟩
    exact ⟨_, ⟨x, u, v, hx, hd, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨x, u, v, hx, hd, rfl⟩, rfl⟩
    exact ⟨_, ⟨_, ⟨x, u, v, hx, hd, rfl⟩, rfl⟩, rfl⟩

/-- `flip` preserves the norm. -/
theorem norm_flip (x : (EuclideanSpace ℝ (Fin 4))) : ‖flip x‖ = ‖x‖ := by
  rw [flip_apply]
  simp [EuclideanSpace.norm_eq, Fin.sum_univ_four]
  ring_nf

end FoamCat.CarriedDisc

end
