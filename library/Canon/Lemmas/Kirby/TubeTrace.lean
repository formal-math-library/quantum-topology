/-
The boundary of the trace along a tube of a link in the 3-sphere, with its gluing maps, its
invariance under isotopies of the link, its existence as an oriented Dehn surgery, and its first
homology for a knot.
-/
import Canon.Lemmas.Kirby.TraceBoundary
import Canon.Lemmas.Kirby.TraceFilling
import Canon.Lemmas.Knot.SphereFramingLinking
import Canon.Lemmas.Manifold.Orientation.OpensExtend
import Canon.Lemmas.Manifold3.KnotSurgeryHomology
import Canon.Lemmas.Manifold3.OrientedSurgeryTwist
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# The trace along a tube of a link

Let `T` be a tube of a link in the 3-sphere.  The handles of the trace are attached by the maps
`(a, b) ↦ T i (arg a, b)` of `S¹ × D²`.  These maps are continuous and jointly injective, and the
exterior of their open solid tori is the exterior of the link with respect to `T`.

The boundary of the trace is then a Dehn filling of this exterior along the parallels
`u ↦ T i (arg u, 1)` of the tube, that is, the result of the Dehn surgery with coefficients `0/1`
measured in `T`; the gluing maps are the canonical maps of the exterior and of the parts
`D² × ∂D²` of the handles (`Kirby.Trace.isDehnFillingGluing_boundary_tube`,
`Kirby.Trace.isDehnSurgeryVia_boundary_tube`).  By the uniqueness of Dehn filling this recognises
the boundary of the trace: every space obtained from the exterior by attaching solid tori whose
meridians are the parallels is homeomorphic to it, compatibly with the two copies of the exterior
(`Kirby.Trace.exists_homeomorph_boundary_tube`).

## Isotopy invariance

The boundary of the trace, with its identification of the exterior, depends only on the isotopy
class of the link and on the linking numbers of the parallels with their components, not on the
labels or on the orientations of the components (`Kirby.Trace.exists_tube_of_isotopic`).  An
isotopy of links in the 3-sphere extends to a smooth family of diffeomorphisms of the sphere
which starts at the identity; its end `ψ` preserves the orientation of the sphere
(`Manifold.Orientation.preserves_of_diffeomorph_family`) and carries a tube `T` of the first
link, relabelled and reflected as the components are (`Knot.Tube.relabel`), to a tube `T'` of the
second link.  The linking numbers of the parallels are unchanged, and gluing maps for the surgery
measured in `T` become gluing maps for the surgery measured in `T'` after composition with
`ψ⁻¹` (`Manifold3.IsDehnSurgeryVia.exists_of_forall_tube_eq`).

## Existence

Every link of the 3-sphere has a tube that preserves the orientation of the sphere and whose
parallels have prescribed linking numbers with their components: a zero-framed tube, twisted
(`Knot.Tube.exists_preservesOrientation_sphereLinkingNumber_eq`).  An oriented 3-manifold obtained
from the sphere by oriented Dehn surgery along a tube `T` with the coefficients `0/1` is the
boundary of the trace along `T`, compatibly with the exterior, smoothly and with the orientations
there (`Kirby.Trace.exists_homeomorph_boundary_of_isOrientedDehnSurgery`); with integral
coefficients `k i / 1` it is the boundary of the trace along the twisted tube `T.twist k`
(`Kirby.Trace.exists_homeomorph_boundary_twist_of_isOrientedDehnSurgery`).

## Homology

For a knot, the first homology of the boundary of the trace along a tube `T`, and of every space
homeomorphic to it, is cyclic of order `|f|`, where `f` is the linking number of the knot with
the parallel of `T`, and infinite cyclic when `f = 0`
(`Kirby.Trace.nonempty_abelianization_mulEquiv_zmod_of_homeomorph`,
`Kirby.Trace.nonempty_homologyOne_addEquiv_zmod_of_homeomorph`): the framing number of a tube is
this linking number up to sign (`Knot.Tube.exists_hasFraming_natAbs_eq`).

The attaching maps are written out, so that the file does not depend on the definition of
surgery on a framed link.
-/

open scoped Manifold ContDiff
open Metric Set

namespace Knot

namespace Tube

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {m n : ℕ}
  {L : Link (𝓡 3) M n}

/-- The linear automorphism of `ℝ × ℂ` that is the half-turn `(t, w) ↦ (-t, conj w)` if `b` is
true and the identity otherwise. -/
noncomputable def flipCLE (b : Bool) : (ℝ × ℂ) ≃L[ℝ] (ℝ × ℂ) :=
  bif b then halfTurn else ContinuousLinearEquiv.refl ℝ (ℝ × ℂ)

/-- The half-turn reverses the circle coordinate and conjugates the disc coordinate. -/
@[simp] theorem flipCLE_true (p : ℝ × ℂ) : flipCLE true p = (-p.1, (starRingEnd ℂ) p.2) := rfl

/-- For the sign `false` nothing is moved. -/
@[simp] theorem flipCLE_false (p : ℝ × ℂ) : flipCLE false p = p := rfl

/-- The tube of a link whose components have been relabelled by an injection `e` of index sets
and reversed according to the signs `ε`: the `j`-th solid torus is the solid torus of `T` around
the component `e j`, parametrized by `(t, w) ↦ T (e j) (-t, conj w)` if that component is
reversed. -/
noncomputable def relabel (T : Tube L) (e : Fin m ↪ Fin n) (ε : Fin m → Bool) :
    Tube ((L.sublink e).reorient ε) where
  toFun j p := T (e j) (flipCLE (ε j) p)
  contMDiff' j := contMDiff_comp_cle (T.contMDiff (e j)) (flipCLE (ε j))
  periodic' j t w := by
    cases h : ε j
    · exact T.periodic (e j) t w
    · change T (e j) (-(t + 2 * Real.pi), _) = T (e j) (-t, _)
      rw [← T.periodic (e j) (-(t + 2 * Real.pi))]
      congr 2
      ring
  mfderiv_injective' j p :=
    mfderiv_comp_cle_injective (T.contMDiff (e j)) (flipCLE (ε j)) p (T.mfderiv_injective (e j) _)
  injective' i j s t w w' h := by
    obtain ⟨hij, hw, k, hk⟩ := T.injective h
    have hij' : i = j := e.injective hij
    subst hij'
    cases hε : ε i
    · rw [hε] at hw hk
      exact ⟨rfl, hw, k, hk⟩
    · rw [hε] at hw hk
      refine ⟨rfl, (starRingEnd ℂ).injective hw, -k, ?_⟩
      have hk' : -s - -t = k * (2 * Real.pi) := hk
      push_cast
      linarith
  core' j t := by
    cases hε : ε j
    · change T (e j) (t, 0) = (L.sublink e).reorient ε j t
      rw [T.core]
      simp [Link.reorient, Link.sublink, hε, Link.flip]
    · change T (e j) (-t, (starRingEnd ℂ) 0) = (L.sublink e).reorient ε j t
      rw [map_zero, T.core]
      simp [Link.reorient, Link.sublink, hε, Link.flip]

/-- The parametrizations of the relabelled tube. -/
@[simp] theorem relabel_apply (T : Tube L) (e : Fin m ↪ Fin n) (ε : Fin m → Bool) (j : Fin m)
    (p : ℝ × ℂ) : T.relabel e ε j p = T (e j) (flipCLE (ε j) p) := rfl

/-- The half-turn is an involution. -/
theorem flipCLE_flipCLE (b : Bool) (p : ℝ × ℂ) : flipCLE b (flipCLE b p) = p := by
  cases b
  · rfl
  · simp

/-- The core and the parallel of a solid torus of the relabelled tube have the same linking number
as the core and the parallel of the corresponding solid torus of the tube: reversing both curves
does not change their linking number. -/
theorem sphereLinkingNumber_corePair_relabel
    {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} (T : Tube L) (e : Fin m ↪ Fin n)
    (ε : Fin m → Bool) (j : Fin m) :
    ((T.relabel e ε).corePair j).sphereLinkingNumber 0 1 =
      (T.corePair (e j)).sphereLinkingNumber 0 1 := by
  cases hε : ε j
  · have h : (T.relabel e ε).corePair j = T.corePair (e j) := by
      ext c t
      simp [corePair, hε, relabel_apply, flipCLE_false]
    rw [h]
  · have h : (T.relabel e ε).corePair j = (T.corePair (e j)).reverse := by
      ext c t
      simp [corePair, hε, relabel_apply, flipCLE_true, Link.reverse, Link.reorient, Link.flip]
    rw [h, Link.sphereLinkingNumber_reverse]

section Transport

variable {M' : Type*} [TopologicalSpace M'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M']
  {L' : Link (𝓡 3) M' m} {T : Tube L} {T' : Tube L'} (Φ : M ≃ₜ M') (e : Fin m ≃ Fin n)
  (ε : Fin m → Bool)

/-- Let the solid tori of a tube `T'` be the images under a homeomorphism `Φ` of the solid tori
of a tube `T`, relabelled and possibly reflected by half-turns.  Then the part of a solid torus
of `T'` over a set of disc coordinates that is closed under conjugation is the image of the
corresponding part of the solid torus of `T`. -/
theorem image_eq_of_forall_eq (hT : ∀ k p, T' k p = Φ (T (e k) (flipCLE (ε k) p))) (k : Fin m)
    {s : Set ℂ} (hs : ∀ w, (starRingEnd ℂ) w ∈ s ↔ w ∈ s) :
    T' k '' (univ ×ˢ s) = Φ '' (T (e k) '' (univ ×ˢ s)) := by
  have hmem : ∀ p : ℝ × ℂ, p ∈ (univ : Set ℝ) ×ˢ s → flipCLE (ε k) p ∈ (univ : Set ℝ) ×ˢ s := by
    intro p hp
    refine ⟨mem_univ _, ?_⟩
    cases ε k
    · exact hp.2
    · exact (hs _).2 hp.2
  ext x
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨_, ⟨_, hmem p hp, rfl⟩, (hT k p).symm⟩
  · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    refine ⟨flipCLE (ε k) p, hmem p hp, ?_⟩
    rw [hT, flipCLE_flipCLE]

/-- The open tubular neighbourhood of `T'` is the image of the open tubular neighbourhood of
`T`. -/
theorem openTube_eq_image_of_forall_eq (hT : ∀ k p, T' k p = Φ (T (e k) (flipCLE (ε k) p))) :
    T'.openTube = Φ '' T.openTube := by
  have h : ∀ k, T' k '' (univ ×ˢ ball (0 : ℂ) 1) = Φ '' (T (e k) '' (univ ×ˢ ball (0 : ℂ) 1)) :=
    fun k => image_eq_of_forall_eq Φ e ε hT k (fun w => by simp)
  unfold openTube
  simp only [h]
  rw [← image_iUnion]
  congr 1
  exact e.surjective.iUnion_comp fun i => T i '' (univ ×ˢ ball (0 : ℂ) 1)

/-- The closed tubular neighbourhood of `T'` is the image of the closed tubular neighbourhood of
`T`. -/
theorem closedTube_eq_image_of_forall_eq (hT : ∀ k p, T' k p = Φ (T (e k) (flipCLE (ε k) p))) :
    T'.closedTube = Φ '' T.closedTube := by
  have h : ∀ k, T' k '' (univ ×ˢ closedBall (0 : ℂ) 1) =
      Φ '' (T (e k) '' (univ ×ˢ closedBall (0 : ℂ) 1)) :=
    fun k => image_eq_of_forall_eq Φ e ε hT k (fun w => by simp)
  unfold closedTube
  simp only [h]
  rw [← image_iUnion]
  congr 1
  exact e.surjective.iUnion_comp fun i => T i '' (univ ×ˢ closedBall (0 : ℂ) 1)

/-- The exterior of `T'` is the image of the exterior of `T`. -/
theorem exterior_eq_image_of_forall_eq (hT : ∀ k p, T' k p = Φ (T (e k) (flipCLE (ε k) p))) :
    T'.exterior = Φ '' T.exterior := by
  rw [exterior, exterior, openTube_eq_image_of_forall_eq Φ e ε hT, image_compl_eq Φ.bijective]

/-- The boundary tori of `T'` are the images of the boundary tori of `T`. -/
theorem boundaryTorus_eq_image_of_forall_eq
    (hT : ∀ k p, T' k p = Φ (T (e k) (flipCLE (ε k) p))) (k : Fin m) :
    T'.boundaryTorus k = Φ '' T.boundaryTorus (e k) :=
  image_eq_of_forall_eq Φ e ε hT k (fun w => by simp)

/-- The inverse of `Φ` carries the exterior of `T'` into the exterior of `T`. -/
theorem symm_mem_exterior_of_forall_eq (hT : ∀ k p, T' k p = Φ (T (e k) (flipCLE (ε k) p)))
    {x : M'} (hx : x ∈ T'.exterior) : Φ.symm x ∈ T.exterior := by
  rw [exterior_eq_image_of_forall_eq Φ e ε hT] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  rw [Φ.symm_apply_apply]
  exact hy

end Transport

end Tube

end Knot

namespace Manifold3

/-- Gluing maps of a Dehn filling may be relabelled by a bijection of the index sets. -/
theorem IsDehnFillingGluing.reindex {ι κ : Type*} [Finite ι] [Finite κ] {N W : Type*}
    [TopologicalSpace N] [TopologicalSpace W] (e : κ ≃ ι) {j : N → W}
    {g : ι → closedBall (0 : ℂ) 1 × Circle → W} {T : ι → Set N} {c : ι → Circle → N}
    (h : IsDehnFillingGluing j g T c) :
    IsDehnFillingGluing j (fun k => g (e k)) (fun k => T (e k)) (fun k => c (e k)) := by
  obtain ⟨hj, hg, hd, hcov, hint, hbd, hmer⟩ := h
  refine ⟨hj, fun k => hg (e k), fun i k hik => hd _ _ (e.injective.ne hik), ?_,
    fun k => hint (e k), fun k => hbd (e k), fun k u => hmer (e k) u⟩
  rw [← hcov]
  congr 1
  exact e.surjective.iUnion_comp fun i => Set.range (g i)

open Knot

variable {M M' : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [TopologicalSpace M'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M'] {m n : ℕ}
  {L : Link (𝓡 3) M n} {L' : Link (𝓡 3) M' m}

/-- **Transport of a surgery along a homeomorphism of the ambient manifolds.**  Let the solid
tori of a tube `T'` be the images under a homeomorphism `Φ` of the solid tori of a tube `T`,
relabelled and possibly reflected by half-turns.  If maps `j` of the exterior of `T` and `g i` of
solid tori exhibit a space `W` as the result of the Dehn surgery with coefficients `0/1` measured
in `T`, then `j ∘ Φ⁻¹` together with suitable maps of solid tori exhibits `W` as the result of the
Dehn surgery with coefficients `0/1` measured in `T'`: the parallels of `T'` are the images of
the parallels of `T`, possibly reversed. -/
theorem IsDehnSurgeryVia.exists_of_forall_tube_eq {T : Tube L} {T' : Tube L'} (Φ : M ≃ₜ M')
    (e : Fin m ≃ Fin n) (ε : Fin m → Bool)
    (hT : ∀ k p, T' k p = Φ (T (e k) (Tube.flipCLE (ε k) p)))
    {W : Type*} [TopologicalSpace W] {j : T.exterior → W}
    {g : Fin n → closedBall (0 : ℂ) 1 × Circle → W}
    (h : IsDehnSurgeryVia T (fun _ => 0) (fun _ => 1) j g) :
    ∃ g' : Fin m → closedBall (0 : ℂ) 1 × Circle → W,
      IsDehnSurgeryVia T' (fun _ => 0) (fun _ => 1)
        (fun x : T'.exterior =>
          j ⟨Φ.symm x, Tube.symm_mem_exterior_of_forall_eq Φ e ε hT x.2⟩) g' := by
  obtain ⟨c, hc, hG⟩ := h
  have hext := Tube.exterior_eq_image_of_forall_eq Φ e ε hT
  have hE : ∀ x : T.exterior, Φ x ∈ T'.exterior := fun x => by
    rw [hext]
    exact mem_image_of_mem Φ x.2
  have hE' : ∀ x : T'.exterior, Φ.symm x ∈ T.exterior := fun x =>
    Tube.symm_mem_exterior_of_forall_eq Φ e ε hT x.2
  let E : T.exterior ≃ₜ T'.exterior :=
    { toFun := fun x => ⟨Φ x, hE x⟩
      invFun := fun x => ⟨Φ.symm x, hE' x⟩
      left_inv := fun x => Subtype.ext (Φ.symm_apply_apply x)
      right_inv := fun x => Subtype.ext (Φ.apply_symm_apply x)
      continuous_toFun := (Φ.continuous.comp continuous_subtype_val).subtype_mk hE
      continuous_invFun := (Φ.symm.continuous.comp continuous_subtype_val).subtype_mk hE' }
  have h1 := (hG.of_homeomorph E).reindex e
  have htori : (fun k => E '' (Subtype.val ⁻¹' T.boundaryTorus (e k))) =
      fun k => (Subtype.val ⁻¹' T'.boundaryTorus k : Set ↥T'.exterior) := by
    funext k
    ext y
    rw [mem_preimage, Tube.boundaryTorus_eq_image_of_forall_eq Φ e ε hT k]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact mem_image_of_mem Φ hx
    · rintro ⟨x, hx, hxy⟩
      exact ⟨⟨x, T.boundaryTorus_subset_exterior _ hx⟩, hx, Subtype.ext hxy⟩
  rw [htori] at h1
  have hρ : ∀ k, ∃ ρ' : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1,
      (∀ w, ‖((ρ' w : closedBall (0 : ℂ) 1) : ℂ)‖ = ‖(w : ℂ)‖) ∧
        ∀ u : Circle, ρ' (SolidTorusExtension.circleToDisc u) =
          SolidTorusExtension.circleToDisc (bif ε k then u⁻¹ else u) := by
    intro k
    cases ε k
    · exact ⟨Homeomorph.refl _, fun _ => rfl, fun _ => rfl⟩
    · exact exists_homeomorph_disc_of_circle (Homeomorph.inv Circle)
  choose ρ' hρn hρb using hρ
  refine ⟨fun k => g (e k) ∘ (ρ' k).prodCongr (Homeomorph.refl Circle),
    fun k u => ⟨tubeCurve T' k 0 1 u, tubeCurve_mem_exterior T' k 0 1 u⟩, fun _ _ => rfl, ?_⟩
  refine h1.comp_homeomorph (fun k => (ρ' k).prodCongr (Homeomorph.refl Circle))
    (fun k x => hρn k x.1) (fun k u => ?_)
  have hm : ((ρ' k).prodCongr (Homeomorph.refl Circle)) (solidTorusMeridian u) =
      solidTorusMeridian (bif ε k then u⁻¹ else u) := Prod.ext (hρb k u) rfl
  rw [hm, hG.2.2.2.2.2.2 (e k)]
  change j (c (e k) (bif ε k then u⁻¹ else u)) = j ⟨Φ.symm (tubeCurve T' k 0 1 u), _⟩
  congr 1
  apply Subtype.ext
  rw [hc]
  change tubeCurve T (e k) 0 1 (bif ε k then u⁻¹ else u) = Φ.symm (tubeCurve T' k 0 1 u)
  unfold tubeCurve
  rw [hT, Φ.symm_apply_apply]
  simp only [Int.cast_one, one_mul, zpow_zero]
  cases ε k
  · rfl
  · have hu : u⁻¹ = Circle.exp (-Complex.arg (u : ℂ)) := by
      rw [Circle.exp_neg, Circle.exp_arg]
    simp only [cond_true, Tube.flipCLE_true]
    rw [hu, T.apply_arg_exp]
    simp

end Manifold3

namespace Kirby

namespace Trace

variable {n : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
  (T : Knot.Tube L)

/-- The attaching maps `(a, b) ↦ T i (arg a, b)` of a tube are continuous, although the angle is
not. -/
theorem continuous_tube_arg (i : Fin n) :
    Continuous fun p : Circle × closedBall (0 : ℂ) 1 =>
      T i (Complex.arg (p.1 : ℂ), (p.2 : ℂ)) :=
  (T.continuous_solidTorusMap i).comp (continuous_snd.prodMk continuous_fst)

/-- The attaching maps `(a, b) ↦ T i (arg a, b)` of a tube are jointly injective. -/
theorem tube_arg_injective (i j : Fin n) (p q : Circle × closedBall (0 : ℂ) 1)
    (h : T i (Complex.arg (p.1 : ℂ), (p.2 : ℂ)) = T j (Complex.arg (q.1 : ℂ), (q.2 : ℂ))) :
    i = j ∧ p = q := by
  have h1 : T.solidTorusMap i (p.2, p.1) = T.solidTorusMap j (q.2, q.1) := h
  obtain ⟨hij, hpq⟩ := T.solidTorusMap_eq_iff.1 h1
  exact ⟨hij, Prod.ext (Prod.mk.inj hpq).2 (Prod.mk.inj hpq).1⟩

/-- The exterior of the open solid tori of the attaching maps `(a, b) ↦ T i (arg a, b)` of a tube
is the exterior of the link with respect to the tube. -/
theorem exterior_tube_arg :
    exterior (fun (i : Fin n) (p : Circle × closedBall (0 : ℂ) 1) =>
      T i (Complex.arg (p.1 : ℂ), (p.2 : ℂ))) = T.exterior := by
  ext x
  constructor
  · intro hx hmem
    obtain ⟨i, ⟨s, w⟩, ⟨-, hw⟩, rfl⟩ := mem_iUnion.1 hmem
    have hw' : ‖w‖ < 1 := mem_ball_zero_iff.1 hw
    exact hx i (Circle.exp s) ⟨w, mem_closedBall_zero_iff.2 hw'.le⟩ hw'
      (T.apply_arg_exp i s w)
  · intro hx i a b hb h
    exact hx (mem_iUnion.2 ⟨i, (Complex.arg (a : ℂ), (b : ℂ)),
      ⟨mem_univ _, mem_ball_zero_iff.2 hb⟩, h⟩)

/-- The exterior of the open solid tori of the attaching maps of a tube is closed. -/
theorem isClosed_exterior_tube_arg :
    IsClosed (exterior (fun (i : Fin n) (p : Circle × closedBall (0 : ℂ) 1) =>
      T i (Complex.arg (p.1 : ℂ), (p.2 : ℂ)))) := by
  rw [exterior_tube_arg]
  exact T.isClosed_exterior

/-- The boundary of the trace along a tube `T` of a link in the 3-sphere is a Dehn filling of the
exterior of the link along the boundary tori of `T`, with the parallels `u ↦ T i (arg u, 1)` as
slopes; the gluing maps are the canonical maps of the exterior and of the parts `D² × ∂D²` of the
handles into the boundary of the trace. -/
theorem isDehnFillingGluing_boundary_tube (c : Fin n → Circle → T.exterior)
    (hc : ∀ i (u : Circle), (c i u : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
      T i (Complex.arg (u : ℂ), 1)) :
    Manifold3.IsDehnFillingGluing
      (fun x : T.exterior =>
        boundaryMk (fun (i : Fin n) (p : Circle × closedBall (0 : ℂ) 1) =>
          T i (Complex.arg (p.1 : ℂ), (p.2 : ℂ)))
          (Sum.inl ⟨x.1, (exterior_tube_arg T).superset x.2⟩))
      (fun i q =>
        boundaryMk (fun (i : Fin n) (p : Circle × closedBall (0 : ℂ) 1) =>
          T i (Complex.arg (p.1 : ℂ), (p.2 : ℂ))) (Sum.inr (i, q)))
      (fun i => Subtype.val ⁻¹' T.boundaryTorus i) c := by
  have h := (isDehnFillingGluing_boundaryMk _ (continuous_tube_arg T)
    (isClosed_exterior_tube_arg T) (tube_arg_injective T)).of_homeomorph
    (Homeomorph.setCongr (exterior_tube_arg T))
  have hT : (fun i => Homeomorph.setCongr (exterior_tube_arg T) ''
      {x : ↥(exterior (fun (i : Fin n) (p : Circle × closedBall (0 : ℂ) 1) =>
        T i (Complex.arg (p.1 : ℂ), (p.2 : ℂ)))) | ∃ a b : Circle,
        T i (Complex.arg (a : ℂ), (b : ℂ)) = x.1}) =
      fun i => (Subtype.val ⁻¹' T.boundaryTorus i : Set ↥T.exterior) := by
    funext i
    ext y
    constructor
    · rintro ⟨x, ⟨a, b, hab⟩, rfl⟩
      have hx : ((Homeomorph.setCongr (exterior_tube_arg T) x : ↥T.exterior) :
          sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = x.1 := rfl
      rw [mem_preimage, hx, ← hab]
      exact ⟨(Complex.arg (a : ℂ), (b : ℂ)), ⟨mem_univ _, mem_sphere_zero_iff_norm.2 b.norm_coe⟩,
        rfl⟩
    · rintro ⟨⟨s, w⟩, ⟨-, hw⟩, hsw⟩
      have hw' : ‖w‖ = 1 := mem_sphere_zero_iff_norm.1 hw
      refine ⟨⟨y.1, (exterior_tube_arg T).superset y.2⟩,
        ⟨Circle.exp s, ⟨w, mem_sphere_zero_iff_norm.2 hw'⟩, ?_⟩, rfl⟩
      exact (T.apply_arg_exp i s w).trans hsw
  have hcurve : (fun (i : Fin n) (u : Circle) => Homeomorph.setCongr (exterior_tube_arg T)
      ⟨T i (Complex.arg (u : ℂ), (((1 : Circle) : ℂ))),
        tube_mem_exterior _ (tube_arg_injective T) i u
          (b := ⟨((1 : Circle) : ℂ), mem_closedBall_zero_iff.2 (1 : Circle).norm_coe.le⟩)
          (1 : Circle).norm_coe⟩) = c := by
    funext i u
    apply Subtype.ext
    rw [hc, ← Circle.coe_one]
    rfl
  rw [hT, hcurve] at h
  exact h

/-- The boundary of the trace along a tube `T` of a link in the 3-sphere is the result of the
Dehn surgery on the link with coefficients `0/1` measured in `T`, the meridians of the new solid
tori being glued onto the parallels of the tube; the gluing maps are the canonical maps of the
exterior and of the parts `D² × ∂D²` of the handles into the boundary of the trace. -/
theorem isDehnSurgeryVia_boundary_tube :
    Manifold3.IsDehnSurgeryVia T (fun _ => 0) (fun _ => 1)
      (fun x : T.exterior =>
        boundaryMk (fun (i : Fin n) (p : Circle × closedBall (0 : ℂ) 1) =>
          T i (Complex.arg (p.1 : ℂ), (p.2 : ℂ)))
          (Sum.inl ⟨x.1, (exterior_tube_arg T).superset x.2⟩))
      (fun i q =>
        boundaryMk (fun (i : Fin n) (p : Circle × closedBall (0 : ℂ) 1) =>
          T i (Complex.arg (p.1 : ℂ), (p.2 : ℂ))) (Sum.inr (i, q))) :=
  ⟨fun i u => ⟨Manifold3.tubeCurve T i 0 1 u, Manifold3.tubeCurve_mem_exterior T i 0 1 u⟩,
    fun _ _ => rfl,
    isDehnFillingGluing_boundary_tube T _ fun i u => by simp [Manifold3.tubeCurve]⟩

/-- **Recognition of the boundary of the trace.**  Let `T` be a tube of a link in the 3-sphere,
and let maps `j` of the exterior of the link and `g i` of solid tori into a space `M` exhibit `M`
as the result of the Dehn surgery with coefficients `0/1` measured in `T`: the meridians of the
solid tori are glued onto the parallels of the tube.  Then `M` is homeomorphic to the boundary of
the trace along `T`, by a homeomorphism which sends the point `j x` to the class of the point `x`
of the sphere. -/
theorem exists_homeomorph_boundary_tube {M : Type*} [TopologicalSpace M] {j : T.exterior → M}
    {g : Fin n → closedBall (0 : ℂ) 1 × Circle → M}
    (h : Manifold3.IsDehnSurgeryVia T (fun _ => 0) (fun _ => 1) j g) :
    ∃ e : M ≃ₜ surgeredSphere (fun (i : Fin n) (p : Circle × closedBall (0 : ℂ) 1) =>
        T i (Complex.arg (p.1 : ℂ), (p.2 : ℂ))),
      ∀ x : T.exterior,
        (e (j x) : Trace (fun (i : Fin n) (p : Circle × closedBall (0 : ℂ) 1) =>
          T i (Complex.arg (p.1 : ℂ), (p.2 : ℂ)))) =
          ball _ ⟨x.1, sphere_subset_closedBall x.1.2⟩ := by
  obtain ⟨e, he, -⟩ := h.exists_homeomorph_image_union (isDehnSurgeryVia_boundary_tube T) ∅
  exact ⟨e, fun x => congrArg Subtype.val (he x)⟩

section Isotopy

open Knot

variable {m : ℕ} {L' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}

/-- **The boundary of the trace depends only on the isotopy class of the framed link.**  Let `T`
be a tube of a link `L` in the 3-sphere and let a space `N` be identified with the boundary of the
trace along `T` by a homeomorphism `h` and a map `g` of the sphere as in the definition of
surgery on a framed link.  Let the link `L'` be isotopic to `L` with its components relabelled by
the bijection `e` and reversed according to the signs `ε`.  Then `L'` has a tube `T'` whose
parallels have the same linking numbers with their components as the corresponding parallels of
`T`, and `N` is identified in the same way with the boundary of the trace along `T'`. -/
theorem exists_tube_of_isotopic (e : Fin m ≃ Fin n) (ε : Fin m → Bool)
    (hiso : ((L.sublink e.toEmbedding).reorient ε).IsotopicB L')
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
    [IsManifold I 1 N] (o : Manifold.Orientation I N)
    (h : N ≃ₜ surgeredSphere (fun (i : Fin n) (p : Circle × closedBall (0 : ℂ) 1) =>
      T i (Complex.arg (p.1 : ℂ), (p.2 : ℂ))))
    (g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → N)
    (hg : ∀ x, x ∉ T.openTube →
      (h (g x) : Trace (fun (i : Fin n) (p : Circle × closedBall (0 : ℂ) 1) =>
        T i (Complex.arg (p.1 : ℂ), (p.2 : ℂ)))) = ball _ ⟨x, sphere_subset_closedBall x.2⟩)
    (hsm : ContMDiffOn (𝓡 3) I ∞ g T.closedTubeᶜ)
    (hor : ∀ x, x ∉ T.closedTube → (Manifold.sphereOrientation 3).PreservesAt o g x) :
    ∃ T' : Tube L',
      (∀ k, (T'.corePair k).sphereLinkingNumber 0 1 =
        (T.corePair (e k)).sphereLinkingNumber 0 1) ∧
      ∃ (h' : N ≃ₜ surgeredSphere (fun (i : Fin m) (p : Circle × closedBall (0 : ℂ) 1) =>
          T' i (Complex.arg (p.1 : ℂ), (p.2 : ℂ))))
        (g' : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → N),
        (∀ x, x ∉ T'.openTube →
          (h' (g' x) : Trace (fun (i : Fin m) (p : Circle × closedBall (0 : ℂ) 1) =>
            T' i (Complex.arg (p.1 : ℂ), (p.2 : ℂ)))) =
              ball _ ⟨x, sphere_subset_closedBall x.2⟩) ∧
        ContMDiffOn (𝓡 3) I ∞ g' T'.closedTubeᶜ ∧
        ∀ x, x ∉ T'.closedTube → (Manifold.sphereOrientation 3).PreservesAt o g' x := by
  obtain ⟨ψ, hψ, hψ0, hψ1⟩ := hiso.exists_diffeomorph_family_sphere
  have hn0 : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hd : ∀ x, Function.Injective (mfderiv (𝓡 3) (𝓡 3) (ψ 1) x) := fun x =>
    (((ψ 1).isLocalDiffeomorph x).mfderivToContinuousLinearEquiv hn0).injective
  let T' : Tube L' := ((T.relabel e.toEmbedding ε).map (ψ 1) (ψ 1).contMDiff (ψ 1).injective
    hd).copy L' (fun i t => (hψ1 i t).symm)
  have hT : ∀ k p, T' k p = (ψ 1).toHomeomorph (T (e k) (Tube.flipCLE (ε k) p)) :=
    fun _ _ => rfl
  refine ⟨T', fun k => ?_, ?_⟩
  · have h1 : ((T.relabel e.toEmbedding ε).corePair k).IsotopicB (T'.corePair k) :=
      Link.isotopic_of_smoothAmbientIsotopic ⟨inferInstance, inferInstance, ψ, hψ, hψ0, rfl⟩
    rw [← h1.sphereLinkingNumber_eq 0 1]
    exact Tube.sphereLinkingNumber_corePair_relabel T e.toEmbedding ε k
  · obtain ⟨c, hc, hG⟩ := isDehnSurgeryVia_boundary_tube T
    obtain ⟨g'', hV⟩ := Manifold3.IsDehnSurgeryVia.exists_of_forall_tube_eq (ψ 1).toHomeomorph e ε
      hT ⟨c, hc, hG.of_homeomorph_right h.symm⟩
    obtain ⟨h', hh'⟩ := exists_homeomorph_boundary_tube T' hV
    have hsymm : ∀ {x}, x ∉ T'.closedTube → (ψ 1).symm x ∉ T.closedTube := by
      intro x hx hmem
      rw [Tube.closedTube_eq_image_of_forall_eq (ψ 1).toHomeomorph e ε hT] at hx
      exact hx ⟨_, hmem, (ψ 1).apply_symm_apply x⟩
    refine ⟨h', g ∘ (ψ 1).symm, fun x hx => ?_, ?_, fun x hx => ?_⟩
    · have hy : (ψ 1).symm x ∈ T.exterior :=
        Tube.symm_mem_exterior_of_forall_eq (ψ 1).toHomeomorph e ε hT hx
      have h2 : g ((ψ 1).symm x) = h.symm (boundaryMk _
          (Sum.inl ⟨(ψ 1).symm x, (exterior_tube_arg T).superset hy⟩)) := by
        rw [Homeomorph.eq_symm_apply]
        exact Subtype.ext (hg _ hy)
      rw [← hh' ⟨x, hx⟩]
      exact congrArg (fun y => (h' y).1) h2
    · exact hsm.comp (ψ 1).symm.contMDiff.contMDiffOn fun x hx => hsymm hx
    · have hpres : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3)
          (ψ 1) :=
        Manifold.Orientation.preserves_of_diffeomorph_family _ ψ hψ hψ0 1
      have hy := hsymm hx
      exact Manifold.Orientation.PreservesAt.comp (hor _ hy) (hpres.diffeomorph_symm x)
        ((hsm.contMDiffAt (T.isCompact_closedTube.isClosed.isOpen_compl.mem_nhds
          hy)).mdifferentiableAt (by simp))
        ((ψ 1).symm.mdifferentiable (by simp) x)

end Isotopy

end Trace

end Kirby

/-! ## Existence: oriented Dehn surgery and the boundary of the trace -/

namespace Knot

namespace Tube

variable {n : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}

/-- Twisting a zero-framed tube of a link in the 3-sphere that preserves the orientation of the
sphere `k i` times around the `i`-th component gives a tube whose parallels have the linking
numbers `k i` with their components. -/
theorem sphereLinkingNumber_corePair_twist_of_isZeroFramed {T : Knot.Tube L}
    (hz : T.IsZeroFramed) (ho : T.PreservesOrientation (Manifold.sphereOrientation 3))
    (k : Fin n → ℤ) (i : Fin n) :
    ((T.twist k).corePair i).sphereLinkingNumber 0 1 = k i := by
  have hT : (T.twist k).PreservesOrientation (Manifold.sphereOrientation 3) := fun j =>
    (twist_preserves_iff k).2 (ho j)
  have h0 : T.HasFraming i 0 := (hz i).trans (zpow_zero _).symm
  have h1 : (T.twist k).HasFraming i (0 + k i) := (T.hasFraming_twist_iff k i 0).2 h0
  rw [zero_add] at h1
  exact ((T.twist k).abelianization_eq_meridian_zpow_iff_of_frameDet_pos i
    ((preservesOrientation_sphere_iff _).1 hT i (0, 0)) ((T.twist k).parallelLoop i)
    ((T.twist k).meridianLoop i) (fun _ => rfl) (fun _ => rfl) (k i)).1 h1

/-- Every link of the 3-sphere has a tube that preserves the orientation of the sphere and whose
parallels have prescribed linking numbers with their components: a zero-framed tube, twisted
`f i` times around the `i`-th component. -/
theorem exists_preservesOrientation_sphereLinkingNumber_eq
    (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (f : Fin n → ℤ) :
    ∃ T : Knot.Tube L, T.PreservesOrientation (Manifold.sphereOrientation 3) ∧
      ∀ i, (T.corePair i).sphereLinkingNumber 0 1 = f i := by
  obtain ⟨T₀, hz, ho, -⟩ :=
    exists_isZeroFramed_preservesOrientation_sphere L isOpen_univ (subset_univ _)
  exact ⟨T₀.twist f, fun i => (twist_preserves_iff f).2 (ho i),
    sphereLinkingNumber_corePair_twist_of_isZeroFramed hz ho f⟩

end Tube

end Knot

namespace Kirby

namespace Trace

variable {n : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}

/-- **An oriented Dehn surgery with coefficients `0/1` is the boundary of the trace.**  Let `T`
be a tube of a link in the 3-sphere and let the oriented 3-manifold `(M, o)` be obtained from the
sphere by oriented Dehn surgery along `T` with the coefficients `0/1`: the meridians of the new
solid tori are the parallels of `T`.  Then there are a homeomorphism `h` of `M` onto the boundary
of the trace along `T` and a map `g` of the sphere into `M` such that `h` sends `g x` to the
class of `x` for every point `x` of the sphere outside the open solid tori of `T`, and such that,
outside the closed solid tori, `g` is smooth and carries the standard orientation of the sphere
to `o`. -/
theorem exists_homeomorph_boundary_of_isOrientedDehnSurgery {T : Knot.Tube L}
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
    (hs : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => 0)
      (fun _ => 1) o) :
    ∃ (h : M ≃ₜ surgeredSphere (fun (i : Fin n) (p : Circle × closedBall (0 : ℂ) 1) =>
        T i (Complex.arg (p.1 : ℂ), (p.2 : ℂ))))
      (g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M),
      (∀ x, x ∉ T.openTube →
        (h (g x) : Trace (fun (i : Fin n) (p : Circle × closedBall (0 : ℂ) 1) =>
          T i (Complex.arg (p.1 : ℂ), (p.2 : ℂ)))) =
          ball _ ⟨x, sphere_subset_closedBall x.2⟩) ∧
      ContMDiffOn (𝓡 3) (𝓡 3) ∞ g T.closedTubeᶜ ∧
      ∀ x, x ∉ T.closedTube → (Manifold.sphereOrientation 3).PreservesAt o g x := by
  classical
  obtain ⟨hM, -, e, h, r, s, he, hes, ⟨oU, hoU, hoe⟩, hhs, hho, hcov, hdet, hglue⟩ := hs
  have hbh : ∀ i x, Function.Bijective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (h i) x) := fun i x =>
    Manifold3.SurgeryData.bijective_mfderiv_of_preservesAt (hho i x)
  obtain ⟨K, T', hT'⟩ := Manifold3.SurgeryData.exists_tube he.isEmbedding hhs hbh hdet hglue
  obtain ⟨E, hE⟩ := exists_homeomorph_boundary_tube T
    (Manifold3.SurgeryData.isDehnSurgeryVia T' hT' he.isEmbedding hhs hbh hcov hdet hglue)
  obtain ⟨x₀, hx₀⟩ := exterior_nonempty _ (tube_arg_injective T)
  rw [exterior_tube_arg] at hx₀
  have hcompl : ∀ x, x ∉ T.closedTube → x ∈ L.complement := fun x hx =>
    Manifold3.SurgeryData.exterior_subset_complement T fun h' =>
      hx (by rw [Knot.Tube.closedTube_eq]; exact Or.inl h')
  let g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M := fun x =>
    if hx : x ∈ L.complement then e ⟨x, hx⟩
    else e ⟨x₀, Manifold3.SurgeryData.exterior_subset_complement T hx₀⟩
  have hg : ∀ y : L.complement, g y = e y := fun y => dif_pos y.2
  refine ⟨E, g, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · rw [hg ⟨x, Manifold3.SurgeryData.exterior_subset_complement T hx⟩]
    exact hE ⟨x, hx⟩
  · exact (Manifold.contMDiffAt_of_eq_on_opens hes hg ⟨x, hcompl x hx⟩).contMDiffWithinAt
  · exact Manifold.Orientation.preservesAt_of_eq_on_opens hoU hoe (hes.of_le (by simp)) hg
      ⟨x, hcompl x hx⟩

/-- **An oriented Dehn surgery with integral coefficients is the boundary of a trace.**  Let `T`
be a tube of a link in the 3-sphere and let the oriented 3-manifold `(M, o)` be obtained from the
sphere by oriented Dehn surgery along `T` with the coefficients `k i / 1`.  The meridians of the
new solid tori are the parallels of the tube `T.twist k`, the tube `T` twisted `k i` times around
the `i`-th component; so `(M, o)` is the boundary of the trace along `T.twist k`, in the sense of
`Kirby.Trace.exists_homeomorph_boundary_of_isOrientedDehnSurgery`. -/
theorem exists_homeomorph_boundary_twist_of_isOrientedDehnSurgery {T : Knot.Tube L}
    {k : Fin n → ℤ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
    (hs : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T k (fun _ => 1) o) :
    ∃ (h : M ≃ₜ surgeredSphere (fun (i : Fin n) (p : Circle × closedBall (0 : ℂ) 1) =>
        T.twist k i (Complex.arg (p.1 : ℂ), (p.2 : ℂ))))
      (g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M),
      (∀ x, x ∉ (T.twist k).openTube →
        (h (g x) : Trace (fun (i : Fin n) (p : Circle × closedBall (0 : ℂ) 1) =>
          T.twist k i (Complex.arg (p.1 : ℂ), (p.2 : ℂ)))) =
          ball _ ⟨x, sphere_subset_closedBall x.2⟩) ∧
      ContMDiffOn (𝓡 3) (𝓡 3) ∞ g (T.twist k).closedTubeᶜ ∧
      ∀ x, x ∉ (T.twist k).closedTube → (Manifold.sphereOrientation 3).PreservesAt o g x := by
  obtain ⟨hM, hT, e, h, r, s, he, hes, hor, hhs, hho, hcov, hdet, hglue⟩ := hs
  refine exists_homeomorph_boundary_of_isOrientedDehnSurgery
    ⟨hM, fun i => (Knot.Tube.twist_preserves_iff k).2 (hT i), e, h, fun i => r i - k i * s i, s,
      he, hes, hor, hhs, hho, hcov, fun i => ?_, ?_⟩
  · have := hdet i
    simp only at this ⊢
    linarith
  · refine (Manifold3.SurgeryData.glue_twist_iff T k (fun _ => 0) (fun _ => 1)
      (fun i => r i - k i * s i) s).2 fun i y t u θ hy => hglue i y t u θ ?_
    rw [hy]
    congr 5
    push_cast
    ring

end Trace

end Kirby

/-! ## Homology: the first homology of the boundary of the trace for a knot -/

namespace Knot

namespace Tube

variable {n : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}

/-- Every tube of a link in the 3-sphere has a framing number on each component, equal up to
sign to the linking number of the component with the parallel of the tube. -/
theorem exists_hasFraming_natAbs_eq (T : Knot.Tube L) (i : Fin n) :
    ∃ k : ℤ, T.HasFraming i k ∧
      k.natAbs = ((T.corePair i).sphereLinkingNumber 0 1).natAbs := by
  obtain ⟨ε, hε, h⟩ := T.exists_sign_abelianization_eq_meridian_zpow_iff i
  refine ⟨ε * (T.corePair i).sphereLinkingNumber 0 1,
    (h (T.parallelLoop i) (T.meridianLoop i) (fun _ => rfl) (fun _ => rfl) _).2 ?_, ?_⟩
  · rcases hε with rfl | rfl <;> ring
  · rcases hε with rfl | rfl <;> simp

end Tube

end Knot

namespace Kirby

namespace Trace

universe u

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- A space homeomorphic to the boundary of the trace along a tube `T` of a link in the
3-sphere is obtained from the sphere by the Dehn surgery on the link with coefficients `0/1`
measured in `T`. -/
theorem isDehnSurgery_of_homeomorph_boundary_tube {n : ℕ}
    {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} (T : Knot.Tube L)
    {M : Type*} [TopologicalSpace M]
    (h : M ≃ₜ surgeredSphere (fun (i : Fin n) (p : Circle × closedBall (0 : ℂ) 1) =>
      T i (Complex.arg (p.1 : ℂ), (p.2 : ℂ)))) :
    Manifold3.IsDehnSurgery T (fun _ => 0) (fun _ => 1) M := by
  obtain ⟨c, hc, hG⟩ := isDehnSurgeryVia_boundary_tube T
  exact ⟨c, hc, (hG.of_homeomorph_right h.symm).isDehnFilling_of_subset_boundary
    T.isTopologicalManifold_exterior fun _ _ hy => T.mem_boundary_exterior hy⟩

/-- **The first homology of a surgery on a knot, as the abelianised fundamental group.**  Let
`T` be a tube of a knot in the 3-sphere and let `f` be the linking number of the knot with the
parallel of `T`.  For every space `M` homeomorphic to the boundary of the trace along `T`, the
abelianisation of the fundamental group of `M`, at every base point, is cyclic of order `|f|`,
and infinite cyclic when `f = 0`. -/
theorem nonempty_abelianization_mulEquiv_zmod_of_homeomorph (T : Knot.Tube K)
    {M : Type*} [TopologicalSpace M]
    (h : M ≃ₜ surgeredSphere (fun (i : Fin 1) (p : Circle × closedBall (0 : ℂ) 1) =>
      T i (Complex.arg (p.1 : ℂ), (p.2 : ℂ)))) (x : M) :
    Nonempty (Abelianization (FundamentalGroup M x) ≃*
      Multiplicative (ZMod ((T.corePair 0).sphereLinkingNumber 0 1).natAbs)) := by
  obtain ⟨k, hk, habs⟩ := T.exists_hasFraming_natAbs_eq 0
  obtain ⟨E⟩ :=
    (isDehnSurgery_of_homeomorph_boundary_tube T h).nonempty_abelianization_mulEquiv_zmod hk x
  have h1 : ((fun _ : Fin 1 => (0 : ℤ)) 0 + (fun _ : Fin 1 => (1 : ℤ)) 0 * k).natAbs =
      ((T.corePair 0).sphereLinkingNumber 0 1).natAbs := by
    rw [← habs]
    simp
  rw [h1] at E
  exact ⟨E⟩

/-- **The first homology of a surgery on a knot.**  Let `T` be a tube of a knot in the 3-sphere
and let `f` be the linking number of the knot with the parallel of `T`.  For every space `M`
homeomorphic to the boundary of the trace along `T`, the first singular homology group of `M`
with integer coefficients is cyclic of order `|f|`, and infinite cyclic when `f = 0`. -/
theorem nonempty_homologyOne_addEquiv_zmod_of_homeomorph (T : Knot.Tube K)
    {M : Type u} [TopologicalSpace M]
    (h : M ≃ₜ surgeredSphere (fun (i : Fin 1) (p : Circle × closedBall (0 : ℂ) 1) =>
      T i (Complex.arg (p.1 : ℂ), (p.2 : ℂ)))) :
    Nonempty ((((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) ≃+
        ZMod ((T.corePair 0).sphereLinkingNumber 0 1).natAbs) := by
  obtain ⟨k, hk, habs⟩ := T.exists_hasFraming_natAbs_eq 0
  obtain ⟨E⟩ :=
    (isDehnSurgery_of_homeomorph_boundary_tube T h).nonempty_homologyOne_addEquiv_zmod hk
  have h1 : ((fun _ : Fin 1 => (0 : ℤ)) 0 + (fun _ : Fin 1 => (1 : ℤ)) 0 * k).natAbs =
      ((T.corePair 0).sphereLinkingNumber 0 1).natAbs := by
    rw [← habs]
    simp
  rw [h1] at E
  exact ⟨E⟩

end Trace

end Kirby
