/-
The plane picture of one step of gluing.
-/
import Canon.Lemmas.Kleinian.Gluing.GluedTransfer
import Canon.Lemmas.Kleinian.Gluing.TilingImage

/-!
# The plane picture of one step

Let `z` be glued from `x`.  The gluing map of a disc `j`, read forwards, carries the image of the
disc onto the exterior of the image of the partner, a set of the sphere which contains `∞`.  A
Möbius transformation `c` with its pole in the image of the partner makes it a domain of the
plane.  In this picture the disc is seen in its own coordinates, its stabiliser is the conjugate
of that of the partner, and the part of the domain of `x` outside the partner is seen through `c`.

## Main definitions

* `Kleinian.Gluing.Setup.planeFront`, `Kleinian.Gluing.Setup.planeBack`: the map and its inverse.
* `Kleinian.Gluing.Setup.planeDisc`: the domain of the plane.
* `Kleinian.Gluing.Setup.planeGroup`: its group.

## Main results

* `Kleinian.Gluing.Setup.exists_planeMoebius`: such a `c` exists.
* `Kleinian.Gluing.Setup.IsGlued.differentiableOn_planeFront`: the map is univalent.
* `Kleinian.Gluing.Setup.planeFront_backMap`: on the partner's side it is `c`.
* `Kleinian.Gluing.Setup.IsGlued.isTiling_planeDisc`: the tiling.
* `Kleinian.Gluing.Setup.IsGlued.pullback_planeBack`: differentials in the picture.
* `Kleinian.Gluing.Setup.IsGlued.planeChart`: the half-plane chart.
-/

noncomputable section

open Complex Filter Function Hyperbolic MeasureTheory Set Topology
open scoped MatrixGroups OnePoint UpperHalfPlane
open StableMappingClass.Moduli MeasurableRiemann Kleinian.Deformation Kleinian.Teichmueller
  Kleinian.Skinning Kleinian.PoincareSeries

namespace Kleinian.Gluing.Setup

variable {I J : Type*} {S : Setup I J} {A B : Frame}

/-- The gluing map of the disc `j` read forwards and followed by `c`. -/
def planeSphere (S : Setup I J) (j : J) (c : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ)
    (x : Deformation A) (z : Deformation B) : OnePoint ℂ ≃ OnePoint ℂ :=
  (S.glueSphere j x z).symm.trans (sphereMoebius c)

/-- The map from the image of the disc to the plane. -/
def planeFront (S : Setup I J) (j : J) (c : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ)
    (x : Deformation A) (z : Deformation B) (w : ℂ) : ℂ :=
  (S.planeSphere j c x z (w : OnePoint ℂ)).elim 0 id

/-- Its inverse. -/
def planeBack (S : Setup I J) (j : J) (c : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ)
    (x : Deformation A) (z : Deformation B) (v : ℂ) : ℂ :=
  ((S.planeSphere j c x z).symm (v : OnePoint ℂ)).elim 0 id

/-- The domain of the picture. -/
def planeDisc (S : Setup I J) (j : J) (c : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ)
    (x : Deformation A) (z : Deformation B) : Set ℂ :=
  S.planeFront j c x z '' S.discImage j z

/-- The group of the picture: the stabiliser of the partner, conjugated by `c`. -/
def planeGroup (S : Setup I J) (j : J) (c : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ)
    (x : Deformation A) : Subgroup (Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) :=
  ((S.discGroup (S.τ j) x).map x.deformedGroup.subtype).map (MulAut.conj c).toMonoidHom

/-- The image of a disc is not empty. -/
theorem nonempty_discImage (hS : S.IsValid) (j : J) (z : Deformation (S.frame (S.piece j))) :
    (S.discImage j z).Nonempty := by
  obtain ⟨p, hp, -⟩ := hS.exists_mem j
  set u := (sphereMoebius (S.chart j))⁻¹ (p : OnePoint ℂ)
  have hu : u ∈ S.translate j 1 := by
    simp only [translate, mem_preimage, mul_one, u, Equiv.Perm.coe_inv, Equiv.apply_symm_apply]
    exact mem_image_of_mem _ hp
  induction h : u using OnePoint.rec with
  | infty =>
    rw [h] at hu
    exact absurd (S.frame _).infty_mem (notMem_boundary_of_mem_translate hS (one_mem _) hu)
  | coe t => exact ⟨z.map t, u, hu, by rw [h, onePointCongr_coe]⟩

/-- A Möbius transformation with its pole in the image of the partner. -/
theorem exists_planeMoebius (hS : S.IsValid) (j : J)
    (x : Deformation (S.frame (S.piece (S.τ j)))) :
    ∃ c : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ,
      ∃ w ∈ S.discImage (S.τ j) x, sphereMoebius c (w : OnePoint ℂ) = ∞ := by
  obtain ⟨w, hw⟩ := nonempty_discImage hS (S.τ j) x
  obtain ⟨g, hg⟩ : ∃ g : SL(2, ℂ), (g : Matrix (Fin 2) (Fin 2) ℂ) = !![0, 1; -1, w] :=
    ⟨⟨_, by simp [Matrix.det_fin_two_of]⟩, rfl⟩
  refine ⟨g, w, hw, ?_⟩
  rw [sphereMoebius_mk]
  by_contra hne
  exact denom_ne_zero_of_ne_infty hne (by simp [hg])

section Basic

variable {c : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ} (j : J)
  {x : Deformation A} {z : Deformation B}

/-- The forward map on the point over a point of the disc. -/
theorem glueSphere_symm_apply (p : ℂ) :
    (S.glueSphere j x z).symm (z.map.onePointCongr ((sphereMoebius (S.chart j))⁻¹
      (p : OnePoint ℂ))) = x.map.onePointCongr ((sphereMoebius (S.chart (S.τ j)))⁻¹
        ((S.glue j p : ℂ) : OnePoint ℂ)) := by
  rw [Equiv.symm_apply_eq, glueSphere_apply, Homeomorph.symm_apply_apply]
  simp only [Equiv.Perm.coe_inv, Equiv.apply_symm_apply]
  rw [← onePointCongr_coe (S.glue j), Homeomorph.symm_apply_apply]

/-- A point of the image of a disc comes from one of the disc. -/
theorem exists_mem_disc_of_mem_discImage {w : ℂ} (hw : w ∈ S.discImage j z) :
    ∃ p ∈ S.disc j, (w : OnePoint ℂ) =
      z.map.onePointCongr ((sphereMoebius (S.chart j))⁻¹ (p : OnePoint ℂ)) := by
  obtain ⟨u, ⟨p, hp, hpe⟩, hu⟩ := hw
  simp only [mul_one] at hpe
  exact ⟨p, hp, by rw [hpe, Equiv.Perm.coe_inv, Equiv.symm_apply_apply, hu]⟩

variable (hS : S.IsValid)
  (hc : ∃ w ∈ S.discImage (S.τ j) x, sphereMoebius c (w : OnePoint ℂ) = ∞)
include hS hc

/-- The map is finite on the image of the disc. -/
theorem planeSphere_ne_infty {w : ℂ} (hw : w ∈ S.discImage j z) :
    S.planeSphere j c x z (w : OnePoint ℂ) ≠ ∞ := by
  obtain ⟨p, hp, hwp⟩ := exists_mem_disc_of_mem_discImage j hw
  obtain ⟨w₀, hw₀, hc⟩ := hc
  obtain ⟨q, hq, hqe⟩ := exists_mem_disc_of_mem_discImage (S.τ j) hw₀
  intro h
  rw [planeSphere, Equiv.trans_apply, ← hc, (sphereMoebius c).injective.eq_iff, hwp,
    glueSphere_symm_apply, hqe, x.map.onePointCongr.injective.eq_iff,
    Equiv.Perm.coe_inv, (sphereMoebius (S.chart (S.τ j))).symm.injective.eq_iff,
    OnePoint.coe_eq_coe] at h
  have := hS.image_disc j ▸ mem_image_of_mem (S.glue j) hp
  exact this (subset_closure (h ▸ hq))

/-- On the image of the disc the map of the plane is that of the sphere. -/
theorem coe_planeFront {w : ℂ} (hw : w ∈ S.discImage j z) :
    ((S.planeFront j c x z w : ℂ) : OnePoint ℂ) = S.planeSphere j c x z (w : OnePoint ℂ) := by
  obtain ⟨t, ht⟩ := OnePoint.ne_infty_iff_exists.1 (planeSphere_ne_infty j hS hc hw)
  rw [planeFront, ← ht]
  rfl

/-- The inverse inverts. -/
theorem planeBack_planeFront {w : ℂ} (hw : w ∈ S.discImage j z) :
    S.planeBack j c x z (S.planeFront j c x z w) = w := by
  rw [planeBack, coe_planeFront j hS hc hw, Equiv.symm_apply_apply]
  rfl

/-- The map is injective on the image of the disc. -/
theorem injOn_planeFront : InjOn (S.planeFront j c x z) (S.discImage j z) :=
  LeftInvOn.injOn fun _ hw => planeBack_planeFront j hS hc hw

/-- The inverse takes the domain back to the image of the disc. -/
theorem mapsTo_planeBack :
    MapsTo (S.planeBack j c x z) (S.planeDisc j c x z) (S.discImage j z) := by
  rintro _ ⟨w, hw, rfl⟩
  rwa [planeBack_planeFront j hS hc hw]

end Basic

variable {x z : ∀ i, Deformation (S.frame i)} (hS : S.IsValid) (hz : S.IsGlued x z) (j : J)
  {c : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ}
  (hc : ∃ w ∈ S.discImage (S.τ j) (x (S.piece (S.τ j))), sphereMoebius c (w : OnePoint ℂ) = ∞)

include hS hc

/-- **The map is holomorphic.** -/
theorem IsGlued.differentiableOn_planeFront (hz : S.IsGlued x z) :
    DifferentiableOn ℂ (S.planeFront j c (x (S.piece (S.τ j))) (z (S.piece j)))
      (S.discImage j (z (S.piece j))) := by
  obtain ⟨xj, hxj⟩ := exists_transported (hS.carries (S.τ j)) (x (S.piece (S.τ j)))
  obtain ⟨zj, hzj⟩ := exists_transported (hS.carries j) (z (S.piece j))
  set Φ := S.gluedMap j xj zj
  set g := c.out * hxj.matrix⁻¹
  have key : ∀ w ∈ S.discImage j (z (S.piece j)),
      hzj.matrix 1 0 * w + hzj.matrix 1 1 ≠ 0 ∧ moebiusMap hzj.matrix w ∈ zj.map '' S.disc j ∧
      g 1 0 * Φ (moebiusMap hzj.matrix w) + g 1 1 ≠ 0 ∧
      S.planeFront j c (x (S.piece (S.τ j))) (z (S.piece j)) w =
        moebiusMap g (Φ (moebiusMap hzj.matrix w)) := by
    intro w hw
    obtain ⟨p, hp, hwp⟩ := exists_mem_disc_of_mem_discImage j hw
    have hu := hzj.matrix_spec ((sphereMoebius (S.chart j))⁻¹ (p : OnePoint ℂ))
    rw [Equiv.Perm.coe_inv, Equiv.apply_symm_apply, onePointCongr_coe, ← Equiv.Perm.coe_inv,
      ← hwp, sphereMoebius_mk] at hu
    have hdz := denom_ne_zero_of_ne_infty (hu ▸ OnePoint.coe_ne_infty _)
    rw [moebiusAtInfinity_coe_of_ne hdz, OnePoint.coe_eq_coe] at hu
    have hΦ : Φ (moebiusMap hzj.matrix w) = xj.map (S.glue j p) := by
      simp [Φ, gluedMap, ← hu]
    have hs : S.planeSphere j c (x (S.piece (S.τ j))) (z (S.piece j)) (w : OnePoint ℂ) =
        moebiusAtInfinity g (Φ (moebiusMap hzj.matrix w) : OnePoint ℂ) := by
      rw [planeSphere, Equiv.trans_apply, hwp, glueSphere_symm_apply, hΦ,
        ← onePointCongr_coe xj.map, sphereMoebius_eq_out]
      simp only [g]
      rw [moebiusAtInfinity_mul]
      congr 1
      obtain ⟨r, hr⟩ := (sphereMoebius (S.chart (S.τ j))).surjective
        ((S.glue j p : ℂ) : OnePoint ℂ)
      rw [← hr, hxj.matrix_spec, sphereMoebius_mk, Equiv.Perm.coe_inv, Equiv.symm_apply_apply,
        moebiusAtInfinity_inv_apply]
    have hne := planeSphere_ne_infty j hS hc hw
    rw [hs] at hne
    have hdg := denom_ne_zero_of_ne_infty hne
    refine ⟨hdz, hu ▸ mem_image_of_mem _ hp, hdg, OnePoint.coe_injective ?_⟩
    rw [coe_planeFront j hS hc hw, hs, moebiusAtInfinity_coe_of_ne hdg]
  refine DifferentiableOn.congr (f := fun w => moebiusMap g (Φ (moebiusMap hzj.matrix w))) ?_
    fun w hw => (key w hw).2.2.2
  intro w hw
  obtain ⟨h1, h2, h3, -⟩ := key w hw
  have hd : DifferentiableAt ℂ (fun v => Φ (moebiusMap hzj.matrix v)) w :=
    DifferentiableAt.comp (g := Φ) w ((hz j xj zj hxj hzj).differentiableAt
      ((zj.map.isOpenMap _ (hS.isOpen j)).mem_nhds h2))
      (hasDerivAt_moebiusMap h1).differentiableAt
  exact (DifferentiableAt.comp (g := moebiusMap g) w
    (hasDerivAt_moebiusMap h3).differentiableAt hd).differentiableWithinAt

include hz in
/-- The domain of the picture is open. -/
theorem IsGlued.isOpen_planeDisc :
    IsOpen (S.planeDisc j c (x (S.piece (S.τ j))) (z (S.piece j))) :=
  Port.isOpen_image_of_continuousOn_injOn (isOpen_discImage hS)
    (hz.differentiableOn_planeFront hS j hc).continuousOn (injOn_planeFront j hS hc)

include hz in
/-- The inverse is holomorphic. -/
theorem IsGlued.differentiableOn_planeBack :
    DifferentiableOn ℂ (S.planeBack j c (x (S.piece (S.τ j))) (z (S.piece j)))
      (S.planeDisc j c (x (S.piece (S.τ j))) (z (S.piece j))) :=
  differentiableOn_leftInverse (isOpen_discImage hS) (hz.differentiableOn_planeFront hS j hc)
    (injOn_planeFront j hS hc) fun _ hw => planeBack_planeFront j hS hc hw

/-- **On the partner's side the map is `c`.** -/
theorem planeFront_backMap {u : ℂ}
    (hu : u ∈ (x (S.piece (S.τ j))).domain \
      S.discImage (S.τ j) (x (S.piece (S.τ j)))) :
    sphereMoebius c (u : OnePoint ℂ) = ((planeMap c u : ℂ) : OnePoint ℂ) ∧
      S.backMap j (x (S.piece (S.τ j))) (z (S.piece j)) u ∈ S.discImage j (z (S.piece j)) ∧
      S.planeFront j c (x (S.piece (S.τ j))) (z (S.piece j))
        (S.backMap j (x (S.piece (S.τ j))) (z (S.piece j)) u) = planeMap c u ∧
      planeMap c u ∈ S.planeDisc j c (x (S.piece (S.τ j))) (z (S.piece j)) := by
  obtain ⟨hcoe, hmem⟩ := glueSphere_mem (z := z (S.piece j)) hS j hu
  have h := coe_planeFront (x := x (S.piece (S.τ j))) j hS hc hmem
  rw [planeSphere, Equiv.trans_apply, hcoe, Equiv.symm_apply_apply] at h
  have hp := coe_planeMap c (z := u) (h ▸ OnePoint.coe_ne_infty _)
  have he := OnePoint.coe_injective (h.trans hp.symm)
  exact ⟨hp.symm, hmem, he, he ▸ mem_image_of_mem _ hmem⟩

/-- The elements of the group are those of the stabiliser of the disc, seen in the picture. -/
theorem exists_of_mem_planeGroup {a : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ}
    (ha : a ∈ S.planeGroup j c (x (S.piece (S.τ j)))) :
    ∃ e ∈ S.discGroup j (z (S.piece j)), ∀ w ∈ S.discImage j (z (S.piece j)),
      planeMap (e : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) w ∈
          S.discImage j (z (S.piece j)) ∧
        sphereMoebius a
            ((S.planeFront j c (x (S.piece (S.τ j))) (z (S.piece j)) w : ℂ) : OnePoint ℂ) =
          ((S.planeFront j c (x (S.piece (S.τ j))) (z (S.piece j))
            (planeMap (e : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) w) : ℂ) :
              OnePoint ℂ) := by
  obtain ⟨_, ⟨b, hb, rfl⟩, rfl⟩ := ha
  obtain ⟨e, he, hbe⟩ := exists_glueSphere_comm (z := z (S.piece j)) hS j hb
  refine ⟨e, he, fun w hw => ?_⟩
  have hwd := discImage_subset hS rfl hw
  have hew := (mem_discImage_iff hS he hwd).2 hw
  refine ⟨hew, ?_⟩
  rw [coe_planeFront j hS hc hw, coe_planeFront j hS hc hew, planeSphere, Equiv.trans_apply,
    Equiv.trans_apply, coe_planeMap_deformedGroup e hwd]
  set u := (S.glueSphere j (x (S.piece (S.τ j))) (z (S.piece j))).symm (w : OnePoint ℂ)
  have hu : (S.glueSphere j (x (S.piece (S.τ j))) (z (S.piece j))).symm
      (sphereMoebius (e : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) (w : OnePoint ℂ)) =
        sphereMoebius (b : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) u := by
    rw [Equiv.symm_apply_eq, hbe, Equiv.apply_symm_apply]
  rw [hu]
  simp [MulAut.conj_apply, Equiv.Perm.mul_apply]

/-- Each element of the stabiliser of the disc is seen in the picture. -/
theorem exists_mem_planeGroup {e : (z (S.piece j)).deformedGroup}
    (he : e ∈ S.discGroup j (z (S.piece j))) :
    ∃ a ∈ S.planeGroup j c (x (S.piece (S.τ j))), ∀ w ∈ S.discImage j (z (S.piece j)),
      sphereMoebius a
          ((S.planeFront j c (x (S.piece (S.τ j))) (z (S.piece j)) w : ℂ) : OnePoint ℂ) =
        ((S.planeFront j c (x (S.piece (S.τ j))) (z (S.piece j))
          (planeMap (e : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) w) : ℂ) :
            OnePoint ℂ) := by
  obtain ⟨b, hb, hbe⟩ := exists_glueSphere_comm_symm (x := x (S.piece (S.τ j))) hS j he
  refine ⟨_, ⟨_, ⟨b, hb, rfl⟩, rfl⟩, fun w hw => ?_⟩
  have hwd := discImage_subset hS rfl hw
  have hew := (mem_discImage_iff hS he hwd).2 hw
  rw [coe_planeFront j hS hc hw, coe_planeFront j hS hc hew, planeSphere, Equiv.trans_apply,
    Equiv.trans_apply, coe_planeMap_deformedGroup e hwd]
  set u := (S.glueSphere j (x (S.piece (S.τ j))) (z (S.piece j))).symm (w : OnePoint ℂ)
  have hu : (S.glueSphere j (x (S.piece (S.τ j))) (z (S.piece j))).symm
      (sphereMoebius (e : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) (w : OnePoint ℂ)) =
        sphereMoebius (b : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) u := by
    rw [Equiv.symm_apply_eq, hbe, Equiv.apply_symm_apply]
  rw [hu]
  simp [MulAut.conj_apply, Equiv.Perm.mul_apply]

/-- **The group preserves the domain.** -/
theorem planeGroup_mapsTo {a : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ}
    (ha : a ∈ S.planeGroup j c (x (S.piece (S.τ j)))) :
    ∀ v ∈ S.planeDisc j c (x (S.piece (S.τ j))) (z (S.piece j)),
      ∃ v' ∈ S.planeDisc j c (x (S.piece (S.τ j))) (z (S.piece j)),
        sphereMoebius a (v : OnePoint ℂ) = (v' : OnePoint ℂ) := by
  rintro _ ⟨w, hw, rfl⟩
  obtain ⟨e, -, h⟩ := exists_of_mem_planeGroup (z := z) hS j hc ha
  exact ⟨_, mem_image_of_mem _ (h w hw).1, (h w hw).2⟩

/-- A matrix of an element of the group acts on the domain as the element. -/
theorem moebiusMap_of_mem_planeGroup {g : SL(2, ℂ)}
    (hg : (g : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) ∈
      S.planeGroup j c (x (S.piece (S.τ j)))) {v : ℂ}
    (hv : v ∈ S.planeDisc j c (x (S.piece (S.τ j))) (z (S.piece j))) :
    g 1 0 * v + g 1 1 ≠ 0 ∧
      moebiusMap g v = planeMap (g : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) v ∧
      moebiusMap g v ∈ S.planeDisc j c (x (S.piece (S.τ j))) (z (S.piece j)) := by
  obtain ⟨v', hv', h⟩ := planeGroup_mapsTo hS j hc hg v hv
  have hpl := coe_planeMap _ (h ▸ OnePoint.coe_ne_infty v')
  rw [h] at hpl
  rw [sphereMoebius_mk] at h
  have hd := denom_ne_zero_of_ne_infty (h ▸ OnePoint.coe_ne_infty v')
  rw [moebiusAtInfinity_coe_of_ne hd] at h
  have he := OnePoint.coe_injective h
  exact ⟨hd, he.trans (OnePoint.coe_injective hpl).symm, he ▸ hv'⟩

omit hS hc in
/-- The group is countable. -/
theorem countable_planeGroup [Countable (S.frame (S.piece (S.τ j))).group] :
    Countable (S.planeGroup j c (x (S.piece (S.τ j)))) := by
  have := (x (S.piece (S.τ j))).countable_deformedGroup
  refine Surjective.countable
    (f := fun b : S.discGroup (S.τ j) (x (S.piece (S.τ j))) =>
      (⟨_, ⟨_, ⟨b.1, b.2, rfl⟩, rfl⟩⟩ : S.planeGroup j c (x (S.piece (S.τ j))))) ?_
  rintro ⟨_, ⟨_, ⟨b, hb, rfl⟩, rfl⟩⟩
  exact ⟨⟨b, hb⟩, rfl⟩

include hz in
/-- **The tiling of the domain.** -/
theorem IsGlued.isTiling_planeDisc [Countable (S.frame (S.piece j)).group] {F : Set ℂ}
    (hF : IsTiling (fun b : S.discGroup j (z (S.piece j)) =>
      planeMap ((b : (z (S.piece j)).deformedGroup) :
        Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ)) (S.discImage j (z (S.piece j))) F) :
    IsTiling (fun a : S.planeGroup j c (x (S.piece (S.τ j))) => planeMap a)
      (S.planeDisc j c (x (S.piece (S.τ j))) (z (S.piece j)))
      (S.planeFront j c (x (S.piece (S.τ j))) (z (S.piece j)) '' F) := by
  have := (z (S.piece j)).countable_deformedGroup
  have hV := hz.isOpen_planeDisc hS j hc
  have hact : ∀ {a}, a ∈ S.planeGroup j c (x (S.piece (S.τ j))) →
      ∀ v ∈ S.planeDisc j c (x (S.piece (S.τ j))) (z (S.piece j)),
        planeMap a v ∈ S.planeDisc j c (x (S.piece (S.τ j))) (z (S.piece j)) ∧
          ((planeMap a v : ℂ) : OnePoint ℂ) = sphereMoebius a (v : OnePoint ℂ) := by
    intro a ha v hv
    obtain ⟨v', hv', h⟩ := planeGroup_mapsTo hS j hc ha v hv
    have hpl := coe_planeMap a (h ▸ OnePoint.coe_ne_infty v')
    exact ⟨OnePoint.coe_injective (hpl.trans h) ▸ hv', hpl⟩
  refine isTiling_univalentImage hF (hz.differentiableOn_planeFront hS j hc)
    (injOn_planeFront j hS hc) (fun a v hv => ?_) (fun v hv => ?_) (fun a b v hv => ?_)
    (fun a => ?_) (fun e => ?_) fun a ha => ?_
  · refine (hasDerivAt_moebiusMap (denom_ne_zero_of_ne_infty ?_)).differentiableAt.differentiableWithinAt
    rw [← sphereMoebius_eq_out, ← (hact a.2 v hv).2]
    exact OnePoint.coe_ne_infty _
  · exact OnePoint.coe_injective ((hact (one_mem _) v hv).2.trans (by simp))
  · refine OnePoint.coe_injective ?_
    show ((planeMap (a * b : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) v : ℂ) :
      OnePoint ℂ) = _
    rw [(hact (mul_mem a.2 b.2) v hv).2, (hact a.2 _ (hact b.2 v hv).1).2, (hact b.2 v hv).2,
      map_mul, Equiv.Perm.mul_apply]
  · obtain ⟨e, he, h⟩ := exists_of_mem_planeGroup (z := z) hS j hc a.2
    exact ⟨⟨e, he⟩, fun w hw => OnePoint.coe_injective
      ((hact a.2 _ (mem_image_of_mem _ hw)).2.trans (h w hw).2)⟩
  · obtain ⟨a, ha, h⟩ := exists_mem_planeGroup (x := x) hS j hc e.2
    exact ⟨⟨a, ha⟩, fun w hw => OnePoint.coe_injective
      ((hact ha _ (mem_image_of_mem _ hw)).2.trans (h w hw))⟩
  · by_contra hne
    have hne' : (S.planeDisc j c (x (S.piece (S.τ j))) (z (S.piece j))).Nonempty :=
      (nonempty_discImage hS j _).image _
    refine (hV.measure_pos volume hne').ne' ((countable_fixed (a : _) fun h1 =>
      hne (Subtype.ext h1)).mono (fun v hv => ?_) |>.measure_zero _)
    show sphereMoebius _ _ = _
    rw [← (hact a.2 v hv).2, ha v hv]

include hz in
/-- **Differentials in the picture.**  An invariant differential read in the picture is invariant
under the group. -/
theorem IsGlued.pullback_planeBack {φ : ℂ → ℂ}
    (hφ : ∀ e : (z (S.piece j)).deformedGroup, ∀ w ∈ (z (S.piece j)).domain,
      pullback (planeMap (e : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ)) φ w = φ w)
    {a : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ}
    (ha : a ∈ S.planeGroup j c (x (S.piece (S.τ j)))) {v : ℂ}
    (hv : v ∈ S.planeDisc j c (x (S.piece (S.τ j))) (z (S.piece j))) :
    pullback (planeMap a) (pullback (S.planeBack j c (x (S.piece (S.τ j))) (z (S.piece j))) φ) v =
      pullback (S.planeBack j c (x (S.piece (S.τ j))) (z (S.piece j))) φ v := by
  obtain ⟨e, he, h⟩ := exists_of_mem_planeGroup (z := z) hS j hc ha
  have hcoe : ∀ w ∈ S.discImage j (z (S.piece j)), planeMap a
      (S.planeFront j c (x (S.piece (S.τ j))) (z (S.piece j)) w) =
      S.planeFront j c (x (S.piece (S.τ j))) (z (S.piece j))
        (planeMap (e : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) w) := fun w hw =>
    OnePoint.coe_injective <|
      (coe_planeMap a ((h w hw).2 ▸ OnePoint.coe_ne_infty _)).trans (h w hw).2
  refine pullback_univalentImage (isOpen_discImage hS) (hz.differentiableOn_planeFront hS j hc)
    (injOn_planeFront j hS hc) (fun w hw => planeBack_planeFront j hS hc hw) ?_ ?_
    (fun w hw => (h w hw).1) hcoe (fun w hw => hφ e w (discImage_subset hS rfl hw)) hv
  · rintro _ ⟨w, hw, rfl⟩
    refine (hasDerivAt_moebiusMap (denom_ne_zero_of_ne_infty ?_)).differentiableAt.differentiableWithinAt
    rw [← sphereMoebius_eq_out, (h w hw).2]
    exact OnePoint.coe_ne_infty _
  · intro w hw
    refine (hasDerivAt_moebiusMap (denom_ne_zero_of_ne_infty ?_)).differentiableAt.differentiableWithinAt
    rw [← sphereMoebius_eq_out]
    exact (z (S.piece j)).sphereMoebius_ne_infty e.2 (discImage_subset hS rfl hw)

include hz in
/-- A differential in the picture is holomorphic. -/
theorem IsGlued.differentiableOn_pullback_planeBack {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ (z (S.piece j)).domain) :
    DifferentiableOn ℂ (pullback (S.planeBack j c (x (S.piece (S.τ j))) (z (S.piece j))) φ)
      (S.planeDisc j c (x (S.piece (S.τ j))) (z (S.piece j))) :=
  (hφ.comp (hz.differentiableOn_planeBack hS j hc) fun _ hv =>
      discImage_subset hS rfl (mapsTo_planeBack j hS hc hv)).mul
    (((hz.differentiableOn_planeBack hS j hc).deriv (hz.isOpen_planeDisc hS j hc)).pow 2)

include hz in
/-- The mass in the picture is that on the image of the disc. -/
theorem IsGlued.setLIntegral_planeBack (φ : ℂ → ℂ) {E : Set ℂ} (hE : MeasurableSet E)
    (hEW : E ⊆ S.discImage j (z (S.piece j))) :
    ∫⁻ v in S.planeFront j c (x (S.piece (S.τ j))) (z (S.piece j)) '' E,
        ‖pullback (S.planeBack j c (x (S.piece (S.τ j))) (z (S.piece j))) φ v‖ₑ =
      ∫⁻ w in E, ‖φ w‖ₑ :=
  setLIntegral_univalentImage (isOpen_discImage hS) (hz.differentiableOn_planeFront hS j hc)
    (injOn_planeFront j hS hc) (fun _ hw => planeBack_planeFront j hS hc hw) φ hE hEW

include hz in
/-- **The chart.**  A half-plane chart of the image of the disc gives one of the domain, in which
each point and each subset keep their coordinates. -/
theorem IsGlued.planeChart {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h {u : ℂ | 0 < u.im})
    (hi : InjOn h {u : ℂ | 0 < u.im})
    (him : h '' {u : ℂ | 0 < u.im} = S.discImage j (z (S.piece j))) :
    DifferentiableOn ℂ (S.planeFront j c (x (S.piece (S.τ j))) (z (S.piece j)) ∘ h)
        {u : ℂ | 0 < u.im} ∧
      InjOn (S.planeFront j c (x (S.piece (S.τ j))) (z (S.piece j)) ∘ h) {u : ℂ | 0 < u.im} ∧
      (S.planeFront j c (x (S.piece (S.τ j))) (z (S.piece j)) ∘ h) '' {u : ℂ | 0 < u.im} =
        S.planeDisc j c (x (S.piece (S.τ j))) (z (S.piece j)) ∧
      ∀ E ⊆ S.discImage j (z (S.piece j)),
        (fun τ : ℍ => (S.planeFront j c (x (S.piece (S.τ j))) (z (S.piece j)) ∘ h) τ) ⁻¹'
            (S.planeFront j c (x (S.piece (S.τ j))) (z (S.piece j)) '' E) =
          (fun τ : ℍ => h τ) ⁻¹' E := by
  have hmaps : MapsTo h {u : ℂ | 0 < u.im} (S.discImage j (z (S.piece j))) := fun u hu =>
    him ▸ mem_image_of_mem h hu
  refine ⟨(hz.differentiableOn_planeFront hS j hc).comp hh hmaps,
    (injOn_planeFront j hS hc).comp hi hmaps, by rw [image_comp, him, planeDisc],
    fun E hE => ?_⟩
  ext τ
  exact (injOn_planeFront j hS hc).mem_image_iff hE (hmaps τ.im_pos)

end Kleinian.Gluing.Setup
