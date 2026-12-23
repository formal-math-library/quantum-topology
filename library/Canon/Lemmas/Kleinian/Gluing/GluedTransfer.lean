/-
The transfer of differentials between glued deformations.
-/
import Canon.Lemmas.Kleinian.Gluing.DiscImage
import Canon.Lemmas.Kleinian.Gluing.GluedCoefficient
import Canon.Lemmas.Kleinian.Gluing.GluedConjugates

/-!
# The transfer between glued deformations

If `z` is glued from `x`, the gluing map of a disc `j`, read backwards between the deformed
domains, carries the part of the domain of the partner's group outside the partner's image
holomorphically into the image of the disc, onto a part of full measure, and intertwines the
deformed stabilisers.  So differentials on the image of the disc are carried to the domain of the
partner.

## Main definitions

* `Kleinian.Gluing.Setup.glueSphere`: the gluing map read backwards, on the sphere.
* `Kleinian.Gluing.Setup.IsGlued.discTransfer`: the transfer.

## Main results

* `Kleinian.Gluing.Setup.IsGlued.eqOn_backMap`: the map in normalised coordinates.
-/

noncomputable section

open Complex Filter Function Hyperbolic MeasureTheory Set Topology
open scoped MatrixGroups OnePoint
open StableMappingClass.Moduli MeasurableRiemann Kleinian.Deformation Kleinian.Teichmueller
  Kleinian.Skinning

namespace Kleinian.Gluing.Setup

variable {I J : Type*} {S : Setup I J} {A B : Frame}

/-- The gluing map of the disc `j` read backwards, from the deformed sphere of the partner to
that of the disc. -/
def glueSphere (S : Setup I J) (j : J) (x : Deformation A) (z : Deformation B) :
    OnePoint ℂ ≃ OnePoint ℂ :=
  x.map.onePointCongr.symm.toEquiv.trans <| (sphereMoebius (S.chart (S.τ j))).trans <|
    (S.glue j).onePointCongr.symm.toEquiv.trans <| (sphereMoebius (S.chart j))⁻¹.trans
      z.map.onePointCongr.toEquiv

/-- The map of the plane that it gives. -/
def backMap (S : Setup I J) (j : J) (x : Deformation A) (z : Deformation B) (w : ℂ) : ℂ :=
  (S.glueSphere j x z (w : OnePoint ℂ)).elim 0 id

/-- The value of the backward map. -/
theorem glueSphere_apply (S : Setup I J) (j : J) (x : Deformation A) (z : Deformation B)
    (u : OnePoint ℂ) : S.glueSphere j x z u = z.map.onePointCongr ((sphereMoebius (S.chart j))⁻¹
      ((S.glue j).onePointCongr.symm (sphereMoebius (S.chart (S.τ j))
        (x.map.onePointCongr.symm u)))) :=
  rfl

/-- It intertwines the deformed stabilisers. -/
theorem exists_glueSphere_comm (hS : S.IsValid) (j : J)
    {x : Deformation A} {z : Deformation (S.frame (S.piece j))} {b : x.deformedGroup}
    (hb : b ∈ S.discGroup (S.τ j) x) :
    ∃ c ∈ S.discGroup j z, ∀ u, S.glueSphere j x z
      (sphereMoebius (b : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) u) =
        sphereMoebius (c : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ)
          (S.glueSphere j x z u) := by
  obtain ⟨a, ha, hab⟩ := hb
  obtain ⟨e, he, -, hea⟩ := hS.exists_glued_conjugates j ha
  have hg : (S.chart j)⁻¹ * e * S.chart j ∈ (S.frame (S.piece j)).group :=
    ((hS.carries j).mem_group _).1 (by simpa [mul_assoc] using hS.glued_le j he)
  obtain ⟨c, hc⟩ := z.exists_conjugates _ hg
  refine ⟨⟨c, _, hg, hc⟩, ⟨_, by simpa [mul_assoc] using he, hc⟩, fun u => ?_⟩
  obtain ⟨v, rfl⟩ := x.map.onePointCongr.surjective u
  rw [← hab, glueSphere_apply, glueSphere_apply, Homeomorph.symm_apply_apply,
    Homeomorph.symm_apply_apply, ← hc]
  congr 1
  rw [map_mul, map_mul, map_inv, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.Perm.coe_inv,
    Equiv.apply_symm_apply]
  congr 1
  refine (S.glue j).onePointCongr.injective ?_
  rw [hea, Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply, ← Equiv.Perm.mul_apply,
    ← Equiv.Perm.mul_apply, ← map_mul, ← map_mul, inv_mul_cancel_right]

/-- Each element of the stabiliser of the disc is one that is intertwined. -/
theorem exists_glueSphere_comm_symm (hS : S.IsValid) (j : J)
    {x : Deformation (S.frame (S.piece (S.τ j)))} {z : Deformation B} {c : z.deformedGroup}
    (hc : c ∈ S.discGroup j z) :
    ∃ b ∈ S.discGroup (S.τ j) x, ∀ u, S.glueSphere j x z
      (sphereMoebius (b : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) u) =
        sphereMoebius (c : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ)
          (S.glueSphere j x z u) := by
  obtain ⟨g, he, hgc⟩ := hc
  have he' : S.chart j * g * (S.chart j)⁻¹ ∈ (S.glued (S.τ (S.τ j))).group := by rwa [hS.τ_τ]
  obtain ⟨a, ha, hea, -⟩ := hS.exists_glued_conjugates (S.τ j) he'
  rw [hS.τ_τ] at hea
  have hg : (S.chart (S.τ j))⁻¹ * a * S.chart (S.τ j) ∈ (S.frame (S.piece (S.τ j))).group :=
    ((hS.carries (S.τ j)).mem_group _).1 (by simpa [mul_assoc] using hS.glued_le (S.τ j) ha)
  obtain ⟨b, hb⟩ := x.exists_conjugates _ hg
  refine ⟨⟨b, _, hg, hb⟩, ⟨_, by simpa [mul_assoc] using ha, hb⟩, fun u => ?_⟩
  obtain ⟨v, rfl⟩ := x.map.onePointCongr.surjective u
  rw [← hb, glueSphere_apply, glueSphere_apply, Homeomorph.symm_apply_apply,
    Homeomorph.symm_apply_apply, ← hgc]
  congr 1
  simp only [map_mul, map_inv, Equiv.Perm.mul_apply, Equiv.Perm.coe_inv, Equiv.apply_symm_apply]
  apply (sphereMoebius (S.chart j)).injective
  refine (S.glue j).onePointCongr.injective ?_
  rw [Equiv.apply_symm_apply, Homeomorph.apply_symm_apply,
    ← Equiv.Perm.mul_apply (sphereMoebius (S.chart j)) (sphereMoebius g), ← map_mul,
    show S.chart j * g = S.chart j * g * (S.chart j)⁻¹ * S.chart j by group,
    map_mul sphereMoebius (S.chart j * g * (S.chart j)⁻¹), Equiv.Perm.mul_apply, hea,
    Equiv.apply_symm_apply, Homeomorph.apply_symm_apply]

/-- A part of the domain outside the image of the partner goes into the image of the disc. -/
theorem glueSphere_mem (hS : S.IsValid) (j : J) {x : Deformation (S.frame (S.piece (S.τ j)))}
    {z : Deformation (S.frame (S.piece j))} {w : ℂ}
    (hw : w ∈ x.domain \ S.discImage (S.τ j) x) :
    ((S.backMap j x z w : ℂ) : OnePoint ℂ) = S.glueSphere j x z w ∧
      S.backMap j x z w ∈ S.discImage j z := by
  set u := x.map.onePointCongr.symm (w : OnePoint ℂ)
  have hu : x.map.onePointCongr u = w := x.map.onePointCongr.apply_symm_apply _
  have hnb : sphereMoebius (S.chart (S.τ j)) u ∉ (S.side (S.τ j)).boundary := fun h =>
    hw.1 (hu ▸ mem_image_of_mem _ (((hS.carries (S.τ j)).mem_boundary u).1 h))
  obtain ⟨a, ha⟩ : ∃ a : ℂ, sphereMoebius (S.chart (S.τ j)) u = a := by
    induction h : sphereMoebius (S.chart (S.τ j)) u using OnePoint.rec with
    | infty => exact absurd (h ▸ (S.side (S.τ j)).infty_mem) hnb
    | coe a => exact ⟨a, rfl⟩
  have haD : a ∈ (closure (S.disc (S.τ j)))ᶜ := fun hc => by
    by_cases had : a ∈ S.disc (S.τ j)
    · exact hw.2 ⟨u, by simp only [translate, mem_preimage, mul_one]; exact ⟨a, had, ha.symm⟩, hu⟩
    · exact hnb (ha ▸ hS.frontier_subset_side _ a ⟨hc, by rwa [(hS.isOpen _).interior_eq]⟩)
  rw [← hS.image_disc] at haD
  obtain ⟨p, hp, rfl⟩ := haD
  set v := (sphereMoebius (S.chart j))⁻¹ (p : OnePoint ℂ)
  have hv : v ∈ S.translate j 1 := by
    simp only [translate, mem_preimage, mul_one, v, Equiv.Perm.coe_inv, Equiv.apply_symm_apply]
    exact mem_image_of_mem _ hp
  have hval : S.glueSphere j x z (w : OnePoint ℂ) = z.map.onePointCongr v := by
    rw [glueSphere_apply, ha, ← onePointCongr_coe, Homeomorph.symm_apply_apply]
  obtain ⟨t, ht⟩ : ∃ t : ℂ, S.glueSphere j x z (w : OnePoint ℂ) = t := by
    rw [hval]
    induction h : v using OnePoint.rec with
    | infty =>
      rw [h] at hv
      exact absurd (S.frame _).infty_mem (notMem_boundary_of_mem_translate hS (one_mem _) hv)
    | coe t => exact ⟨_, onePointCongr_coe _ _⟩
  have hcoe : ((S.backMap j x z w : ℂ) : OnePoint ℂ) = S.glueSphere j x z w := by
    rw [backMap, ht]
    rfl
  refine ⟨hcoe, ?_⟩
  rw [discImage, mem_preimage, hcoe, hval]
  exact mem_image_of_mem _ hv

variable {x z : ∀ i, Deformation (S.frame i)}

/-- The backward map in normalised coordinates. -/
theorem eqOn_backMap (hS : S.IsValid) (j : J) {xj : Deformation (S.side (S.τ j))}
    {zj : Deformation (S.side j)}
    (hxj : Transported (S.chart (S.τ j)) (x (S.piece (S.τ j))) xj)
    (hzj : Transported (S.chart j) (z (S.piece j)) zj) :
    ∀ w ∈ (x (S.piece (S.τ j))).domain \ S.discImage (S.τ j) (x (S.piece (S.τ j))),
      hxj.matrix 1 0 * w + hxj.matrix 1 1 ≠ 0 ∧
      (S.gluedMap j xj zj).symm (moebiusMap hxj.matrix w) ∈ zj.map '' S.disc j ∧
      (∀ v ∈ zj.map '' S.disc j, hzj.matrix⁻¹ 1 0 * v + hzj.matrix⁻¹ 1 1 ≠ 0) ∧
      S.backMap j (x (S.piece (S.τ j))) (z (S.piece j)) w =
        moebiusMap hzj.matrix⁻¹ ((S.gluedMap j xj zj).symm (moebiusMap hxj.matrix w)) := by
  intro w hw
  have hden : ∀ v ∈ zj.map '' S.disc j, hzj.matrix⁻¹ 1 0 * v + hzj.matrix⁻¹ 1 1 ≠ 0 := by
    rintro _ ⟨p, hp, rfl⟩
    refine denom_ne_zero_of_ne_infty fun e => ?_
    set u := (sphereMoebius (S.chart j))⁻¹ (p : OnePoint ℂ)
    have hu : u ∈ S.translate j 1 := by
      simp only [translate, mem_preimage, mul_one, u, Equiv.Perm.coe_inv, Equiv.apply_symm_apply]
      exact mem_image_of_mem _ hp
    refine notMem_boundary_of_mem_translate hS (one_mem _) hu ?_
    suffices u = ∞ by rw [this]; exact (S.frame _).infty_mem
    refine (z (S.piece j)).map.onePointCongr.injective ?_
    have h := hzj.matrix_spec u
    simp only [u, Equiv.Perm.coe_inv, Equiv.apply_symm_apply, onePointCongr_coe] at h
    rw [h, sphereMoebius_mk, moebiusAtInfinity_inv_apply] at e
    exact e
  obtain ⟨hcoe, hmem⟩ := glueSphere_mem (z := z (S.piece j)) hS j hw
  set u := (x (S.piece (S.τ j))).map.onePointCongr.symm (w : OnePoint ℂ)
  have hu : (x (S.piece (S.τ j))).map.onePointCongr u = w := Homeomorph.apply_symm_apply _ _
  have hspec := hxj.matrix_spec u
  rw [hu, sphereMoebius_mk] at hspec
  -- the point of the disc
  obtain ⟨v, hv, hve⟩ := hmem
  obtain ⟨p, hp, hpe⟩ := hv
  simp only [mul_one] at hpe
  rw [hcoe, glueSphere_apply] at hve
  have hv' := (z (S.piece j)).map.onePointCongr.injective hve
  have hglue : sphereMoebius (S.chart (S.τ j)) u = ((S.glue j p : ℂ) : OnePoint ℂ) := by
    rw [← onePointCongr_coe, hpe, hv', Equiv.Perm.coe_inv, Equiv.apply_symm_apply,
      Homeomorph.apply_symm_apply]
  rw [hglue, onePointCongr_coe] at hspec
  have hdenx := denom_ne_zero_of_ne_infty (hspec ▸ OnePoint.coe_ne_infty _)
  rw [moebiusAtInfinity_coe_of_ne hdenx, OnePoint.coe_eq_coe] at hspec
  have hΦ : (S.gluedMap j xj zj).symm (moebiusMap hxj.matrix w) = zj.map p := by
    rw [Homeomorph.symm_apply_eq, ← hspec]
    simp [gluedMap]
  refine ⟨hdenx, hΦ ▸ mem_image_of_mem _ hp, hden, OnePoint.coe_injective ?_⟩
  rw [hcoe, glueSphere_apply, hΦ, ← hv', ← moebiusAtInfinity_coe_of_ne (hden _
    (mem_image_of_mem _ hp)), ← onePointCongr_coe zj.map, hpe, hzj.matrix_spec, sphereMoebius_mk,
    moebiusAtInfinity_inv_apply]

/-- The backward map is holomorphic. -/
theorem IsGlued.differentiableOn_backMap (hz : S.IsGlued x z) (hS : S.IsValid) (j : J) :
    DifferentiableOn ℂ (S.backMap j (x (S.piece (S.τ j))) (z (S.piece j)))
      ((x (S.piece (S.τ j))).domain \ S.discImage (S.τ j) (x (S.piece (S.τ j)))) := by
  obtain ⟨xj, hxj⟩ := exists_transported (hS.carries (S.τ j)) (x (S.piece (S.τ j)))
  obtain ⟨zj, hzj⟩ := exists_transported (hS.carries j) (z (S.piece j))
  have h := eqOn_backMap hS j hxj hzj
  have hsymm := differentiableOn_symm (S.gluedMap j xj zj) (zj.map.isOpenMap _ (hS.isOpen j))
    (hz j xj zj hxj hzj)
  refine DifferentiableOn.congr (f := fun w => moebiusMap hzj.matrix⁻¹
    ((S.gluedMap j xj zj).symm (moebiusMap hxj.matrix w))) ?_ fun w hw => (h w hw).2.2.2
  intro w hw
  have h1 := (hasDerivAt_moebiusMap (h w hw).1).differentiableAt
  have h2 : DifferentiableAt ℂ (fun v => (S.gluedMap j xj zj).symm (moebiusMap hxj.matrix v)) w :=
    DifferentiableAt.comp (g := (S.gluedMap j xj zj).symm) w (hsymm.differentiableAt
      (((S.gluedMap j xj zj).isOpenMap _ (zj.map.isOpenMap _ (hS.isOpen j))).mem_nhds
        ⟨_, (h w hw).2.1, Homeomorph.apply_symm_apply _ _⟩)) h1
  exact (DifferentiableAt.comp (g := moebiusMap hzj.matrix⁻¹) w
    (hasDerivAt_moebiusMap ((h w hw).2.2.1 _ (h w hw).2.1)).differentiableAt
    h2).differentiableWithinAt

/-- The image of the backward map has full measure in the image of the disc. -/
theorem IsGlued.volume_discImage_diff (hz : S.IsGlued x z) (hS : S.IsValid) (j : J) :
    volume (S.discImage j (z (S.piece j)) \ S.backMap j (x (S.piece (S.τ j))) (z (S.piece j)) ''
      ((x (S.piece (S.τ j))).domain \ S.discImage (S.τ j) (x (S.piece (S.τ j))))) = 0 := by
  obtain ⟨xj, hxj⟩ := exists_transported (hS.carries (S.τ j)) (x (S.piece (S.τ j)))
  obtain ⟨zj, hzj⟩ := exists_transported (hS.carries j) (z (S.piece j))
  set Φ := S.gluedMap j xj zj
  have hx := (x (S.piece (S.τ j))).ae_mem_domain (hS.null _)
  have hback := ae_comp_of_injOn (zj.map.isOpenMap _ (hS.isOpen j)) (hz j xj zj hxj hzj)
    Φ.injective.injOn ((ae_comp_moebiusMap hxj.matrix⁻¹ hx).and (ae_denom_ne_zero hxj.matrix⁻¹))
  refine measure_eq_zero_iff_ae_notMem.2 ?_
  filter_upwards [ae_comp_moebiusMap hzj.matrix hback, ae_denom_ne_zero hzj.matrix]
    with w hw hden
  rintro ⟨⟨v, ⟨p, hp, hpe⟩, hve⟩, hnot⟩
  simp only [mul_one] at hpe
  have hzw : moebiusMap hzj.matrix w = zj.map p := by
    refine OnePoint.coe_injective ?_
    rw [← moebiusAtInfinity_coe_of_ne hden, ← hve, ← sphereMoebius_mk, ← hzj.matrix_spec,
      ← hpe, onePointCongr_coe]
  obtain ⟨hdom, hdenq⟩ := hw (hzw ▸ mem_image_of_mem _ hp)
  set q := moebiusMap hxj.matrix⁻¹ (Φ (moebiusMap hzj.matrix w))
  have hq : (q : OnePoint ℂ) = (x (S.piece (S.τ j))).map.onePointCongr
      ((sphereMoebius (S.chart (S.τ j)))⁻¹ ((S.glue j p : ℂ) : OnePoint ℂ)) := by
    have hΦw : Φ (moebiusMap hzj.matrix w) = xj.map (S.glue j p) := by simp [Φ, gluedMap, hzw]
    rw [show q = moebiusMap hxj.matrix⁻¹ (Φ (moebiusMap hzj.matrix w)) from rfl,
      ← moebiusAtInfinity_coe_of_ne (show hxj.matrix⁻¹ 1 0 * Φ (moebiusMap hzj.matrix w) +
        hxj.matrix⁻¹ 1 1 ≠ 0 from hdenq), hΦw,
      ← onePointCongr_coe xj.map]
    obtain ⟨r, hr⟩ := (sphereMoebius (S.chart (S.τ j))).surjective
      ((S.glue j p : ℂ) : OnePoint ℂ)
    rw [← hr, hxj.matrix_spec, sphereMoebius_mk, Equiv.Perm.coe_inv, Equiv.symm_apply_apply,
      moebiusAtInfinity_inv_apply]
  have hqW : q ∈ (x (S.piece (S.τ j))).domain \ S.discImage (S.τ j) (x (S.piece (S.τ j))) := by
    refine ⟨hdom, fun h => ?_⟩
    rw [discImage, mem_preimage, hq,
      (x (S.piece (S.τ j))).map.onePointCongr.injective.mem_set_image] at h
    obtain ⟨r, hr, hre⟩ := h
    simp only [mul_one, Equiv.Perm.coe_inv, Equiv.apply_symm_apply, OnePoint.coe_eq_coe] at hre
    have := hS.image_disc j ▸ mem_image_of_mem (S.glue j) hp
    exact this (subset_closure (hre ▸ hr))
  refine hnot ⟨q, hqW, OnePoint.coe_injective ?_⟩
  rw [(glueSphere_mem hS j hqW).1, glueSphere_apply, hq, Homeomorph.symm_apply_apply]
  simp only [Equiv.Perm.coe_inv, Equiv.apply_symm_apply]
  rw [← onePointCongr_coe (S.glue j), Homeomorph.symm_apply_apply, ← hve, hpe,
    Equiv.symm_apply_apply]

/-- The deformed stabiliser preserves the domain. -/
theorem mem_domain_planeMap {y : Deformation A} (b : y.deformedGroup) {w : ℂ}
    (hw : w ∈ y.domain) :
    planeMap (b : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) w ∈ y.domain := by
  obtain ⟨a, ha, g, hab, he⟩ := y.exists_conjugates_planeMap b
  rw [he hw]
  exact (Deformation.moebiusMap_mem_domain ha hab hw).2

variable [Countable J]

/-- **The transfer of a disc.**  The part of the domain of the partner outside the partner's
image is carried into the image of the disc. -/
def IsGlued.discTransfer (hz : S.IsGlued x z) (hS : S.IsValid) {j : J} {k : I}
    (hj : S.piece (S.τ j) = k) :
    DiscTransfer (fun b : (z (S.piece j)).deformedGroup => planeMap b) (z (S.piece j)).domain
      (fun b : (x k).deformedGroup => planeMap b) (x k).domain where
  source := S.discImage j (z (S.piece j))
  target := (x k).domain \ S.discImage (S.τ j) (x k)
  map := S.backMap j (x k) (z (S.piece j))
  sourceGroup := S.discGroup j (z (S.piece j))
  targetGroup := S.discGroup (S.τ j) (x k)
  sourceReps := S.discReps j (z (S.piece j))
  targetReps := S.discReps (S.τ j) (x k)
  isComplement_source := isComplement_discReps _ _ _
  isComplement_target := isComplement_discReps _ _ _
  isOpen_source := isOpen_discImage hS
  source_subset := discImage_subset hS rfl
  mapsTo_source b hb w hw := (mem_discImage_iff hS hb (discImage_subset hS rfl hw)).2 hw
  isOpen_target := isOpen_domain_diff_discImage hS hj
  target_subset := sdiff_subset
  isOpen_diff := by
    rw [sdiff_sdiff_right_self]
    exact (inter_eq_right.2 (discImage_subset hS hj)).symm ▸ isOpen_discImage hS
  mapsTo_target b hb w hw :=
    ⟨mem_domain_planeMap b hw.1, fun h => hw.2 ((mem_discImage_iff hS hb hw.1).1 h)⟩
  differentiableOn_map := by subst hj; exact hz.differentiableOn_backMap hS j
  injOn_map := by
    subst hj
    exact fun w hw w' hw' e => OnePoint.coe_injective ((S.glueSphere j _ _).injective
      ((glueSphere_mem hS j hw).1.symm.trans ((congrArg _ e).trans (glueSphere_mem hS j hw').1)))
  mapsTo_map := by subst hj; exact fun _ hw => (glueSphere_mem hS j hw).2
  conull := by subst hj; exact hz.volume_discImage_diff hS j
  equivariant := by
    subst hj
    intro b hb
    obtain ⟨c, hc, h⟩ := exists_glueSphere_comm (z := z (S.piece j)) hS j hb
    refine ⟨c, hc, fun w hw => OnePoint.coe_injective ?_⟩
    rw [(glueSphere_mem hS j ⟨mem_domain_planeMap b hw.1,
        fun h' => hw.2 ((mem_discImage_iff hS hb hw.1).1 h')⟩).1,
      coe_planeMap_deformedGroup b hw.1, h, ← (glueSphere_mem hS j hw).1,
      coe_planeMap_deformedGroup c (discImage_subset hS rfl (glueSphere_mem hS j hw).2)]
  surjective := by
    subst hj
    intro c hc
    obtain ⟨b, hb, h⟩ := exists_glueSphere_comm_symm (x := x (S.piece (S.τ j))) hS j hc
    refine ⟨b, hb, fun w hw => OnePoint.coe_injective ?_⟩
    rw [(glueSphere_mem hS j ⟨mem_domain_planeMap b hw.1,
        fun h' => hw.2 ((mem_discImage_iff hS hb hw.1).1 h')⟩).1,
      coe_planeMap_deformedGroup b hw.1, h, ← (glueSphere_mem hS j hw).1,
      coe_planeMap_deformedGroup c (discImage_subset hS rfl (glueSphere_mem hS j hw).2)]

end Kleinian.Gluing.Setup
