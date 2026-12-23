/-
Elements of gluing data seen in the deformed spheres of their setting.
-/
import Canon.Lemmas.Kleinian.Gluing.CylinderPeriod
import Canon.Lemmas.Kleinian.Gluing.GluedTransfer
import Canon.Lemmas.Kleinian.Gluing.SetupCurves

/-!
# The markings of the deformed spheres

A normalisation followed by a deformation identifies the sphere of a group of gluing data with a
deformed sphere of the setting.  Through this marking the elements of the group become those of the
deformed group, the translates of the discs become translates of the deformed discs, and the map
between glued deformations, read backwards, becomes the inverse of the gluing homeomorphism.  The
elements which lift to a torsion-free group of matrices form a part of the group with a faithful
representation by matrices.

## Main definitions

* `Kleinian.Gluing.IsSeenAs`: a transformation of the sphere acts as an isometry through a map.
* `Kleinian.Gluing.Setup.marking`: the identification of the spheres.
* `Kleinian.Gluing.Setup.deformedElement`: an element seen in the deformed sphere.
* `Kleinian.Gluing.Setup.liftPart`, `Kleinian.Gluing.Setup.IsLiftFamily.partLift`: the elements
  which lift, and their lifts.

## Main results

* `Kleinian.Gluing.Setup.IsNormalisation.glueSphere_marking`: the map between glued deformations.
* `Kleinian.Gluing.Setup.IsNormalisation.marking_translate`: the translates of the discs.
-/

noncomputable section

open Complex Filter Function Hyperbolic MeasureTheory Set Topology
open scoped MatrixGroups OnePoint UpperHalfPlane
open MeasurableRiemann Kleinian.Deformation Kleinian.Teichmueller Kleinian.Skinning

namespace Kleinian.Gluing

/-- `b` moves the points `ν u` as `g` moves the points `u`. -/
def IsSeenAs (ν : OnePoint ℂ → OnePoint ℂ)
    (g : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace)
    (b : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) : Prop :=
  ∀ u, ν (sphereMap g u) = sphereMoebius b (ν u)

namespace IsSeenAs

variable {ν : OnePoint ℂ → OnePoint ℂ}
  {g h : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace}
  {b c : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ}

/-- The unit is seen as the unit. -/
theorem one : IsSeenAs ν 1 1 := fun u => by simp [sphereMap_one]

/-- Products are seen as products. -/
theorem mul (hb : IsSeenAs ν g b) (hc : IsSeenAs ν h c) : IsSeenAs ν (g * h) (b * c) := fun u => by
  rw [sphereMap_mul, hb, hc, map_mul, Equiv.Perm.mul_apply]

/-- Inverses are seen as inverses. -/
theorem inv (hb : IsSeenAs ν g b) : IsSeenAs ν g⁻¹ b⁻¹ := fun u => by
  rw [map_inv, Equiv.Perm.eq_inv_iff_eq, ← hb, sphereMap_apply_inv]

/-- Powers are seen as powers. -/
theorem pow (hb : IsSeenAs ν g b) : ∀ n : ℕ, IsSeenAs ν (g ^ n) (b ^ n)
  | 0 => by simpa using IsSeenAs.one
  | n + 1 => by simpa [pow_succ] using (hb.pow n).mul hb

/-- The transformation is determined. -/
theorem unique (hν : Surjective ν) (hb : IsSeenAs ν g b) (hc : IsSeenAs ν g c) : b = c :=
  Deformation.sphereMoebius_injective <| Equiv.ext fun y => by
    obtain ⟨u, rfl⟩ := hν y
    rw [← hb, ← hc]

/-- The isometry is determined. -/
theorem eq (hν : Injective ν) (hg : IsSeenAs ν g b) (hh : IsSeenAs ν h b) : g = h :=
  Deformation.sphereMap_injective <| funext fun u => hν (by rw [hg, hh])

end IsSeenAs

/-- A conjugate matrix at a moved point. -/
theorem moebiusMap_conj_of_eq {c m : SL(2, ℂ)} {p q : ℂ} (hp : c 1 0 * p + c 1 1 ≠ 0)
    (hq : c 1 0 * q + c 1 1 ≠ 0)
    (h : sphereMoebius (m : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) (p : OnePoint ℂ) =
      (q : OnePoint ℂ)) :
    (c * m * c⁻¹) 1 0 * moebiusMap c p + (c * m * c⁻¹) 1 1 ≠ 0 ∧
      moebiusMap (c * m * c⁻¹) (moebiusMap c p) = moebiusMap c q := by
  rw [sphereMoebius_mk] at h
  have e : moebiusAtInfinity (c * m * c⁻¹) (moebiusMap c p : OnePoint ℂ) =
      (moebiusMap c q : OnePoint ℂ) := by
    rw [← moebiusAtInfinity_coe_of_ne hp, ← moebiusAtInfinity_coe_of_ne hq,
      moebiusAtInfinity_mul, moebiusAtInfinity_inv_apply, moebiusAtInfinity_mul, h]
  have hd := denom_ne_zero_of_ne_infty (e ▸ OnePoint.coe_ne_infty _)
  rw [moebiusAtInfinity_coe_of_ne hd] at e
  exact ⟨hd, OnePoint.coe_injective e⟩

namespace GluingData

variable {I J : Type*} {𝒢 : GluingData I J}

/-- The element to which the map of a disc carries another is carried back to it. -/
theorem IsValid.carries_symm (hv : 𝒢.IsValid) {j : J}
    {g h : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace}
    (hg : g ∈ setStabiliser (𝒢.U (𝒢.τ j))) (hc : 𝒢.Carries (𝒢.τ j) g h) :
    𝒢.Carries j h g := by
  intro u hu
  have hm : 𝒢.f j u ∈ 𝒢.U (𝒢.τ j) := hv.mapsTo j hu
  have hgm : sphereMap g (𝒢.f j u) ∈ 𝒢.U (𝒢.τ j) :=
    (mem_setStabiliser.1 hg).subset (mem_image_of_mem _ hm)
  have key := hc _ hm
  rw [hv.leftInv j u hu] at key
  rw [← key]
  have h2 := hv.leftInv (𝒢.τ j) _ hgm
  rwa [hv.τ_τ] at h2

end GluingData

namespace Setup

variable {I J : Type*} {S : Setup I J} {i : I}

/-- The normalisation of a group followed by a deformation. -/
def marking (n : I → SL(2, ℂ)) (x : Deformation (S.frame i)) : OnePoint ℂ ≃ₜ OnePoint ℂ :=
  (moebiusHomeomorph (n i)).trans x.map.onePointCongr

/-- Its values. -/
theorem marking_apply (n : I → SL(2, ℂ)) (x : Deformation (S.frame i)) (u : OnePoint ℂ) :
    marking n x u = x.map.onePointCongr (moebiusAtInfinity (n i) u) := rfl

open Classical in
/-- An element seen in the deformed sphere. -/
def deformedElement (n : I → SL(2, ℂ)) (x : Deformation (S.frame i))
    (g : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace) :
    Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ :=
  if h : ∃ b, IsSeenAs (marking n x) g b then h.choose else 1

variable {n : I → SL(2, ℂ)} {x : Deformation (S.frame i)}
  {g : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace}

/-- It is the transformation that is seen. -/
theorem deformedElement_eq {b : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ}
    (h : IsSeenAs (marking n x) g b) : deformedElement n x g = b := by
  rw [deformedElement, dif_pos ⟨b, h⟩]
  exact IsSeenAs.unique (marking n x).surjective (Exists.choose_spec _) h

/-- A transformation seen in the normalisation is seen deformed in the deformed sphere. -/
theorem isSeenAs_marking {a b : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ}
    (ha : IsSeenAs (moebiusAtInfinity (n i)) g a) (hab : Conjugates x.map a b) :
    IsSeenAs (marking n x) g b := fun u => by
  rw [marking_apply, marking_apply, ha, hab]

/-- The elements of `G` which lift to the matrices `K`. -/
def liftPart (n : I → SL(2, ℂ))
    (G : I → Subgroup (Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace))
    (K : I → Subgroup SL(2, ℂ)) (i : I) :
    Subgroup (Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace) where
  carrier := {g | g ∈ G i ∧ ∃ k : K i, IsSeenAs (moebiusAtInfinity (n i)) g
    ((k : SL(2, ℂ)) : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ)}
  one_mem' := ⟨one_mem _, 1, IsSeenAs.one⟩
  mul_mem' := by
    rintro a b ⟨ha, k, hk⟩ ⟨hb, l, hl⟩
    exact ⟨mul_mem ha hb, k * l, hk.mul hl⟩
  inv_mem' := by
    rintro a ⟨ha, k, hk⟩
    exact ⟨inv_mem ha, k⁻¹, hk.inv⟩

/-- They lie in the group. -/
theorem liftPart_le
    {G : I → Subgroup (Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace)}
    {K : I → Subgroup SL(2, ℂ)} : liftPart n G K i ≤ G i :=
  fun _ h => h.1

namespace IsLiftFamily

variable {G : I → Subgroup (Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace)}
  {K : I → Subgroup SL(2, ℂ)} (hK : S.IsLiftFamily K)

include hK in
/-- The lift of an element is determined. -/
theorem eq_of_isSeenAs {k l : K i}
    (hk : IsSeenAs (moebiusAtInfinity (n i)) g
      ((k : SL(2, ℂ)) : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ))
    (hl : IsSeenAs (moebiusAtInfinity (n i)) g
      ((l : SL(2, ℂ)) : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ)) : k = l :=
  hK.injective_coe i (IsSeenAs.unique (moebiusHomeomorph (n i)).surjective hk hl)

include hK in
/-- The lifts of the elements which lift. -/
def partLift (n : I → SL(2, ℂ))
    (G : I → Subgroup (Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace)) (i : I) :
    liftPart n G K i →* K i :=
  MonoidHom.mk' (fun g => g.2.2.choose) fun g h =>
    hK.eq_of_isSeenAs (g * h).2.2.choose_spec (g.2.2.choose_spec.mul h.2.2.choose_spec)

/-- An element is seen as its lift. -/
theorem isSeenAs_partLift (g : liftPart n G K i) :
    IsSeenAs (moebiusAtInfinity (n i)) g
      ((hK.partLift n G i g : SL(2, ℂ)) : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) :=
  g.2.2.choose_spec

/-- The lifts determine the elements. -/
theorem injective_partLift : Injective (hK.partLift n G i) := fun g h e =>
  Subtype.ext <| (hK.isSeenAs_partLift g).eq (moebiusHomeomorph (n i)).injective
    (e ▸ hK.isSeenAs_partLift h)

/-- An element is seen deformed as the deformed lift. -/
theorem isSeenAs_deformedLift (x : Deformation (S.frame i)) (g : liftPart n G K i) :
    IsSeenAs (marking n x) g ((hK.deformedLift i x (hK.partLift n G i g) : SL(2, ℂ)) :
      Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) :=
  isSeenAs_marking (hK.isSeenAs_partLift g) ((hK.deformedLift_spec i x).2.1 _)

end IsLiftFamily

namespace IsNormalisation

variable {𝒢 : GluingData I J} {Ψ : J → OnePoint ℂ ≃ₜ OnePoint ℂ}
  (hS : S.IsValid) (hN : S.IsNormalisation 𝒢 n Ψ) (hop : ∀ i, 𝒢.G i ≤ orientationPreserving)

include hN hop in
/-- Every element is seen as one of the group of the setting. -/
theorem exists_isSeenAs (hg : g ∈ 𝒢.G i) :
    ∃ a ∈ (S.frame i).group, IsSeenAs (moebiusAtInfinity (n i)) g a := by
  obtain ⟨A, rfl⟩ := hop i hg
  refine ⟨_, (hN.mem_group i A).2 hg, fun u => ?_⟩
  rw [sphereMap_moebius, sphereMoebius_mk, moebiusAtInfinity_mul, moebiusAtInfinity_inv_apply,
    moebiusAtInfinity_mul]

include hN in
/-- Every element of the group of the setting is seen. -/
theorem exists_isSeenAs' {a : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ}
    (ha : a ∈ (S.frame i).group) : ∃ g ∈ 𝒢.G i, IsSeenAs (moebiusAtInfinity (n i)) g a := by
  induction a using QuotientGroup.induction_on with | _ A => ?_
  refine ⟨moebius ((n i)⁻¹ * A * n i),
    (hN.mem_group i _).1 (by simpa [mul_assoc] using ha), fun u => ?_⟩
  rw [sphereMap_moebius, sphereMoebius_mk, moebiusAtInfinity_mul, moebiusAtInfinity_mul,
    ← moebiusAtInfinity_mul (n i) ((n i)⁻¹), mul_inv_cancel, moebiusAtInfinity_one]

include hN hop in
/-- Every element is seen in the deformed group. -/
theorem exists_isSeenAs_deformed (x : Deformation (S.frame i)) (hg : g ∈ 𝒢.G i) :
    ∃ b ∈ x.deformedGroup, IsSeenAs (marking n x) g b := by
  obtain ⟨a, ha, hga⟩ := hN.exists_isSeenAs hop hg
  obtain ⟨b, hb⟩ := x.exists_conjugates a ha
  exact ⟨b, ⟨a, ha, hb⟩, isSeenAs_marking hga hb⟩

include hN in
/-- Every element of the deformed group is seen. -/
theorem exists_isSeenAs_deformed' (x : Deformation (S.frame i))
    {b : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ} (hb : b ∈ x.deformedGroup) :
    ∃ g ∈ 𝒢.G i, IsSeenAs (marking n x) g b := by
  obtain ⟨a, ha, hab⟩ := hb
  obtain ⟨g, hg, hga⟩ := hN.exists_isSeenAs' ha
  exact ⟨g, hg, isSeenAs_marking hga hab⟩

include hN hop in
/-- The deformed element is seen and lies in the deformed group. -/
theorem deformedElement_mem (x : Deformation (S.frame i)) (hg : g ∈ 𝒢.G i) :
    deformedElement n x g ∈ x.deformedGroup ∧
      IsSeenAs (marking n x) g (deformedElement n x g) := by
  obtain ⟨b, hb, hgb⟩ := hN.exists_isSeenAs_deformed hop x hg
  rw [deformedElement_eq hgb]
  exact ⟨hb, hgb⟩

include hN in
/-- A deformed disc is the marked disc. -/
theorem mem_discImage_iff_marking {k : J} (hk : S.piece k = i) (x : Deformation (S.frame i))
    {v : ℂ} : v ∈ S.discImage k x ↔ ∃ u ∈ 𝒢.U k, marking n x u = v := by
  simp only [discImage, mem_preimage, hN.translate_one k, hk, image_image, mem_image,
    marking_apply]

include hS hN in
/-- An element seen in the deformed stabiliser of a disc preserves it. -/
theorem mem_setStabiliser_of_mem_discGroup {k : J} (hk : S.piece k = i)
    {b : x.deformedGroup} (hb : b ∈ S.discGroup k x)
    (hgb : IsSeenAs (marking n x) g (b : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ)) :
    g ∈ setStabiliser (𝒢.U k) := by
  have key : ∀ {g : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace} {b : x.deformedGroup},
      b ∈ S.discGroup k x →
      IsSeenAs (marking n x) g (b : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) →
      ∀ u ∈ 𝒢.U k, sphereMap g u ∈ 𝒢.U k := by
    rintro g b ⟨a, ha, hab⟩ hgb u hu
    have h1 : moebiusAtInfinity (n i) u ∈ S.translate k 1 := by
      rw [hN.translate_one k, hk]
      exact mem_image_of_mem _ hu
    have h2 := mem_translate_of_mem hS ha h1
    rw [hN.translate_one k, hk] at h2
    obtain ⟨v, hv, hve⟩ := h2
    suffices sphereMap g u = v by rwa [this]
    refine (marking n x).injective ?_
    rw [hgb, marking_apply, marking_apply, hve, hab]
  refine mem_setStabiliser.2 (Subset.antisymm ?_ fun u hu =>
    ⟨sphereMap g⁻¹ u, key (inv_mem hb) (by simpa using hgb.inv) u hu, sphereMap_apply_inv _ _⟩)
  rintro _ ⟨u, hu, rfl⟩
  exact key hb hgb u hu

/-- An element of a stabiliser is seen as its transformation. -/
theorem isSeenAs_stabHom {k : J} (hk : S.piece k = i) (y : 𝒢.stab k) :
    IsSeenAs (moebiusAtInfinity (n i)) (y : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace)
      (stabHom hS hN hop k y : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) := fun u => by
  rw [← hk, hN.piece_eq]
  exact (sphereMoebius_stabMatrix hop y u).symm

include hS hN hop in
/-- The deformed element of an element of a stabiliser is in the deformed stabiliser. -/
theorem exists_discGroup_isSeenAs {k : J} (hk : S.piece k = i) (x : Deformation (S.frame i))
    (y : 𝒢.stab k) :
    ∃ b ∈ S.discGroup k x, IsSeenAs (marking n x) y
        (b : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) ∧
      Conjugates x.map (stabHom hS hN hop k y : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ)
        (b : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) := by
  subst hk
  obtain ⟨b, hb⟩ := x.exists_conjugates _ (discStab_le hS k (stabHom hS hN hop k y).2)
  exact ⟨⟨b, _, discStab_le hS k (stabHom hS hN hop k y).2, hb⟩,
    ⟨_, (stabHom hS hN hop k y).2, hb⟩, isSeenAs_marking (isSeenAs_stabHom hS hN hop rfl y) hb, hb⟩

include hS hN hop in
/-- **The translates of the discs.**  A translate of a disc other than a second disc lies in the
deformed domain outside the second deformed disc. -/
theorem marking_translate (hv : 𝒢.IsValid) {k l : J} (hk : S.piece k = i) (hl : S.piece l = i)
    (x : Deformation (S.frame i)) (hg : g ∈ 𝒢.G i) (hne : sphereMap g '' 𝒢.U k ≠ 𝒢.U l)
    {u : OnePoint ℂ} (hu : u ∈ 𝒢.U k) {v : ℂ} (hv' : marking n x u = v) :
    planeMap (deformedElement n x g) v ∈ x.domain \ S.discImage l x ∧
      marking n x (sphereMap g u) = (planeMap (deformedElement n x g) v : ℂ) := by
  obtain ⟨hb, hgb⟩ := hN.deformedElement_mem hop x hg
  have hdom : v ∈ x.domain :=
    discImage_subset hS hk ((hN.mem_discImage_iff_marking hk x).2 ⟨u, hu, hv'⟩)
  have hpoint : marking n x (sphereMap g u) = (planeMap (deformedElement n x g) v : ℂ) := by
    rw [coe_planeMap_deformedGroup ⟨_, hb⟩ hdom, hgb, hv']
  refine ⟨⟨mem_domain_planeMap ⟨_, hb⟩ hdom, fun h => ?_⟩, hpoint⟩
  obtain ⟨u', hu', he⟩ := (hN.mem_discImage_iff_marking hl x).1 h
  have hdis := (hv.image_eq_or_disjoint (f := g) (g := 1) (by rw [← hN.piece_eq, hk])
    (by rw [← hN.piece_eq, hl]) hg (one_mem _)).resolve_left
      (by rwa [show sphereMap 1 = id from funext sphereMap_one, image_id])
  refine disjoint_left.1 hdis (mem_image_of_mem _ hu) ⟨u', hu', ?_⟩
  rw [sphereMap_one]
  exact (marking n x).injective (he.trans hpoint.symm)

include hN in
/-- **The map between glued deformations** is the gluing homeomorphism read backwards. -/
theorem glueSphere_marking (j : J) (x : Deformation (S.frame (S.piece (S.τ j))))
    (z : Deformation (S.frame (S.piece j))) (u : OnePoint ℂ) :
    S.glueSphere j x z (marking n x u) = marking n z ((Ψ j).symm u) := by
  have h := hN.glue_eq j ((Ψ j).symm u)
  rw [Homeomorph.apply_symm_apply, ← hN.τ_eq, ← hN.piece_eq, ← hN.piece_eq] at h
  rw [glueSphere_apply, marking_apply, marking_apply, Homeomorph.symm_apply_apply, ← h,
    Homeomorph.symm_apply_apply, Equiv.Perm.coe_inv, Equiv.symm_apply_apply]

end IsNormalisation

end Setup

end Kleinian.Gluing
