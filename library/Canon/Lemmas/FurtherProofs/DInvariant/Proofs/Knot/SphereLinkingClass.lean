import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Knot.GreatCircleLinking
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Knot.Longitude
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Knot.SphereFramingLinking

/-!
# The linking number in the 3-sphere as a homology class

Let `L` be a link in the 3-sphere, `i` and `j` two different components and `T` a tube of `L`
whose frame at the point of parameter `0` of the `i`-th component is positively oriented, for
instance a tube that preserves the standard orientation.  In the abelianised fundamental group
of the complement of the `i`-th component, the class of the `j`-th component is the class of
the meridian of the tube raised to the linking number of the two components:

* `FurtherProofs.DInvariant.FundamentalGroup.abelianization_mulEquivOfPath_eq`: in the abelianised
  fundamental group, the class of a loop carried to another base point does not depend on the path
  along which it is carried;
*
  `FurtherProofs.DInvariant.FundamentalGroup.abelianization_mulEquivOfPath_eq_zpow_iff_of_map_bijective`:
  relations between the classes of a carried loop and of a loop at the base point pass through maps
  that induce bijections of fundamental groups;
* `FurtherProofs.DInvariant.Knot.Tube.abelianization_component_eq_meridian_zpow`: the class of the
  `j`-th component is the class of the meridian to the power the linking number;
* `FurtherProofs.DInvariant.Knot.Tube.monoidHom_component_eq_sphereLinkingNumber`: every
  homomorphism to the integers that sends the meridian to `1` sends the `j`-th component to the
  linking number;
* `FurtherProofs.DInvariant.Knot.Link.sphereLinkingNumber_mapDiffeo`: hence the linking number is
  invariant under the orientation-preserving diffeomorphisms of the 3-sphere.

The file also has the form of `Knot.Tube.map_eq_one_of_map_meridian` for ambient manifolds that
are not simply connected:

The loops are arbitrary loops that run through prescribed points, carried to the base point of
the meridian along an arbitrary path of the complement.
-/

open scoped Manifold ContDiff unitInterval EuclideanSpace

open Metric

noncomputable section

namespace FurtherProofs.DInvariant.FundamentalGroup

open _root_.FundamentalGroup

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- In the abelianised fundamental group, the class of a loop carried to another base point does
not depend on the path along which it is carried. -/
theorem abelianization_mulEquivOfPath_eq {x y : X} (p q : Path x y) (f : FundamentalGroup X x) :
    Abelianization.of (fundamentalGroupMulEquivOfPath p f) =
      Abelianization.of (fundamentalGroupMulEquivOfPath q f) := by
  have h : q.Homotopic (p.trans (p.symm.trans q)) :=
    ⟨((Path.Homotopy.reflTrans q).symm.trans
      ((Path.Homotopy.reflTransSymm p).hcomp (Path.Homotopy.refl q))).trans
        (Path.Homotopy.transAssoc p p.symm q)⟩
  rw [fundamentalGroupMulEquivOfPath_congr h, fundamentalGroupMulEquivOfPath_trans,
    fundamentalGroupMulEquivOfPath_loop, MulAut.conj_apply, map_mul, map_mul, map_inv,
    mul_comm, inv_mul_cancel_left]

/-- A relation between the class of a loop carried to a base point and the class of a loop at
that base point, in the abelianised fundamental group, passes through a continuous map `f` that
induces a bijection of fundamental groups: if the loops `l'`, `μ'` are the images of the loops
`l`, `μ`, then the class of `l'`, carried along any path to the base point of `μ'`, is the
`k`-th power of the class of `μ'` if and only if the class of `l`, carried along any path to
the base point of `μ`, is the `k`-th power of the class of `μ`. -/
theorem abelianization_mulEquivOfPath_eq_zpow_iff_of_map_bijective (f : C(X, Y)) {x b : X}
    (hf : Function.Bijective (map f b)) (l : Path x x) (μ : Path b b) (δ : Path x b)
    {x' b' : Y} (l' : Path x' x') (μ' : Path b' b') (δ' : Path x' b')
    (hl : ∀ s, l' s = f (l s)) (hμ : ∀ s, μ' s = f (μ s)) (k : ℤ) :
    Abelianization.of (fundamentalGroupMulEquivOfPath δ'
        (fromPath (Path.Homotopic.Quotient.mk l'))) =
        Abelianization.of (fromPath (Path.Homotopic.Quotient.mk μ')) ^ k ↔
      Abelianization.of (fundamentalGroupMulEquivOfPath δ
        (fromPath (Path.Homotopic.Quotient.mk l))) =
        Abelianization.of (fromPath (Path.Homotopic.Quotient.mk μ)) ^ k := by
  have hx : x' = f x := by
    have h := hl 0
    rwa [l'.source, l.source] at h
  have hb : b' = f b := by
    have h := hμ 0
    rwa [μ'.source, μ.source] at h
  subst hx hb
  have hl' : l' = l.map f.continuous := Path.ext (funext hl)
  have hμ' : μ' = μ.map f.continuous := Path.ext (funext hμ)
  subst hl' hμ'
  rw [abelianization_mulEquivOfPath_eq δ' (δ.map f.continuous)]
  let e : FundamentalGroup X b ≃* FundamentalGroup Y (f b) := MulEquiv.ofBijective (map f b) hf
  have h1 : fundamentalGroupMulEquivOfPath (δ.map f.continuous)
      (fromPath (Path.Homotopic.Quotient.mk (l.map f.continuous))) =
      e (fundamentalGroupMulEquivOfPath δ (fromPath (Path.Homotopic.Quotient.mk l))) :=
    (map_fundamentalGroupMulEquivOfPath f δ (fromPath (Path.Homotopic.Quotient.mk l))).symm
  have h2 : fromPath (Path.Homotopic.Quotient.mk (μ.map f.continuous)) =
      e (fromPath (Path.Homotopic.Quotient.mk μ)) := rfl
  rw [h1, h2]
  have hmap : ∀ a : FundamentalGroup X b, Abelianization.of (e a) =
      e.abelianizationCongr (Abelianization.of a) := fun a => rfl
  rw [hmap, hmap, ← map_zpow]
  exact e.abelianizationCongr.injective.eq_iff

end FurtherProofs.DInvariant.FundamentalGroup

namespace FurtherProofs.DInvariant.Knot

open _root_.Knot

open FurtherProofs.DInvariant

namespace Tube

open _root_.Knot.Tube

variable {n : ℕ} {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}

open _root_.FundamentalGroup FurtherProofs.DInvariant.FundamentalGroup in
/-- **The linking number in the 3-sphere is the homology class of one component in the
complement of the other.**  Let `T` be a tube of a link in the 3-sphere whose frame at the point
of parameter `0` of the `i`-th component is positively oriented, and let `j` be another
component.  Let `l` be a loop with `l s = L j (2πs)`, let `μ` be a meridian of the tube, a loop
with `μ s = T i (0, e^{2πis})`, and let `δ` be a path of the complement of the `i`-th component
from the base point of `l` to that of `μ`.  In the abelianised fundamental group of the
complement of the `i`-th component, the class of `l` carried along `δ` is the class of `μ`
raised to the linking number of the components `i` and `j`.

The tube is rotated and projected stereographically as in
`FurtherProofs.DInvariant.Knot.Tube.exists_rotation_stereoProj_chart`; in `ℝ³` the class of a loop
is detected by the Gauss linking integral, and the meridian links the core once. -/
theorem abelianization_component_eq_meridian_zpow (T : Tube L) {i j : Fin n} (hij : i ≠ j)
    (h : 0 < frameDet (fun p => (T i p : EuclideanSpace ℝ (Fin 4))) (0, 0))
    {x b : ↥(Set.range (L i))ᶜ} (l : Path x x) (μ : Path b b) (δ : Path x b)
    (hl : ∀ s : I, (l s : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = L j (2 * Real.pi * s))
    (hμ : ∀ s : I, (μ s : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
      T i (0, Complex.exp (2 * Real.pi * s * Complex.I))) :
    Abelianization.of (fundamentalGroupMulEquivOfPath δ
        (fromPath (Path.Homotopic.Quotient.mk l))) =
      Abelianization.of (fromPath (Path.Homotopic.Quotient.mk μ)) ^
        L.sphereLinkingNumber i j := by
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  obtain ⟨R, F, hR0, hRs, hpole, hF, hper, hinj, hd, hsign, hFT⟩ :=
    T.exists_rotation_stereoProj_chart i
  have hFσ : ∀ t w, (w = 0 ∨ ‖w‖ = 1) →
      F (t, w) = stereoProj (R 1 (T i (t, w) : EuclideanSpace ℝ (Fin 4))) := by
    intro t w hw
    rw [← hFT t w hw, stereoProj_stereoInv]
  have hD := det3_fderiv_ne_zero hd
  have hDpos := hsign.2 h
  have hmer := linkingIntegral_core_meridian (hF.of_le ENat.LEInfty.out) hper hinj hD
  rw [Real.sign_of_pos hDpos, mul_one] at hmer
  -- the rotated link comes from `ℝ³`
  obtain ⟨k₁, hk₁, hk₁σ⟩ := Link.exists_toSphere_eq (L.rotate (R 1)) hpole
  have hk₁F : ∀ t, k₁ i t = F (t, 0) := by
    intro t
    rw [hk₁σ, hFσ t 0 (Or.inl rfl), Link.coe_rotate_apply, T.core]
  have hk₁fun : k₁ i = fun t => F (t, 0) := funext hk₁F
  have hsLN : L.sphereLinkingNumber i j =
      round (linkingIntegral (k₁ i) (k₁ j) / (4 * Real.pi)) := by
    have hiso : L.IsotopicB k₁.toSphere := by
      rw [hk₁]
      exact Link.isotopic_rotate_of_path L hR0 hRs
    rw [Link.sphereLinkingNumber_eq_of_isotopic_toSphere hiso, Link.linkingNumber_of_ne _ hij]
  -- the rotation, from the complement of the component to the complement of the image of `k₁ i`
  let g : ↥(Set.range (L i))ᶜ ≃ₜ ↥(Set.range (k₁.toSphere i))ᶜ :=
    (L.rotateCompl (R 1) i).trans (Homeomorph.setCongr (by rw [hk₁]))
  have hg : ∀ y : ↥(Set.range (L i))ᶜ,
      (((g y : ↥(Set.range (k₁.toSphere i))ᶜ) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
        EuclideanSpace ℝ (Fin 4)) = R 1 (y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    fun y => rfl
  -- the loops of `ℝ³`
  have hmem : ∀ (t : ℝ) (w : ℂ), w ≠ 0 → F (t, w) ∈ (Set.range (k₁ i))ᶜ := by
    rintro t w hw ⟨s, hs⟩
    rw [hk₁F] at hs
    exact hw (hinj _ _ _ _ hs).1.symm
  have hmemj : ∀ t : ℝ, k₁ j t ∈ (Set.range (k₁ i))ᶜ := by
    rintro t ⟨s, hs⟩
    exact hij (k₁.injective hs).1
  let b₃ : ↥(Set.range (k₁ i))ᶜ := ⟨F (0, 1), hmem 0 1 one_ne_zero⟩
  let x₃ : ↥(Set.range (k₁ i))ᶜ := ⟨k₁ j 0, hmemj 0⟩
  let l₃ : Path x₃ x₃ :=
    { toFun := fun s => ⟨k₁ j (2 * Real.pi * s), hmemj _⟩
      continuous_toFun := Continuous.subtype_mk
        ((k₁.contDiff j).continuous.comp (by fun_prop)) _
      source' := by
        apply Subtype.ext
        simp [x₃]
      target' := by
        apply Subtype.ext
        have h := k₁.periodic j 0
        simpa [x₃] using h }
  let μ₃ : Path b₃ b₃ :=
    { toFun := fun s => ⟨F (0, Complex.exp (2 * Real.pi * s * Complex.I)),
        hmem _ _ (Complex.exp_ne_zero _)⟩
      continuous_toFun := Continuous.subtype_mk (hF.continuous.comp (by fun_prop)) _
      source' := by
        apply Subtype.ext
        simp [b₃]
      target' := by
        apply Subtype.ext
        simp [b₃, Complex.exp_two_pi_mul_I] }
  obtain ⟨T₃⟩ := Tube.nonempty k₁
  have : PathConnectedSpace ↥(Set.range (k₁ i))ᶜ :=
    isPathConnected_iff_pathConnectedSpace.1 (T₃.isPathConnected_compl_range i)
  let δ₃ : Path x₃ b₃ := PathConnectedSpace.somePath x₃ b₃
  -- the relation passes from the sphere to `ℝ³`
  have key : ∀ m : ℤ, Abelianization.of (fundamentalGroupMulEquivOfPath δ
        (fromPath (Path.Homotopic.Quotient.mk l))) =
        Abelianization.of (fromPath (Path.Homotopic.Quotient.mk μ)) ^ m ↔
      Abelianization.of (fundamentalGroupMulEquivOfPath δ₃
        (fromPath (Path.Homotopic.Quotient.mk l₃))) =
        Abelianization.of (fromPath (Path.Homotopic.Quotient.mk μ₃)) ^ m := by
    intro m
    have e₁ := abelianization_mulEquivOfPath_eq_zpow_iff_of_map_bijective (g : C(_, _))
      (map_homeomorph_bijective g b) l μ δ (l.map g.continuous) (μ.map g.continuous)
      (δ.map g.continuous) (fun _ => rfl) (fun _ => rfl) m
    have e₂ := abelianization_mulEquivOfPath_eq_zpow_iff_of_map_bijective (k₁.stereoCompl i)
      (k₁.map_stereoCompl_bijective i b₃) l₃ μ₃ δ₃ (l.map g.continuous) (μ.map g.continuous)
      (δ.map g.continuous)
      (fun s => Subtype.ext (Subtype.ext (by
        rw [Path.map_coe, Function.comp_apply, hg, hl s]
        show R 1 (L j (2 * Real.pi * s)) = (stereoInv (k₁ j (2 * Real.pi * s)) : _)
        rw [hk₁σ, Link.coe_rotate_apply]
        exact (congrArg Subtype.val (stereoInv_stereoProj_of_ne_spherePole
          (hpole j (2 * Real.pi * s)))).symm)))
      (fun s => Subtype.ext (Subtype.ext (by
        rw [Path.map_coe, Function.comp_apply, hg, hμ s]
        exact (hFT _ _ (Or.inr (by
          rw [show (2 * Real.pi * s * Complex.I : ℂ) = ((2 * Real.pi * s : ℝ) : ℂ) * Complex.I by
            push_cast; ring]
          exact Complex.norm_exp_ofReal_mul_I _))).symm))) m
    exact e₁.symm.trans e₂
  -- in `ℝ³` the relation is read off from the Gauss linking integrals
  have hK : ContDiff ℝ 1 (k₁ i) := (k₁.contDiff i).of_le ENat.LEInfty.out
  have hF1 : ContDiff ℝ 1 F := hF.of_le ENat.LEInfty.out
  have hmerc : ContDiff ℝ 1 fun θ : ℝ => F (0, Complex.exp (θ * Complex.I)) :=
    hF1.comp (contDiff_const.prodMk
      ((Complex.ofRealCLM.contDiff.mul contDiff_const).cexp))
  obtain ⟨m, hm⟩ := T.exists_abelianization_eq_meridian_zpow i μ hμ
    (Abelianization.of (fundamentalGroupMulEquivOfPath δ
      (fromPath (Path.Homotopic.Quotient.mk l))))
  have hm₃ := (key m).1 hm
  have h' := congrArg (Abelianization.lift (linkingHom hK (k₁.periodic i) b₃)) hm₃
  rw [map_zpow, Abelianization.lift_apply_of, Abelianization.lift_apply_of,
    linkingHom_mulEquivOfPath] at h'
  have h'' := congrArg (fun z : Multiplicative ℤ => ((Multiplicative.toAdd z : ℤ) : ℝ)) h'
  simp only [toAdd_zpow, smul_eq_mul, Int.cast_mul] at h''
  have hl₃ := toAdd_linkingHom_mul hK (k₁.periodic i) ((k₁.contDiff j).of_le ENat.LEInfty.out)
    (fun u t h => hmemj t ⟨u, h⟩) l₃ (fun _ => rfl)
  have hμ₃ := toAdd_linkingHom_mul hK (k₁.periodic i) hmerc
    (fun u t h => hmem 0 _ (Complex.exp_ne_zero _) ⟨u, h⟩) μ₃
    (fun s => by
      show F (0, Complex.exp (2 * Real.pi * s * Complex.I)) =
        F (0, Complex.exp (((2 * Real.pi * s : ℝ) : ℂ) * Complex.I))
      push_cast
      rfl)
  have hmer' : linkingIntegral (k₁ i) (fun θ : ℝ => F (0, Complex.exp (θ * Complex.I))) =
      4 * Real.pi := by
    rw [hk₁fun]
    exact hmer
  rw [hmer'] at hμ₃
  have hpos : (0 : ℝ) < 4 * Real.pi := by positivity
  have hμ₃' : ((Multiplicative.toAdd (linkingHom hK (k₁.periodic i) b₃
      (fromPath (Path.Homotopic.Quotient.mk μ₃))) : ℤ) : ℝ) = 1 := by
    have := mul_right_cancel₀ hpos.ne' (hμ₃.trans (one_mul _).symm)
    exact this
  rw [hμ₃', mul_one] at h''
  have hlk : L.sphereLinkingNumber i j = m := by
    rw [hsLN, ← hl₃, h'', mul_div_cancel_right₀ _ hpos.ne', round_intCast]
  rw [hlk]
  exact hm

open _root_.FundamentalGroup FurtherProofs.DInvariant.FundamentalGroup in
/-- **The linking number in the 3-sphere as a homomorphism.**  Let `T` be a tube of a link in the
3-sphere whose frame at the point of parameter `0` of the `i`-th component is positively
oriented, let `μ` be a meridian of the tube, a loop with `μ s = T i (0, e^{2πis})`, and let `φ`
be a homomorphism from the fundamental group of the complement of the `i`-th component to the
integers with `φ [μ] = 1`.  For every other component `j`, every loop `l` with
`l s = L j (2πs)` and every path `δ` of the complement from the base point of `l` to that of
`μ`, the value of `φ` on the class of `l` carried along `δ` is the linking number of the
components `i` and `j`. -/
theorem monoidHom_component_eq_sphereLinkingNumber (T : Tube L) {i j : Fin n} (hij : i ≠ j)
    (h : 0 < frameDet (fun p => (T i p : EuclideanSpace ℝ (Fin 4))) (0, 0))
    {x b : ↥(Set.range (L i))ᶜ} (l : Path x x) (μ : Path b b) (δ : Path x b)
    (hl : ∀ s : I, (l s : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = L j (2 * Real.pi * s))
    (hμ : ∀ s : I, (μ s : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
      T i (0, Complex.exp (2 * Real.pi * s * Complex.I)))
    (φ : FundamentalGroup ↥(Set.range (L i))ᶜ b →* Multiplicative ℤ)
    (hφ : φ (fromPath (Path.Homotopic.Quotient.mk μ)) = Multiplicative.ofAdd 1) :
    φ (fundamentalGroupMulEquivOfPath δ (fromPath (Path.Homotopic.Quotient.mk l))) =
      Multiplicative.ofAdd (L.sphereLinkingNumber i j) := by
  have h1 := congrArg (Abelianization.lift φ)
    (T.abelianization_component_eq_meridian_zpow hij h l μ δ hl hμ)
  rw [map_zpow, Abelianization.lift_apply_of, Abelianization.lift_apply_of, hφ] at h1
  rw [h1, ← ofAdd_zsmul, smul_eq_mul, mul_one]

end Tube

namespace Link

variable {n : ℕ}

/-- **The linking number is invariant under orientation-preserving diffeomorphisms.**  The image
of a link of the 3-sphere under a diffeomorphism of the sphere that preserves the standard
orientation has the same linking numbers as the link: the diffeomorphism carries an
orientation-preserving tube, its meridian and the complement of a component to an
orientation-preserving tube, its meridian and the complement of the image component. -/
theorem sphereLinkingNumber_mapDiffeo
    (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (Φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hΦ : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) Φ)
    (i j : Fin n) :
    (L.mapDiffeo Φ).sphereLinkingNumber i j = L.sphereLinkingNumber i j := by
  rcases eq_or_ne i j with rfl | hij
  · rw [sphereLinkingNumber_self, sphereLinkingNumber_self]
  obtain ⟨T, -, hT, -⟩ :=
    Tube.exists_isZeroFramed_preservesOrientation_sphere L isOpen_univ (Set.subset_univ _)
  have hT' : (T.mapDiffeo Φ).PreservesOrientation (Manifold.sphereOrientation 3) :=
    hT.mapDiffeo hΦ
  have hpos := (Tube.preservesOrientation_sphere_iff T).1 hT i (0, 0)
  have hpos' := (Tube.preservesOrientation_sphere_iff (T.mapDiffeo Φ)).1 hT' i (0, 0)
  have : PathConnectedSpace ↥(Set.range (L i))ᶜ := L.pathConnectedSpace_compl_range_sphere i
  have hmemj : ∀ t, L j t ∈ (Set.range (L i))ᶜ := by
    rintro t ⟨s, hs⟩
    exact hij (L.injective hs).1
  let x : ↥(Set.range (L i))ᶜ := ⟨L j 0, hmemj 0⟩
  let b : ↥(Set.range (L i))ᶜ := ⟨T i (0, 1), T.apply_mem_compl_range i 0 one_ne_zero⟩
  let l : Path x x :=
    { toFun := fun s => ⟨L j (2 * Real.pi * s), hmemj _⟩
      continuous_toFun := Continuous.subtype_mk
        ((L.contMDiff j).continuous.comp (by fun_prop)) _
      source' := by
        apply Subtype.ext
        simp [x]
      target' := by
        apply Subtype.ext
        have h := L.periodic j 0
        simpa [x] using h }
  let μ : Path b b :=
    { toFun := fun s => ⟨T i (0, Complex.exp (2 * Real.pi * s * Complex.I)),
        T.apply_mem_compl_range i 0 (Complex.exp_ne_zero _)⟩
      continuous_toFun :=
        Continuous.subtype_mk ((T.contMDiff i).continuous.comp (by fun_prop)) _
      source' := by
        apply Subtype.ext
        simp [b]
      target' := by
        apply Subtype.ext
        simp [b, Complex.exp_two_pi_mul_I] }
  let δ : Path x b := PathConnectedSpace.somePath x b
  let e := Tube.complHomeomorph L Φ i
  have h1 := T.abelianization_component_eq_meridian_zpow hij hpos l μ δ (fun _ => rfl)
    (fun _ => rfl)
  have h2 := (T.mapDiffeo Φ).abelianization_component_eq_meridian_zpow hij hpos'
    (l.map e.continuous) (μ.map e.continuous) (δ.map e.continuous) (fun _ => rfl) (fun _ => rfl)
  have h3 := (FundamentalGroup.abelianization_mulEquivOfPath_eq_zpow_iff_of_map_bijective
    (e : C(_, _)) (FundamentalGroup.map_homeomorph_bijective e b) l μ δ (l.map e.continuous)
    (μ.map e.continuous) (δ.map e.continuous) (fun _ => rfl) (fun _ => rfl) _).1 h2
  exact T.abelianization_meridian_zpow_injective_sphere i μ (fun _ => rfl) (h3.symm.trans h1)

end Link

end FurtherProofs.DInvariant.Knot
