/-
Zero surgery on the unknot holds a reducing sphere that meets the new core once.
-/
import Canon.Lemmas.Manifold.SphereCone
import Canon.Other.Proofs.Knot.Unknot
import Canon.Other.Proofs.Lemmas.Knot.Isotopy.IsotopicDiffeomorph
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.Transport
import Canon.Other.Proofs.Lemmas.Manifold.Retraction
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FramedUnknotZero

/-!
# A reducing sphere in zero surgery on the unknot

Zero surgery on the unknot gives `S¹ × S²`, and the sphere `{1} × S²` bounds no ball and meets the
new solid torus in one meridian disc.

## Main results

* `Published2.Links.PropertyR.exists_isReducing_card_marks_eq_one`
-/

open Set Metric Topology Canon Canon.PropertyR Canon.CircleSurgery
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.PropertyR

attribute [local instance] finrank_real_complex_fact'

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- A collar of the sphere `{1} × S²` in `S¹ × S²`. -/
def levelCollar (p : sphere (0 : E3) 1 × ℝ) : CircleTimesSphere :=
  (Circle.exp (Real.arctan p.2), p.1)

/-- The collar is a local diffeomorphism. -/
theorem isLocalDiffeomorph_levelCollar :
    IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ levelCollar := by
  have : Fact (Module.finrank ℝ E3 = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  let P : sphere (0 : E3) 1 × ℝ → E3 := fun p => Real.exp (Real.arctan p.2) • (p.1 : E3)
  let L : E3 → sphere (0 : E3) 1 × ℝ := fun v =>
    (Manifold.SphereCone.radial ⟨EuclideanSpace.single 0 1, by simp⟩ v, Real.tan (Real.log ‖v‖))
  have hn : ∀ p, ‖P p‖ = Real.exp (Real.arctan p.2) := fun p => by
    simp [P, norm_smul, Real.abs_exp]
  have h0 : ∀ p, P p ≠ 0 := fun p => norm_pos_iff.1 ((hn p).symm ▸ Real.exp_pos _)
  have hLP : ∀ p, L (P p) = p := fun p => Prod.ext
    (Manifold.SphereCone.radial_smul _ (Real.exp_pos _) p.1) (by
      change Real.tan (Real.log ‖P p‖) = p.2
      rw [hn, Real.log_exp, Real.tan_arctan])
  have hP : ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ P :=
    ((Real.contDiff_exp.comp Real.contDiff_arctan).contMDiff.comp contMDiff_snd).smul
      (contMDiff_coe_sphere.comp contMDiff_fst)
  have hL : ∀ p, ContMDiffAt (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ L (P p) := fun p => by
    refine ContMDiffAt.prodMk
      ((Manifold.SphereCone.contMDiffOn_radial _).contMDiffAt (isOpen_ne.mem_nhds (h0 p))) ?_
    refine ContDiffAt.contMDiffAt (ContDiffAt.comp (g := Real.tan) _ (Real.contDiffAt_tan.2 ?_)
      ((contDiffAt_norm ℝ (h0 p)).log (norm_ne_zero_iff.2 (h0 p))))
    rw [hn, Real.log_exp]
    exact (Real.cos_arctan_pos _).ne'
  intro p
  have hq : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞
      (fun x : E3 => (show CircleTimesSphere from CircleProdSphere.quotientMap x)) (P p) :=
    IsLocalDiffeomorphAt.of_comp_right (f := (Subtype.val : puncturedSpace → E3))
      (x := ⟨P p, h0 p⟩) (puncturedSpace.isLocalDiffeomorph_val (⟨P p, h0 p⟩ : puncturedSpace))
      (isLocalDiffeomorph_dilationProj ⟨P p, h0 p⟩)
  have hPl : IsLocalDiffeomorphAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ P p :=
    isLocalDiffeomorphAt_of_injOn isOpen_univ hP.contMDiffOn
      (Function.LeftInverse.injective hLP).injOn (fun q _ =>
        bijective_mfderiv_of_leftInverse (by simp [Module.finrank_prod])
          (hP.mdifferentiableAt (by simp)) ((hL q).mdifferentiableAt (by simp)) (.of_forall hLP))
      (mem_univ p)
  have he : levelCollar = (fun x : E3 => (show CircleTimesSphere from
      CircleProdSphere.quotientMap x)) ∘ P := funext fun p =>
    (CircleProdSphere.quotientMap_polar (Real.arctan p.2, p.1)).symm
  rw [he]
  exact hPl.comp (hg := hq)

/-- The collar is an open embedding. -/
theorem isOpenEmbedding_levelCollar : IsOpenEmbedding levelCollar := by
  refine isLocalDiffeomorph_levelCollar.isLocalHomeomorph.isOpenEmbedding_of_injective
    fun p q h => Prod.ext (congrArg Prod.snd h) ?_
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (congrArg Prod.fst h)
  have hp := Real.arctan_mem_Ioo p.2
  have hq := Real.arctan_mem_Ioo q.2
  have h1 : (m : ℝ) < 1 := by nlinarith [Real.pi_pos, hp.2, hq.1]
  have h2 : (-1 : ℝ) < m := by nlinarith [Real.pi_pos, hp.1, hq.2]
  obtain rfl : m = 0 := by
    have : m < 1 := by exact_mod_cast h1
    have : -1 < m := by exact_mod_cast h2
    omega
  exact Real.arctan_injective (by simpa using hm)

/-- The round tube about the unknot in the 3-sphere has framing zero. -/
theorem isSeifertFramedTube_sphereUnknotTube :
    IsSeifertFramedTube (ManifoldOrientation.sphere 3) Knot.unknot.1.sphereImage
      sphereUnknotTube := by
  obtain ⟨_, hl⟩ := UnknotTube.isSeifertFramedTube_tube
  have hc : coreCircle sphereUnknotTube = Knot.unknot.1.sphereImage :=
    coreCircle_sphereUnknotTube_eq
  have hK : Knot.unknot.1.sphereImage = toSphereThree '' UnknotTube.knot := by
    rw [← hc, ← UnknotTube.range_core, ← range_comp]
    rfl
  refine ⟨hc ▸ isOrientedTube_sphereUnknotTube, ?_⟩
  let g : C(↥UnknotTube.knotᶜ, ↥Knot.unknot.1.sphereImageᶜ) :=
    ⟨fun x => ⟨toSphereThree x, fun hx => x.2
      (isOpenEmbedding_toSphereThree.injective.mem_set_image.1 (hK ▸ hx))⟩,
      (continuous_toSphereThree.comp continuous_subtype_val).subtype_mk _⟩
  exact hl.comp g

/-- The sphere `{1} × S²` in zero surgery on the unknot. -/
def unknotSphere : SurgerySphere Knot.unknot where
  surgered := circleTimesSphereManifold
  tube := sphereUnknotTube
  newTube := flatSolid
  map := flatExterior
  seifert := isSeifertFramedTube_sphereUnknotTube
  gluing := isFramedSurgeryGluing_flat
  collar := levelCollar
  collar_isOpenEmbedding := isOpenEmbedding_levelCollar
  collar_isLocalDiffeomorph := isLocalDiffeomorph_levelCollar
  marks := {1}
  newTube_mem_iff z w := by
    rw [Finset.mem_singleton]
    refine ⟨fun ⟨x, hx⟩ => ?_, fun h => ⟨spherePt 1 w, Prod.ext ?_ rfl⟩⟩
    · exact (congrArg Prod.fst hx).symm.trans (by simp [levelCollar])
    · simp [levelCollar, flatSolid, h]

/-- The sphere `{1} × S²` bounds no ball. -/
theorem isReducing_unknotSphere : unknotSphere.IsReducing :=
  have hc (x : sphere (0 : E3) 1) : unknotSphere.collar (x, 0) = (1, x) :=
    Prod.ext (by simp [unknotSphere, levelCollar]) rfl
  not_boundsBall_of_retraction (M := Circle × sphere (0 : E3) 1) ⟨fun q => (1, q.2), by fun_prop⟩
    (fun q => ⟨q.2, hc q.2⟩) fun _ ⟨x, hx⟩ => by
      rw [← hx]
      exact (hc x).symm

/-- Every unknotted knot has a reducing surgery sphere that meets the new solid torus in one
meridian disc. -/
theorem exists_isReducing_card_marks_eq_one {K : Knot} (hK : IsUnknotInSphere K.1.sphereImage)
    {τ : Circle × ℂ → SphereThree}
    (hτ : IsSeifertFramedTube (ManifoldOrientation.sphere 3) K.1.sphereImage τ) :
    ∃ S : SurgerySphere K, S.IsReducing ∧ S.marks.card = 1 := by
  obtain ⟨D, hD, hDK⟩ :=
    isSeifertFramedTube_sphereUnknotTube.exists_diffeomorph_of_areAmbientIsotopic hτ
      (Knot.sphereImage_unknot.symm ▸ hK)
  exact ⟨unknotSphere.transport D hD hDK, isReducing_unknotSphere, rfl⟩

end Published2.Links.PropertyR
