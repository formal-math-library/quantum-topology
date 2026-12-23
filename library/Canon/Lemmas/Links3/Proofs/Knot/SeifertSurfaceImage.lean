import Canon.Lemmas.Links3.Proofs.Knot.LinkingNumber
import Canon.Lemmas.Links3.Proofs.Knot.MovedLink
import Canon.Lemmas.Links3.Proofs.Knot.SeifertSurface
import Canon.Other.Proofs.Lemmas.Knot.Seifert.LinkingMap
import Canon.Other.Proofs.Lemmas.Knot.Seifert.SurfaceIsotopy
import Canon.Other.Proofs.Lemmas.Knot.Seifert.SurfaceManifold
import Canon.Published3.Knot.SeifertLinkingMap
import Canon.Published3.Knot.SeifertSliceChart

/-!
# Images, slice charts and linking maps of Seifert surfaces

The proofs on Seifert surfaces use surfaces `Canon.SeifertSurface` of links with period one, whose
normal is a function on all of space. `Published3.Links.officialSeifertSurface` turns them into the
official Seifert surfaces. Under this correspondence the images of a surface under diffeomorphisms
and isotopies, its slice charts, and the linking numbers of loops in its complement with closed
curves on it are the official ones.

## Main results

* `Published3.Links.mapDiffeo_eq_image`: images under diffeomorphisms between open sets of space.
* `Published3.Links.map_eq_isotope`: images under ambient isotopies.
* `Published3.Links.isSliceChart_iff`: slice charts.
* `Published3.Links.linkingVector_eq_linkingMap`: linking numbers with curves on the surface.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Published3.Links

variable {n : ℕ} {k k' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}

/-- A Seifert surface of the period-one form of a link, as an official Seifert surface: the same
points with the same normals. -/
abbrev officialSeifertSurface (S : Canon.SeifertSurface k.toPeriodOne) : SeifertSurface k where
  carrier := S.carrier
  normal p := S.normal p
  isOrientedSurface :=
    (exists_isOrientedSurface_eqOn_normal S).imp fun _ h => ⟨h.1, fun p => h.2 p.2⟩

/-- A homeomorphism between open subsets of `ℝ³` is an element of the maximal atlas exactly when it
and its inverse are smooth. -/
private theorem mem_maximalAtlas_iff_contDiffOn
    {φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))} :
    φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3)) ↔
      ContDiffOn ℝ ∞ φ φ.source ∧ ContDiffOn ℝ ∞ φ.symm φ.target := by
  refine ⟨fun h => ⟨(contMDiffOn_of_mem_maximalAtlas h).contDiffOn,
    (contMDiffOn_symm_of_mem_maximalAtlas h).contDiffOn⟩, fun h => ?_⟩
  refine StructureGroupoid.mem_maximalAtlas_of_mem_groupoid _ ?_
  rw [contDiffGroupoid, mem_groupoid_of_pregroupoid]
  simp [contDiffPregroupoid, h]

variable (S : Canon.SeifertSurface k.toPeriodOne)

/-- **The image of a Seifert surface** under an orientation-preserving diffeomorphism `φ` between
open subsets of space.  The proofs take it as a surface of any link `M` that `φ` makes of the given
one, up to the numbering and the parametrization of the components.  Its points and its normals are
always those of the official image. -/
theorem mapDiffeo_eq_image (φ : Canon.SpaceDiffeo) (hS : S.carrier ⊆ φ.toPartialHomeo.source)
    {M : Canon.Link} (e : Fin n ≃ Fin M.numComponents) (h : Fin n → Canon.CircleReparam)
    (hM : ∀ i t, φ.toPartialHomeo (k.toPeriodOne.curve i t) = M.curve (e i) ((h i).toFun t))
    (hk : ∀ i t, k' i t = φ.toPartialHomeo (k i t)) :
    let T := (officialSeifertSurface S).image φ.toPartialHomeo
      (mem_maximalAtlas_iff_contDiffOn.2 ⟨φ.smooth, φ.smooth_symm⟩) hS
      (fun p hp => φ.det_pos p (hS hp)) hk
    (S.mapDiffeo e φ h hS hM).carrier = T.carrier ∧
      ∀ p : T.carrier, (S.mapDiffeo e φ h hS hM).normal p = T.normal p :=
  ⟨rfl, fun _ => rfl⟩

/-- **The image of a Seifert surface** under an ambient isotopy, taken as a surface of any link that
the isotopy makes of the given one, up to the numbering and the parametrization of the components.
Its points and its normals are those of the official image. -/
theorem map_eq_isotope (ψ : Canon.AmbientIsotopy) {M : Canon.Link}
    (e : Fin n ≃ Fin M.numComponents) (h : Fin n → Canon.CircleReparam)
    (hM : ∀ i t, ψ.toFun 1 (k.toPeriodOne.curve i t) = M.curve (e i) ((h i).toFun t)) :
    let T := (officialSeifertSurface S).isotope (AmbientIsotopy.official ψ)
    (S.map e ψ h hM).carrier = T.carrier ∧
      ∀ p : T.carrier, (S.map e ψ h hM).normal p = T.normal p :=
  ⟨rfl, fun _ => rfl⟩

/-- The rotation `(x, y, z) ↦ (z, x, y)` of space. -/
def turnCoordinates : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finRotate 3)

/-- **Slice charts.** The proofs flatten a Seifert surface onto the half-plane where the last
coordinate is zero and the first one is not negative.  The official slice charts are these charts
followed by the rotation `(x, y, z) ↦ (z, x, y)`. -/
theorem isSliceChart_iff
    (φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))) :
    S.IsSliceChart φ ↔
      (officialSeifertSurface S).IsSliceChart (φ.transHomeomorph turnCoordinates.toHomeomorph) := by
  set χ := φ.transHomeomorph turnCoordinates.toHomeomorph
  have hS : (∀ y ∈ χ.source, y ∈ S.carrier ↔ 0 ≤ χ y 1 ∧ ∀ i ∈ ({0} : Set (Fin 3)), χ y i = 0) ↔
      ∀ y ∈ φ.source, y ∈ S.carrier ↔ φ y 2 = 0 ∧ 0 ≤ φ y 0 := by
    refine forall₂_congr fun y _ => iff_congr Iff.rfl ?_
    simp only [mem_singleton_iff, forall_eq]
    exact and_comm
  have hd : ContDiffOn ℝ ∞ φ φ.source → ∀ p ∈ φ.source, ∀ v,
      fderiv ℝ χ p v = turnCoordinates (fderiv ℝ φ p v) := fun h p hp v => by
    have := (turnCoordinates.toContinuousLinearEquiv.hasFDerivAt.comp p
      ((h.contDiffAt (φ.open_source.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt).fderiv
    exact DFunLike.congr_fun this v
  have hdet : ContDiffOn ℝ ∞ φ φ.source → ∀ p ∈ φ.source,
      (fderiv ℝ χ p).det = (fderiv ℝ φ p).det := fun h p hp => by
    have hr : ∀ v : EuclideanSpace ℝ (Fin 3), turnCoordinates v 0 = v 2 ∧
        turnCoordinates v 1 = v 0 ∧ turnCoordinates v 2 = v 1 := fun v => ⟨rfl, rfl, rfl⟩
    simp only [Canon.SeifertSurface.det_three, Matrix.det_fin_three, Matrix.of_apply, hd h p hp, hr]
    ring
  have hs : χ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3)) ↔
      ContDiffOn ℝ ∞ φ φ.source ∧ ContDiffOn ℝ ∞ φ.symm φ.target := by
    rw [mem_maximalAtlas_iff_contDiffOn]
    have h1 : ContDiff ℝ ∞ turnCoordinates := turnCoordinates.contDiff
    have h2 : ContDiff ℝ ∞ turnCoordinates.symm := turnCoordinates.symm.contDiff
    refine and_congr ⟨fun h => ?_, fun h => h1.comp_contDiffOn h⟩ ⟨fun h => ?_, fun h => ?_⟩
    · exact (h2.comp_contDiffOn h).congr fun y _ => (turnCoordinates.symm_apply_apply _).symm
    · refine (h.comp h1.contDiffOn fun y hy => ?_).congr fun y _ =>
        congrArg φ.symm (turnCoordinates.symm_apply_apply y).symm
      exact (congrArg (· ∈ φ.target) (turnCoordinates.symm_apply_apply y)).mpr hy
    · exact h.comp h2.contDiffOn fun y hy => hy
  refine ⟨fun h => ⟨⟨hs.2 ⟨h.smooth, h.smooth_symm⟩, by simp, hS.2 h.mem_iff⟩,
    fun p hp => (h.det_pos p hp).trans_eq (hdet h.smooth p hp).symm, fun p hp => ?_⟩,
    fun ⟨h3, h4, h5⟩ => ?_⟩
  · rw [hd h.smooth p hp]
    exact h.normal_pos p hp p.2
  · obtain ⟨h1, h2⟩ := hs.1 h3.mem_maximalAtlas
    refine ⟨h1, h2, hS.1 h3.mem_iff, fun p hp => (h4 p hp).trans_eq (hdet h1 p hp),
      fun p hp hpS => ?_⟩
    have := h5 ⟨p, hpS⟩ hp
    rwa [hd h1 p hp] at this

open Real in
/-- **Linking numbers with curves on a Seifert surface.** For smooth closed curves on the surface,
which the proofs run with period one, the linking numbers of the classes of loops in the complement
are those of the official linking map.  The proofs also take curves that are only continuously
differentiable, which the official map does not. -/
theorem linkingVector_eq_linkingMap {r : ℕ} (a : Fin r → C(Circle, S.carrier))
    (ha : ∀ i, ContDiff ℝ ∞ fun t : ℝ => (a i (Circle.exp t) : EuclideanSpace ℝ (Fin 3)))
    {γ : Fin r → ℝ → EuclideanSpace ℝ (Fin 3)} (hc : ∀ i, ContDiff ℝ 1 (γ i))
    (hp : ∀ i, Function.Periodic (γ i) 1) (hm : ∀ i t, γ i t ∈ S.carrier)
    (hγ : ∀ i t, γ i t = a i (Circle.exp (2 * π * t))) (x : ↥S.carrierᶜ) :
    S.linkingVector hc hp hm x = (officialSeifertSurface S).linkingMap a ha x := by
  obtain rfl : γ = fun i t => (a i (Circle.exp (2 * π * t)) : EuclideanSpace ℝ (Fin 3)) :=
    funext₂ hγ
  have hu := (officialSeifertSurface S).existsUnique_isLinkingMap a ha x
  refine hu.unique (fun δ ℓ hδ hδp hℓ => funext fun i => ?_) hu.choose_spec.1
  have hδS : ∀ t, δ t ∉ S.carrier := fun t => by
    obtain ⟨s, ⟨hs0, hs1⟩, hs⟩ := hδp.exists_mem_Ico₀ two_pi_pos t
    have h := (ℓ ⟨s / (2 * π), div_nonneg hs0 two_pi_pos.le, (div_le_one two_pi_pos).2 hs1.le⟩).2
    rwa [hℓ, mul_div_cancel₀ _ two_pi_pos.ne', ← hs] at h
  have hd : Canon.AreDisjointLoops
      (fun t => (a i (Circle.exp (2 * π * t)) : EuclideanSpace ℝ (Fin 3)))
      fun t => δ (2 * π * t) := by
    refine ⟨hc i, (hδ.of_le (by simp)).comp (by fun_prop), hp i, fun t => ?_, fun s t h => ?_⟩
    · simp only [mul_add, mul_one, hδp _]
    · exact hδS _ (Set.mem_of_eq_of_mem h.symm (hm i s))
  exact (Canon.GaussIntegral.linkingWith_eq_linkingNumber (hc i) (hp i) S.complementInclusion
    (S.ne_complement (hm i)) ℓ (δ := fun t => δ (2 * π * t)) hℓ hd).trans
    (lk_eq_linkingNumber (A := fun t => a i (Circle.exp t)) (B := δ) hd).symm

end Published3.Links
