/-
A closure of a knot in which a Seifert surface of least genus is visible.
-/
import Canon.Bridge.Proofs.Knot.Sphere
import Canon.Lemmas.Knot.ClaspCurve
import Canon.Lemmas.Knot.OrientedImage
import Canon.Lemmas.Knot.SeifertIsotopy
import Canon.Lemmas.Knot.SmoothIsotopyExtension
import Canon.Lemmas.Knot.SphereEquivalence
import Canon.Lemmas.Knot.StereographicParallel
import Canon.Lemmas.Knot.TubeFlipOrientation
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.ClosureTorus
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.CollapsedAngle
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.KnotDiffeo
import Canon.Lemmas.FurtherProofs.InstantonKnot.Independence.KnotSpan
import Canon.Lemmas.FurtherProofs.InstantonKnot.Visible.Proofs.LeastSurface
import Canon.Lemmas.FurtherProofs.InstantonKnot.Visible.Proofs.SurfaceMap
import Canon.Lemmas.FurtherProofs.PropertyP.Start.Proofs.SurfaceTube
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.Proofs.Visible

/-!
# A closure with a visible surface

Every knot of the 3-sphere has a closure of genus one in which a Seifert surface of least genus is
capped off.  The diagonal curve is odd on the surface of the closure and on the capped surface, and
if the genus is positive then the capped surface has every property of fibres that passes from
doubles to the manifold; so it is visible in every theory that measures surfaces.

## Main definitions and results

* `InstantonKnot.IsVisibleClosure`: closures with a visible surface.
* `InstantonKnot.exists_isVisibleClosure`: every knot has one.
* `InstantonKnot.exists_knotData_genus`: data on it.
-/

noncomputable section

open Set Filter Function Topology
open Canon.Sutured FarFloer.FibredDetection GaugeAnalysis GaugeAnalysis.KnotClosure
open InstantonFloer.Admissible (IsOddCurve KnotData)
open Canon (SeifertSurface SphereThree toSphereThree)
open scoped Manifold ContDiff

namespace FurtherProofs.InstantonKnot

open PropertyP

attribute [local instance] finrank_real_complex_fact' Manifold.fact_finrank_euclideanSpace_succ

section Angle

variable {k : Canon.Knot} {F : SeifertSurface k.1} {τ : Circle × ℂ → EuclideanSpace ℝ (Fin 3)}
  {E : Piece SphereThree} {φ : SphereThree → ℂ} {L : Knot.Link (𝓡 3) SphereThree 1}
  {T : Knot.Tube L} (hX : IsSurfaceExterior F τ E φ)
  (hT : ∀ (t : ℝ) (w : ℂ), T 0 (t, w) = toSphereThree (τ (Circle.exp t, w)))
include hX hT

/-- The closed angle and the extension of its collapse have one class. -/
theorem sameClassOn_closedAngle :
    SameClassOn univ (closedAngle T φ)
      (cappedDual T 1 fun y => collapse 1 (surfaceAngle T φ y)) := by
  rw [funext (cappedDual_surfaceAngle T hX hT)]
  exact sameClassOn_collapse ⟨contMDiff_closedAngle T hX hT, norm_closedAngle T hX hT⟩

/-- **The fibre of the closed angle is odd** for the diagonal curve. -/
theorem isOddSurface_closedAngle (ho : T.PreservesOrientation (Manifold.sphereOrientation 3))
    (hF : Knot.IsSeifertSurface L (toSphereThree '' F.carrier)) {g : ℕ}
    (hg : Surface.IsOfType (toSphereThree '' F.carrier) g 1 0) :
    IsOddSurface (range (middleCircle T .id)) (closedAngle T φ) (g + 1) :=
  (isSeifertMap_surfaceAngle T hX hT ho hF).isOddSurface_of_collapse
    ⟨contMDiff_closedAngle T hX hT, norm_closedAngle T hX hT⟩ (closedAngle_inr T hX hT)
    (cappedDual_surfaceAngle T hX hT) hg

end Angle

/-- The closure `G` has genus one, the curve `w` misses the exterior, the surface of the closure and
the capped Seifert surface of genus `g + 1` are odd for it, and so is the fibre of the map `E` of
the same class as the latter.  If `g` is positive then `E` has every property that passes from
doubles to the manifold. -/
structure IsVisibleClosure {K : Knot.Link (𝓡 3) SphereThree 1} (G : Sutured.KnotClosure K)
    (w : Set G.Y) (E : G.Y → ℂ) (g : ℕ) : Prop where
  genus_eq_one : G.closure.genus = 1
  disjoint_inclM : Disjoint w (range G.closure.inclM)
  isOddSurface_dual : IsOddSurface w G.closure.dual 1
  isOddSurface_cappedDual : IsOddSurface w G.cappedDual (g + 1)
  isOddSurface : IsOddSurface w E (g + 1)
  sameClassOn : SameClassOn univ E G.cappedDual
  visible : 0 < g → ∀ V : ∀ (N : Type) [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N], (N → ℂ) → (N → ℂ) → (N → ℂ) → Prop,
      IsInductive V → ∃ a b, V G.Y a b E

/-- The closure serves every knot that is the image of the knot under a diffeomorphism. -/
theorem IsVisibleClosure.map {K : Knot.Link (𝓡 3) SphereThree 1}
    {G : Sutured.KnotClosure K (Manifold.sphereOrientation 3)}
    {w : Set G.Y} {E : G.Y → ℂ} {g : ℕ} (h : IsVisibleClosure G w E g)
    {ψ : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree}
    (hψ : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) ψ) :
    IsVisibleClosure (mapClosure G hψ) w E g :=
  ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7⟩

/-- In the closure by the exterior of a Seifert surface of least genus the surface is visible. -/
theorem isVisibleClosure_seifertClosure {k : Canon.Knot} {F : SeifertSurface k.1}
    {τ : Circle × ℂ → EuclideanSpace ℝ (Fin 3)} {P : Piece SphereThree} {φ : SphereThree → ℂ}
    {L : Knot.Link (𝓡 3) SphereThree 1} {T : Knot.Tube L} (hX : IsSurfaceExterior F τ P φ)
    (hT : ∀ (t : ℝ) (w : ℂ), T 0 (t, w) = toSphereThree (τ (Circle.exp t, w)))
    (ho : T.PreservesOrientation (Manifold.sphereOrientation 3))
    (hF : Knot.IsSeifertSurface L (toSphereThree '' F.carrier)) {g : ℕ}
    (hS : Surface.IsOfType (toSphereThree '' F.carrier) g 1 0) (hg : k.1.HasSeifertGenus g)
    (hFg : F.HasGenus g) :
    IsVisibleClosure (seifertClosure (isSeifertMap_surfaceAngle T hX hT ho hF))
      (range (middleCircle T .id)) (closedAngle T φ) g where
  genus_eq_one := genus_seifertClosure _
  disjoint_inclM := disjoint_middleCircle_inclM T .id
  isOddSurface_dual := isOddSurface_dual ho (preserves_seifertClosure _) .id
  isOddSurface_cappedDual := (isSeifertMap_surfaceAngle T hX hT ho hF).isOddSurface hS
  isOddSurface := isOddSurface_closedAngle hX hT ho hF hS
  sameClassOn := sameClassOn_closedAngle hX hT
  visible hpos _ hV := ⟨_, _, (hV.closedAngle T (seifertClosure
    (isSeifertMap_surfaceAngle T hX hT ho hF)).orientation hX hT hg hFg hpos).choose_spec⟩

/-- The exterior of a surface does not see the direction of the knot. -/
theorem isSurfaceExterior_flip {k : Canon.Knot} {F : SeifertSurface k.1}
    {τ : Circle × ℂ → EuclideanSpace ℝ (Fin 3)} {P : Piece SphereThree} {φ : SphereThree → ℂ}
    (hX : IsSurfaceExterior F τ P φ) :
    IsSurfaceExterior F (fun p => τ (p.1⁻¹, (starRingEnd ℂ) p.2)) P (starRingEnd ℂ ∘ φ) := by
  let e : Circle × ℂ ≃ₜ Circle × ℂ :=
    (Homeomorph.inv Circle).prodCongr Complex.conjCLE.toHomeomorph
  have he (r : ℝ) : e '' (univ ×ˢ Metric.ball 0 r) = univ ×ˢ Metric.ball 0 r := by
    refine Subset.antisymm ?_ fun p hp => ⟨(p.1⁻¹, (starRingEnd ℂ) p.2), ⟨trivial, ?_⟩,
      Prod.ext (inv_inv p.1) (Complex.conj_conj p.2)⟩
    · rintro _ ⟨p, hp, rfl⟩
      refine ⟨trivial, mem_ball_zero_iff.2 ?_⟩
      exact (RCLike.norm_conj p.2).trans_lt (mem_ball_zero_iff.1 hp.2)
    · exact mem_ball_zero_iff.2 ((RCLike.norm_conj p.2).trans_lt (mem_ball_zero_iff.1 hp.2))
  have he' {Y : Type} (f : Circle × ℂ → Y) (r : ℝ) :
      (fun p => f (p.1⁻¹, (starRingEnd ℂ) p.2)) '' (univ ×ˢ Metric.ball 0 r) =
        f '' (univ ×ˢ Metric.ball 0 r) := by
    conv_rhs => rw [← he r, image_image]
    rfl
  have hs := hX.isSheet.neg
  refine ⟨hX.isOpenEmbedding.comp e.isOpenEmbedding, hX.contMDiff.comp ?_, ?_, fun z w => ?_, ?_,
    fun z w hw => ?_, fun x hx => hX.one_le_height x ?_, hX.sign_eq, hX.filled_eq,
    ⟨hs.contMDiff, hs.norm_eq_one, hs.regular, hs.transverse, fun x _ h => ?_, ?_⟩,
    fun z w h1 h2 => ?_, ?_⟩
  · exact ((contMDiff_inv (𝓡 1) ∞).comp contMDiff_fst).prodMk
      (Complex.conjCLE.contDiff.contMDiff.comp contMDiff_snd)
  · obtain ⟨L, T, hL, hT, h0, ho⟩ := exists_tube_of_isSurfaceExterior hX
    have h := T.rev.isSeifertFramedTube_circleTube ho.rev (T.isZeroFramed_rev_iff.2 h0) 0
    rw [Manifold.toOther_sphereOrientation] at h
    convert h using 1
    · rw [← GaugeAnalysis.carrier_eq_range, Knot.Link.carrier_reverse, hL]
    · refine funext fun p => Eq.trans ?_ (hT (-Complex.arg p.1) ((starRingEnd ℂ) p.2)).symm
      rw [Circle.exp_neg, Circle.exp_arg]
      rfl
  · rw [hX.mem_carrier_iff]
    simp
  · exact hX.side_eq.trans (congrArg compl (he' (toSphereThree ∘ τ) 1).symm)
  · rw [hX.height_tube _ _ (by rwa [RCLike.norm_conj]), RCLike.norm_conj]
  · rwa [← he' (toSphereThree ∘ τ) 2]
  · rw [hX.sign_eq] at h
    norm_num at h
  · rw [hX.filled_eq]
    exact fun x hx => hx.elim
  · rw [comp_apply, hX.angle_tube _ _ (by rwa [RCLike.norm_conj]) (by rwa [RCLike.norm_conj]),
      RCLike.norm_conj, map_div₀, Complex.conj_conj, Complex.conj_ofReal]
  · rw [he' τ 1, ← hX.sheet_eq]
    ext x
    refine and_congr Iff.rfl ?_
    rw [comp_apply, ← map_one (starRingEnd ℂ), (starRingEnd ℂ).injective.eq_iff, map_one]

/-- **Every knot is the core of a tube at the exterior of a Seifert surface of least genus**, up to
a diffeomorphism of the sphere that keeps the orientation. -/
theorem exists_isSurfaceExterior_of_knot (K : Knot.Link (𝓡 3) SphereThree 1) :
    ∃ (k : Canon.Knot) (F : SeifertSurface k.1) (τ : Circle × ℂ → EuclideanSpace ℝ (Fin 3))
      (P : Piece SphereThree) (φ : SphereThree → ℂ) (L : Knot.Link (𝓡 3) SphereThree 1)
      (T : Knot.Tube L) (ψ : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree), IsSurfaceExterior F τ P φ ∧
      (∀ (t : ℝ) (w : ℂ), T 0 (t, w) = toSphereThree (τ (Circle.exp t, w))) ∧
      T.PreservesOrientation (Manifold.sphereOrientation 3) ∧
      Knot.IsSeifertSurface L (toSphereThree '' F.carrier) ∧
      Surface.IsOfType (toSphereThree '' F.carrier) (Knot.genus K) 1 0 ∧
      k.1.HasSeifertGenus (Knot.genus K) ∧ F.HasGenus (Knot.genus K) ∧
      (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) ψ ∧
      L.mapDiffeo ψ = K := by
  obtain ⟨k, hk⟩ := Knot.Link.exists_isotopic_toSphere K
  have hg : k.toPeriodOneKnot.1.HasSeifertGenus (Knot.genus K) := by
    rw [Knot.genus_eq_of_isotopic_sphere hk, Knot.genus_toSphere]
    exact hasSeifertGenus_genus k
  obtain ⟨F, hF⟩ := hg.1
  have hS := Knot.isOfType_stereoInv_image (Knot.isOfType_of_hasGenus F hF)
  have hF' := (Knot.isOrientedSpan_seifertSurface F).isSeifertSurface.toSphere
  rw [← Knot.toSphereThree_eq_stereoInv] at hS hF'
  obtain ⟨τ, P, φ, hX⟩ := exists_isSurfaceExterior F
  obtain ⟨L, T, hL, hT, h0, ho⟩ := exists_tube_of_isSurfaceExterior hX
  have hL' : k.toSphere.carrier = L.carrier := hL.symm ▸ k.sphereImage_toPeriodOne.symm
  have hLK : L.IsotopicB K ∨ L.reverse.IsotopicB K := by
    obtain ⟨l, rfl, -⟩ := L.exists_toSphere_eq fun i t h =>
      k.apply_three_ne_one_of_mem_carrier_toSphere (hL'.superset (L.apply_mem_carrier i t))
        (by rw [h]; simp [Knot.spherePole])
    rw [k.carrier_toSphere, l.carrier_toSphere] at hL'
    rw [← l.toSphere_reverse]
    exact (Knot.Link.unorientedEquivalent_iff.1 (l.unorientedEquivalent_of_carrier_eq k
      (Knot.stereoInv_injective.image_injective hL'.symm))).imp (fun h => h.toSphere.trans hk.symm)
      fun h => h.toSphere.trans hk.symm
  rcases hLK with h | h
  · obtain ⟨ψ, hψ, hψ0, hψ1⟩ := h.exists_diffeomorph_family_sphere
    exact ⟨_, F, τ, P, φ, L, T, ψ 1, hX, hT, ho, (Knot.isSeifertSurface_congr hL').1 hF', hS,
      hg, hF,
      (Manifold.sphereOrientation 3).preserves_of_diffeomorph_family ψ hψ hψ0 1, Knot.Link.ext hψ1⟩
  · obtain ⟨ψ, hψ, hψ0, hψ1⟩ := h.exists_diffeomorph_family_sphere
    exact ⟨_, F, _, P, _, _, T.rev, ψ 1, isSurfaceExterior_flip hX, fun t w => by
      rw [Knot.Tube.rev_apply, hT, Circle.exp_neg], ho.rev, (Knot.isSeifertSurface_congr
        (hL'.trans L.carrier_reverse.symm)).1 hF', hS, hg, hF,
      (Manifold.sphereOrientation 3).preserves_of_diffeomorph_family ψ hψ hψ0 1, Knot.Link.ext hψ1⟩

/-- **Every knot has a closure in which a Seifert surface of least genus is visible.** -/
theorem exists_isVisibleClosure (K : Knot.Link (𝓡 3) SphereThree 1) :
    ∃ (G : Sutured.KnotClosure K) (w : Set G.Y) (E : G.Y → ℂ),
      IsVisibleClosure G w E (Knot.genus K) := by
  obtain ⟨k, F, τ, P, φ, L, T, ψ, hX, hT, ho, hF, hS, hg, hFg, hψ, rfl⟩ :=
    exists_isSurfaceExterior_of_knot K
  have h := isVisibleClosure_seifertClosure hX hT ho hF hS hg hFg
  exact ⟨mapClosure _ hψ, _, _, h.map hψ⟩

/-- **Data for which a capped Seifert surface of least genus is odd.** -/
theorem exists_knotData_genus (L : Laws) (K : Knot.Link (𝓡 3) SphereThree 1) :
    ∃ D : KnotData K, IsOddSurface D.curve D.geometry.cappedDual (Knot.genus K + 1) := by
  obtain ⟨G, w, E, h⟩ := exists_isVisibleClosure K
  have h1 : {y | G.closure.dual y = 1} = G.closure.surface := ext fun y => G.closure.dual_eq_one y
  have hw : IsOddCurve G.closure w :=
    ⟨h.isOddSurface_dual.isTransverseCurve, h1 ▸ h.isOddSurface_dual.odd_ncard⟩
  have := connectedSpace_knotClosure G
  obtain ⟨a, ⟨d⟩⟩ := L.exists_data (.ofClosure G.closure hw.meetsOddly (isCircleMap_cappedDual G))
  exact ⟨⟨G, w, hw, h.disjoint_inclM, a, d, _, rfl⟩, h.isOddSurface_cappedDual⟩

end FurtherProofs.InstantonKnot

end
