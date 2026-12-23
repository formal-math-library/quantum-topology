/-
Dehn surgery on links: the proofs' version and the official one.
-/
import Canon.Bridge.Proofs.Hyperbolic.FigureEightSurgery
import Canon.Bridge.Proofs.Manifold.DehnFilling
import Canon.Lemmas.Manifold3.DehnSurgery
import Canon.Other.Proofs.Lemmas.Knot.CompanionTorus.TorusCurve
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.SamePieces

/-!
# Dehn surgery on links

`Canon.IsLinkSurgery` takes a family of embedded solid tori of a space and a slope, an isotopy class
of curves, on each of them; `Manifold3.IsDehnSurgery` takes a tubular neighbourhood of a link in a
3-manifold and a pair of integers for each component.  On the solid tori of a tubular neighbourhood
the two relations agree, the pair `(p, q)` standing for the class of the curve `p μ + q λ`.

## Main results

* `isTubeFamily_linkTubes`: the solid tori of a tubular neighbourhood.
* `isDehnSurgery_iff_isLinkSurgery`: the agreement, for coprime pairs.
* `isLinkSurgery_iff_exists_isDehnSurgery`: the agreement, for arbitrary slopes.
-/

noncomputable section

open Set Topology
open scoped Manifold

namespace Published3.Links.LinkSurgery

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {L : Knot.Link (𝓡 3) M n}

/-- The solid tori of a tubular neighbourhood of a link, read on `S¹ × D²`: the point `(e^{it}, w)`
of the `i`-th solid torus goes to `T i (t, w)`. -/
def linkTubes (T : Knot.Tube L) (i : Fin n) (x : Canon.SolidTorus) : M :=
  T.solidTorusMap i x.swap

/-- The solid tori of a tubular neighbourhood are a family of tubes in the sense of the proofs. -/
theorem isTubeFamily_linkTubes (T : Knot.Tube L) : Canon.IsTubeFamily (linkTubes T) where
  isTube := T.isTube_solidTorusMap
  disjoint i k h := (T.disjoint_range_solidTorusMap h).mono
    (range_comp_subset_range Prod.swap (T.solidTorusMap i))
    (range_comp_subset_range Prod.swap (T.solidTorusMap k))

/-- The exterior of the family of tubes is the exterior of the tubular neighbourhood. -/
theorem tubeExterior_linkTubes (T : Knot.Tube L) :
    Canon.tubeExterior (linkTubes T) = T.exterior := by
  refine congrArg compl (iUnion_congr fun i => Subset.antisymm ?_ ?_)
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨(Complex.arg (x.1 : ℂ), (x.2 : ℂ)), ⟨mem_univ _, mem_ball_zero_iff.2 hx⟩, rfl⟩
  · rintro _ ⟨⟨t, w⟩, ⟨-, hw⟩, rfl⟩
    exact ⟨(Circle.exp t, ⟨w, Metric.ball_subset_closedBall hw⟩), mem_ball_zero_iff.1 hw,
      T.solidTorusMap_exp i _ t⟩

/-- The boundary tori of a tubular neighbourhood, parametrised into its exterior. -/
def exteriorTorus (T : Knot.Tube L) (i : Fin n) : Canon.Torus → T.exterior :=
  Homeomorph.setCongr (tubeExterior_linkTubes T) ∘ (isTubeFamily_linkTubes T).boundaryTorus i

/-- A filling of the exterior in the sense of the proofs, along the boundary tori with the slopes of
coprime pairs, is an official Dehn surgery. -/
theorem isDehnSurgery_iff_isDehnFilling [SecondCountableTopology M] (T : Knot.Tube L)
    {p q : Fin n → ℤ} (hpq : ∀ i, IsCoprime (p i) (q i)) (W : Type*) [TopologicalSpace W] :
    Manifold3.IsDehnSurgery T p q W ↔ Canon.IsDehnFilling (exteriorTorus T)
      (fun i => Canon.Slope.ofCoprime (p i) (q i) (hpq i)) W := by
  have := L.t2Space
  have hrange : ∀ i, Subtype.val ⁻¹' T.boundaryTorus i = range (exteriorTorus T i) := fun i => by
    refine Subset.antisymm (fun x hx => ?_) ?_
    · obtain ⟨⟨t, w⟩, ⟨-, hw⟩, htw⟩ := hx
      exact ⟨(Circle.exp t, ⟨w, hw⟩), Subtype.ext ((T.solidTorusMap_exp i _ t).trans htw)⟩
    · rintro _ ⟨⟨z, w⟩, rfl⟩
      exact T.apply_mem_boundaryTorus_iff.2 ⟨rfl, Circle.norm_coe w⟩
  have hcurve : ∀ i u, (exteriorTorus T i (Canon.torusCurve (p i) (q i) u) : M) =
      Manifold3.tubeCurve T i (p i) (q i) u := fun i u => by
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective u
    show T.solidTorusMap i (⟨((Circle.exp θ ^ p i : Circle) : ℂ), _⟩, Circle.exp θ ^ q i) =
      T i (q i * Complex.arg (Circle.exp θ : ℂ), _)
    rw [T.apply_int_mul_arg_exp, ← Circle.exp_zsmul θ (q i), T.solidTorusMap_exp, zsmul_eq_mul]
  have he : ∀ i, IsEmbedding (exteriorTorus T i) := fun i =>
    (Homeomorph.setCongr _).isEmbedding.comp
      ((((isTubeFamily_linkTubes T).isTube i).isEmbedding.comp
        (Canon.SolidTorus.continuous_boundaryMap.isClosedEmbedding
          Canon.SolidTorus.boundaryMap_injective).isEmbedding).codRestrict _ _)
  rw [Manifold3.isDehnSurgery_iff_exists_via]
  constructor
  · rintro ⟨j, g, c, hc, hg⟩
    exact ⟨j, _, hg.isDehnFillingBy he hrange
      (fun i u => Subtype.ext ((hc i u).trans (hcurve i u).symm))
      fun i => Canon.Slope.ofCoprime_isRepresentedBy (hpq i) rfl⟩
  · rintro ⟨j, h, hf⟩
    obtain ⟨g, hg⟩ := hf.exists_isDehnFillingGluing
    exact ⟨j, g, _, hcurve, by rwa [funext hrange]⟩

/-- **Dehn surgeries agree.**  On the solid tori of a tubular neighbourhood of a link in a second
countable 3-manifold, the surgery of the proofs along the slopes `p μ + q λ` is the official Dehn
surgery with coefficients `p / q`. -/
theorem isDehnSurgery_iff_isLinkSurgery [SecondCountableTopology M] (T : Knot.Tube L)
    {p q : Fin n → ℤ} (hpq : ∀ i, IsCoprime (p i) (q i)) (W : Type*) [TopologicalSpace W] :
    Manifold3.IsDehnSurgery T p q W ↔
      Canon.IsLinkSurgery (linkTubes T) (fun i => Canon.Slope.ofCoprime (p i) (q i) (hpq i)) W := by
  rw [isDehnSurgery_iff_isDehnFilling T hpq]
  constructor
  · rintro ⟨j, h, hf⟩
    exact ⟨isTubeFamily_linkTubes T, _, h,
      hf.comp_homeomorph (Homeomorph.setCongr (tubeExterior_linkTubes T)).symm⟩
  · rintro ⟨_, j, h, hf⟩
    exact ⟨_, h, hf.comp_homeomorph (Homeomorph.setCongr (tubeExterior_linkTubes T))⟩

/-- Every surgery of the proofs on the solid tori of a tubular neighbourhood is an official Dehn
surgery: each slope is the class of a curve `p μ + q λ` with `p`, `q` coprime. -/
theorem isLinkSurgery_iff_exists_isDehnSurgery [SecondCountableTopology M] (T : Knot.Tube L)
    (s : Fin n → Canon.Slope) (W : Type*) [TopologicalSpace W] :
    Canon.IsLinkSurgery (linkTubes T) s W ↔
      ∃ (p q : Fin n → ℤ) (hpq : ∀ i, IsCoprime (p i) (q i)),
        (∀ i, s i = Canon.Slope.ofCoprime (p i) (q i) (hpq i)) ∧
          Manifold3.IsDehnSurgery T p q W := by
  constructor
  · intro h
    have hs : ∀ i, ∃ (p q : ℤ) (hpq : IsCoprime p q), s i = Canon.Slope.ofCoprime p q hpq := by
      intro i
      obtain ⟨⟨C, hC⟩, hCs⟩ := Quotient.exists_rep (s i)
      obtain ⟨p, q, hpq, hp⟩ := Canon.exists_areAmbientIsotopic_torusCurve hC
      exact ⟨p, q, hpq, hCs.symm.trans (Quotient.sound hp)⟩
    choose p q hpq hs using hs
    obtain rfl : s = _ := funext hs
    exact ⟨p, q, hpq, fun _ => rfl, (isDehnSurgery_iff_isLinkSurgery T hpq W).2 h⟩
  · rintro ⟨p, q, hpq, hs, h⟩
    obtain rfl : s = _ := funext hs
    exact (isDehnSurgery_iff_isLinkSurgery T hpq W).1 h

end Published3.Links.LinkSurgery
