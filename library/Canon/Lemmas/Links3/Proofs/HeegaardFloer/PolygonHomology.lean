import Canon.Lemmas.FloerAnalysis.Diag.ComplexOrientation
import Canon.Lemmas.HeegaardFloer.ComplexTransport
import Canon.Lemmas.Links3.HeegaardDiagram.PolygonComplex
import Canon.Lemmas.Links3.Proofs.Heegaard.PointedDiagram
import Canon.Lemmas.Links3.Proofs.HeegaardFloer.Domains
import Canon.Lemmas.Links3.Proofs.HeegaardFloer.EmptyPolygon

/-!
# The combinatorial complex of a nice Heegaard diagram

Some proofs count the empty embedded bigons and squares on their own systems of curves
`Canon.Floer.Heegaard.CurveSystem`, which lie on an oriented smooth surface.  The official complex
lives on a complex curve.  Every closed oriented smooth surface has a compatible complex structure,
and for each of them the counts, the differentials and the homologies are the same.

## Main definitions

* `Published3.Links.PolygonHomology.IsCompatible o`: the complex structure is compatible with the
  oriented smooth structure.
* `Published3.Links.PolygonHomology.IsDiagram o H`: the curves of `H` are those of a diagram.
* `Published3.Links.PolygonHomology.generatorEquiv`: the generators are the points of `T_α ∩ T_β`.

## Main results

* `Published3.Links.PolygonHomology.exists_isCompatible`: compatible complex structures exist.
* `Published3.Links.PolygonHomology.isEmptyEmbeddedPolygon_iff`: the same bigons and squares.
* `Published3.Links.PolygonHomology.boundaryCoeff_eq`: their numbers are the same.
* `Published3.Links.PolygonHomology.polygonBoundary_spanEquiv`: so are the differentials.
* `Published3.Links.PolygonHomology.nonempty_polygonHomology_equiv`: so are the homologies.
* `Published3.Links.PolygonHomology.nonempty_combinatorialHFHat_equiv`: the combinatorial hat
  homology of a nice admissible pointed diagram.
-/

open Set Function Topology Metric FloerAnalysis HeegaardFloer Published3.HeegaardDiagram
open Canon.Floer.Heegaard hiding IsPositiveChart
open Published3.Links.Heegaard Published3.Links.HeegaardChain Published3.Links.HeegaardDomains
open scoped Manifold ContDiff

noncomputable section

namespace Published3.Links.PolygonHomology

section Orientation

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X]
  [PreconnectedSpace X] {oc : Manifold.Orientation 𝓘(ℝ, ℂ) X}
  (hoc : ∀ x, oc.toFun x =
    (Complex.basisOneI.reindex (finCongr Complex.finrank_real_complex.symm)).orientation)

include hoc

/-- The charts of a Riemann surface in the plane keep the orientation. -/
theorem preservesAt_toPlane (x : X) :
    oc.PreservesAt (Manifold.Orientation.ofOther (wholeFrame X).orientation) (toPlane X) x := by
  refine Manifold.Orientation.preservesAt_of_basis_det_pos (n := 2) Complex.finrank_real_complex
    (by simp) Complex.basisOneI (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis (hoc x) rfl ?_
  rw [(hasMFDerivAt_toPlane x).mfderiv]
  have h : (fun i => Sutured.Nice.Frame.toPlane (Complex.basisOneI i)) =
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis := by
    funext i
    rw [Sutured.Nice.Frame.toPlane, ← Complex.toBasis_orthonormalBasisOneI,
      OrthonormalBasis.coe_toBasis, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
    exact Complex.orthonormalBasisOneI.repr_self i
  refine zero_lt_one.trans_eq (Eq.trans ?_ (congrArg
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.det h).symm)
  exact (Module.Basis.det_self _).symm

omit hoc

variable [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [IsManifold (𝓡 2) ∞ X]

/-- A complex structure on an oriented smooth surface is *compatible* with it when the identity is a
diffeomorphism from the surface to the complex curve and keeps the orientation. -/
def IsCompatible (o : Canon.ManifoldOrientation (𝓡 2) X) : Prop :=
  ∃ Φ : X ≃ₘ⟮𝓡 2, 𝓘(ℝ, ℂ)⟯ X, (∀ x, Φ x = x) ∧
    Canon.IsOrientationPreserving o (wholeFrame X).orientation (Φ.trans (toPlane X))

variable {o : Canon.ManifoldOrientation (𝓡 2) X}

include hoc

/-- The positive charts of an oriented smooth surface are those of a compatible complex curve. -/
theorem isPositiveChart_iff (h : IsCompatible o) {c : OpenPartialHomeomorph (univ : Set X) ℂ} :
    IsPositiveChart (Manifold.Orientation.ofOther o) c ↔ IsPositiveChart oc c := by
  obtain ⟨Φ, hid, hΦ⟩ := h
  have hd : ∀ x, MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℂ) Φ x := Φ.contMDiff.mdifferentiable (by simp)
  have hd' : ∀ x, MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡 2) Φ.symm x :=
    Φ.symm.contMDiff.mdifferentiable (by simp)
  have hp : ∀ x, (Manifold.Orientation.ofOther o).PreservesAt oc Φ x := fun x =>
    Manifold.Orientation.PreservesAt.of_comp_left (preservesAt_toPlane hoc (Φ x))
      ((Manifold.Orientation.preserves_ofOther_iff _ _ _).2 hΦ x)
      ((toPlane X).contMDiff.mdifferentiable (by simp) _) (hd x)
  set f : EuclideanSpace ℝ (Fin 2) → X :=
    fun v => (c.symm (Complex.orthonormalBasisOneI.repr.symm v) : X) with hf
  have hΦf : Φ ∘ f = f := funext fun v => hid _
  constructor
  · intro h
    have h' := (hp (f 0)).comp h (hd _) (Virtual.mdifferentiableAt_of_preservesAt h)
    rwa [hΦf] at h'
  · intro h
    have hfd : MDifferentiableAt (𝓡 2) (𝓡 2) f 0 := by
      have h1 := (hd' (f 0)).comp 0 (Virtual.mdifferentiableAt_of_preservesAt h)
      have h2 : Φ.symm ∘ f = f := by
        conv_lhs => rw [← hΦf]
        exact funext fun v => Φ.symm_apply_apply _
      exact h2 ▸ h1
    exact Manifold.Orientation.PreservesAt.of_comp_left (hp (f 0)) (hΦf.symm ▸ h) (hd _) hfd

/-- The boundary of the `α`-part of the boundary of a 2-chain is the same on an oriented smooth
surface and on a compatible complex curve. -/
theorem alphaBoundary_ofOther (h : IsCompatible o) {d : ℕ} {a b : Fin d → Set X}
    (φ : TwoChain a b) (p : X) :
    φ.alphaBoundary (Manifold.Orientation.ofOther o) p = φ.alphaBoundary oc p := by
  have he : IsPositiveChart (Manifold.Orientation.ofOther o) = IsPositiveChart oc :=
    funext fun c => propext (isPositiveChart_iff hoc h)
  rw [TwoChain.alphaBoundary, TwoChain.alphaBoundary, he]

end Orientation

/-- Every closed connected oriented smooth surface has a compatible complex structure. -/
theorem exists_isCompatible {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [PreconnectedSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [IsManifold (𝓡 2) ∞ X]
    (o : Canon.ManifoldOrientation (𝓡 2) X) :
    ∃ (_ : ChartedSpace ℂ X) (_ : RiemannSurface X), IsCompatible o := by
  obtain ⟨cs, hR, Φ, hid, hΦ⟩ := exists_riemannSurface o
  exact ⟨cs, hR, Φ.trans (toPlane X).symm, hid, hΦ⟩

section Chains

variable {X : Type*} [TopologicalSpace X] {m k : ℕ} {H : CurveSystem X m k}

/-- The unordered tuple of the points of a generator lies on both tori. -/
theorem mk_point_mem (x : H.Generator) :
    (SymmetricProductSpace.mk x.point : SymmetricProductSpace X m) ∈
      torus H.alpha ∩ torus H.beta := by
  obtain ⟨σ, hσ⟩ := x.exists_perm
  refine ⟨⟨x.point, fun i => (hσ i).1, rfl⟩, x.point ∘ σ.symm, fun i => ?_,
    (SymmetricProductSpace.mk_eq_mk_iff _ _).2 ⟨σ, ?_⟩⟩
  · have := (hσ (σ.symm i)).2
    rwa [σ.apply_symm_apply] at this
  · funext i
    simp

/-- **Generators.** When the `α`-curves are disjoint, the generators of a system of curves are the
points of `T_α ∩ T_β`. -/
def generatorEquiv (hα : Pairwise (Disjoint on H.alpha)) :
    H.Generator ≃ ↥(torus H.alpha ∩ torus H.beta) :=
  Equiv.ofBijective (fun x => ⟨_, mk_point_mem x⟩) <| by
  constructor
  · intro x y h
    obtain ⟨σ, hσ⟩ := (SymmetricProductSpace.mk_eq_mk_iff _ _).1 (congrArg Subtype.val h)
    obtain ⟨_, hx⟩ := x.exists_perm
    obtain ⟨_, hy⟩ := y.exists_perm
    refine CurveSystem.Generator.ext (funext fun i => ?_)
    have hi : σ i = i := by
      by_contra hne
      refine Set.disjoint_left.1 (hα hne) (hx (σ i)).1 ?_
      have := (hy i).1
      rwa [hσ] at this
    rw [hσ, comp_apply, hi]
  · rintro ⟨_, ⟨p, hp, rfl⟩, q, hq, hqp⟩
    obtain ⟨σ, rfl⟩ := (SymmetricProductSpace.mk_eq_mk_iff _ _).1 hqp
    exact ⟨⟨q ∘ σ, σ, fun i => ⟨hp i, hq (σ i)⟩⟩, rfl⟩

/-- The points of the tuple of a generator are its points. -/
theorem mem_points_generatorEquiv (hα : Pairwise (Disjoint on H.alpha)) {x : H.Generator} {p : X} :
    p ∈ SymmetricProductSpace.points (generatorEquiv hα x).1 ↔ ∃ i, x.point i = p :=
  SymmetricProductSpace.mem_points_mk

/-- The coefficients of a chain are the multiplicities of the 2-chain. -/
theorem forall_coeff_iff {φ : TwoChain H.alpha H.beta} :
    (∀ R, chainHom H φ R = 0 ∨ chainHom H φ R = 1) ↔
      ∀ p ∈ offCurves H.alpha H.beta, φ.multiplicity p = 0 ∨ φ.multiplicity p = 1 := by
  have key : ∀ (p : X) (hp : p ∈ H.complement),
      φ.multiplicity p = chainHom H φ (ConnectedComponents.mk ⟨p, hp⟩) := fun p hp => by
    rw [← mult_chainHom, CurveSystem.mult, dif_pos hp]
  refine ⟨fun h p hp => key p hp ▸ h _, fun h R => ?_⟩
  obtain ⟨⟨p, hp⟩, rfl⟩ := ConnectedComponents.surjective_coe R
  exact key p hp ▸ h p hp

/-- The support of a chain with coefficients zero and one. -/
theorem support_chainHom {φ : TwoChain H.alpha H.beta}
    (h01 : ∀ p ∈ offCurves H.alpha H.beta, φ.multiplicity p = 0 ∨ φ.multiplicity p = 1) :
    H.support (chainHom H φ) = closure {p ∈ offCurves H.alpha H.beta | φ.multiplicity p = 1} := by
  refine congrArg closure (ext fun z => ?_)
  simp only [mem_ofPred_eq, mult_chainHom]
  refine ⟨fun hz => ?_, fun hz => hz.2 ▸ one_ne_zero⟩
  have hz' : z ∈ offCurves H.alpha H.beta := by_contra fun h => hz (φ.multiplicity_of_notMem h)
  exact ⟨hz', (h01 z hz').resolve_left hz⟩

/-- A set is an embedded closed disc of the plane when it is homeomorphic to the closed unit disc of
the complex numbers. -/
theorem exists_isEmbedding_iff {D : Set X} :
    (∃ e : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 → X, IsEmbedding e ∧ range e = D) ↔
      Nonempty (D ≃ₜ closedBall (0 : ℂ) 1) := by
  let L : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    Complex.orthonormalBasisOneI.repr.toHomeomorph.subtype fun z => by simp
  constructor
  · rintro ⟨e, he, rfl⟩
    exact ⟨he.toHomeomorph.symm.trans L.symm⟩
  · rintro ⟨Φ⟩
    refine ⟨fun z => Φ.symm (L.symm z),
      IsEmbedding.subtypeVal.comp (L.symm.trans Φ.symm).isEmbedding, ?_⟩
    refine (range_comp Subtype.val (L.symm.trans Φ.symm)).trans ?_
    rw [(L.symm.trans Φ.symm).surjective.range_eq, image_univ, Subtype.range_coe]

variable [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [IsManifold (𝓡 2) ∞ X]
  {o : Canon.ManifoldOrientation (𝓡 2) X}

/-- A chain with coefficients zero and one has `n` vertices, with corner sum one at each of them,
exactly when its point measure is one quarter at `n` crossings and three quarters at none. -/
theorem vertices_iff (hH : H.IsTransverse o) {φ : TwoChain H.alpha H.beta}
    (h01 : ∀ p ∈ offCurves H.alpha H.beta, φ.multiplicity p = 0 ∨ φ.multiplicity p = 1) (n : ℕ) :
    ((H.vertices o (chainHom H φ)).Finite ∧ (H.vertices o (chainHom H φ)).ncard = n ∧
      ∀ p ∈ H.vertices o (chainHom H φ), H.cornerSum o (chainHom H φ) p = 1) ↔
    {p | IsCrossing H.alpha H.beta p ∧
      pointMeasureAt H.alpha H.beta φ.multiplicity p = 1 / 4}.encard = n ∧
    ∀ p, IsCrossing H.alpha H.beta p → pointMeasureAt H.alpha H.beta φ.multiplicity p ≠ 3 / 4 := by
  have hcr : ∀ p, IsCrossing H.alpha H.beta p ↔ p ∈ H.crossings := fun p =>
    ⟨mem_intersectionPoints_of_isCrossing, fun hp => ⟨_, isCrossingChart_discChart (hH p hp).some⟩⟩
  have hm : ∀ p, pointMeasureAt H.alpha H.beta φ.multiplicity p =
      H.cornerSum o (chainHom H φ) p / 4 := fun p => by
    rw [cornerSum_eq_four_mul_pointMeasureAt hH]
    ring
  have h4 : ∀ p ∈ H.crossings, 0 ≤ H.cornerSum o (chainHom H φ) p ∧
      H.cornerSum o (chainHom H φ) p ≤ 4 := fun p hp => by
    obtain ⟨c⟩ := hH p hp
    have hq : ∀ q, 0 ≤ H.quadrantMult o c (chainHom H φ) q ∧
        H.quadrantMult o c (chainHom H φ) q ≤ 1 := fun q => by
      rw [CurveSystem.quadrantMult, mult_chainHom]
      by_cases hz : c.chart.symm (CurveSystem.quadrant q) ∈ offCurves H.alpha H.beta
      · rcases h01 _ hz with h | h <;> simp [h]
      · simp [φ.multiplicity_of_notMem hz]
    rw [CurveSystem.cornerSum_eq c, Fin.sum_univ_four]
    constructor <;> linarith [hq 0, hq 1, hq 2, hq 3]
  have h1 : ∀ p, pointMeasureAt H.alpha H.beta φ.multiplicity p = 1 / 4 ↔
      H.cornerSum o (chainHom H φ) p = 1 := fun p => by
    rw [hm, div_left_inj' four_ne_zero]
    norm_cast
  have h3 : ∀ p, pointMeasureAt H.alpha H.beta φ.multiplicity p = 3 / 4 ↔
      H.cornerSum o (chainHom H φ) p = 3 := fun p => by
    rw [hm, div_left_inj' four_ne_zero]
    norm_cast
  have hA : (∀ p ∈ H.vertices o (chainHom H φ), H.cornerSum o (chainHom H φ) p = 1) →
      {p | IsCrossing H.alpha H.beta p ∧
        pointMeasureAt H.alpha H.beta φ.multiplicity p = 1 / 4} = H.vertices o (chainHom H φ) :=
    fun hone => ext fun p => ⟨fun hp => ⟨(hcr p).1 hp.1, (h1 p).1 hp.2 ▸ odd_one⟩,
      fun hp => ⟨(hcr p).2 hp.1, (h1 p).2 (hone p hp)⟩⟩
  constructor
  · rintro ⟨hfin, rfl, hone⟩
    refine ⟨by rw [hA hone, hfin.cast_ncard_eq], fun p hp h => ?_⟩
    have h' := hone p ⟨(hcr p).1 hp, (h3 p).1 h ▸ by decide⟩
    rw [(h3 p).1 h] at h'
    exact absurd h' (by decide)
  · rintro ⟨hcard, hno⟩
    have hone : ∀ p ∈ H.vertices o (chainHom H φ), H.cornerSum o (chainHom H φ) p = 1 := by
      rintro p ⟨hp, j, hj⟩
      have h := h4 p hp
      have h' : H.cornerSum o (chainHom H φ) p ≠ 3 := fun h => hno p ((hcr p).2 hp) ((h3 p).2 h)
      omega
    rw [hA hone] at hcard
    exact ⟨finite_of_encard_eq_coe hcard, by rw [ncard, hcard]; rfl, hone⟩

end Chains

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  [IsManifold (𝓡 2) ∞ X] {m k : ℕ}

/-- The conditions on the curves and basepoints of a Heegaard diagram: the `α`-curves are disjoint
smoothly embedded circles, and so are the `β`-curves, the two families cross transversally, and the
basepoints are off the curves. -/
structure IsDiagram (o : Canon.ManifoldOrientation (𝓡 2) X) (H : CurveSystem X m k) : Prop where
  alpha_circle : ∀ i, ∃ f : Circle → X,
    Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ f ∧ range f = H.alpha i
  beta_circle : ∀ i, ∃ f : Circle → X,
    Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ f ∧ range f = H.beta i
  alpha_disjoint : Pairwise (Disjoint on H.alpha)
  beta_disjoint : Pairwise (Disjoint on H.beta)
  isTransverse : H.IsTransverse o
  base_mem_complement : ∀ i, H.base i ∈ H.complement

variable {o : Canon.ManifoldOrientation (𝓡 2) X} {H : CurveSystem X m k}

/-- There are finitely many regions. -/
theorem IsDiagram.finite_region [T2Space X] [CompactSpace X] (h : IsDiagram o H) :
    Finite H.Region :=
  CurveSystem.finite_region
    (fun i => by
      obtain ⟨f, hf, hr⟩ := h.alpha_circle i
      exact hr ▸ CurveSystem.isSliceCircle_range hf)
    (fun i => by
      obtain ⟨f, hf, hr⟩ := h.beta_circle i
      exact hr ▸ CurveSystem.isSliceCircle_range hf)
    h.isTransverse h.alpha_disjoint h.beta_disjoint

variable [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X] [PreconnectedSpace X]

/-- On a compatible complex curve the two families are crossing families of closed curves. -/
theorem IsDiagram.exists_curvePair (h : IsDiagram o H) (hX : IsCompatible o) :
    ∃ P : Cells.CurvePair X m, P.circles false = H.alpha ∧ P.circles true = H.beta := by
  obtain ⟨Φ, hid, hΦ⟩ := hX
  choose a ha har using h.alpha_circle
  choose b hb hbr using h.beta_circle
  have hr : ∀ f : Circle → X, range (Φ ∘ f) = range f := fun f => by
    rw [show Φ ∘ f = f from funext fun z => hid _]
  have hA : CurveFamily.IsCurveFamily fun i => Φ ∘ a i :=
    TorusChart.isCurveFamily (fun i => isSmoothEmbedding_comp Φ (ha i)) fun i j hij => by
      simpa only [hr, har] using h.alpha_disjoint hij
  have hB : CurveFamily.IsCurveFamily fun i => Φ ∘ b i :=
    TorusChart.isCurveFamily (fun i => isSmoothEmbedding_comp Φ (hb i)) fun i j hij => by
      simpa only [hr, hbr] using h.beta_disjoint hij
  have himg : ∀ A : Set X, (Φ.trans (toPlane X)) '' A = A := fun A =>
    (image_congr fun x _ => hid x).trans (image_id A)
  let c : CurveSystem (wholeFrame X).Closed m k := H
  have hc : c.IsTransverse (wholeFrame X).orientation :=
    isTransverse_map h.isTransverse hΦ (himg _) (himg _)
  refine ⟨⟨fun f => bif f then fun i => Φ ∘ b i else fun i => Φ ∘ a i, ?_, ?_⟩, ?_, ?_⟩
  · rintro (_ | _)
    exacts [hA, hB]
  · exact MOV.crosses_symm (Sutured.Nice.crosses_of_isTransverse (F := wholeFrame X) hc hB hA
      (fun i => (hr _).trans_subset ((hbr i).trans_subset (subset_iUnion c.beta i)))
      fun i => (hr _).trans_subset ((har i).trans_subset (subset_iUnion c.alpha i)))
  · exact funext fun i => (hr _).trans (har i)
  · exact funext fun i => (hr _).trans (hbr i)

/-- **Empty embedded bigons and squares.** On a compatible complex curve the empty embedded bigons
and squares of the proofs are the official ones. -/
theorem isEmptyEmbeddedPolygon_iff (h : IsDiagram o H) (hX : IsCompatible o) {n : ℕ}
    (hn : n = 1 ∨ n = 2) (x y : H.Generator) (φ : TwoChain H.alpha H.beta) :
    H.IsEmptyEmbeddedPolygon o n x y (chainHom H φ) ↔
      IsEmptyPolygon H.alpha H.beta H.base n (generatorEquiv h.alpha_disjoint x).1
        (generatorEquiv h.alpha_disjoint y).1 φ.multiplicity := by
  obtain ⟨oc, hoc⟩ := Diag.exists_complexPositive_orientation X
  obtain ⟨P, hPa, hPb⟩ := h.exists_curvePair hX
  rw [isEmptyPolygon_iff hoc hPa hPb hn h.base_mem_complement (Subtype.coe_prop _)
    (Subtype.coe_prop _)]
  have hdom : H.IsBasepointFreeDomain o x y (chainHom H φ) ↔
      φ ∈ domains oc H.alpha H.beta H.base (generatorEquiv h.alpha_disjoint x).1
        (generatorEquiv h.alpha_disjoint y).1 := by
    rw [isBasepointFreeDomain_iff h.isTransverse h.alpha_disjoint]
    simp only [domains, alphaBoundary_ofOther hoc hX]
    rfl
  have hin : ∀ D : Set X, (∀ i, x.point i ∉ interior D ∧ y.point i ∉ interior D) ↔
      ∀ p, p ∈ SymmetricProductSpace.points (generatorEquiv h.alpha_disjoint x).1 ∨
        p ∈ SymmetricProductSpace.points (generatorEquiv h.alpha_disjoint y).1 →
          p ∉ interior D := fun D => by
    simp only [mem_points_generatorEquiv]
    constructor
    · rintro hD p (⟨i, rfl⟩ | ⟨i, rfl⟩)
      exacts [(hD i).1, (hD i).2]
    · exact fun hD i => ⟨hD _ (Or.inl ⟨i, rfl⟩), hD _ (Or.inr ⟨i, rfl⟩)⟩
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩
    have h01 := forall_coeff_iff.1 h2
    rw [support_chainHom h01] at h3 h7
    obtain ⟨h8, h9⟩ := (vertices_iff h.isTransverse h01 (2 * n)).1 ⟨h4, h5, h6⟩
    exact ⟨hdom.1 h1, h01, exists_isEmbedding_iff.1 h3, h8, h9, (hin _).1 h7⟩
  · rintro ⟨h1, h01, h3, h8, h9, h7⟩
    obtain ⟨h4, h5, h6⟩ := (vertices_iff h.isTransverse h01 (2 * n)).2 ⟨h8, h9⟩
    refine ⟨hdom.2 h1, forall_coeff_iff.2 h01, ?_, h4, h5, h6, ?_⟩
    · rw [support_chainHom h01]
      exact exists_isEmbedding_iff.2 h3
    · rw [support_chainHom h01]
      exact (hin _).2 h7

/-- **The number of bigons and squares.** On a compatible complex curve the coefficients of the
differential of the proofs are the official ones. -/
theorem boundaryCoeff_eq (h : IsDiagram o H) (hX : IsCompatible o) (x y : H.Generator) :
    H.boundaryCoeff o x y = HeegaardDiagram.polygonCount H.alpha H.beta H.base
      (generatorEquiv h.alpha_disjoint x).1 (generatorEquiv h.alpha_disjoint y).1 := by
  have := h.finite_region
  rw [CurveSystem.boundaryCoeff, HeegaardDiagram.polygonCount, ← Nat.card_coe_set_eq]
  refine congrArg Nat.cast (Nat.card_congr ((chainEquiv H).toEquiv.subtypeEquiv fun φ => ?_)).symm
  exact (or_congr (isEmptyEmbeddedPolygon_iff h hX (Or.inl rfl) x y φ)
    (isEmptyEmbeddedPolygon_iff h hX (Or.inr rfl) x y φ)).symm

omit [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X] [PreconnectedSpace X] in
/-- The vector spaces spanned by the generators. -/
def spanEquiv [Finite H.Generator] (h : IsDiagram o H) :
    (H.Generator → ZMod 2) ≃ₗ[ZMod 2] (↥(torus H.alpha ∩ torus H.beta) →₀ ZMod 2) :=
  (Finsupp.linearEquivFunOnFinite (ZMod 2) (ZMod 2) H.Generator).symm ≪≫ₗ
    Finsupp.domLCongr (generatorEquiv h.alpha_disjoint)

variable [Fintype H.Generator]

/-- **The differential.** On a compatible complex curve the differential of the proofs is the
official one. -/
theorem polygonBoundary_spanEquiv (h : IsDiagram o H) (hX : IsCompatible o)
    (v : H.Generator → ZMod 2) :
    polygonBoundary H.alpha H.beta H.base (spanEquiv h v) =
      spanEquiv h (H.polygonBoundary o v) := by
  classical
  have := Finite.of_equiv _ (generatorEquiv h.alpha_disjoint)
  refine LinearMap.congr_fun (f := (polygonBoundary H.alpha H.beta H.base).comp
    (spanEquiv h).toLinearMap) (g := (spanEquiv h).toLinearMap.comp (H.polygonBoundary o))
    ((Pi.basisFun (ZMod 2) H.Generator).ext fun x => Finsupp.ext fun y => ?_) v
  obtain ⟨y, rfl⟩ := (generatorEquiv h.alpha_disjoint).surjective y
  have hx : spanEquiv h (Pi.single x 1) = Finsupp.single (generatorEquiv h.alpha_disjoint x) 1 := by
    simp [spanEquiv]
  have hy : ∀ v, spanEquiv h v (generatorEquiv h.alpha_disjoint y) = v y := fun v => by
    simp [spanEquiv]
  simp [hx, hy, polygonBoundary_single_apply, CurveSystem.polygonBoundary, boundaryCoeff_eq h hX]

/-- **The homology.** On a compatible complex curve the kernel of the differential of the proofs
modulo its image is the official combinatorial homology. -/
theorem nonempty_polygonHomology_equiv (h : IsDiagram o H) (hX : IsCompatible o) :
    Nonempty (H.polygonHomology o ≃ₗ[ZMod 2] polygonHomology H.alpha H.beta H.base) :=
  ComplexTransport.nonempty_differentialHomology_equiv (spanEquiv h)
    (polygonBoundary_spanEquiv h hX)

section Pointed

attribute [local instance] PointedHeegaardDiagram.topologicalSpace
  PointedHeegaardDiagram.compactSpace PointedHeegaardDiagram.t2Space
  PointedHeegaardDiagram.chartedSpace PointedHeegaardDiagram.isManifold

/-- The surface of a pointed Heegaard diagram is connected. -/
theorem preconnectedSpace_surface (H : PointedHeegaardDiagram) : PreconnectedSpace H.surface :=
  H.isSurfaceOfGenus.connectedSpace.toPreconnectedSpace

attribute [local instance] preconnectedSpace_surface

/-- The curves and basepoints of a pointed Heegaard diagram satisfy the conditions. -/
theorem isDiagram_curves (H : PointedHeegaardDiagram) : IsDiagram H.orientation H.curves :=
  ⟨H.alpha_circle, H.beta_circle, H.alpha_disjoint, H.beta_disjoint, H.isTransverse,
    H.base_mem_complement⟩

/-- **The combinatorial hat homology.** For every complex structure compatible with the surface of a
nice admissible pointed Heegaard diagram, the combinatorial hat homology of the proofs is the
official one. -/
theorem nonempty_combinatorialHFHat_equiv (H : PointedHeegaardDiagram) [ChartedSpace ℂ H.surface]
    [RiemannSurface H.surface] (hX : IsCompatible H.orientation) (hn : H.IsNice)
    (ha : H.IsAdmissible) :
    Nonempty (H.combinatorialHFHat hn ha ≃ₗ[ZMod 2]
      polygonHomology H.curves.alpha H.curves.beta H.curves.base) :=
  nonempty_polygonHomology_equiv (isDiagram_curves H) hX

end Pointed

end Published3.Links.PolygonHomology
