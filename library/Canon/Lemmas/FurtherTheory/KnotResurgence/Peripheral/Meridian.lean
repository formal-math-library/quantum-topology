/-
The class of a meridian loop of a knot exterior.
-/
import Canon.KnotResurgence.TriangulationDatum
import Canon.Lemmas.FurtherTheory.KnotResurgence.Peripheral.ChordDisplacement
import Canon.Lemmas.Knot.TubeExteriorBoundary

/-!
# Meridian loops

In a triangulation of a knot exterior with torus cusps the truncation surface lies on the boundary
torus of the tube: the collar makes its points boundary points.  The disc coordinate of that torus
is then a map of the surface to the circle, and it has degree `±1` on a meridian loop.

## Main results

* `SpineCalculus.Peripheral.truncationSurface_subset_boundary`: surface points are boundary points.
* `SpineCalculus.Peripheral.exists_functional_meridian`: a functional that is `±1` on the class.
-/

noncomputable section

open TuraevViro TuraevViro.GluedTetrahedra TuraevViro.GluedTetrahedra.CuspLoop
open Set Topology
open scoped Manifold unitInterval

namespace SpineCalculus.Peripheral

/-- Scaling the half-open unit interval onto the parameters of the collar. -/
def heightHomeomorph : {s : I | (s : ℝ) < 1} ≃ₜ Ico (0 : ℝ) (1 / 6) where
  toFun s := ⟨(s : ℝ) / 6, div_nonneg s.1.2.1 (by norm_num), by
    linarith [show ((s.1 : I) : ℝ) < 1 from s.2]⟩
  invFun s := ⟨⟨6 * (s : ℝ), by linarith [s.2.1], by linarith [s.2.2]⟩, by
    show 6 * (s : ℝ) < 1
    linarith [s.2.2]⟩
  left_inv s := Subtype.ext (Subtype.ext (by simp; ring))
  right_inv s := Subtype.ext (by simp)
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- **Points of the truncation surface are boundary points** when the cusps are tori. -/
theorem truncationSurface_subset_boundary {M : Type*} [TopologicalSpace M]
    {T : GluedTetrahedra M} (hT : T.IsTorusCusped) :
    T.truncationSurface ⊆ TopManifold.boundary 3 M := by
  intro y hy
  have := t2Space T
  rw [← iUnion_cuspTorus hT.1.1, mem_iUnion] at hy
  obtain ⟨h, hyh⟩ := hy
  obtain ⟨e⟩ := nonempty_homeomorph_cuspTorus hT h
  have hsub : T.cuspTorus h ⊆ T.truncationSurface :=
    (iUnion_cuspTorus hT.1.1).subset.trans' (subset_iUnion _ h)
  have hopen : IsOpen (range (inclusion hsub)) := by
    have hc : range (inclusion hsub) =
        (Subtype.val ⁻¹' ⋃ k : {k // k ≠ h}, T.cuspTorus k.1)ᶜ := by
      rw [range_inclusion]
      refine Set.ext fun z => ⟨fun hz hz' => ?_, fun hz => ?_⟩
      · obtain ⟨k, hk⟩ := mem_iUnion.1 hz'
        exact disjoint_left.1 (pairwise_disjoint_cuspTorus hT.1.1 k.2) hk hz
      · obtain ⟨k, hk⟩ := mem_iUnion.1 ((iUnion_cuspTorus hT.1.1).symm.subset z.2)
        rcases eq_or_ne k h with rfl | hk'
        · exact hk
        · exact absurd (mem_iUnion.2 ⟨⟨k, hk'⟩, hk⟩) hz
    rw [hc]
    exact ((isClosed_iUnion_of_finite fun k : {k // k ≠ h} =>
      isClosed_cuspTorus hT.1.1 k.1).preimage continuous_subtype_val).isOpen_compl
  have hincl : IsOpenEmbedding (inclusion hsub) :=
    ⟨IsEmbedding.inclusion hsub, hopen⟩
  let V : Set ((Circle × Circle) × I) := {q | (q.2 : ℝ) < 1}
  have hV : IsOpen V := isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const
  let g : V ≃ₜ T.cuspTorus h × Ico (0 : ℝ) (1 / 6) :=
    { toFun := fun q => (e.symm q.1.1, heightHomeomorph ⟨q.1.2, q.2⟩)
      invFun := fun q => ⟨(e q.1, (heightHomeomorph.symm q.2).1), (heightHomeomorph.symm q.2).2⟩
      left_inv := fun q => by
        refine Subtype.ext (Prod.ext (e.apply_symm_apply _) ?_)
        exact congrArg Subtype.val (heightHomeomorph.symm_apply_apply _)
      right_inv := fun q => Prod.ext (e.symm_apply_apply _) (heightHomeomorph.apply_symm_apply _)
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let j : V → M := collar hT.1.1 ∘ Prod.map (inclusion hsub) id ∘ g
  have hj : IsOpenEmbedding j := (isOpenEmbedding_collar hT.1.1).comp
    ((hincl.prodMap IsOpenEmbedding.id).comp g.isOpenEmbedding)
  let q₀ : V := ⟨(e ⟨y, hyh⟩, 0), show ((0 : I) : ℝ) < 1 by norm_num⟩
  have hq : j q₀ = y := by
    have hpair : Prod.map (inclusion hsub) id (g q₀) =
        (⟨y, hsub hyh⟩, ⟨0, le_rfl, by norm_num⟩) := by
      refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
      · show ((e.symm (e ⟨y, hyh⟩) : T.cuspTorus h) : M) = y
        rw [e.symm_apply_apply]
      · show ((0 : I) : ℝ) / 6 = 0
        simp
    show collar hT.1.1 (Prod.map (inclusion hsub) id (g q₀)) = y
    rw [hpair, collar_zero]
  rw [← hq, TopManifold.mem_boundary_iff_of_isOpenEmbedding hj,
    TopManifold.boundary_subtype_of_isOpen hV]
  show (q₀ : (Circle × Circle) × I) ∈ TopManifold.boundary 3 ((Circle × Circle) × I)
  rw [TopManifold.boundary_torus_prod_unitInterval]
  exact Or.inl rfl

variable {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  (N : Knot.Tube K) {T : GluedTetrahedra ↥N.exterior}

/-- **A meridian loop has a primitive class**: some functional is `±1` on it. -/
theorem exists_functional_meridian (hT : T.IsTorusCusped) {L : T.CuspLoop}
    (hmer : N.IsMeridianLoop T L) {μ : C(Circle, ↥N.exterior)} (hL : L.Represents μ) :
    ∃ φ : T.PeripheralHomology →+ ℤ, φ (loopClass L) = 1 ∨ φ (loopClass L) = -1 := by
  obtain ⟨P, γ, c, hγ, hc, ⟨H⟩⟩ := exists_realization_of_represents hL
  have hcT : ∀ θ, ∃ k, c θ ∈ T.cuspTorus k := fun θ => by simpa using H.prop 0 θ
  have hcmem : ∀ θ, c θ ∈ T.truncationSurface := fun θ => by
    obtain ⟨k, hk⟩ := hcT θ
    exact iUnion_cuspTorus hT.1.1 ▸ mem_iUnion.2 ⟨k, hk⟩
  -- the disc coordinate on the surface
  let B : Set (Metric.closedBall (0 : ℂ) 1 × Circle) := {x | ‖(x.1 : ℂ)‖ = 1}
  let F : B ≃ₜ N.boundaryTorus 0 :=
    ((N.isClosedEmbedding_solidTorusMap 0).isEmbedding.homeomorphImage B).trans
      (Homeomorph.setCongr (N.solidTorusMap_image_sphere 0))
  have hF : ∀ x : B, (F x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
      N.solidTorusMap 0 x.1 := fun _ => rfl
  have hS : ∀ y : T.truncationSurface, ((y : ↥N.exterior) :
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈ N.boundaryTorus 0 := fun y => by
    have h := truncationSurface_subset_boundary hT y.2
    rwa [N.boundary_exterior_knot] at h
  let disc : C(B, Circle) := ⟨fun x => ⟨(x.1.1 : ℂ), mem_sphere_zero_iff_norm.2 x.2⟩, by fun_prop⟩
  let ℓ : C(T.truncationSurface, Circle) :=
    disc.comp ((F.symm : C(N.boundaryTorus 0, B)).comp
      ⟨fun y => ⟨_, hS y⟩, Continuous.subtype_mk (by fun_prop) _⟩)
  have hℓ : ∀ (y : T.truncationSurface) (a b : ℝ),
      ((y : ↥N.exterior) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
        N 0 (a, Complex.exp (b * Complex.I)) → ℓ y = Circle.exp b := by
    intro y a b hy
    set x := F.symm ⟨_, hS y⟩ with hx
    have h1 : N 0 (Complex.arg (x.1.2 : ℂ), (x.1.1 : ℂ)) = N 0
        (a, Complex.exp (b * Complex.I)) := by
      rw [← hy]
      show N.solidTorusMap 0 x.1 = _
      rw [← hF, hx, F.apply_symm_apply]
    refine Circle.ext ?_
    show (x.1.1 : ℂ) = _
    rw [N.disc_eq_of_apply_eq h1, Circle.coe_exp]
  obtain ⟨φ, hφ⟩ := exists_functional_degree hT.1 ℓ
  refine ⟨φ, ?_⟩
  rw [hφ L γ c hγ hc hcmem]
  -- the degree is the winding
  obtain ⟨x', γ', hγ', hw⟩ := hmer
  have key : ∀ (a b : C(I, ℝ)) (p : ℤ), b 1 - b 0 = p * (2 * Real.pi) →
      (∀ s, (γ' s : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
        N 0 (a s, Complex.exp (b s * Complex.I))) →
      Circle.degree (ℓ.comp ⟨_, c.continuous.subtype_mk hcmem⟩) = p := by
    intro a b p hb hγb
    obtain ⟨G, hG⟩ := Circle.exists_lift (ℓ.comp ⟨_, c.continuous.subtype_mk hcmem⟩)
    refine Circle.degree_eq_of_lift G.continuous hG (t := 0) ?_
    have h := lift_sub_eq_of_isSimpleRealization hT.1.1 ℓ hγ hγ'
      ⟨fun s : I => G (2 * Real.pi * s), by fun_prop⟩ b
      (fun s hs => by
        show Circle.exp (G (2 * Real.pi * s)) = _
        rw [hG]
        exact congrArg ℓ (Subtype.ext (hc s)))
      fun s _ => (hℓ _ (a s) (b s) (hγb s)).symm
    simp only [ContinuousMap.coe_mk, Icc.coe_zero, Icc.coe_one, mul_zero, mul_one, hb] at h
    rw [zero_add]
    linarith
  rcases hw with ⟨a, b, -, hb, hγb⟩ | ⟨a, b, -, hb, hγb⟩
  · exact Or.inl (key a b 1 hb hγb)
  · exact Or.inr (key a b (-1) hb hγb)

end SpineCalculus.Peripheral

end
