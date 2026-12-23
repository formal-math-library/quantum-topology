/-
The analytic data of the standard diagram of genus one of the three-sphere.
-/
import Canon.HeegaardFloer.Holomorphic.HeegaardSurface
import Canon.HeegaardFloer.Holomorphic.NearlySymmetricTriple
import Canon.Lemmas.HeegaardFloer.AngleTorusMetric
import Canon.Lemmas.HeegaardFloer.CliffordFrame
import Canon.Lemmas.HeegaardFloer.CliffordSurface
import Canon.Lemmas.HeegaardFloer.ComplexStructurePath
import Canon.Lemmas.HeegaardFloer.SmoothCircle
import Canon.Lemmas.HeegaardFloer.SmoothEmbedding
import Canon.Lemmas.HeegaardFloer.TorusSphereMaps
import Canon.Lemmas.Manifold3.PointedCliffordBasepoint
import Canon.Lemmas.SymmetricProduct.Topology
import Mathlib.Tactic

/-!
# The standard diagram of genus one on the torus of two angles

* `HeegaardFloer.CliffordData.exists_isComplexHeegaardDiagram`,
  `HeegaardFloer.CliffordData.exists_isComplexHeegaardDiagram_coordinates`: the torus of two angles with its
  meridian, longitude and a basepoint is a Heegaard diagram of the 3-sphere.
* `HeegaardFloer.CliffordData.exists_triple`: it has data for nearly symmetric structures.
-/

namespace HeegaardFloer

namespace CliffordData

open scoped Manifold ContDiff Topology Real
open Metric Set AngleTorus TorusSphereMaps

/-- The complex structure is nearly symmetric for any data. -/
private theorem isNearlySymmetric_smul_I' {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] {d : ℕ} {a b : Fin d → Set S} {B : Set S}
    {V : Set (SymmetricProductSpace S d)}
    {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}
    (h : IsNearlySymmetric.Data SymmetricProductSpace.mk a b B V g) :
    IsNearlySymmetric a b B V g (fun _ =>
      ((Complex.I • ContinuousLinearMap.id ℂ (Fin d → ℂ)).restrictScalars ℝ :
        (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))) :=
  ⟨h, ComplexStructurePath.isNearlySymmetricPathFor_smul_I h.2.2.2.1 g⟩

/-- The meridian: the circle of the points of second angle `π`. -/
private noncomputable def meridianSet : Fin 1 → Set AngleTorus :=
  fun _ => {p | p.2 = Circle.exp Real.pi}

/-- The longitude: the circle of the points of first angle `π`. -/
private noncomputable def longitudeSet : Fin 1 → Set AngleTorus :=
  fun _ => {p | p.1 = Circle.exp Real.pi}

/-- The unordered tuples of one point whose two angles lie in the right half of the circle: a
neighbourhood of the marked point `(1, 1)` away from the meridian and the longitude. -/
private noncomputable def torusNeighbourhood : Set (SymmetricProductSpace AngleTorus 1) :=
  (SymmetricProductSpace.mk : (Fin 1 → AngleTorus) → SymmetricProductSpace AngleTorus 1) ''
    {p | 0 < ((p 0).1 : ℂ).re ∧ 0 < ((p 0).2 : ℂ).re}

/-- The circle point of angle `π` has real part `-1`. -/
private theorem re_exp_pi : ((Circle.exp Real.pi : Circle) : ℂ).re = -1 := by
  rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Real.cos_pi]

/-- On the torus, the Heegaard diagram of genus one of the three-sphere: with the marked point
`(1, 1)`, the neighbourhood of it and the flat area form, the complex structure of the first
symmetric product is nearly symmetric. -/
private theorem isNearlySymmetric_torus :
    IsNearlySymmetric meridianSet longitudeSet {AngleTorus.mk 1 1} torusNeighbourhood
      AngleTorus.flatMetric (fun _ =>
        ((Complex.I • ContinuousLinearMap.id ℂ (Fin 1 → ℂ)).restrictScalars ℝ :
          (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ))) := by
  refine isNearlySymmetric_smul_I' ⟨Set.finite_singleton _, ?_, ?_, ?_, ?_, ?_,
    AngleTorus.flatMetric_mul_I⟩
  · rw [Set.disjoint_singleton_left, Set.mem_iUnion]
    rintro ⟨k, h | h⟩
    all_goals
      have h' : ((1 : Circle) : ℂ).re = ((Circle.exp Real.pi : Circle) : ℂ).re :=
        congrArg (fun u : Circle => (u : ℂ).re) h
      rw [re_exp_pi] at h'
      norm_num at h'
  · refine SymmetricProductSpace.isOpenMap_mk _ (IsOpen.inter ?_ ?_)
    · exact isOpen_lt continuous_const (Complex.continuous_re.comp
        (continuous_subtype_val.comp (AngleTorus.continuous_fst.comp (continuous_apply 0))))
    · exact isOpen_lt continuous_const (Complex.continuous_re.comp
        (continuous_subtype_val.comp (AngleTorus.continuous_snd.comp (continuous_apply 0))))
  · rintro x ⟨p, hp, rfl⟩
    exact absurd (Function.injective_of_subsingleton p) hp
  · rintro x ⟨p, ⟨k, hk⟩, rfl⟩
    refine ⟨p, ?_, rfl⟩
    rw [Set.mem_ofPred_eq, ← Subsingleton.elim k 0, Set.mem_singleton_iff.mp hk]
    exact ⟨by show 0 < ((1 : Circle) : ℂ).re; norm_num,
      by show 0 < ((1 : Circle) : ℂ).re; norm_num⟩
  · rw [Set.disjoint_left]
    rintro x ⟨p, ⟨h1, h2⟩, rfl⟩ (⟨p', hp', he⟩ | ⟨p', hp', he⟩)
    · obtain ⟨σ, rfl⟩ := (SymmetricProductSpace.mk_eq_mk_iff p' p).1 he
      have : (p' (σ 0)).2 = Circle.exp Real.pi := hp' (σ 0)
      rw [Function.comp_apply, this, re_exp_pi] at h2
      linarith
    · obtain ⟨σ, rfl⟩ := (SymmetricProductSpace.mk_eq_mk_iff p' p).1 he
      have : (p' (σ 0)).1 = Circle.exp Real.pi := hp' (σ 0)
      rw [Function.comp_apply, this, re_exp_pi] at h1
      linarith

/-- The meridian and the longitude cut the torus into one region, the open square of the
angles strictly between `-π` and `π`: one marked point off them meets every region. -/
private theorem meetsEveryRegion_torus : MeetsEveryRegion meridianSet longitudeSet {AngleTorus.mk 1 1} := by
  intro x hx
  refine ⟨_, rfl, ?_⟩
  let Q : Set ℂ := {z | -Real.pi < z.re} ∩ {z | z.re < Real.pi} ∩
    ({z | -Real.pi < z.im} ∩ {z | z.im < Real.pi})
  have hQ : IsPreconnected (AngleTorus.proj '' Q) :=
    ((((convex_halfSpace_re_gt _).inter (convex_halfSpace_re_lt _)).inter
      ((convex_halfSpace_im_gt _).inter (convex_halfSpace_im_lt _))).isPreconnected).image _
      AngleTorus.continuous_proj.continuousOn
  have hoff : ∀ θ : ℝ, -Real.pi < θ → θ < Real.pi → Circle.exp θ ≠ Circle.exp Real.pi := by
    intro θ h1 h2 h
    have h3 := congrArg (fun u : Circle => (u : ℂ).arg) h
    simp only [Circle.arg_exp h1 h2.le,
      Circle.arg_exp (by linarith [Real.pi_pos]) le_rfl] at h3
    linarith
  have hsub : AngleTorus.proj '' Q ⊆ (⋃ k, meridianSet k ∪ longitudeSet k)ᶜ := by
    rintro _ ⟨z, ⟨⟨h1, h2⟩, h3, h4⟩, rfl⟩ hz
    obtain ⟨k, h | h⟩ := Set.mem_iUnion.mp hz
    · exact hoff _ h3 h4 h
    · exact hoff _ h1 h2 h
  have hmem : ∀ u : Circle, u ≠ Circle.exp Real.pi → -Real.pi < (u : ℂ).arg ∧ (u : ℂ).arg < Real.pi :=
    fun u hu => ⟨Complex.neg_pi_lt_arg _, lt_of_le_of_ne (Complex.arg_le_pi _) fun h => hu (by
      rw [← h, Circle.exp_arg])⟩
  refine hQ.subset_connectedComponentIn ?_ hsub ?_
  · refine ⟨((x.1 : ℂ).arg : ℂ) + ((x.2 : ℂ).arg : ℂ) * Complex.I, ⟨?_, ?_⟩, ?_⟩
    · have := hmem x.1 fun h => hx (Set.mem_iUnion_of_mem 0 (Or.inr h))
      exact ⟨by simpa using this.1, by simpa using this.2⟩
    · have := hmem x.2 fun h => hx (Set.mem_iUnion_of_mem 0 (Or.inl h))
      exact ⟨by simpa using this.1, by simpa using this.2⟩
    · rw [AngleTorus.proj_ofReal_add, Circle.exp_arg, Circle.exp_arg]
      rfl
  · refine ⟨0, ?_, ?_⟩
    · simp [Q, Real.pi_pos]
    · simp [AngleTorus.proj]

/-- The closure of the neighbourhood of the marked point misses the tori. -/
private theorem disjoint_closure_torusNeighbourhood :
    Disjoint (closure torusNeighbourhood)
      (torus (TorusModel.meridian (Circle.exp π)) ∪ torus (TorusModel.longitude (Circle.exp π))) := by
  let P : Set (Fin 1 → AngleTorus) := {p | 0 ≤ ((p 0).1 : ℂ).re ∧ 0 ≤ ((p 0).2 : ℂ).re}
  have hP : IsClosed P := IsClosed.inter
    (isClosed_le continuous_const (Complex.continuous_re.comp
      (continuous_subtype_val.comp (AngleTorus.continuous_fst.comp (continuous_apply 0)))))
    (isClosed_le continuous_const (Complex.continuous_re.comp
      (continuous_subtype_val.comp (AngleTorus.continuous_snd.comp (continuous_apply 0)))))
  have hsub : closure torusNeighbourhood ⊆
      SymmetricProductSpace.mk '' P :=
    closure_minimal (Set.image_mono fun p hp => ⟨hp.1.le, hp.2.le⟩)
      (TorusModel.symmDiffeomorph.toHomeomorph.isClosed_image.2 hP)
  rw [Set.disjoint_left]
  rintro x hx
  obtain ⟨p, ⟨h₁, h₂⟩, rfl⟩ := hsub hx
  rintro (⟨p', hp', he⟩ | ⟨p', hp', he⟩) <;> obtain rfl := TorusModel.mk_injective he
  · have h : (p' 0).2 = Circle.exp π := hp' 0
    rw [h, re_exp_pi] at h₂
    linarith
  · have h : (p' 0).1 = Circle.exp π := hp' 0
    rw [h, re_exp_pi] at h₁
    linarith

/-- On the torus of two angles with the meridian and the longitude through `π` and one marked
point there are data for nearly symmetric structures whose open set has closure off the tori. -/
theorem exists_triple :
    ∃ V : Set (SymmetricProductSpace AngleTorus 1),
      (∃ J, IsNearlySymmetric (Set.range ∘ lowerCircle) (Set.range ∘ upperCircle)
        {AngleTorus.mk 1 1} V AngleTorus.flatMetric J) ∧
      MeetsEveryRegion (Set.range ∘ lowerCircle) (Set.range ∘ upperCircle) {AngleTorus.mk 1 1} ∧
      Disjoint (closure V)
        (torus (Set.range ∘ lowerCircle) ∪ torus (Set.range ∘ upperCircle)) := by
  rw [range_lowerCircle, range_upperCircle]
  exact ⟨_, ⟨_, isNearlySymmetric_torus⟩, meetsEveryRegion_torus,
    disjoint_closure_torusNeighbourhood⟩

/-- The standard pointed diagram of genus one of the unit sphere of `ℝ⁴`, with the torus of two
angles as its Riemann surface. -/
theorem exists_isComplexHeegaardDiagram_coordinates :
    ∃ (ι : AngleTorus → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (z : AngleTorus),
      (∀ u v : Circle, (ι (AngleTorus.mk u v) : EuclideanSpace ℝ (Fin 4)) =
        !₂[(u : ℂ).re / √2, (u : ℂ).im / √2, (v : ℂ).re / √2, (v : ℂ).im / √2]) ∧
      IsComplexHeegaardDiagram (Manifold.sphereOrientation 3) 1 1
        {x | (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2 ≤
          (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2}
        {x | (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2 ≤
          (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2}
        (fun i => ι ∘ lowerCircle i) (fun i => ι ∘ upperCircle i) (fun _ => ι z) ι := by
  obtain ⟨ι, -, α, β, hι, -, hα, hβ⟩ := exists_clifford_data
  obtain ⟨w, hw⟩ := Manifold3.exists_clifford_basepoint
  have hd := Manifold3.isPointedHeegaardDiagram_clifford_sphere hα hβ hw
  obtain ⟨hemb, hrange⟩ := isEmbedding_and_range_of_coe_eq hι
  have hs := AngleTorus.contMDiff_and_injective_mfderiv_of_coe_eq hι
  have hzero : ((Circle.exp π : Circle) : ℂ).re = -1 ∧ ((Circle.exp π : Circle) : ℂ).im = 0 :=
    ⟨by simp [Circle.coe_exp], by simp [Circle.coe_exp]⟩
  have hl : (fun i => ι ∘ lowerCircle i) = α := funext fun i => funext fun u => Subtype.ext (by
    show (ι (AngleTorus.mk u (Circle.exp π)) : EuclideanSpace ℝ (Fin 4)) = _
    rw [hι, hα, hzero.1, hzero.2, zero_div])
  have hu : (fun i => ι ∘ upperCircle i) = β := funext fun i => funext fun u => Subtype.ext (by
    show (ι (AngleTorus.mk (Circle.exp π) u) : EuclideanSpace ℝ (Fin 4)) = _
    rw [hι, hβ, hzero.1, hzero.2, zero_div])
  obtain ⟨z, hz⟩ : w ∈ Set.range ι := by
    rw [hrange]
    exact (hd.basepoint_mem 0).1
  refine ⟨ι, z, hι, ?_⟩
  have hw' : (fun _ : Fin 1 => ι z) = ![w] := funext fun i => by
    rw [hz, Subsingleton.elim i 0]; rfl
  rw [hl, hu, hw']
  refine ⟨hd, ⟨hd.isHeegaardSplitting, hemb, hs.1, hs.2, hrange,
      fun c c' s t ε hv hv' hc => pos_of_isHeegaardCrossing_clifford hι hv hv' hc⟩,
    fun i => SmoothEmbedding.isSmoothEmbedding_comp_circle hs.1 hs.2
      (fun u => congrFun (congrFun hl i) u) (hd.lower_isEmbedding i).injective
      (AngleTorus.contMDiff_fst _) fun s => ?_,
    fun i => SmoothEmbedding.isSmoothEmbedding_comp_circle hs.1 hs.2
      (fun u => congrFun (congrFun hu i) u) (hd.upper_isEmbedding i).injective
      (AngleTorus.contMDiff_snd _) fun t => ?_,
    fun i j s t hst => ?_⟩
  · exact (AngleTorus.deriv_chartAt_fst _ s).trans_ne one_ne_zero
  · exact (AngleTorus.deriv_chartAt_snd _ t).trans_ne Complex.I_ne_zero
  · rw [← congrFun (congrFun hl i) s, ← congrFun (congrFun hu j) t] at hst
    have hst' := hemb.injective hst
    obtain rfl : s = Circle.exp π := congrArg Prod.fst hst'
    obtain rfl : t = Circle.exp π := (congrArg Prod.snd hst').symm
    exact ⟨1, isHeegaardCrossing_clifford_exp_pi (hα i) (hβ j)⟩

/-- The standard pointed diagram of genus one exists, its coordinates left unnamed. -/
theorem exists_isComplexHeegaardDiagram :
    ∃ (ι : AngleTorus → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (H₁ H₂ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) (z : AngleTorus),
      IsComplexHeegaardDiagram (Manifold.sphereOrientation 3) 1 1 H₁ H₂
        (fun i => ι ∘ lowerCircle i) (fun i => ι ∘ upperCircle i) (fun _ => ι z) ι :=
  let ⟨ι, z, _, h⟩ := exists_isComplexHeegaardDiagram_coordinates
  ⟨ι, _, _, z, h⟩

end CliffordData

end HeegaardFloer
