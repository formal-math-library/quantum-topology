/-
Families over the triangle that are scaled products on a block.
-/
import Canon.FloerAnalysis.Triangle
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.BlockPathData
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.ScaledTriangle
import Canon.Lemmas.FloerAnalysis.Stab.SplitTriangles
import Canon.Lemmas.FloerAnalysis.TRI.FamilyCoefficients

/-!
# Scaled products of families

For a family of structures on the right tuples the scaled products, parameter by parameter, form a
smooth family that at the vertices is given by the scaled products of the paths there.  So a
family over the triangle gives one, for every smaller open set that holds the diagonal, and this
one is standard near a point outside the right core all of whose left tuples switch.

## Main results

* `FloerTheory.BorderedUniqueness.isTriangleFamily_blockMap`: a family over the triangle.
* `FloerTheory.BorderedUniqueness.isFamilyStandardNear_blockMap`: where it is standard.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric SymmetricProductSpace HeegaardFloer FloerAnalysis

noncomputable section

namespace FloerTheory.BorderedUniqueness

section Scale

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℝ E]
  {X : Type*} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X]
  [IsManifold 𝓘(ℝ, E) ∞ X] {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {D : Set P}

/-- The structures of a smooth family scaled by every number of `[0, 1]` form a smooth family. -/
theorem contMDiffOn_scaleToI_family
    {J : P → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
    (hJ : ContMDiffOn (𝓘(ℝ, P).prod 𝓘(ℝ, E).tangent) 𝓘(ℝ, E).tangent ∞
      (fun a : P × TangentBundle 𝓘(ℝ, E) X =>
        (⟨a.2.1, J a.1 a.2.1 a.2.2⟩ : TangentBundle 𝓘(ℝ, E) X))
      (D ×ˢ univ))
    (hu : ∀ z ∈ D, ∀ t ∈ Icc (0 : ℝ) 1, ∀ x,
      IsUnit (Scaling.modelMap (J z x) + Scaling.mulI E) ∧
        IsUnit (1 + t • Scaling.deviation (Scaling.modelMap (J z x)))) :
    ContMDiffOn (𝓘(ℝ, P × ℝ).prod 𝓘(ℝ, E).tangent) 𝓘(ℝ, E).tangent ∞
      (fun a : (P × ℝ) × TangentBundle 𝓘(ℝ, E) X =>
        (⟨a.2.1, Scaling.scaleToI a.1.2 (Scaling.modelMap (J a.1.1 a.2.1)) a.2.2⟩ :
          TangentBundle 𝓘(ℝ, E) X))
      ((D ×ˢ Icc (0 : ℝ) 1) ×ˢ univ) := by
  refine Scaling.contMDiffOn_of_coefficients_param
    (J := fun p : P × ℝ => Scaling.scaledPath (fun _ _ => p.2) (fun _ => J p.1) 0) fun x₀ => ?_
  rintro ⟨⟨z, t⟩, y⟩ ⟨⟨hz, ht⟩, hy⟩
  obtain ⟨h1, h2, -⟩ := Scaling.coefficients_scaledPath (ρ := fun _ _ => t) (J := fun _ => J z)
    (s := 0) x₀ hy (hu z hz t ht _).1 (hu z hz t ht _).2
  have hc : ContDiffWithinAt ℝ ∞
      (fun q : (P × ℝ) × E => PathCoefficients.coefficients (fun _ => J q.1.1) x₀ (0, q.2))
      ((D ×ˢ Icc (0 : ℝ) 1) ×ˢ (extChartAt 𝓘(ℝ, E) x₀).target) ((z, t), y) :=
    ContDiffWithinAt.comp
      (g := fun a : P × E => PathCoefficients.coefficients (fun _ => J a.1) x₀ (0, a.2))
      (f := fun q : (P × ℝ) × E => (q.1.1, q.2)) ((z, t), y)
      (contDiffOn_coefficients_family hJ x₀ (z, y) ⟨hz, hy⟩)
      ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd).contDiffAt.contDiffWithinAt
      fun q hq => ⟨hq.1.1, hq.2⟩
  have hcd := ContDiffAt.comp_contDiffWithinAt
    (g := fun w : ℝ × (E →L[ℝ] E) => Scaling.scaleToI w.1 w.2)
    (f := fun q : (P × ℝ) × E =>
      (q.1.2, PathCoefficients.coefficients (fun _ => J q.1.1) x₀ (0, q.2)))
    ((z, t), y) (Scaling.contDiffAt_scaleToI h1 h2)
    ((contDiff_snd.comp contDiff_fst).contDiffAt.contDiffWithinAt.prodMk hc)
  have key : ∀ q ∈ (D ×ˢ Icc (0 : ℝ) 1) ×ˢ (extChartAt 𝓘(ℝ, E) x₀).target,
      PathCoefficients.coefficients
          (fun _ => Scaling.scaledPath (fun _ _ => q.1.2) (fun _ => J q.1.1) 0) x₀ ((0 : ℝ), q.2) =
        Scaling.scaleToI q.1.2
          (PathCoefficients.coefficients (fun _ => J q.1.1) x₀ ((0 : ℝ), q.2)) := fun q hq =>
    (Scaling.coefficients_scaledPath (ρ := fun _ _ => q.1.2) (J := fun _ => J q.1.1) (s := 0) x₀
      hq.2 (hu _ hq.1.1 _ hq.1.2 _).1 (hu _ hq.1.1 _ hq.1.2 _).2).2.2
  exact hcd.congr key (key _ ⟨⟨hz, ht⟩, hy⟩)

end Scale

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]

/-- A nearly symmetric path is one for a smaller open set that holds the diagonal. -/
theorem isNearlySymmetricPathFor_of_subset {n : ℕ} {V V' : Set (SymmetricProductSpace S n)}
    {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}
    {J : ℝ → ∀ x : SymmetricProductSpace S n,
      TangentSpace 𝓘(ℝ, Fin n → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin n → ℂ) x}
    (hd' : SymmetricProductSpace.mk '' {p : Fin n → S | ¬ Function.Injective p} ⊆ V')
    (hV' : V' ⊆ V) (hJ : IsNearlySymmetricPathFor SymmetricProductSpace.mk V g J) :
    IsNearlySymmetricPathFor SymmetricProductSpace.mk V' g J := by
  refine ⟨hJ.1, fun s hs x hx => hJ.2.1 s hs x (hV' hx), fun s hs p hp v w hv hw => ?_⟩
  by_cases hpV : SymmetricProductSpace.mk p ∈ V
  · refine (ComplexStructurePath.isNearlySymmetricPathFor_smul_I hd' g).2.2 s hs p hp v w hv
      (hw.trans ?_)
    exact hJ.2.1 s hs _ hpV _
  · exact hJ.2.2 s hs p hpV v w hv hw

variable {dL dR : ℕ} {U W : Set S} (hU : IsOpen U) (hW : IsOpen W) (hd : Disjoint U W) {C K : Set S}
  (hC : IsCompact C) (hCU : C ⊆ U) (hK : IsCompact K) (hKW : K ⊆ W)
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}
  (hg : ∀ (p : S) (v w : ℂ), g.inner p (Complex.I * v) (Complex.I * w) = g.inner p v w)
  {V : Set (SymmetricProductSpace S dR)}
  (hV : SymmetricProductSpace.mk '' {p : Fin dR → S | ¬ Function.Injective p} ⊆ V)
  {KR : ℂ → ∀ x : SymmetricProductSpace S dR,
    TangentSpace 𝓘(ℝ, Fin dR → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin dR → ℂ) x}
  (hKR : ∀ z ∈ puncturedTriangle,
    IsNearlySymmetricPathFor SymmetricProductSpace.mk V g fun _ => KR z)
  (hKRK : ∀ z ∈ puncturedTriangle, ∀ y : SymmetricProductSpace S dR,
    (∃ p ∈ points y, p ∉ K) → ∀ v : Fin dR → ℂ, KR z y v = Complex.I • v)
  {χ : SymmetricProductSpace S dL → ℝ} (hχ : ContMDiff 𝓘(ℝ, Fin dL → ℂ) 𝓘(ℝ, ℝ) ∞ χ)
  (hχI : ∀ x, χ x ∈ Icc (0 : ℝ) 1) (hχC : ∀ x, (∃ p ∈ points x, p ∉ C) → χ x = 0)
  {V₁ : Set (SymmetricProductSpace S dL)}
  (hV₁ : SymmetricProductSpace.mk '' {p : Fin dL → S | ¬ Function.Injective p} ⊆ V₁)
  (hχ0 : ∀ x ∈ V₁, χ x = 0)

include hC hCU hK hKW hg hV hKR hKRK hχ hχI hχC hV₁ hχ0 in
/-- **The scaled products are nearly symmetric** at every parameter. -/
theorem isNearlySymmetricPathFor_blockMap {z : ℂ} (hz : z ∈ puncturedTriangle) :
    IsNearlySymmetricPathFor SymmetricProductSpace.mk (blockNearDiagonal hU hW hd C K V₁ V) g
      fun _ => blockMap hU hW hd χ (KR z) :=
  isNearlySymmetricPathFor_blockPath (J := fun _ => KR z) hU hW hd hC hCU hK hKW hg hV (hKR z hz)
    (fun _ _ => hKRK z hz) hχ hχI hχC hV₁ hχ0

include hC hCU hK hKW hg hV hKR hKRK hχ hχI hχC in
/-- The scaled products form a smooth family. -/
theorem contMDiffOn_blockMap_family
    (hsm : ContMDiffOn (𝓘(ℝ, ℂ).prod 𝓘(ℝ, Fin dR → ℂ).tangent) 𝓘(ℝ, Fin dR → ℂ).tangent ∞
      (fun p : ℂ × TangentBundle 𝓘(ℝ, Fin dR → ℂ) (SymmetricProductSpace S dR) =>
        (⟨p.2.1, KR p.1 p.2.1 p.2.2⟩ :
          TangentBundle 𝓘(ℝ, Fin dR → ℂ) (SymmetricProductSpace S dR)))
      (puncturedTriangle ×ˢ univ)) :
    ContMDiffOn (𝓘(ℝ, ℂ).prod 𝓘(ℝ, Fin (dL + dR) → ℂ).tangent)
      𝓘(ℝ, Fin (dL + dR) → ℂ).tangent ∞
      (fun q : ℂ × TangentBundle 𝓘(ℝ, Fin (dL + dR) → ℂ) (SymmetricProductSpace S (dL + dR)) =>
        (⟨q.2.1, blockMap hU hW hd χ (KR q.1) q.2.1 q.2.2⟩ :
          TangentBundle 𝓘(ℝ, Fin (dL + dR) → ℂ) (SymmetricProductSpace S (dL + dR))))
      (puncturedTriangle ×ˢ univ) := by
  set Φ := Stab.blockChart (a := dL) (b := dR) hU hW hd
  let T := TangentBundle 𝓘(ℝ, Fin (dL + dR) → ℂ) (SymmetricProductSpace S (dL + dR))
  have hproj : Continuous fun q : ℂ × T => q.2.1 :=
    (FiberBundle.continuous_proj _ _).comp continuous_snd
  intro q hq
  by_cases hy : q.2.1 ∈ Φ.target
  · exact (contMDiffWithinAt_inter ((Φ.open_target.preimage hproj).mem_nhds hy)).1
      (contMDiffOn_blockMap hU hW hd (F := KR) (contMDiffOn_scaleToI_family hsm fun z hz t ht x =>
        Stab.isUnit_scaling hV hg (hKR z hz) (left_mem_Icc.2 zero_le_one) ht x) hχ hχI q ⟨hq, hy⟩)
  · have hyN : q.2.1 ∈ (Stab.appendTuple '' coreBox (dL := dL) (dR := dR) C K)ᶜ := by
      rintro ⟨p, hp, he⟩
      exact hy (he ▸ Φ.map_source (coreBox_subset_source hU hW hd hCU hKW hp))
    refine (contMDiffWithinAt_inter
      (((isClosed_image_coreBox hU hW hd hC hK hCU hKW).isOpen_compl.preimage hproj).mem_nhds
        hyN)).1 ?_
    refine (show ContMDiffOn _ _ _ _ ((puncturedTriangle ×ˢ univ) ∩ (fun q : ℂ × T => q.2.1) ⁻¹'
      (Stab.appendTuple '' coreBox (dL := dL) (dR := dR) C K)ᶜ) from ?_) q ⟨hq, hyN⟩
    refine ((ComplexStructurePath.contMDiff_tangent_smul_I.comp
      contMDiff_snd).contMDiffOn).congr fun r hr => ?_
    exact Bundle.TotalSpace.ext rfl (heq_of_eq (blockPath_apply_of_notMem (J := fun _ => KR r.1)
      hU hW hd (fun _ _ => hKRK r.1 hr.1.1) hχC (left_mem_Icc.2 zero_le_one) hr.2 r.2.2))

include hC hCU hK hKW hg hV hKR hKRK hχ hχI hχC hV₁ hχ0 in
/-- **The scaled products of a family over the triangle** are one, with the scaled products of
the paths at the vertices, for data whose open set lies in that of the products. -/
theorem isTriangleFamily_blockMap
    {P : Fin 3 → EndomorphismPath 𝓘(ℝ, Fin dR → ℂ) (SymmetricProductSpace S dR)} {T : ℝ}
    {a b c : Fin dR → Set S} {M : Set S} {V₀ : Set (SymmetricProductSpace S dR)}
    (hfam : IsTriangleFamily a b c M V₀ g (P 0) (P 1) (P 2) T KR)
    {A B Γ : Fin (dL + dR) → Set S} {M' : Set S}
    {V' : Set (SymmetricProductSpace S (dL + dR))}
    (hV' : V' ⊆ blockNearDiagonal hU hW hd C K V₁ V)
    (hAB : IsNearlySymmetric.Data SymmetricProductSpace.mk A B M' V' g)
    (hBC : IsNearlySymmetric.Data SymmetricProductSpace.mk B Γ M' V' g) :
    IsTriangleFamily A B Γ M' V' g (blockPath hU hW hd χ (P 0)) (blockPath hU hW hd χ (P 1))
      (blockPath hU hW hd χ (P 2)) T fun z => blockMap hU hW hd χ (KR z) := by
  have hz : ∀ z ∈ puncturedTriangle, IsNearlySymmetricPathFor SymmetricProductSpace.mk V' g
      fun _ => blockMap hU hW hd χ (KR z) := fun z hz =>
    isNearlySymmetricPathFor_of_subset hAB.2.2.2.1 hV'
      (isNearlySymmetricPathFor_blockMap hU hW hd hC hCU hK hKW hg hV hKR hKRK hχ hχI hχC hV₁ hχ0
        hz)
  exact ⟨contMDiffOn_blockMap_family hU hW hd hC hCU hK hKW hg hV hKR hKRK hχ hχI hχC hfam.1,
    fun z h => ⟨⟨hAB, hz z h⟩, hBC, hz z h⟩,
    fun z h he => congrArg (blockMap hU hW hd χ) (hfam.2.2.1 z h he),
    fun z h he => congrArg (blockMap hU hW hd χ) (hfam.2.2.2.1 z h he),
    fun z h he => congrArg (blockMap hU hW hd χ) (hfam.2.2.2.2 z h he)⟩

include hC hCU hK hKW hg hV hKR hKRK hχ hχI hχC hV₁ hχ0 in
/-- **The scaled products are standard near a point** outside the right core all of whose left
tuples lie in `V₁`. -/
theorem isFamilyStandardNear_blockMap (hV₁o : IsOpen V₁) (hVo : IsOpen V) {p : S} (hp : p ∉ K)
    (hp₁ : ∀ x : SymmetricProductSpace S dL, p ∈ points x → x ∈ V₁) :
    Stab.IsFamilyStandardNear (fun z => blockMap (dL := dL) hU hW hd χ (KR z)) p := by
  refine ⟨blockNearDiagonal hU hW hd C K V₁ V,
    isOpen_blockNearDiagonal hU hW hd hC hCU hK hKW hV₁o hVo, fun y hy => ?_, fun z hz y hy v =>
      (isNearlySymmetricPathFor_blockMap hU hW hd hC hCU hK hKW hg hV hKR hKRK hχ hχI hχC hV₁ hχ0
        (ball_subset_puncturedTriangle hz)).2.1 0 (left_mem_Icc.2 zero_le_one) y hy v⟩
  obtain ⟨r, rfl⟩ := mk_surjective y
  obtain ⟨k, hk⟩ := mem_points_mk.1 hy
  exact divisor_subset_blockNearDiagonal hU hW hd hCU hKW (M := {p})
    (fun x ⟨q, hq, hqp⟩ => hp₁ x (hqp ▸ hq))
    (fun y hyK ⟨q, hq, hqp⟩ => absurd (hyK q hq) (hqp ▸ hp)) ⟨r, ⟨k, hk⟩, rfl⟩

end FloerTheory.BorderedUniqueness

end
