/-
Smooth families of structures on the symmetric product of a stabilised surface.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.StabPath
import Canon.Lemmas.FloerAnalysis.Stab.ScaledPath
import Canon.Lemmas.FloerAnalysis.TRI.FamilyCoefficients

/-!
# Families of structures of a long neck

The structures of a long neck depend on those of the surface parameter by parameter.  When the
latter form a smooth family, over any parameters, so do the former: the split structures because
scaling towards the complex structure is smooth, and the change on the zone because it does not
depend on the parameter.

## Main results

* `FurtherProofs.NeckTriangles.contMDiffOn_splitPath_family`: the split structures.
* `FurtherProofs.NeckTriangles.contMDiffOn_chartChange_family`: structures changed in a chart.
* `FurtherProofs.NeckTriangles.contMDiffOn_stabPath_family`: the structures of a long neck.
-/

open Set Metric Topology Filter SymmetricProductSpace HeegaardFloer

open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.NeckTriangles

open FloerAnalysis FloerAnalysis.Stab

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {s : Set P}

section Change

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*} [TopologicalSpace HM]
  {IM : ModelWithCorners ℝ EM HM} {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold IM ∞ M] [IsManifold 𝓘(ℝ, E) ∞ X] [T2Space X]
  {Z : OpenPartialHomeomorph M X} {A : M → EM →L[ℝ] EM}

/-- **A smooth family changed in a chart** by one field is smooth, when the field is the family
off a compact set. -/
theorem contMDiffOn_chartChange_family
    {F : P → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
    (hZ : ContMDiffOn IM 𝓘(ℝ, E) ∞ Z Z.source) (hZ' : ContMDiffOn 𝓘(ℝ, E) IM ∞ Z.symm Z.target)
    (hA : ContMDiffOn IM.tangent IM.tangent ∞
      (fun w : TangentBundle IM M => (⟨w.1, A w.1 w.2⟩ : TangentBundle IM M))
      (Bundle.TotalSpace.proj ⁻¹' Z.source))
    (hF : ContMDiffOn (𝓘(ℝ, P).prod 𝓘(ℝ, E).tangent) 𝓘(ℝ, E).tangent ∞
      (fun a : P × TangentBundle 𝓘(ℝ, E) X =>
        (⟨a.2.1, F a.1 a.2.1 a.2.2⟩ : TangentBundle 𝓘(ℝ, E) X)) (s ×ˢ univ))
    {K : Set M} (hK : IsCompact K) (hKZ : K ⊆ Z.source)
    (hoff : ∀ z ∈ s, ∀ q ∈ Z.source, q ∉ K → ∀ u : EM,
      chartDeriv IM E Z q (A q u) = F z (Z q) (chartDeriv IM E Z q u)) :
    ContMDiffOn (𝓘(ℝ, P).prod 𝓘(ℝ, E).tangent) 𝓘(ℝ, E).tangent ∞
      (fun a : P × TangentBundle 𝓘(ℝ, E) X =>
        (⟨a.2.1, chartChange IM Z A (fun _ => F a.1) 0 a.2.1 a.2.2⟩ : TangentBundle 𝓘(ℝ, E) X))
      (s ×ˢ univ) := by
  have hcl : IsClosed (Z '' K) :=
    (hK.image_of_continuousOn (Z.continuousOn.mono hKZ)).isClosed
  have hproj : Continuous (fun a : P × TangentBundle 𝓘(ℝ, E) X => a.2.1) :=
    (FiberBundle.continuous_proj _ _).comp continuous_snd
  have hN : ContMDiffOn (𝓘(ℝ, P).prod 𝓘(ℝ, E).tangent) 𝓘(ℝ, E).tangent ∞
      (fun a : P × TangentBundle 𝓘(ℝ, E) X =>
        (⟨a.2.1, chartChange IM Z A (fun _ => F a.1) 0 a.2.1 a.2.2⟩ : TangentBundle 𝓘(ℝ, E) X))
      ((s ×ˢ univ) ∩ (fun a => a.2.1) ⁻¹' (Z '' K)ᶜ) := by
    refine (hF.mono inter_subset_left).congr fun a ha => ?_
    refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
    exact chartChange_eq (J := fun _ => F a.1) hZ hZ'
      (fun q hq he u => hoff _ ha.1.1 q hq (fun hk => ha.2 ⟨q, hk, he⟩) u) _
  have hT : ContMDiffOn (𝓘(ℝ, P).prod 𝓘(ℝ, E).tangent) 𝓘(ℝ, E).tangent ∞
      (fun a : P × TangentBundle 𝓘(ℝ, E) X =>
        (⟨a.2.1, chartChange IM Z A (fun _ => F a.1) 0 a.2.1 a.2.2⟩ : TangentBundle 𝓘(ℝ, E) X))
      ((s ×ˢ univ) ∩ (fun a => a.2.1) ⁻¹' Z.target) := by
    refine ((contMDiffOn_chartChange_target (J := fun _ _ => 0) hZ hZ' hA).comp
      (contMDiff_const (c := (0 : ℝ)).prodMk contMDiff_snd).contMDiffOn
      fun a ha => ⟨⟨left_mem_Icc.2 zero_le_one, mem_univ _⟩, ha.2⟩).congr fun a ha => ?_
    refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
    have h : ∀ J : ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x,
        chartChangeMap IM Z A J 0 a.2.1 = (chartDeriv IM E Z (Z.symm a.2.1)).comp
          ((A (Z.symm a.2.1)).comp (chartDerivInv IM E Z.symm a.2.1)) := fun J => if_pos ha.2
    exact ContinuousLinearMap.ext_iff.1 ((h _).trans (h _).symm) a.2.2
  intro a ha
  by_cases hy : a.2.1 ∈ Z.target
  · exact (contMDiffWithinAt_inter ((Z.open_target.preimage hproj).mem_nhds hy)).1 (hT a ⟨ha, hy⟩)
  · have hn : a.2.1 ∉ Z '' K := by
      rintro ⟨q, hq, he⟩
      exact hy (he ▸ Z.map_source (hKZ hq))
    exact (contMDiffWithinAt_inter ((hcl.isOpen_compl.preimage hproj).mem_nhds hn)).1
      (hN a ⟨ha, hn⟩)

end Change

section Scale

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℝ E]
  {X : Type*} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X]
  [IsManifold 𝓘(ℝ, E) ∞ X]

/-- The structures of a smooth family scaled by every number of `[0, 1]` form a smooth family. -/
private theorem contMDiffOn_scaleToI_family
    {J : P → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
    (hJ : ContMDiffOn (𝓘(ℝ, P).prod 𝓘(ℝ, E).tangent) 𝓘(ℝ, E).tangent ∞
      (fun a : P × TangentBundle 𝓘(ℝ, E) X =>
        (⟨a.2.1, J a.1 a.2.1 a.2.2⟩ : TangentBundle 𝓘(ℝ, E) X))
      (s ×ˢ univ))
    (hu : ∀ z ∈ s, ∀ t ∈ Icc (0 : ℝ) 1, ∀ x,
      IsUnit (Scaling.modelMap (J z x) + Scaling.mulI E) ∧
        IsUnit (1 + t • Scaling.deviation (Scaling.modelMap (J z x)))) :
    ContMDiffOn (𝓘(ℝ, P × ℝ).prod 𝓘(ℝ, E).tangent) 𝓘(ℝ, E).tangent ∞
      (fun a : (P × ℝ) × TangentBundle 𝓘(ℝ, E) X =>
        (⟨a.2.1, Scaling.scaleToI a.1.2 (Scaling.modelMap (J a.1.1 a.2.1)) a.2.2⟩ :
          TangentBundle 𝓘(ℝ, E) X))
      ((s ×ˢ Icc (0 : ℝ) 1) ×ˢ univ) := by
  refine Scaling.contMDiffOn_of_coefficients_param
    (J := fun p : P × ℝ => Scaling.scaledPath (fun _ _ => p.2) (fun _ => J p.1) 0) fun x₀ => ?_
  rintro ⟨⟨z, t⟩, y⟩ ⟨⟨hz, ht⟩, hy⟩
  obtain ⟨h1, h2, -⟩ := Scaling.coefficients_scaledPath (ρ := fun _ _ => t) (J := fun _ => J z)
    (s := 0) x₀ hy (hu z hz t ht _).1 (hu z hz t ht _).2
  have hc : ContDiffWithinAt ℝ ∞
      (fun q : (P × ℝ) × E => PathCoefficients.coefficients (fun _ => J q.1.1) x₀ (0, q.2))
      ((s ×ˢ Icc (0 : ℝ) 1) ×ˢ (extChartAt 𝓘(ℝ, E) x₀).target) ((z, t), y) :=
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
  have key : ∀ q ∈ (s ×ˢ Icc (0 : ℝ) 1) ×ˢ (extChartAt 𝓘(ℝ, E) x₀).target,
      PathCoefficients.coefficients
          (fun _ => Scaling.scaledPath (fun _ _ => q.1.2) (fun _ => J q.1.1) 0) x₀ ((0 : ℝ), q.2) =
        Scaling.scaleToI q.1.2
          (PathCoefficients.coefficients (fun _ => J q.1.1) x₀ ((0 : ℝ), q.2)) := fun q hq =>
    (Scaling.coefficients_scaledPath (ρ := fun _ _ => q.1.2) (J := fun _ => J q.1.1) (s := 0) x₀
      hq.2 (hu _ hq.1.1 _ hq.1.2 _).1 (hu _ hq.1.1 _ hq.1.2 _).2).2.2
  exact hcd.congr key (key _ ⟨⟨hz, ht⟩, hy⟩)

end Scale

section Split

variable {S S' : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S'] [Nonempty S'] {d : ℕ}
  (f : OpenPartialHomeomorph S S') {W : Set S'} (hW : IsOpen W) (hd : Disjoint f.target W)
  (hf : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω f f.source) (hf' : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω f.symm f.target)
  {χ : S' → ℝ} {F : P → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}

include hf hf' in
/-- The split structures of a family are smooth over the product piece. -/
theorem contMDiffOn_splitPath_family_target
    (hF : ContMDiffOn (𝓘(ℝ, P × ℝ).prod 𝓘(ℝ, Fin d → ℂ).tangent) 𝓘(ℝ, Fin d → ℂ).tangent ∞
      (fun a : (P × ℝ) × TangentBundle 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d) =>
        (⟨a.2.1, Scaling.scaleToI a.1.2 (Scaling.modelMap (F a.1.1 a.2.1)) a.2.2⟩ :
          TangentBundle 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)))
      ((s ×ˢ Icc (0 : ℝ) 1) ×ˢ univ))
    (hχ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ χ) (hχI : ∀ e, χ e ∈ Icc (0 : ℝ) 1) :
    ContMDiffOn (𝓘(ℝ, P).prod 𝓘(ℝ, Fin (d + 1) → ℂ).tangent) 𝓘(ℝ, Fin (d + 1) → ℂ).tangent ∞
      (fun a : P × TangentBundle 𝓘(ℝ, Fin (d + 1) → ℂ) (SymmetricProductSpace S' (d + 1)) =>
        (⟨a.2.1, splitPath f hW hd χ (fun _ => F a.1) 0 a.2.1 a.2.2⟩ :
          TangentBundle 𝓘(ℝ, Fin (d + 1) → ℂ) (SymmetricProductSpace S' (d + 1))))
      ((s ×ˢ univ) ∩ (fun a => a.2.1) ⁻¹' (splitChart (d := d) f hW hd).target) := by
  set Φ := splitChart (d := d) f hW hd with hΦ
  let IP := (𝓘(ℝ, Fin d → ℂ)).prod 𝓘(ℝ, ℂ)
  let T := TangentBundle 𝓘(ℝ, Fin (d + 1) → ℂ) (SymmetricProductSpace S' (d + 1))
  let e := equivTangentBundleProd 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d) 𝓘(ℝ, ℂ) S'
  let tm : T → _ := fun t => e (tangentMapWithin 𝓘(ℝ, Fin (d + 1) → ℂ) IP Φ.symm Φ.target t)
  set D : Set (P × T) := (s ×ˢ univ) ∩ (fun a => a.2.1) ⁻¹' Φ.target with hD
  have h1 : ContMDiffOn (𝓘(ℝ, P).prod 𝓘(ℝ, Fin (d + 1) → ℂ).tangent) IP.tangent ∞
      (fun a : P × T => tangentMapWithin 𝓘(ℝ, Fin (d + 1) → ℂ) IP Φ.symm Φ.target a.2) D :=
    ((contMDiffOn_splitChart_symm f hW hd hf hf').contMDiffOn_tangentMapWithin le_rfl
      Φ.open_target.uniqueMDiffOn).comp contMDiff_snd.contMDiffOn fun a ha => ha.2
  have h2 : ContMDiffOn (𝓘(ℝ, P).prod 𝓘(ℝ, Fin (d + 1) → ℂ).tangent)
      (𝓘(ℝ, Fin d → ℂ).tangent.prod 𝓘(ℝ, ℂ).tangent) ∞ (fun a : P × T => tm a.2) D :=
    contMDiff_equivTangentBundleProd.comp_contMDiffOn h1
  have hpt : ContMDiffOn (𝓘(ℝ, P).prod 𝓘(ℝ, Fin (d + 1) → ℂ).tangent) 𝓘(ℝ, ℂ) ∞
      (fun a : P × T => (tm a.2).2.1) D :=
    ((Bundle.contMDiff_proj (TangentSpace 𝓘(ℝ, ℂ))).comp contMDiff_snd).comp_contMDiffOn h2
  have hst : ContMDiffOn (𝓘(ℝ, P).prod 𝓘(ℝ, Fin (d + 1) → ℂ).tangent) 𝓘(ℝ, P × ℝ) ∞
      (fun a : P × T => (a.1, χ (tm a.2).2.1)) D :=
    contMDiff_fst.contMDiffOn.prodMk_space (hχ.comp_contMDiffOn hpt)
  have h3 : ContMDiffOn (𝓘(ℝ, P).prod 𝓘(ℝ, Fin (d + 1) → ℂ).tangent)
      𝓘(ℝ, Fin d → ℂ).tangent ∞
      (fun a : P × T =>
        (fun w : (P × ℝ) × TangentBundle 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d) =>
          (⟨w.2.1, Scaling.scaleToI w.1.2 (Scaling.modelMap (F w.1.1 w.2.1)) w.2.2⟩ :
            TangentBundle 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)))
          ((a.1, χ (tm a.2).2.1), (tm a.2).1)) D :=
    hF.comp (hst.prodMk (contMDiff_fst.comp_contMDiffOn h2))
      fun a ha => ⟨⟨ha.1.1, hχI _⟩, mem_univ _⟩
  have h4 : ContMDiffOn (𝓘(ℝ, P).prod 𝓘(ℝ, Fin (d + 1) → ℂ).tangent) 𝓘(ℝ, ℂ).tangent ∞
      (fun a : P × T =>
        (⟨(tm a.2).2.1, Scaling.mulI ℂ (tm a.2).2.2⟩ : TangentBundle 𝓘(ℝ, ℂ) S')) D :=
    (ComplexStructurePath.contMDiff_tangent_smul_I.comp contMDiff_snd).comp_contMDiffOn h2
  have h5 := (contMDiff_equivTangentBundleProd_symm
    (I := 𝓘(ℝ, Fin d → ℂ)) (M := SymmetricProductSpace S d) (I' := 𝓘(ℝ, ℂ)) (M' := S')
      (n := ∞)).comp_contMDiffOn (h3.prodMk h4)
  refine (((contMDiffOn_splitChart f hW hd hf hf').contMDiffOn_tangentMapWithin le_rfl
    Φ.open_source.uniqueMDiffOn).comp h5 fun a ha => ?_).congr fun a ha => ?_
  · exact Φ.map_target ha.2
  · have hy : a.2.1 ∈ Φ.target := ha.2
    have hd1 : mfderivWithin 𝓘(ℝ, Fin (d + 1) → ℂ) IP Φ.symm Φ.target a.2.1 =
        mfderiv 𝓘(ℝ, Fin (d + 1) → ℂ) IP Φ.symm a.2.1 :=
      mfderivWithin_of_isOpen Φ.open_target hy
    have hd2 : mfderivWithin IP 𝓘(ℝ, Fin (d + 1) → ℂ) Φ Φ.source (Φ.symm a.2.1) =
        mfderiv IP 𝓘(ℝ, Fin (d + 1) → ℂ) Φ (Φ.symm a.2.1) :=
      mfderivWithin_of_isOpen Φ.open_source (Φ.map_target hy)
    refine Bundle.TotalSpace.ext (Φ.right_inv hy).symm (heq_of_eq ?_)
    have hs : splitMap f hW hd χ (fun _ => F a.1) 0 a.2.1 =
        (splitDeriv f hW hd (Φ.symm a.2.1)).comp
          ((prodMulI (Scaling.scaleToI (χ (Φ.symm a.2.1).2)
              (Scaling.modelMap (F a.1 (Φ.symm a.2.1).1)))).comp (splitDerivInv f hW hd a.2.1)) :=
      if_pos hy
    refine Eq.trans (ContinuousLinearMap.ext_iff.1 hs a.2.2) ?_
    show splitDeriv f hW hd (Φ.symm a.2.1)
        (prodMulI (Scaling.scaleToI (χ (Φ.symm a.2.1).2)
            (Scaling.modelMap (F a.1 (Φ.symm a.2.1).1)))
          (splitDerivInv f hW hd a.2.1 a.2.2)) =
      mfderivWithin IP 𝓘(ℝ, Fin (d + 1) → ℂ) Φ Φ.source (Φ.symm a.2.1)
        ((Scaling.scaleToI (χ (Φ.symm a.2.1).2) (Scaling.modelMap (F a.1 (Φ.symm a.2.1).1))
            (mfderivWithin 𝓘(ℝ, Fin (d + 1) → ℂ) IP Φ.symm Φ.target a.2.1 a.2.2).1,
          Scaling.mulI ℂ
            (mfderivWithin 𝓘(ℝ, Fin (d + 1) → ℂ) IP Φ.symm Φ.target a.2.1 a.2.2).2) :
          (Fin d → ℂ) × ℂ)
    rw [hd1, hd2]
    rfl

variable {K₀ : Set S} {K₁ : Set S'} {V : Set (SymmetricProductSpace S d)} (hK₀ : IsCompact K₀)
  (hK₀f : K₀ ⊆ f.source) (hK₁ : IsCompact K₁) (hK₁W : K₁ ⊆ W)
  (hV : SymmetricProductSpace.mk '' {p : Fin d → S | ¬ Function.Injective p} ⊆ V)
  (hVK : ∀ x, (∃ a ∈ points x, a ∉ K₀) → x ∈ V)
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}
  (hg : ∀ (p : S) (v w : ℂ), g.inner p (Complex.I * v) (Complex.I * w) = g.inner p v w)
  (hF : ∀ z ∈ s, IsNearlySymmetricPathFor SymmetricProductSpace.mk V g fun _ => F z)
  (hχ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ χ) (hχI : ∀ e, χ e ∈ Icc (0 : ℝ) 1)
  (hχ0 : ∀ e ∉ K₁, χ e = 0)

include hf hf' hK₀ hK₀f hK₁ hK₁W hV hVK hg hF hχ hχI hχ0 in
/-- **The split structures of a smooth family are a smooth family.** -/
theorem contMDiffOn_splitPath_family
    (hsm : ContMDiffOn (𝓘(ℝ, P).prod 𝓘(ℝ, Fin d → ℂ).tangent) 𝓘(ℝ, Fin d → ℂ).tangent ∞
      (fun a : P × TangentBundle 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d) =>
        (⟨a.2.1, F a.1 a.2.1 a.2.2⟩ :
          TangentBundle 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))) (s ×ˢ univ)) :
    ContMDiffOn (𝓘(ℝ, P).prod 𝓘(ℝ, Fin (d + 1) → ℂ).tangent) 𝓘(ℝ, Fin (d + 1) → ℂ).tangent ∞
      (fun a : P × TangentBundle 𝓘(ℝ, Fin (d + 1) → ℂ) (SymmetricProductSpace S' (d + 1)) =>
        (⟨a.2.1, splitPath f hW hd χ (fun _ => F a.1) 0 a.2.1 a.2.2⟩ :
          TangentBundle 𝓘(ℝ, Fin (d + 1) → ℂ) (SymmetricProductSpace S' (d + 1))))
      (s ×ˢ univ) := by
  set Φ := splitChart (d := d) f hW hd
  have hproj : Continuous fun a : P × TangentBundle 𝓘(ℝ, Fin (d + 1) → ℂ)
      (SymmetricProductSpace S' (d + 1)) => a.2.1 :=
    (FiberBundle.continuous_proj _ _).comp continuous_snd
  intro a ha
  by_cases hy : a.2.1 ∈ Φ.target
  · exact (contMDiffWithinAt_inter ((Φ.open_target.preimage hproj).mem_nhds hy)).1
      (contMDiffOn_splitPath_family_target f hW hd hf hf' (contMDiffOn_scaleToI_family hsm
        fun z hz t ht x => isUnit_scaling hV hg (hF z hz) (left_mem_Icc.2 zero_le_one) ht x) hχ hχI
        a ⟨ha, hy⟩)
  · have hyN : a.2.1 ∈ (splitChart (d := d) f hW hd '' ({x | ∀ a ∈ points x, a ∈ K₀} ×ˢ K₁))ᶜ := by
      rintro ⟨p, hp, he⟩
      exact hy (he ▸ Φ.map_source ((mem_splitChart_source f hW hd).2
        ⟨fun x hx => hK₀f (hp.1 x hx), hK₁W hp.2⟩))
    refine (contMDiffWithinAt_inter (((isClosed_splitCore f hW hd hK₀ hK₀f hK₁
      hK₁W).isOpen_compl.preimage hproj).mem_nhds hyN)).1 ?_
    refine (show ContMDiffOn _ _ _ _ ((s ×ˢ univ) ∩ (fun a : P × TangentBundle
      𝓘(ℝ, Fin (d + 1) → ℂ) (SymmetricProductSpace S' (d + 1)) => a.2.1) ⁻¹'
      (splitChart (d := d) f hW hd '' ({x | ∀ a ∈ points x, a ∈ K₀} ×ˢ K₁))ᶜ) from ?_) a ⟨ha, hyN⟩
    refine ((ComplexStructurePath.contMDiff_tangent_smul_I.comp
      contMDiff_snd).contMDiffOn).congr fun r hr => ?_
    exact Bundle.TotalSpace.ext rfl (heq_of_eq (splitPath_apply_of_mem (J := fun _ => F r.1) f hW hd
      hf hf' hVK (hF r.1 hr.1.1) hχ0 (left_mem_Icc.2 zero_le_one) (Or.inl hr.2) r.2.2))

end Split

section Zone

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [Nonempty X]
  {c c₀ : BoundaryCoordinates X 1} {r B l : ℝ} {β : ℂ → ℝ} {m : ℕ}
  {χ₃ : SymmetricProductSpace X m → ℝ} {κ : AngleTorus → ℝ} {K₃ : Set (SymmetricProductSpace X m)}
  {χ : AngleTorus → ℝ} {V : Set (SymmetricProductSpace X (m + 1))}
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
    fun p : ModelSurface c => TangentSpace 𝓘(ℝ, ℂ) p}
  {F : P → ∀ x : SymmetricProductSpace X (m + 1),
    TangentSpace 𝓘(ℝ, Fin (m + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (m + 1) → ℂ) x}

/-- **The structures of a long neck of a smooth family are a smooth family.** -/
theorem contMDiffOn_stabPath_family (h : IsNeckZone c c₀ r B l β χ₃ κ K₃)
    (hV : ∀ x : SymmetricProductSpace X (m + 1),
      (∃ a ∈ points x, a ∈ (c₀.coord 0).source) → x ∈ V)
    (hF : ∀ z ∈ s, IsNearlySymmetricPathFor SymmetricProductSpace.mk (neckNearDiagonal c V) g
      (neckBasePath c χ fun _ => F z))
    (hsm : ContMDiffOn (𝓘(ℝ, P).prod 𝓘(ℝ, Fin (m + 1 + 1) → ℂ).tangent)
      𝓘(ℝ, Fin (m + 1 + 1) → ℂ).tangent ∞
      (fun a : P × TangentBundle 𝓘(ℝ, Fin (m + 1 + 1) → ℂ)
          (SymmetricProductSpace (ModelSurface c) (m + 1 + 1)) =>
        (⟨a.2.1, neckBasePath c χ (fun _ => F a.1) 0 a.2.1 a.2.2⟩ :
          TangentBundle 𝓘(ℝ, Fin (m + 1 + 1) → ℂ)
            (SymmetricProductSpace (ModelSurface c) (m + 1 + 1)))) (s ×ˢ univ)) :
    ContMDiffOn (𝓘(ℝ, P).prod 𝓘(ℝ, Fin (m + 1 + 1) → ℂ).tangent)
      𝓘(ℝ, Fin (m + 1 + 1) → ℂ).tangent ∞
      (fun a : P × TangentBundle 𝓘(ℝ, Fin (m + 1 + 1) → ℂ)
          (SymmetricProductSpace (ModelSurface c) (m + 1 + 1)) =>
        (⟨a.2.1, stabPath c c₀ r χ χ₃ κ l β (fun _ => F a.1) 0 a.2.1 a.2.2⟩ :
          TangentBundle 𝓘(ℝ, Fin (m + 1 + 1) → ℂ)
            (SymmetricProductSpace (ModelSurface c) (m + 1 + 1)))) (s ×ˢ univ) :=
  contMDiffOn_chartChange_family (F := fun z => neckBasePath c χ (fun _ => F z) 0)
    (contMDiffOn_zoneChart _ _ _ _ _ _ _ (contMDiffOn_oldPiece c).1 (contMDiffOn_oldPiece c).2
      (contMDiffOn_neckAnnulus c₀ r).2 (contMDiffOn_puncturedPiece c).1)
    (contMDiffOn_zoneChart_symm _ _ _ _ _ _ _ (contMDiffOn_oldPiece c).1 (contMDiffOn_oldPiece c).2
      (contMDiffOn_neckAnnulus c₀ r).1 (contMDiffOn_puncturedPiece c).2)
    (contMDiffOn_zoneField h.contMDiffOn_neckTwist fun _ hq => (h.norm_neckTwist_le hq).1) hsm
    h.isCompact_zoneCore h.zoneCore_subset fun z hz _ hq hqK u =>
      zoneDeriv_zoneField _ _ _ _ _ _ _ (contMDiffOn_oldPiece c).1 (contMDiffOn_oldPiece c).2
        (contMDiffOn_neckAnnulus c₀ r).2 (contMDiffOn_puncturedPiece c).1 (hF z hz)
        (h.mapsTo_neckNearDiagonal hV) (fun _ hq => (h.norm_neckTwist_le hq).1)
        (fun _ hq hqK => h.neckTwist_comm hq hqK) (left_mem_Icc.2 zero_le_one) hq hqK u

end Zone

end FurtherProofs.NeckTriangles

end
