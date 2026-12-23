/-
Products on two blocks of a symmetric product, scaled on the second.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.ScaledSplit
import Canon.Lemmas.FloerAnalysis.EN.Taming
import Canon.Lemmas.FloerAnalysis.Stab.SplitPath
import Canon.Lemmas.HeegaardFloer.ModuliTransport

/-!
# Scaled products on blocks

For disjoint open sets `U`, `W` of a Riemann surface, endomorphisms `K` of the tangent spaces at
the right tuples and a cut-off `χ` of the left tuples give, on the block of `U` and `W`, the
product of multiplication by `i` with `K` scaled towards `i` by `χ` of the left tuple, and
multiplication by `i` elsewhere.  They depend on `K` alone, so one formula serves paths and
families over other parameters.

## Main definitions

* `FloerTheory.BorderedUniqueness.blockMap`: these endomorphisms.
* `FloerTheory.BorderedUniqueness.blockPath`: the path that they make of a path.

## Main results

* `FloerTheory.BorderedUniqueness.contMDiffOn_blockMap`: smoothness over any parameters.
* `FloerTheory.BorderedUniqueness.mkDeriv_append`: the derivative of the union at ordered tuples.
-/

open scoped Manifold ContDiff Topology
open Set Filter SymmetricProductSpace FloerAnalysis HeegaardFloer

noncomputable section

namespace FloerTheory.BorderedUniqueness

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {dL dR : ℕ} {U W : Set S} (hU : IsOpen U) (hW : IsOpen W) (hd : Disjoint U W)

/-- The derivative of the union, between the model spaces. -/
abbrev appendDeriv (p : SymmetricProductSpace S dL × SymmetricProductSpace S dR) :
    ((Fin dL → ℂ) × (Fin dR → ℂ)) →L[ℝ] (Fin (dL + dR) → ℂ) :=
  mfderiv ((𝓘(ℝ, Fin dL → ℂ)).prod 𝓘(ℝ, Fin dR → ℂ)) 𝓘(ℝ, Fin (dL + dR) → ℂ)
    Stab.appendTuple p

/-- The derivative of the inverse of the block, between the model spaces. -/
abbrev blockDerivInv (y : SymmetricProductSpace S (dL + dR)) :
    (Fin (dL + dR) → ℂ) →L[ℝ] (Fin dL → ℂ) × (Fin dR → ℂ) :=
  mfderiv 𝓘(ℝ, Fin (dL + dR) → ℂ) ((𝓘(ℝ, Fin dL → ℂ)).prod 𝓘(ℝ, Fin dR → ℂ))
    (Stab.blockChart hU hW hd).symm y

include hU hW hd in
/-- The derivatives of the block and of its inverse are inverse to each other. -/
theorem appendDeriv_inverse {p : SymmetricProductSpace S dL × SymmetricProductSpace S dR}
    (hp : p ∈ (Stab.blockChart hU hW hd).source) :
    (∀ u, blockDerivInv hU hW hd (Stab.appendTuple p) (appendDeriv p u) = u) ∧
      ∀ u, appendDeriv p (blockDerivInv hU hW hd (Stab.appendTuple p) u) = u := by
  have hmd : (Stab.blockChart (a := dL) (b := dR) hU hW hd).MDifferentiable
      ((𝓘(ℝ, Fin dL → ℂ)).prod 𝓘(ℝ, Fin dR → ℂ)) 𝓘(ℝ, Fin (dL + dR) → ℂ) :=
    ⟨(Stab.contMDiffOn_blockChart_real hU hW hd).mdifferentiableOn (by simp),
      (Stab.contMDiffOn_blockChart_symm_real hU hW hd).mdifferentiableOn (by simp)⟩
  refine ⟨fun u => ContinuousLinearMap.ext_iff.1 (hmd.symm_comp_deriv hp) u, ?_⟩
  have h := hmd.comp_symm_deriv ((Stab.blockChart hU hW hd).map_source hp)
  rw [(Stab.blockChart hU hW hd).left_inv hp] at h
  exact fun u => ContinuousLinearMap.ext_iff.1 h u

include hU hW hd in
/-- **The derivative of the union commutes with `i`** on the block. -/
theorem appendDeriv_smul_I {p : SymmetricProductSpace S dL × SymmetricProductSpace S dR}
    (hp : p ∈ (Stab.blockChart hU hW hd).source) (v : Fin dL → ℂ) (τ : Fin dR → ℂ) :
    appendDeriv p (Complex.I • v, Complex.I • τ) = Complex.I • appendDeriv p (v, τ) := by
  have hc := ((Stab.contMDiffOn_blockChart hU hW hd).contMDiffAt
    ((Stab.blockChart hU hW hd).open_source.mem_nhds hp)).mdifferentiableAt (by simp) |>.hasMFDerivAt
  set D : (Fin dL → ℂ) × (Fin dR → ℂ) →L[ℂ] (Fin (dL + dR) → ℂ) :=
    mfderiv ((𝓘(ℂ, Fin dL → ℂ)).prod 𝓘(ℂ, Fin dR → ℂ)) 𝓘(ℂ, Fin (dL + dR) → ℂ)
      (Stab.blockChart hU hW hd) p with hD
  have hr : HasMFDerivAt ((𝓘(ℝ, Fin dL → ℂ)).prod 𝓘(ℝ, Fin dR → ℂ)) 𝓘(ℝ, Fin (dL + dR) → ℂ)
      Stab.appendTuple p (D.restrictScalars ℝ) :=
    ⟨hc.1, hc.2.restrictScalars ℝ⟩
  rw [show appendDeriv p = D.restrictScalars ℝ from hr.mfderiv]
  exact D.map_smul Complex.I (v, τ)

open Classical in
/-- On the block of `U` and `W` the product of `i` with `K`, scaled towards `i` by `χ` of the left
tuple; elsewhere multiplication by `i`. -/
def blockMap (χ : SymmetricProductSpace S dL → ℝ)
    (K : ∀ x : SymmetricProductSpace S dR,
      TangentSpace 𝓘(ℝ, Fin dR → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin dR → ℂ) x)
    (y : SymmetricProductSpace S (dL + dR)) : (Fin (dL + dR) → ℂ) →L[ℝ] (Fin (dL + dR) → ℂ) :=
  if y ∈ (Stab.blockChart (a := dL) (b := dR) hU hW hd).target then
    (appendDeriv ((Stab.blockChart hU hW hd).symm y)).comp
      (((Scaling.mulI (Fin dL → ℂ)).prodMap
          (Scaling.scaleToI (χ ((Stab.blockChart hU hW hd).symm y).1)
            (Scaling.modelMap (K ((Stab.blockChart hU hW hd).symm y).2)))).comp
        (blockDerivInv hU hW hd y))
  else Scaling.mulI (Fin (dL + dR) → ℂ)

/-- The path of scaled products that a path `J` of the right tuples gives. -/
def blockPath (χ : SymmetricProductSpace S dL → ℝ)
    (J : EndomorphismPath 𝓘(ℝ, Fin dR → ℂ) (SymmetricProductSpace S dR)) :
    EndomorphismPath 𝓘(ℝ, Fin (dL + dR) → ℂ) (SymmetricProductSpace S (dL + dR)) :=
  fun s y => blockMap hU hW hd χ (J s) y

variable {χ : SymmetricProductSpace S dL → ℝ}
  {K : ∀ x : SymmetricProductSpace S dR,
    TangentSpace 𝓘(ℝ, Fin dR → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin dR → ℂ) x}

include hU hW hd in
/-- **On the block the map is the product.** -/
theorem blockMap_apply {p : SymmetricProductSpace S dL × SymmetricProductSpace S dR}
    (hp : p ∈ (Stab.blockChart hU hW hd).source) (v : Fin dL → ℂ) (τ : Fin dR → ℂ) :
    blockMap hU hW hd χ K (Stab.appendTuple p) (appendDeriv p (v, τ)) =
      appendDeriv p (Complex.I • v, Scaling.scaleToI (χ p.1) (Scaling.modelMap (K p.2)) τ) := by
  have hinv := (appendDeriv_inverse hU hW hd hp).1 (v, τ)
  rw [blockMap, if_pos (show Stab.appendTuple p ∈ (Stab.blockChart hU hW hd).target from
    (Stab.blockChart hU hW hd).map_source hp)]
  show appendDeriv _ (ContinuousLinearMap.prodMap _ _ (blockDerivInv hU hW hd _ _)) = _
  rw [hinv, show (Stab.blockChart hU hW hd).symm (Stab.appendTuple p) = p from
    (Stab.blockChart hU hW hd).left_inv hp]
  rfl

include hU hW hd in
/-- Where the scaled map is `i`, so is the product. -/
theorem blockMap_eq_mulI {y : SymmetricProductSpace S (dL + dR)}
    (h : y ∈ (Stab.blockChart (a := dL) (b := dR) hU hW hd).target →
      Scaling.scaleToI (χ ((Stab.blockChart hU hW hd).symm y).1)
        (Scaling.modelMap (K ((Stab.blockChart hU hW hd).symm y).2)) =
          Scaling.mulI (Fin dR → ℂ)) :
    blockMap hU hW hd χ K y = Scaling.mulI (Fin (dL + dR) → ℂ) := by
  rw [blockMap]
  split_ifs with hy
  · refine ContinuousLinearMap.ext fun u => ?_
    have hp := (Stab.blockChart hU hW hd).map_target hy
    have hu : appendDeriv ((Stab.blockChart hU hW hd).symm y) (blockDerivInv hU hW hd y u) = u := by
      have := (appendDeriv_inverse hU hW hd hp).2 u
      rwa [show Stab.appendTuple ((Stab.blockChart hU hW hd).symm y) = y from
        (Stab.blockChart hU hW hd).right_inv hy] at this
    show appendDeriv _ (ContinuousLinearMap.prodMap _ _ (blockDerivInv hU hW hd y u)) = _
    rw [h hy]
    set w := blockDerivInv hU hW hd y u
    exact (appendDeriv_smul_I hU hW hd hp w.1 w.2).trans (congrArg (Complex.I • ·) hu)
  · rfl

include hU hW hd in
/-- The square of the product is minus the identity where that of the scaled map is. -/
theorem blockMap_mul_self {y : SymmetricProductSpace S (dL + dR)}
    (h : y ∈ (Stab.blockChart (a := dL) (b := dR) hU hW hd).target → ∀ τ,
      Scaling.scaleToI (χ ((Stab.blockChart hU hW hd).symm y).1)
        (Scaling.modelMap (K ((Stab.blockChart hU hW hd).symm y).2))
          (Scaling.scaleToI (χ ((Stab.blockChart hU hW hd).symm y).1)
            (Scaling.modelMap (K ((Stab.blockChart hU hW hd).symm y).2)) τ) = -τ)
    (w : Fin (dL + dR) → ℂ) :
    blockMap hU hW hd χ K y (blockMap hU hW hd χ K y w) = -w := by
  rw [blockMap]
  split_ifs with hy
  · set p := (Stab.blockChart hU hW hd).symm y
    have hp := (Stab.blockChart hU hW hd).map_target hy
    have hpy : Stab.appendTuple p = y := (Stab.blockChart hU hW hd).right_inv hy
    have hu : appendDeriv p (blockDerivInv hU hW hd y w) = w := by
      have := (appendDeriv_inverse hU hW hd hp).2 w
      rwa [hpy] at this
    simp only [ContinuousLinearMap.comp_apply]
    have hinv : ∀ z, blockDerivInv hU hW hd y (appendDeriv p z) = z := fun z => by
      have := (appendDeriv_inverse hU hW hd hp).1 z
      rwa [hpy] at this
    rw [hinv]
    refine Eq.trans ?_ (congrArg Neg.neg hu)
    rw [← map_neg]
    refine congrArg _ (Prod.ext ?_ (h hy _))
    show Complex.I • (Complex.I • (blockDerivInv hU hW hd y w).1) =
      -(blockDerivInv hU hW hd y w).1
    rw [smul_smul, Complex.I_mul_I, neg_one_smul]
  · show Complex.I • (Complex.I • w) = -w
    rw [smul_smul, Complex.I_mul_I, neg_one_smul]

include hU hW hd in
/-- **Smoothness on the block**, over any parameters: if the scaled right maps are smooth, so are
the products. -/
theorem contMDiffOn_blockMap {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {s : Set P}
    {F : P → ∀ x : SymmetricProductSpace S dR,
      TangentSpace 𝓘(ℝ, Fin dR → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin dR → ℂ) x}
    (hF : ContMDiffOn (𝓘(ℝ, P × ℝ).prod 𝓘(ℝ, Fin dR → ℂ).tangent) 𝓘(ℝ, Fin dR → ℂ).tangent ∞
      (fun a : (P × ℝ) × TangentBundle 𝓘(ℝ, Fin dR → ℂ) (SymmetricProductSpace S dR) =>
        (⟨a.2.1, Scaling.scaleToI a.1.2 (Scaling.modelMap (F a.1.1 a.2.1)) a.2.2⟩ :
          TangentBundle 𝓘(ℝ, Fin dR → ℂ) (SymmetricProductSpace S dR)))
      ((s ×ˢ Icc (0 : ℝ) 1) ×ˢ univ))
    (hχ : ContMDiff 𝓘(ℝ, Fin dL → ℂ) 𝓘(ℝ, ℝ) ∞ χ) (hχI : ∀ x, χ x ∈ Icc (0 : ℝ) 1) :
    ContMDiffOn (𝓘(ℝ, P).prod 𝓘(ℝ, Fin (dL + dR) → ℂ).tangent)
      𝓘(ℝ, Fin (dL + dR) → ℂ).tangent ∞
      (fun q : P × TangentBundle 𝓘(ℝ, Fin (dL + dR) → ℂ) (SymmetricProductSpace S (dL + dR)) =>
        (⟨q.2.1, blockMap hU hW hd χ (F q.1) q.2.1 q.2.2⟩ :
          TangentBundle 𝓘(ℝ, Fin (dL + dR) → ℂ) (SymmetricProductSpace S (dL + dR))))
      ((s ×ˢ univ) ∩
        (fun q => q.2.1) ⁻¹' (Stab.blockChart (a := dL) (b := dR) hU hW hd).target) := by
  set Φ := Stab.blockChart (a := dL) (b := dR) hU hW hd with hΦ
  let IP := (𝓘(ℝ, Fin dL → ℂ)).prod 𝓘(ℝ, Fin dR → ℂ)
  let Y := SymmetricProductSpace S (dL + dR)
  let T := TangentBundle 𝓘(ℝ, Fin (dL + dR) → ℂ) Y
  let e := equivTangentBundleProd 𝓘(ℝ, Fin dL → ℂ) (SymmetricProductSpace S dL) 𝓘(ℝ, Fin dR → ℂ)
    (SymmetricProductSpace S dR)
  let tm : T → _ := fun t => e (tangentMapWithin 𝓘(ℝ, Fin (dL + dR) → ℂ) IP Φ.symm Φ.target t)
  set D : Set (P × T) := (s ×ˢ univ) ∩ (fun q => q.2.1) ⁻¹' Φ.target with hD
  have h1 : ContMDiffOn (𝓘(ℝ, P).prod 𝓘(ℝ, Fin (dL + dR) → ℂ).tangent) IP.tangent ∞
      (fun q : P × T => tangentMapWithin 𝓘(ℝ, Fin (dL + dR) → ℂ) IP Φ.symm Φ.target q.2) D :=
    ((Stab.contMDiffOn_blockChart_symm_real hU hW hd).contMDiffOn_tangentMapWithin le_rfl
      Φ.open_target.uniqueMDiffOn).comp contMDiff_snd.contMDiffOn fun q hq => hq.2
  have h2 : ContMDiffOn (𝓘(ℝ, P).prod 𝓘(ℝ, Fin (dL + dR) → ℂ).tangent)
      (𝓘(ℝ, Fin dL → ℂ).tangent.prod 𝓘(ℝ, Fin dR → ℂ).tangent) ∞ (fun q : P × T => tm q.2) D :=
    contMDiff_equivTangentBundleProd.comp_contMDiffOn h1
  have hpt : ContMDiffOn (𝓘(ℝ, P).prod 𝓘(ℝ, Fin (dL + dR) → ℂ).tangent) 𝓘(ℝ, Fin dL → ℂ) ∞
      (fun q : P × T => (tm q.2).1.1) D :=
    ((Bundle.contMDiff_proj (TangentSpace 𝓘(ℝ, Fin dL → ℂ))).comp contMDiff_fst).comp_contMDiffOn h2
  have hst : ContMDiffOn (𝓘(ℝ, P).prod 𝓘(ℝ, Fin (dL + dR) → ℂ).tangent) 𝓘(ℝ, P × ℝ) ∞
      (fun q : P × T => (q.1, χ (tm q.2).1.1)) D :=
    contMDiff_fst.contMDiffOn.prodMk_space (hχ.comp_contMDiffOn hpt)
  have h3 : ContMDiffOn (𝓘(ℝ, P).prod 𝓘(ℝ, Fin (dL + dR) → ℂ).tangent)
      𝓘(ℝ, Fin dR → ℂ).tangent ∞
      (fun q : P × T =>
        (fun w : (P × ℝ) × TangentBundle 𝓘(ℝ, Fin dR → ℂ) (SymmetricProductSpace S dR) =>
          (⟨w.2.1, Scaling.scaleToI w.1.2 (Scaling.modelMap (F w.1.1 w.2.1)) w.2.2⟩ :
            TangentBundle 𝓘(ℝ, Fin dR → ℂ) (SymmetricProductSpace S dR)))
          ((q.1, χ (tm q.2).1.1), (tm q.2).2)) D :=
    hF.comp (hst.prodMk (contMDiff_snd.comp_contMDiffOn h2))
      fun q hq => ⟨⟨hq.1.1, hχI _⟩, mem_univ _⟩
  have h4 : ContMDiffOn (𝓘(ℝ, P).prod 𝓘(ℝ, Fin (dL + dR) → ℂ).tangent)
      𝓘(ℝ, Fin dL → ℂ).tangent ∞
      (fun q : P × T =>
        (⟨(tm q.2).1.1, Scaling.mulI (Fin dL → ℂ) (tm q.2).1.2⟩ :
          TangentBundle 𝓘(ℝ, Fin dL → ℂ) (SymmetricProductSpace S dL))) D :=
    (ComplexStructurePath.contMDiff_tangent_smul_I.comp contMDiff_fst).comp_contMDiffOn h2
  have h5 := (contMDiff_equivTangentBundleProd_symm
    (I := 𝓘(ℝ, Fin dL → ℂ)) (M := SymmetricProductSpace S dL) (I' := 𝓘(ℝ, Fin dR → ℂ))
      (M' := SymmetricProductSpace S dR) (n := ∞)).comp_contMDiffOn (h4.prodMk h3)
  refine (((Stab.contMDiffOn_blockChart_real hU hW hd).contMDiffOn_tangentMapWithin le_rfl
    Φ.open_source.uniqueMDiffOn).comp h5 fun q hq => ?_).congr fun q hq => ?_
  · exact Φ.map_target hq.2
  · have hy : q.2.1 ∈ Φ.target := hq.2
    have hd1 : mfderivWithin 𝓘(ℝ, Fin (dL + dR) → ℂ) IP Φ.symm Φ.target q.2.1 =
        mfderiv 𝓘(ℝ, Fin (dL + dR) → ℂ) IP Φ.symm q.2.1 :=
      mfderivWithin_of_isOpen Φ.open_target hy
    have hd2 : mfderivWithin IP 𝓘(ℝ, Fin (dL + dR) → ℂ) Φ Φ.source (Φ.symm q.2.1) =
        mfderiv IP 𝓘(ℝ, Fin (dL + dR) → ℂ) Φ (Φ.symm q.2.1) :=
      mfderivWithin_of_isOpen Φ.open_source (Φ.map_target hy)
    refine Bundle.TotalSpace.ext (Φ.right_inv hy).symm (heq_of_eq ?_)
    have hs : blockMap hU hW hd χ (F q.1) q.2.1 =
        (appendDeriv (Φ.symm q.2.1)).comp
          (((Scaling.mulI (Fin dL → ℂ)).prodMap (Scaling.scaleToI (χ (Φ.symm q.2.1).1)
              (Scaling.modelMap (F q.1 (Φ.symm q.2.1).2)))).comp
            (blockDerivInv hU hW hd q.2.1)) :=
      if_pos hy
    refine Eq.trans (ContinuousLinearMap.ext_iff.1 hs q.2.2) ?_
    show appendDeriv (Φ.symm q.2.1)
        (ContinuousLinearMap.prodMap (Scaling.mulI (Fin dL → ℂ))
          (Scaling.scaleToI (χ (Φ.symm q.2.1).1) (Scaling.modelMap (F q.1 (Φ.symm q.2.1).2)))
          (blockDerivInv hU hW hd q.2.1 q.2.2)) =
      mfderivWithin IP 𝓘(ℝ, Fin (dL + dR) → ℂ) Φ Φ.source (Φ.symm q.2.1)
        ((Scaling.mulI (Fin dL → ℂ)
            (mfderivWithin 𝓘(ℝ, Fin (dL + dR) → ℂ) IP Φ.symm Φ.target q.2.1 q.2.2).1,
          Scaling.scaleToI (χ (Φ.symm q.2.1).1) (Scaling.modelMap (F q.1 (Φ.symm q.2.1).2))
            (mfderivWithin 𝓘(ℝ, Fin (dL + dR) → ℂ) IP Φ.symm Φ.target q.2.1 q.2.2).2) :
          (Fin dL → ℂ) × (Fin dR → ℂ))
    rw [hd1, hd2]
    rfl

omit [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] in
/-- The tuples of points of a compact set are compact. -/
theorem isCompact_setOf_forall_mem_points {n : ℕ} {C : Set S} (hC : IsCompact C) :
    IsCompact {x : SymmetricProductSpace S n | ∀ p ∈ points x, p ∈ C} := by
  have h : {x : SymmetricProductSpace S n | ∀ p ∈ points x, p ∈ C} =
      SymmetricProductSpace.mk '' (Set.univ.pi fun _ : Fin n => C) := by
    ext x
    obtain ⟨p, rfl⟩ := mk_surjective x
    constructor
    · exact fun h => ⟨p, fun k _ => h _ (mem_points_mk.2 ⟨k, rfl⟩), rfl⟩
    · rintro ⟨r, hr, he⟩ x hx
      rw [← he] at hx
      obtain ⟨k, rfl⟩ := mem_points_mk.1 hx
      exact hr k (mem_univ k)
  rw [h]
  exact (isCompact_univ_pi fun _ => hC).image SymmetricProductSpace.mk.continuous

include hU hW hd in
omit [ChartedSpace ℂ S] [RiemannSurface S] in
/-- The pairs of two parts of the block lie in its domain. -/
theorem coreBox_subset_source {C K₀ : Set S} (hC : C ⊆ U) (hK : K₀ ⊆ W) :
    coreBox (dL := dL) (dR := dR) C K₀ ⊆ (Stab.blockChart hU hW hd).source :=
  fun _ hq => (Stab.mem_blockChart_source hU hW hd).2
    ⟨fun a ha => hC (hq.1 a ha), fun a ha => hK (hq.2 a ha)⟩

include hU hW hd in
/-- The unions of pairs of two compact parts of the block are a closed set. -/
theorem isClosed_image_coreBox {C K₀ : Set S} (hCc : IsCompact C) (hKc : IsCompact K₀)
    (hC : C ⊆ U) (hK : K₀ ⊆ W) :
    IsClosed (Stab.appendTuple '' coreBox (dL := dL) (dR := dR) C K₀) :=
  (((isCompact_setOf_forall_mem_points hCc).prod
    (isCompact_setOf_forall_mem_points hKc)).image_of_continuousOn
      ((Stab.blockChart hU hW hd).continuousOn.mono
        (coreBox_subset_source hU hW hd hC hK))).isClosed

/-- At ordered tuples the derivative of the union is that of the quotient map. -/
theorem mkDeriv_append (l : Fin dL → S) (r : Fin dR → S) (α : Fin dL → ℂ) (v : Fin dR → ℂ) :
    mkDeriv (Fin.append l r) (Fin.append α v) =
      appendDeriv (SymmetricProductSpace.mk l, SymmetricProductSpace.mk r)
        (mkDeriv l α, mkDeriv r v) := by
  let Ia := ModelWithCorners.pi fun _ : Fin dL => 𝓘(ℝ, ℂ)
  let Ib := ModelWithCorners.pi fun _ : Fin dR => 𝓘(ℝ, ℂ)
  let Iab := ModelWithCorners.pi fun _ : Fin (dL + dR) => 𝓘(ℝ, ℂ)
  let G : (Fin dL → S) × (Fin dR → S) → Fin (dL + dR) → S := fun q => Fin.append q.1 q.2
  let P : Fin (dL + dR) → ((Fin dL → ℂ) × (Fin dR → ℂ) →L[ℝ] ℂ) := Fin.append
    (fun i => (ContinuousLinearMap.proj i).comp
      (ContinuousLinearMap.fst ℝ (Fin dL → ℂ) (Fin dR → ℂ)))
    fun k => (ContinuousLinearMap.proj k).comp
      (ContinuousLinearMap.snd ℝ (Fin dL → ℂ) (Fin dR → ℂ))
  let L : (Fin dL → ℂ) × (Fin dR → ℂ) →L[ℝ] (Fin (dL + dR) → ℂ) := ContinuousLinearMap.pi P
  have hG : HasMFDerivAt (Ia.prod Ib) Iab G (l, r) L := by
    refine Stab.hasMFDerivAt_pi_iff.2 fun i => ?_
    refine Fin.addCases (fun i => ?_) (fun k => ?_) i
    · have h1 : HasMFDerivAt (Ia.prod Ib) 𝓘(ℝ, ℂ) (fun q : (Fin dL → S) × (Fin dR → S) => q.1 i)
          (l, r) ((ContinuousLinearMap.proj i).comp
            (ContinuousLinearMap.fst ℝ (Fin dL → ℂ) (Fin dR → ℂ))) :=
        HasMFDerivAt.comp (l, r) (g := fun q : Fin dL → S => q i)
          (f := fun q : (Fin dL → S) × (Fin dR → S) => q.1) (Stab.hasMFDerivAt_apply i l)
          (hasMFDerivAt_fst (l, r))
      rw [show (fun q => G q (Fin.castAdd dR i)) = fun q => q.1 i from
        funext fun q => Fin.append_left _ _ _]
      exact h1.congr_mfderiv (ContinuousLinearMap.ext fun z => by simp [L, P])
    · have h1 : HasMFDerivAt (Ia.prod Ib) 𝓘(ℝ, ℂ) (fun q : (Fin dL → S) × (Fin dR → S) => q.2 k)
          (l, r) ((ContinuousLinearMap.proj k).comp
            (ContinuousLinearMap.snd ℝ (Fin dL → ℂ) (Fin dR → ℂ))) :=
        HasMFDerivAt.comp (l, r) (g := fun q : Fin dR → S => q k)
          (f := fun q : (Fin dL → S) × (Fin dR → S) => q.2) (Stab.hasMFDerivAt_apply k r)
          (hasMFDerivAt_snd (l, r))
      rw [show (fun q => G q (Fin.natAdd dL k)) = fun q => q.2 k from
        funext fun q => Fin.append_right _ _ _]
      exact h1.congr_mfderiv (ContinuousLinearMap.ext fun z => by simp [L, P])
  have hmk : ∀ {n : ℕ} (q : Fin n → S), HasMFDerivAt (ModelWithCorners.pi fun _ : Fin n => 𝓘(ℝ, ℂ))
      𝓘(ℝ, Fin n → ℂ) (SymmetricProductSpace.mk : (Fin n → S) → SymmetricProductSpace S n) q
      (mkDeriv q) := fun {n} q =>
    ((contMDiff_mk_real (S := S) (d := n) q).mdifferentiableAt one_ne_zero).hasMFDerivAt
  have hl := HasMFDerivAt.comp (l, r) (hmk (G (l, r))) hG
  obtain ⟨φ, hφ, hp, hq, hev⟩ := Stab.exists_appendTuple_inChart
    (SymmetricProductSpace.mk l, SymmetricProductSpace.mk r)
  have hc {n : ℕ} := IsManifold.subset_maximalAtlas (n := ∞) (I := 𝓘(ℝ, Fin n → ℂ))
    (chart_mem_atlas_symmetricProduct (d := n) hφ)
  have hΦ : HasMFDerivAt ((𝓘(ℝ, Fin dL → ℂ)).prod 𝓘(ℝ, Fin dR → ℂ)) 𝓘(ℝ, Fin (dL + dR) → ℂ)
      Stab.appendTuple (SymmetricProductSpace.mk l, SymmetricProductSpace.mk r)
      (appendDeriv (SymmetricProductSpace.mk l, SymmetricProductSpace.mk r)) :=
    (((contMDiffAt_iff_of_mem_maximalAtlas (n := ∞) (IsManifold.mem_maximalAtlas_prod hc hc) hc hp
      hq).2 ⟨Stab.continuous_appendTuple.continuousAt,
        ((Stab.contDiff_mulCoefficients.restrict_scalars ℝ).contDiffAt.congr_of_eventuallyEq
          hev).contDiffWithinAt⟩).mdifferentiableAt (by simp)).hasMFDerivAt
  have hin : HasMFDerivAt (Ia.prod Ib) ((𝓘(ℝ, Fin dL → ℂ)).prod 𝓘(ℝ, Fin dR → ℂ))
      (Prod.map (SymmetricProductSpace.mk : (Fin dL → S) → SymmetricProductSpace S dL)
        (SymmetricProductSpace.mk : (Fin dR → S) → SymmetricProductSpace S dR)) (l, r)
      ((mkDeriv l).prodMap (mkDeriv r)) :=
    (HasMFDerivAt.prodMap (p := (l, r)) (hmk l) (hmk r)).congr_mfderiv
      (by rw [(hmk l).mfderiv, (hmk r).mfderiv]; rfl)
  have hrt := HasMFDerivAt.comp (l, r) hΦ hin
  have heq : Stab.appendTuple ∘
      (Prod.map (SymmetricProductSpace.mk : (Fin dL → S) → SymmetricProductSpace S dL)
        (SymmetricProductSpace.mk : (Fin dR → S) → SymmetricProductSpace S dR)) =
      (SymmetricProductSpace.mk : (Fin (dL + dR) → S) → SymmetricProductSpace S (dL + dR)) ∘ G :=
    funext fun q => Stab.appendTuple_mk q.1 q.2
  have h := hasMFDerivAt_unique (heq ▸ hrt) hl
  have hv := ContinuousLinearMap.ext_iff.1 h ((α, v) : (Fin dL → ℂ) × (Fin dR → ℂ))
  refine Eq.trans ?_ hv.symm
  show mkDeriv (G (l, r)) _ = mkDeriv (G (l, r)) (L (α, v))
  congr 1
  funext i
  refine Fin.addCases (fun i => ?_) (fun k => ?_) i <;> simp [L, P]

end FloerTheory.BorderedUniqueness

end
