/-
The product of an odd torus and the circle as a product of a two-orbifold and the circle.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.CylinderMap
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.BySections
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.CylinderMatrix
import Canon.Lemmas.FurtherProofs.InstantonKnot.OddTori.ConstantFrame
import Canon.Lemmas.FurtherProofs.InstantonKnot.OddTori.TorusLine
import Canon.Lemmas.FurtherProofs.Orbifold.Join.Ring
import Canon.Lemmas.FurtherProofs.Orbifold.Plain.Windows
import Canon.Lemmas.FurtherProofs.Orbifold.TorusRing.Cover
import Canon.Lemmas.FurtherProofs.Orbifold.TorusRing.Symmetry

/-!
# The three-torus as a product

The three-torus is the product of the circle and any torus with an odd bundle, and its bundle comes
from that bundle.

## Main definitions

* `FurtherProofs.Orbifold.TorusRing.IsOddFrame G₀ φ V`: coordinates of an odd torus with a frame
  of its bundle.
* `FurtherProofs.Orbifold.TorusRing.ringMap ψ`: the map of the three-torus to the product.
* `FurtherProofs.Orbifold.TorusRing.fibreMap V`: the isomorphisms of the fibres.

## Main results

* `FurtherProofs.Orbifold.TorusRing.IsTorusMap.exists_isOddFrame`: odd tori have such frames.
* `FurtherProofs.Orbifold.TorusRing.IsOddFrame.bijective_ringMap`: the map is bijective.
* `FurtherProofs.Orbifold.TorusRing.IsOddFrame.exists_isCoveredAt`: **the bundle** over the
  three-torus comes from the torus.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter Module
open Manifold (FlatTorus)
open Manifold.FlatTorus (proj)

noncomputable section

namespace FurtherProofs.Orbifold.TorusRing

variable {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] {H₀ : Type*} [TopologicalSpace H₀]
  {I₀ : ModelWithCorners ℝ E₀ H₀} {N : Type*} [TopologicalSpace N] [ChartedSpace H₀ N]
  [IsManifold I₀ ∞ N] {T₀ : InstantonKnot.MetricFrame I₀ N 2} {φ : ℝ × ℝ → N}

/-- Euclidean space as the product of the line and the plane. -/
private def split : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] ℝ × ℝ × ℝ where
  toFun y := (y 0, y 1, y 2)
  invFun p := !₂[p.1, p.2.1, p.2.2]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv y := by
    ext i
    fin_cases i <;> rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i
    exacts [continuous_fst, continuous_fst.comp continuous_snd, continuous_snd.comp continuous_snd]

private theorem split_apply (y : EuclideanSpace ℝ (Fin 3)) : split y = (y 0, y 1, y 2) := rfl

private theorem split_single (l : Fin 3) : split (EuclideanSpace.single l 1) =
    ((1 : Matrix (Fin 3) (Fin 3) ℝ) l 0,
      ∑ i : Fin 2, (1 : Matrix (Fin 3) (Fin 3) ℝ) l i.succ • Basis.finTwoProd ℝ i) := by
  rw [split_apply, Fin.sum_univ_two]
  fin_cases l <;> simp [Matrix.one_apply]

/-- The derivative of a branch of the inverse of the projection is the identity. -/
private theorem mfderiv_eq_id {g : FlatTorus 3 → EuclideanSpace ℝ (Fin 3)} {x : FlatTorus 3}
    (hg : MDifferentiableAt (𝓡 3) (𝓡 3) g x) (h : ∀ᶠ z in 𝓝 x, proj (g z) = z) :
    mfderiv (𝓡 3) (𝓡 3) g x = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)) := by
  have h1 := mfderiv_comp x ((FlatTorus.contMDiff_proj ∞ (g x)).mdifferentiableAt (by simp)) hg
  have h2 : proj ∘ g =ᶠ[𝓝 x] id := h
  rw [h2.mfderiv_eq, mfderiv_id, FlatTorus.mfderiv_proj] at h1
  exact h1.symm

/-- The product of the circle and a torus locally is the product of the line and the torus. -/
theorem KeepsOrientation.exists_isPositive (h : KeepsOrientation T₀ φ)
    (y : EuclideanSpace ℝ (Fin 3)) : ∃ j : OpenPartialHomeomorph (FlatTorus 3) (ℝ × N),
      proj y ∈ j.source ∧ (∀ x ∈ j.source, ∃ y, proj y = x ∧
        ∀ᶠ z in 𝓝 y, j (proj z) = (z 0, φ (z 1, z 2))) ∧
          (InstantonKnot.cubeTorus 3).IsPositive T₀.cylinder j ∧
            ∃ B : Matrix (Fin 2) (Fin 2) ℝ, 0 < B.det ∧
              (InstantonKnot.cubeTorus 3).derivMatrix T₀.cylinder j (proj y) =
                InstantonKnot.cylinderTurn B := by
  obtain ⟨Φ, hy, hΦ⟩ := FlatTorus.isLocalDiffeomorph_proj ∞ y
  obtain ⟨c, hc, hcφ, hp⟩ := h (y 1, y 2)
  let i := Φ.toOpenPartialHomeomorph.symm.trans split.toHomeomorph.toOpenPartialHomeomorph
  have hi (z) (hz : z ∈ Φ.source) : i (proj z) = (z 0, z 1, z 2) := by
    rw [hΦ hz]
    exact congrArg split (Φ.left_inv hz)
  have h0 : ContMDiffOn (𝓡 3) (𝓡 3) ∞ Φ.toOpenPartialHomeomorph.symm Φ.target :=
    Φ.contMDiffOn_invFun
  let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := .fst ℝ ℝ (ℝ × ℝ) ∘L split.toContinuousLinearMap
  let L' : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × ℝ :=
    .snd ℝ ℝ (ℝ × ℝ) ∘L split.toContinuousLinearMap
  have hd {x} (hx : x ∈ Φ.target) (l : Fin 3) : mfderiv (𝓡 3) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ × ℝ)) i x
      ((InstantonKnot.cubeTorus 3).frame l x) =
        ∑ m, (1 : Matrix (Fin 3) (Fin 3) ℝ) l m • planeFrame.cylinder.frame m (i x) := by
    have h3 := (h0.contMDiffAt (Φ.open_target.mem_nhds hx)).mdifferentiableAt (by simp)
    have h4 := mfderiv_eq_id h3 (by
      filter_upwards [Φ.open_target.mem_nhds hx] with z hz
      exact (hΦ (Φ.map_target hz)).trans (Φ.right_inv hz))
    have h5 := ((L.hasMFDerivAt (x := Φ.toOpenPartialHomeomorph.symm x)).comp x
      h3.hasMFDerivAt).prodMk ((L'.hasMFDerivAt).comp x h3.hasMFDerivAt)
    have h6 : mfderiv (𝓡 3) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ × ℝ)) i x (EuclideanSpace.single l 1) =
        split (EuclideanSpace.single l 1) := by
      refine (congrArg (fun M : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × ℝ × ℝ =>
        M (EuclideanSpace.single l 1)) h5.mfderiv).trans ?_
      rw [h4]
      rfl
    exact h6.trans ((split_single l).trans (InstantonKnot.sum_smul_cylinderFrame
      (e := planeFrame.frame) ((1 : Matrix (Fin 3) (Fin 3) ℝ) l) (i x)).symm)
  have h1 : (InstantonKnot.cubeTorus 3).IsPositive planeFrame.cylinder i := by
    refine ⟨?_, ?_, fun x hx => ⟨1, by simp, hd hx.1⟩⟩
    · exact ((L.contDiff.contMDiff.comp_contMDiffOn h0).prodMk
        (L'.contDiff.contMDiff.comp_contMDiffOn h0)).mono fun z hz => hz.1
    · let R : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
        split.symm.toContinuousLinearMap ∘L .inl ℝ ℝ (ℝ × ℝ)
      let R' : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
        split.symm.toContinuousLinearMap ∘L .inr ℝ ℝ (ℝ × ℝ)
      have h3 : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ × ℝ)) (𝓡 3) ∞ split.symm :=
        ((R.contDiff.contMDiff.comp contMDiff_fst).add
          (R'.contDiff.contMDiff.comp contMDiff_snd)).congr fun p => by
            refine Eq.trans (congrArg split.symm ?_) (map_add split.symm (p.1, 0) (0, p.2))
            simp
      exact Φ.contMDiffOn_toFun.comp h3.contMDiffOn fun p hp => hp.2
  have h2 : planeFrame.cylinder.IsPositive T₀.cylinder ((OpenPartialHomeomorph.refl ℝ).prod c) :=
    InstantonKnot.MetricFrame.isPositive_prod contDiffOn_id contDiffOn_id hp.contMDiffOn
      hp.contMDiffOn_symm fun t _ x hx => by
        obtain ⟨B, hB, hB'⟩ := hp.exists_matrix x hx
        refine ⟨B, ?_, hB'⟩
        show 0 < _root_.deriv id t * _
        rwa [deriv_id, one_mul]
  have hy' : proj y ∈ Φ.target := by
    rw [hΦ hy]
    exact Φ.map_source hy
  refine ⟨i.trans ((OpenPartialHomeomorph.refl ℝ).prod c), ?_, ?_, h1.trans h2,
    planeFrame.derivMatrix T₀ c (y 1, y 2), ?_, ?_⟩
  · refine ⟨⟨hy', mem_univ _⟩, ?_⟩
    exact (congrArg (· ∈ ((OpenPartialHomeomorph.refl ℝ).prod c).source) (hi y hy)).mpr
      ⟨mem_univ _, hc⟩
  · rintro x ⟨⟨hx, -⟩, hx'⟩
    obtain ⟨y, hy, rfl⟩ : ∃ y ∈ Φ.source, proj y = x :=
      ⟨_, Φ.map_target hx, (hΦ (Φ.map_target hx)).trans (Φ.right_inv hx)⟩
    have h4 := (congrArg (· ∈ ((OpenPartialHomeomorph.refl ℝ).prod c).source) (hi y hy)).mp hx'
    have h3 : Continuous fun z : EuclideanSpace ℝ (Fin 3) => (z 1, z 2) := by fun_prop
    refine ⟨y, rfl, ?_⟩
    filter_upwards [Φ.open_source.mem_nhds hy,
      h3.continuousAt.eventually_mem (c.open_source.mem_nhds h4.2)] with z hz hz'
    refine (congrArg ((OpenPartialHomeomorph.refl ℝ).prod c) (hi z hz)).trans ?_
    exact Prod.ext rfl (hcφ _ hz')
  · obtain ⟨B, hB, hB'⟩ := hp.exists_matrix _ hc
    have h3 : planeFrame.derivMatrix T₀ c (y 1, y 2) = B :=
      T₀.eq_of_sum_smul_frame_eq (x := c (y 1, y 2)) fun l =>
        (InstantonKnot.MetricFrame.mfderiv_frame_eq_sum planeFrame T₀ c _ l).symm.trans (hB' l)
    rwa [h3]
  · have h3 : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I₀ c (i (proj y)).2 := by
      rw [hi y hy]
      exact (hp.contMDiffOn.contMDiffAt (c.open_source.mem_nhds hc)).mdifferentiableAt (by simp)
    have h4 := InstantonKnot.MetricFrame.derivMatrix_comp (T := T₀.cylinder)
      (T' := planeFrame.cylinder) (T'' := InstantonKnot.cubeTorus 3) (f := i) (g := Prod.map id c)
      (x := proj y) (mdifferentiableAt_id.prodMap h3)
      ((h1.contMDiffOn.contMDiffAt (i.open_source.mem_nhds ⟨hy', mem_univ _⟩)).mdifferentiableAt
        (by simp))
    have h5 : (InstantonKnot.cubeTorus 3).derivMatrix planeFrame.cylinder i (proj y) = 1 :=
      planeFrame.cylinder.eq_of_sum_smul_frame_eq (x := i (proj y)) fun l =>
        (InstantonKnot.MetricFrame.mfderiv_frame_eq_sum (InstantonKnot.cubeTorus 3)
          planeFrame.cylinder i _ l).symm.trans (hd hy' l)
    rw [InstantonKnot.MetricFrame.derivMatrix_prodMap _ _ h3, h5, one_mul, hi y hy] at h4
    exact h4

variable {G₀ : InstantonKnot.QuaternionBundle T₀} {V : ℝ × ℝ → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}

variable (G₀) in
/-- The map `φ` of the plane onto a torus keeps the orientation, and the periods change the frame
`V` of the bundle by the conjugations with `i` and `j`. -/
structure IsOddFrame (φ : ℝ × ℝ → N) (V : ℝ × ℝ → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) : Prop
    extends IsTorusMap I₀ φ where
  keepsOrientation : KeepsOrientation T₀ φ
  isFrameAlong : G₀.IsFrameAlong φ V
  apply_add_left (z : ℝ × ℝ) (u : ℍ[ℝ]) : V (z + (1, 0)) u =
    V z (InstantonKnot.ofPair Complex.I 0 * u * (InstantonKnot.ofPair Complex.I 0)⁻¹)
  apply_add_right (z : ℝ × ℝ) (u : ℍ[ℝ]) : V (z + (0, 1)) u =
    V z (InstantonKnot.ofPair 0 1 * u * (InstantonKnot.ofPair 0 1)⁻¹)

/-- The isomorphisms of the fibres which belong to a frame over the plane. -/
def fibreMap (V : ℝ × ℝ → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) (x : FlatTorus 3) : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] :=
  (holonomy (FlatTorus.lift x)).trans (V (FlatTorus.lift x 1, FlatTorus.lift x 2))

/-- Sections in a frame along a map. -/
private theorem contDiffAt_symm_apply {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] {n : ℕ} {T : InstantonKnot.MetricFrame I M n}
    {F : InstantonKnot.QuaternionBundle T} {ψ : P → M} {V : P → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    (hV : F.IsFrameAlong ψ V) {f : P → ℍ[ℝ]} {z : P} {k : T.Index} (hk : ψ z ∈ T.source k)
    (hf : ContDiffAt ℝ ∞ (fun y => F.turn k (ψ y) (f y)) z) :
    ContDiffAt ℝ ∞ (fun y => (V y).symm (f y)) z := by
  let b := stdOrthonormalBasis ℝ ℍ[ℝ]
  have h1 (y : P) : (V y).symm (f y) =
      ∑ i, inner ℝ (F.turn k (ψ y) (V y (b i))) (F.turn k (ψ y) (f y)) • b i := by
    conv_lhs => rw [← b.sum_repr' ((V y).symm (f y))]
    refine Finset.sum_congr rfl fun i _ => congrArg (· • b i) ?_
    rw [LinearIsometryEquiv.inner_map_map, ← (V y).inner_map_map,
      LinearIsometryEquiv.apply_symm_apply]
  simp only [h1]
  exact ContDiffAt.sum fun i _ => ((hV.contDiffAt (b i) hk).inner ℝ hf).smul contDiffAt_const

namespace IsOddFrame

variable (h : IsOddFrame G₀ φ V)
include h

theorem fibreMap_proj (y : EuclideanSpace ℝ (Fin 3)) :
    fibreMap V (proj y) = (holonomy y).trans (V (y 1, y 2)) := by
  refine FlatTorus.eq_of_proj_eq_of_forall_add_single
    (g := fun y => (holonomy y).trans (V (y 1, y 2))) (fun k y => LinearIsometryEquiv.ext
      fun p => ?_) (FlatTorus.proj_lift _)
  have h1 : InstantonKnot.ofPair Complex.I 0 ≠ 0 := fun h => by
    simpa using congrArg QuaternionAlgebra.imI h
  have h2 : InstantonKnot.ofPair 0 1 ≠ 0 := fun h => by
    simpa using congrArg QuaternionAlgebra.imJ h
  show V _ (holonomy (y + EuclideanSpace.single k 1) p) = V _ (holonomy y p)
  rw [holonomy_add_single]
  have h3 := mul_signTurn (holonomy y p)
  have h4 (i : Fin 3) : (y + EuclideanSpace.single k (1 : ℝ)) i = y i + if i = k then 1 else 0 := by
    simp
  simp only [h4]
  fin_cases k
  · simp [signTurn_one]
  · have h5 := h.apply_add_left (y 1, y 2) (signTurn (-1) 1 (holonomy y p))
    rw [h3.1, mul_inv_cancel_right₀ h1] at h5
    simpa using h5
  · have h5 := h.apply_add_right (y 1, y 2) (signTurn 1 (-1) (holonomy y p))
    rw [h3.2, mul_inv_cancel_right₀ h2] at h5
    simpa using h5

/-- **The isomorphisms of the fibres are smooth.** -/
theorem isCovered_fibreMap {j : OpenPartialHomeomorph (FlatTorus 3) (ℝ × N)}
    (hj : ∀ x ∈ j.source, ∃ y, proj y = x ∧ ∀ᶠ z in 𝓝 y, j (proj z) = (z 0, φ (z 1, z 2))) :
    isHolonomy_holonomy.bundle.IsCovered G₀.cylinder.toMetricBundle j (fibreMap V) := by
  refine InstantonKnot.MetricBundle.isCovered_of_forall fun f x hx hf => ?_
  obtain ⟨y, rfl, h0⟩ := hj x hx
  refine isHolonomy_holonomy.isSmoothAt_iff.2 ?_
  have hp : ContDiff ℝ ∞ fun z : EuclideanSpace ℝ (Fin 3) => (z 1, z 2) := by fun_prop
  have hV : G₀.cylinder.IsFrameAlong (fun z : EuclideanSpace ℝ (Fin 3) => (z 0, φ (z 1, z 2)))
      fun z => V (z 1, z 2) :=
    ⟨fun z => h.isFrameAlong.map_mul _, fun {z k} p hk => ContDiffAt.comp
      (g := fun q => G₀.turn k (φ q) (V q p)) z (h.isFrameAlong.contDiffAt p hk) hp.contDiffAt⟩
  have hk := T₀.mem_source_index (φ (y 1, y 2))
  have h2 : ContMDiff (𝓡 3) (𝓘(ℝ, ℝ).prod I₀) ∞
      fun z : EuclideanSpace ℝ (Fin 3) => (z 0, φ (z 1, z 2)) :=
    (show ContDiff ℝ ∞ fun z : EuclideanSpace ℝ (Fin 3) => z 0 by fun_prop).contMDiff.prodMk
      (h.isLocalDiffeomorph.contMDiff.comp hp.contMDiff)
  have h1 := contDiffAt_symm_apply hV (k := T₀.index (φ (y 1, y 2))) hk
    (f := fun z => f (z 0, φ (z 1, z 2))) ?_
  · refine h1.congr_of_eventuallyEq ?_
    filter_upwards [h0] with z hz
    rw [h.fibreMap_proj, hz]
    simp
  · rw [h0.self_of_nhds] at hf
    exact (((InstantonKnot.MetricBundle.isSmoothAt_iff (F := G₀.cylinder.toMetricBundle)
      (k := T₀.index (φ (y 1, y 2))) hk).1 hf).comp y (h2 y)).contDiffAt

end IsOddFrame

section

variable {S : Type*} {ψ : ℝ × ℝ → S}

/-- The projections of the three-torus to a torus and the circle. -/
def ringMap (ψ : ℝ × ℝ → S) (x : FlatTorus 3) : S × Circle :=
  (ψ (FlatTorus.lift x 1, FlatTorus.lift x 2), angle x)

variable (hψ : ∀ {z w : ℝ × ℝ}, ψ z = ψ w ↔ ∃ m n : ℤ, w = z + ((m : ℝ), (n : ℝ)))
include hψ

theorem ringMap_proj (y : EuclideanSpace ℝ (Fin 3)) :
    ringMap ψ (proj y) = (ψ (y 1, y 2), angle (proj y)) := by
  have h := FlatTorus.proj_eq_proj_iff.1 (FlatTorus.proj_lift (proj y))
  obtain ⟨m, hm⟩ := h 1
  obtain ⟨n, hn⟩ := h 2
  refine Prod.ext (hψ.2 ⟨m, n, Prod.ext ?_ ?_⟩) rfl
  · exact (add_eq_of_eq_sub' hm.symm).symm
  · exact (add_eq_of_eq_sub' hn.symm).symm

/-- The three-torus is the product of the torus and the circle. -/
theorem bijective_ringMap (hs : Function.Surjective ψ) : Function.Bijective (ringMap ψ) := by
  refine ⟨fun x x' h => ?_, fun p => ?_⟩
  · obtain ⟨y, rfl⟩ := FlatTorus.proj_surjective x
    obtain ⟨z, rfl⟩ := FlatTorus.proj_surjective x'
    rw [ringMap_proj hψ, ringMap_proj hψ, Prod.ext_iff, angle_proj, angle_proj] at h
    obtain ⟨m, n, hmn⟩ := hψ.1 h.1
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 h.2
    refine FlatTorus.proj_eq_proj_iff.2 fun i => ?_
    fin_cases i
    · refine ⟨k, mul_left_cancel₀ Real.two_pi_pos.ne' ?_⟩
      show 2 * Real.pi * (z 0 - y 0) = _
      linear_combination hk
    · exact ⟨m, sub_eq_of_eq_add' (congrArg Prod.fst hmn)⟩
    · exact ⟨n, sub_eq_of_eq_add' (congrArg Prod.snd hmn)⟩
  · obtain ⟨z, hz⟩ := hs p.1
    obtain ⟨t, ht⟩ := Circle.exp_surjective p.2
    refine ⟨proj !₂[-(t / (2 * Real.pi)), z.1, z.2], (ringMap_proj hψ _).trans (Prod.ext hz ?_)⟩
    refine (angle_proj _).trans (Eq.trans (congrArg Circle.exp ?_) ht)
    show -(2 * Real.pi * -(t / (2 * Real.pi))) = t
    rw [mul_neg, neg_neg, mul_div_cancel₀ _ Real.two_pi_pos.ne']

end

attribute [local instance] plainSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {J : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
  [OrbifoldSpace J S] {T : MetricFrame J S 2} {G : QuaternionBundle T} {e : N → S}

/-- **Odd tori** have coordinates which keep the orientation and such frames. -/
theorem IsTorusMap.exists_isOddFrame [FiniteDimensional ℝ E₀] [BoundarylessManifold I₀ N]
    (h : IsTorusMap I₀ φ) (hφ : G₀.IsOddTorus φ) : ∃ ψ V, IsOddFrame G₀ ψ V := by
  obtain ⟨ψ, h1, h2, h3⟩ : ∃ ψ, IsTorusMap I₀ ψ ∧ KeepsOrientation T₀ ψ ∧ G₀.IsOddTorus ψ := by
    obtain ho | ho := keepsOrientation_or (T := T₀) h.isLocalDiffeomorph
    · exact ⟨φ, h, ho, hφ⟩
    · exact ⟨_, h.comp_swap, ho, hφ.comp_swap⟩
  have h4 : ‖InstantonKnot.ofPair Complex.I 0‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, sq, ← Quaternion.normSq_eq_norm_mul_self]
    simp [Quaternion.normSq_def']
  obtain ⟨V, hV⟩ := h3.exists_isFrameAlong h4 (q := InstantonKnot.ofPair 0 1)
    (by rw [InstantonKnot.norm_ofPair_zero, norm_one]) (by ext <;> simp)
  exact ⟨ψ, V, h1, h2, hV.1, hV.2.1, hV.2.2⟩

namespace IsOddFrame

variable (h : IsOddFrame G₀ φ V) (hW : G.toMetricBundle.IsWindow G₀.toMetricBundle e)
include h hW

/-- The map of the plane onto the window identifies the same points. -/
theorem comp_eq_iff {z w : ℝ × ℝ} :
    (e ∘ φ) z = (e ∘ φ) w ↔ ∃ m n : ℤ, w = z + ((m : ℝ), (n : ℝ)) :=
  hW.isOpenEmbedding.injective.eq_iff.trans h.eq_iff

/-- **The three-torus is the product** of the torus and the circle. -/
theorem bijective_ringMap (he : Function.Surjective e) : Function.Bijective (ringMap (e ∘ φ)) :=
  TorusRing.bijective_ringMap (h.comp_eq_iff hW) (he.comp h.surjective)

/-- **The bundle over the three-torus** comes from the bundle over the torus. -/
theorem exists_isCoveredAt (hS : (OrbifoldSpace.regular : Set (OrbifoldSpace.Cover J S)) = univ)
    (x : slice.Slice) : ∃ θ : slice.Slice → ℝ,
      (∀ᶠ z in 𝓝 x, (ringMap (e ∘ φ) z).2 = Circle.exp (-(2 * Real.pi * θ z))) ∧
        slice.bundle.IsCoveredAt G.cylinder.toMetricBundle
          (fun z => (θ z, (ringMap (e ∘ φ) z).1)) (fibreMap V) x := by
  obtain ⟨y, rfl⟩ := FlatTorus.proj_surjective x
  obtain ⟨j, hy, hj, hp, -⟩ := h.keepsOrientation.exists_isPositive y
  have h1 (z) (hz : z ∈ j.source) : ∃ y, proj y = z ∧ j z = (y 0, φ (y 1, y 2)) := by
    obtain ⟨y, rfl, h⟩ := hj z hz
    exact ⟨y, rfl, h.self_of_nhds⟩
  refine ⟨fun z => (j z).1, ?_, (hW.cylinder.isCoveredAt (fun z _ => ?_) isPlain_plainSlice hp
    (h.isCovered_fibreMap hj) hy).congr ?_⟩
  · filter_upwards [j.open_source.mem_nhds hy] with z hz
    obtain ⟨y, rfl, h⟩ := h1 z hz
    exact (angle_proj y).trans
      (congrArg (fun p : ℝ × N => Circle.exp (-(2 * Real.pi * p.1))) h).symm
  · exact ((congrArg (univ ×ˢ ·) hS).trans univ_prod_univ).ge (mem_univ z)
  · filter_upwards [j.open_source.mem_nhds hy] with z hz
    obtain ⟨y, rfl, h2⟩ := h1 z hz
    exact Prod.ext rfl ((congrArg Prod.fst (ringMap_proj (h.comp_eq_iff hW) y)).trans
      (congrArg (fun p : ℝ × N => e p.2) h2).symm)

omit hW in
theorem fibreMap_mul (x : FlatTorus 3) (p q : ℍ[ℝ]) :
    fibreMap V x (p * q) = fibreMap V x p * fibreMap V x q := by
  simp only [fibreMap, LinearIsometryEquiv.trans_apply, isHolonomy_holonomy.map_mul,
    h.isFrameAlong.map_mul]

end IsOddFrame

end FurtherProofs.Orbifold.TorusRing
