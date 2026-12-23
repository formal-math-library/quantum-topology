/-
Insertions whose weights and places depend on parameters, and their values in local coordinates.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Mu.PointChart

/-!
# Values of families of insertions

The weights, the places and the connection of insertions may depend on a parameter.  Then the values
of the conditions are as smooth in the parameter and in the coordinates of the points as the data.

## Main definitions

* `FurtherProofs.PropertyP.IsWeightFamily`: families of weights.
* `FurtherProofs.PropertyP.Insertions.vary`: other weights and places.
* `FurtherProofs.PropertyP.Insertions.IsFamily`: families of insertions.
* `FurtherProofs.PropertyP.Insertions.familyDeriv`: the derivative of the conditions in the
  parameters, the connection and the points.

## Main results

* `FurtherProofs.PropertyP.Insertions.IsFamily.contDiffAt_value`: the values are as smooth as the
  data.
* `FurtherProofs.PropertyP.Insertions.IsFamily.exists_hasFDerivAt_value`: their derivative.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]} {x₀ : M}
  {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

section Weights

variable {ι : Type*} [Fintype ι] {e : ι → (x : M) → TangentSpace I x} {κ : Type*}

/-- Weights of class `C^n` in a parameter and the points, which vanish off closed subsets `F k` of
the sources of path systems. -/
structure IsWeightFamily (n : ℕ) (γ : κ → PathSystem e G x₀) (F : κ → Set M) (W : Z → κ → M → ℝ) :
    Prop where
  contMDiff (k : κ) : ContMDiff (𝓘(ℝ, Z).prod I) 𝓘(ℝ, ℝ) n fun y : Z × M => W y.1 k y.2
  isClosed (k : κ) : IsClosed (F k)
  subset_source (k : κ) : F k ⊆ (γ k).source
  eq_zero (z : Z) (k : κ) {x : M} : x ∉ F k → W z k x = 0

variable {n : ℕ} {γ : κ → PathSystem e G x₀} {F : κ → Set M} {W : Z → κ → M → ℝ}
  {A : Z → ι → M → ℍ[ℝ]} {z : Z} {x : M}

namespace IsWeightFamily

/-- Families of weights may be composed with smooth maps of the parameters. -/
theorem comp {Z' : Type*} [NormedAddCommGroup Z'] [NormedSpace ℝ Z'] (hW : IsWeightFamily n γ F W)
    {g : Z' → Z} (hg : ContDiff ℝ n g) : IsWeightFamily n γ F fun z => W (g z) where
  contMDiff k := (hW.contMDiff k).comp ((hg.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)
  isClosed := hW.isClosed
  subset_source := hW.subset_source
  eq_zero z := hW.eq_zero (g z)

theorem of_le (hW : IsWeightFamily n γ F W) {m : ℕ} (h : m ≤ n) : IsWeightFamily m γ F W where
  contMDiff k := (hW.contMDiff k).of_le (mod_cast h)
  isClosed := hW.isClosed
  subset_source := hW.subset_source
  eq_zero := hW.eq_zero

theorem differentiableAt (hW : IsWeightFamily n γ F W) (hn : n ≠ 0) (z : Z) (k : κ) (x : M) :
    DifferentiableAt ℝ (fun z => W z k x) z :=
  ((hW.contMDiff k).comp (contMDiff_id.prodMk contMDiff_const)).contDiff.differentiable
    (by exact_mod_cast hn) z

variable [Fintype κ]

/-- **The sums of transports are as smooth as the weights and the connection.** -/
theorem contMDiffAt_transportSum [IsManifold I ∞ M] [BoundarylessManifold I M]
    (hW : IsWeightFamily n γ F W) (hc : ∀ᶠ z in 𝓝 z, ∀ i, Continuous (A z i))
    (hre : ∀ᶠ z in 𝓝 z, ∀ i y, (A z i y).re = 0) (h : ∀ k, x ∈ F k → ∀ s ∈ Icc (0 : ℝ) 1, ∀ i,
      ContMDiffAt (𝓘(ℝ, Z).prod I) 𝓘(ℝ, ℍ[ℝ]) n (fun y => A y.1 i y.2) (z, (γ k).point (s, x))) :
    ContMDiffAt (𝓘(ℝ, Z).prod I) 𝓘(ℝ, ℍ[ℝ]) n
      (fun y => transportSum q γ (W y.1) (A y.1) y.2) (z, x) := by
  unfold transportSum
  refine contMDiffAt_finsetSum fun k _ => ?_
  by_cases hx : x ∈ F k
  · exact (hW.contMDiff k).contMDiffAt.smul
      (PathSystem.contMDiffAt_holonomy n hc hre (hW.subset_source k hx) (h k hx))
  · refine (contMDiffAt_const (c := (0 : ℍ[ℝ]))).congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_snd.eventually ((hW.isClosed k).isOpen_compl.mem_nhds hx)]
      with y hy
    rw [hW.eq_zero _ _ hy, zero_smul]

/-- **The derivative of the sums of transports** in the parameter. -/
theorem exists_hasFDerivAt_transportSum (hW : IsWeightFamily n γ F W) (hn : n ≠ 0)
    (hc : ∀ᶠ z in 𝓝 z, ∀ i, Continuous (A z i)) (hre : ∀ᶠ z in 𝓝 z, ∀ i y, (A z i y).re = 0)
    (h : ∀ k, x ∈ F k → ∀ s ∈ Icc (0 : ℝ) 1, ∀ i,
      ContMDiffAt (𝓘(ℝ, Z).prod I) 𝓘(ℝ, ℍ[ℝ]) 1 (fun y => A y.1 i y.2) (z, (γ k).point (s, x))) :
    ∃ D : Z →L[ℝ] ℍ[ℝ], HasFDerivAt (fun z => transportSum q γ (W z) (A z) x) D z ∧ ∀ v,
      D v = transportSumDeriv q γ (W z) (A z) (fun i y => fderiv ℝ (fun z => A z i y) z v) x +
        transportSum q γ (fun k y => fderiv ℝ (fun z => W z k y) z v) (A z) x := by
  have h1 : ∀ k, ∃ D : Z →L[ℝ] ℍ[ℝ],
      HasFDerivAt (fun z => W z k x • (γ k).holonomy q (A z) x) D z ∧ ∀ v, D v = W z k x •
        (γ k).holonomyDeriv q (A z) (fun i y => fderiv ℝ (fun z => A z i y) z v) x +
          fderiv ℝ (fun z => W z k x) z v • (γ k).holonomy q (A z) x := fun k => by
    by_cases hx : x ∈ F k
    · obtain ⟨D, hD, hD'⟩ := PathSystem.exists_hasFDerivAt_holonomy (q := q) hc hre
        (hW.subset_source k hx) (h k hx)
      refine ⟨_, (hW.differentiableAt hn z k x).hasFDerivAt.smul hD, fun v => ?_⟩
      simp [hD']
    · refine ⟨0, ?_, fun v => ?_⟩ <;> simp only [hW.eq_zero _ _ hx, zero_smul]
      · exact hasFDerivAt_const _ _
      · simp
  choose D hD hD' using h1
  refine ⟨∑ k, D k, HasFDerivAt.fun_sum fun k _ => hD k, fun v => ?_⟩
  rw [sum_apply, transportSumDeriv, transportSum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => hD' k v

end IsWeightFamily

end Weights

namespace Insertions

variable {e : Fin 4 → (x : M) → TangentSpace I x} {ι κ Φ : Type*}

/-- The same paths and regions with other weights and places. -/
def vary (C : Insertions e G ι κ Φ) (w : ι → κ → M → ℝ) (φ : ι → M → Φ) : Insertions e G ι κ Φ :=
  { C with
    weight := w
    place := φ }

variable [NormedAddCommGroup Φ] [NormedSpace ℝ Φ]

/-- **Families of insertions** with weights `W z` and places `φ z`, of class `C^n` in the parameter
and the points.  The weights vanish off closed sets `F i k`, and the paths to the points of these
sets in the regions run in the regions. -/
structure IsFamily (n : ℕ) (C : Insertions e G ι κ Φ) (F : ι → κ → Set M) (W : Z → ι → κ → M → ℝ)
    (φ : Z → ι → M → Φ) : Prop where
  isOpen_region (i : ι) : IsOpen (C.region i)
  isWeightFamily (i : ι) : IsWeightFamily n (C.path i) (F i) fun z => W z i
  contMDiff_place (i : ι) : ContMDiff (𝓘(ℝ, Z).prod I) 𝓘(ℝ, Φ) n fun y : Z × M => φ y.1 i y.2
  point_mem (i : ι) (k : κ) {x : M} : x ∈ C.region i → x ∈ F i k → ∀ s ∈ Icc (0 : ℝ) 1,
    (C.path i k).point (s, x) ∈ C.region i

/-- The derivative of the conditions in the direction `s` of the parameters, the form `a` and the
vectors with the coordinates `ξ` at the points. -/
def familyDeriv [Fintype κ] (C : Insertions e G ι κ Φ) (q : G → ℍ[ℝ]) (W : Z → ι → κ → M → ℝ)
    (φ : Z → ι → M → Φ) (z s : Z) (A a : Fin 4 → M → ℍ[ℝ]) (x : ι → M) (ξ : ι → ℍ[ℝ]) :
    ι → ℍ[ℝ] × Φ :=
  (C.vary (W z) (φ z)).derivForm q A a x +
    (C.vary (fun i k y => fderiv ℝ (fun z => W z i k y) z s)
      fun i y => fderiv ℝ (fun z => φ z i y) z s).value q A x +
    (C.vary (W z) (φ z)).derivPoints q A x ξ

variable {C : Insertions e G ι κ Φ} {n : ℕ} {F : ι → κ → Set M} {W : Z → ι → κ → M → ℝ}
  {φ : Z → ι → M → Φ}

/-- The derivative of the conditions for fixed parameters. -/
theorem familyDeriv_zero [Fintype κ] (z : Z) (A a : Fin 4 → M → ℍ[ℝ]) (x : ι → M) (ξ : ι → ℍ[ℝ]) :
    C.familyDeriv q W φ z 0 A a x ξ = (C.vary (W z) (φ z)).derivForm q A a x +
      (C.vary (W z) (φ z)).derivPoints q A x ξ := by
  have h : (C.vary (fun i k y => fderiv ℝ (fun z => W z i k y) z 0)
      fun i y => fderiv ℝ (fun z => φ z i y) z 0).value q A x = 0 :=
    funext fun i => Prod.ext (by simp [value, vary, transportSum]) (map_zero _)
  rw [familyDeriv, h, add_zero]

namespace IsFamily

/-- Families of insertions may be composed with smooth maps of the parameters. -/
theorem comp {Z' : Type*} [NormedAddCommGroup Z'] [NormedSpace ℝ Z'] (hC : C.IsFamily n F W φ)
    {g : Z' → Z} (hg : ContDiff ℝ n g) :
    C.IsFamily n F (fun z => W (g z)) fun z => φ (g z) where
  isOpen_region := hC.isOpen_region
  isWeightFamily i := (hC.isWeightFamily i).comp hg
  contMDiff_place i :=
    (hC.contMDiff_place i).comp ((hg.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)
  point_mem := hC.point_mem

variable [Fintype κ]

/-- The derivative of the conditions with other parameters. -/
theorem familyDeriv_comp (hC : C.IsFamily n F W φ) (hn : n ≠ 0) {Z' : Type*} [NormedAddCommGroup Z']
    [NormedSpace ℝ Z'] {f : Z' → Z} {z : Z'} (hf : DifferentiableAt ℝ f z) (s : Z')
    (A a : Fin 4 → M → ℍ[ℝ]) (x : ι → M) (ξ : ι → ℍ[ℝ]) :
    C.familyDeriv q (W ∘ f) (φ ∘ f) z s A a x ξ =
      C.familyDeriv q W φ (f z) (fderiv ℝ f z s) A a x ξ := by
  have h1 : ∀ i k y, fderiv ℝ (fun z => W (f z) i k y) z s =
      fderiv ℝ (fun z => W z i k y) (f z) (fderiv ℝ f z s) := fun i k y =>
    DFunLike.congr_fun (fderiv_comp z ((hC.isWeightFamily i).differentiableAt hn (f z) k y) hf) s
  have h2 : ∀ i y, fderiv ℝ (fun z => φ (f z) i y) z s =
      fderiv ℝ (fun z => φ z i y) (f z) (fderiv ℝ f z s) := fun i y =>
    DFunLike.congr_fun (fderiv_comp z (((hC.contMDiff_place i).comp
      (contMDiff_id.prodMk contMDiff_const)).contDiff.differentiable (by exact_mod_cast hn) (f z))
        hf) s
  simp only [familyDeriv, Function.comp_apply, h1, h2]

/-- The derivative of the conditions in the connection depends on the form in the regions. -/
theorem derivForm_congr (hC : C.IsFamily n F W φ) (z : Z) {x : ι → M} (hx : ∀ i, x i ∈ C.region i)
    (A : Fin 4 → M → ℍ[ℝ]) {a b : Fin 4 → M → ℍ[ℝ]} (h : ∀ i j, EqOn (a j) (b j) (C.region i)) :
    (C.vary (W z) (φ z)).derivForm q A a x = (C.vary (W z) (φ z)).derivForm q A b x := by
  refine funext fun i => Prod.ext (Finset.sum_congr rfl fun k _ => ?_) rfl
  by_cases hF : x i ∈ F i k
  · exact congrArg (_ • ·) (PathSystem.holonomyDeriv_congr q A fun s hs j =>
      h i j (hC.point_mem i k (hx i) hF s hs))
  · simp only [vary, (hC.isWeightFamily i).eq_zero z k hF, zero_smul]

/-- **Gauge transformations preserve the zeros** of the conditions. -/
theorem value_gaugeTransform_eq_zero [FiniteDimensional ℝ E] [IsManifold I ∞ M]
    [BoundarylessManifold I M] (hC : C.IsFamily n F W φ) (ht : IsTwist e q)
    (he : IsLocalFrameOn I E ∞ e univ) {A : Fin 4 → M → ℍ[ℝ]} (hA : IsConnection I q A)
    {u : M → ℍ[ℝ]} (hu : u ∈ gaugeGroup I q) {z : Z} {x : ι → M}
    (h : (C.vary (W z) (φ z)).value q A x = 0) :
    (C.vary (W z) (φ z)).value q (gaugeTransform e u A) x = 0 := by
  refine funext fun i => Prod.ext ?_ (show φ z i (x i) = 0 from congrArg Prod.snd (congrFun h i))
  have h1 : transportSum q (C.path i) (W z i) A (x i) = 0 := congrArg Prod.fst (congrFun h i)
  refine (transportSum_gaugeTransform ht he hA hu fun k hx => (hC.isWeightFamily i).eq_zero z k
    fun hF => hx ((hC.isWeightFamily i).subset_source k hF)).trans ?_
  rw [h1, mul_zero, zero_mul]
  rfl

variable [Fintype ι] [IsManifold I ∞ M] [BoundarylessManifold I M] {A : Z → Fin 4 → M → ℍ[ℝ]}
  {z : Z} {x : ι → M} (hC : C.IsFamily n F W φ) (hx : ∀ i, x i ∈ C.region i)
  (hc : ∀ z j, Continuous (A z j)) (hre : ∀ z j y, (A z j y).re = 0)
  (hA : ∀ i, ∀ y ∈ C.region i, ∀ j,
    ContMDiffAt (𝓘(ℝ, Z).prod I) 𝓘(ℝ, ℍ[ℝ]) n (fun u => A u.1 j u.2) (z, y))

include hC hx hc hre hA

/-- **The values of the conditions are as smooth as the data** in the parameter and the coordinates
of the points. -/
theorem contDiffAt_value :
    ContDiffAt ℝ n (fun p : Z × (ι → ℍ[ℝ]) => (C.vary (W p.1) (φ p.1)).value q (A p.1) fun i =>
      frameShift e (x i) (p.2 i)) (z, 0) := by
  refine contDiffAt_pi.2 fun i => ?_
  have h1 : ContMDiffAt 𝓘(ℝ, Z × (ι → ℍ[ℝ])) (𝓘(ℝ, Z).prod I) n
      (fun p : Z × (ι → ℍ[ℝ]) => (p.1, frameShift e (x i) (p.2 i))) (z, 0) := by
    refine contDiffAt_fst.contMDiffAt.prodMk ?_
    exact ContMDiffAt.comp_of_eq (I' := 𝓘(ℝ, ℍ[ℝ]))
      ((eventually_contMDiffAt_frameShift (e := e) (x := x i)).self_of_nhds.of_le
        (mod_cast le_top)) (f := fun p : Z × (ι → ℍ[ℝ]) => p.2 i)
      (contDiffAt_pi.1 contDiffAt_snd i).contMDiffAt rfl
  have h2 : (z, frameShift e (x i) 0) = (z, x i) := by rw [frameShift_zero]
  exact (ContMDiffAt.comp_of_eq ((hC.isWeightFamily i).contMDiffAt_transportSum (q := q)
    (.of_forall hc) (.of_forall hre) fun k hF s hs j => hA i _ (hC.point_mem i k (hx i) hF s hs) j)
      h1 h2).contDiffAt.prodMk (ContMDiffAt.comp_of_eq (hC.contMDiff_place i).contMDiffAt h1
        h2).contDiffAt

/-- **The derivative of the values of the conditions** in the parameter and the points. -/
theorem exists_hasFDerivAt_value (hn : n ≠ 0) :
    ∃ D : Z × (ι → ℍ[ℝ]) →L[ℝ] ι → ℍ[ℝ] × Φ,
      HasFDerivAt (fun p : Z × (ι → ℍ[ℝ]) => (C.vary (W p.1) (φ p.1)).value q (A p.1) fun i =>
        frameShift e (x i) (p.2 i)) D (z, 0) ∧
      ∀ v ξ, D (v, ξ) = (C.vary (W z) (φ z)).derivForm q (A z)
          (fun j y => fderiv ℝ (fun z => A z j y) z v) x +
        (C.vary (fun i k y => fderiv ℝ (fun z => W z i k y) z v)
          fun i y => fderiv ℝ (fun z => φ z i y) z v).value q (A z) x +
        (C.vary (W z) (φ z)).derivPoints q (A z) x ξ := by
  have hn' : (n : WithTop ℕ∞) ≠ 0 := by exact_mod_cast hn
  have hn1 : (1 : WithTop ℕ∞) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hn
  have hreg : ∀ i k, x i ∈ F i k → ∀ s ∈ Icc (0 : ℝ) 1, ∀ j, ContMDiffAt (𝓘(ℝ, Z).prod I)
      𝓘(ℝ, ℍ[ℝ]) n (fun y => A y.1 j y.2) (z, (C.path i k).point (s, x i)) := fun i k hF s hs j =>
    hA i _ (hC.point_mem i k (hx i) hF s hs) j
  set V := fun p : Z × (ι → ℍ[ℝ]) => (C.vary (W p.1) (φ p.1)).value q (A p.1) fun i =>
    frameShift e (x i) (p.2 i)
  have hV : HasFDerivAt V (fderiv ℝ V (z, 0)) (z, 0) :=
    ((hC.contDiffAt_value (q := q) hx hc hre hA).differentiableAt hn').hasFDerivAt
  refine ⟨_, hV, fun v ξ => ?_⟩
  have h1 : fderiv ℝ V (z, 0) (v, ξ) = fderiv ℝ V (z, 0) (v, 0) + fderiv ℝ V (z, 0) (0, ξ) := by
    rw [← map_add]
    simp
  rw [h1]
  refine congrArg₂ (· + ·) ?_ ?_
  · have h2 : HasFDerivAt (fun z => V (z, 0)) (fderiv ℝ V (z, 0) ∘L .inl ℝ Z (ι → ℍ[ℝ])) z :=
      HasFDerivAt.comp (f := fun z : Z => (z, (0 : ι → ℍ[ℝ]))) z hV (hasFDerivAt_prodMk_left z 0)
    refine funext fun i => ?_
    obtain ⟨D, hD, hD'⟩ := (hC.isWeightFamily i).exists_hasFDerivAt_transportSum (q := q) hn
      (.of_forall hc) (.of_forall hre) fun k hF s hs j => (hreg i k hF s hs j).of_le hn1
    have h3 : DifferentiableAt ℝ (fun z => φ z i (x i)) z := ((hC.contMDiff_place i).comp
      (contMDiff_id.prodMk contMDiff_const)).contDiff.differentiable hn' z
    have h4 : HasFDerivAt (fun z => V (z, 0) i) (D.prod (fderiv ℝ (fun z => φ z i (x i)) z)) z := by
      refine (hD.prodMk h3.hasFDerivAt).congr_of_eventuallyEq (.of_forall fun z => ?_)
      simp [V, value, vary]
    have h5 := DFunLike.congr_fun ((hasFDerivAt_pi'.1 h2 i).unique h4) v
    refine h5.trans (Prod.ext (hD' v) ?_)
    simp [derivForm, value, vary]
  · have h2 : HasFDerivAt (fun ξ => V (z, ξ)) (fderiv ℝ V (z, 0) ∘L .inr ℝ Z (ι → ℍ[ℝ])) 0 :=
      HasFDerivAt.comp (f := fun ξ : ι → ℍ[ℝ] => (z, ξ)) 0 hV (hasFDerivAt_prodMk_right z 0)
    refine funext fun i => ?_
    have h3 : ContMDiff I (𝓘(ℝ, Z).prod I) n fun y : M => (z, y) :=
      contMDiff_const.prodMk contMDiff_id
    have h4 := (((hC.isWeightFamily i).contMDiffAt_transportSum (q := q) (.of_forall hc)
      (.of_forall hre) (hreg i)).comp (x i) h3.contMDiffAt).mdifferentiableAt hn'
    have h5 := ((hC.contMDiff_place i).contMDiffAt.comp (x i) h3.contMDiffAt).mdifferentiableAt hn'
    have h6 : HasFDerivAt (fun ξ : ι → ℍ[ℝ] => ξ i) (.proj i : (ι → ℍ[ℝ]) →L[ℝ] ℍ[ℝ]) 0 :=
      hasFDerivAt_apply i 0
    have h7 := ((hasFDerivAt_comp_frameShift (e := e) h4).prodMk
      (hasFDerivAt_comp_frameShift (e := e) h5)).comp (0 : ι → ℍ[ℝ]) h6
    exact DFunLike.congr_fun ((hasFDerivAt_pi'.1 h2 i).unique h7) ξ

end IsFamily

end Insertions

end FurtherProofs.PropertyP
