/-
Real lifts of the solid angle of a closed curve, and the Gauss linking integral as a difference of
such lifts.
-/
import Canon.Lemmas.Knot.GaussLinking
import Canon.Lemmas.Analysis.GaussLinking.Integrality
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Analysis.Convex.Contractible

/-!
# The Gauss linking integral through real lifts of the solid angle

The solid angle under which a closed curve `C` of period `2π` in Euclidean 3-space is seen is a
continuous map from the complement of `C` to the circle `ℝ / 4π` (`Knot.solidAngleAt`).  Along a
continuously differentiable curve `γ` in the complement it has a continuous real lift, and for a
closed curve `γ` the lift increases by the Gauss linking integral of `C` and `γ` over a period
(`Knot.exists_lift_solidAngleAt`).  Two continuous real lifts of one circle-valued map on a
connected set differ by a constant (`AddCircle.sub_eq_sub_of_coe_sub_eq`), and a circle-valued map
on the image of a compact convex set under a continuous injective map has a continuous real lift
(`AddCircle.exists_continuousOn_lift_image`).  This gives `AddCircle.lift_add_of_arcs`: if a closed
curve `K` runs along an arc of a closed curve `K₁`, then inside a set on which the circle-valued
map has a real lift, then along an arc of a closed curve `K₂`, then inside that set again, the
rest of `K₁` and of `K₂` lying in that set as well, then the increase of a lift along `K` is the
sum of the increases along `K₁` and `K₂`.  For the solid angle this is the additivity of the
Gauss linking integral along such a composition of arcs (`Knot.linkingIntegral_add_of_arcs`).

Nothing here depends on the definitions of links, bands or linking numbers, so that the results
can be used to test them.
-/

open Set

namespace AddCircle

variable {p : ℝ}

/-- Let `f` and `g` be continuous real functions on a preconnected set whose classes modulo `p`
differ by a constant.  Then `f - g` is constant on the set. -/
theorem sub_eq_sub_of_coe_sub_eq {X : Type*} [TopologicalSpace X] {s : Set X}
    (hs : IsPreconnected s) {f g : X → ℝ} (hf : ContinuousOn f s) (hg : ContinuousOn g s)
    {c : AddCircle p} (h : ∀ x ∈ s, (f x : AddCircle p) - (g x : AddCircle p) = c) {x y : X}
    (hx : x ∈ s) (hy : y ∈ s) : f x - g x = f y - g y := by
  have : PreconnectedSpace s := Subtype.preconnectedSpace hs
  have h1 : Continuous fun z : s => f z - g z :=
    (continuousOn_iff_continuous_domRestrict.1 hf).sub (continuousOn_iff_continuous_domRestrict.1 hg)
  have h2 : Continuous fun _ : s => f x - g x := continuous_const
  have he : ((↑) : ℝ → AddCircle p) ∘ (fun z : s => f z - g z) =
      ((↑) : ℝ → AddCircle p) ∘ fun _ : s => f x - g x := by
    funext z
    simp only [Function.comp_apply, AddCircle.coe_sub]
    rw [h z z.2, h x hx]
  have := (AddCircle.isCoveringMap_coe p).eq_of_comp_eq h1 h2 he ⟨x, hx⟩ rfl
  exact (congrFun this ⟨y, hy⟩).symm

/-- A continuous map to the circle `ℝ / p`, defined on the image of a compact, simply connected and
locally path-connected space under a continuous injective map to a Hausdorff space, has a
continuous real lift. -/
theorem exists_continuousOn_lift_range {A : Type*} [TopologicalSpace A] [CompactSpace A]
    [SimplyConnectedSpace A] [LocallyPathConnectedSpace A] {E : Type*} [TopologicalSpace E]
    [T2Space E] {β : A → E} (hβ : Continuous β) (hinj : Function.Injective β)
    {Ω : E → AddCircle p} (hΩ : ContinuousOn Ω (range β)) :
    ∃ g : E → ℝ, ContinuousOn g (range β) ∧ ∀ x ∈ range β, (g x : AddCircle p) = Ω x := by
  let f : C(A, AddCircle p) := ⟨Ω ∘ β, hΩ.comp_continuous hβ mem_range_self⟩
  obtain ⟨a₀⟩ : Nonempty A := inferInstance
  obtain ⟨e₀, he₀⟩ := QuotientAddGroup.mk_surjective (f a₀)
  obtain ⟨F, ⟨-, hF⟩, -⟩ :=
    (AddCircle.isCoveringMap_coe p).existsUnique_continuousMap_lifts f a₀ e₀ he₀
  have hemb : Topology.IsEmbedding β := (hβ.isClosedEmbedding hinj).isEmbedding
  let φ : A ≃ₜ range β := hemb.toHomeomorph
  have hφ : ∀ y : range β, β (φ.symm y) = y := fun y =>
    congrArg Subtype.val (φ.apply_symm_apply y)
  classical
  refine ⟨fun x => if hx : x ∈ range β then F (φ.symm ⟨x, hx⟩) else 0, ?_, fun x hx => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have h : (range β).domRestrict
        (fun x => if hx : x ∈ range β then F (φ.symm ⟨x, hx⟩) else 0) = F ∘ φ.symm := by
      funext y
      simp [Set.domRestrict, y.2]
    rw [h]
    exact F.continuous.comp φ.symm.continuous
  · simp only [dif_pos hx]
    have h := congrFun hF (φ.symm ⟨x, hx⟩)
    simp only [Function.comp_apply] at h
    rw [h]
    show Ω (β (φ.symm ⟨x, hx⟩)) = Ω x
    rw [hφ ⟨x, hx⟩]

/-- A continuous map to the circle `ℝ / p`, defined on the image of a compact convex subset of a
normed space under a continuous injective map to a Hausdorff space, has a continuous real lift. -/
theorem exists_continuousOn_lift_image {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {Q : Set P} (hQ : IsCompact Q) (hconv : Convex ℝ Q) (hne : Q.Nonempty) {E : Type*}
    [TopologicalSpace E] [T2Space E] {b : P → E} (hb : ContinuousOn b Q) (hinj : InjOn b Q)
    {Ω : E → AddCircle p} (hΩ : ContinuousOn Ω (b '' Q)) :
    ∃ g : E → ℝ, ContinuousOn g (b '' Q) ∧ ∀ x ∈ b '' Q, (g x : AddCircle p) = Ω x := by
  have : CompactSpace Q := isCompact_iff_compactSpace.1 hQ
  have : ContractibleSpace Q := hconv.contractibleSpace hne
  have : LocallyPathConnectedSpace Q := hconv.locallyPathConnectedSpace
  have hr : range (fun q : Q => b q) = b '' Q := by
    ext x
    simp
  have h := exists_continuousOn_lift_range (β := fun q : Q => b q) (Ω := Ω)
    (continuousOn_iff_continuous_domRestrict.1 hb) (fun x y h => Subtype.ext (hinj x.2 y.2 h))
    (by rwa [hr])
  rwa [hr] at h

/-- Let `g` be a real lift, on a set `B`, of a map `Ω` to the circle `ℝ / p`, and let `F` be a
real lift of `Ω` along a curve `γ` on the interval `[a, b]`, up to a constant.  If `γ` runs in `B`
on `[a, b]`, then the increase of `F` over the interval is the difference of the values of `g` at
the two end points of the curve. -/
theorem lift_sub_eq_of_mem {E : Type*} [TopologicalSpace E] {Ω : E → AddCircle p} {B : Set E}
    {g : E → ℝ} (hg : ContinuousOn g B) (hgΩ : ∀ x ∈ B, (g x : AddCircle p) = Ω x) {γ : ℝ → E}
    {F : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hγ : ContinuousOn γ (Icc a b))
    (hγB : ∀ t ∈ Icc a b, γ t ∈ B) (hF : ContinuousOn F (Icc a b)) {c : AddCircle p}
    (hFΩ : ∀ t ∈ Icc a b, (F t : AddCircle p) = Ω (γ t) + c) :
    F b - F a = g (γ b) - g (γ a) := by
  have h := sub_eq_sub_of_coe_sub_eq (p := p) isPreconnected_Icc hF
    (hg.comp hγ fun t ht => hγB t ht) (c := c)
    (fun t ht => by
      simp only [Function.comp_apply]
      rw [hFΩ t ht, hgΩ _ (hγB t ht)]; abel)
    (right_mem_Icc.2 hab) (left_mem_Icc.2 hab)
  simp only [Function.comp_apply] at h
  linarith

/-- Let `F` and `F'` be real lifts, up to constants, of a map `Ω` to the circle `ℝ / p` along
curves `K` and `K'`, and let `μ`, `ν` be continuous functions on `[0, 1]` with `K ∘ μ = K' ∘ ν`
there.  Then `F` increases from `μ 0` to `μ 1` as much as `F'` does from `ν 0` to `ν 1`. -/
theorem lift_sub_eq_of_comp_eq {E : Type*} {Ω : E → AddCircle p} {K K' : ℝ → E} {F F' : ℝ → ℝ}
    (hF : Continuous F) (hF' : Continuous F') {c c' : AddCircle p}
    (hFΩ : ∀ v, (F v : AddCircle p) = Ω (K v) + c)
    (hF'Ω : ∀ v, (F' v : AddCircle p) = Ω (K' v) + c') {μ ν : ℝ → ℝ}
    (hμ : ContinuousOn μ (Icc 0 1)) (hν : ContinuousOn ν (Icc 0 1))
    (h : ∀ t ∈ Icc (0 : ℝ) 1, K (μ t) = K' (ν t)) :
    F (μ 1) - F (μ 0) = F' (ν 1) - F' (ν 0) := by
  have h' := sub_eq_sub_of_coe_sub_eq (p := p) (isPreconnected_Icc (a := (0 : ℝ)) (b := 1))
    (hF.comp_continuousOn hμ) (hF'.comp_continuousOn hν) (c := c - c')
    (fun t ht => by
      simp only [Function.comp_apply]
      rw [hFΩ, hF'Ω, h t ht]; abel)
    (right_mem_Icc.2 zero_le_one) (left_mem_Icc.2 zero_le_one)
  simp only [Function.comp_apply] at h'
  linarith

/-- **Additivity of lifts along a cyclic composition of arcs.** Let `Ω` be a map to the circle
`ℝ / p` with a real lift `g` on a set `B`, and let `F`, `F₁`, `F₂` be real lifts of `Ω`, up to
constants, along curves `K`, `K₁`, `K₂` of period `T`.  Suppose that `K` runs

* from `θ₁` to `θ₂` along `K₁` from `s₁` to `s₂` (that is, `K ∘ μ₁ = K₁ ∘ ν₁` on `[0, 1]` for
  continuous functions `μ₁` from `θ₁` to `θ₂` and `ν₁` from `s₁` to `s₂`),
* from `θ₂` to `θ₃` inside `B`,
* from `θ₃` to `θ₄` along `K₂` from `r₁` to `r₂`,
* from `θ₄` to `θ₁ + T` inside `B`,

and that `K₁` runs in `B` from `s₂` to `s₁ + T`, and `K₂` from `r₂` to `r₁ + T`.  Then the
increase of `F` over a period is the sum of the increases of `F₁` and `F₂` over a period. -/
theorem lift_add_of_arcs {E : Type*} [TopologicalSpace E] {Ω : E → AddCircle p} {B : Set E}
    {g : E → ℝ} (hg : ContinuousOn g B) (hgΩ : ∀ x ∈ B, (g x : AddCircle p) = Ω x)
    {K K₁ K₂ : ℝ → E} (hK : Continuous K) (hK₁ : Continuous K₁) (hK₂ : Continuous K₂)
    {F F₁ F₂ : ℝ → ℝ} (hF : Continuous F) (hF₁ : Continuous F₁) (hF₂ : Continuous F₂)
    {c c₁ c₂ : AddCircle p} (hFΩ : ∀ v, (F v : AddCircle p) = Ω (K v) + c)
    (hF₁Ω : ∀ v, (F₁ v : AddCircle p) = Ω (K₁ v) + c₁)
    (hF₂Ω : ∀ v, (F₂ v : AddCircle p) = Ω (K₂ v) + c₂) {T θ₁ θ₂ θ₃ θ₄ s₁ s₂ r₁ r₂ : ℝ}
    {μ₁ ν₁ μ₂ ν₂ : ℝ → ℝ} (hμ₁ : ContinuousOn μ₁ (Icc 0 1)) (hν₁ : ContinuousOn ν₁ (Icc 0 1))
    (h₁ : ∀ t ∈ Icc (0 : ℝ) 1, K (μ₁ t) = K₁ (ν₁ t)) (hμ₁0 : μ₁ 0 = θ₁) (hμ₁1 : μ₁ 1 = θ₂)
    (hν₁0 : ν₁ 0 = s₁) (hν₁1 : ν₁ 1 = s₂) (hμ₂ : ContinuousOn μ₂ (Icc 0 1))
    (hν₂ : ContinuousOn ν₂ (Icc 0 1)) (h₂ : ∀ t ∈ Icc (0 : ℝ) 1, K (μ₂ t) = K₂ (ν₂ t))
    (hμ₂0 : μ₂ 0 = θ₃) (hμ₂1 : μ₂ 1 = θ₄) (hν₂0 : ν₂ 0 = r₁) (hν₂1 : ν₂ 1 = r₂)
    (h23 : θ₂ ≤ θ₃) (hB23 : ∀ θ ∈ Icc θ₂ θ₃, K θ ∈ B) (h41 : θ₄ ≤ θ₁ + T)
    (hB41 : ∀ θ ∈ Icc θ₄ (θ₁ + T), K θ ∈ B) (hs : s₂ ≤ s₁ + T)
    (hBs : ∀ s ∈ Icc s₂ (s₁ + T), K₁ s ∈ B) (hr : r₂ ≤ r₁ + T)
    (hBr : ∀ r ∈ Icc r₂ (r₁ + T), K₂ r ∈ B) (hKT : K (θ₁ + T) = K θ₁)
    (hK₁T : K₁ (s₁ + T) = K₁ s₁) (hK₂T : K₂ (r₁ + T) = K₂ r₁) :
    F (θ₁ + T) - F θ₁ = (F₁ (s₁ + T) - F₁ s₁) + (F₂ (r₁ + T) - F₂ r₁) := by
  have e1 := lift_sub_eq_of_comp_eq hF hF₁ hFΩ hF₁Ω hμ₁ hν₁ h₁
  have e2 := lift_sub_eq_of_comp_eq hF hF₂ hFΩ hF₂Ω hμ₂ hν₂ h₂
  have e3 := lift_sub_eq_of_mem hg hgΩ h23 hK.continuousOn hB23 hF.continuousOn
    (fun t _ => hFΩ t)
  have e4 := lift_sub_eq_of_mem hg hgΩ h41 hK.continuousOn hB41 hF.continuousOn
    (fun t _ => hFΩ t)
  have e5 := lift_sub_eq_of_mem hg hgΩ hs hK₁.continuousOn hBs hF₁.continuousOn
    (fun t _ => hF₁Ω t)
  have e6 := lift_sub_eq_of_mem hg hgΩ hr hK₂.continuousOn hBr hF₂.continuousOn
    (fun t _ => hF₂Ω t)
  have k1 := h₁ 0 (left_mem_Icc.2 zero_le_one)
  have k2 := h₁ 1 (right_mem_Icc.2 zero_le_one)
  have k3 := h₂ 0 (left_mem_Icc.2 zero_le_one)
  have k4 := h₂ 1 (right_mem_Icc.2 zero_le_one)
  rw [hμ₁0, hν₁0] at k1
  rw [hμ₁1, hν₁1] at k2
  rw [hμ₂0, hν₂0] at k3
  rw [hμ₂1, hν₂1] at k4
  rw [hμ₁0, hμ₁1, hν₁0, hν₁1] at e1
  rw [hμ₂0, hμ₂1, hν₂0, hν₂1] at e2
  rw [k2, k3] at e3
  rw [hKT, k1, k4] at e4
  rw [hK₁T] at e5
  rw [hK₂T] at e6
  linarith

end AddCircle

namespace Knot

open GaussLinking

/-- The solid angle under which the closed curve `C` of period `2π` in Euclidean 3-space is seen
from the point `x`, modulo `4π`. -/
noncomputable def solidAngleAt (C : ℝ → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) : AddCircle (4 * Real.pi) :=
  solidAngle (2 * Real.pi) (fun u => coords3 (C u)) (coords3 x)

/-- The solid angle of a closed continuously differentiable curve, modulo `4π`, is continuous on
the complement of the curve. -/
theorem continuousOn_solidAngleAt {C : ℝ → EuclideanSpace ℝ (Fin 3)} (hC : ContDiff ℝ 1 C)
    (hp : Function.Periodic C (2 * Real.pi)) : ContinuousOn (solidAngleAt C) (range C)ᶜ := by
  have h := continuousOn_solidAngle (K := fun u => coords3 (C u)) (T := 2 * Real.pi)
    (coords3.contDiff.comp hC) (fun u => congrArg coords3 (hp u))
  exact h.comp coords3.continuous.continuousOn fun x hx u heq => hx ⟨u, coords3_injective heq⟩

/-- **The Gauss linking integral as the increase of a lift of the solid angle.** Let `C` be a
closed continuously differentiable curve of period `2π` and `γ` a continuously differentiable curve
that misses `C`.  Then the solid angle of `C` along `γ`, modulo `4π` and up to a constant, has a
continuous real lift `F` with `F (2π) - F 0` the Gauss linking integral of `C` and `γ`. -/
theorem exists_lift_solidAngleAt {C γ : ℝ → EuclideanSpace ℝ (Fin 3)} (hC : ContDiff ℝ 1 C)
    (hp : Function.Periodic C (2 * Real.pi)) (hγ : ContDiff ℝ 1 γ) (hne : ∀ u t, C u ≠ γ t) :
    ∃ F : ℝ → ℝ, Continuous F ∧
      (∀ v, (F v : AddCircle (4 * Real.pi)) = solidAngleAt C (γ v) + -solidAngleAt C (γ 0)) ∧
      F (2 * Real.pi) - F 0 = linkingIntegral C γ := by
  have hC' : ContDiff ℝ 1 fun u => coords3 (C u) := coords3.contDiff.comp hC
  have hγ' : ContDiff ℝ 1 fun t => coords3 (γ t) := coords3.contDiff.comp hγ
  have hp' : Function.Periodic (fun u => coords3 (C u)) (2 * Real.pi) := fun u =>
    congrArg coords3 (hp u)
  have hne' : ∀ u t, coords3 (C u) ≠ coords3 (γ t) := fun u t h =>
    hne u t (coords3_injective h)
  have hKc := continuous_gaussIntegrand_of_contDiff hC' hγ' hne'
  set Φ : ℝ → ℝ := fun v => ∫ u in (0:ℝ)..2 * Real.pi, ∫ t in (0:ℝ)..v,
    gaussIntegrand (deriv (fun u => coords3 (C u)) u)
      (deriv (fun t => coords3 (γ t)) t) (coords3 (C u) - coords3 (γ t)) with hΦ
  have hΦc : Continuous Φ := by
    have h1 : Continuous (Function.uncurry fun (v : ℝ) (u : ℝ) => ∫ t in (0:ℝ)..v,
        gaussIntegrand (deriv (fun u => coords3 (C u)) u)
          (deriv (fun t => coords3 (γ t)) t) (coords3 (C u) - coords3 (γ t))) := by
      have h2 := intervalIntegral.continuous_parametric_primitive_of_continuous
        (μ := MeasureTheory.volume) (f := fun (u : ℝ) (t : ℝ) => gaussIntegrand
          (deriv (fun u => coords3 (C u)) u) (deriv (fun t => coords3 (γ t)) t)
          (coords3 (C u) - coords3 (γ t))) (a₀ := 0) hKc
      exact h2.comp (continuous_snd.prodMk continuous_fst)
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' h1 0 (2 * Real.pi)
  have hΦ0 : Φ 0 = 0 := by simp [hΦ]
  refine ⟨Φ, hΦc, fun v => ?_, ?_⟩
  · rw [← sub_eq_add_neg]
    exact coe_integral_gaussIntegrand_eq_solidAngle_sub hC' hγ' hp' hne' 0 v
  · rw [hΦ0, sub_zero]
    rfl

/-- For closed curves `C` and `γ` of period `2π` that do not meet, a continuous real lift of the
solid angle of `C` along `γ` increases by the Gauss linking integral of `C` and `γ` over every
period. -/
theorem exists_lift_solidAngleAt_of_periodic {C γ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hC : ContDiff ℝ 1 C) (hp : Function.Periodic C (2 * Real.pi)) (hγ : ContDiff ℝ 1 γ)
    (hγp : Function.Periodic γ (2 * Real.pi)) (hne : ∀ u t, C u ≠ γ t) :
    ∃ F : ℝ → ℝ, Continuous F ∧
      (∀ v, (F v : AddCircle (4 * Real.pi)) = solidAngleAt C (γ v) + -solidAngleAt C (γ 0)) ∧
      ∀ v, F (v + 2 * Real.pi) - F v = linkingIntegral C γ := by
  obtain ⟨F, hF, hFΩ, hF2⟩ := exists_lift_solidAngleAt hC hp hγ hne
  refine ⟨F, hF, hFΩ, fun v => ?_⟩
  have h := AddCircle.sub_eq_sub_of_coe_sub_eq (p := 4 * Real.pi) isPreconnected_univ
    (f := fun v => F (v + 2 * Real.pi)) (g := F) (by fun_prop) hF.continuousOn (c := 0)
    (fun x _ => by rw [hFΩ, hFΩ, hγp x]; abel) (mem_univ v) (mem_univ 0)
  simp only [zero_add] at h
  rw [h, hF2]

/-- **Additivity of the Gauss linking integral along a cyclic composition of arcs.** Let `C`, `K`,
`K₁`, `K₂` be closed continuously differentiable curves of period `2π`, and let `B` be the image
of a compact convex set `Q` of a normed space under a continuous map that is injective on `Q`;
suppose that `C` misses `K₁`, `K₂` and `B`.  Suppose that `K` runs

* from `θ₁` to `θ₂` along `K₁` from `s₁` to `s₂` (that is, `K ∘ μ₁ = K₁ ∘ ν₁` on `[0, 1]` for
  continuous functions `μ₁` from `θ₁` to `θ₂` and `ν₁` from `s₁` to `s₂`),
* from `θ₂` to `θ₃` inside `B`,
* from `θ₃` to `θ₄` along `K₂` from `r₁` to `r₂`,
* from `θ₄` to `θ₁ + 2π` inside `B`,

and that `K₁` runs in `B` from `s₂` to `s₁ + 2π`, and `K₂` from `r₂` to `r₁ + 2π`.  Then the
Gauss linking integral of `C` and `K` is the sum of those of `C` and `K₁` and of `C` and `K₂`. -/
theorem linkingIntegral_add_of_arcs {C K K₁ K₂ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hC : ContDiff ℝ 1 C) (hp : Function.Periodic C (2 * Real.pi)) (hK : ContDiff ℝ 1 K)
    (hKp : Function.Periodic K (2 * Real.pi)) (hK₁ : ContDiff ℝ 1 K₁)
    (hK₁p : Function.Periodic K₁ (2 * Real.pi)) (hK₂ : ContDiff ℝ 1 K₂)
    (hK₂p : Function.Periodic K₂ (2 * Real.pi)) {P : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] {Q : Set P} (hQ : IsCompact Q) (hconv : Convex ℝ Q) (hQne : Q.Nonempty)
    {b : P → EuclideanSpace ℝ (Fin 3)} (hb : ContinuousOn b Q) (hinj : InjOn b Q)
    (hCK : ∀ u t, C u ≠ K t) (hCK₁ : ∀ u t, C u ≠ K₁ t) (hCK₂ : ∀ u t, C u ≠ K₂ t)
    (hCb : ∀ u, C u ∉ b '' Q) {θ₁ θ₂ θ₃ θ₄ s₁ s₂ r₁ r₂ : ℝ} {μ₁ ν₁ μ₂ ν₂ : ℝ → ℝ}
    (hμ₁ : ContinuousOn μ₁ (Icc 0 1)) (hν₁ : ContinuousOn ν₁ (Icc 0 1))
    (h₁ : ∀ t ∈ Icc (0 : ℝ) 1, K (μ₁ t) = K₁ (ν₁ t)) (hμ₁0 : μ₁ 0 = θ₁) (hμ₁1 : μ₁ 1 = θ₂)
    (hν₁0 : ν₁ 0 = s₁) (hν₁1 : ν₁ 1 = s₂) (hμ₂ : ContinuousOn μ₂ (Icc 0 1))
    (hν₂ : ContinuousOn ν₂ (Icc 0 1)) (h₂ : ∀ t ∈ Icc (0 : ℝ) 1, K (μ₂ t) = K₂ (ν₂ t))
    (hμ₂0 : μ₂ 0 = θ₃) (hμ₂1 : μ₂ 1 = θ₄) (hν₂0 : ν₂ 0 = r₁) (hν₂1 : ν₂ 1 = r₂)
    (h23 : θ₂ ≤ θ₃) (hB23 : ∀ θ ∈ Icc θ₂ θ₃, K θ ∈ b '' Q) (h41 : θ₄ ≤ θ₁ + 2 * Real.pi)
    (hB41 : ∀ θ ∈ Icc θ₄ (θ₁ + 2 * Real.pi), K θ ∈ b '' Q) (hs : s₂ ≤ s₁ + 2 * Real.pi)
    (hBs : ∀ s ∈ Icc s₂ (s₁ + 2 * Real.pi), K₁ s ∈ b '' Q) (hr : r₂ ≤ r₁ + 2 * Real.pi)
    (hBr : ∀ r ∈ Icc r₂ (r₁ + 2 * Real.pi), K₂ r ∈ b '' Q) :
    linkingIntegral C K = linkingIntegral C K₁ + linkingIntegral C K₂ := by
  obtain ⟨g, hg, hgΩ⟩ := AddCircle.exists_continuousOn_lift_image hQ hconv hQne hb hinj
    (Ω := solidAngleAt C)
    ((continuousOn_solidAngleAt hC hp).mono fun x hx hxC => by
      obtain ⟨u, rfl⟩ := hxC
      exact hCb u hx)
  obtain ⟨F, hF, hFΩ, hF2⟩ := exists_lift_solidAngleAt_of_periodic hC hp hK hKp hCK
  obtain ⟨F₁, hF₁, hF₁Ω, hF₁2⟩ := exists_lift_solidAngleAt_of_periodic hC hp hK₁ hK₁p hCK₁
  obtain ⟨F₂, hF₂, hF₂Ω, hF₂2⟩ := exists_lift_solidAngleAt_of_periodic hC hp hK₂ hK₂p hCK₂
  have h := AddCircle.lift_add_of_arcs hg hgΩ hK.continuous hK₁.continuous hK₂.continuous hF hF₁
    hF₂ hFΩ hF₁Ω hF₂Ω hμ₁ hν₁ h₁ hμ₁0 hμ₁1 hν₁0 hν₁1 hμ₂ hν₂ h₂ hμ₂0 hμ₂1 hν₂0 hν₂1 h23 hB23 h41
    hB41 hs hBs hr hBr (hKp θ₁) (hK₁p s₁) (hK₂p r₁)
  rw [hF2, hF₁2, hF₂2] at h
  exact h

end Knot
