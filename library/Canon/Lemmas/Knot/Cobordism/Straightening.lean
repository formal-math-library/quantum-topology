/-
Straightening coordinates along a positive parametrization of a surface in a four-space.
-/
import Canon.Lemmas.Knot.Cobordism.Symm
import Canon.Lemmas.Manifold.AdaptedChart
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Analysis.Calculus.TangentCone.Basic

/-!
# Straightening a parametrized surface of a four-space

A positive parametrization `φ` of a piece of a surface `S` of a four-dimensional space extends to
local coordinates of the space, in which the surface is the plane where the last two coordinates
vanish and the first two are the parameters of `φ`.

## Main results

* `Knot.IsPositiveChart.exists_straightening`: these coordinates.
* `Knot.IsPositiveChart.tangentConeAt_subset_range`: the tangent cone of the surface is in the
  tangent plane of any positive parametrization.
-/

open scoped ContDiff Topology
open Filter

namespace Knot.IsPositiveChart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {S : Set E} {c : E → (E →L[ℝ] ℝ) × (E →L[ℝ] ℝ)} {V : Set (ℝ × ℝ)} {φ : ℝ × ℝ → E}

omit [FiniteDimensional ℝ E] in
/-- A linear isomorphism of `ℝ² × ℝ²` with a four-dimensional space extends a given injective map
of the plane. -/
theorem exists_extend_injective [FiniteDimensional ℝ E] (hfin : Module.finrank ℝ E = 4)
    {A : ℝ × ℝ →L[ℝ] E} (hA : Function.Injective A) :
    ∃ (e : ((ℝ × ℝ) × (ℝ × ℝ)) ≃L[ℝ] E) (B : ℝ × ℝ →L[ℝ] E), ∀ z w, e (z, w) = A z + B w := by
  obtain ⟨P, hP⟩ := A.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hA)
  have hPA : ∀ z, P (A z) = z := fun z => LinearMap.congr_fun hP z
  have hsum := P.finrank_range_add_finrank_ker
  have hrange : LinearMap.range P = ⊤ :=
    LinearMap.range_eq_top.2 fun z => ⟨A z, hPA z⟩
  have hker : Module.finrank ℝ (LinearMap.ker P) = Module.finrank ℝ (ℝ × ℝ) := by
    rw [hrange, finrank_top, hfin] at hsum
    simp only [Module.finrank_prod, Module.finrank_self] at hsum ⊢
    omega
  let f : (ℝ × ℝ) ≃ₗ[ℝ] LinearMap.ker P := LinearEquiv.ofFinrankEq _ _ hker.symm
  let B : ℝ × ℝ →L[ℝ] E :=
    LinearMap.toContinuousLinearMap ((LinearMap.ker P).subtype ∘ₗ f.toLinearMap)
  have hPB : ∀ w, P (B w) = 0 := fun w => (f w).2
  let L : ((ℝ × ℝ) × (ℝ × ℝ)) →ₗ[ℝ] E := A.toLinearMap.coprod B.toLinearMap
  have hL : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨z, w⟩ h
    have hz : z = 0 := by
      have := congrArg P h
      simpa [L, hPA, hPB] using this
    subst hz
    have hw : (f w : E) = 0 := by simpa [L, B] using h
    have := f.injective (a₁ := w) (a₂ := 0) (by rw [map_zero]; exact Subtype.ext hw)
    simp [this]
  refine ⟨(L.linearEquivOfInjective hL (by simp [hfin])).toContinuousLinearEquiv, B, fun z w => ?_⟩
  simp [L]

/-- Coordinates of the space near a point of a parametrized piece of a surface of a four-space:
in them the surface is where the last two coordinates vanish, and there the first two are the
parameters. -/
theorem exists_straightening (h : IsPositiveChart S c V φ) (hfin : Module.finrank ℝ E = 4)
    {q : ℝ × ℝ} (hq : q ∈ V) :
    ∃ Γ : OpenPartialHomeomorph E ((ℝ × ℝ) × (ℝ × ℝ)), φ q ∈ Γ.source ∧
      ContDiffOn ℝ ∞ Γ Γ.source ∧ ContDiffOn ℝ ∞ Γ.symm Γ.target ∧
      (∀ x ∈ Γ.source, x ∈ S ↔ (Γ x).2 = 0) ∧
      ∀ x ∈ Γ.source, x ∈ S → (Γ x).1 ∈ V ∧ φ (Γ x).1 = x := by
  obtain ⟨e, B, he⟩ := exists_extend_injective hfin (h.injective_fderiv hq)
  let G : (ℝ × ℝ) × (ℝ × ℝ) → E := fun y => φ y.1 + B y.2
  have hG : ContDiffOn ℝ ∞ G (V ×ˢ Set.univ) :=
    (h.contDiffOn.comp contDiff_fst.contDiffOn fun y hy => hy.1).add
      (B.contDiff.comp contDiff_snd).contDiffOn
  have hd : HasFDerivAt G (e : (ℝ × ℝ) × (ℝ × ℝ) →L[ℝ] E) (q, 0) := by
    have h₁ : HasFDerivAt (fun y : (ℝ × ℝ) × (ℝ × ℝ) => φ y.1)
        ((fderiv ℝ φ q).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ))) (q, (0 : ℝ × ℝ)) :=
      (h.differentiableAt hq).hasFDerivAt.comp (q, (0 : ℝ × ℝ)) hasFDerivAt_fst
    refine (h₁.add (B.hasFDerivAt.comp (q, (0 : ℝ × ℝ)) hasFDerivAt_snd)).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun y => ?_
    rw [ContinuousLinearEquiv.coe_coe, ← Prod.mk.eta (p := y), he]
    rfl
  obtain ⟨Γ₀, hq0, hsub, hΓ, hs, hs'⟩ := Manifold.exists_openPartialHomeomorph_contDiffOn
    (h.isOpen.prod isOpen_univ) (show (q, (0 : ℝ × ℝ)) ∈ V ×ˢ Set.univ from ⟨hq, trivial⟩) hG hd
  let N : Set (ℝ × ℝ) := {z | (z, (0 : ℝ × ℝ)) ∈ Γ₀.source}
  have hNV : N ⊆ V := fun z hz => (hsub hz).1
  have hN : IsOpen N :=
    Γ₀.open_source.preimage (continuous_id.prodMk continuous_const)
  obtain ⟨U, hU, hNU⟩ := h.exists_isOpen_image hNV hN
  have h0 : ∀ z, Γ₀ (z, 0) = φ z := fun z => by simp [hΓ, G]
  have key : ∀ x ∈ S ∩ U, ∃ z ∈ N, φ z = x ∧ Γ₀.symm x = (z, 0) := by
    intro x hx
    rw [← hNU] at hx
    obtain ⟨z, hz, rfl⟩ := hx
    exact ⟨z, hz, rfl, by rw [← h0, Γ₀.left_inv hz]⟩
  have hqU : φ q ∈ S ∩ U := hNU ▸ Set.mem_image_of_mem φ hq0
  refine ⟨Γ₀.symm.restrOpen U hU, ⟨?_, hqU.2⟩, hs'.mono fun x hx => hx.1,
    hs.mono fun x hx => hx.1, fun x hx => ⟨fun hxS => ?_, fun hx0 => ?_⟩, fun x hx hxS => ?_⟩
  · rw [← h0]
    exact Γ₀.map_source hq0
  · obtain ⟨z, -, -, hz⟩ := key x ⟨hxS, hx.2⟩
    exact congrArg Prod.snd hz
  · have hz : Γ₀.symm x = ((Γ₀.symm x).1, 0) := Prod.ext rfl hx0
    have hzs : ((Γ₀.symm x).1, (0 : ℝ × ℝ)) ∈ Γ₀.source := hz ▸ Γ₀.map_target hx.1
    rw [← Γ₀.right_inv hx.1, hz, h0]
    exact h.mapsTo (hNV hzs)
  · obtain ⟨z, hzN, hzx, hz⟩ := key x ⟨hxS, hx.2⟩
    show (Γ₀.symm x).1 ∈ V ∧ φ (Γ₀.symm x).1 = x
    rw [hz]
    exact ⟨hNV hzN, hzx⟩

omit [FiniteDimensional ℝ E] in
/-- In straightening coordinates the derivative of the parameters undoes that of the
parametrization. -/
theorem fderiv_straightening_fst (h : IsPositiveChart S c V φ)
    {Γ : OpenPartialHomeomorph E ((ℝ × ℝ) × (ℝ × ℝ))} (hΓ : ContDiffOn ℝ ∞ Γ Γ.source)
    (hmem : ∀ x ∈ Γ.source, x ∈ S → (Γ x).1 ∈ V ∧ φ (Γ x).1 = x)
    {z : ℝ × ℝ} (hz : z ∈ V) (hzs : φ z ∈ Γ.source) (v : ℝ × ℝ) :
    (fderiv ℝ Γ (φ z) (fderiv ℝ φ z v)).1 = v := by
  have hev : (fun z' => (Γ (φ z')).1) =ᶠ[𝓝 z] id := by
    filter_upwards [(h.differentiableAt hz).continuousAt (Γ.open_source.mem_nhds hzs),
      h.isOpen.mem_nhds hz] with z' hz's hz'
    obtain ⟨h1, h2⟩ := hmem _ hz's (h.mapsTo hz')
    exact h.injOn h1 hz' h2
  have hd : HasFDerivAt Γ (fderiv ℝ Γ (φ z)) (φ z) :=
    ((hΓ.differentiableOn (by simp)).differentiableAt (Γ.open_source.mem_nhds hzs)).hasFDerivAt
  have hc : HasFDerivAt (fun z' => (Γ (φ z')).1)
      ((ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ)).comp
        ((fderiv ℝ Γ (φ z)).comp (fderiv ℝ φ z))) z :=
    hasFDerivAt_fst.comp z (hd.comp z (h.differentiableAt hz).hasFDerivAt)
  exact DFunLike.congr_fun (hc.unique ((hasFDerivAt_id z).congr_of_eventuallyEq hev)) v

/-- The tangent cone of a surface of a four-space at a point of a parametrized piece is in the
range of the derivative of the parametrization. -/
theorem tangentConeAt_subset_range (h : IsPositiveChart S c V φ) (hfin : Module.finrank ℝ E = 4)
    {q : ℝ × ℝ} (hq : q ∈ V) :
    tangentConeAt ℝ S (φ q) ⊆ Set.range (fderiv ℝ φ q) := by
  obtain ⟨Γ, hqs, hΓ, hΓ', hS, hmem⟩ := h.exists_straightening hfin hq
  have hd : HasFDerivAt Γ (fderiv ℝ Γ (φ q)) (φ q) :=
    ((hΓ.differentiableOn (by simp)).differentiableAt (Γ.open_source.mem_nhds hqs)).hasFDerivAt
  have hqS : φ q ∈ S := h.mapsTo hq
  intro v hv
  have hker : (fderiv ℝ Γ (φ q) v).2 = 0 := by
    have h0 : HasFDerivWithinAt (fun x => (Γ x).2) (0 : E →L[ℝ] ℝ × ℝ) S (φ q) :=
      (hasFDerivWithinAt_const (0 : ℝ × ℝ) (φ q) S).congr_of_eventuallyEq
        (by
          filter_upwards [self_mem_nhdsWithin,
            nhdsWithin_le_nhds (Γ.open_source.mem_nhds hqs)] with x hx hxs
          exact (hS x hxs).1 hx)
        ((hS _ hqs).1 hqS)
    simpa using (hasFDerivAt_snd.comp (φ q) hd).hasFDerivWithinAt.unique_on h0 hv
  refine ⟨(fderiv ℝ Γ (φ q) v).1, ?_⟩
  -- the derivative of the coordinates is injective
  have hd' : HasFDerivAt Γ.symm (fderiv ℝ Γ.symm (Γ (φ q))) (Γ (φ q)) :=
    ((hΓ'.differentiableOn (by simp)).differentiableAt
      (Γ.open_target.mem_nhds (Γ.map_source hqs))).hasFDerivAt
  have hid : ∀ u, fderiv ℝ Γ.symm (Γ (φ q)) (fderiv ℝ Γ (φ q) u) = u := fun u =>
    DFunLike.congr_fun ((hd'.comp (φ q) hd).unique ((hasFDerivAt_id (φ q)).congr_of_eventuallyEq
      (eventually_of_mem (Γ.open_source.mem_nhds hqs) fun x hx => Γ.left_inv hx))) u
  have hker' : ∀ z, (fderiv ℝ Γ (φ q) (fderiv ℝ φ q z)).2 = 0 := by
    intro z
    have hev : (fun z' => (Γ (φ z')).2) =ᶠ[𝓝 q] fun _ => 0 := by
      filter_upwards [(h.differentiableAt hq).continuousAt (Γ.open_source.mem_nhds hqs),
        h.isOpen.mem_nhds hq] with z' hz's hz'
      exact (hS _ hz's).1 (h.mapsTo hz')
    exact DFunLike.congr_fun ((hasFDerivAt_snd.comp q
      (hd.comp q (h.differentiableAt hq).hasFDerivAt)).unique
      ((hasFDerivAt_const (0 : ℝ × ℝ) q).congr_of_eventuallyEq hev)) z
  exact (hid _).symm.trans ((congrArg _ (Prod.ext (h.fderiv_straightening_fst hΓ hmem hq hqs _)
    ((hker' _).trans hker.symm))).trans (hid v))

end Knot.IsPositiveChart
