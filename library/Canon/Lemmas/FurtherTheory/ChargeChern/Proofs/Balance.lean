/-
Balances of fields that are constant on the rim of a spanning chain.
-/
import Canon.Bridge.Proofs.CGP.Torsion.Phase.Adapted

/-!
# Balances

A field without zeros on the complement of a link, constant on the rim of a spanning chain, has a
balance, and a change of its degree on the chain changes the balance twice.  A section which runs
against the cores on the new solid tori is constant on the rim and has degree one on their discs.

## Main results

* `FurtherTheory.ChargeChern.exists_hasBalance`
* `FurtherTheory.ChargeChern.hasBalance_add`
* `FurtherTheory.ChargeChern.isRimConstant_of_against`
* `FurtherTheory.ChargeChern.exists_hasDiscDegree_of_against`
-/

noncomputable section

open scoped Manifold ContDiff Real
open Set Metric Function Canon Canon.FieldDegree Canon.Link.IsSurgeryGluing

namespace FurtherTheory.ChargeChern

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {M : Type} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]
  {o : ManifoldOrientation (𝓡 3) M} {L : Canon.Link}
  {τ : Fin L.numComponents → ℝ × ℂ → E3} {ψ : SphereThree → M}
  {σ : Fin L.numComponents → ℝ × ℂ → M} (g : L.IsSurgeryGluing o τ ψ σ)
include g

/-- **A field constant on the rim has a balance.** -/
theorem exists_hasBalance (i : Fin L.numComponents) (c : Fin L.numComponents → ℤ) {r : ℝ}
    (hr : 0 < r) {f : E3 → E3} (hf : ContinuousOn f L.complement)
    (hf0 : ∀ x ∈ L.complement, f x ≠ 0) {ρ : E3} (hρ : ρ ≠ 0) (hrim : g.IsRimConstant hr f ρ)
    {S : singularChains E3 2} (hS : S ∈ chainsWithin L.complement 2)
    (hSb : singularBoundary E3 1 S = tubeBoundary g.tubes i c r) :
    ∃ n, g.HasBalance i c hr f S ρ n := by
  obtain ⟨γ, hγ, hγ0, hγ1⟩ := exists_path_ne_zero hρ (neg_ne_zero.2 hρ)
  let G : Option (Fin L.numComponents) → C(Circle × ℝ, E3) :=
    fun a => frameFamily (g.rimFrame i hr a) γ
  have hG : ∀ a p, G a p ≠ 0 := fun a p => (g.isFrame_rimFrame i hr a).ne_zero _ _ (hγ _)
  have hval : ∀ a x, f (g.rimLoop i r a x) = g.rimFrame i hr a (x, ρ) := fun a x => by
    cases a with
    | none => exact hrim.1 i x
    | some j => exact hrim.2 j x
  have hmem : ∀ a x, g.rimLoop i r a x ∈ L.complement := fun a x => by
    cases a with
    | none => exact g.longPoint_notMem i hr x
    | some j => exact g.merPoint_notMem j hr x
  have hpush : ∀ (F : E3 → E3) (hF : ContinuousOn F L.complement) a,
      fieldPush F 1 (pushChain (g.rimLoop i r a) 1 circleCycle) =
        pushChain (⟨fun x => F (g.rimLoop i r a x),
          hF.comp_continuous (g.rimLoop i r a).continuous (hmem a)⟩ : C(Circle, E3)) 1
            circleCycle := fun F hF a => by
    let l : C(Circle, ↥L.complement) := ⟨fun x => ⟨g.rimLoop i r a x, hmem a x⟩,
      (g.rimLoop i r a).continuous.subtype_mk _⟩
    have hl : pushChain (g.rimLoop i r a) 1 circleCycle =
        pushChain (subtypeInclusion L.complement) 1 (pushChain l 1 circleCycle) :=
      pushChain_comp (subtypeInclusion L.complement) l circleCycle
    rw [hl, fieldPush_eq_pushChain hF, ← pushChain_comp]
    rfl
  have hneg : ContinuousOn (fun x => -f x) L.complement := hf.neg
  set b := fieldPush f 2 S - fieldPush (fun x => -f x) 2 S +
    ∑ a, rimCoef c a • pushChain (G a) 2 (prismChain Circle 1 1 circleCycle) with hb
  refine ⟨sphereDegree b, b, ?_, ?_, rfl, ?_⟩
  · exact add_mem (sub_mem (fieldPush_mem hf (fun x hx => hf0 x hx) hS)
      (fieldPush_mem hneg (fun x hx => neg_ne_zero.2 (hf0 x hx)) hS))
      (sum_mem fun a _ => zsmul_mem (pushChain_mem_punctured (hG a) _) _)
  · simp only [hb, map_add, map_sub, map_sum, map_zsmul, singularBoundary_fieldPush hf hS,
      singularBoundary_fieldPush hneg hS, hSb, g.tubeBoundary_eq_rimSum, hpush f hf,
      hpush _ hneg, singularBoundary_pushChain_prismChain, singularBoundary_circleCycle, map_zero,
      sub_zero, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [show timeSlice (G a) 0 = ⟨fun x => f (g.rimLoop i r a x),
        hf.comp_continuous (g.rimLoop i r a).continuous (hmem a)⟩ from
      ContinuousMap.ext fun x => by simp [timeSlice, G, frameFamily, hγ0, hval],
      show timeSlice (G a) 1 = ⟨fun x => -f (g.rimLoop i r a x),
        hneg.comp_continuous (g.rimLoop i r a).continuous (hmem a)⟩ from
      ContinuousMap.ext fun x => by
        simp [timeSlice, G, frameFamily, hγ1, hval, (g.isFrame_rimFrame i hr a).map_neg]]
    show rimCoef c a • _ - rimCoef c a • _ + rimCoef c a • (_ - _) = _
    refine (congrArg (· + _) (zsmul_sub _ _ _).symm).trans ?_
    rw [← zsmul_add]
    simp only [sub_add_sub_cancel, sub_self]
    exact zsmul_zero _
  · simp only [hb, degreeClass, QuotientAddGroup.mk_add, QuotientAddGroup.mk_sub,
      QuotientAddGroup.mk_sum, QuotientAddGroup.mk_zsmul, g.rimArc_eq_rimSum]
    congr 1
    refine Finset.sum_congr rfl fun a _ => congrArg (rimCoef c a • ·) ?_
    exact cylinderClass_eq_arcClass (g.isFrame_rimFrame i hr a) γ (G := G a) (fun _ _ _ => rfl)
      (fun t _ => hγ t) hγ0 hγ1 singularBoundary_circleCycle

/-- Fields whose degrees on the chain differ by `d`, with one value on the rim, have balances
which differ by `2 d`. -/
theorem hasBalance_add (i : Fin L.numComponents) (c : Fin L.numComponents → ℤ) {r : ℝ}
    (hr : 0 < r) {E : Set E3} {f f' : E3 → E3} (hf : ContinuousOn f E) (hf' : ContinuousOn f' E)
    {S : singularChains E3 2} (hS : S ∈ chainsWithin E 2) {ρ : E3} {n d : ℤ}
    (hd : HasDegree (degreeClass (fieldPush f' 2 S) - degreeClass (fieldPush f 2 S)) d)
    (hb : g.HasBalance i c hr f S ρ n) : g.HasBalance i c hr f' S ρ (n + 2 * d) := by
  unfold Canon.Link.IsSurgeryGluing.HasBalance at hb ⊢
  convert hb.add (hd.sub hd.negClass) using 1
  · rw [map_sub, ← degreeClass_fieldPush_neg hf' hS, ← degreeClass_fieldPush_neg hf hS]
    abel
  · ring

variable {X : ∀ x : M, TangentSpace (𝓡 3) x}
  (hX : ∀ j (p : ℝ × ℂ), ‖p.2‖ < 1 → (X (σ j p) : E3) =
    differential 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (σ j) p (-1, 0))
include hX

/-- In the new solid tori a section against the cores is minus the axis. -/
theorem coordField_of_against (j : Fin L.numComponents) {p : ℝ × ℂ} (hp : ‖p.2‖ < 1) :
    coordField (σ j) X p = -axis := by
  rw [axis, neg_vec, neg_zero]
  exact g.coordField_eq (hX j p hp)

/-- A section against the cores is constant on the rim. -/
theorem isRimConstant_of_against {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    g.IsRimConstant hr (pullVector (ψ ∘ toSphereThree) X) (-axis) := by
  refine ⟨fun i a => ?_, fun j a => ?_⟩
  · rw [g.pullVector_longPoint i hr, coordField_of_against g hX i (by
      simpa [Circle.norm_coe, abs_of_pos hr] using hr1), twisted_apply, rot_neg_axis]
  · obtain ⟨θ, rfl⟩ := Circle.exp_surjective a
    rw [show θ = 2 * π * (θ / (2 * π)) by field_simp, g.pullVector_merPoint j hr,
      coordField_of_against g hX j (by simpa [abs_of_pos hr] using hr1)]

/-- On a meridian disc a section against the cores has degree one. -/
theorem exists_hasDiscDegree_of_against (i : Fin L.numComponents) {r : ℝ} (hr : 0 < r)
    (hr1 : r < 1) (hs : tubeSign (τ i) = 1) :
    ∃ W : C(ℂ, E3), (∀ z : ℂ, ‖z‖ ≤ 1 → W z = coordField (σ i) X (0, (r : ℂ) * z)) ∧
      HasDiscDegree (g.longFrame i hr) W (-axis) 1 := by
  refine ⟨ContinuousMap.const ℂ (-axis), fun z hz => (coordField_of_against g hX i ?_).symm,
    HasDiscDegree.of_radial_neg_axis (g.isFrame_longFrame i hr) (ContinuousMap.const ℝ (-axis))
      (fun a t _ => by simp [rot_neg_axis]) (fun _ _ => neg_axis_ne_zero) rfl
      (g.hasTurnDegree_longFrame i hr hs)⟩
  show ‖(r : ℂ) * z‖ < 1
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
  exact lt_of_le_of_lt (mul_le_of_le_one_right hr.le hz) hr1

end FurtherTheory.ChargeChern
