import Canon.Lemmas.FurtherTheory.ClopenFunction
import Canon.Lemmas.FurtherTheory.StolzTeichner.ConstantMap
import Canon.Lemmas.FurtherTheory.StolzTeichner.EmptyLocus
import Canon.Lemmas.FurtherTheory.StolzTeichner.Translation

/-!
# Preimages of closed and open parts of a manifold

## Main definitions

* `FurtherTheory.CSManifold.SmoothMap.preimage v P`: the points that a smooth map to a manifold
  sends to a closed and open set.
-/

open TopologicalSpace Set Filter
open scoped Manifold ContDiff

noncomputable section

universe u

namespace FurtherTheory.CSManifold

variable {M N : CSManifold.{u}}

/-- A function that is constant near a point has this constant as its value. -/
theorem hasValue_of_restrict_eq {U V : Opens M.space} (h : V ≤ U) {a : M.functions U} {c : ℂ}
    (ha : M.restrict h a = algebraMap ℂ _ c) {x : M.space} (hx : x ∈ V) : M.HasValue a x c :=
  (hasValue_restrict_iff h hx).1 (ha ▸ M.hasValue_algebraMap hx c)

/-- The points where an idempotent function has the value one. -/
def idempotentSupport (e : M.functions ⊤) (he : e * e = e) : Clopens M.space where
  carrier := {x | M.HasValue e x 1}
  isClopen' := by
    have h (V : Opens M.space) : M.restrict le_top e * M.restrict (le_top : V ≤ ⊤) e =
        M.restrict le_top e := (map_mul (M.restrict le_top).toAlgHom e e).symm.trans (congrArg _ he)
    refine ⟨isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun x hx => ?_),
      isOpen_iff_mem_nhds.2 fun x hx => ?_⟩
    · obtain ⟨c, hc⟩ := exists_hasValue (U := ⊤) trivial e
      obtain ⟨V, hV, hxV, hu⟩ := hc 1 fun h => hx (h ▸ hc)
      refine mem_of_superset (V.2.mem_nhds hxV) fun y hy hy' => one_ne_zero (hy'.unique (U := ⊤)
        trivial (hasValue_of_restrict_eq hV (hu.mul_left_cancel ?_) hy))
      rw [map_zero, mul_zero, sub_mul, map_one, one_mul]
      exact sub_eq_zero.2 (h V)
    · obtain ⟨V, hV, hxV, hu⟩ := HasValue.exists_isUnit hx one_ne_zero
      refine mem_of_superset (V.2.mem_nhds hxV) fun y hy =>
        hasValue_of_restrict_eq hV (hu.mul_right_cancel ?_) hy
      rw [map_one, one_mul]
      exact h V

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] [T2Space X]
  [SecondCountableTopology X]

/-- The points that a smooth map sends to the closed and open set `P`. -/
def SmoothMap.preimage (v : M.SmoothMap I X) (P : Clopens X) : Clopens M.space :=
  idempotentSupport (v.pullback (clopenFunction I P)) <|
    (map_mul v.pullback _ _).symm.trans (congrArg _ (clopenFunction_mul_self P))

theorem SmoothMap.mem_preimage_comp {v : N.SmoothMap I X} {f : Hom M N} {P : Clopens X}
    {x : M.space} : x ∈ (v.comp f).preimage P ↔ f x ∈ v.preimage P := by
  obtain ⟨c, hc⟩ := exists_hasValue (U := ⊤) trivial (v.pullback (clopenFunction I P))
  have h : M.HasValue ((v.comp f).pullback (clopenFunction I P)) x c :=
    (hc.pullback f).restrict _ trivial
  refine ⟨fun h' => ?_, fun h' => ?_⟩
  · rwa [h.unique (U := ⊤) trivial h'] at hc
  · rwa [hc.unique (U := ⊤) trivial h'] at h

theorem SmoothMap.mem_preimage_const {P : Clopens X} {x : X} {y : M.space} :
    y ∈ (SmoothMap.const M I x).preimage P ↔ x ∈ P := by
  have h : M.HasValue ((SmoothMap.const M I x).pullback (clopenFunction I P)) y
      ((clopenFunction I P x : ℝ) : ℂ) := by
    refine Eq.mp (congrArg (M.HasValue · y _) ?_) (M.hasValue_algebraMap (U := ⊤) trivial _)
    rw [Algebra.algebraMap_eq_smul_one, (M.functions ⊤).coe_smul]
    exact (Algebra.algebraMap_eq_smul_one _).symm
  refine Iff.trans ⟨fun h' => h.unique (U := ⊤) trivial h', fun h' => ?_⟩
    (Complex.ofReal_eq_one.trans (clopenFunction_eq_one (I := I)))
  rwa [h'] at h

theorem SmoothMap.notMem_preimage_bot {v : M.SmoothMap I X} {x : M.space} :
    x ∉ v.preimage (⊥ : Clopens X) := fun h => by
  have h₀ : clopenFunction I (⊥ : Clopens X) = 0 :=
    ContMDiffMap.ext fun x => indicator_of_notMem id 1
  have h₁ := M.hasValue_algebraMap (U := ⊤) (x := x) trivial 0
  rw [map_zero, ← map_zero v.pullback, ← h₀] at h₁
  exact one_ne_zero (HasValue.unique (U := ⊤) trivial h h₁)

/-- Germs over a manifold are compatible with preimages. -/
theorem Germ.IsOver.mem_preimage {A : Set M.space} {B : Set N.space} {φ : Germ A B}
    {v' : M.SmoothMap I X} {v : N.SmoothMap I X} (h : φ.IsOver v' v) {P : Clopens X} (x : A) :
    (φ.toFun x).1 ∈ v.preimage P ↔ x.1 ∈ v'.preimage P := by
  obtain ⟨ψ, rfl, h⟩ := h
  refine SmoothMap.mem_preimage_comp.symm.trans ?_
  rw [h]
  exact SmoothMap.mem_preimage_comp

end FurtherTheory.CSManifold
