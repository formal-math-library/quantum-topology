/-
A gradation of a twisted bundle splits it into an even and an odd subbundle.
-/
import Canon.KTheory.RealK
import Canon.Lemmas.KTheory.KaroubiInverse
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Gradations and splittings

A gradation of a twisted bundle is an involution.  Its two eigenspaces are vector bundles again, so
that gradations are the same as splittings into an even and an odd part, which the even elements of
the group preserve and the odd ones exchange.

## Main definitions

* `KTheory.rangePart`: the ranges of a continuous field of idempotents of a vector bundle.

## Main results

* `KTheory.TwistedBundle.exists_gradation_iff`: gradations as splittings.
-/

noncomputable section

open Bundle Topology

namespace KTheory

section RangePart

variable {X : Type} [TopologicalSpace X] (ξ : ComplexVectorBundle X)
  (p : ∀ x, ξ.E x →ₗ[ℂ] ξ.E x) (hp : ∀ x v, p x (p x v) = p x v)
  (hc : Continuous fun w : TotalSpace ℂ ξ.E => (⟨w.proj, p w.proj w.snd⟩ : TotalSpace ℂ ξ.E))

/-- The topology of the total space of the ranges, as a part of the total space of the bundle. -/
instance rangePartTopology : TopologicalSpace (TotalSpace ℂ fun x => LinearMap.range (p x)) :=
  .induced (fun w => (⟨w.proj, w.snd.1⟩ : TotalSpace ℂ ξ.E)) inferInstance

/-- The inclusion of the total space of the ranges. -/
theorem isInducing_rangePart : IsInducing fun w : TotalSpace ℂ fun x => LinearMap.range (p x) =>
    (⟨w.proj, w.snd.1⟩ : TotalSpace ℂ ξ.E) :=
  .induced _

include hp hc in
/-- The ranges of a continuous field of idempotents of a vector bundle are locally trivial. -/
theorem exists_rangePart_chart (x₀ : X) :
    ∃ (F : Type) (_ : NormedAddCommGroup F) (_ : NormedSpace ℂ F)
      (_ : FiniteDimensional ℂ F) (U : Set X) (φ : ∀ y, LinearMap.range (p y) →ₗ[ℂ] F)
      (ψ : ∀ y, F →ₗ[ℂ] LinearMap.range (p y)),
      IsOpen U ∧ x₀ ∈ U ∧ (∀ y ∈ U, ∀ v, ψ y (φ y v) = v) ∧ (∀ y ∈ U, ∀ w, φ y (ψ y w) = w) ∧
      ContinuousOn (fun w : TotalSpace ℂ fun x => LinearMap.range (p x) =>
        (w.proj, φ w.proj w.snd)) (TotalSpace.proj ⁻¹' U) ∧
      ContinuousOn (fun q : X × F =>
        (⟨q.1, ψ q.1 q.2⟩ : TotalSpace ℂ fun x => LinearMap.range (p x))) (U ×ˢ Set.univ) := by
  obtain ⟨F, _, _, _, U, φ, ψ, hU, hx, hψφ, hφψ, hφ, hψ⟩ := ξ.locallyTrivial x₀
  have := FiniteDimensional.complete ℂ F
  have hι := isInducing_rangePart ξ p
  have hfix : ∀ y (v : LinearMap.range (p y)), p y v = v := by
    rintro y ⟨_, v, rfl⟩
    exact hp y v
  let P (y : X) : F →L[ℂ] F := (φ y ∘ₗ p y ∘ₗ ψ y).toContinuousLinearMap
  have hPc : ContinuousOn P U := continuousOn_clm_apply.2 fun w =>
    (continuous_snd.comp_continuousOn hφ).comp
      (hc.comp_continuousOn (hψ.comp (continuousOn_id.prodMk continuousOn_const)
        fun y hy => ⟨hy, trivial⟩)) fun y hy => hy
  have hPP : ∀ y ∈ U, P y * P y = P y := fun y hy => ContinuousLinearMap.ext fun w => by
    show φ y (p y (ψ y (φ y (p y (ψ y w))))) = φ y (p y (ψ y w))
    rw [hψφ y hy, hp]
  let g (y : X) : F →L[ℂ] F := P y * P x₀ + (1 - P y) * (1 - P x₀)
  have hgc : ContinuousOn g U := (hPc.mul continuousOn_const).add
    ((continuousOn_const.sub hPc).mul continuousOn_const)
  have hg₁ : ∀ y ∈ U, g y * P x₀ = P y * P x₀ := fun y hy => by
    simp only [g, add_mul, mul_assoc, hPP x₀ hx, sub_mul, one_mul, sub_self, mul_zero, add_zero]
  have hg₂ : ∀ y ∈ U, P y * g y = P y * P x₀ := fun y hy => by
    simp only [g, mul_add, ← mul_assoc, hPP y hy, mul_sub, mul_one, sub_self, zero_mul, add_zero]
  let V : Set X := U ∩ g ⁻¹' {a | IsUnit a}
  have hV : ∀ y ∈ V, g y * Ring.inverse (g y) = 1 ∧ Ring.inverse (g y) * g y = 1 := fun y hy =>
    ⟨Ring.mul_inverse_cancel _ hy.2, Ring.inverse_mul_cancel _ hy.2⟩
  have hgi : ContinuousOn (fun y => Ring.inverse (g y)) V := fun y hy => by
    obtain ⟨u, hu⟩ := hy.2
    exact (hu ▸ NormedRing.inverse_continuousAt u :
      ContinuousAt Ring.inverse (g y)).comp_continuousWithinAt (hgc.mono Set.inter_subset_left y hy)
  let W : Submodule ℂ F := LinearMap.range (P x₀ : F →ₗ[ℂ] F)
  have hW : ∀ w : W, P x₀ (w : F) = w := by
    rintro ⟨_, w, rfl⟩
    exact DFunLike.congr_fun (hPP x₀ hx) w
  refine ⟨W, inferInstance, inferInstance, inferInstance, V,
    fun y => LinearMap.codRestrict _ (((P x₀ * Ring.inverse (g y) : F →L[ℂ] F) : F →ₗ[ℂ] F) ∘ₗ
      φ y ∘ₗ Submodule.subtype _) fun v => ⟨Ring.inverse (g y) (φ y v), rfl⟩,
    fun y => LinearMap.codRestrict _ (p y ∘ₗ ψ y ∘ₗ Submodule.subtype _) fun w => ⟨ψ y w, rfl⟩,
    hgc.isOpen_inter_preimage hU Units.isOpen, ⟨hx, ?_⟩, fun y hy v => Subtype.ext ?_,
    fun y hy w => Subtype.ext ?_, ?_, ?_⟩
  · show IsUnit (g x₀)
    have : g x₀ = 1 := by
      simp only [g, hPP x₀ hx, sub_mul, mul_sub, one_mul, mul_one, sub_self, sub_zero,
        add_sub_cancel]
    exact this ▸ isUnit_one
  · show p y (ψ y (P x₀ (Ring.inverse (g y) (φ y v)))) = v
    have h := DFunLike.congr_fun (hg₂ y hy.1) (Ring.inverse (g y) (φ y v))
    have h' : g y (Ring.inverse (g y) (φ y v)) = φ y v := DFunLike.congr_fun (hV y hy).1 (φ y v)
    have h'' : φ y (p y (ψ y (g y (Ring.inverse (g y) (φ y v))))) =
        φ y (p y (ψ y (P x₀ (Ring.inverse (g y) (φ y v))))) := h
    rw [h', hψφ y hy.1, hfix] at h''
    rw [← hψφ y hy.1 (p y _), ← h'', hψφ y hy.1]
  · show P x₀ (Ring.inverse (g y) (φ y (p y (ψ y w)))) = w
    have h : g y (P x₀ (w : F)) = P y (P x₀ (w : F)) := DFunLike.congr_fun (hg₁ y hy.1) (w : F)
    rw [hW] at h
    have h' : Ring.inverse (g y) (g y w) = w := DFunLike.congr_fun (hV y hy).2 (w : F)
    rw [show φ y (p y (ψ y w)) = P y w from rfl, ← h, h', hW]
  · have hπ : Continuous (TotalSpace.proj : TotalSpace ℂ (fun x => LinearMap.range (p x)) → X) :=
      ξ.continuous_proj.comp hι.continuous
    have h : ContinuousOn (fun w : TotalSpace ℂ fun x => LinearMap.range (p x) =>
        (P x₀ * Ring.inverse (g w.proj)) (φ w.proj w.snd)) (TotalSpace.proj ⁻¹' V) :=
      (continuousOn_const.mul (hgi.comp hπ.continuousOn fun w hw => hw)).clm_apply
        ((continuous_snd.comp_continuousOn hφ).comp hι.continuous.continuousOn fun w hw => hw.1)
    exact hπ.continuousOn.prodMk (IsInducing.subtypeVal.continuousOn_iff.2 h)
  · refine hι.continuousOn_iff.2 ?_
    exact hc.comp_continuousOn (hψ.comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)).continuousOn
        fun q hq => ⟨hq.1.1, trivial⟩)

/-- The ranges of a continuous field of idempotents of a vector bundle, as a vector bundle. -/
def rangePart : ComplexVectorBundle X where
  E x := LinearMap.range (p x)
  continuous_proj := ξ.continuous_proj.comp (isInducing_rangePart ξ p).continuous
  locallyTrivial := exists_rangePart_chart ξ p hp hc

end RangePart

namespace TwistedBundle

variable {τ : EquivariantTwist}

/-- **A gradation is a splitting into an even and an odd part.**  A field of endomorphisms of a
twisted bundle is a gradation if and only if the bundle is the sum of two vector bundles on which
it is `1` and `-1`, and which the even elements of the group preserve and the odd ones exchange. -/
theorem exists_gradation_iff (E : TwistedBundle τ) (η : ∀ x, E.bundle.E x →ₗ[ℂ] E.bundle.E x) :
    (∃ γ : E.Gradation, γ.toFun = η) ↔
      ∃ (E₀ E₁ : ComplexVectorBundle τ.space) (f : ∀ x, E.bundle.E x ≃ₗ[ℂ] (E₀.whitneySum E₁).E x),
        Continuous (fun w : TotalSpace ℂ E.bundle.E =>
          (⟨w.proj, f w.proj w.snd⟩ : TotalSpace ℂ (E₀.whitneySum E₁).E)) ∧
        Continuous (fun w : TotalSpace ℂ (E₀.whitneySum E₁).E =>
          (⟨w.proj, (f w.proj).symm w.snd⟩ : TotalSpace ℂ E.bundle.E)) ∧
        (∀ x v, f x (η x v) = ((f x v).1, -(f x v).2)) ∧
        ∀ (e : τ.extension.carrier) {x y : τ.space}
          (h : y = τ.act (τ.extension.ext.rightHom e) x) (v : E.bundle.E x),
          (τ.paritySign (τ.extension.ext.rightHom e) = 1 →
            ((f x v).1 = 0 → (f y (E.op e h v)).1 = 0) ∧
            ((f x v).2 = 0 → (f y (E.op e h v)).2 = 0)) ∧
          (τ.paritySign (τ.extension.ext.rightHom e) = -1 →
            ((f x v).1 = 0 → (f y (E.op e h v)).2 = 0) ∧
            ((f x v).2 = 0 → (f y (E.op e h v)).1 = 0)) := by
  constructor
  · rintro ⟨γ, rfl⟩
    let p (s : ℤˣ) (x : τ.space) : E.bundle.E x →ₗ[ℂ] E.bundle.E x :=
      (2⁻¹ : ℂ) • LinearMap.id + (((s : ℤ) : ℂ) * 2⁻¹) • γ.toFun x
    have hp (s : ℤˣ) x v : p s x v = (2⁻¹ : ℂ) • v + (((s : ℤ) : ℂ) * 2⁻¹) • γ.toFun x v := rfl
    have hs (s : ℤˣ) : ((s : ℤ) : ℂ) * ((s : ℤ) : ℂ) = 1 := by
      rcases Int.units_eq_one_or s with rfl | rfl <;> norm_num
    have hpc (s : ℤˣ) : Continuous fun w : TotalSpace ℂ E.bundle.E =>
        (⟨w.proj, p s w.proj w.snd⟩ : TotalSpace ℂ E.bundle.E) :=
      continuous_total_lincomb E.bundle E.bundle.continuous_proj continuous_const continuous_const
        continuous_id γ.continuous_toFun
    have hpp (s : ℤˣ) x v : p s x (p s x v) = p s x v := by
      simp only [hp, map_add, map_smul, γ.toFun_toFun]
      match_scalars
      · linear_combination 4⁻¹ * hs s
      · ring
    have hsum x v : p 1 x v + p (-1) x v = v := by
      simp only [hp, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]
      module
    have hη (s : ℤˣ) x v : p s x (γ.toFun x v) = ((s : ℤ) : ℂ) • p s x v := by
      simp only [hp, γ.toFun_toFun]
      match_scalars
      · linear_combination -2⁻¹ * hs s
      · ring
    have hop (s : ℤˣ) (e : τ.extension.carrier) {x y : τ.space}
        (h : y = τ.act (τ.extension.ext.rightHom e) x) v :
        p (τ.paritySign (τ.extension.ext.rightHom e) * s) y (E.op e h v) =
          E.op e h (p s x v) := by
      simp only [hp, map_add, map_smulₛₗ, map_mul, map_inv₀, map_ofNat, map_intCast, γ.op_toFun,
        Units.val_mul, Int.cast_mul]
      module
    have hzero (s : ℤˣ) x v : p s x (p (-s) x v) = 0 := by
      simp only [hp, map_add, map_smul, γ.toFun_toFun, Units.val_neg, Int.cast_neg]
      match_scalars
      · linear_combination -4⁻¹ * hs s
      · ring
    let f (x : τ.space) : E.bundle.E x ≃ₗ[ℂ] LinearMap.range (p 1 x) × LinearMap.range (p (-1) x) :=
      { (p 1 x).rangeRestrict.prod (p (-1) x).rangeRestrict with
        invFun w := w.1.1 + w.2.1
        left_inv := hsum x
        right_inv := by
          rintro ⟨⟨_, v, rfl⟩, ⟨_, w, rfl⟩⟩
          have h := hzero (-1) x v
          rw [neg_neg] at h
          refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
          · show p 1 x (p 1 x v + p (-1) x w) = p 1 x v
            rw [map_add, hpp, hzero, add_zero]
          · show p (-1) x (p 1 x v + p (-1) x w) = p (-1) x w
            rw [map_add, hpp, h, zero_add] }
    have hf₁ {x} (v : E.bundle.E x) : (f x v).1 = 0 ↔ p 1 x v = 0 := Subtype.ext_iff
    have hf₂ {x} (v : E.bundle.E x) : (f x v).2 = 0 ↔ p (-1) x v = 0 := Subtype.ext_iff
    let E₀ := rangePart E.bundle (p 1) (hpp 1) (hpc 1)
    let E₁ := rangePart E.bundle (p (-1)) (hpp (-1)) (hpc (-1))
    have hd := RealBundle.sum_isInducing E₀ E₁
    have hd₀ := isInducing_rangePart E.bundle (p 1)
    have hd₁ := isInducing_rangePart E.bundle (p (-1))
    refine ⟨E₀, E₁, f, ?_, ?_, fun x v => ?_, fun e x y h v => ⟨fun hc => ?_, fun hc => ?_⟩⟩
    · exact hd.continuous_iff.2 ((hd₀.continuous_iff.2 (hpc 1)).prodMk
        (hd₁.continuous_iff.2 (hpc (-1))))
    · refine (continuous_total_lincomb E.bundle (E₀.whitneySum E₁).continuous_proj
        (continuous_const (y := (1 : ℂ))) (continuous_const (y := (1 : ℂ)))
        (hd₀.continuous.comp (continuous_fst.comp hd.continuous))
        (hd₁.continuous.comp (continuous_snd.comp hd.continuous))).congr fun w => ?_
      simp only [one_smul]
      rfl
    · refine Prod.ext (Subtype.ext ((hη 1 x v).trans ?_)) (Subtype.ext ((hη (-1) x v).trans ?_))
      · simp; rfl
      · simp; rfl
    · have h₁ := hop 1 e h v
      have h₂ := hop (-1) e h v
      rw [hc, one_mul] at h₁ h₂
      exact ⟨fun hv => (hf₁ _).2 (h₁.trans (by rw [(hf₁ v).1 hv, map_zero])),
        fun hv => (hf₂ _).2 (h₂.trans (by rw [(hf₂ v).1 hv, map_zero]))⟩
    · have h₁ := hop 1 e h v
      have h₂ := hop (-1) e h v
      rw [hc, mul_one] at h₁
      rw [hc, neg_mul_neg, one_mul] at h₂
      exact ⟨fun hv => (hf₂ _).2 (h₁.trans (by rw [(hf₁ v).1 hv, map_zero])),
        fun hv => (hf₁ _).2 (h₂.trans (by rw [(hf₂ v).1 hv, map_zero]))⟩
  · rintro ⟨E₀, E₁, f, hf, hf', hη, hop⟩
    have hd := RealBundle.sum_isInducing E₀ E₁
    refine ⟨⟨η, fun x v => (f x).injective ?_, ?_, fun e x y h v => (f y).injective ?_⟩, rfl⟩
    · rw [hη, hη, neg_neg]
      rfl
    · have hN : Continuous fun w : TotalSpace ℂ (E₀.whitneySum E₁).E =>
          (⟨w.proj, (w.snd.1, -w.snd.2)⟩ : TotalSpace ℂ (E₀.whitneySum E₁).E) :=
        hd.continuous_iff.2 ((continuous_fst.comp hd.continuous).prodMk
          ((continuous_total_lincomb E₁ (E₀.whitneySum E₁).continuous_proj
            (continuous_const (y := (-1 : ℂ))) (continuous_const (y := (0 : ℂ)))
            (continuous_snd.comp hd.continuous) (continuous_snd.comp hd.continuous)).congr
              fun w => by simp))
      refine (hf'.comp (hN.comp hf)).congr fun w => ?_
      show (⟨w.proj, (f w.proj).symm ((f w.proj w.snd).1, -(f w.proj w.snd).2)⟩ :
        TotalSpace ℂ E.bundle.E) = _
      rw [← hη, LinearEquiv.symm_apply_apply]
    · obtain ⟨v₀, h₀⟩ := (f x).surjective ((f x v).1, 0)
      obtain ⟨v₁, h₁⟩ := (f x).surjective (0, (f x v).2)
      have hv : v = v₀ + v₁ := (f x).injective (by
        rw [map_add, h₀, h₁]
        exact Prod.ext (add_zero _).symm (zero_add _).symm)
      have hηv : η x v = v₀ - v₁ := (f x).injective (by
        rw [map_sub, h₀, h₁, hη]
        exact Prod.ext (sub_zero _).symm (zero_sub _).symm)
      rw [map_smul, hη, hηv, map_sub, map_sub, hv, map_add, map_add]
      rcases Int.units_eq_one_or (τ.paritySign (τ.extension.ext.rightHom e)) with hc | hc
      · have a₀ := ((hop e h v₀).1 hc).2 (congrArg Prod.snd h₀)
        have a₁ := ((hop e h v₁).1 hc).1 (congrArg Prod.fst h₁)
        rw [hc]
        refine Prod.ext ?_ ?_
        · show (f y (E.op e h v₀)).1 - (f y (E.op e h v₁)).1 =
            (((1 : ℤˣ) : ℤ) : ℂ) • ((f y (E.op e h v₀)).1 + (f y (E.op e h v₁)).1)
          rw [a₁]
          simp
        · show (f y (E.op e h v₀)).2 - (f y (E.op e h v₁)).2 =
            (((1 : ℤˣ) : ℤ) : ℂ) • -((f y (E.op e h v₀)).2 + (f y (E.op e h v₁)).2)
          rw [a₀]
          simp
      · have a₀ := ((hop e h v₀).2 hc).2 (congrArg Prod.snd h₀)
        have a₁ := ((hop e h v₁).2 hc).1 (congrArg Prod.fst h₁)
        rw [hc]
        refine Prod.ext ?_ ?_
        · show (f y (E.op e h v₀)).1 - (f y (E.op e h v₁)).1 =
            (((-1 : ℤˣ) : ℤ) : ℂ) • ((f y (E.op e h v₀)).1 + (f y (E.op e h v₁)).1)
          rw [a₀]
          simp
        · show (f y (E.op e h v₀)).2 - (f y (E.op e h v₁)).2 =
            (((-1 : ℤˣ) : ℤ) : ℂ) • -((f y (E.op e h v₀)).2 + (f y (E.op e h v₁)).2)
          rw [a₁]
          simp

end TwistedBundle

end KTheory
