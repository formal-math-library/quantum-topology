/-
Families of vectors and operators on the extended line which converge at both ends.
-/
import Mathlib.Data.EReal.Basic
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.ConvergingTerm
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.TrajectoryPath

/-!
# Converging families

A converging path together with its limits is a family on `[-∞, ∞]`.  In this form the converging
terms of order zero are an algebra of families of operators, and a formula for the operators of
points holds along a path and at its ends at once.

## Main definitions

* `FurtherProofs.MonopoleKnot.IsConverging f`: the function `f` on `[-∞, ∞]` is bounded with all
  derivatives and tends to its values at the ends.
* `FurtherProofs.MonopoleKnot.IsConvergingFamily hT p`: the vectors `p a` do so in every order.
* `FurtherProofs.MonopoleKnot.convergingTerms hT`: the algebra of the converging terms.
-/

open Set Module Filter Topology UniformSpace
open FarTopology.InstantonClosed.Cylinder
open SpectralFlow (SolvableOperator)
open scoped RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot

/-- The function `f` on `[-∞, ∞]` is bounded with all derivatives on the line and tends to its
values at both ends. -/
structure IsConverging {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (f : EReal → X) :
    Prop where
  isBddSmooth (j : ℕ) : IsBddSmooth j fun t : ℝ => f t
  tendsto_atBot : Tendsto (fun t : ℝ => f t) atBot (𝓝 (f ⊥))
  tendsto_atTop : Tendsto (fun t : ℝ => f t) atTop (𝓝 (f ⊤))

namespace IsConverging

variable {X Z W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Z]
  [NormedSpace ℝ Z] [NormedAddCommGroup W] [NormedSpace ℝ W] {f : EReal → X} {g : EReal → Z}

/-- Images under linear maps. -/
theorem map (hf : IsConverging f) (L : X →L[ℝ] Z) : IsConverging fun a => L (f a) where
  isBddSmooth j := (hf.isBddSmooth j).map L
  tendsto_atBot := (L.continuous.tendsto _).comp hf.tendsto_atBot
  tendsto_atTop := (L.continuous.tendsto _).comp hf.tendsto_atTop

/-- Sums. -/
theorem add {f' : EReal → X} (hf : IsConverging f) (hf' : IsConverging f') :
    IsConverging fun a => f a + f' a where
  isBddSmooth j := (hf.isBddSmooth j).add (hf'.isBddSmooth j)
  tendsto_atBot := hf.tendsto_atBot.add hf'.tendsto_atBot
  tendsto_atTop := hf.tendsto_atTop.add hf'.tendsto_atTop

/-- Differences. -/
theorem sub {f' : EReal → X} (hf : IsConverging f) (hf' : IsConverging f') :
    IsConverging fun a => f a - f' a where
  isBddSmooth j := (hf.isBddSmooth j).sub (hf'.isBddSmooth j)
  tendsto_atBot := hf.tendsto_atBot.sub hf'.tendsto_atBot
  tendsto_atTop := hf.tendsto_atTop.sub hf'.tendsto_atTop

/-- Constant functions. -/
theorem const (x : X) : IsConverging fun _ => x where
  isBddSmooth j := by
    induction j generalizing x with
    | zero => exact ⟨continuous_const, _, fun _ => le_rfl⟩
    | succ j ih => exact ⟨⟨_, fun _ => le_rfl⟩, _, fun t => hasDerivAt_const t x, ih 0⟩
  tendsto_atBot := tendsto_const_nhds
  tendsto_atTop := tendsto_const_nhds

/-- Products. -/
theorem bilinear (hf : IsConverging f) (hg : IsConverging g) (L : X →L[ℝ] Z →L[ℝ] W) :
    IsConverging fun a => L (f a) (g a) where
  isBddSmooth j := (hf.isBddSmooth j).bilinear (hg.isBddSmooth j) L
  tendsto_atBot := (L.continuous₂.tendsto _).comp (hf.tendsto_atBot.prodMk_nhds hg.tendsto_atBot)
  tendsto_atTop := (L.continuous₂.tendsto _).comp (hf.tendsto_atTop.prodMk_nhds hg.tendsto_atTop)

/-- **The derivative** tends to zero at both ends. -/
theorem deriv (hf : IsConverging f) {f' : EReal → X}
    (h : ∀ t : ℝ, HasDerivAt (fun s : ℝ => f s) (f' t) t) (h₀ : f' ⊥ = 0) (h₁ : f' ⊤ = 0) :
    IsConverging f' := by
  have h1 : ∀ j, IsBddSmooth j fun t : ℝ => f' t := fun j => by
    have h2 := forall_isBddSmooth_deriv hf.isBddSmooth j
    rwa [funext fun t => (h t).deriv] at h2
  obtain ⟨-, f'', hd, hb⟩ := h1 1
  obtain ⟨M, hM⟩ := hb.exists_bound
  refine ⟨h1, ?_, h₁ ▸ tendsto_deriv_of_tendsto h hd hM hf.tendsto_atTop⟩
  have h2 := tendsto_deriv_of_tendsto (f := fun t : ℝ => f (-t : ℝ))
    (f' := fun t : ℝ => -f' (-t : ℝ)) (f'' := fun t => f'' (-t))
    (fun t => ((h (-t)).scomp t (hasDerivAt_neg t)).congr_deriv (by simp))
    (fun t => ((hd (-t)).scomp t (hasDerivAt_neg t)).neg.congr_deriv (by simp)) (fun t => hM _)
    (hf.tendsto_atBot.comp tendsto_neg_atTop_atBot)
  have h3 := (h2.comp tendsto_neg_atBot_atTop).neg
  simpa [Function.comp_def, h₀] using h3

/-- Inverses of functions that are bounded from below. -/
theorem inv {r : EReal → ℝ} (hr : IsConverging r) {m : ℝ} (hm : 0 < m) (h : ∀ t : ℝ, m ≤ r t) :
    IsConverging fun a => (r a)⁻¹ where
  isBddSmooth := isBddSmooth_inv hm h fun j => by
    simpa only [sq, ContinuousLinearMap.mul_apply'] using
      (hr.isBddSmooth j).bilinear (hr.isBddSmooth j) (ContinuousLinearMap.mul ℝ ℝ)
  tendsto_atBot := hr.tendsto_atBot.inv₀ (hm.trans_le (ge_of_tendsto' hr.tendsto_atBot h)).ne'
  tendsto_atTop := hr.tendsto_atTop.inv₀ (hm.trans_le (ge_of_tendsto' hr.tendsto_atTop h)).ne'

end IsConverging

universe v

variable {S : Type v} [NormedAddCommGroup S] [InnerProductSpace ℝ S] {T : End ℝ S}

/-- The vectors `p a` for `a` in `[-∞, ∞]` depend smoothly on `a` in every order. -/
def IsConvergingFamily (hT : SolvableOperator T) (p : EReal → S) : Prop :=
  ∀ n, IsConverging fun a => hT.embed n (p a)

variable {hT : SolvableOperator T}

namespace IsConvergingFamily

variable {p p' : EReal → S} (hp : IsConvergingFamily hT p) (hp' : IsConvergingFamily hT p')

include hp

/-- A converging family is a converging path on the line. -/
theorem isConvergingPath : IsConvergingPath hT (p ⊥) (p ⊤) fun t : ℝ => p t :=
  ⟨fun n => (hp n).isBddSmooth, fun n => (hp n).tendsto_atBot, fun n => (hp n).tendsto_atTop⟩

/-- Images under operators of finite order. -/
theorem map {Q : End ℝ S} (hQ : ∀ n, ∃ m, hT.IsScaleBounded m n Q) :
    IsConvergingFamily hT fun a => Q (p a) := fun n => by
  obtain ⟨m, hm⟩ := hQ n
  simpa only [SolvableOperator.scaleMap_embed] using (hp m).map (SolvableOperator.scaleMap hm)

/-- Multiples by functions. -/
theorem smul {s : EReal → ℝ} (hs : IsConverging s) : IsConvergingFamily hT fun a => s a • p a :=
  fun n => by
    simpa only [map_smul, ContinuousLinearMap.lsmul_apply] using
      hs.bilinear (hp n) (ContinuousLinearMap.lsmul ℝ ℝ)

include hp' in
/-- Sums. -/
theorem add : IsConvergingFamily hT fun a => p a + p' a := fun n => by
  simpa only [map_add] using (hp n).add (hp' n)

include hp' in
/-- Products. -/
theorem bilinear {B : S →ₗ[ℝ] S →ₗ[ℝ] S} (hB : ∀ n, 2 ≤ n → hT.IsScaleBounded₂ n n n B) :
    IsConvergingFamily hT fun a => B (p a) (p' a) := fun n => by
  have h1 := (hp (n + 2)).bilinear (hp' (n + 2))
    (SolvableOperator.scaleMap₂ (hB (n + 2) (by omega)))
  simpa only [SolvableOperator.scaleMap₂_embed, SolvableOperator.scaleMap_embed, LinearMap.id_apply]
    using h1.map (SolvableOperator.scaleMap (hT.isScaleBounded_id (show n ≤ n + 2 by omega)))

include hp' in
/-- Inner products. -/
theorem inner : IsConverging fun a => ⟪p a, p' a⟫ := by
  convert (hp 0).bilinear (hp' 0) (innerSL ℝ) using 2 with a
  rw [innerSL_apply_apply, hT.embed_zero, hT.embed_zero, Completion.inner_coe]

end IsConvergingFamily

/-- A converging path with its limits is a converging family. -/
theorem IsConvergingPath.exists_family {p : ℝ → S} {p₀ p₁ : S} (h : IsConvergingPath hT p₀ p₁ p) :
    ∃ x : EReal → S, IsConvergingFamily hT x ∧ ∀ t : ℝ, x t = p t := by
  let x : EReal → S := fun a => EReal.rec (motive := fun _ => S) p₀ p p₁ a
  have hx : IsConvergingFamily hT x := fun n =>
    ⟨h.isBddFieldPath n, h.tendsto_atBot n, h.tendsto_atTop n⟩
  exact ⟨x, hx, fun _ => rfl⟩

/-- The operators on `[-∞, ∞]` that are converging terms. -/
def convergingTerms (hT : SolvableOperator T) : Subalgebra ℝ (EReal → End ℝ S) where
  carrier := {K | ∃ K' : EReal → End ℝ S, IsConvergingTerm hT (K ⊥) (K ⊤) (K' ⊥) (K' ⊤)
    (fun t : ℝ => K t) fun t : ℝ => K' t}
  mul_mem' := by
    rintro K N ⟨K', h⟩ ⟨N', h'⟩
    exact ⟨N' * K', h.mul h'⟩
  add_mem' := by
    rintro K N ⟨K', h⟩ ⟨N', h'⟩
    exact ⟨K' + N', h.add h'⟩
  algebraMap_mem' r := by
    have h := fun n => InstantonKnot.isScaleBounded_smul (hT.isScaleBounded_id (le_refl n)) r
    exact ⟨fun _ => r • LinearMap.id, .const h h fun v w =>
      (real_inner_smul_left v w r).trans (real_inner_smul_right v w r).symm⟩

variable {p p' : EReal → S} {K : EReal → End ℝ S}

/-- Constant terms. -/
theorem const_mem_convergingTerms {Q : End ℝ S} (hQ : Q ∈ adjointableTerms hT) :
    (fun _ => Q) ∈ convergingTerms hT := by
  obtain ⟨Q', h, h'⟩ := hQ
  exact ⟨fun _ => Q', .const (fun n => (h n).1) (fun n => (h n).2) h'⟩

/-- Multiples of terms by functions. -/
theorem smul_mem_convergingTerms {s : EReal → ℝ} (hs : IsConverging s)
    (hK : K ∈ convergingTerms hT) : (fun a => s a • K a) ∈ convergingTerms hT := by
  obtain ⟨K', h⟩ := hK
  exact ⟨fun a => s a • K' a, h.smul hs.isBddSmooth hs.tendsto_atBot hs.tendsto_atTop⟩

/-- Terms of rank one. -/
theorem smulRight_mem_convergingTerms (hp : IsConvergingFamily hT p)
    (hp' : IsConvergingFamily hT p') :
    (fun a => (innerₛₗ ℝ (p a)).smulRight (p' a)) ∈ convergingTerms hT :=
  ⟨fun a => (innerₛₗ ℝ (p' a)).smulRight (p a), .rankOne hp.isConvergingPath hp'.isConvergingPath⟩

/-- Terms that depend smoothly on a vector. -/
theorem comp_mem_convergingTerms {M : S → End ℝ S} (hM : IsSmoothTerm hT M)
    (hp : IsConvergingFamily hT p) : (fun a => M (p a)) ∈ convergingTerms hT :=
  ⟨fun a => M (p a), .of_isSmoothTerm hM hp.isConvergingPath⟩

/-- Terms with converging extensions in all orders from the second, and their formal adjoints. -/
theorem mem_convergingTerms_of_lifts {K' : EReal → End ℝ S}
    (h : ∀ a v w, ⟪K a v, w⟫ = ⟪v, K' a w⟫)
    (hK : ∀ n, 2 ≤ n → ∃ L : EReal → Completion S →L[ℝ] Completion S, IsConverging L ∧
      ∀ a v, L a (hT.embed n v) = hT.embed n (K a v))
    (hK' : ∀ n, 2 ≤ n → ∃ L : EReal → Completion S →L[ℝ] Completion S, IsConverging L ∧
      ∀ a v, L a (hT.embed n v) = hT.embed n (K' a v)) : K ∈ convergingTerms hT := by
  have key {K : EReal → End ℝ S} (hK : ∀ n, 2 ≤ n →
      ∃ L : EReal → Completion S →L[ℝ] Completion S, IsConverging L ∧
        ∀ a v, L a (hT.embed n v) = hT.embed n (K a v)) :
      HasConvergingLifts hT (K ⊥) (K ⊤) fun t : ℝ => K t := fun n hn => by
    obtain ⟨L, hL, hv⟩ := hK n hn
    exact ⟨fun t : ℝ => L t, L ⊥, L ⊤, hL.isBddSmooth, hL.tendsto_atBot, hL.tendsto_atTop,
      fun v => ⟨fun t => hv t v, hv ⊥ v, hv ⊤ v⟩⟩
  exact ⟨K', fun t => h t, key hK, key hK'⟩

/-- Converging terms keep paths with bounded derivatives. -/
theorem isBddSmooth_apply (hK : K ∈ convergingTerms hT) {j : ℕ} {w : ℝ → S}
    (hw : ∀ n, IsBddSmooth j fun t => hT.embed n (w t)) (n : ℕ) :
    IsBddSmooth j fun t => hT.embed n (K t (w t)) := by
  obtain ⟨_, -, hl, -⟩ := hK
  obtain ⟨L, _, _, hL, -, -, hv⟩ := hl (n + 2) (by omega)
  have h1 := ((hL j).clmApply (hw (n + 2))).map
    (SolvableOperator.scaleMap (hT.isScaleBounded_id (show n ≤ n + 2 by omega)))
  simpa only [(hv _).1, SolvableOperator.scaleMap_embed, LinearMap.id_apply] using h1

/-- **Converging terms keep converging families.** -/
theorem IsConvergingFamily.apply (hK : K ∈ convergingTerms hT) (hp : IsConvergingFamily hT p) :
    IsConvergingFamily hT fun a => K a (p a) := fun n => by
  obtain ⟨_, -, hl, -⟩ := id hK
  obtain ⟨L, L₀, L₁, hL, h₀, h₁, hv⟩ := hl (n + 2) (by omega)
  have h {v : S} : SolvableOperator.scaleMap (hT.isScaleBounded_id (show n ≤ n + 2 by omega))
      (hT.embed (n + 2) v) = hT.embed n v := SolvableOperator.scaleMap_embed _ _
  have hs := (SolvableOperator.scaleMap
    (hT.isScaleBounded_id (show n ≤ n + 2 by omega))).continuous.comp
      (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := Completion S) (F := Completion S)).continuous
  refine ⟨fun j => isBddSmooth_apply hK (fun n => (hp n).isBddSmooth j) n, ?_, ?_⟩
  · have h1 := (hs.tendsto _).comp (h₀.prodMk_nhds (hp (n + 2)).tendsto_atBot)
    simpa only [Function.comp_def, (hv _).1, (hv _).2.1, h] using h1
  · have h1 := (hs.tendsto _).comp (h₁.prodMk_nhds (hp (n + 2)).tendsto_atTop)
    simpa only [Function.comp_def, (hv _).1, (hv _).2.2, h] using h1

end FurtherProofs.MonopoleKnot
