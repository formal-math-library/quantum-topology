/-
Crosswise gluings of marked 3-manifolds, as excision needs them.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Direction
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Duals
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Proofs.CrossGluingCurve
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.ReglueCurve
import Canon.Lemmas.Surface.DiscType

/-!
# Crosswise gluings and excision

Two marked 3-manifolds are cut along a surface each and glued crosswise.  If the curves cross the
surfaces once, along the same straight line, then excision applies.

## Main results

* `InstantonKnot.IsCrossGluing.exists_excision`
-/

open scoped Manifold ContDiff
open Set Topology Function
open InstantonFloer.Admissible
open FurtherProofs.PropertyP (IsCircleMap)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [CompactSpace S] {g : ℕ} {r : S}

/-- A closed curve is odd on the middle of a collar that it crosses once, along a straight line. -/
theorem IsDual.isOddSurface {Y : Type} [TopologicalSpace Y] [T2Space Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] {u : S × ℝ → Y}
    {θ η : Y → ℂ} {w : Set Y} (hd : IsDual θ u) (hS : Surface.IsOfType S g 0 0) (hu : Injective u)
    (hs : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ u) (hθ : IsCircleMap θ)
    (hreg : ∀ y, θ y = 1 → Manifold.angularForm (𝓡 3) θ y ≠ 0)
    (hw : IsTransverseCurve (𝓡 3) η w) (hr : u ⁻¹' w = {r} ×ˢ univ) : IsOddSurface w θ g := by
  have hj : Continuous fun p => u (p, 0) := hs.contMDiff.continuous.comp (.prodMk_left 0)
  have hj' : Injective fun p => u (p, 0) := fun p q h => congrArg Prod.fst (hu h)
  have hw1 : ∀ y ∈ w, θ y = 1 → u (r, 0) = y := fun y hy h1 => by
    obtain ⟨p, rfl⟩ := (hd.eq_one_iff y).1 h1
    obtain rfl : p = r := (hr.subset hy).1
    rfl
  have hrw : ∀ t, u (r, t) ∈ w := fun t => hr.superset (show (r, t) ∈ _ from ⟨rfl, ⟨⟩⟩)
  refine ⟨hθ, fun y hy h0 => hreg y hy ?_, ?_, ?_, ?_⟩
  · ext v
    refine (congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ => (2 * Real.pi)⁻¹ *
      (starRingEnd ℂ (θ y) * L (v 0)).im) h0).trans ?_
    change (2 * Real.pi)⁻¹ * (starRingEnd ℂ (θ y) * 0).im = 0
    simp
  · exact Surface.IsOfType.of_homeomorph hS <|
      (hj.isClosedEmbedding hj').isEmbedding.toHomeomorph.trans <|
        .setCongr (ext fun y => (hd.eq_one_iff y).symm)
  · obtain ⟨n, c, hc, hcd, hcw, h⟩ := hw
    have hl : IsLocalCurve w := IsCircles.isLocalCurve ⟨hc, hcd, hcw, fun k t => (h k t).1⟩
    have hcw' (k : Fin n) (t : ℝ) : c k (Circle.exp t) ∈ w := hcw ▸ mem_iUnion.2 ⟨k, _, rfl⟩
    have h1 : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 3) (fun t => u (r, t)) 0 _ :=
      ((hs (r, 0)).mdifferentiableAt (by simp)).hasMFDerivAt.comp (0 : ℝ)
        ((hasMFDerivAt_const r (0 : ℝ)).prodMk (hasMFDerivAt_id (0 : ℝ)))
    have h2 : Manifold.angularForm (𝓡 3) θ (u (r, 0))
        (fun _ => mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun t => u (r, t)) 0 (1 : ℝ)) ≠ 0 := by
      rw [h1.mfderiv]
      exact angularForm_collar_ne_zero (x := (0, 1)) rfl (hs (r, 0))
        (hθ.contMDiff.mdifferentiable (by simp) _) (fun p => (hd.eq_one_iff _).2 ⟨p, rfl⟩)
        (hreg _ ((hd.eq_one_iff _).2 ⟨r, rfl⟩)) one_ne_zero
    refine ⟨n, c, hc, hcd, hcw, fun k t => ⟨(h k t).1, fun h3 => ?_⟩⟩
    exact hl.angularForm_ne_zero (γ := fun s => c k (Circle.exp s)) (γ' := fun t => u (r, t))
      (((c k).contMDiff.comp contMDiff_circleExp).mdifferentiable (by simp) t)
      h1.mdifferentiableAt (.of_forall (hcw' k)) (.of_forall hrw) (hw1 _ (hcw' k t) h3) (h k t).1 h2
  · rw [show w ∩ {y | θ y = 1} = {u (r, 0)} from ?_]
    · simp
    · ext y
      refine ⟨fun hy => (hw1 y hy.1 hy.2).symm, ?_⟩
      rintro rfl
      exact ⟨hrw 0, (hd.eq_one_iff _).2 ⟨r, rfl⟩⟩

/-- **A crosswise gluing is one as excision needs it** if the curves cross the surfaces once, along
the same straight line. -/
theorem IsCrossGluing.exists_excision (hS : Surface.IsOfType S g 0 0) [IsManifold (𝓡 2) ∞ S]
    {A P B : Marked} {u₁ : S × ℝ → A.Y} {u₂ : S × ℝ → P.Y} {v₁ v₂ : S × ℝ → B.Y}
    {Ψ : A.Y ⊕ P.Y ≃ B.Y}
    (X : IsCrossGluing A.orientation P.orientation B.orientation u₁ u₂ v₁ v₂ Ψ)
    (hA : u₁ ⁻¹' A.curve = {r} ×ˢ univ) (hP : u₂ ⁻¹' P.curve = {r} ×ˢ univ)
    (hB : B.curve = Ψ '' (Sum.inl '' A.curve ∪ Sum.inr '' P.curve)) :
    ∃ E : Excision A P B, E.genus = g ∧ ∀ {θ₁ : A.Y → ℂ} {θ₂ : P.Y → ℂ} {θ : B.Y → ℂ},
      θ = Sum.elim θ₁ θ₂ ∘ Ψ.symm → E.Fits θ₁ θ₂ θ := by
  obtain ⟨i₁, i₂, i₃⟩ := X.injective
  have hl : ∀ y, Ψ (.inl y) ∈ B.curve ↔ y ∈ A.curve := fun y => by
    rw [hB, Ψ.injective.mem_set_image]
    simp
  have hr : ∀ y, Ψ (.inr y) ∈ B.curve ↔ y ∈ P.curve := fun y => by
    rw [hB, Ψ.injective.mem_set_image]
    simp
  have hv : v₁ ⁻¹' B.curve = {r} ×ˢ univ := by
    ext ⟨p, t⟩
    rcases le_or_gt t 0 with ht | ht
    · rw [← hA, mem_preimage, mem_preimage, ← hl]
      exact iff_of_eq (congrArg (· ∈ B.curve) (X.isReglued.apply_of_nonpos (.inl p) t ht).symm)
    · rw [← hP, mem_preimage, mem_preimage, ← hr]
      exact iff_of_eq (congrArg (· ∈ B.curve) (X.isReglued.apply_of_pos (.inr p) t ht).symm)
  obtain ⟨θ₁, d₁, c₁, k₁, -⟩ := exists_isDual
    (X.isLocalDiffeomorph_left.isLocalHomeomorph.isOpenEmbedding_of_injective i₁)
    X.isLocalDiffeomorph_left one_pos
  obtain ⟨θ₂, d₂, c₂, k₂, -⟩ := exists_isDual
    (X.isLocalDiffeomorph_right.isLocalHomeomorph.isOpenEmbedding_of_injective i₂)
    X.isLocalDiffeomorph_right one_pos
  obtain ⟨θ, d, c, k, -⟩ := exists_isDual
    (X.isLocalDiffeomorph_fst.isLocalHomeomorph.isOpenEmbedding_of_injective
      (i₃.comp Sum.inl_injective)) X.isLocalDiffeomorph_fst one_pos
  have h₁ := d₁.isOddSurface hS i₁ X.isLocalDiffeomorph_left c₁ k₁ A.isTransverseCurve hA
  have h₂ := d₂.isOddSurface hS i₂ X.isLocalDiffeomorph_right c₂ k₂ P.isTransverseCurve hP
  -- the directions of the crossings
  obtain ⟨ε, hε⟩ := exists_hasDirection c₁.contMDiff h₁.isTransverseCurve
  have hr' : ∀ y ∈ P.curve, θ₂ y = 1 → y = u₂ (r, 0) := fun y hy h1 => by
    obtain ⟨p, rfl⟩ := (d₂.eq_one_iff y).1 h1
    obtain rfl : p = r := (hP.subset hy).1
    rfl
  let ε' : P.Y → ℝ := extend (fun p => u₂ (p, 0)) (fun p => ε (u₁ (p, 0))) 0
  have hε' : ∀ p, ε' (u₂ (p, 0)) = ε (u₁ (p, 0)) := fun p =>
    (i₂.comp (Prod.mk_left_injective 0)).extend_apply (fun p => ε (u₁ (p, 0))) 0 p
  have hdir : HasDirection P.curve θ₂ ε' := by
    refine hasDirection_of_forall_eq c₂.contMDiff h₂.isTransverseCurve
      (fun c hc hcw x y hx hy => hc.injective ?_) fun y hy hy1 => ?_
    · rw [hr' _ (hcw ⟨x, rfl⟩) hx, hr' _ (hcw ⟨y, rfl⟩) hy]
    · rw [hr' y hy hy1, hε']
      exact hε.ne_zero (hA.superset (show (r, 0) ∈ _ from ⟨rfl, ⟨⟩⟩))
        ((d₁.eq_one_iff _).2 ⟨r, rfl⟩)
  exact ⟨{
    S := S
    genus := g
    left := u₁
    right := u₂
    fst := v₁
    snd := v₂
    glue := Ψ
    isCrossGluing := X
    dualLeft := θ₁
    dualRight := θ₂
    dual := θ
    isDual_left := d₁
    isDual_right := d₂
    isDual := d
    isOddSurface_left := h₁
    isOddSurface_right := h₂
    isOddSurface := d.isOddSurface hS (i₃.comp Sum.inl_injective) X.isLocalDiffeomorph_fst c k
      B.isTransverseCurve hv
    exists_preimage_eq_prod := ⟨{r}, hA, hP⟩
    exists_hasDirection := ⟨ε, ε', hε, hdir, fun p => (hε' p).symm⟩
    curve_eq := hB }, rfl, fun h => h ▸ ⟨fun y _ => by simp, fun y _ => by simp⟩⟩

end FurtherProofs.InstantonKnot
