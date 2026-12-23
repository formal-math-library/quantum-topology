/-
Placed diagrams follow moves with compact support.
-/
import Canon.Bridge.Proofs.Sutured.Moves.Isotopy
import Canon.Lemmas.FloerTheory.BorderedSides.Exact
import Canon.Lemmas.Manifold.LocalHomeomorph
import Canon.Lemmas.Sutured.DiagramPushforward

/-!
# Placed diagrams follow moves with compact support

A move of sides with compact support extends to an isotopy of the manifold which fixes the
boundary.  Its end carries a diagram placed at the first side to one placed at the second, with
the same surface and curves.

## Main results

* `FloerTheory.BorderedSides.IsPlaced.exists_of_isCompactlyMovable`: the carried placement.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function BorderedFloer Sutured.Moves Sutured.EndFlow

noncomputable section

namespace FloerTheory.BorderedSides

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {Y : Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace (EuclideanHalfSpace 3) Y]
  [IsManifold (𝓡∂ 3) ∞ Y] {o : Manifold.Orientation (𝓡∂ 3) Y}

omit [T2Space Y] in
/-- A diffeomorphism that keeps the orientation keeps coorientations. -/
theorem isCooriented_diffeomorph {f : H.Surface → Y} {S : Set Y} (h : H.IsCooriented o f S)
    (hf : ∀ x, MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡∂ 3) f x) (G : Y ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ Y)
    (ho : o.Preserves o G) : H.IsCooriented o (G ∘ f) (G '' S) := by
  intro x hx
  obtain ⟨γ, b, h0, hev, hd, h2, h10, h11, hor⟩ := h x hx
  obtain ⟨A, hA, hAo⟩ := ho (f x)
  have hG : ∀ y, MDifferentiableAt (𝓡∂ 3) (𝓡∂ 3) G y := fun y => G.mdifferentiable (by simp) y
  refine ⟨G ∘ γ, b.map A, congrArg G h0, hev.mono fun t ht => mem_image_of_mem G ht,
    (hG _).comp 0 hd, ?_, ?_, ?_, ?_⟩
  · show (A (b _) : EuclideanSpace ℝ (Fin 3)) = _
    rw [hA, mfderiv_comp 0 (hG _) hd, h0]
    exact congrArg (mfderiv (𝓡∂ 3) (𝓡∂ 3) G (f x)) h2
  · show (A (b _) : EuclideanSpace ℝ (Fin 3)) = _
    rw [hA, mfderiv_comp x (hG _) (hf x)]
    exact congrArg (mfderiv (𝓡∂ 3) (𝓡∂ 3) G (f x)) h10
  · show (A (b _) : EuclideanSpace ℝ (Fin 3)) = _
    rw [hA, mfderiv_comp x (hG _) (hf x)]
    exact congrArg (mfderiv (𝓡∂ 3) (𝓡∂ 3) G (f x)) h11
  · rw [Module.Basis.orientation_map, hor]
    refine Eq.trans ?_ hAo
    rw [show finCongr A.finrank_eq = Equiv.refl _ from Equiv.ext fun _ => rfl]
    exact (DFunLike.congr_fun (_root_.Orientation.reindex_refl ℝ
      (TangentSpace (𝓡∂ 3) (G (f x)))) _).symm

variable {φ : Z.Surface → Y} {P : Type} [TopologicalSpace P] [T2Space P]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) P] [IsManifold (𝓡 3) ∞ P] {ι : P → Y} {U V : Set P}
  {e : H.Surface → P}

/-- **Placed diagrams follow moves with compact support**, exact ones stay exact. -/
theorem IsPlaced.exists_of_isCompactlyMovable (hι : IsInteriorModel (n := 3) ι)
    (hφ : range φ ⊆ (𝓡∂ 3).boundary Y) (h : IsPlaced H o φ ι U e)
    (hUV : IsCompactlyMovable U V) :
    ∃ e', IsPlaced H o φ ι V e' ∧ (IsExact H ι U e → IsExact H ι V e') := by
  obtain ⟨G, hGs, hG0, hGb, himg⟩ := hUV.exists_isotopy hι
  have hfix : ∀ q ∈ (𝓡∂ 3).boundary Y, G 1 q = q := fun q hq => (hGb 1 q hq).self_of_nhds
  have ho : o.Preserves o (G 1) := Sutured.BalancedDiagram.preserves_of_isotopy G hGs hG0
  have hio := hι.isOpenEmbedding
  have hmem : ∀ y : Y, y ∈ range ι ↔ (G 1).toHomeomorph y ∈ range ι := fun y => by
    have hb : ∀ q : Y, q ∉ range ι ↔ q ∈ (𝓡∂ 3).boundary Y := fun q => by
      rw [hι.range_eq, ← (𝓡∂ 3).compl_interior, mem_compl_iff]
    rw [← not_iff_not, hb, hb]
    refine ⟨fun hy => by rwa [Diffeomorph.coe_toHomeomorph, hfix y hy], fun hy => ?_⟩
    rw [(G 1).toHomeomorph.injective (hfix _ hy)] at hy
    exact hy
  set r := hio.isEmbedding.toHomeomorph
  set g : P ≃ₜ P := r.trans (((G 1).toHomeomorph.subtype hmem).trans r.symm) with hgdef
  have hg : ∀ y, (G 1).toHomeomorph (ι y) = ι (g y) := fun y => by
    have h1 := congrArg Subtype.val (r.apply_symm_apply (((G 1).toHomeomorph.subtype hmem) (r y)))
    exact h1.symm
  have hcomp : ι ∘ g ∘ e = G 1 ∘ (ι ∘ e) := funext fun x => (hg (e x)).symm
  have hie : ContMDiff 𝓘(ℝ, ℂ) (𝓡∂ 3) ∞ (ι ∘ e) := hι.contMDiff.comp h.contMDiff
  have hge : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ (g ∘ e) := by
    refine fun x => ((hι.isLocalDiffeomorph (g (e x))).contMDiffAt_comp_iff_left
      (f := g ∘ e) (g.continuous.comp h.isEmbedding.continuous).continuousAt).1 ?_
    rw [show ι ∘ (g ∘ e) = G 1 ∘ (ι ∘ e) from hcomp]
    exact (G 1).contMDiff.comp hie x
  have himgU : g '' U = V := hio.injective.image_injective (by
    rw [image_image, ← himg, image_image]
    exact image_congr fun y _ => (hg y).symm)
  have key := h.map (G 1).toHomeomorph g hg (fun z => hfix _ (hφ (mem_range_self z))) hge
    (fun x v w hvw => ?_) ?_
  · exact ⟨g ∘ e, himgU ▸ key, fun hx => himgU ▸ hx.map (G 1).toHomeomorph g hg⟩
  · refine h.injective_mfderiv x (hι.injective_mfderiv (e x) ?_)
    refine ((G 1).mfderivToContinuousLinearEquiv (by simp) (ι (e x))).injective ?_
    have hd : mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) (ι ∘ g ∘ e) x v =
        mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) (ι ∘ g ∘ e) x w := by
      rw [mfderiv_comp x (hι.contMDiff.mdifferentiableAt (by simp))
        (hge.mdifferentiableAt (by simp))]
      exact congrArg (mfderiv (𝓡 3) (𝓡∂ 3) ι _) hvw
    rw [hcomp, mfderiv_comp x ((G 1).mdifferentiable (by simp) _)
      (hie.mdifferentiableAt (by simp)),
      mfderiv_comp x (hι.contMDiff.mdifferentiableAt (by simp))
        (h.contMDiff.mdifferentiableAt (by simp))] at hd
    exact hd
  · rw [hcomp, show (g '' U)ᶜ = g '' Uᶜ from (g.image_compl U).symm, image_image,
      show (fun y => ι (g y)) '' Uᶜ = (G 1) '' (ι '' Uᶜ) from ((image_image _ _ _).trans
        (image_congr fun y _ => hg y)).symm]
    exact isCooriented_diffeomorph h.oriented (fun x => hie.mdifferentiableAt (by simp)) (G 1) ho

end FloerTheory.BorderedSides

end
