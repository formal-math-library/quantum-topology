/-
A 3-manifold with a rotation is the product of a closed surface and the circle.
-/
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.DualCollar
import Canon.Lemmas.FurtherProofs.InstantonKnot.Values.Products

/-!
# Splitting a rotation

The surface of a closed 3-manifold with a free rotation, which meets each orbit once, is a closed
smooth surface, and the rotation of its points is a diffeomorphism of the product with the circle.

## Main results

* `InstantonKnot.Marked.IsRotation.exists_diffeomorph`: the diffeomorphism.
* `InstantonKnot.preserves_of_apply_eq`: diffeomorphisms of products that come from the surfaces.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- **A manifold with a rotation is a product**, by the rotation of the points of its surface. -/
theorem Marked.IsRotation.exists_diffeomorph {A : Marked} {act : Circle → A.Y → A.Y}
    (h : A.IsRotation act) (hc : IsConnected {y | A.surface y = 1}) :
    ∃ (S : Type) (_ : TopologicalSpace S) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) S)
      (_ : IsManifold (𝓡 2) ∞ S) (_ : T2Space S) (_ : CompactSpace S) (_ : ConnectedSpace S)
      (o : Manifold.Orientation (𝓡 2) S) (F : (S × Circle) ≃ₘ^∞⟮(𝓡 2).prod (𝓡 1), 𝓡 3⟯ A.Y),
      Nonempty (S ≃ₜ {y | A.surface y = 1}) ∧ (∀ p, A.surface (F p) = p.2) ∧
        (∀ b p, act b (F p) = F (p.1, b * p.2)) ∧
          (o.prod Manifold.lineOrientation).Preserves A.orientation fun p : S × ℝ =>
            F (p.1, Circle.exp p.2) := by
  obtain ⟨S, _, _, _, _, _, _, -, u, hu, hue, hud, -⟩ := exists_dualCollar A.orientation
    A.contMDiff_surface A.norm_surface A.regular_surface hc
  have hact : ContMDiff ((𝓡 1).prod (𝓡 3)) (𝓡 3) ∞ fun p : Circle × A.Y => act p.1 p.2 := by
    simpa [univ_prod_univ, contMDiffOn_univ] using h.contMDiffOn
  have hone (y) : act 1 y = y := h.one y trivial
  have hmul (b c y) : act (b * c) y = act b (act c y) := h.mul b c y trivial
  have hu1 (s : S) : A.surface (u (s, 0)) = 1 := (hud.eq_one_iff _).2 ⟨s, rfl⟩
  let θ : A.Y → Circle := fun y => ⟨A.surface y, by simp [Submonoid.unitSphere, A.norm_surface]⟩
  have := finrank_real_complex_fact'
  have hθ : ContMDiff (𝓡 3) (𝓡 1) ∞ θ := A.contMDiff_surface.codRestrict_sphere _
  have hθa (c y) : θ (act c y) = c * θ y := Circle.ext (h.surface_act c y)
  let q : A.Y → A.Y := fun y => act (θ y)⁻¹ y
  have hq : ContMDiff (𝓡 3) (𝓡 3) ∞ q :=
    hact.comp ((contMDiff_inv (𝓡 1) ∞).comp hθ |>.prodMk contMDiff_id)
  have hq1 (y) : q y = act (θ y)⁻¹ y := rfl
  have hs (y) : ∃ s, u (s, 0) = q y := (hud.eq_one_iff _).1 <| by
    rw [h.surface_act]
    exact congrArg ((↑) : Circle → ℂ) (inv_mul_cancel (θ y))
  choose π hπ using hs
  have hπs : ContMDiff (𝓡 3) (𝓡 2) ∞ π := fun y => by
    have h1 := (hu (π y, 0)).localInverse_contMDiffAt
    have h2 := (hu (π y, 0)).localInverse_eventuallyEq_right
    rw [hπ y] at h1 h2
    refine (contMDiffAt_fst.comp y (h1.comp y (hq y) :)).congr_of_eventuallyEq ?_
    filter_upwards [hq.continuous.continuousAt.eventually h2] with z hz
    exact congrArg Prod.fst (hue.injective ((hπ z).trans hz.symm))
  let F : (S × Circle) ≃ₘ^∞⟮(𝓡 2).prod (𝓡 1), 𝓡 3⟯ A.Y :=
    { toFun := fun p => act p.2 (u (p.1, 0))
      invFun := fun y => (π y, θ y)
      left_inv := fun ⟨s, c⟩ => by
        have h1 : θ (act c (u (s, 0))) = c := by
          rw [hθa, show θ (u (s, 0)) = 1 from Circle.ext (hu1 s), mul_one]
        have h2 : (π (act c (u (s, 0))), (0 : ℝ)) = (s, 0) := hue.injective <| by
          rw [hπ, hq1, h1, ← hmul, inv_mul_cancel, hone]
        exact Prod.ext (Prod.ext_iff.1 h2).1 h1
      right_inv := fun y => by
        simp only [hπ, hq1, ← hmul, mul_inv_cancel, hone]
      contMDiff_toFun := hact.comp (contMDiff_snd.prodMk
        (hu.contMDiff.comp (contMDiff_fst.prodMk contMDiff_const)))
      contMDiff_invFun := hπs.prodMk hθ }
  have hF : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ fun p : S × ℝ =>
      F (p.1, Circle.exp p.2) := fun p =>
    (((Diffeomorph.refl (𝓡 2) S ∞).isLocalDiffeomorph p.1).prodMap
      (Manifold.isLocalDiffeomorph_circleExp p.2)).comp (𝓡 3) A.Y (F.isLocalDiffeomorph _)
  obtain ⟨o, ho⟩ := exists_orientation_of_collar A.orientation hF
  have hF1 (s) : F (s, 1) = u (s, 0) := hone _
  refine ⟨S, _, _, ‹_›, ‹_›, ‹_›, ‹_›, o, F,
    ⟨{ toFun := fun s => ⟨u (s, 0), hu1 s⟩
       invFun := fun y => π y
       left_inv := fun s => ?_
       right_inv := fun y => Subtype.ext ?_
       continuous_toFun := by fun_prop
       continuous_invFun := hπs.continuous.comp continuous_subtype_val }⟩,
    fun p => ?_, fun b p => (hmul _ _ _).symm, ho⟩
  · exact (congrArg π (hF1 s).symm).trans (congrArg Prod.fst (F.left_inv (s, 1)))
  · have h1 : θ y = 1 := Circle.ext y.2
    exact (hF1 _).symm.trans (h1 ▸ F.right_inv y)
  · rw [← mul_one (p.2 : ℂ), ← hu1 p.1]
    exact h.surface_act _ _

variable {S S' Y Y' : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [TopologicalSpace S'] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S']
  [IsManifold (𝓡 2) ∞ S'] [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [TopologicalSpace Y'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y']
  [IsManifold (𝓡 3) ∞ Y'] {o : Manifold.Orientation (𝓡 2) S} {o' : Manifold.Orientation (𝓡 2) S'}
  {oY : Manifold.Orientation (𝓡 3) Y} {oY' : Manifold.Orientation (𝓡 3) Y'}

/-- A diffeomorphism of products with the circle that comes from one of the surfaces preserves
orientations if that one does. -/
theorem preserves_of_apply_eq {F : (S × Circle) ≃ₘ^∞⟮(𝓡 2).prod (𝓡 1), 𝓡 3⟯ Y}
    {F' : (S' × Circle) ≃ₘ^∞⟮(𝓡 2).prod (𝓡 1), 𝓡 3⟯ Y'} {φ : S ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S'}
    (hF : (o.prod Manifold.lineOrientation).Preserves oY fun p : S × ℝ => F (p.1, Circle.exp p.2))
    (hF' : (o'.prod Manifold.lineOrientation).Preserves oY'
      fun p : S' × ℝ => F' (p.1, Circle.exp p.2))
    (hφ : o.Preserves o' φ) {f : Y ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ Y'} (hf : ∀ p, f (F p) = F' (φ p.1, p.2)) :
    oY.Preserves oY' f := fun y => by
  have hj {S Y : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
      [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
      (F : (S × Circle) ≃ₘ^∞⟮(𝓡 2).prod (𝓡 1), 𝓡 3⟯ Y) :
      MDifferentiable ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) fun p : S × ℝ => F (p.1, Circle.exp p.2) :=
    (F.contMDiff.comp (contMDiff_fst.prodMk (contMDiff_circleExp.comp
      contMDiff_snd))).mdifferentiable (by simp)
  obtain ⟨t, ht⟩ := Circle.exp_surjective (F.symm y).2
  have h1 := Manifold.Orientation.PreservesAt.comp (f := Prod.map φ id) (x := ((F.symm y).1, t))
    (hF' _) ((hφ.prodMap Manifold.lineOrientation.preservesAt_id (φ.mdifferentiable (by simp))
      mdifferentiable_id) _) (hj F' _) ((φ.mdifferentiable (by simp)).prodMap mdifferentiable_id _)
  have h2 := Manifold.Orientation.PreservesAt.of_comp_right (ψ := f) (hF ((F.symm y).1, t))
    (h1.congr_of_eventuallyEq (.of_forall fun p => (hf (p.1, Circle.exp p.2)).symm))
      (f.mdifferentiable (by simp) _) (hj F _)
  simpa [ht] using h2

end FurtherProofs.InstantonKnot
