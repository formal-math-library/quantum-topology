/-
Necks about tubes in four-manifolds.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Join.Proofs.Crosswise
import Canon.Lemmas.FurtherProofs.InstantonKnot.Join.Proofs.Slice
import Canon.Lemmas.FurtherProofs.InstantonKnot.Join.Tubes

/-!
# Necks about tubes

The boundary of a tube about a surface in an oriented four-manifold is the product of the surface
and the circle.  The neck about the tube is smooth and keeps orientations.  A collar of a surface in
a three-manifold gives a tube in the cylinder.

## Main results

* `FurtherProofs.InstantonKnot.Join.isLocalDiffeomorphAt_polar`: maps in polar coordinates.
* `FurtherProofs.InstantonKnot.Join.isLocalDiffeomorphAt_tubeNeck`: the neck.
* `FurtherProofs.InstantonKnot.Join.isOpenEmbedding_collar`: tubes from collars.
-/

open scoped Manifold ContDiff
open Set Topology Manifold Real

noncomputable section

namespace FurtherProofs.InstantonKnot.Join

/-- The tube that a collar gives is embedded. -/
theorem isOpenEmbedding_collar {S Y : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [TopologicalSpace Y] {u : S × ℝ → Y}
    (hu : IsOpenEmbedding u) : IsOpenEmbedding (collarTube u) :=
  (IsOpenEmbedding.id.prodMap hu).comp (planeProd (𝓡 2) S).toHomeomorph.isOpenEmbedding

variable {S M Z : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [TopologicalSpace M]
  [ChartedSpace (ModelProd ℝ (EuclideanSpace ℝ (Fin 3))) M]
  [IsManifold (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ M] [TopologicalSpace Z]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z] [IsManifold (𝓡 3) ∞ Z]
  {o : Manifold.Orientation (𝓡 2) S} {oM : Manifold.Orientation (𝓘(ℝ, ℝ).prod (𝓡 3)) M}
  {oZ : Manifold.Orientation (𝓡 3) Z} {Φ : S × ℂ → M} {q : S × ℝ → Z}

/-- The product of an oriented surface and the plane is oriented so that the imaginary part of the
second coordinate is the time. -/
theorem exists_orientation_prod_plane (o : Manifold.Orientation (𝓡 2) S) :
    ∃ o' : Manifold.Orientation ((𝓡 2).prod 𝓘(ℝ, ℂ)) (S × ℂ),
      (Manifold3.realLine.prod (o.prod Manifold3.realLine)).Preserves o'
        (planeProd (𝓡 2) S).symm := by
  let P := planeProd (𝓡 2) S
  obtain ⟨o', ho', -⟩ := (Manifold3.realLine.prod
    (o.prod Manifold3.realLine)).existsUnique_preserves_of_isLocalDiffeomorph (n := ∞) (by simp)
      P.symm.isLocalDiffeomorph P.symm.surjective fun x y hxy => ⟨id, P.symm.injective hxy,
        .of_forall fun _ => rfl, mdifferentiableAt_id, Manifold.Orientation.preservesAt_id _ _⟩
  exact ⟨o', ho'⟩

/-- The tube that a collar gives keeps orientations. -/
theorem preserves_collar {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
    [IsManifold (𝓡 3) ∞ Y] {oY : Manifold.Orientation (𝓡 3) Y}
    {o' : Manifold.Orientation ((𝓡 2).prod 𝓘(ℝ, ℂ)) (S × ℂ)}
    (ho' : (Manifold3.realLine.prod (o.prod Manifold3.realLine)).Preserves o'
      (planeProd (𝓡 2) S).symm)
    {c : S × ℝ → Y} (hc : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ c)
    (hco : (o.prod Manifold3.realLine).Preserves oY c) :
    o'.Preserves (Manifold3.realLine.prod oY) fun p : S × ℂ => (p.2.im, c (p.1, p.2.re)) :=
  fun x => by
    let P := planeProd (𝓡 2) S
    have h1 : (Manifold3.realLine.prod (o.prod Manifold3.realLine)).PreservesAt
        (Manifold3.realLine.prod oY)
          ((fun p : S × ℂ => (p.2.im, c (p.1, p.2.re))) ∘ P.symm) (P x) :=
      (Manifold.Orientation.preservesAt_id _ _).prodMap (hco _) mdifferentiableAt_id
        ((hc _).mdifferentiableAt (by simp))
    have h2 := Manifold.Orientation.PreservesAt.of_comp_right (ho' (P x)) h1
      ((isLocalDiffeomorph_collar hc _).mdifferentiableAt (by simp))
        (P.symm.mdifferentiable (by simp) _)
    rwa [P.symm_apply_apply] at h2

/-- A map of a tube in polar coordinates is smooth and keeps orientations where the map does. -/
theorem isLocalDiffeomorphAt_polar {o' : Manifold.Orientation ((𝓡 2).prod 𝓘(ℝ, ℂ)) (S × ℂ)}
    (ho' : (Manifold3.realLine.prod (o.prod Manifold3.realLine)).Preserves o'
      (planeProd (𝓡 2) S).symm)
    (hq : Manifold3.IsMappingTorusMap o (Diffeomorph.refl (𝓡 2) S ∞) oZ q) {e : Z ≃ₜ S × Circle}
    (he : ∀ s t, e (q (s, t)) = (s, Circle.exp (-(2 * π * t)))) {N : ℝ × Z → M}
    (hN : ∀ p, N p = Φ ((e p.2).1, (exp (2 * π * p.1) : ℝ) * (e p.2).2)) {p : ℝ × Z}
    (hΦ : IsLocalDiffeomorphAt ((𝓡 2).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ Φ
      ((e p.2).1, (exp (2 * π * p.1) : ℝ) * (e p.2).2))
    (hΦo : o'.PreservesAt oM Φ ((e p.2).1, (exp (2 * π * p.1) : ℝ) * (e p.2).2)) :
    IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ N p ∧
      (Manifold3.realLine.prod oZ).PreservesAt oM N p := by
  obtain ⟨τ, y⟩ := p
  obtain ⟨⟨s, t⟩, rfl⟩ := hq.surjective y
  let g : ℂ → ℂ := fun w => Complex.exp (-(2 * π * Complex.I) * w)
  let P := planeProd (𝓡 2) S
  have hg (w : ℂ) : AnalyticAt ℂ g w := by fun_prop
  have hg' (w : ℂ) : deriv g w ≠ 0 := by
    have h : HasDerivAt g (g w * (-(2 * π * Complex.I) * 1)) w :=
      ((hasDerivAt_id w).const_mul _).cexp
    rw [h.deriv]
    exact mul_ne_zero (Complex.exp_ne_zero _) (by simp [pi_ne_zero])
  have h0 (x : ℝ × S × ℝ) : ((e (q x.2)).1, ((exp (2 * π * x.1) : ℝ) * (e (q x.2)).2 : ℂ)) =
      (Prod.map id g ∘ P.symm) x := by
    have h2 : (exp (2 * π * x.1) : ℝ) * (Circle.exp (-(2 * π * x.2.2)) : ℂ) =
        g ⟨x.2.2, x.1⟩ := by
      rw [Circle.coe_exp, Complex.ofReal_exp, ← Complex.exp_add]
      refine congrArg Complex.exp (Complex.ext ?_ ?_) <;> simp
    rw [he x.2.1 x.2.2, h2]
    rfl
  have h1 : N ∘ Prod.map id q = Φ ∘ Prod.map id g ∘ P.symm := funext fun x =>
    (hN _).trans (congrArg Φ (h0 x))
  dsimp only at hΦ hΦo
  rw [h0 (τ, s, t)] at hΦ hΦo
  have h2 := preservesAt_prodMap_of_analyticAt o' (hg (P.symm (τ, s, t)).2) (hg' _)
  have h3 (p : S × ℂ) : IsLocalDiffeomorphAt ((𝓡 2).prod 𝓘(ℝ, ℂ)) ((𝓡 2).prod 𝓘(ℝ, ℂ)) ∞
      (Prod.map id g : S × ℂ → S × ℂ) p :=
    ((Diffeomorph.refl (𝓡 2) S ∞).isLocalDiffeomorph p.1).prodMap
      (Manifold.isLocalDiffeomorphAt_of_analyticAt (hg _) (hg' _))
  have h4 : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod ((𝓡 2).prod 𝓘(ℝ))) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
      (Prod.map id q) (τ, s, t) :=
    ((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph τ).prodMap (hq.isLocalDiffeomorph (s, t))
  have h5 : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod ((𝓡 2).prod 𝓘(ℝ))) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
      (Φ ∘ Prod.map id g ∘ P.symm) (τ, s, t) :=
    ((P.symm.isLocalDiffeomorph _).comp _ _ (h3 _)).comp _ _ hΦ
  have h6 := Manifold.isLocalDiffeomorphAt_of_comp_right h4 (h1 ▸ h5)
  have h7 : o'.PreservesAt oM (Φ ∘ Prod.map id g) (P.symm (τ, s, t)) :=
    Manifold.Orientation.PreservesAt.comp hΦo h2 (hΦ.contMDiffAt.mdifferentiableAt (by simp))
      ((h3 _).contMDiffAt.mdifferentiableAt (by simp))
  have h8 := h7.comp (ho' (τ, s, t))
    (((h3 _).comp _ _ hΦ).contMDiffAt.mdifferentiableAt (by simp))
      (P.symm.mdifferentiable (by simp) _)
  exact ⟨h6, Manifold.Orientation.PreservesAt.of_comp_right (j := Prod.map id q) (w := (τ, s, t))
    ((Manifold.Orientation.preservesAt_id _ _).prodMap (hq.preserves _) mdifferentiableAt_id
      (hq.mdifferentiableAt _)) (h1 ▸ h8) (h6.contMDiffAt.mdifferentiableAt (by simp))
        (h4.contMDiffAt.mdifferentiableAt (by simp))⟩

/-- **The neck about a tube** is smooth and keeps orientations if the tube does, in which the
imaginary part of the second coordinate is the time. -/
theorem isLocalDiffeomorphAt_tubeNeck [Nonempty S]
    (hΦ : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ Φ)
    (hΦe : IsOpenEmbedding Φ) (hΦo : (Manifold3.realLine.prod (o.prod Manifold3.realLine)).Preserves
      oM (Φ ∘ (planeProd (𝓡 2) S).symm))
    (hq : Manifold3.IsMappingTorusMap o (Diffeomorph.refl (𝓡 2) S ∞) oZ q) {e : Z ≃ₜ S × Circle}
    (he : ∀ s t, e (q (s, t)) = (s, Circle.exp (-(2 * π * t)))) (p : ℝ × Z) :
    IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ (tubeNeck hΦe e) p ∧
      (Manifold3.realLine.prod oZ).PreservesAt oM (tubeNeck hΦe e) p := by
  obtain ⟨o', ho'⟩ := exists_orientation_prod_plane o
  let P := planeProd (𝓡 2) S
  have hP (x : S × ℂ) : o'.PreservesAt oM Φ x := by
    have h2 := Manifold.Orientation.PreservesAt.of_comp_right (ho' (P x)) (hΦo (P x))
      ((hΦ _).contMDiffAt.mdifferentiableAt (by simp)) (P.symm.mdifferentiable (by simp) _)
    rwa [P.symm_apply_apply] at h2
  exact isLocalDiffeomorphAt_polar ho' hq he (tubeNeck_apply hΦe e) (hΦ _) (hP _)

end FurtherProofs.InstantonKnot.Join
