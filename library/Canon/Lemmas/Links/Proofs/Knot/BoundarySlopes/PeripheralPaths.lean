import Canon.Lemmas.Links.Proofs.Knot.BoundarySlopes.BoundaryCircles

/-!
# Paths of a surface that are homotopic into the boundary of a manifold

Let a compact orientable surface be mapped to a space, injectively on fundamental groups.  Two
points on one boundary circle are joined only by paths that move into this circle if their images
move into a set whose loops commute.  Two points on different boundary circles are joined by no path
that carries powers of the circles to each other in the space, unless the surface is an annulus.

## Main results

* `exists_homotopic_map`
* `eq_annulus_of_path`
-/

open Set Function Topology Surface FundamentalGroup

noncomputable section

namespace Published.Links.BoundarySlope

variable {X M : Type*} [TopologicalSpace X] [TopologicalSpace M] {g n : ℕ}

/-- **Paths with both ends on one boundary circle.** -/
theorem exists_homotopic_map (hX : IsOfType X g n 0) {γ : C(Circle, X)} (hγ : Injective γ)
    (hb : ∀ z, ¬ IsPlanarAt (γ z)) {f : C(X, M)} (hf : Injective (FundamentalGroup.map f (γ 1)))
    {B : Set M} (hB : ∀ (x : M) (l l' : Path x x), (∀ t, l t ∈ B) → (∀ t, l' t ∈ B) →
      Commute (fromPath (.mk l)) (fromPath (.mk l'))) (hfB : ∀ z, f (γ z) ∈ B) {z : Circle}
    (α : Path (γ 1) (γ z)) (β : Path (f (γ 1)) (f (γ z))) (hβ : ∀ t, β t ∈ B)
    (h : (α.map f.continuous).Homotopic β) :
    ∃ η : Path 1 z, α.Homotopic (η.map γ.continuous) := by
  let δ : Path 1 z := PathConnectedSpace.somePath 1 z
  let ρ : FundamentalGroup X (γ 1) := fromPath (.mk (α.trans (δ.map γ.continuous).symm))
  have hcomm : Commute ρ (circleClass γ) := by
    refine Commute.of_map hf ?_
    have hρ : FundamentalGroup.map f (γ 1) ρ =
        fromPath (.mk (β.trans ((δ.map γ.continuous).map f.continuous).symm)) :=
      (congrArg Path.Homotopic.Quotient.mk (Path.map_trans _ _ f.continuous)).trans
        (Path.Homotopic.Quotient.eq.2 (h.hcomp (.refl _)))
    rw [hρ]
    refine hB _ _ _ (fun t => ?_) fun t => hfB _
    rw [Path.trans_apply]
    split_ifs
    · exact hβ _
    · exact hfB _
  obtain ⟨k, hk⟩ := mem_zpowers_of_commute hX hγ hb (representsLoop_circleClass γ) hcomm
  obtain ⟨θ, hθ⟩ : ∃ θ : Path (1 : Circle) 1,
      Path.Homotopic.Quotient.mk θ = toPath (circleClass (ContinuousMap.id Circle) ^ k) :=
    Path.Homotopic.Quotient.mk_surjective _
  have hρ : Path.Homotopic.Quotient.mk (θ.map γ.continuous) =
      .mk (α.trans (δ.map γ.continuous).symm) :=
    (congrArg (FundamentalGroup.map γ 1) hθ).trans ((map_zpow _ _ k).trans hk)
  refine ⟨θ.trans δ, Path.Homotopic.Quotient.eq.1 ?_⟩
  rw [Path.map_trans, Path.Homotopic.Quotient.mk_trans, hρ, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.trans_assoc,
    Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.trans_refl]

/-- **Paths between two boundary circles.** -/
theorem eq_annulus_of_path (hX : IsOfType X g n 0) {γ₀ γ₁ : C(Circle, X)} (h₀ : Injective γ₀)
    (h₁ : Injective γ₁) (hb₀ : ∀ z, ¬ IsPlanarAt (γ₀ z)) (hb₁ : ∀ z, ¬ IsPlanarAt (γ₁ z))
    (hr : range γ₀ ≠ range γ₁) {f : C(X, M)} (hf : Injective (FundamentalGroup.map f (γ₁ 1)))
    (α : Path (γ₀ 1) (γ₁ 1)) (β : Path (f (γ₀ 1)) (f (γ₁ 1)))
    (h : (α.map f.continuous).Homotopic β) {p q : ℤ} (hp : p ≠ 0)
    (he : fundamentalGroupMulEquivOfPath β (circleClass (f.comp γ₀)) ^ p =
      circleClass (f.comp γ₁) ^ q) : g = 0 ∧ n = 2 := by
  refine eq_annulus_of_zpow_eq hX h₀ h₁ hb₀ hb₁ hr
    ((representsLoop_mulEquivOfPath_iff α).2 (representsLoop_circleClass γ₀))
    (representsLoop_circleClass γ₁) hp (q := q) (hf ?_)
  rw [map_zpow, map_zpow, map_fundamentalGroupMulEquivOfPath,
    fundamentalGroupMulEquivOfPath_congr h]
  exact he

end Published.Links.BoundarySlope
