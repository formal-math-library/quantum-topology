/-
The side of a piece as a manifold with boundary, and two sheets as fibres of maps on it.
-/
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Bridge.Proofs.Sutured.Hierarchy.General.CrossSum
import Canon.Manifold3.ThurstonNorm.Proofs.PieceReduced

/-!
# Sheets as fibres

The side of a piece is a compact manifold with boundary.  On it a transverse pair of sheets is a
transverse pair of maps to the circle, and the sheets are copies of the fibres over one.

## Main results

* `FurtherTheorems.ZeroSurgery.exists_sideModel`
* `FurtherTheorems.ZeroSurgery.exists_fibres`
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff
open Canon Canon.Sutured Manifold3.DoubleSum

namespace FurtherTheorems.ZeroSurgery

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]

/-- **The side of a piece** is a compact oriented manifold with boundary. -/
theorem exists_sideModel [IsManifold (𝓡 3) ∞ N] [T2Space N] (P : Piece N)
    (o : Manifold.Orientation (𝓡 3) N) :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanHalfSpace 3) M)
      (_ : T2Space M) (_ : CompactSpace M) (_ : IsManifold (𝓡∂ 3) ∞ M) (s : M → N) (r : N → M),
      IsSideModel P.height s r ∧ Nonempty (Manifold.Orientation (𝓡∂ 3) M) := by
  classical
  have hP := P.isCompactSide
  obtain ⟨cs, hM, hval, hbd, hinv⟩ := hP.exists_sideManifold
  obtain ⟨x₀, hx₀⟩ := P.isConnected.nonempty
  let r : N → {x // 0 ≤ P.height x} := fun y => if hy : 0 ≤ P.height y then ⟨y, hy⟩ else ⟨x₀, hx₀⟩
  have hr : ∀ y : {x // 0 ≤ P.height x}, r y = y := fun y => dif_pos y.2
  refine ⟨{x // 0 ≤ P.height x}, inferInstance, cs, inferInstance,
    isCompact_iff_compactSpace.1 hP.isCompact, hM, Subtype.val, r,
    ⟨hP, hval, fun y => y.2, hinv r hr, hr, fun x hx => congrArg Subtype.val (hr ⟨x, hx⟩), ?_⟩,
    (Chartwise.nonempty_orientation_side o.toOther hval hinv).map Manifold.Orientation.ofOther⟩
  exact fun y => (Set.ext_iff.1 hbd y).symm.trans (Set.ext_iff.1 manifoldBoundary_eq_boundary y)

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] {P : Piece N} {φ ψ : N → ℂ} {s : M → N} {r : N → M}

/-- At a point of the first sheet its map moves along a vector tangent to the edge along which the
second one stands still if the point is on both sheets. -/
private theorem exists_vector (hp : P.IsTransversePair φ ψ) {x : N} (hx : x ∈ P.sheet φ) :
    ∃ v : TangentSpace (𝓡 3) x, (P.height x = 0 → mvfderiv (𝓡 3) P.height x v = 0) ∧
      0 < mvfderiv (𝓡 3) (fun z => (φ z).im) x v ∧
      (ψ x = 1 → mvfderiv (𝓡 3) (fun z => (ψ z).im) x v = 0) := by
  have hd : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have h1 := (hp.isSheet_left.contMDiff_im x).mdifferentiableAt hd
  have h2 := (hp.isSheet_right.contMDiff_im x).mdifferentiableAt hd
  have h3 := (P.isCompactSide.contMDiff x).mdifferentiableAt hd
  by_cases h0 : P.height x = 0 <;> by_cases hψ : ψ x = 1
  · obtain ⟨v, hv1, hv2, hv3⟩ :=
      exists_triple_vector h1 h2 h3 (hp.transverse x ⟨⟨h0, hx.2⟩, h0, hψ⟩) 1 0 0
    exact ⟨v, fun _ => hv3, hv1 ▸ one_pos, fun _ => hv2⟩
  · obtain ⟨v, hv1, hv2⟩ := exists_pair_vector h3 h1 (hp.isSheet_left.transverse x h0 hx.2) 0 1
    exact ⟨v, fun _ => hv1, hv2 ▸ one_pos, fun h => absurd h hψ⟩
  · obtain ⟨v, hv1, hv2⟩ := exists_pair_vector h1 h2 (hp.regular x ⟨hx, hx.1, hψ⟩) 1 0
    exact ⟨v, fun h => absurd h h0, hv1 ▸ one_pos, fun _ => hv2⟩
  · obtain ⟨v, hv⟩ := exists_vector_ne_zero (hp.isSheet_left.regular x hx.1 hx.2)
    refine ⟨mvfderiv (𝓡 3) (fun z => (φ z).im) x v • v, fun h => absurd h h0, ?_,
      fun h => absurd h hψ⟩
    rw [map_smul, smul_eq_mul]
    exact mul_self_pos.2 hv

omit [IsManifold (𝓡∂ 3) ∞ M] in
/-- The speed at which a map on the side turns where it is one, from a map around the side. -/
theorem angularSpeed_eq_mvfderiv {h : N → ℝ} (hm : IsSideModel h s r) {χ : N → ℂ}
    {f : M → Circle} {y : M} (hχ : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ (fun z => (χ z).im) (s y))
    (hf : ∀ᶠ z in 𝓝 y, χ (s z) = f z) (hy : f y = 1) (V : EuclideanSpace ℝ (Fin 3)) :
    Circle.angularSpeed (𝓡∂ 3) f y V =
      mvfderiv (𝓡 3) (fun z => (χ z).im) (s y) (mfderiv (𝓡∂ 3) (𝓡 3) s y V) := by
  rw [Manifold3.angularSpeed_eq_mfderiv_im hy V,
    (show (fun z => (f z : ℂ).im) =ᶠ[𝓝 y] (fun x => (χ x).im) ∘ s from
      hf.mono fun z hz => by simp [hz]).mfderiv_eq]
  exact DFunLike.congr_fun (mfderiv_comp y (hχ.mdifferentiableAt (by simp))
    ((hm.contMDiff y).mdifferentiableAt (by simp))) V

/-- **Two sheets as fibres** of a transverse pair of maps to the circle. -/
theorem exists_fibres (hm : IsSideModel P.height s r) (hp : P.IsTransversePair φ ψ) :
    ∃ f g : C(M, Circle), (∀ y, φ (s y) = f y) ∧ (∀ y, ψ (s y) = g y) ∧
      Circle.IsTransversePair f g := by
  have hmap : ∀ {χ : N → ℂ}, P.IsSheet χ → ∃ f : C(M, Circle), ∀ y, χ (s y) = f y :=
    fun {χ} hχ => ⟨⟨fun y => ⟨χ (s y), mem_sphere_zero_iff_norm.2 (hχ.norm_eq_one _
      (hm.mem_side y))⟩, (hχ.contMDiff.continuous.comp hm.contMDiff.continuous).subtype_mk _⟩,
      fun y => rfl⟩
  obtain ⟨f, hf⟩ := hmap hp.isSheet_left
  obtain ⟨g, hg⟩ := hmap hp.isSheet_right
  have hspeed : ∀ {χ : N → ℂ} {f : C(M, Circle)}, P.IsSheet χ → (∀ y, χ (s y) = f y) →
      ∀ y, f y = 1 → ∀ V, Circle.angularSpeed (𝓡∂ 3) f y V =
        mvfderiv (𝓡 3) (fun z => (χ z).im) (s y) (mfderiv (𝓡∂ 3) (𝓡 3) s y V) :=
    fun {χ} {f} hχ hf y hy V =>
      angularSpeed_eq_mvfderiv hm (hχ.contMDiff_im _) (Filter.Eventually.of_forall hf) hy V
  have hpos : ∀ {φ ψ : N → ℂ} {f g : C(M, Circle)}, P.IsTransversePair φ ψ →
      (∀ y, φ (s y) = f y) → (∀ y, ψ (s y) = g y) → ∀ y, f y = 1 → ∃ X : EuclideanSpace ℝ (Fin 3),
        ((𝓡∂ 3).IsBoundaryPoint y → X 0 = 0) ∧ 0 < Circle.angularSpeed (𝓡∂ 3) f y X ∧
          (g y = 1 → Circle.angularSpeed (𝓡∂ 3) g y X = 0) := by
    intro φ ψ f g hp hf hg y hy
    obtain ⟨v, hv1, hv2, hv3⟩ := exists_vector hp (x := s y)
      ⟨hm.mem_side y, by rw [hf, hy, Circle.coe_one]⟩
    obtain ⟨X, rfl⟩ : ∃ X : EuclideanSpace ℝ (Fin 3), mfderiv (𝓡∂ 3) (𝓡 3) s y X = v :=
      (hm.bijective_mfderiv y).2 v
    refine ⟨X, fun hb => (hm.apply_zero_iff hb X).1 (hv1 ((hm.edge_iff y).2 hb)), ?_, fun h => ?_⟩
    · rwa [hspeed hp.isSheet_left hf y hy]
    · rw [hspeed hp.isSheet_right hg y h]
      exact hv3 (by rw [hg, h, Circle.coe_one])
  exact ⟨f, g, hf, hg, (funext hf : φ ∘ s = _) ▸ hp.isSheet_left.contMDiff.comp hm.contMDiff,
    (funext hg : ψ ∘ s = _) ▸ hp.isSheet_right.contMDiff.comp hm.contMDiff,
    hpos hp hf hg, hpos hp.symm hg hf⟩

end FurtherTheorems.ZeroSurgery

end
