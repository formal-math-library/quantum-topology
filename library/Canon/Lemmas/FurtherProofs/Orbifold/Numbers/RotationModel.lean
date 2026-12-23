/-
Closed orbifolds with a given rotation as a move.
-/
import Canon.Lemmas.Knot.SeifertSphere
import Canon.Lemmas.Manifold.Orientation.Sphere
import Canon.Lemmas.FurtherProofs.InstantonKnot.Euler.Wedge
import Canon.Lemmas.FurtherProofs.Orbifold.Atlas.RegularLift
import Canon.Lemmas.FurtherProofs.Orbifold.Double
import Canon.Lemmas.FurtherProofs.Orbifold.Hopf.InvariantMetric
import Canon.Lemmas.FurtherProofs.Orbifold.Quotient.Sphere
import Canon.Lemmas.FurtherProofs.Orbifold.Quotient.Trivial

/-!
# Closed orbifolds with a given rotation

A rotation of order two of Euclidean three-space gives an involution of the three-sphere, which is
its suspension.  The quotient is a closed orbifold.  An automorphism of order two of the quaternions
gives a bundle of quaternion algebras over it.

## Main result

* `FurtherProofs.Orbifold.exists_rotationModel`
-/

open scoped ContDiff Quaternion
open Metric Module Manifold Set

namespace FurtherProofs.Orbifold

open OrbifoldSpace

/-- **The suspension of a rotation** of order two, as an isometry of the three-sphere. -/
private theorem exists_suspension {a : EuclideanSpace ℝ (Fin 3) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)}
    (ha : ∀ v, a (a v) = v) (hdet : a.toLinearMap.det = 1) :
    ∃ A : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4), A * A = 1 ∧
      0 < LinearMap.det (A.toLinearEquiv :
        EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) ∧
      ∀ v, sphereEquiv A (Knot.stereoInv v) = Knot.stereoInv (a v) := by
  let e : (EuclideanSpace ℝ (Fin 3) × ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 4) :=
    { toFun p := !₂[p.1 0, p.1 1, p.1 2, p.2]
      invFun y := (!₂[y 0, y 1, y 2], y 3)
      map_add' p q := by ext i; fin_cases i <;> rfl
      map_smul' c p := by ext i; fin_cases i <;> rfl
      left_inv p := Prod.ext (by ext i; fin_cases i <;> rfl) rfl
      right_inv y := by ext i; fin_cases i <;> rfl }
  have he (p : EuclideanSpace ℝ (Fin 3) × ℝ) : ‖e p‖ ^ 2 = ‖p.1‖ ^ 2 + p.2 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_three]
    simp [e]
  obtain ⟨f, hf, hdet⟩ : ∃ f : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4),
      (∀ p, f (e p) = e (a p.1, p.2)) ∧ LinearMap.det f = 1 := by
    refine ⟨(e : (EuclideanSpace ℝ (Fin 3) × ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) ∘ₗ
      (a.toLinearMap.prodMap LinearMap.id) ∘ₗ
        (e.symm : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] (EuclideanSpace ℝ (Fin 3) × ℝ)), fun p => ?_, ?_⟩
    · show e (a (e.symm (e p)).1, (e.symm (e p)).2) = _
      rw [e.symm_apply_apply]
    · rw [LinearMap.det_conj, LinearMap.det_prodMap, hdet, LinearMap.det_id, one_mul]
  have hff : Function.Involutive f := fun y => by
    obtain ⟨p, rfl⟩ := e.surjective y
    rw [hf, hf, ha]
  refine ⟨⟨LinearEquiv.ofInvolutive f hff, fun y => ?_⟩, LinearIsometryEquiv.ext fun y => hff y,
    one_pos.trans_eq hdet.symm, fun v => Subtype.ext ?_⟩
  · obtain ⟨p, rfl⟩ := e.surjective y
    show ‖f (e p)‖ = ‖e p‖
    rw [hf, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), he, he, a.norm_map]
  · have h1 (v : EuclideanSpace ℝ (Fin 3)) : (Knot.stereoInv v : EuclideanSpace ℝ (Fin 4)) =
        e ((2 / (‖v‖ ^ 2 + 1)) • v, (‖v‖ ^ 2 - 1) / (‖v‖ ^ 2 + 1)) := by
      rw [Knot.stereoInv_apply]
      ext i
      fin_cases i <;> simp [e] <;> ring
    show f (Knot.stereoInv v) = _
    rw [h1, hf, h1, map_smul, a.norm_map]

/-- **The quotient of the three-sphere by an involution**, with a bundle over it. -/
private theorem exists_sphereQuotient {A : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4)}
    (hA : A * A = 1) (hd : 0 < LinearMap.det (A.toLinearEquiv :
      EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)))
    {B : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (hB : B * B = 1) (hBm : ∀ p q, B (p * q) = B p * B q)
    (hAB : A = 1 → B = 1) :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : CompactSpace Y) (_ : T2Space Y)
      (_ : OrbifoldSpace (𝓡 3) Y) (_ : IsInvolutive (𝓡 3) Y) (T : MetricFrame (𝓡 3) Y 3)
      (F : QuaternionBundle T)
      (ψ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ Cover (𝓡 3) Y)
      (R : Cover (𝓡 3) Y → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]), IsSharp (𝓡 3) Y ∧
        (∀ u v, proj (ψ u) = proj (ψ v) ↔ v = u ∨ v = sphereEquiv A u) ∧
        (∀ z p q, R z (p * q) = R z p * R z q) ∧
        (∀ z s, F.cover.IsSmoothAt s z ↔
          ContMDiffAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun z => R z (s z)) z) ∧
        ∀ u, sphereEquiv A u ≠ u → ∀ q, R (ψ (sphereEquiv A u)) q = B (R (ψ u) q) := by
  classical
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  set G := Subgroup.zpowers A
  have hG (g : G) : g = 1 ∨ g.1 = A := by
    obtain ⟨_, k, rfl⟩ := g
    have h1 : A ^ (2 : ℤ) = 1 := (zpow_two A).trans hA
    obtain ⟨m, rfl | rfl⟩ := Int.even_or_odd' k
    · exact .inl (Subtype.ext (by simp [zpow_mul, h1]))
    · exact .inr (by simp [zpow_add, zpow_mul, h1])
  have : Finite G := finite_zpowers.2
    (isOfFinOrder_iff_pow_eq_one.2 ⟨2, two_pos, (pow_two _).trans hA⟩)
  let _ := sphereAction G
  have h := isFiniteQuotient_sphere (n := 3) G
  have := h.continuousConstSMul
  have hcard : Nat.card G ≤ 2 := (Nat.card_zpowers A).trans_le
    (orderOf_le_of_pow_eq_one two_pos ((pow_two A).trans hA))
  have hGG (g : G) : g * g = 1 := by
    obtain rfl | hg := hG g
    · exact one_mul 1
    · exact Subtype.ext ((congrArg₂ (· * ·) hg hg).trans hA)
  -- the action on the fibres
  let U (g : G) : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] := if g = 1 then 1 else B
  have hU1 : U 1 = 1 := if_pos rfl
  have hUA {g : G} (hg : g.1 = A) : U g = B := by
    by_cases h1 : g = 1
    · rw [h1, hU1, hAB (by rw [← hg, h1]; rfl)]
    · exact if_neg h1
  have hU (g k : G) (v : ℍ[ℝ]) : U (g * k) v = U g (U k v) := by
    obtain rfl | hg := hG g
    · rw [one_mul, hU1]
      rfl
    obtain rfl | hk := hG k
    · rw [mul_one, hU1]
      rfl
    · rw [hUA hg, hUA hk, show g * k = 1 from Subtype.ext ((congrArg₂ (· * ·) hg hk).trans hA), hU1,
        ← hB]
      rfl
  have hUm (g : G) (p q : ℍ[ℝ]) : U g (p * q) = U g p * U g q := by
    obtain rfl | hg := hG g
    · rw [hU1]
      rfl
    · rw [hUA hg, hBm]
  obtain ⟨T, -, hT⟩ := exists_forall_isIsometry h (sphereOrientation 3) (fun g =>
    (preserves_sphereEquiv_iff 3 g.1).2 (by
      obtain rfl | hg := hG g
      · exact one_pos.trans_eq LinearMap.det_id.symm
      · rwa [hg])) finrank_euclideanSpace_fin three_pos
  let _ := h.orbifoldSpace
  refine ⟨_, inferInstance, inferInstance, inferInstance, h.orbifoldSpace,
    h.isInvolutive (by omega) hGG fun y => (Subgroup.card_le_card_group _).trans hcard,
    IsFiniteQuotient.metricFrame hT,
    IsFiniteQuotient.quaternionBundle (F := InstantonKnot.QuaternionBundle.trivial T)
      (IsFiniteQuotient.isAction_trivial hT hU) fun g _ => hUm g,
    Diffeomorph.refl (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∞, fun z => U (h.base z),
    h.isSharp, fun u v => ?_, fun z => hUm _, fun z s => ?_, fun u hu q => ?_⟩
  · refine (h.eq_iff (y := u) (z := v)).trans ⟨fun ⟨g, hg⟩ => ?_, ?_⟩
    · obtain rfl | hg' := hG g
      · exact .inl (hg.symm.trans (one_smul G u))
      · exact .inr (hg.symm.trans (congrArg (sphereEquiv · u) hg'))
    · rintro (rfl | rfl)
      · exact ⟨1, one_smul G v⟩
      · exact ⟨⟨A, Subgroup.mem_zpowers A⟩, rfl⟩
  · exact IsFiniteQuotient.IsAction.isSmoothAt_coverBundle
      (hU := IsFiniteQuotient.isAction_trivial hT hU)
  · have h1 (g : G) (hg : g • u = u) : g = 1 :=
      (hG g).resolve_right fun h1 => hu (h1 ▸ hg)
    have h2 : U (h.base ((⟨A, Subgroup.mem_zpowers A⟩ : G) • u)) q = B (U (h.base u) q) := by
      rw [h.base_smul (.inl h1), hU, hUA rfl]
    exact h2

/-- **A closed orbifold with a given rotation** of order two as a move, and a bundle on which the
rotation acts in a given way. -/
theorem exists_rotationModel {a : EuclideanSpace ℝ (Fin 3) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)}
    (ha : ∀ v, a (a v) = v) (hdet : a.toLinearMap.det = 1) {B : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    (hB : ∀ q, B (B q) = q) (hBm : ∀ p q, B (p * q) = B p * B q)
    (haB : (∀ v, a v = v) → ∀ q, B q = q) :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : CompactSpace Y) (_ : T2Space Y)
      (_ : OrbifoldSpace (𝓡 3) Y) (_ : IsInvolutive (𝓡 3) Y) (T : MetricFrame (𝓡 3) Y 3)
      (F : QuaternionBundle T)
      (g : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (Cover (𝓡 3) Y))
      (R : Cover (𝓡 3) Y → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]), IsSharp (𝓡 3) Y ∧ g.source = univ ∧
        ContMDiff (𝓡 3) (𝓡 3) ∞ g ∧ ContMDiffOn (𝓡 3) (𝓡 3) ∞ g.symm g.target ∧
        (∀ v z, proj (g v) = proj z ↔ z = g v ∨ z = g (a v)) ∧
        (∀ z p q, R z (p * q) = R z p * R z q) ∧
        (∀ z s, F.cover.IsSmoothAt s z ↔
          ContMDiffAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun z => R z (s z)) z) ∧
        ∀ v, a v ≠ v → ∀ q, R (g (a v)) q = B (R (g v) q) := by
  obtain ⟨A, hA, hd, hAa⟩ := exists_suspension ha hdet
  obtain ⟨Y, _, _, _, _, _, T, F, ψ, R, hY, hψ, hRm, hR, hRA⟩ := exists_sphereQuotient hA hd
    (B := B) (LinearIsometryEquiv.ext hB) hBm fun h1 => LinearIsometryEquiv.ext (haB fun v =>
      Knot.stereoInv_injective ((hAa v).symm.trans (Subtype.ext (by rw [h1]; rfl))))
  refine ⟨Y, _, ‹_›, ‹_›, _, ‹_›, T, F,
    Knot.stereoChart.symm.trans ψ.toHomeomorph.toOpenPartialHomeomorph, R, hY, ?_, ?_, ?_,
    fun v z => ?_, hRm, hR, fun v hv q => ?_⟩
  · ext; simp
  · exact ψ.contMDiff.comp Knot.contMDiff_stereoInv
  · exact (contMDiffOn_of_mem_maximalAtlas Knot.stereoChart_mem_maximalAtlas).comp
      ψ.symm.contMDiff.contMDiffOn fun z hz => hz.2
  · obtain ⟨z, rfl⟩ := ψ.surjective z
    refine (hψ _ z).trans ?_
    show z = Knot.stereoInv v ∨ z = sphereEquiv A (Knot.stereoInv v) ↔
      ψ z = ψ (Knot.stereoInv v) ∨ ψ z = ψ (Knot.stereoInv (a v))
    rw [hAa]
    exact (or_congr ψ.injective.eq_iff ψ.injective.eq_iff).symm
  · show R (ψ (Knot.stereoInv (a v))) q = _
    rw [← hAa]
    exact hRA _ (by rw [hAa]; exact fun h => hv (Knot.stereoInv_injective h)) q

end FurtherProofs.Orbifold
