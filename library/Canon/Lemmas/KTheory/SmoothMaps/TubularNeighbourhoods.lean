/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.SmoothMaps.NearestPoint
import Canon.Lemmas.KTheory.SmoothMaps.TangentBundle
import Canon.Lemmas.KTheory.SmoothMaps.Tubes

/-!
# Tubular neighbourhoods of embedded manifolds

## Main results

* `KTheory.SmoothMaps.exists_tubularProjection`: the tubular neighbourhood of an equivariant
  embedding.
-/

noncomputable section

open Bundle Function Module Set Topology Manifold
open scoped ContDiff RealInnerProductSpace

namespace KTheory.SmoothMaps

open EquivariantVectorBundle

variable {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  (I' : ModelWithCorners ℝ E' H') {m : ℕ} {G X F : Type*} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [ChartedSpace H' G] [IsManifold I' 1 G] [TopologicalSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) X] [IsManifold (𝓡 m) ∞ X] [MulAction G X]
  [ContinuousSMul G X] [ContMDiffSMul I' (𝓡 m) 1 G X] [NormedAddCommGroup F]
  [InnerProductSpace ℝ F] [MulAction G F] {j : X → F}

include I' in
/-- Elements of the group map normal vectors to normal vectors. -/
theorem IsNormal.smul (hF : ∀ g : G, ∃ L : F →ₗᵢ[ℝ] F, ∀ w, L w = g • w)
    (hj : ContMDiff (𝓡 m) 𝓘(ℝ, F) 1 j) (hg : ∀ (g : G) (x), j (g • x) = g • j x) {x : X} {v : F}
    (h : IsNormal m j x v) (g : G) : IsNormal m j (g • x) (g • v) := fun ξ => by
  let u : (tangent I' (𝓡 m) G X).Total := g⁻¹ • ⟨g • x, ξ⟩
  have h1 : mvfderiv (𝓡 m) j (g • u).1 (g • u).2 = g • mvfderiv (𝓡 m) j u.1 u.2 :=
    (derivative I' (𝓡 m) hj hF hg).2 g u
  have hx : u.1 = x := inv_smul_smul g x
  have h2 : IsNormal m j u.1 v := hx ▸ h
  rw [smul_inv_smul g (⟨g • x, ξ⟩ : (tangent I' (𝓡 m) G X).Total)] at h1
  obtain ⟨L, hL⟩ := hF g
  rw [← hL] at h1 ⊢
  exact (congrArg (⟪·, L v⟫) h1).trans ((L.inner_map_map _ v).trans (h2 u.2))

variable [CompactSpace X]

/-- **The tubular neighbourhood** of an equivariant embedding of a compact manifold in a space with
an isometric action. -/
theorem exists_tubularProjection [Nonempty X] (hF : ∀ g : G, ∃ L : F →ₗᵢ[ℝ] F, ∀ w, L w = g • w)
    (hj : ContMDiff (𝓡 m) 𝓘(ℝ, F) 2 j)
    (hg : ∀ (g : G) (x), j (g • x) = g • j x) (hi : Injective j)
    (hd : ∀ x, Injective (mvfderiv (𝓡 m) j x)) :
    Nonempty ((tangent I' (𝓡 m) G X).TubularProjection F) := by
  obtain ⟨ε, hε, p, h1, h2, h3, h4⟩ := exists_nearestPoint hj hi hd
  have hj1 := hj.of_le (m := 1) (by norm_num)
  have hsub (g : G) (v w : F) : g • (v - w) = g • v - g • w := by
    obtain ⟨L, hL⟩ := hF g
    simp only [← hL, map_sub]
  have hiso (g : G) (w : F) : ‖g • w‖ = ‖w‖ := by
    obtain ⟨L, hL⟩ := hF g
    rw [← hL, L.norm_map]
  have hp (x : X) : p (j x) = x := by
    have h := h2 x 0 (by simpa using hε) fun ξ => inner_zero_right _
    rwa [add_zero] at h
  have hpg (g : G) {w : F} (hw : ‖w - j (p w)‖ < ε) : p (g • w) = g • p w := by
    have h := h2 (g • p w) (g • (w - j (p w))) ((hiso g _).trans_lt hw)
      ((h1 w).smul I' hF hj1 hg g)
    rwa [hsub, hg, add_sub_cancel] at h
  exact ⟨{ map := ⟨⟨j, hj.continuous⟩, hg⟩
           domain := {w | ‖w - j (p w)‖ < ε}
           isOpen_domain := h4
           smul_mem_domain := fun g w hw => by
            change ‖g • w - j (p (g • w))‖ < ε
            rw [hpg g hw, hg, ← hsub, hiso]
            exact hw
           mem_domain := fun x => by
            change ‖j x - j (p (j x))‖ < ε
            rwa [hp, sub_self, norm_zero]
           proj := p
           continuousOn_proj := h3
           proj_smul := fun g w hw => hpg g hw
           proj_map := hp
           deriv := derivative I' (𝓡 m) hj1 hF hg
           deriv_zeroAt := fun x => map_zero (mvfderiv (𝓡 m) j x)
           eq_of_deriv_add_eq := fun {w w'} _ _ e {v v'} hv hv' he => by
            obtain ⟨x, ξ⟩ := v
            obtain ⟨y, η⟩ := v'
            obtain rfl : x = p w := hv
            obtain rfl : y = p w := hv'
            obtain ⟨h5, h6⟩ := (h1 w).eq_of_add_eq (w := w' - j (p w)) (e ▸ h1 w') (hd _)
              (ξ := ξ) (η := η) (by
                rw [← add_sub_assoc, ← add_sub_assoc]
                exact congrArg (· - _) he)
            exact ⟨congrArg _ h5, sub_left_inj.1 h6⟩ }⟩

end KTheory.SmoothMaps
