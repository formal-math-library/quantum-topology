/-
Cone data and cocycles from the choices that define the index of a planar state.
-/
import Canon.Lemmas.GroupCohomology.CircleThree
import Canon.Lemmas.Links.QuantumLattice.AutOn
import Canon.Lemmas.Links.QuantumLattice.ProductState
import Canon.Lemmas.Quantum.Lattice.TwoDim.PlanarCone
import Canon.Lemmas.Quantum.Lattice.TwoDim.PreparedState
import Canon.Published.QuantumLattice.PlanarIndex

/-!
# Existence and uniqueness of the index of a planar state

The index of a state `ω = ω₀ ∘ α` of a planar quantum spin system with a symmetry is computed from
many choices. In every GNS representation of `ω` such choices give cone data
(`Quantum.Lattice.IsConeData`): automorphisms of the two halves of a cone and unitaries that
implement the symmetry of the upper half plane up to these automorphisms. The cocycle of the cone
data is the inverse of the one that defines the index. Since the cocycles of all cone data have one
class, the index does not depend on the choices.

## Main results

* `Published.QuantumLattice.IsQAutState.isConeFrame`: in a GNS representation of `ω`, automorphisms
  of the two halves of a cone that are implemented together are implemented one by one.
* `Published.QuantumLattice.IsPlanarIndex.exists_isConeData`: the cone data of an index.
* `Published.QuantumLattice.IsQAutState.exists_isPlanarIndex`: existence of the index.
* `Published.QuantumLattice.IsPlanarIndex.eq`: uniqueness of the index.
-/

open Quantum.Lattice TwistedConjugation
open scoped InnerProductSpace

universe u

namespace Published.QuantumLattice

/-! ### Regions -/

/-- The left half plane. -/
theorem halfPlane_zero_false : halfPlane 0 false = leftHalf := by
  ext p
  simp [halfPlane, leftHalf]

/-- The right half plane. -/
theorem halfPlane_zero_true : halfPlane 0 true = rightHalf := by
  ext p
  simp [halfPlane, rightHalf]

/-- The cone of an angle below `π / 2` is the cone of its slope. -/
theorem planarCone_eq_slopeCone {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2)) :
    planarCone θ = slopeCone (Real.tan θ) :=
  Set.ext fun _ => mem_planarCone_iff (by linarith [hθ.1, Real.pi_pos]) hθ.2

/-! ### Frames -/

section Frame

variable {A : Type u} [CStarAlgebra A] {d : (Fin 2 → ℤ) → ℕ}
  {ι : ∀ X : Finset (Fin 2 → ℤ), VolumeOp d X →⋆ₐ[ℂ] A} {hι : IsQuasiLocalAlgebra d ι}
  {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {π₀ : A →⋆ₐ[ℂ] (H →L[ℂ] H)} {Ω₀ : H} {ξ : ∀ x, EuclideanSpace ℂ (Fin (d x))} {ω₀ : A →ₗ[ℂ] ℂ}
  {θ : ℝ} {α αL αR Θ : A ≃⋆ₐ[ℂ] A}

/-- After a decomposed automorphism a product state is a frame for the two halves of the cone. -/
theorem IsHalfPlaneDecomposition.isConeFrame (h : IsHalfPlaneDecomposition hι θ α αL αR Θ)
    (hω : IsPureProductState hι ξ ω₀) (hπ : π₀.IsGNSTriple ω₀ Ω₀) :
    IsConeFrame hι (π₀.comp ((αL * αR * Θ : A ≃⋆ₐ[ℂ] A) : A →⋆ₐ[ℂ] A))
      (planarCone θ ∩ leftHalf) (planarCone θ ∩ rightHalf) := by
  have hL := isAutOn_iff_mem_supportedAut.1 (halfPlane_zero_false ▸ h.left)
  have hR := isAutOn_iff_mem_supportedAut.1 (halfPlane_zero_true ▸ h.right)
  have hΘ := isAutOn_iff_mem_supportedAut.1 h.outside
  have hcompl : leftHalf = rightHalfᶜ := by
    ext p
    simp [leftHalf, rightHalf]
  have hd : Disjoint leftHalf rightHalf := hcompl ▸ disjoint_compl_left
  have hn : ‖Ω₀‖ = 1 := by
    have h1 := hπ.inner_apply 1
    rw [map_one, hω.isState.apply_one, one_apply_eq_self, inner_self_eq_norm_sq_to_K] at h1
    have h2 : ((‖Ω₀‖ ^ 2 : ℝ) : ℂ) = 1 := (Complex.ofReal_pow _ _).trans h1
    rw [Complex.ofReal_eq_one] at h2
    nlinarith [norm_nonneg Ω₀]
  refine IsConeFrame.of_product_vector (Θ := Θ) (S := rightHalf)
    ((hω.isPureState.isIrreducibleRep hπ).comp_starAlgEquiv _) Set.inter_subset_right
    (hcompl ▸ Set.inter_subset_right)
    (fun g hg => hι.commute_of_supportedAut hΘ hg (disjoint_compl_left.mono_right
      Set.inter_subset_left))
    (fun f hf => hι.commute_of_supportedAut hΘ hf (disjoint_compl_left.mono_right
      Set.inter_subset_left)) hn fun a ha b hb => ?_
  have e : ∀ x, (π₀.comp ((αL * αR * Θ : A ≃⋆ₐ[ℂ] A) : A →⋆ₐ[ℂ] A)) (Θ.symm x) =
      π₀ ((αL * αR) x) := fun x => congrArg (fun y => π₀ ((αL * αR) y)) (Θ.apply_symm_apply x)
  have ea : (αL * αR) a ∈ hι.regionAlgebra rightHalf := by
    rw [StarAlgEquiv.mul_apply, hι.apply_eq_self_of_disjoint hL hd (hR.2 a ha).1]
    exact (hR.2 a ha).1
  have eb : (αL * αR) b ∈ hι.regionAlgebra rightHalfᶜ := by
    rw [StarAlgEquiv.mul_apply, hR.1 b hb, ← hcompl]
    exact (hL.2 b (hcompl ▸ hb)).1
  rw [e, e, e, map_mul (αL * αR), hπ.inner_apply, hπ.inner_apply, hπ.inner_apply]
  exact hω.apply_mul eb (by rwa [compl_compl])

end Frame

/-! ### Two forms of the obstruction -/

/-- The obstruction of the elements `(W (g * h))⁻¹ * (u g h)⁻¹ * W (g * h)` is the inverse of the
failure of the elements `u g h` to be a 2-cocycle twisted by `W`. -/
theorem isObstruction_conjBy_inv_iff {G 𝔾 Z : Type*} [Group G] [Group 𝔾] [CommGroup Z] {σ : Z →* 𝔾}
    (hσ : ∀ z, σ z ∈ Subgroup.center 𝔾) {R : Subgroup 𝔾} {W : G → 𝔾} {u : G → G → 𝔾}
    (hW : IsTwisting R W fun g h => conjBy (W (g * h)) (u g h)⁻¹) (hu : ∀ g h, u g h ∈ R)
    (hR : ∀ g, ∀ x ∈ R, W g * x * (W g)⁻¹ ∈ R) {c : G → G → G → Z} :
    IsObstruction σ W (fun g h => conjBy (W (g * h)) (u g h)⁻¹) c ↔
      ∀ g h k, u g h * u (g * h) k =
        σ (c g h k)⁻¹ * (W g * u h k * (W g)⁻¹ * u g (h * k)) := by
  refine forall₃_congr fun g h k => ?_
  have h1 : conjBy (W k) (conjBy (W (g * h)) (u g h)⁻¹) *
      conjBy (W (g * h * k)) (u (g * h) k)⁻¹ =
      conjBy (W (g * h * k)) (u g h * u (g * h) k)⁻¹ := by
    rw [hW.conjBy_comp (g * h) k _ (inv_mem (hu g h)), inv_mul_cancel_right, ← conjBy_mul,
      mul_inv_rev]
  have h2 : conjBy (W (h * k)) (u h k)⁻¹ * conjBy (W (g * (h * k))) (u g (h * k))⁻¹ =
      conjBy (W (g * (h * k))) (W g * u h k * (W g)⁻¹ * u g (h * k))⁻¹ := by
    have e : (u h k)⁻¹ = conjBy (W g) (W g * (u h k)⁻¹ * (W g)⁻¹) := by
      simp only [conjBy]; group
    rw [e, hW.conjBy_comp g (h * k) _ (hR g _ (inv_mem (hu h k))), inv_mul_cancel_right,
      ← conjBy_mul]
    congr 1
    group
  rw [h1, h2, mul_assoc g h k]
  have h3 : ∀ w x y : 𝔾, conjBy w x⁻¹ = σ (c g h k) * conjBy w y⁻¹ ↔ x = σ (c g h k)⁻¹ * y := by
    intro w x y
    have hz : σ (c g h k) * conjBy w y⁻¹ = conjBy w (σ (c g h k) * y⁻¹) := by
      rw [conjBy_mul, conjBy_of_mem_center (hσ _)]
    rw [hz]
    have hinj : conjBy w x⁻¹ = conjBy w (σ (c g h k) * y⁻¹) ↔ x⁻¹ = σ (c g h k) * y⁻¹ := by
      simp only [conjBy, mul_left_inj, mul_right_inj]
    rw [hinj, inv_eq_iff_eq_inv, mul_inv_rev, inv_inv, map_inv,
      Subgroup.mem_center_iff.1 (inv_mem (hσ (c g h k))) y]
  exact h3 _ _ _

/-! ### Automorphisms before and after the symmetry -/

section Turn

variable {V : Type*} [DecidableEq V] {d : V → ℕ} {A : Type u} [CStarAlgebra A]
  {ι : ∀ X : Finset V, VolumeOp d X →⋆ₐ[ℂ] A} {hι : IsQuasiLocalAlgebra d ι} {G : Type*} [Group G]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {π : A →⋆ₐ[ℂ] (H →L[ℂ] H)} {β : G →* (A ≃⋆ₐ[ℂ] A)} {L R : Set V} {ηL ηR : G → A ≃⋆ₐ[ℂ] A}
  {W : G → unitary (H →L[ℂ] H)} {u : G → G → unitary (H →L[ℂ] H)} {c : G → G → G → Circle}

/-- The family of automorphisms `ηt g` with `η g * β g = β g * (ηt g)⁻¹`. -/
def turn (β : G →* (A ≃⋆ₐ[ℂ] A)) (η : G → A ≃⋆ₐ[ℂ] A) (g : G) : A ≃⋆ₐ[ℂ] A :=
  (β g)⁻¹ * (η g)⁻¹ * β g

/-- Unitaries that implement `ηL g * ηR g * β g` make cone data with the turned families. -/
theorem isConeData_turn (hLR : Disjoint L R) (hL : ∀ g, ηL g ∈ hι.supportedAut L)
    (hR : ∀ g, ηR g ∈ hι.supportedAut R) (hβ : ∀ g, β g ∈ hι.regionPreserving)
    (hW : ∀ g, π.IsImplementer (ηL g * ηR g * β g) (W g)) :
    IsConeData hι π L R β (turn β ηL) (turn β ηR) W := by
  have hc : ∀ {S : Set V} {η : A ≃⋆ₐ[ℂ] A} (g), η ∈ hι.supportedAut S →
      (β g)⁻¹ * η⁻¹ * β g ∈ hι.supportedAut S := fun g hη => by
    simpa using hι.conj_mem_supportedAut (inv_mem (hβ g)) (inv_mem hη)
  refine ⟨fun g => hc g (hL g), fun g => hc g (hR g), hβ, fun g => ?_⟩
  have e : β g * (turn β ηL g * turn β ηR g)⁻¹ = ηL g * ηR g * β g := by
    rw [(hι.commute_of_supportedAut (hL g) (hR g) hLR).eq]
    simp only [turn]
    group
  rw [e]
  exact hW g

/-- The twist of the turned family is conjugate to the inverse of the defect of the family. -/
theorem coneTwist_turn (hLR : Disjoint L R) (hL : ∀ g, ηL g ∈ hι.supportedAut L)
    (hR : ∀ g, ηR g ∈ hι.supportedAut R) (hβ : ∀ g, β g ∈ hι.regionPreserving) (g h : G) :
    coneTwist β (turn β ηR) g h =
      (ηL (g * h) * ηR (g * h) * β (g * h))⁻¹ *
        (ηR g * β g * ηR h * (β g)⁻¹ * (ηR (g * h))⁻¹)⁻¹ *
          (ηL (g * h) * ηR (g * h) * β (g * h)) := by
  have hm : ηR g * β g * ηR h * (β g)⁻¹ * (ηR (g * h))⁻¹ ∈ hι.supportedAut R := by
    have := mul_mem (mul_mem (hR g) (hι.conj_mem_supportedAut (hβ g) (hR h))) (inv_mem (hR (g * h)))
    simpa only [mul_assoc] using this
  have hc := hι.commute_of_supportedAut (hL (g * h)) (inv_mem hm) hLR
  calc _ = (ηR (g * h) * β (g * h))⁻¹ * (ηR g * β g * ηR h * (β g)⁻¹ * (ηR (g * h))⁻¹)⁻¹ *
        (ηR (g * h) * β (g * h)) := by
        simp only [coneTwist, turn, map_mul]
        group
    _ = (ηR (g * h) * β (g * h))⁻¹ * ((ηL (g * h))⁻¹ * (ηL (g * h) *
          (ηR g * β g * ηR h * (β g)⁻¹ * (ηR (g * h))⁻¹)⁻¹)) * (ηR (g * h) * β (g * h)) := by
        rw [inv_mul_cancel_left]
    _ = _ := by
        rw [hc.eq]
        group

/-- The implementers of the defects give those of the twists. -/
theorem isImplementer_coneTwist_turn (hLR : Disjoint L R) (hL : ∀ g, ηL g ∈ hι.supportedAut L)
    (hR : ∀ g, ηR g ∈ hι.supportedAut R) (hβ : ∀ g, β g ∈ hι.regionPreserving)
    (hW : ∀ g, π.IsImplementer (ηL g * ηR g * β g) (W g))
    (hu : ∀ g h, π.IsImplementer (ηR g * β g * ηR h * (β g)⁻¹ * (ηR (g * h))⁻¹) (u g h)) (g h : G) :
    π.IsImplementer (coneTwist β (turn β ηR) g h) (conjBy (W (g * h)) (u g h)⁻¹) := by
  rw [coneTwist_turn hLR hL hR hβ]
  exact ((hW (g * h)).inv.mul (hu g h).inv).mul (hW (g * h))

/-- The defects are implemented. -/
theorem exists_isImplementer_defect (hF : IsConeFrame hι π L R)
    (hL : ∀ g, ηL g ∈ hι.supportedAut L) (hR : ∀ g, ηR g ∈ hι.supportedAut R)
    (hβ : ∀ g, β g ∈ hι.regionPreserving)
    (hW : ∀ g, π.IsImplementer (ηL g * ηR g * β g) (W g)) (g h : G) :
    ∃ x, π.IsImplementer (ηR g * β g * ηR h * (β g)⁻¹ * (ηR (g * h))⁻¹) x := by
  obtain ⟨y, hy⟩ :=
    (isConeData_turn hF.disjoint hL hR hβ hW).exists_implementer_twist hF g h
  rw [coneTwist_turn hF.disjoint hL hR hβ] at hy
  refine ⟨W (g * h) * y⁻¹ * (W (g * h))⁻¹, ?_⟩
  have := ((hW (g * h)).mul hy.inv).mul (hW (g * h)).inv
  convert this using 1
  group

/-- **The two forms of the cocycle.** The cocycle of the turned data is the inverse of the one of
the defects. -/
theorem isObstruction_turn_iff (hF : IsConeFrame hι π L R)
    (hL : ∀ g, ηL g ∈ hι.supportedAut L) (hR : ∀ g, ηR g ∈ hι.supportedAut R)
    (hβ : ∀ g, β g ∈ hι.regionPreserving)
    (hW : ∀ g, π.IsImplementer (ηL g * ηR g * β g) (W g))
    (hu : ∀ g h, π.IsImplementer (ηR g * β g * ηR h * (β g)⁻¹ * (ηR (g * h))⁻¹) (u g h)) :
    IsObstruction (Unitary.scalarHom H) W (fun g h => conjBy (W (g * h)) (u g h)⁻¹) c ↔
      ∀ g h k, u g h * u (g * h) k =
        Unitary.scalarHom H (c g h k)⁻¹ * (W g * u h k * (W g)⁻¹ * u g (h * k)) := by
  refine isObstruction_conjBy_inv_iff Unitary.scalarHom_mem_center
    ((isConeData_turn hF.disjoint hL hR hβ hW).isTwisting hF
      (isImplementer_coneTwist_turn hF.disjoint hL hR hβ hW hu)) (fun g h => ⟨_, ?_, hu g h⟩)
    fun g x ⟨f, hf, hx⟩ => ⟨_, ?_, ((hW g).mul hx).mul (hW g).inv⟩
  · have := mul_mem (mul_mem (hR g) (hι.conj_mem_supportedAut (hβ g) (hR h))) (inv_mem (hR (g * h)))
    simpa only [mul_assoc] using this
  · have h1 : ηR g * (β g * f * (β g)⁻¹) * (ηR g)⁻¹ ∈ hι.supportedAut R :=
      mul_mem (mul_mem (hR g) (hι.conj_mem_supportedAut (hβ g) hf)) (inv_mem (hR g))
    have h2 := hι.commute_of_supportedAut (hL g) h1 hF.disjoint
    have e : ηL g * ηR g * β g * f * (ηL g * ηR g * β g)⁻¹ =
        ηL g * (ηR g * (β g * f * (β g)⁻¹) * (ηR g)⁻¹) * (ηL g)⁻¹ := by group
    rw [e, h2.eq, mul_inv_cancel_right]
    exact h1

end Turn

/-! ### The choices for the index -/

section Index

variable {G : Type} [Group G] {n : ℕ} {A : Type u} [CStarAlgebra A]
  {ι : ∀ X : Finset (Fin 2 → ℤ), VolumeOp (fun _ => n) X →⋆ₐ[ℂ] A}
  {hι : IsQuasiLocalAlgebra (fun _ => n) ι} {U : G →* Matrix.unitaryGroup (Fin n) ℂ}
  {ω : A →ₗ[ℂ] ℂ} {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {π₀ : A →⋆ₐ[ℂ] (H →L[ℂ] H)}

/-- Two on-site actions with the same sites in a region conjugate the automorphisms of the region in
the same way. -/
theorem conj_eq_conj_of_inter_eq {Γ Γ' P : Set (Fin 2 → ℤ)} {β β' : G → A ≃⋆ₐ[ℂ] A}
    (hβ : hι.IsOnSiteAction U Γ β) (hβ' : hι.IsOnSiteAction U Γ' β') (h : Γ ∩ P = Γ' ∩ P) (g : G)
    {f : A ≃⋆ₐ[ℂ] A} (hf : f ∈ hι.supportedAut P) :
    β g * f * (β g)⁻¹ = β' g * f * (β' g)⁻¹ := by
  have hm : (β' g)⁻¹ * β g ∈ hι.supportedAut Pᶜ :=
    hι.mem_supportedAut_of_regionPreserving
      (mul_mem (inv_mem (hβ'.mem_regionPreserving g)) (hβ.mem_regionPreserving g)) fun a ha => by
        rw [compl_compl] at ha
        show (β' g).symm (β g a) = a
        rw [hβ.apply_eq_of_inter hβ' h g ha, StarAlgEquiv.symm_apply_apply]
  have hc := hι.commute_of_supportedAut hm hf disjoint_compl_left
  calc β g * f * (β g)⁻¹ = β' g * ((β' g)⁻¹ * β g * f) * ((β' g)⁻¹ * β g)⁻¹ * (β' g)⁻¹ := by group
    _ = _ := by
      rw [hc.eq]
      group

/-- Implementers in a representation composed with an automorphism. -/
theorem isImplementer_comp_iff {τ f : A ≃⋆ₐ[ℂ] A} {x : unitary (H →L[ℂ] H)} :
    (π₀.comp (τ : A →⋆ₐ[ℂ] A)).IsImplementer f x ↔ π₀.IsImplementer (τ * f * τ⁻¹) x := by
  have e : τ⁻¹ * (τ * f * τ⁻¹) * τ = f := by group
  exact ⟨fun h => StarAlgHom.IsImplementer.of_comp (τ := τ) (e.symm ▸ h),
    fun h => by simpa only [e] using h.comp (τ := τ)⟩

section Choice

variable {θ : ℝ} {α αL αR Θ : A ≃⋆ₐ[ℂ] A} {βU βRU : G → A ≃⋆ₐ[ℂ] A} {ηR : G → A ≃⋆ₐ[ℂ] A}

/-- The defects of the right half of the cone, for the symmetry of the upper half plane. -/
theorem defect_mem (hU : hι.IsOnSiteAction U (halfPlane 1 true) βU)
    (hR : ∀ g, ηR g ∈ hι.supportedAut (planarCone θ ∩ rightHalf)) (g h : G) :
    ηR g * βU g * ηR h * (βU g)⁻¹ * (ηR (g * h))⁻¹ ∈
      hι.supportedAut (planarCone θ ∩ rightHalf) := by
  have := mul_mem (mul_mem (hR g) (hι.conj_mem_supportedAut (hU.mem_regionPreserving g) (hR h)))
    (inv_mem (hR (g * h)))
  simpa only [mul_assoc] using this

/-- The factors of the decomposed automorphism act on the defects through the right half plane. -/
theorem IsHalfPlaneDecomposition.conj_defect_eq (hα : IsHalfPlaneDecomposition hι θ α αL αR Θ)
    (hU : hι.IsOnSiteAction U (halfPlane 1 true) βU)
    (hRU : hι.IsOnSiteAction U (halfPlane 0 true ∩ halfPlane 1 true) βRU)
    (hR : ∀ g, ηR g ∈ hι.supportedAut (planarCone θ ∩ rightHalf)) (g h : G) :
    αL * αR * Θ * (ηR g * βU g * ηR h * (βU g)⁻¹ * (ηR (g * h))⁻¹) * (αL * αR * Θ)⁻¹ =
      αR * (ηR g * βRU g * ηR h * (βRU g)⁻¹ * (ηR (g * h))⁻¹) * αR⁻¹ := by
  have hmono : hι.supportedAut (planarCone θ ∩ rightHalf) ≤ hι.supportedAut rightHalf :=
    hι.supportedAut_mono Set.inter_subset_right
  have h1 : βU g * ηR h * (βU g)⁻¹ = βRU g * ηR h * (βRU g)⁻¹ := by
    refine conj_eq_conj_of_inter_eq hU hRU ?_ g (hmono (hR h))
    rw [halfPlane_zero_true, Set.inter_comm rightHalf, Set.inter_assoc, Set.inter_self]
  have h2 : ηR g * βRU g * ηR h * (βRU g)⁻¹ * (ηR (g * h))⁻¹ =
      ηR g * βU g * ηR h * (βU g)⁻¹ * (ηR (g * h))⁻¹ := by
    calc _ = ηR g * (βRU g * ηR h * (βRU g)⁻¹) * (ηR (g * h))⁻¹ := by group
      _ = ηR g * (βU g * ηR h * (βU g)⁻¹) * (ηR (g * h))⁻¹ := by rw [h1]
      _ = _ := by group
  have hE := defect_mem hU hR g h
  rw [h2]
  set E := ηR g * βU g * ηR h * (βU g)⁻¹ * (ηR (g * h))⁻¹
  have hαR := isAutOn_iff_mem_supportedAut.1 (halfPlane_zero_true ▸ hα.right)
  have hαL := isAutOn_iff_mem_supportedAut.1 (halfPlane_zero_false ▸ hα.left)
  have hc1 := hι.commute_of_supportedAut hαL (mul_mem (mul_mem hαR (hmono hE)) (inv_mem hαR))
    (Set.disjoint_left.2 fun p (hp : p 0 < 0) (hp' : 0 ≤ p 0) => absurd hp (not_lt.2 hp'))
  have hc2 := hι.commute_of_supportedAut (isAutOn_iff_mem_supportedAut.1 hα.outside) hE
    (disjoint_compl_left.mono_right Set.inter_subset_left)
  calc _ = αL * αR * (Θ * E) * Θ⁻¹ * αR⁻¹ * αL⁻¹ := by group
    _ = αL * (αR * E * αR⁻¹) * αL⁻¹ := by
      rw [hc2.eq]
      group
    _ = _ := by rw [hc1.eq, mul_inv_cancel_right]

end Choice

namespace IndexChoice

variable (D : IndexChoice hι U ω π₀)

/-- The representation in which the choices become cone data. -/
noncomputable def rep : A →⋆ₐ[ℂ] (H →L[ℂ] H) :=
  π₀.comp ((D.αL * D.αR * D.Θ : A ≃⋆ₐ[ℂ] A) : A →⋆ₐ[ℂ] A)

/-- The symmetry of the upper half plane as a homomorphism. -/
def symmetry : G →* (A ≃⋆ₐ[ℂ] A) := D.isConeFactorization.isOnSiteAction.toMonoidHom

/-- The automorphisms of the left half of the cone are supported there. -/
theorem ηL_mem (g : G) : D.ηL g ∈ hι.supportedAut (planarCone D.θ ∩ leftHalf) :=
  isAutOn_iff_mem_supportedAut.1 (halfPlane_zero_false ▸ D.isConeFactorization.left g)

/-- The automorphisms of the right half of the cone are supported there. -/
theorem ηR_mem (g : G) : D.ηR g ∈ hι.supportedAut (planarCone D.θ ∩ rightHalf) :=
  isAutOn_iff_mem_supportedAut.1 (halfPlane_zero_true ▸ D.isConeFactorization.right g)

/-- The symmetry preserves every region. -/
theorem symmetry_mem (g : G) : D.symmetry g ∈ hι.regionPreserving :=
  D.isConeFactorization.isOnSiteAction.mem_regionPreserving g

/-- The two halves of the cone form a frame. -/
theorem isConeFrame :
    IsConeFrame hι D.rep (planarCone D.θ ∩ leftHalf) (planarCone D.θ ∩ rightHalf) := by
  obtain ⟨ξ, hξ⟩ := D.isPureProductState
  obtain ⟨Ω₀, hΩ⟩ := D.isGNSTriple
  exact D.isHalfPlaneDecomposition.isConeFrame hξ hΩ

/-- The unitaries `W g` implement the automorphisms `ηL g * ηR g * βU g`. -/
theorem isImplementer_W (g : G) :
    D.rep.IsImplementer (D.ηL g * D.ηR g * D.symmetry g) (D.W g) := by
  refine isImplementer_comp_iff.2 fun a => ?_
  rw [D.conj_W, mul_inv_rev _ D.Θ, ← mul_assoc]
  rfl

/-- The unitaries `u g h` implement the defects of the right half of the cone. -/
theorem isImplementer_u (g h : G) : D.rep.IsImplementer
    (D.ηR g * D.symmetry g * D.ηR h * (D.symmetry g)⁻¹ * (D.ηR (g * h))⁻¹) (D.u g h) := by
  refine isImplementer_comp_iff.2 fun a => ?_
  rw [D.conj_u]
  exact congrArg (fun f : A ≃⋆ₐ[ℂ] A => π₀ (f a)) (D.isHalfPlaneDecomposition.conj_defect_eq
    D.isConeFactorization.isOnSiteAction D.isOnSiteAction_βRU D.ηR_mem g h)

end IndexChoice

variable {K : Type u} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {π : A →⋆ₐ[ℂ] (K →L[ℂ] K)} {Ω : K}

/-- A GNS representation of the state `ω₀ ∘ α` is equivalent to the one of `ω₀` after the factors of
`α`. -/
theorem IsHalfPlaneDecomposition.exists_equiv {θ : ℝ} {α αL αR Θ : A ≃⋆ₐ[ℂ] A} {ω₀ : A →ₗ[ℂ] ℂ}
    {Ω₀ : H} (h : IsHalfPlaneDecomposition hι θ α αL αR Θ) (hπ₀ : π₀.IsGNSTriple ω₀ Ω₀)
    (hω : ∀ a, ω a = ω₀ (α a)) (hπ : π.IsGNSTriple ω Ω) :
    ∃ e : H ≃ₗᵢ[ℂ] K, ∀ a, e.conjStarAlgEquiv
      (π₀.comp ((αL * αR * Θ : A ≃⋆ₐ[ℂ] A) : A →⋆ₐ[ℂ] A) a) = π a := by
  obtain ⟨v, hv⟩ := h.exists_eq
  obtain ⟨e₁, he₁⟩ := exists_conj_eq π₀ v (αL * αR * Θ)
  have hα : (π₀.comp (α : A →⋆ₐ[ℂ] A)).IsGNSTriple ω Ω₀ := by
    convert hπ₀.comp_starAlgEquiv α using 1
    exact LinearMap.ext hω
  obtain ⟨e₂, -, he₂⟩ := hα.exists_unitary hπ
  refine ⟨e₁.trans e₂, fun a => ?_⟩
  have h1 : e₁.conjStarAlgEquiv (π₀.comp ((αL * αR * Θ : A ≃⋆ₐ[ℂ] A) : A →⋆ₐ[ℂ] A) a) =
      π₀.comp (α : A →⋆ₐ[ℂ] A) a := by
    rw [he₁, hv, mul_assoc _ (αL * αR) Θ]
  refine ContinuousLinearMap.ext fun y => ?_
  have h2 := congrArg (fun T : H →L[ℂ] H => e₂ (T (e₂.symm y))) h1
  simp only [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, he₂,
    LinearIsometryEquiv.apply_symm_apply] at h2 ⊢
  exact h2

open scoped ComplexOrder in
/-- The states `ω₀ ∘ α` are pure. -/
theorem IsQAutState.isPureState (hω : IsQAutState hι ω) : CStarAlgebra.IsPureState ω := by
  obtain ⟨ξ, ω₀, α, h₀, -, hα⟩ := hω
  obtain rfl : ω = ω₀.comp α.toAlgEquiv.toLinearMap := LinearMap.ext hα
  have hc : ∀ {φ : A →ₗ[ℂ] ℂ} (γ : A ≃⋆ₐ[ℂ] A), CStarAlgebra.IsState φ →
      CStarAlgebra.IsState (φ.comp γ.toAlgEquiv.toLinearMap) := fun {φ} γ hφ => ⟨fun a => by
        show 0 ≤ φ (γ (star a * a))
        rw [map_mul, map_star]
        exact hφ.apply_star_mul_self_nonneg _, by
        show φ (γ 1) = 1
        rw [map_one, hφ.apply_one]⟩
  refine ⟨hc α h₀.isState, fun φ hφ ψ hψ ⟨s, t, hs, ht, hst, he⟩ => ?_⟩
  have h := h₀.isPureState.2 (hc α.symm hφ) (hc α.symm hψ) ⟨s, t, hs, ht, hst,
    LinearMap.ext fun a => (LinearMap.congr_fun he (α.symm a)).trans
      (congrArg ω₀ (α.apply_symm_apply a))⟩
  exact LinearMap.ext fun a => (congrArg φ (α.symm_apply_apply a)).symm.trans
    (LinearMap.congr_fun h (α a))

/-- **Every cone is a frame in a GNS representation of a state `ω₀ ∘ α`.** -/
theorem IsQAutState.isConeFrame (hω : IsQAutState hι ω) (hπ : π.IsGNSTriple ω Ω) {t : ℝ}
    (ht : 0 < t) : IsConeFrame hι π (slopeCone t ∩ leftHalf) (slopeCone t ∩ rightHalf) := by
  obtain ⟨ξ, ω₀, α, hξ, hα, hωα⟩ := hω
  have hθ : Real.arctan t ∈ Set.Ioo 0 (Real.pi / 2) :=
    ⟨Real.arctan_pos.2 ht, Real.arctan_lt_pi_div_two t⟩
  obtain ⟨αL, αR, Θ, h⟩ := hα _ hθ
  have h₀ : (π.comp (α.symm : A →⋆ₐ[ℂ] A)).IsGNSTriple ω₀ Ω := by
    convert hπ.comp_starAlgEquiv α.symm using 1
    exact LinearMap.ext fun a => (congrArg ω₀ (α.apply_symm_apply a)).symm.trans (hωα _).symm
  obtain ⟨e, he⟩ := h.exists_equiv h₀ hωα hπ
  have := (h.isConeFrame hξ h₀).map he
  rwa [planarCone_eq_slopeCone hθ, Real.tan_arctan] at this

/-- The choices for the index, with their cocycle, give cone data with the inverse cocycle in every
GNS representation of the state. -/
theorem IndexChoice.exists_isConeData (D : IndexChoice hι U ω π₀) {c : G → G → G → Circle}
    (hc : ∀ g h k, (D.u g h * D.u (g * h) k : H →L[ℂ] H) =
      (c g h k : ℂ) • (D.W g * D.u h k * star (D.W g : H →L[ℂ] H) * D.u g (h * k)))
    (hπ : π.IsGNSTriple ω Ω) :
    ∃ (ηL ηR : G → A ≃⋆ₐ[ℂ] A) (W : G → unitary (K →L[ℂ] K)) (u : G → G → unitary (K →L[ℂ] K)),
      IsConeData hι π (slopeCone (Real.tan D.θ) ∩ leftHalf) (slopeCone (Real.tan D.θ) ∩ rightHalf)
        D.symmetry ηL ηR W ∧
      (∀ g h, π.IsImplementer (coneTwist D.symmetry ηR g h) (u g h)) ∧
      IsObstruction (Unitary.scalarHom K) W u fun g h k => (c g h k)⁻¹ := by
  obtain ⟨Ω₀, hΩ₀⟩ := D.isGNSTriple
  obtain ⟨e, he⟩ := D.isHalfPlaneDecomposition.exists_equiv hΩ₀ D.apply_α hπ
  have hF := D.isConeFrame
  have hcc : ∀ g h k, D.u g h * D.u (g * h) k = Unitary.scalarHom H ((c g h k)⁻¹)⁻¹ *
      (D.W g * D.u h k * (D.W g)⁻¹ * D.u g (h * k)) := fun g h k => by
    rw [inv_inv, Subtype.ext_iff, Unitary.coe_scalarHom_mul]
    exact hc g h k
  have h1 := isConeData_turn hF.disjoint D.ηL_mem D.ηR_mem D.symmetry_mem D.isImplementer_W
  have h2 := isImplementer_coneTwist_turn hF.disjoint D.ηL_mem D.ηR_mem D.symmetry_mem
    D.isImplementer_W D.isImplementer_u
  have h3 := (isObstruction_turn_iff hF D.ηL_mem D.ηR_mem D.symmetry_mem D.isImplementer_W
    D.isImplementer_u).2 hcc
  rw [← planarCone_eq_slopeCone D.θ_mem]
  exact ⟨_, _, _, _, h1.map he, fun g h => (h2 g h).map he, h3.map e⟩

/-- The negative of a cocycle represents the negative of its class. -/
theorem π_cocyclesMk_neg {k H : Type} [CommRing k] [Group H]
    {M : Rep.{0} k H} {m : ℕ} {f f' : (Fin m → H) → M}
    (hf : inhomogeneousCochains.d M m f = 0)
    (hf' : inhomogeneousCochains.d M m f' = 0) (h : f' = -f) :
    groupCohomology.π M m (groupCohomology.cocyclesMk f' hf') =
      -groupCohomology.π M m (groupCohomology.cocyclesMk f hf) := by
  rw [← map_neg]
  congr 1
  refine (ModuleCat.mono_iff_injective (groupCohomology.iCocycles M m)).1 inferInstance ?_
  rw [map_neg, groupCohomology.iCocycles_mk, groupCohomology.iCocycles_mk, h]

/-- **The index exists** for a state `ω₀ ∘ α` that automorphisms near the symmetry of the upper half
plane keep. -/
theorem IsQAutState.exists_isPlanarIndex (hω : IsQAutState hι ω) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2)) {βU β' ηL ηR : G → A ≃⋆ₐ[ℂ] A}
    (hβ' : ∀ g a, ω (β' g a) = ω a) (hη : IsConeFactorization hι U θ βU β' ηL ηR) :
    ∃ x, IsPlanarIndex hι U ω x := by
  have hU := hη.isOnSiteAction
  obtain ⟨ξ, ω₀, α, hξ, hα, hωα⟩ := hω
  obtain ⟨αL, αR, Θ, h⟩ := hα θ hθ
  obtain ⟨H', _, _, _, π', Ω', -, hΩ'⟩ := hξ.isState.exists_gns
  obtain ⟨H, _, _, _, π₀, Ω₀, hπ₀⟩ :=
    StarAlgHom.exists_isGNSTriple_of_vector π' Ω' ω₀ fun a => (hΩ' a).symm
  have hπ : (π₀.comp (α : A →⋆ₐ[ℂ] A)).IsGNSTriple ω Ω₀ := by
    convert hπ₀.comp_starAlgEquiv α using 1
    exact LinearMap.ext hωα
  obtain ⟨e, he⟩ := h.exists_equiv hπ₀ hωα hπ
  have hL : ∀ g, ηL g ∈ hι.supportedAut (planarCone θ ∩ leftHalf) := fun g =>
    isAutOn_iff_mem_supportedAut.1 (halfPlane_zero_false ▸ hη.left g)
  have hR : ∀ g, ηR g ∈ hι.supportedAut (planarCone θ ∩ rightHalf) := fun g =>
    isAutOn_iff_mem_supportedAut.1 (halfPlane_zero_true ▸ hη.right g)
  have hF := h.isConeFrame hξ hπ₀
  have hW : ∀ g, ∃ w, (π₀.comp ((αL * αR * Θ : A ≃⋆ₐ[ℂ] A) : A →⋆ₐ[ℂ] A)).IsImplementer
      (ηL g * ηR g * hU.toMonoidHom g) w := fun g => by
    obtain ⟨w, hw, -⟩ := hπ.existsUnique_implementer (β' g) (hβ' g)
    obtain ⟨v, hv⟩ := hη.exists_eq g
    have h1 : (π₀.comp (α : A →⋆ₐ[ℂ] A)).IsImplementer (Unitary.conjStarAlgAut ℂ A v)
        ⟨π₀.comp (α : A →⋆ₐ[ℂ] A) v, Unitary.map_mem _ v.2⟩ := fun a => by
      rw [Unitary.conjStarAlgAut_apply, map_mul, map_mul, map_star]
    have h2 := h1.inv.mul fun a => (hπ.conj_apply hw a).symm
    rw [hv, mul_assoc, inv_mul_cancel_left] at h2
    obtain ⟨x, -, hx⟩ := h2.exists_map_eq he
    exact ⟨x, hx⟩
  choose W hW using hW
  choose u hu using exists_isImplementer_defect hF hL hR hU.mem_regionPreserving hW
  obtain ⟨⟨c, hc, -⟩, hcoc⟩ := (isConeData_turn hF.disjoint hL hR hU.mem_regionPreserving
    hW).existsUnique_obstruction hF
      (isImplementer_coneTwist_turn hF.disjoint hL hR hU.mem_regionPreserving hW hu)
  have hc' := (isObstruction_turn_iff hF hL hR hU.mem_regionPreserving hW hu).1 hc
  obtain ⟨βRU, hRU, -⟩ := hι.existsUnique_isOnSiteAction U (halfPlane 0 true ∩ halfPlane 1 true)
  refine ⟨_, H, inferInstance, inferInstance, inferInstance, π₀,
    { βU := βU
      βRU := βRU
      isOnSiteAction_βRU := hRU
      ω₀ := ω₀
      isPureProductState := ⟨ξ, hξ⟩
      isGNSTriple := ⟨Ω₀, hπ₀⟩
      α := α
      isQAut := hα
      apply_α := hωα
      θ := θ
      θ_mem := hθ
      β' := β'
      apply_β' := hβ'
      ηL := ηL
      ηR := ηR
      isConeFactorization := hη
      αL := αL
      αR := αR
      Θ := Θ
      isHalfPlaneDecomposition := h
      W := W
      conj_W := fun g a => ?_
      u := u
      conj_u := fun g k a => ?_ },
    fun g h k => (c g h k)⁻¹, fun g h k => ?_, ?_, rfl⟩
  · rw [← isImplementer_comp_iff.1 (hW g) a, mul_inv_rev _ Θ, ← mul_assoc]
    rfl
  · rw [← isImplementer_comp_iff.1 (hu g k) a]
    exact congrArg (fun f : A ≃⋆ₐ[ℂ] A => π₀ (f a)) (h.conj_defect_eq hU hRU hR g k)
  · exact (congrArg Subtype.val (hc' g h k)).trans (Unitary.coe_scalarHom_mul _ _)
  · refine groupCohomology.d_circleThree_eq_zero (c := fun g h k => (c g h k)⁻¹) fun g h k f => ?_
    rw [← mul_inv, ← mul_inv, ← mul_inv, hcoc c hc]

/-- Two choices of cone data in a GNS representation of a state `ω₀ ∘ α` have cocycles of one
class. -/
theorem IsQAutState.π_eq_of_isConeData (hω : IsQAutState hι ω) (hπ : π.IsGNSTriple ω Ω)
    {β : G →* (A ≃⋆ₐ[ℂ] A)} {t t' : ℝ} (ht : 0 < t) {ηL ηR ηL' ηR' : G → A ≃⋆ₐ[ℂ] A}
    {W W' : G → unitary (K →L[ℂ] K)} {u u' : G → G → unitary (K →L[ℂ] K)}
    {c c' : G → G → G → Circle}
    (hD : IsConeData hι π (slopeCone t ∩ leftHalf) (slopeCone t ∩ rightHalf) β ηL ηR W)
    (hD' : IsConeData hι π (slopeCone t' ∩ leftHalf) (slopeCone t' ∩ rightHalf) β ηL' ηR' W')
    (hu : ∀ g h, π.IsImplementer (coneTwist β ηR g h) (u g h))
    (hu' : ∀ g h, π.IsImplementer (coneTwist β ηR' g h) (u' g h))
    (hc : IsObstruction (Unitary.scalarHom K) W u c)
    (hc' : IsObstruction (Unitary.scalarHom K) W' u' c')
    (hd : inhomogeneousCochains.d (Rep.trivial ℤ G (Additive Circle)) 3
      (fun x : Fin 3 → G => Additive.ofMul (c (x 0) (x 1) (x 2))) = 0)
    (hd' : inhomogeneousCochains.d (Rep.trivial ℤ G (Additive Circle)) 3
      (fun x : Fin 3 → G => Additive.ofMul (c' (x 0) (x 1) (x 2))) = 0) :
    groupCohomology.π (Rep.trivial ℤ G (Additive Circle)) 3 (groupCohomology.cocyclesMk _ hd') =
      groupCohomology.π (Rep.trivial ℤ G (Additive Circle)) 3
        (groupCohomology.cocyclesMk _ hd) := by
  have hm : ∀ s ≤ max t t', ∀ S, slopeCone s ∩ S ⊆ slopeCone (max t t') ∩ S := fun s hs S =>
    Set.inter_subset_inter_left _ (slopeCone_mono hs)
  have h := hD.mono (hm t (le_max_left _ _) _) (hm t (le_max_left _ _) _)
  have h' := hD'.mono (hm t' (le_max_right _ _) _) (hm t' (le_max_right _ _) _)
  obtain ⟨a, ha⟩ := h.exists_coboundary (hω.isConeFrame hπ (lt_max_of_lt_left ht)) h' hu hu' hc hc'
  exact groupCohomology.π_circleThree_eq a ha hd hd'

variable {x y : groupCohomology (Rep.trivial ℤ G (Additive Circle)) 3}

/-- A state with an index is of the form `ω₀ ∘ α`. -/
theorem IsPlanarIndex.isQAutState (h : IsPlanarIndex hι U ω x) : IsQAutState hι ω := by
  obtain ⟨H, _, _, _, π₀, D, -⟩ := h
  obtain ⟨ξ, hξ⟩ := D.isPureProductState
  exact ⟨ξ, D.ω₀, D.α, hξ, D.isQAut, D.apply_α⟩

/-- **An index comes from cone data** in every GNS representation of the state, the cocycle of which
represents the negative of the index. -/
theorem IsPlanarIndex.exists_isConeData (h : IsPlanarIndex hι U ω x) {βU : G → A ≃⋆ₐ[ℂ] A}
    (hU : hι.IsOnSiteAction U (halfPlane 1 true) βU) (hπ : π.IsGNSTriple ω Ω) :
    ∃ t > 0, ∃ (ηL ηR : G → A ≃⋆ₐ[ℂ] A) (W : G → unitary (K →L[ℂ] K))
      (u : G → G → unitary (K →L[ℂ] K)) (c : G → G → G → Circle),
      IsConeData hι π (slopeCone t ∩ leftHalf) (slopeCone t ∩ rightHalf) hU.toMonoidHom ηL ηR W ∧
      (∀ g h, π.IsImplementer (coneTwist hU.toMonoidHom ηR g h) (u g h)) ∧
      IsObstruction (Unitary.scalarHom K) W u c ∧
      ∃ hc, groupCohomology.π (Rep.trivial ℤ G (Additive Circle)) 3 (groupCohomology.cocyclesMk
        (fun x : Fin 3 → G => Additive.ofMul (c (x 0) (x 1) (x 2))) hc) = -x := by
  obtain ⟨H, _, _, _, π₀, D, c, hc, hd, rfl⟩ := h
  obtain ⟨ηL, ηR, W, u, h1, h2, h3⟩ := D.exists_isConeData hc hπ
  have hβ : D.symmetry = hU.toMonoidHom := MonoidHom.ext fun g => congrFun
    ((hι.existsUnique_isOnSiteAction U _).unique D.isConeFactorization.isOnSiteAction hU) g
  rw [hβ] at h1 h2
  have hF := (show IsPlanarIndex hι U ω _ from
    ⟨H, _, _, _, π₀, D, c, hc, hd, rfl⟩).isQAutState.isConeFrame hπ
      (Real.tan_pos_of_pos_of_lt_pi_div_two D.θ_mem.1 D.θ_mem.2)
  have hd' := groupCohomology.d_circleThree_eq_zero ((h1.existsUnique_obstruction hF h2).2 _ h3)
  exact ⟨_, Real.tan_pos_of_pos_of_lt_pi_div_two D.θ_mem.1 D.θ_mem.2, ηL, ηR, W, u, _, h1, h2, h3,
    hd', π_cocyclesMk_neg hd hd' rfl⟩

/-- **The index is unique.** -/
theorem IsPlanarIndex.eq (hx : IsPlanarIndex hι U ω x) (hy : IsPlanarIndex hι U ω y) : x = y := by
  obtain ⟨βU, hU, -⟩ := hι.existsUnique_isOnSiteAction U (halfPlane 1 true)
  obtain ⟨H, _, _, _, π₀, D, -⟩ := id hx
  obtain ⟨Ω₀, hΩ⟩ := D.isGNSTriple
  have hπ : (π₀.comp (D.α : A →⋆ₐ[ℂ] A)).IsGNSTriple ω Ω₀ := by
    convert hΩ.comp_starAlgEquiv D.α using 1
    exact LinearMap.ext D.apply_α
  obtain ⟨t, ht, ηL, ηR, W, u, c, h1, h2, h3, hd, h4⟩ := hx.exists_isConeData hU hπ
  obtain ⟨t', -, ηL', ηR', W', u', c', h1', h2', h3', hd', h4'⟩ := hy.exists_isConeData hU hπ
  have := hx.isQAutState.π_eq_of_isConeData hπ ht h1 h1' h2 h2' h3 h3' hd hd'
  exact neg_injective (h4.symm.trans (this.symm.trans h4'))

end Index

end Published.QuantumLattice
