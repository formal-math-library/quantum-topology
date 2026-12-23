/-
Homotopy equivalences of complexes with involutions and the involutive homology.
-/
import Canon.Lemmas.HeegaardFloer.Involutive.LocalEquivalence

/-!
# Invariance of the involutive homology under homotopy equivalence

Let `f` and `g` be inverse chain homotopy equivalences of complexes over `F[U]` with maps `ι` and
`ι'`, and let `f ι` be homotopic to `ι' f` by `K`.  Then `g ι'` is homotopic to `ι g`, the two
composites of the maps of cones are unipotent up to homotopy, and `x + Q y ↦ f x + Q (f y + K x)`
induces an isomorphism of the involutive homologies that commutes with `Q` and keeps the degrees,
shifted by the degree of `f`.  No homotopy between `g ι'` and `ι g` has to be given.

## Main definitions

* `HeegaardFloer.Involutive.IsInvolutiveEquivalence`: such data.

## Main results

* `HeegaardFloer.Involutive.IsInvolutiveEquivalence.exists_homologyEquiv`: the isomorphism of
  graded modules over `F[U, Q] / (Q²)`.
* `HeegaardFloer.Involutive.IsInvolutiveEquivalence.of_homotopic`: homotopic maps `ι` give
  isomorphic involutive homologies.
-/

open scoped Polynomial
open Polynomial HeegaardFloer.PolynomialHomology
open KnotFloer (IsHomogeneous)

namespace HeegaardFloer.Involutive

open Cone LocalMap

variable {B B' : Type*}

/-- The maps `f` and `g`, of degrees `s` and `-s`, are *inverse homotopy equivalences* of the
complexes with the homotopies `h` and `h'`, and `K` is a homotopy from `f ι` to `ι' f`; all five
maps commute with `U` and are homogeneous. -/
structure IsInvolutiveEquivalence (U δ ι : Module.End (ZMod 2) (B →₀ ZMod 2)) (gr : B → ℤ)
    (U' δ' ι' : Module.End (ZMod 2) (B' →₀ ZMod 2)) (gr' : B' → ℤ) (s : ℤ)
    (f : (B →₀ ZMod 2) →ₗ[ZMod 2] (B' →₀ ZMod 2)) (g : (B' →₀ ZMod 2) →ₗ[ZMod 2] (B →₀ ZMod 2))
    (h : Module.End (ZMod 2) (B →₀ ZMod 2)) (h' : Module.End (ZMod 2) (B' →₀ ZMod 2))
    (K : (B →₀ ZMod 2) →ₗ[ZMod 2] (B' →₀ ZMod 2)) : Prop where
  /-- `f` commutes with `U`. -/
  map_U : ∀ v, f (U v) = U' (f v)
  /-- `g` commutes with `U`. -/
  inv_U : ∀ v, g (U' v) = U (g v)
  /-- The homotopy on the source commutes with `U`. -/
  left_U : ∀ v, h (U v) = U (h v)
  /-- The homotopy on the target commutes with `U`. -/
  right_U : ∀ v, h' (U' v) = U' (h' v)
  /-- The homotopy between `f ι` and `ι' f` commutes with `U`. -/
  homotopy_U : ∀ v, K (U v) = U' (K v)
  /-- `f` is a chain map. -/
  map_δ : ∀ v, f (δ v) = δ' (f v)
  /-- `g` is a chain map. -/
  inv_δ : ∀ v, g (δ' v) = δ (g v)
  /-- `g f` is homotopic to the identity. -/
  left_inv : ∀ v, g (f v) + v = δ (h v) + h (δ v)
  /-- `f g` is homotopic to the identity. -/
  right_inv : ∀ v, f (g v) + v = δ' (h' v) + h' (δ' v)
  /-- `f ι` is homotopic to `ι' f`. -/
  homotopy : ∀ v, f (ι v) + ι' (f v) = δ' (K v) + K (δ v)
  /-- `f` has degree `s`. -/
  homogeneous : IsHomogeneous gr gr' s f
  /-- `g` has degree `-s`. -/
  homogeneous_inv : IsHomogeneous gr' gr (-s) g
  /-- The homotopy on the source has degree one. -/
  homogeneous_left : IsHomogeneous gr gr 1 h
  /-- The homotopy on the target has degree one. -/
  homogeneous_right : IsHomogeneous gr' gr' 1 h'
  /-- The homotopy between `f ι` and `ι' f` has degree `s + 1`. -/
  homogeneous_homotopy : IsHomogeneous gr gr' (s + 1) K

namespace IsInvolutiveEquivalence

variable {U δ ι : Module.End (ZMod 2) (B →₀ ZMod 2)} {U' δ' ι' : Module.End (ZMod 2) (B' →₀ ZMod 2)}
  {gr : B → ℤ} {gr' : B' → ℤ} {s : ℤ} {f K : (B →₀ ZMod 2) →ₗ[ZMod 2] (B' →₀ ZMod 2)}
  {g : (B' →₀ ZMod 2) →ₗ[ZMod 2] (B →₀ ZMod 2)} {h : Module.End (ZMod 2) (B →₀ ZMod 2)}
  {h' : Module.End (ZMod 2) (B' →₀ ZMod 2)}

/-- The homotopy `g ι' h' + g K g + h ι g` from `g ι'` to `ι g`. -/
noncomputable def inverseHomotopy (ι : Module.End (ZMod 2) (B →₀ ZMod 2))
    (ι' : Module.End (ZMod 2) (B' →₀ ZMod 2)) (g : (B' →₀ ZMod 2) →ₗ[ZMod 2] (B →₀ ZMod 2))
    (h : Module.End (ZMod 2) (B →₀ ZMod 2)) (h' : Module.End (ZMod 2) (B' →₀ ZMod 2))
    (K : (B →₀ ZMod 2) →ₗ[ZMod 2] (B' →₀ ZMod 2)) : (B' →₀ ZMod 2) →ₗ[ZMod 2] (B →₀ ZMod 2) :=
  g ∘ₗ ι' ∘ₗ h' + g ∘ₗ K ∘ₗ g + h ∘ₗ ι ∘ₗ g

/-- The inverse of an involutive equivalence is one too. -/
theorem symm (hιU : Commute U ι) (hιU' : Commute U' ι') (hιδ : ι * δ = δ * ι)
    (hιδ' : ι' * δ' = δ' * ι') (hι : IsHomogeneous gr gr 0 ι) (hι' : IsHomogeneous gr' gr' 0 ι')
    (e : IsInvolutiveEquivalence U δ ι gr U' δ' ι' gr' s f g h h' K) :
    IsInvolutiveEquivalence U' δ' ι' gr' U δ ι gr (-s) g f h' h
      (inverseHomotopy ι ι' g h h' K) where
  map_U := e.inv_U
  inv_U := e.map_U
  left_U := e.right_U
  right_U := e.left_U
  homotopy_U v := by
    have c : ∀ w, ι (U w) = U (ι w) := fun w => (LinearMap.congr_fun hιU.eq w).symm
    have c' : ∀ w, ι' (U' w) = U' (ι' w) := fun w => (LinearMap.congr_fun hιU'.eq w).symm
    simp only [inverseHomotopy, LinearMap.add_apply, LinearMap.comp_apply, e.right_U, c, c',
      e.inv_U, e.homotopy_U, e.left_U, map_add]
  map_δ := e.inv_δ
  inv_δ := e.map_δ
  left_inv := e.right_inv
  right_inv := e.left_inv
  homotopy v := by
    have c : ∀ w, ι (δ w) = δ (ι w) := fun w => LinearMap.congr_fun hιδ w
    have c' : ∀ w, ι' (δ' w) = δ' (ι' w) := fun w => LinearMap.congr_fun hιδ' w
    -- the three homotopies, pushed to the complex of `U`
    have h₁ : g (ι' (f (g v))) + g (ι' v) = δ (g (ι' (h' v))) + g (ι' (h' (δ' v))) := by
      rw [← map_add, ← map_add, e.right_inv, map_add, map_add, c', e.inv_δ]
    have h₂ : g (f (ι (g v))) + g (ι' (f (g v))) = δ (g (K (g v))) + g (K (g (δ' v))) := by
      rw [← map_add, e.homotopy, map_add, e.inv_δ, ← e.inv_δ v]
    have h₃ : g (f (ι (g v))) + ι (g v) = δ (h (ι (g v))) + h (ι (g (δ' v))) := by
      rw [e.left_inv, ← c, ← e.inv_δ]
    simp only [inverseHomotopy, LinearMap.add_apply, LinearMap.comp_apply, map_add]
    have key : g (ι' v) + ι (g v) = (g (ι' (f (g v))) + g (ι' v)) +
        ((g (f (ι (g v))) + g (ι' (f (g v)))) + (g (f (ι (g v))) + ι (g v))) := by
      have a := ZModModule.add_self (g (ι' (f (g v))))
      have b := ZModModule.add_self (g (f (ι (g v))))
      linear_combination (norm := abel) (-1 : ℤ) • a + (-1 : ℤ) • b
    rw [key, h₁, h₂, h₃]
    abel
  homogeneous := e.homogeneous_inv
  homogeneous_inv := by rw [neg_neg]; exact e.homogeneous
  homogeneous_left := e.homogeneous_right
  homogeneous_right := e.homogeneous_left
  homogeneous_homotopy :=
    isHomogeneous_add (isHomogeneous_add
      (fun p q hq => by
        have := isHomogeneous_comp (isHomogeneous_comp e.homogeneous_right hι') e.homogeneous_inv
          p q hq
        omega)
      fun p q hq => by
        have := isHomogeneous_comp (isHomogeneous_comp e.homogeneous_inv e.homogeneous_homotopy)
          e.homogeneous_inv p q hq
        omega)
      fun p q hq => by
        have := isHomogeneous_comp (isHomogeneous_comp e.homogeneous_inv hι) e.homogeneous_left
          p q hq
        omega

/-- Applied twice, the composite of the two maps of cones changes a cycle by a boundary. -/
theorem sub_coneMap_twice_mem_range (hδ : δ * δ = 0) (hιδ : ι * δ = δ * ι) {L : (B' →₀ ZMod 2) →ₗ[ZMod 2] (B →₀ ZMod 2)}
    (e : IsInvolutiveEquivalence U δ ι gr U' δ' ι' gr' s f g h h' K)
    (hL : ∀ v, g (ι' v) + ι (g v) = δ (L v) + L (δ' v))
    {z : B ⊕ B →₀ ZMod 2} (hz : differential δ ι z = 0) :
    coneMap g L (coneMap f K (coneMap g L (coneMap f K z))) - z ∈
      LinearMap.range (differential δ ι) := by
  obtain ⟨T, hT⟩ : ∃ T, T = coneMap g L ∘ₗ coneMap f K := ⟨_, rfl⟩
  have hTd : ∀ w, T (differential δ ι w) = differential δ ι (T w) := fun w => by
    rw [hT, LinearMap.comp_apply, LinearMap.comp_apply, coneMap_differential e.map_δ e.homotopy,
      coneMap_differential e.inv_δ hL]
  -- `T` is the identity plus a multiple of `Q`, up to homotopy
  obtain ⟨N, hN⟩ : ∃ N : Module.End (ZMod 2) (B →₀ ZMod 2),
      N = L ∘ₗ f + g ∘ₗ K + ι ∘ₗ h + h ∘ₗ ι := ⟨_, rfl⟩
  have key : ∀ x y, δ x = 0 → δ y + (x + ι x) = 0 →
      T (inclFirst B x + inclSecond B y) + (inclFirst B x + inclSecond B y) +
        differential δ ι (inclFirst B (h x) + inclSecond B (h y)) = inclSecond B (N x) := by
    intro x y hx hy
    rw [hT, LinearMap.comp_apply, coneMap_apply, coneMap_apply, differential_apply]
    have e₁ : δ (h x) = g (f x) + x := by rw [e.left_inv, hx, map_zero, add_zero]
    have e₂ : δ (h y) + (h x + ι (h x)) = g (f y) + y + (h (ι x) + ι (h x)) := by
      have := e.left_inv y
      rw [show δ y = x + ι x by rwa [← sub_eq_zero, ZModModule.sub_eq_add], map_add] at this
      rw [this]
      have a := ZModModule.add_self (h (ι x))
      linear_combination (norm := abel) (-1 : ℤ) • a
    rw [e₁, e₂, hN]
    simp only [LinearMap.add_apply, LinearMap.comp_apply, map_add]
    have a := ZModModule.add_self (inclFirst B (g (f x)))
    have b := ZModModule.add_self (inclFirst B x)
    have c := ZModModule.add_self (inclSecond B (g (f y)))
    have d := ZModModule.add_self (inclSecond B y)
    linear_combination (norm := abel) a + b + c + d
  obtain ⟨x, y, rfl⟩ := exists_eq_add z
  obtain ⟨hx, hy⟩ := differential_eq_zero_iff.1 hz
  have e₁ := key x y hx hy
  -- the multiple of `Q` is a cycle, which `g ∘ f` moves by a boundary
  have hv : δ (N x) = 0 := by
    have := congrArg (differential δ ι) e₁
    rw [map_add, map_add, ← hTd, hz, map_zero, add_zero, zero_add, ← Module.End.mul_apply,
      differential_mul_self hδ hιδ, LinearMap.zero_apply, differential_inclSecond] at this
    exact inclSecond_eq_zero_iff.1 this.symm
  have e₂ : T (inclSecond B (N x)) =
      inclSecond B (N x) + differential δ ι (inclSecond B (h (N x))) := by
    rw [hT, LinearMap.comp_apply, coneMap_inclSecond, coneMap_inclSecond, differential_inclSecond,
      ← map_add]
    have a := e.left_inv (N x)
    rw [hv, map_zero, add_zero] at a
    rw [← a, add_left_comm, ZModModule.add_self, add_zero]
  generalize inclFirst B (h x) + inclSecond B (h y) = a at e₁
  generalize inclFirst B x + inclSecond B y = w at e₁ hz ⊢
  have e₃ : T w = w + differential δ ι a + inclSecond B (N x) := by
    rw [← e₁]
    have u := ZModModule.add_self w
    have u' := ZModModule.add_self (differential δ ι a)
    linear_combination (norm := abel) (-1 : ℤ) • u + (-1 : ℤ) • u'
  refine ⟨a + T a + inclSecond B (h (N x)), ?_⟩
  have e₄ := LinearMap.congr_fun hT (T w)
  have e₅ := LinearMap.congr_fun hT w
  simp only [LinearMap.comp_apply] at e₄ e₅
  rw [← e₅, ← e₄, map_add (differential δ ι), map_add (differential δ ι), ← hTd]
  conv_rhs => rw [e₃]
  rw [map_add T, map_add T, e₂, e₃]
  have u := ZModModule.add_self (inclSecond B (N x))
  linear_combination (norm := abel) (-1 : ℤ) • u

/-- **Invariance of the involutive homology.** An involutive equivalence gives an isomorphism of
the involutive homologies that commutes with `Q` and shifts the degrees by that of `f`. -/
theorem exists_homologyEquiv (hU : Commute U δ) (hU' : Commute U' δ') (hιU : Commute U ι)
    (hιU' : Commute U' ι') (hιδ : ι * δ = δ * ι) (hιδ' : ι' * δ' = δ' * ι') (hδ : δ * δ = 0)
    (hδ' : δ' * δ' = 0) (hι : IsHomogeneous gr gr 0 ι) (hι' : IsHomogeneous gr' gr' 0 ι')
    (e : IsInvolutiveEquivalence U δ ι gr U' δ' ι' gr' s f g h h' K) :
    ∃ Φ : homology U δ ι ≃ₗ[(ZMod 2)[X]] homology U' δ' ι',
      (∀ v, Φ (qMap U δ ι v) = qMap U' δ' ι' (Φ v)) ∧
      ∀ k v, v ∈ homologyPiece (coneU U) (differential δ ι) (grading gr) k ↔
        Φ v ∈ homologyPiece (coneU U') (differential δ' ι') (grading gr') (k + s) := by
  have e' := e.symm hιU hιU' hιδ hιδ' hι hι'
  obtain ⟨L, hL⟩ : ∃ L, L = inverseHomotopy ι ι' g h h' K := ⟨_, rfl⟩
  rw [← hL] at e'
  have hD := commute hU hιU
  have hD' := commute hU' hιU'
  have hF := coneMap_differential e.map_δ e.homotopy
  have hG := coneMap_differential e'.map_δ e'.homotopy
  -- `G F G` is inverse to `F` on homology
  obtain ⟨G, hG'⟩ : ∃ G, G = coneMap g L ∘ₗ coneMap f K ∘ₗ coneMap g L := ⟨_, rfl⟩
  have hGd : ∀ w, G (differential δ' ι' w) = differential δ ι (G w) := fun w => by
    simp only [hG', LinearMap.comp_apply, hG, hF]
  have hGU : ∀ w, G (coneU U' w) = coneU U (G w) := fun w => by
    simp only [hG', LinearMap.comp_apply, coneMap_coneU e.map_U e.homotopy_U,
      coneMap_coneU e'.map_U e'.homotopy_U]
  have hGQ : ∀ w, G (coneQ B' w) = coneQ B (G w) := fun w => by
    simp only [hG', LinearMap.comp_apply, coneMap_coneQ]
  obtain ⟨Φ, hΦ⟩ := FloerAnalysis.PolynomialHomology.exists_map hD hD' (coneMap f K)
    (fun v hv => by rw [← hF, hv, map_zero]) (fun v => ⟨coneMap f K v, (hF v).symm⟩)
    fun v _ => by rw [coneMap_coneU e.map_U e.homotopy_U, sub_self]; exact zero_mem _
  obtain ⟨Ψ, hΨ⟩ := FloerAnalysis.PolynomialHomology.exists_map hD' hD G
    (fun v hv => by rw [← hGd, hv, map_zero]) (fun v => ⟨G v, (hGd v).symm⟩)
    fun v _ => by rw [hGU, sub_self]; exact zero_mem _
  have h₁ : Ψ ∘ₗ Φ = LinearMap.id := LinearMap.ext fun c => by
    obtain ⟨z, hz, rfl⟩ := exists_cycleClass_eq hD c
    rw [LinearMap.comp_apply, hΦ, hΨ, LinearMap.id_apply]
    refine cycleClass_eq hD ?_
    rw [hG']
    exact e.sub_coneMap_twice_mem_range hδ hιδ e'.homotopy hz
  have h₂ : Φ ∘ₗ Ψ = LinearMap.id := LinearMap.ext fun c => by
    obtain ⟨z, hz, rfl⟩ := exists_cycleClass_eq hD' c
    rw [LinearMap.comp_apply, hΨ, hΦ, LinearMap.id_apply]
    refine cycleClass_eq hD' ?_
    rw [hG']
    exact e'.sub_coneMap_twice_mem_range hδ' hιδ' e.homotopy hz
  refine ⟨LinearEquiv.ofLinearMap Φ Ψ h₂ h₁, fun v => ?_, fun k v => ⟨fun hv => ?_, fun hv => ?_⟩⟩
  · obtain ⟨z, hz, rfl⟩ := exists_cycleClass_eq hD v
    simp only [LinearEquiv.coe_ofLinearMap]
    rw [qMap_cycleClass, hΦ, hΦ, qMap_cycleClass]
    exact cycleClass_eq hD' (by rw [coneMap_coneQ, sub_self]; exact zero_mem _)
  · obtain ⟨z, hz, hzs, rfl⟩ := exists_of_mem_piece hD hv
    rw [LinearEquiv.coe_ofLinearMap, hΦ]
    exact cycleClass_mem_piece hD'
      (map_mem_supported (isHomogeneous_coneMap e.homogeneous e.homogeneous_homotopy) hzs)
  · rw [LinearEquiv.coe_ofLinearMap] at hv
    obtain ⟨z, hz, hzs, hvz⟩ := exists_of_mem_piece hD' hv
    rw [show v = Ψ (Φ v) from (LinearMap.congr_fun h₁ v).symm, ← hvz, hΨ]
    refine cycleClass_mem_piece hD ?_
    have hF' := isHomogeneous_coneMap e.homogeneous e.homogeneous_homotopy
    have hG'' := isHomogeneous_coneMap e'.homogeneous e'.homogeneous_homotopy
    have := map_mem_supported (isHomogeneous_comp (isHomogeneous_comp hG'' hF') hG'') hzs
    rw [hG']
    rwa [show k + s + (-s + s + -s) = k by ring] at this

/-- Homotopic maps `ι` give equivalent complexes with involutions. -/
theorem of_homotopic {K : Module.End (ZMod 2) (B →₀ ZMod 2)} {ι' : Module.End (ZMod 2) (B →₀ ZMod 2)}
    (hKU : ∀ v, K (U v) = U (K v)) (hK : ∀ v, ι v + ι' v = δ (K v) + K (δ v))
    (hKgr : IsHomogeneous gr gr 1 K) :
    IsInvolutiveEquivalence U δ ι gr U δ ι' gr 0 LinearMap.id LinearMap.id 0 0 K where
  map_U _ := rfl
  inv_U _ := rfl
  left_U v := by simp
  right_U v := by simp
  homotopy_U := hKU
  map_δ _ := rfl
  inv_δ _ := rfl
  left_inv v := by simp [ZModModule.add_self]
  right_inv v := by simp [ZModModule.add_self]
  homotopy := hK
  homogeneous := isHomogeneous_id gr
  homogeneous_inv := by rw [neg_zero]; exact isHomogeneous_id gr
  homogeneous_left _ _ hq := absurd hq (by simp)
  homogeneous_right _ _ hq := absurd hq (by simp)
  homogeneous_homotopy := hKgr

end IsInvolutiveEquivalence

end HeegaardFloer.Involutive
