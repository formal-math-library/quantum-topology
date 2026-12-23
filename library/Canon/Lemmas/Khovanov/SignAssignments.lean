import Canon.Topology.Knot.Khovanov.Basic
import Canon.Lemmas.Khovanov.OneCrossingCube
import Mathlib.Data.Fintype.EquivFin

/-!
# Sign assignments on a cube

A sign assignment gives the two ways around every square opposite signs. With one, commuting edge
maps make a differential; there is one on every finite cube, and any two give isomorphic
complexes.

* `Khovanov.IsSignAssignment.exists_gauge`: two assignments differ by signs at the vertices.
* `Khovanov.differential_comp_differential_eq_zero`: the signed commuting cube is a complex.
* `Khovanov.IsSignAssignment.exists_differential_equiv`: the choice does not matter.
-/

open scoped TensorProduct DirectSum
open Function (update)

noncomputable section

universe u

namespace Khovanov

variable {X : Type u} [DecidableEq X]

/-- Around every square the products of the two signs are opposite. -/
abbrev IsSignAssignment (s : (X → Bool) → X → ℤˣ) : Prop :=
  ∀ J x y, x ≠ y → J x = false → J y = false →
    s J x * s (update J x true) y = -(s J y * s (update J y true) x)

/-- On a finite cube there is a sign assignment: minus one to the number of coordinates at `1`
before the one that changes. -/
theorem exists_isSignAssignment [Fintype X] :
    ∃ s : (X → Bool) → X → ℤˣ, IsSignAssignment s := by
  let e := Fintype.equivFin X
  let n : (X → Bool) → X → ℕ := fun J x =>
    (Finset.univ.filter fun z => e z < e x ∧ J z = true).card
  refine ⟨fun J x => (-1) ^ n J x, fun J x y hxy hx hy => ?_⟩
  have key : ∀ a b : X, J a = false → a ≠ b →
      n (update J a true) b = n J b + if e a < e b then 1 else 0 := by
    intro a b ha hab
    split_ifs with h
    · have : (Finset.univ.filter fun z => e z < e b ∧ update J a true z = true) =
          insert a (Finset.univ.filter fun z => e z < e b ∧ J z = true) := by
        ext z
        rcases eq_or_ne z a with rfl | hz <;> simp [*]
      show Finset.card _ = _
      rw [this, Finset.card_insert_of_notMem (by simp [ha])]
    · rw [add_zero]
      refine congrArg Finset.card (Finset.filter_congr fun z _ => ?_)
      rcases eq_or_ne z a with rfl | hz <;> simp [*]
  show (-1 : ℤˣ) ^ n J x * (-1) ^ n (update J x true) y =
    -((-1) ^ n J y * (-1) ^ n (update J y true) x)
  rw [key x y hx hxy, key y x hy hxy.symm]
  rcases lt_trichotomy (e x) (e y) with h | h | h
  · simp [h, h.not_gt, pow_succ, mul_comm]
  · exact absurd (e.injective h) hxy
  · simp [h, h.not_gt, pow_succ, mul_comm]

/-- Two sign assignments differ by a sign at every vertex. -/
theorem IsSignAssignment.exists_gauge [Fintype X] {s s' : (X → Bool) → X → ℤˣ}
    (hs : IsSignAssignment s) (hs' : IsSignAssignment s') :
    ∃ ε : (X → Bool) → ℤˣ, ∀ J x, J x = false →
      ε (update J x true) * s J x = ε J * s' J x := by
  suffices h : ∀ S : Finset X, ∃ ε : (X → Bool) → ℤˣ, ∀ J x, x ∈ S → J x = false →
      ε (update J x true) = s J x * s' J x * ε J by
    obtain ⟨ε, hε⟩ := h Finset.univ
    refine ⟨ε, fun J x hx => ?_⟩
    rw [hε J x (Finset.mem_univ x) hx, mul_right_comm, mul_right_comm (s J x), Int.units_mul_self,
      one_mul, mul_comm]
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨1, by simp⟩
  | @insert a S ha ih =>
    obtain ⟨ε, hε⟩ := ih
    refine ⟨fun J => if J a then s (update J a false) a * s' (update J a false) a *
      ε (update J a false) else ε J, fun J x hx hJ => ?_⟩
    rcases Finset.mem_insert.1 hx with rfl | hx
    · have : update J x false = J := by rw [← hJ, Function.update_eq_self]
      simp [hJ, this]
    · have hxa : x ≠ a := fun e => ha (e ▸ hx)
      by_cases hJa : J a = true
      · obtain ⟨K, hK, rfl⟩ : ∃ K, K a = false ∧ update K a true = J :=
          ⟨update J a false, by simp, by rw [Function.update_idem, ← hJa, Function.update_eq_self]⟩
        have hKx : K x = false := by simpa [hxa] using hJ
        have e₁ : update (update K a true) a false = K := by
          rw [Function.update_idem, ← hK, Function.update_eq_self]
        have e₂ : update (update (update K a true) x true) a false = update K x true := by
          rw [Function.update_comm hxa.symm, Function.update_idem]
          rw [← hK, Function.update_eq_self_iff.2]
          rw [Function.update_of_ne hxa.symm]
        simp only [Function.update_self, Function.update_of_ne hxa.symm, if_true, e₁, e₂,
          hε K x hx hKx]
        have h₁ := hs K x a hxa hKx hK
        have h₂ := hs' K x a hxa hKx hK
        calc s (update K x true) a * s' (update K x true) a * (s K x * s' K x * ε K)
            = (s K x * s (update K x true) a) * (s' K x * s' (update K x true) a) * ε K := by
              ac_rfl
          _ = (s K a * s (update K a true) x) * (s' K a * s' (update K a true) x) * ε K := by
              rw [h₁, h₂, neg_mul_neg]
          _ = s (update K a true) x * s' (update K a true) x * (s K a * s' K a * ε K) := by
              ac_rfl
      · simp only [Function.update_of_ne hxa.symm, hJa, Bool.false_eq_true, if_false]
        exact hε J x hx hJ

variable {R : Type u} [CommRing R] [Fintype X] {res : (X → Bool) → Set (ℝ × ℝ)}
  {edge : ∀ J x, J x = false →
    CubeModule R res J →ₗ[R] CubeModule R res (update J x true)}

/-- Edge maps that commute on every square, signed so that every square anticommutes, square to
zero. -/
theorem differential_comp_differential_eq_zero {s : (X → Bool) → X → ℤˣ} (hs : IsSignAssignment s)
    (he : ∀ J x y (hxy : x ≠ y) (hx : J x = false) (hy : J y = false) (v : CubeModule R res J),
      (⟨_, edge (update J x true) y (by simp [hxy.symm, hy]) (edge J x hx v)⟩ :
        Σ J' : X → Bool, CubeModule R res J') =
      ⟨_, edge (update J y true) x (by simp [hxy, hx]) (edge J y hy v)⟩) (o i : ℤ) :
    differential R edge s o (i + 1) ∘ₗ differential R edge s o i = 0 := by
  classical
  refine DirectSum.linearMap_ext R fun J => LinearMap.ext fun v => ?_
  let put : (Σ J' : X → Bool, CubeModule R res J') → ChainGroup R res o (i + 1 + 1) := fun p =>
    if h : ((Finset.univ.filter fun z => p.1 z = true).card : ℤ) - o = i + 1 + 1 then
      DirectSum.lof R _ (fun J' : Vertex X o (i + 1 + 1) => CubeModule R res J'.1) ⟨p.1, h⟩ p.2
    else 0
  let T : X → X → ChainGroup R res o (i + 1 + 1) := fun x y =>
    if h : J.1 x = false ∧ update J.1 x true y = false then
      (((s J.1 x * s (update J.1 x true) y : ℤˣ) : ℤ) : R) •
        put ⟨_, edge (update J.1 x true) y h.2 (edge J.1 x h.1 v)⟩
    else 0
  have expand : differential R edge s o (i + 1) (differential R edge s o i
      (DirectSum.lof R _ (fun J => CubeModule R res J.1) J v)) = ∑ x, ∑ y, T x y := by
    rw [differential_lof, map_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : J.1 x = false
    · rw [dif_pos hx, ← Int.cast_smul_eq_zsmul R, map_smul, differential_lof, Finset.smul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases hy : update J.1 x true y = false
      · have hm := card_update_sub (⟨update J.1 x true, card_update_sub J hx⟩ :
          Vertex X o (i + 1)) (x := y) hy
        simp only [T, put, dif_pos hy, dif_pos (And.intro hx hy), dif_pos hm, Units.val_mul,
          Int.cast_mul, mul_smul, ← Int.cast_smul_eq_zsmul R]
      · simp [T, hy]
    · rw [dif_neg hx, map_zero]
      exact (Finset.sum_eq_zero fun y _ => dif_neg fun h => hx h.1).symm
  simp only [LinearMap.comp_apply, LinearMap.zero_apply]
  rw [expand, ← Fintype.sum_prod_type']
  refine Finset.sum_involution (fun p _ => (p.2, p.1)) (fun p _ => ?_) (fun p _ hp e => hp ?_)
    (fun _ _ => Finset.mem_univ _) fun _ _ => rfl
  · obtain ⟨x, y⟩ := p
    rcases eq_or_ne x y with rfl | hxy
    · simp [T]
    · by_cases h : J.1 x = false ∧ J.1 y = false
      · simp only [T, Function.update_of_ne hxy, Function.update_of_ne hxy.symm, dif_pos h,
          dif_pos h.symm]
        rw [he J.1 x y hxy h.1 h.2 v, hs J.1 x y hxy h.1 h.2, Units.val_neg, Int.cast_neg, ← add_smul,
          neg_add_cancel, zero_smul]
      · simp [T, hxy, hxy.symm, h, and_comm]
  · obtain ⟨x, y⟩ := p
    obtain rfl : y = x := congrArg Prod.fst e
    simp [T]

/-- **The choice of signs is harmless.** Two sign assignments give isomorphic complexes. -/
theorem IsSignAssignment.exists_differential_equiv {s s' : (X → Bool) → X → ℤˣ}
    (hs : IsSignAssignment s) (hs' : IsSignAssignment s') (o : ℤ) :
    ∃ Φ : ∀ i, ChainGroup R res o i ≃ₗ[R] ChainGroup R res o i,
      ∀ i v, Φ (i + 1) (differential R edge s o i v) = differential R edge s' o i (Φ i v) := by
  classical
  obtain ⟨ε, hε⟩ := hs.exists_gauge hs'
  let φ : ∀ i, ChainGroup R res o i →ₗ[R] ChainGroup R res o i := fun i =>
    DirectSum.toModule R _ _ fun J =>
      ((ε J.1 : ℤ) : R) • DirectSum.lof R _ (fun J => CubeModule R res J.1) J
  have hφ : ∀ i J w, φ i (DirectSum.lof R _ (fun J : Vertex X o i => CubeModule R res J.1) J w) =
      ((ε J.1 : ℤ) : R) • DirectSum.lof R _ (fun J : Vertex X o i => CubeModule R res J.1) J w :=
    fun i J w => by rw [DirectSum.toModule_lof, LinearMap.smul_apply]
  have inv : ∀ i, φ i ∘ₗ φ i = LinearMap.id := fun i =>
    DirectSum.linearMap_ext R fun J => LinearMap.ext fun w => by
      simp only [LinearMap.comp_apply, LinearMap.id_apply]
      rw [hφ, map_smul, hφ, smul_smul, ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self,
        Units.val_one, Int.cast_one, one_smul]
  refine ⟨fun i => LinearEquiv.ofLinearMap (φ i) (φ i) (inv i) (inv i), fun i v => ?_⟩
  revert v
  refine LinearMap.congr_fun (f := φ (i + 1) ∘ₗ differential R edge s o i)
    (g := differential R edge s' o i ∘ₗ φ i) (DirectSum.linearMap_ext R fun J => ?_)
  refine LinearMap.ext fun w => ?_
  simp only [LinearMap.comp_apply]
  rw [differential_lof, map_sum, hφ, map_smul, differential_lof, Finset.smul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h : J.1 x = false
  · rw [dif_pos h, dif_pos h, ← Int.cast_smul_eq_zsmul R, ← Int.cast_smul_eq_zsmul R, map_smul,
      hφ, smul_smul, smul_smul, ← Int.cast_mul, ← Int.cast_mul, ← Units.val_mul, ← Units.val_mul,
      mul_comm (s J.1 x), hε J.1 x h]
  · simp [h]

end Khovanov
