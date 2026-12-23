/-
The count of crossings of a collar, normalised on the cut.
-/
import Canon.Lemmas.Covering.Existence
import Canon.Lemmas.Covering.TransportLifts
import Canon.Lemmas.FundamentalGroup.VanKampenCollarInt

/-!
# The count of crossings as a path transport

The count of crossings of a two-sided collar is made a path transport that on every path of the
collar, wherever it starts and ends, is the difference of the sides of its ends, the height `0`
belonging to the negative side.  So functions which off the cut are locally constant and on the
collar are a constant less the side are potentials.

## Main definitions

* `VanKampen.collarSide`: `1` at positive heights and `0` at the others.
* `VanKampen.IsSideTransport`: the property of the transport.

## Main results

* `VanKampen.exists_isSideTransport`: the transport exists, bijective on loops.
* `VanKampen.IsSideTransport.map_eq_of_sides`: potentials from sides.
-/

open Set Topology unitInterval Multiplicative

namespace VanKampen

universe u

variable {X : Type u} {B : Type*} [TopologicalSpace X] [TopologicalSpace B] {Φ : B × ℝ → X}
  {U : Set X}

/-- `1` at positive heights and `0` at the others. -/
noncomputable def collarSide (r : ℝ) : ℤ := if 0 < r then 1 else 0

/-- The side of a positive height. -/
theorem collarSide_of_pos {r : ℝ} (h : 0 < r) : collarSide r = 1 := if_pos h

/-- The side of a height that is not positive. -/
theorem collarSide_of_nonpos {r : ℝ} (h : r ≤ 0) : collarSide r = 0 := if_neg (not_lt.2 h)

/-- A transport that is trivial off the cut and counts the sides on the collar. -/
structure IsSideTransport (Φ : B × ℝ → X) (U : Set X) (τ : PathTransport X (Multiplicative ℤ)) :
    Prop where
  /-- A path off the cut has trivial count. -/
  map_of_mem : ∀ {a b : X} (p : Path a b), (∀ t, p t ∈ U) → τ.toFun p = 1
  /-- A path of the collar counts the sides of its ends. -/
  map_collar : ∀ {a b : X} {z z' : B × ℝ} (p : Path a b) (γ : Path z z'),
    (∀ t, Φ (γ t) = p t) → τ.toFun p = ofAdd (collarSide z.2 - collarSide z'.2)

/-- **The count of crossings is a transport of this kind**, bijective on loops. -/
theorem exists_isSideTransport [PathConnectedSpace B] (hΦ : IsOpenEmbedding Φ) (hU : IsOpen U)
    (hcut : Uᶜ = Φ '' {z : B × ℝ | z.2 = 0}) (hUs : IsSimplyConnected U) :
    ∃ τ : PathTransport X (Multiplicative ℤ), IsSideTransport Φ U τ ∧
      (∀ x (l : Path x x), τ.toFun l = 1 → l.Homotopic (Path.refl x)) ∧
      ∀ x n, ∃ l : Path x x, τ.toFun l = n := by
  classical
  obtain ⟨Θ, hm, hh, hU1, hv, hinj, hsurj⟩ := exists_crossingCount hΦ hU hcut hUs
  let φ : X → Multiplicative ℤ := fun x =>
    if h : ∃ b, Φ (b, 0) = x then
      Θ _ _ ((vertPath h.choose 1 0).map hΦ.continuous) * (ofAdd (1 : ℤ))⁻¹
    else 1
  have hφU : ∀ x ∈ U, φ x = 1 := fun x hx => dif_neg fun ⟨b, hb⟩ =>
    (apply_mem_iff_of_cut hΦ hcut (b, 0)).1 (hb ▸ hx) rfl
  have hφ0 : ∀ b, φ (Φ (b, 0)) =
      Θ _ _ ((vertPath b 1 0).map hΦ.continuous) * (ofAdd (1 : ℤ))⁻¹ := fun b => by
    have h : ∃ b', Φ (b', 0) = Φ (b, 0) := ⟨b, rfl⟩
    simp only [φ, dif_pos h]
    have key : ∀ c, c = b → Θ _ _ ((vertPath c 1 0).map hΦ.continuous) =
        Θ _ _ ((vertPath b 1 0).map hΦ.continuous) := fun c e => by subst e; rfl
    rw [key _ (congrArg Prod.fst (hΦ.injective h.choose_spec))]
  let τ : PathTransport X (Multiplicative ℤ) :=
    { toFun := fun {a b} p => φ a * Θ a b p * (φ b)⁻¹
      map_trans := fun {a b c} p q => by
        rw [hm]
        simp only [mul_assoc, inv_mul_cancel_left]
      map_homotopic := fun {a b p q} h => by rw [hh p q h] }
  have hτU : ∀ {a b : X} (p : Path a b), (∀ t, p t ∈ U) → τ.toFun p = 1 := fun {a b} p hp => by
    show φ a * Θ a b p * (φ b)⁻¹ = 1
    rw [hU1 p hp, hφU a (by simpa using hp 0), hφU b (by simpa using hp 1), inv_one, mul_one,
      mul_one]
  let Ξ : ∀ y y' : B × ℝ, Path y y' → Multiplicative ℤ :=
    fun y y' γ => τ.toFun (γ.map hΦ.continuous)
  have hΞm : ∀ {y y' y'' : B × ℝ} (p : Path y y') (q : Path y' y''),
      Ξ _ _ (p.trans q) = Ξ _ _ p * Ξ _ _ q := fun p q => by
    simp only [Ξ, Path.map_trans, τ.map_trans]
  have hΞh : ∀ {y y' : B × ℝ} (p q : Path y y'), p.Homotopic q → Ξ _ _ p = Ξ _ _ q :=
    fun p q h => τ.map_homotopic (h.map ⟨Φ, hΦ.continuous⟩)
  have hmem : ∀ z : B × ℝ, z.2 ≠ 0 → Φ z ∈ U := fun z hz =>
    (apply_mem_iff_of_cut hΦ hcut z).2 hz
  have hvert : ∀ b r, Ξ _ _ (vertPath b 1 r) = ofAdd (1 - collarSide r) := by
    intro b r
    rcases lt_trichotomy r 0 with h | rfl | h
    · rw [strip_vert hΞm hΞh b 1 (-1) r, collarSide_of_nonpos h.le]
      have e : Ξ _ _ (vertPath b (-1) r) = 1 := hτU _ fun t =>
        hmem _ (ne_of_lt (vertPath_mem_neg b (by norm_num) h t))
      have e1 : φ (Φ (b, 1)) = 1 := hφU _ (hmem _ one_ne_zero)
      have e2 : φ (Φ (b, -1)) = 1 := hφU _ (hmem _ (neg_ne_zero.2 one_ne_zero))
      rw [e, mul_one]
      show φ _ * Θ _ _ _ * (φ _)⁻¹ = _
      rw [e1, e2, hv, one_mul, inv_one, mul_one, sub_zero]
    · rw [collarSide_of_nonpos le_rfl, sub_zero]
      have e1 : φ (Φ (b, 1)) = 1 := hφU _ (hmem _ one_ne_zero)
      show φ _ * Θ _ _ _ * (φ _)⁻¹ = _
      rw [e1, one_mul, hφ0, mul_inv_rev, inv_inv, mul_comm (ofAdd (1 : ℤ)), mul_inv_cancel_left]
    · rw [collarSide_of_pos h, sub_self, ofAdd_zero]
      exact hτU _ fun t => hmem _ (ne_of_gt (vertPath_mem_pos b one_pos h t))
  refine ⟨τ, ⟨hτU, fun {a b z z'} p γ hγ => ?_⟩, fun x l hl => hinj x l ?_, fun x n => ?_⟩
  · obtain rfl : Φ z = a := by simpa using hγ 0
    obtain rfl : Φ z' = b := by simpa using hγ 1
    have hp : p = γ.map hΦ.continuous := Path.ext (funext fun t => (hγ t).symm)
    have hsp := strip_path hΞm hΞh γ
    have hlev : Ξ _ _ (levelPath 1 (γ.map continuous_fst)) = 1 :=
      hτU _ fun t => hmem _ one_ne_zero
    rw [hlev, one_mul, hvert, hvert] at hsp
    rw [hp, show τ.toFun (γ.map hΦ.continuous) = Ξ _ _ γ from rfl,
      eq_inv_mul_of_mul_eq hsp, ← ofAdd_neg, ← ofAdd_add]
    congr 1
    ring
  · have h : φ x * Θ x x l * (φ x)⁻¹ = 1 := hl
    rwa [mul_right_comm, mul_inv_cancel, one_mul] at h
  · obtain ⟨l, hl⟩ := hsurj x n
    exact ⟨l, by
      show φ x * Θ x x l * (φ x)⁻¹ = n
      rw [mul_right_comm, mul_inv_cancel, one_mul, hl]⟩

/-- **Potentials from sides**: locally constant off the cut, a constant less the side on the
collar. -/
theorem IsSideTransport.map_eq_of_sides {τ : PathTransport X (Multiplicative ℤ)}
    (hτ : IsSideTransport Φ U τ) (hΦ : IsOpenEmbedding Φ) {A : Type u} [TopologicalSpace A]
    {f : A → X} (hf : Continuous f) {n : A → ℤ}
    (h : ∀ a, ∃ V ∈ 𝓝 a, (∀ a' ∈ V, f a' ∈ U ∧ n a' = n a) ∨
      ∃ c : ℤ, ∀ a' ∈ V, ∃ z, Φ z = f a' ∧ n a' = c - collarSide z.2)
    {a a' : A} (α : Path a a') : τ.toFun (α.map hf) = (ofAdd (n a))⁻¹ * ofAdd (n a') := by
  refine τ.map_eq_of_local hf (ℓ := fun a => ofAdd (n a)) (fun a₀ => ?_) α
  obtain ⟨V, hV, hV'⟩ := h a₀
  refine ⟨V, hV, fun a₁ a₂ β hβ => ?_⟩
  rcases hV' with hU | ⟨c, hc⟩
  · rw [hτ.map_of_mem (β.map hf) fun t => (hU _ (hβ t)).1, eq_inv_mul_iff_mul_eq, mul_one,
      (hU a₁ (by simpa using hβ 0)).2, (hU a₂ (by simpa using hβ 1)).2]
  · obtain ⟨z, hz, hn⟩ := hc a₁ (by simpa using hβ 0)
    obtain ⟨z', hz', hn'⟩ := hc a₂ (by simpa using hβ 1)
    have hp : ∀ t, (β.map hf) t ∈ range Φ := fun t => ⟨_, (hc _ (hβ t)).choose_spec.1⟩
    rw [hτ.map_collar (β.map hf) (coordPath hΦ (β.map hf) hp) (apply_coordPath hΦ _ hp),
      ← ofAdd_neg, ← ofAdd_add,
      hΦ.injective ((apply_toHomeomorph_symm hΦ ⟨f a₁, by simpa using hp 0⟩).trans hz.symm),
      hΦ.injective ((apply_toHomeomorph_symm hΦ ⟨f a₂, by simpa using hp 1⟩).trans hz'.symm),
      hn, hn']
    congr 1
    ring

end VanKampen
