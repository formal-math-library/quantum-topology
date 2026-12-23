/-
Transport of orientations through a linear map with a kernel.
-/
import Canon.Lemmas.InstantonFloer.BijectiveFraming
import Canon.Lemmas.InstantonFloer.TransportUnique

/-!
# Transport through a map with a kernel

An invertible linear map `D` plus a multiple `c` of the map `v ↦ q(v) D u` of rank one, where
`q(u) = 1`, is invertible unless `c = -1`.  Its determinant over that of `D` is `1 + c`, so
transport along such maps from `c = 0` to `c = -2` reverses the orientation.

## Main results

* `SingularInstanton.bijOn_add_rankOne`: these maps are invertible.
* `SingularInstanton.transportSign_add_rankOne`: transport along them.
-/

noncomputable section

namespace SingularInstanton

universe u v

variable {U : Type u} {T : Type v} [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T]
  {D : U → T} {U0 : Submodule ℝ U} {T0 : Submodule ℝ T} {Q0 : Set (U → ℝ)}

/-- A border without unknowns and equations frames an invertible map. -/
theorem isFraming_of_bijOn (hD : IsLinearMap ℝ fun v : U0 => D v) (hb : Set.BijOn D U0 T0)
    {e : Border U T} (he : e.m = 0 ∧ e.n = 0) : e.IsFraming D U0 T0 Q0 := by
  obtain ⟨m, n, ψ, Q, M⟩ := e
  obtain ⟨rfl, rfl⟩ : m = 0 ∧ n = 0 := he
  exact (isFraming_iff_of_bijOn hD hb (g := Fin.elim0) (fun j => j.elim0) (fun j => j.elim0)
    (fun j => j.elim0) ⟨fun _ _ => Subsingleton.elim _ _, fun _ _ => Subsingleton.elim _ _⟩).2
    (by simp)

variable (hD : IsLinearMap ℝ fun v : U0 => D v) (hb : Set.BijOn D U0 T0) {q : U → ℝ}
  (hq : IsLinearMap ℝ fun v : U0 => q v) {u : U} (hu : u ∈ U0) (hqu : q u = 1)
include hD hb hq hu hqu

/-- An invertible map plus the multiple `c` of the map `v ↦ q(v) D u` of rank one is invertible
unless `c = -1`. -/
theorem bijOn_add_rankOne {c : ℝ} (hc : 1 + c ≠ 0) {D' : U → T}
    (hD' : ∀ v ∈ U0, D' v = D v + (c * q v) • D u) : Set.BijOn D' U0 T0 := by
  have hl (v) (hv : v ∈ U0) (w) (hw : w ∈ U0) (a : ℝ) : D (v + a • w) = D v + a • D w := by
    have h1 := hD.map_add ⟨v, hv⟩ (a • ⟨w, hw⟩)
    rw [hD.map_smul] at h1
    exact h1
  have hl' (v) (hv : v ∈ U0) (w) (hw : w ∈ U0) (a : ℝ) : q (v + a • w) = q v + a * q w := by
    have h1 := hq.map_add ⟨v, hv⟩ (a • ⟨w, hw⟩)
    rw [hq.map_smul] at h1
    exact h1
  have h1 (v) (hv : v ∈ U0) : D' v = D (v + (c * q v) • u) := by rw [hD' v hv, hl v hv u hu]
  refine ⟨fun v hv => ?_, fun v hv w hw h => ?_, fun f hf => ?_⟩
  · rw [h1 v hv]
    exact hb.mapsTo (U0.add_mem hv (U0.smul_mem _ hu))
  · rw [h1 v hv, h1 w hw] at h
    have h2 := hb.injOn (U0.add_mem hv (U0.smul_mem _ hu)) (U0.add_mem hw (U0.smul_mem _ hu)) h
    have h3 := congrArg q h2
    rw [hl' v hv u hu, hl' w hw u hu, hqu, mul_one, mul_one] at h3
    have h4 : q v = q w := mul_left_cancel₀ hc (by linarith)
    rw [h4] at h2
    exact add_right_cancel h2
  · obtain ⟨v, hv, rfl⟩ := hb.surjOn hf
    have h2 : v + (-(c * q v / (1 + c))) • u ∈ U0 := U0.add_mem hv (U0.smul_mem _ hu)
    refine ⟨_, h2, ?_⟩
    rw [h1 _ h2, hl' v hv u hu, hqu, add_assoc, ← add_smul]
    congr 1
    have h3 : -(c * q v / (1 + c)) + c * (q v + -(c * q v / (1 + c)) * 1) = 0 := by
      field_simp
      ring
    rw [h3, zero_smul, add_zero]

/-- **Transport through a map with a kernel.**  The maps `D v - 2 r q(v) D u`, `0 ≤ r ≤ 1`, where
`q(u) = 1`, are invertible except for `r = 1 / 2`, and transport along them reverses the
orientation. -/
theorem transportSign_add_rankOne (hqQ : q ∈ Q0) {D' : ℝ → U → T}
    (hD' : ∀ r, ∀ v ∈ U0, D' r v = D v + (-2 * r * q v) • D u) {e : Border U T}
    (he : e.m = 0 ∧ e.n = 0) : TransportSign D' (U0 : Set U) T0 Q0 e e (-1) := by
  have hl (v) (hv : v ∈ U0) (w) (hw : w ∈ U0) (a : ℝ) : D (v + a • w) = D v + a • D w := by
    have h1 := hD.map_add ⟨v, hv⟩ (a • ⟨w, hw⟩)
    rw [hD.map_smul] at h1
    exact h1
  have hl' (v) (hv : v ∈ U0) (w) (hw : w ∈ U0) (a : ℝ) : q (v + a • w) = q v + a * q w := by
    have h1 := hq.map_add ⟨v, hv⟩ (a • ⟨w, hw⟩)
    rw [hq.map_smul] at h1
    exact h1
  have hlin (r : ℝ) : IsLinearMap ℝ fun v : U0 => D' r v :=
    { map_add := fun v w => by
        have h1 := hD.map_add v w
        have h2 := hq.map_add v w
        rw [hD' r _ (v + w).2, hD' r _ v.2, hD' r _ w.2, h1, h2]
        module
      map_smul := fun c v => by
        have h1 := hD.map_smul c v
        have h2 := hq.map_smul c v
        rw [hD' r _ (c • v).2, hD' r _ v.2, h1, h2, smul_eq_mul]
        module }
  let G : Border U T := ⟨1, 1, fun _ => D u, fun v _ => q v, 0⟩
  have hsol (r : ℝ) (v₀) (hv₀ : v₀ ∈ U0) (y : Fin 1 → ℝ) (x : U × (Fin 1 → ℝ)) :
      x.1 ∈ U0 ∧ Border.extend (D' r) G.ψ G.Q G.M x = (D v₀, y) ↔
        x = (v₀ + (y 0 - q v₀) • u, fun _ => q v₀ - y 0 + 2 * r * y 0) := by
    obtain ⟨v, p⟩ := x
    have e1 : Border.extend (D' r) G.ψ G.Q G.M (v, p) = (D' r v + p 0 • D u, fun _ => q v) := by
      refine Prod.ext ?_ (funext fun i => ?_)
      · simp [Border.extend, G, Border.ψ]
      · simp [Border.extend, G, Border.Q, Border.M]
    rw [e1, Prod.mk.injEq, Prod.mk.injEq]
    constructor
    · rintro ⟨hv, h1, h2⟩
      obtain rfl : y = fun _ => q v := h2.symm
      have h3 : D (v + (-2 * r * q v + p 0) • u) = D v₀ := by
        rw [hl v hv u hu, ← h1, hD' r v hv]
        module
      have h4 := hb.injOn (U0.add_mem hv (U0.smul_mem _ hu)) hv₀ h3
      have h5 := congrArg q h4
      rw [hl' v hv u hu, hqu, mul_one] at h5
      refine ⟨?_, funext fun i => ?_⟩
      · rw [← h5, ← h4]
        module
      · rw [Subsingleton.elim i 0]
        linarith
    · rintro ⟨rfl, rfl⟩
      have h1 : v₀ + (y 0 - q v₀) • u ∈ U0 := U0.add_mem hv₀ (U0.smul_mem _ hu)
      have h2 : q (v₀ + (y 0 - q v₀) • u) = y 0 := by
        rw [hl' _ hv₀ u hu, hqu]
        ring
      refine ⟨h1, ?_, funext fun i => ?_⟩
      · rw [hD' r _ h1, h2, hl _ hv₀ u hu]
        module
      · rw [h2, Subsingleton.elim i 0]
  have hG (r : ℝ) : G.IsFraming (D' r) U0 T0 Q0 := by
    refine ⟨fun _ => hb.mapsTo hu, fun _ => hqQ, fun v hv w hw => funext fun _ => ?_,
      fun c v hv => funext fun _ => ?_, fun f hf y => ?_⟩
    · exact hq.map_add ⟨v, hv⟩ ⟨w, hw⟩
    · exact hq.map_smul c ⟨v, hv⟩
    · obtain ⟨v₀, hv₀, rfl⟩ := hb.surjOn hf
      exact ⟨_, (hsol r v₀ hv₀ y _).2 rfl, fun x hx => (hsol r v₀ hv₀ y x).1 hx⟩
  have hsign (c : ℝ) (r : ℝ) (hc : c = -2 * r) (h1 : 1 + c ≠ 0) :
      relSign (D' r) (U0 : Set U) T0 Q0 G e = (SignType.sign (-(1 + c)⁻¹) : ℤ) := by
    have hb' := bijOn_add_rankOne hD hb hq hu hqu h1 fun v hv => (hD' r v hv).trans (by rw [hc])
    have h2 := relSign_of_bijOn (Q0 := Q0) (hlin r) hb' (k := 1) (ψ := fun _ => D u)
      (Q := fun v _ => q v) (M := 0) (g := fun _ => (1 + c)⁻¹ • u) (fun _ => U0.smul_mem _ hu)
      (fun _ => ?_) (fun _ => hqQ) ⟨fun v w => funext fun _ => hq.map_add v w,
        fun c v => funext fun _ => hq.map_smul c v⟩ (isFraming_of_bijOn (hlin r) hb' he) he
    · refine h2.trans ?_
      have h3 : q ((1 + c)⁻¹ • u) = (1 + c)⁻¹ := by
        have := hq.map_smul (1 + c)⁻¹ ⟨u, hu⟩
        simpa [hqu] using this
      simp [h3]
    · have h3 : q ((1 + c)⁻¹ • u) = (1 + c)⁻¹ := by
        have := hq.map_smul (1 + c)⁻¹ ⟨u, hu⟩
        simpa [hqu] using this
      have h4 : D ((1 + c)⁻¹ • u) = (1 + c)⁻¹ • D u := hD.map_smul (1 + c)⁻¹ ⟨u, hu⟩
      rw [hD' r _ (U0.smul_mem _ hu), h3, h4, ← hc, ← add_smul]
      rw [show (1 + c)⁻¹ + c * (1 + c)⁻¹ = 1 by field_simp, one_smul]
  refine ⟨fun r _ => IsLinearOn.of_isLinearMap (hlin r), 0, ![0, 1], fun _ => G, rfl, rfl,
    Fin.strictMono_iff_lt_succ.2 fun i => by fin_cases i; simp, fun _ r _ => hG r,
    fun _ f hf y => ?_, ?_⟩
  · obtain ⟨v₀, hv₀, rfl⟩ := hb.surjOn hf
    have h1 (r : ℝ) : Border.solve (D' r) U0 G.ψ G.Q G.M (D v₀, y) =
        (v₀ + (y 0 - q v₀) • u, fun _ => q v₀ - y 0 + 2 * r * y 0) :=
      Border.solve_eq ((hG r).2.2.2.2 _ (hb.mapsTo hv₀) y) ((hsol r v₀ hv₀ y _).2 rfl)
    refine ⟨?_, fun q' _ => ?_⟩
    · simp only [h1]
      exact continuousOn_pi.2 fun _ => by fun_prop
    · simp only [h1]
      exact continuousOn_const
  · have h0 := hsign 0 0 (by norm_num) (by norm_num)
    have h1 := hsign (-2) 1 (by norm_num) (by norm_num)
    rw [relSign_comm (hlin 0), h0, h1]
    simp

end SingularInstanton
