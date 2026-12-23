/-
Relative signs of framings without a matrix.
-/
import Canon.Lemmas.FloerApplications.Taubes.FramingAlgebra
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.ChangeUnknowns
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.DualPairs

/-!
# Comparison of framings

A framing followed by equations without unknowns is a framing on the subspace where these equations
hold, with the same relative signs.  Framings with the same equations are compared by the matrix of
the coefficients of their vectors, and framings with different equations by framings with both.

## Main results

* `KnotContact.relSign_append_eq_restrict`: equations without unknowns.
* `KnotContact.exists_coefficients`, `KnotContact.relSign_eq_sign_det`: the same equations.
* `KnotContact.relSign_eq_mul_of_dual`: different equations.
-/

open FarFloer.Taubes FloerAnalysis.Orientation SingularInstanton

noncomputable section

namespace KnotContact

variable {U T : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T]
  {U0 K : Submodule ℝ U} {T0 : Submodule ℝ T} {Q0 : Set (U → ℝ)} {D : U → T}

section Restrict

variable {f g c : Border U T}

/-- On the subspace where further equations hold, the solutions of a border are those of the border
followed by these equations. -/
theorem extend_append_eq_iff (hK : ∀ u, u ∈ K ↔ u ∈ U0 ∧ c.Q u = 0) {μ ν : ℕ} {ψ : Fin μ → T}
    {Q : U → Fin ν → ℝ} {M : Matrix (Fin ν) (Fin μ) ℝ} {w : T} {y : Fin ν → ℝ} (u : U)
    (p : Fin μ → ℝ) :
    let b := Border.append ⟨μ, ν, ψ, Q, M⟩ c
    (u ∈ U0 ∧ Border.extend D b.ψ b.Q b.M (u, (Fin.append p 0 : Fin (μ + c.m) → ℝ)) =
      (w, (Fin.append y 0 : Fin (ν + c.n) → ℝ))) ↔
        u ∈ K ∧ Border.extend D ψ Q M (u, p) = (w, y) := by
  obtain ⟨m', n', φ, R, N⟩ := c
  change ∀ u, u ∈ K ↔ u ∈ U0 ∧ R u = 0 at hK
  have e1 : (Matrix.of fun i j => Fin.addCases (fun i₁ => Fin.addCases (M i₁) 0 j)
      (fun i₂ => Fin.addCases 0 (N i₂) j) i : Matrix (Fin (ν + n')) (Fin (μ + m')) ℝ).mulVec
        (Fin.append p 0) = Fin.append (M.mulVec p) 0 := by
    funext i
    induction i using Fin.addCases <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_add]
  have e2 : Fin.append (Q u) (R u) + Fin.append (M.mulVec p) 0 = Fin.append y 0 ↔
      Q u + M.mulVec p = y ∧ R u = 0 := by
    refine ⟨fun h => ⟨funext fun i => ?_, funext fun i => ?_⟩, ?_⟩
    · simpa using congrFun h (Fin.castAdd n' i)
    · simpa using congrFun h (Fin.natAdd ν i)
    · rintro ⟨rfl, h⟩
      funext i
      induction i using Fin.addCases <;> simp [h]
  change (u ∈ U0 ∧ (D u + ∑ j, (Fin.append p 0 : Fin (μ + m') → ℝ) j • (Fin.append ψ φ) j,
    Fin.append (Q u) (R u) + (Matrix.of fun i j => Fin.addCases (fun i₁ => Fin.addCases (M i₁) 0 j)
      (fun i₂ => Fin.addCases 0 (N i₂) j) i : Matrix (Fin (ν + n')) (Fin (μ + m')) ℝ).mulVec
        (Fin.append p 0)) = (w, Fin.append y 0)) ↔ _
  rw [hK, e1, Prod.mk.injEq, e2, Border.extend, Prod.mk.injEq, Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right, Pi.zero_apply, zero_smul, Finset.sum_const_zero,
    add_zero]
  tauto

/-- The solution on the subspace where equations without unknowns hold. -/
theorem existsUnique_of_append (hc : c.m = 0) (hK : ∀ u, u ∈ K ↔ u ∈ U0 ∧ c.Q u = 0) {μ ν : ℕ}
    {ψ : Fin μ → T} {Q : U → Fin ν → ℝ} {M : Matrix (Fin ν) (Fin μ) ℝ} {w : T} {y : Fin ν → ℝ}
    (h : let b := Border.append ⟨μ, ν, ψ, Q, M⟩ c
      ∃! x : U × (Fin (μ + c.m) → ℝ), x.1 ∈ U0 ∧ Border.extend D b.ψ b.Q b.M x =
        (w, (Fin.append y 0 : Fin (ν + c.n) → ℝ))) :
    ∃! x : U × (Fin μ → ℝ), x.1 ∈ K ∧ Border.extend D ψ Q M x = (w, y) := by
  have key := extend_append_eq_iff (D := D) (ψ := ψ) (Q := Q) (M := M) (w := w) (y := y) hK
  obtain ⟨⟨u, q⟩, hu, huniq⟩ := h
  have hq (q : Fin (μ + c.m) → ℝ) : q = Fin.append (fun i => q (Fin.castAdd c.m i)) 0 := by
    funext i
    induction i using Fin.addCases with
    | left i => simp
    | right i => exact (Fin.cast hc i).elim0
  refine ⟨(u, fun i => q (Fin.castAdd c.m i)), (key _ _).1 (by rw [← hq]; exact hu), ?_⟩
  rintro ⟨v, p⟩ hv
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (huniq _ ((key v p).2 hv))
  simp

theorem solve_append (hc : c.m = 0) (hK : ∀ u, u ∈ K ↔ u ∈ U0 ∧ c.Q u = 0) {μ ν : ℕ}
    {ψ : Fin μ → T} {Q : U → Fin ν → ℝ} {M : Matrix (Fin ν) (Fin μ) ℝ} {w : T} {y : Fin ν → ℝ}
    (h : let b := Border.append ⟨μ, ν, ψ, Q, M⟩ c
      ∃! x : U × (Fin (μ + c.m) → ℝ), x.1 ∈ U0 ∧ Border.extend D b.ψ b.Q b.M x =
        (w, (Fin.append y 0 : Fin (ν + c.n) → ℝ))) :
    let b := Border.append ⟨μ, ν, ψ, Q, M⟩ c
    let x := Border.solve D (K : Set U) ψ Q M (w, y)
    Border.solve D (U0 : Set U) b.ψ b.Q b.M (w, (Fin.append y 0 : Fin (ν + c.n) → ℝ)) =
      (x.1, (Fin.append x.2 0 : Fin (μ + c.m) → ℝ)) :=
  Border.solve_eq h ((extend_append_eq_iff hK _ _).2
    (Border.solve_spec (existsUnique_of_append hc hK h).exists))

/-- A border that is a framing when equations without unknowns follow it is a framing on the
subspace where these hold. -/
theorem isFraming_of_append (hc : c.m = 0) (hK : ∀ u, u ∈ K ↔ u ∈ U0 ∧ c.Q u = 0)
    (h : (f.append c).IsFraming D U0 T0 Q0) : f.IsFraming D K T0 Q0 := by
  have hKU : ∀ u ∈ K, u ∈ U0 := fun u hu => ((hK u).1 hu).1
  obtain ⟨m, n, ψ, Q, M⟩ := f
  refine ⟨fun j => ?_, fun i => ?_, fun u hu v hv => funext fun i => ?_,
    fun a u hu => funext fun i => ?_, fun w hw y =>
      existsUnique_of_append hc hK (h.2.2.2.2 w hw (Fin.append y 0 : Fin (n + c.n) → ℝ))⟩ <;>
    obtain ⟨m', n', φ, R, N⟩ := c <;>
    obtain ⟨hψ, hQ, hadd, hsmul, -⟩ := h
  · have h1 : Fin.append ψ φ (Fin.castAdd m' j) ∈ T0 := hψ (Fin.castAdd m' j)
    rwa [Fin.append_left] at h1
  · have h1 : (fun u => Fin.append (Q u) (R u) (Fin.castAdd n' i)) ∈ Q0 := hQ (Fin.castAdd n' i)
    simpa only [Fin.append_left] using! h1
  · have h1 : Fin.append (Q (u + v)) (R (u + v)) (Fin.castAdd n' i) = Fin.append (Q u) (R u)
        (Fin.castAdd n' i) + Fin.append (Q v) (R v) (Fin.castAdd n' i) :=
      congrFun (hadd u (hKU u hu) v (hKU v hv)) (Fin.castAdd n' i)
    simpa only [Fin.append_left] using! h1
  · have h1 : Fin.append (Q (a • u)) (R (a • u)) (Fin.castAdd n' i) = a • Fin.append (Q u) (R u)
        (Fin.castAdd n' i) := congrFun (hsmul a u (hKU u hu)) (Fin.castAdd n' i)
    simpa only [Fin.append_left] using! h1

/-- Two framings followed by equations without unknowns are compared on the subspace where these
hold, if both add an even number of unknowns. -/
theorem relSign_append_eq_restrict (hD : IsLinearMap ℝ fun u : U0 => D u)
    (h0 : (fun _ => (0 : ℝ)) ∈ Q0) (hc : c.m = 0) (hK : ∀ u, u ∈ K ↔ u ∈ U0 ∧ c.Q u = 0)
    (hfm : Even f.m) (hgm : Even g.m)
    (hf : (f.append c).IsFraming D U0 T0 Q0) (hg : (g.append c).IsFraming D U0 T0 Q0) :
    relSign D (U0 : Set U) T0 Q0 (f.append c) (g.append c) = relSign D (K : Set U) T0 Q0 f g := by
  have hDK : IsLinearMap ℝ fun u : K => D u := by
    have hKU : K ≤ U0 := fun u hu => ((hK u).1 hu).1
    exact ⟨fun u v => hD.map_add (Submodule.inclusion hKU u) (Submodule.inclusion hKU v),
      fun a u => hD.map_smul a (Submodule.inclusion hKU u)⟩
  have hf' := isFraming_of_append hc hK hf
  have hg' := isFraming_of_append hc hK hg
  have hidx := hf'.index_eq hDK hg'
  rw [relSign_append_eq_minor hD h0 hf hg (μ := f.m + g.m) (ν := f.n + g.m) (a := g.m) (b := f.m)
    rfl rfl (add_comm _ _) hidx, ((hgm.add hfm).mul_right _).neg_one_pow, one_mul,
    relSign_eq hDK hf' hg' (μ := f.m + g.m) (ν := f.n + g.m) (a := g.m) (b := f.m) rfl rfl
      (add_comm _ _) hidx]
  refine congrArg (fun A : Matrix _ _ ℝ => (SignType.sign A.det : ℤ)) (Matrix.ext fun l k => ?_)
  have hs := isFraming_stabilise_append h0 hg f.m
  rw [stabilise_eq_pad' g (add_comm f.m g.m) hidx] at hs
  have hsol : ∀ w ∈ T0, ∀ y : Fin (f.n + g.m) → ℝ, _ := fun w hw y =>
    solve_append hc hK (hs.2.2.2.2 w hw (Fin.append y 0 : Fin (f.n + g.m + c.n) → ℝ))
  have h00 : (0 : Fin (f.n + g.m + c.n) → ℝ) = Fin.append 0 0 := by
    funext i
    induction i using Fin.addCases <;> simp
  have hpad := hg'.isUniquelySolvable_pad f.m (add_comm f.m g.m) hidx
  have hw : ∀ j, f.padψ (f.m + g.m) j - g.padψ (f.m + g.m) j ∈ T0 := fun j =>
    T0.sub_mem ((hf'.isUniquelySolvable_pad g.m rfl rfl).mem j) (hpad.mem j)
  rcases k with j | i
  · simp only [appendMinor, Border.compMatrix, Matrix.of_apply, Sum.elim_inl, h00, hsol _ (hw j),
      Fin.append_left]
  · simp only [appendMinor, Border.compMatrix, Matrix.of_apply, Sum.elim_inr, hsol _ T0.zero_mem,
      Fin.append_left]

end Restrict

section Images

variable {m n : ℕ} {ψ ψ' : Fin m → T} {Q : U → Fin n → ℝ}

/-- A framing without a matrix has exactly one solution for all admitted data. -/
theorem existsUnique_solution (h : Border.IsFraming (⟨m, n, ψ, Q, 0⟩ : Border U T) D U0 T0 Q0)
    {w : T} (hw : w ∈ T0) (y : Fin n → ℝ) : ∃! x : U × (Fin m → ℝ),
      x.1 ∈ U0 ∧ D x.1 + ∑ j, x.2 j • ψ j = w ∧ Q x.1 = y := by
  have h1 : ∃! x : U × (Fin m → ℝ), x.1 ∈ U0 ∧ Border.extend D ψ Q 0 x = (w, y) :=
    h.2.2.2.2 w hw y
  simpa only [Border.extend, Matrix.zero_mulVec, add_zero, Prod.mk.injEq] using h1

/-- The added unknowns of the solution with the added equations zero, as a linear map. -/
theorem exists_coefficients (hD : IsLinearMap ℝ fun u : U0 => D u)
    (h : Border.IsFraming (⟨m, n, ψ, Q, 0⟩ : Border U T) D U0 T0 Q0) :
    ∃ P : T0 →ₗ[ℝ] Fin m → ℝ, ∀ w p, P w = p ↔ ∃ u ∈ U0, Q u = 0 ∧ D u + ∑ j, p j • ψ j = w := by
  have hadd : ∀ u ∈ U0, ∀ v ∈ U0, Q (u + v) = Q u + Q v := h.2.2.1
  have hsmul : ∀ c : ℝ, ∀ u ∈ U0, Q (c • u) = c • Q u := h.2.2.2.1
  choose x hx huniq using fun w : T0 => existsUnique_solution h w.2 0
  have key : ∀ (w : T0) p, (x w).2 = p ↔ ∃ u ∈ U0, Q u = 0 ∧ D u + ∑ j, p j • ψ j = w := fun w p =>
    ⟨fun hp => ⟨(x w).1, (hx w).1, (hx w).2.2, hp ▸ (hx w).2.1⟩, fun ⟨u, hu, hQ, hw⟩ =>
      (congrArg Prod.snd (huniq w (u, p) ⟨hu, hw, hQ⟩)).symm⟩
  refine ⟨⟨⟨fun w => (x w).2, fun v w => ?_⟩, fun c w => ?_⟩, key⟩
  · obtain ⟨u, hu, hQ, hv⟩ := (key v _).1 rfl
    obtain ⟨u', hu', hQ', hw⟩ := (key w _).1 rfl
    refine (key _ _).2 ⟨u + u', U0.add_mem hu hu', by rw [hadd u hu u' hu', hQ, hQ', add_zero], ?_⟩
    have hDa : D (u + u') = D u + D u' := hD.map_add ⟨u, hu⟩ ⟨u', hu'⟩
    simp only [hDa, Pi.add_apply, add_smul, Finset.sum_add_distrib]
    rw [add_add_add_comm, hv, hw, Submodule.coe_add]
  · obtain ⟨u, hu, hQ, hw⟩ := (key w _).1 rfl
    refine (key _ _).2 ⟨c • u, U0.smul_mem c hu, by rw [hsmul c u hu, hQ, smul_zero], ?_⟩
    have hDc : D (c • u) = c • D u := hD.map_smul c ⟨u, hu⟩
    simp only [hDc, RingHom.id_apply, Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum]
    rw [← smul_add, hw, Submodule.coe_smul]

variable {P : T0 →ₗ[ℝ] Fin m → ℝ}
  (hP : ∀ w p, P w = p ↔ ∃ u ∈ U0, Q u = 0 ∧ D u + ∑ j, p j • ψ j = w)

include hP

/-- Other vectors with the same equations give a framing if their coefficients are invertible. -/
theorem isFraming_of_det_ne_zero (hD : IsLinearMap ℝ fun u : U0 => D u)
    (h : Border.IsFraming (⟨m, n, ψ, Q, 0⟩ : Border U T) D U0 T0 Q0) (hψ' : ∀ k, ψ' k ∈ T0)
    (hdet : (Matrix.of fun l k => P ⟨ψ' k, hψ' k⟩ l).det ≠ 0) :
    Border.IsFraming (⟨m, n, ψ', Q, 0⟩ : Border U T) D U0 T0 Q0 := by
  refine isFraming_of_injective hD h rfl hψ' h.2.1 h.2.2.1 h.2.2.2.1 ?_
  rintro ⟨u, q⟩ hu hq
  change u ∈ U0 at hu
  obtain ⟨h1, h2⟩ : D u + ∑ k, q k • ψ' k = 0 ∧ Q u + (0 : Matrix (Fin n) (Fin m) ℝ).mulVec q = 0 :=
    Prod.mk.inj hq
  rw [Matrix.zero_mulVec, add_zero] at h2
  have h3 : P (∑ k, q k • ⟨ψ' k, hψ' k⟩) = 0 := by
    refine (hP _ _).2 ⟨-u, U0.neg_mem hu, ?_, ?_⟩
    · have := h.2.2.2.1 (-1) u hu
      change Q ((-1 : ℝ) • u) = (-1 : ℝ) • Q u at this
      rwa [h2, smul_zero, neg_one_smul] at this
    · have : D (-u) = -D u := hD.map_neg ⟨u, hu⟩
      simp [this, eq_neg_of_add_eq_zero_left h1]
  simp only [map_sum, map_smul] at h3
  have h4 : (Matrix.of fun l k => P ⟨ψ' k, hψ' k⟩ l).mulVec q = 0 := by
    refine Eq.trans (funext fun l => ?_) h3
    simp [Matrix.mulVec, dotProduct, mul_comm]
  obtain rfl : q = 0 := Matrix.eq_zero_of_mulVec_eq_zero hdet h4
  have h5 : D u = 0 := by simpa using h1
  exact (existsUnique_solution h T0.zero_mem 0).unique (y₁ := (u, 0)) (y₂ := 0)
    ⟨hu, by simpa using h5, h2⟩
    ⟨U0.zero_mem, by simp [show D 0 = 0 from hD.map_zero], h.Q_zero U0.zero_mem⟩

/-- **Two framings with the same equations** are compared by the coefficients of their vectors. -/
theorem relSign_eq_sign_det (hD : IsLinearMap ℝ fun u : U0 => D u)
    (h : Border.IsFraming (⟨m, n, ψ, Q, 0⟩ : Border U T) D U0 T0 Q0) (hψ' : ∀ k, ψ' k ∈ T0)
    (h' : Border.IsFraming (⟨m, n, ψ', Q, 0⟩ : Border U T) D U0 T0 Q0) :
    relSign D (U0 : Set U) T0 Q0 (⟨m, n, ψ', Q, 0⟩ : Border U T) ⟨m, n, ψ, Q, 0⟩ =
      (SignType.sign (Matrix.of fun l k => P ⟨ψ' k, hψ' k⟩ l).det : ℤ) := by
  choose v hv hQv hDv using fun k => (hP ⟨ψ' k, hψ' k⟩ _).1 rfl
  choose x hk hDk hQk using fun b => (existsUnique_solution h' T0.zero_mem (Pi.single b 1)).exists
  have key := relSign_mul_sign_det hD h' h (P := Matrix.of fun l k => P ⟨ψ' k, hψ' k⟩ l)
    (h := fun k => ⟨v k, hv k⟩) (fun j => (hDv j).symm) (k := fun b => ⟨(x b).1, hk b⟩)
    (p := Matrix.of fun j b => (x b).2 j) hDk
  have hadd : ∀ u ∈ U0, ∀ v ∈ U0, Q (u + v) = Q u + Q v := h.2.2.1
  have hsmul : ∀ c : ℝ, ∀ u ∈ U0, Q (c • u) = c • Q u := h.2.2.2.1
  let QL : U0 →ₗ[ℝ] Fin n → ℝ :=
    ⟨⟨fun u => Q u, fun u v => hadd _ u.2 _ v.2⟩, fun c u => hsmul c _ u.2⟩
  have e1 : (Matrix.of fun i b => Q (x b).1 i) = 1 := by
    ext i b
    simp [hQk, Matrix.one_apply, Pi.single_apply]
  have e2 : ∀ b, Q ((x b).1 + ∑ j, (x b).2 j • v j) = Q (x b).1 := fun b => by
    have h0 : ∀ j, QL ⟨v j, hv j⟩ = 0 := hQv
    have := QL.map_add ⟨_, hk b⟩ (∑ j, (x b).2 j • ⟨v j, hv j⟩)
    simp only [map_sum, map_smul, h0, smul_zero, Finset.sum_const_zero, add_zero] at this
    simpa [QL] using this
  simpa [e1, e2] using key

omit hP in
/-- The vectors of a framing may be changed by images of vectors on which the equations vanish. -/
theorem isFraming_of_eq_add (hD : IsLinearMap ℝ fun u : U0 => D u)
    (h : Border.IsFraming (⟨m, n, ψ, Q, 0⟩ : Border U T) D U0 T0 Q0) (hψ' : ∀ j, ψ' j ∈ T0)
    {v : Fin m → U} (hv : ∀ j, v j ∈ U0 ∧ Q (v j) = 0) (he : ∀ j, ψ' j = D (v j) + ψ j) :
    Border.IsFraming (⟨m, n, ψ', Q, 0⟩ : Border U T) D U0 T0 Q0 := by
  obtain ⟨P, hP⟩ := exists_coefficients hD h
  refine isFraming_of_det_ne_zero hP hD h hψ' ?_
  have h1 : (Matrix.of fun l k => P ⟨ψ' k, hψ' k⟩ l) = 1 := by
    ext l k
    have h2 : P ⟨ψ' k, hψ' k⟩ = Pi.single k 1 :=
      (hP _ _).2 ⟨v k, (hv k).1, (hv k).2, by simp [he, Pi.single_apply]⟩
    rw [Matrix.of_apply, h2, Matrix.one_apply, Pi.single_apply]
  rw [h1, Matrix.det_one]
  exact one_ne_zero

end Images

section Equations

variable {m m' n n' : ℕ} {ψ : Fin m → T} {ψ' : Fin m' → T} {Q : U → Fin n → ℝ} {Q' : U → Fin n' → ℝ}

omit [Module ℝ U] [AddCommGroup U] [Module ℝ T] [AddCommGroup T] in
/-- A framing without a matrix followed by another one. -/
theorem append_eq (ψ : Fin m → T) (ψ' : Fin m' → T) (Q : U → Fin n → ℝ) (Q' : U → Fin n' → ℝ) :
    Border.append ⟨m, n, ψ, Q, 0⟩ ⟨m', n', ψ', Q', 0⟩ =
      (⟨m + m', n + n', Fin.append ψ ψ', fun u => Fin.append (Q u) (Q' u), 0⟩ : Border U T) := by
  refine congrArg (fun M => (⟨m + m', n + n', Fin.append ψ ψ', fun u => Fin.append (Q u) (Q' u),
    M⟩ : Border U T)) (Matrix.ext fun i j => ?_)
  induction i using Fin.addCases <;> induction j using Fin.addCases <;> simp

/-- Other equations with the same vectors give a framing if they are independent on solutions. -/
theorem isFraming_of_equations {R : U → Fin n → ℝ} (hD : IsLinearMap ℝ fun u : U0 => D u)
    (h : Border.IsFraming (⟨m, n, ψ, Q, 0⟩ : Border U T) D U0 T0 Q0)
    (hR : ∀ i, (fun u => R u i) ∈ Q0) (hRl : IsLinearMap ℝ R) {u : Fin n → U}
    {p : Fin n → Fin m → ℝ}
    (hu : ∀ j, u j ∈ U0 ∧ D (u j) + ∑ l, p j l • ψ l = 0 ∧ Q (u j) = Pi.single j 1)
    (hdet : (Matrix.of fun i j => R (u j) i).det ≠ 0) :
    Border.IsFraming (⟨m, n, ψ, R, 0⟩ : Border U T) D U0 T0 Q0 := by
  refine isFraming_of_injective hD h rfl h.1 hR (fun u _ v _ => hRl.map_add u v)
    (fun c u _ => hRl.map_smul c u) ?_
  rintro ⟨v, q⟩ hv hvq
  change v ∈ U0 at hv
  obtain ⟨h1, h2⟩ : D v + ∑ k, q k • ψ k = 0 ∧ R v + (0 : Matrix (Fin n) (Fin m) ℝ).mulVec q = 0 :=
    Prod.mk.inj hvq
  rw [Matrix.zero_mulVec, add_zero] at h2
  have hadd : ∀ u ∈ U0, ∀ v ∈ U0, Q (u + v) = Q u + Q v := h.2.2.1
  have hsmul : ∀ c : ℝ, ∀ u ∈ U0, Q (c • u) = c • Q u := h.2.2.2.1
  let L : U0 × (Fin m → ℝ) →ₗ[ℝ] T × (Fin n → ℝ) :=
    ((IsLinearMap.mk' _ hD).coprod (Fintype.linearCombination ℝ ψ)).prod
      ((⟨⟨fun u => Q u, fun u v => hadd _ u.2 _ v.2⟩, fun c u => hsmul c _ u.2⟩ :
        U0 →ₗ[ℝ] Fin n → ℝ) ∘ₗ LinearMap.fst ℝ _ _)
  let x : U0 × (Fin m → ℝ) := ∑ j, Q v j • (⟨u j, (hu j).1⟩, p j)
  have hx : L x = (0, Q v) := by
    have h3 : ∀ j, L (⟨u j, (hu j).1⟩, p j) = (0, Pi.single j 1) := fun j => Prod.ext_iff.2 (hu j).2
    rw [map_sum, Finset.sum_congr rfl fun j _ => (map_smul L _ _).trans (congrArg _ (h3 j))]
    exact Prod.ext (by simp [Prod.fst_sum]) (by simp [Prod.snd_sum, ← pi_eq_sum_univ'])
  obtain ⟨h4, h5⟩ := Prod.mk.inj ((existsUnique_solution h T0.zero_mem (Q v)).unique (y₁ := (v, q))
    (y₂ := ((x.1 : U), x.2)) ⟨hv, h1, rfl⟩ ⟨x.1.2, Prod.mk.inj hx⟩)
  have h6 : (Matrix.of fun i j => R (u j) i).mulVec (Q v) = 0 := by
    have h7 : v = ∑ j, Q v j • u j := h4.trans (by simp [x, Prod.fst_sum])
    have h8 : R v = ∑ j, Q v j • R (u j) := by
      conv_lhs => rw [h7, ← hRl.mk'_apply, map_sum]
      simp
    rw [← h2, h8]
    ext i
    simp [Matrix.mulVec, dotProduct, mul_comm]
  have hx0 : x = 0 := by
    simp only [x, Matrix.eq_zero_of_mulVec_eq_zero hdet h6, Pi.zero_apply, zero_smul,
      Finset.sum_const_zero]
  rw [h4, h5, hx0]
  rfl

/-- **Framings with different equations**, each of which has vectors dual to its equations on which
those of the other vanish, are compared by framings with both sets of equations. -/
theorem relSign_eq_mul_of_dual (hD : IsLinearMap ℝ fun u : U0 => D u) (h0 : (fun _ => (0 : ℝ)) ∈ Q0)
    (hf : Border.IsFraming (⟨m, n, ψ, Q, 0⟩ : Border U T) D U0 T0 Q0)
    (hf' : Border.IsFraming (⟨m', n', ψ', Q', 0⟩ : Border U T) D U0 T0 Q0)
    {η : Fin n → U} {η' : Fin n' → U}
    (hη : ∀ j, η j ∈ U0 ∧ D (η j) ∈ T0 ∧ Q' (η j) = 0 ∧ Q (η j) = Pi.single j 1)
    (hη' : ∀ j, η' j ∈ U0 ∧ D (η' j) ∈ T0 ∧ Q (η' j) = 0 ∧ Q' (η' j) = Pi.single j 1)
    (hμ : n + m' = m + n') :
    let q : U → Fin (n + n') → ℝ := fun u => Fin.append (Q u) (Q' u)
    let g : Border U T := ⟨m + n', n + n', Fin.append ψ fun j => D (η' j), q, 0⟩
    let g' : Border U T := ⟨m + n', n + n', fun j =>
      Fin.append (fun j => D (η j)) ψ' (Fin.cast hμ.symm j), q, 0⟩
    g.IsFraming D U0 T0 Q0 ∧ g'.IsFraming D U0 T0 Q0 ∧
      relSign D (U0 : Set U) T0 Q0 (⟨m', n', ψ', Q', 0⟩ : Border U T) ⟨m, n, ψ, Q, 0⟩ =
        (-1) ^ (n + n' + (n * m' + n * n')) * relSign D (U0 : Set U) T0 Q0 g' g := by
  intro q g g'
  have hl {k : ℕ} {R : U → Fin k → ℝ} {l : ℕ} {φ : Fin l → T}
      (h : Border.IsFraming (⟨l, k, φ, R, 0⟩ : Border U T) D U0 T0 Q0) :
      IsLinearMap ℝ fun u : U0 => R u :=
    ⟨fun u v => h.2.2.1 u u.2 v v.2, fun c u => h.2.2.2.1 c u u.2⟩
  have hcast : ∀ {k l : ℕ} (h : k = l) (φ : Fin k → T), (⟨k, n + n', φ, q, 0⟩ : Border U T) =
      ⟨l, n + n', fun j => φ (Fin.cast h.symm j), q, 0⟩ := by
    rintro k _ rfl φ
    rfl
  have hg := isFraming_append_dual (q := Q') hD hf (fun j => (hη' j).1) (fun j => (hη' j).2.1)
    hf'.2.1 (hl hf') (fun j => (hη' j).2.2.1) fun j => (hη' j).2.2.2
  have hs := relSign_append_dual (q := Q') hD hf h0 (fun j => (hη' j).1) (fun j => (hη' j).2.1)
    hf'.2.1 (hl hf') (fun j => (hη' j).2.2.1) fun j => (hη' j).2.2.2
  have hk := isFraming_append_dual (q := Q) hD hf' (fun j => (hη j).1) (fun j => (hη j).2.1)
    hf.2.1 (hl hf) (fun j => (hη j).2.2.1) fun j => (hη j).2.2.2
  have hs' := relSign_append_dual (q := Q) hD hf' h0 (fun j => (hη j).1) (fun j => (hη j).2.1)
    hf.2.1 (hl hf) (fun j => (hη j).2.2.1) fun j => (hη j).2.2.2
  obtain ⟨hg', hc⟩ := relSign_append_comm hD hk
  rw [append_eq] at hg hs
  have e : Border.append ⟨n, n, fun j => D (η j), Q, 0⟩ ⟨m', n', ψ', Q', 0⟩ = g' :=
    (append_eq _ _ _ _).trans (hcast hμ _)
  rw [e] at hg' hc
  refine ⟨hg, hg', ?_⟩
  rw [← relSign_trans hD hf' hk hf, ← relSign_trans hD hk hg' hf, ← relSign_trans hD hg' hg hf, hs,
    (relSign_comm hD).trans hs', (relSign_comm hD).trans hc]
  ring

end Equations

end KnotContact

end
