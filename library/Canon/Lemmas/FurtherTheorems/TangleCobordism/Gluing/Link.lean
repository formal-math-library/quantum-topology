/-
Links made of pieces: the closed curves that run through finitely many smooth arcs.
-/
import Canon.Diagram.Plane
import Canon.Lemmas.FurtherTheorems.TangleCobordism.Gluing.Concat

/-!
# Links made of pieces

Let `c j` be smooth arcs, for `j` in a finite type, and let `σ` be the permutation that takes a
piece to the next one.  The cycles of `σ` are closed curves; run with period `2π` they form a link
when the pieces are disjoint, injective and regular.

## Main definitions

* `FurtherTheorems.TangleCobordism.cyc σ j`: the number of the closed curve through the piece `j`.
* `FurtherTheorems.TangleCobordism.par σ j s`: the parameter, on that closed curve, of the point of
  parameter `s` of the piece `j`.
* `FurtherTheorems.TangleCobordism.closedCurve σ c i`: the closed curve with the number `i`.
* `FurtherTheorems.TangleCobordism.glueLink`: the link.
-/

open scoped ContDiff Topology Manifold
open Filter

namespace FurtherTheorems.TangleCobordism

section Weave

variable {J V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {σ : Equiv.Perm J} {c : J → ℝ → V}

/-- Smooth regular pieces that continue one another, are injective and do not meet. -/
structure IsWeave (σ : Equiv.Perm J) (c : J → ℝ → V) : Prop where
  contDiff : ∀ j, ContDiff ℝ ∞ (c j)
  next : ∀ j, ∀ᶠ s in 𝓝 (0 : ℝ), c j (1 + s) = c (σ j) s
  deriv_ne_zero : ∀ j, ∀ s ∈ Set.Ico (0 : ℝ) 1, deriv (c j) s ≠ 0
  injective : ∀ j j', ∀ s ∈ Set.Ico (0 : ℝ) 1, ∀ s' ∈ Set.Ico (0 : ℝ) 1, c j s = c j' s' →
    j = j' ∧ s = s'

/-- The curve that runs through the pieces is smooth. -/
theorem IsWeave.contDiff_concat (h : IsWeave σ c) (j : J) : ContDiff ℝ ∞ (concat σ c j) := by
  have h1 := TangleCobordism.contDiff_concat (E := ℝ) (σ := σ) (c := fun j _ => c j)
    (fun j u₀ => (continuous_snd.tendsto (u₀, (0 : ℝ))).eventually (h.next j))
    (fun j => (h.contDiff j).comp contDiff_snd) j
  exact h1.comp (contDiff_const (c := (0 : ℝ)) |>.prodMk contDiff_id)

/-- Near a parameter the curve that runs through the pieces is one piece. -/
theorem IsWeave.concat_eventuallyEq (h : IsWeave σ c) (j : J) (t₀ : ℝ) :
    concat σ c j =ᶠ[𝓝 t₀] fun t => c ((σ ^ ⌊t₀⌋) j) (t - ⌊t₀⌋) := by
  have h1 := TangleCobordism.concat_eventuallyEq (E := ℝ) (σ := σ) (c := fun j _ => c j)
    (fun j u₀ => (continuous_snd.tendsto (u₀, (0 : ℝ))).eventually (h.next j)) j 0 t₀
  exact (Continuous.tendsto' (by fun_prop : Continuous fun t : ℝ => ((0 : ℝ), t)) _ _
    rfl).eventually h1

/-- The velocity of the curve that runs through the pieces. -/
theorem IsWeave.deriv_concat (h : IsWeave σ c) (j : J) (t : ℝ) :
    deriv (concat σ c j) t = deriv (c ((σ ^ ⌊t⌋) j)) (t - ⌊t⌋) := by
  rw [(h.concat_eventuallyEq j t).deriv_eq, deriv_comp_sub_const]

end Weave

variable {J V : Type*} [Finite J] (σ : Equiv.Perm J)

/-- The number of closed curves that the pieces form. -/
noncomputable def numCyc : ℕ := Nat.card (Quotient (Equiv.Perm.SameCycle.setoid σ))

/-- The numbering of the closed curves. -/
noncomputable def cycEquiv : Quotient (Equiv.Perm.SameCycle.setoid σ) ≃ Fin (numCyc σ) :=
  Finite.equivFin _

/-- The number of the closed curve through a piece. -/
noncomputable def cyc (j : J) : Fin (numCyc σ) := cycEquiv σ (Quotient.mk _ j)

/-- The piece with which the closed curve of the number `i` starts. -/
noncomputable def rep (i : Fin (numCyc σ)) : J := ((cycEquiv σ).symm i).out

/-- The number of pieces of the closed curve with the number `i`. -/
noncomputable def len (i : Fin (numCyc σ)) : ℕ := Function.minimalPeriod σ (rep σ i)

@[simp] theorem cyc_rep (i : Fin (numCyc σ)) : cyc σ (rep σ i) = i := by
  rw [cyc, rep, Quotient.out_eq, Equiv.apply_symm_apply]

/-- Two pieces lie on the same closed curve when they lie on one cycle. -/
theorem cyc_eq_cyc_iff {j j' : J} : cyc σ j = cyc σ j' ↔ σ.SameCycle j j' := by
  rw [cyc, cyc, EmbeddingLike.apply_eq_iff_eq]
  exact Quotient.eq

/-- The next pieces lie on the same closed curve. -/
@[simp] theorem cyc_zpow (j : J) (k : ℤ) : cyc σ ((σ ^ k) j) = cyc σ j :=
  ((cyc_eq_cyc_iff σ).2 ⟨k, rfl⟩).symm

theorem exists_zpow_rep (j : J) : ∃ k : ℤ, (σ ^ k) (rep σ (cyc σ j)) = j :=
  (cyc_eq_cyc_iff σ).1 (cyc_rep σ (cyc σ j))

/-- The number of pieces that a closed curve runs through before it comes to the piece `j`. -/
noncomputable def idx (j : J) : ℤ := (exists_zpow_rep σ j).choose

theorem zpow_idx (j : J) : (σ ^ idx σ j) (rep σ (cyc σ j)) = j := (exists_zpow_rep σ j).choose_spec

theorem len_pos (i : Fin (numCyc σ)) : 0 < len σ i :=
  Function.minimalPeriod_pos_of_mem_periodicPts
    (Function.Injective.mem_periodicPts σ.injective _)

/-- A power of the permutation fixes the first piece exactly when the exponent is a multiple of the
number of pieces. -/
theorem zpow_rep_eq_iff (i : Fin (numCyc σ)) (k : ℤ) :
    (σ ^ k) (rep σ i) = rep σ i ↔ (len σ i : ℤ) ∣ k :=
  MulAction.zpow_smul_eq_iff_minimalPeriod_dvd (a := σ) (b := rep σ i) (n := k)

/-- The parameter, on its closed curve, of the point of parameter `s` of the piece `j`. -/
noncomputable def par (j : J) (s : ℝ) : ℝ := 2 * Real.pi * (idx σ j + s) / len σ (cyc σ j)

/-- The closed curve with the number `i`, run with period `2π`. -/
noncomputable def closedCurve (c : J → ℝ → V) (i : Fin (numCyc σ)) (θ : ℝ) : V :=
  concat σ c (rep σ i) (len σ i * θ / (2 * Real.pi))

/-- The closed curve through the piece `j` at the parameter of a point of that piece. -/
theorem closedCurve_par (c : J → ℝ → V) (j : J) (s : ℝ) :
    closedCurve σ c (cyc σ j) (par σ j s) = concat σ c j s := by
  have h0 : (len σ (cyc σ j) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (len_pos σ _).ne'
  have hpi := Real.pi_ne_zero
  have e : len σ (cyc σ j) * par σ j s / (2 * Real.pi) = s + idx σ j := by
    rw [par]
    field_simp
    ring
  rw [closedCurve, e, concat_add_int, zpow_idx]

/-- Every parameter of a closed curve is that of a point of a piece. -/
theorem exists_par_eq (i : Fin (numCyc σ)) (θ : ℝ) :
    ∃ j, ∃ s ∈ Set.Ico (0 : ℝ) 1, Diagram.SameParam (cyc σ j) i (par σ j s) θ ∧
      ∀ c : J → ℝ → V, closedCurve σ c i θ = c j s := by
  set t : ℝ := len σ i * θ / (2 * Real.pi) with ht
  have h0 : (len σ i : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (len_pos σ _).ne'
  have hpi := Real.pi_ne_zero
  refine ⟨(σ ^ ⌊t⌋) (rep σ i), t - ⌊t⌋, ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩, ?_,
    fun c => rfl⟩
  have hc : cyc σ ((σ ^ ⌊t⌋) (rep σ i)) = i := by rw [cyc_zpow, cyc_rep]
  refine ⟨hc, ?_⟩
  obtain ⟨m, hm⟩ : (len σ i : ℤ) ∣ idx σ ((σ ^ ⌊t⌋) (rep σ i)) - ⌊t⌋ := by
    rw [← zpow_rep_eq_iff]
    have h1 := zpow_idx σ ((σ ^ ⌊t⌋) (rep σ i))
    rw [hc] at h1
    rw [sub_eq_neg_add, zpow_add, Equiv.Perm.mul_apply, h1, ← Equiv.Perm.mul_apply, zpow_neg,
      inv_mul_cancel, Equiv.Perm.one_apply]
  refine ⟨m, ?_⟩
  have hm' : (idx σ ((σ ^ ⌊t⌋) (rep σ i)) : ℝ) - ⌊t⌋ = len σ i * m := by exact_mod_cast hm
  rw [par, hc]
  have e : (idx σ ((σ ^ ⌊t⌋) (rep σ i)) : ℝ) + (t - ⌊t⌋) = len σ i * m + t := by
    rw [← hm']; ring
  rw [e, ht]
  field_simp
  ring

section Weave

variable [NormedAddCommGroup V] [NormedSpace ℝ V] {c : J → ℝ → V} {σ}

/-- The link that the pieces form. -/
noncomputable def glueLink (h : IsWeave σ c) : Knot.Link 𝓘(ℝ, V) V (numCyc σ) :=
  Knot.Link.ofContDiff (closedCurve σ c)
    (fun i => (h.contDiff_concat _).comp (by fun_prop))
    (fun i θ => by
      have h0 : (len σ i : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (len_pos σ _).ne'
      have hpi := Real.pi_ne_zero
      have e : len σ i * (θ + 2 * Real.pi) / (2 * Real.pi) =
          len σ i * θ / (2 * Real.pi) + (len σ i : ℤ) := by
        push_cast
        field_simp
      show concat σ c _ _ = concat σ c _ _
      rw [e, concat_add_int, (zpow_rep_eq_iff σ i _).2 dvd_rfl])
    (fun i θ => by
      have h0 : (len σ i : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (len_pos σ _).ne'
      have hd : HasDerivAt (fun θ : ℝ => len σ i * θ / (2 * Real.pi)) (len σ i / (2 * Real.pi))
          θ := by
        simpa using ((hasDerivAt_id θ).const_mul (len σ i : ℝ)).div_const (2 * Real.pi)
      have hc : HasDerivAt (concat σ c (rep σ i)) _ (len σ i * θ / (2 * Real.pi)) :=
        ((h.contDiff_concat (rep σ i)).differentiable (by simp)).differentiableAt.hasDerivAt
      have e := (hc.scomp θ hd).deriv
      show deriv (concat σ c (rep σ i) ∘ fun θ : ℝ => len σ i * θ / (2 * Real.pi)) θ ≠ 0
      rw [e, h.deriv_concat]
      exact smul_ne_zero (div_ne_zero h0 (by positivity))
        (h.deriv_ne_zero _ _ ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩))
    (fun i i' θ θ' hθ => by
      obtain ⟨j, s, hs, ⟨hj, k, hk⟩, e⟩ := exists_par_eq (V := V) σ i θ
      obtain ⟨j', s', hs', ⟨hj', k', hk'⟩, e'⟩ := exists_par_eq (V := V) σ i' θ'
      rw [e, e'] at hθ
      obtain ⟨rfl, rfl⟩ := h.injective _ _ _ hs _ hs' hθ
      refine ⟨hj.symm.trans hj', k' - k, ?_⟩
      push_cast
      linarith)

/-- The link at the parameter of a point of a piece. -/
theorem glueLink_par (h : IsWeave σ c) (j : J) (s : ℝ) :
    glueLink h (cyc σ j) (par σ j s) = concat σ c j s := closedCurve_par σ c j s

/-- The points of the link are those of the pieces. -/
theorem carrier_glueLink (h : IsWeave σ c) :
    (glueLink h).carrier = ⋃ j, c j '' Set.Ico (0 : ℝ) 1 := by
  ext x
  simp only [Knot.Link.carrier, Set.mem_iUnion, Set.mem_range, Set.mem_image]
  constructor
  · rintro ⟨i, θ, rfl⟩
    obtain ⟨j, s, hs, -, e⟩ := exists_par_eq (V := V) σ i θ
    exact ⟨j, s, hs, (e c).symm⟩
  · rintro ⟨j, s, hs, rfl⟩
    exact ⟨cyc σ j, par σ j s, by rw [glueLink_par, concat_of_mem_Ico σ c j hs]⟩

/-- The velocity of the link at the parameter of a point of a piece. -/
theorem deriv_glueLink_par (h : IsWeave σ c) (j : J) (s : ℝ) :
    deriv (glueLink h (cyc σ j)) (par σ j s) =
      (len σ (cyc σ j) / (2 * Real.pi) : ℝ) • deriv (concat σ c j) s := by
  have hpi := Real.pi_ne_zero
  have h0 : (len σ (cyc σ j) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (len_pos σ _).ne'
  have hd : HasDerivAt (fun θ : ℝ => len σ (cyc σ j) * θ / (2 * Real.pi) - idx σ j)
      (len σ (cyc σ j) / (2 * Real.pi)) (par σ j s) := by
    simpa using (((hasDerivAt_id (par σ j s)).const_mul (len σ (cyc σ j) : ℝ)).div_const
      (2 * Real.pi)).sub_const (idx σ j : ℝ)
  have e : len σ (cyc σ j) * par σ j s / (2 * Real.pi) - idx σ j = s := by
    rw [par]
    field_simp
    ring
  have hc : HasDerivAt (concat σ c j) (deriv (concat σ c j) s)
      (len σ (cyc σ j) * par σ j s / (2 * Real.pi) - idx σ j) := by
    rw [e]
    exact ((h.contDiff_concat j).differentiable (by simp)).differentiableAt.hasDerivAt
  have h1 : (glueLink h (cyc σ j) : ℝ → V) =
      concat σ c j ∘ fun θ : ℝ => len σ (cyc σ j) * θ / (2 * Real.pi) - idx σ j := by
    funext θ
    have h2 := concat_add_int σ c (rep σ (cyc σ j))
      (len σ (cyc σ j) * θ / (2 * Real.pi) - idx σ j) (idx σ j)
    rw [zpow_idx, sub_add_cancel] at h2
    exact h2
  rw [h1]
  exact (HasDerivAt.scomp (h := fun θ : ℝ => len σ (cyc σ j) * θ / (2 * Real.pi) - idx σ j) _
    hc hd).deriv

end Weave

end FurtherTheorems.TangleCobordism
