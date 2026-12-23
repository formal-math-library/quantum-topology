/-
Values of products of direction forms that decouple edge by edge.
-/
import Canon.Lemmas.Jacobi.Invariance.Closed

/-!
# Values of decoupled products of direction forms

When each vector is seen by the edge of its half-edge alone, the antisymmetrised product of the
direction forms is, up to the flips of the edges, the product of the values edge by edge.  The
solid angle form does not see multiples of its point.

## Main results

* `Jacobi.Convergence.pairForm_eq_prod`
* `Jacobi.Convergence.pairForm_eq_det_mul_prod`
* `Jacobi.Convergence.directionFormValue_eq_det_mul_prod`
* `Jacobi.Convergence.solidAngleForm_add_radial`
-/

open Manifold

noncomputable section

namespace Jacobi.Convergence

/-- The solid angle form ignores the multiples of its point in both vectors. -/
theorem solidAngleForm_add_radial (G A B : Space) (a b : ℝ) :
    solidAngleForm G ![A + a • G, B + b • G] = solidAngleForm G ![A, B] := by
  simp only [solidAngleForm_eq, tripleDet, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

variable {H : Type*} [Fintype H] [DecidableEq H] {M : Type*} [AddCommGroup M] [Module ℝ M]
  {p : H → H} {T : Finset H}

/-- The value when the vectors are seen by their own edges alone. -/
theorem pairForm_eq_prod (hp : Function.Involutive p) (hT : ∀ h, h ∈ T ↔ p h ∉ T) (y : H → Space)
    (L : H → M →ₗ[ℝ] Space) (w : H → M)
    (hw : ∀ h ∈ T, ∀ b, b ≠ h → b ≠ p h → L h (w b) = 0) :
    pairForm hp hT y L w =
      2 ^ T.card * ∏ h ∈ T, solidAngleForm (y h) ![L h (w h), L h (w (p h))] := by
  classical
  have hne : ∀ h, p h ≠ h := fun h e => by
    have := hT h
    rw [e] at this
    tauto
  -- the flips of the edges in a set of tails
  let flip : Finset H → Equiv.Perm H := fun S =>
    Function.Involutive.toPerm (fun h => if h ∈ S ∨ p h ∈ S then p h else h) fun h => by
      by_cases hh : h ∈ S ∨ p h ∈ S
      · simp [hh, hp h, or_comm]
      · simp [hh]
  have happ : ∀ S h, flip S h = if h ∈ S ∨ p h ∈ S then p h else h := fun S h => rfl
  have hsign : ∀ S, S ⊆ T → ((Equiv.Perm.sign (flip S) : ℤ) : ℝ) = (-1) ^ S.card := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _
      rw [show flip ∅ = 1 from Equiv.ext fun h => by simp [happ]]
      simp
    | @insert a S ha ih =>
      intro hsub
      have haT := hsub (Finset.mem_insert_self a S)
      have hS := (Finset.subset_insert a S).trans hsub
      have hpa : p a ∉ S := fun h => (hT a).1 haT (hS h)
      have e : flip (insert a S) = flip S * Equiv.swap a (p a) := by
        refine Equiv.ext fun h => ?_
        rw [Equiv.Perm.mul_apply, Equiv.swap_apply_def]
        split_ifs with h1 h2
        · simp [happ, h1, ha, hpa, hp a]
        · simp [happ, h2, ha, hpa, hp a]
        · have : p h ≠ a := fun e => h2 (by rw [← e, hp h])
          simp [happ, h1, this]
      rw [e, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap (hne a).symm, Units.val_mul, Units.val_neg,
        Units.val_one, Int.cast_mul, ih hS, Finset.card_insert_of_notMem ha, pow_succ]
      simp
  have hinj : Set.InjOn flip (T.powerset : Set (Finset H)) := by
    intro S hS S' hS' e
    simp only [Finset.coe_powerset, Set.mem_preimage, Set.mem_powerset_iff,
      Finset.coe_subset] at hS hS'
    have aux : ∀ {A B : Finset H}, A ⊆ T → B ⊆ T → flip A = flip B → A ⊆ B := by
      intro A B hA hB e a ha
      by_contra hb
      have := congrArg (fun σ : Equiv.Perm H => σ a) e
      simp [happ, ha, hb, show p a ∉ B from fun h => (hT a).1 (hA ha) (hB h)] at this
      exact hne a this
    exact Finset.Subset.antisymm (aux hS hS' e) (aux hS' hS e.symm)
  have hout : ∀ σ : Equiv.Perm H, (∏ h ∈ T, solidAngleForm (y h)
      ![L h (w (σ h)), L h (w (σ (p h)))]) ≠ 0 → σ ∈ T.powerset.image flip := by
    intro σ hσ
    have hkey : ∀ h ∈ T, (σ h = h ∨ σ h = p h) ∧ (σ (p h) = h ∨ σ (p h) = p h) := by
      intro h hh
      refine ⟨?_, ?_⟩ <;> by_contra hc <;> push Not at hc <;> refine hσ (Finset.prod_eq_zero hh ?_)
      · exact (solidAngleForm _).map_coord_zero 0 (hw h hh _ hc.1 hc.2)
      · exact (solidAngleForm _).map_coord_zero 1 (hw h hh _ hc.1 hc.2)
    refine Finset.mem_image.2
      ⟨T.filter fun h => σ h = p h, Finset.mem_powerset.2 (Finset.filter_subset _ _),
        Equiv.ext fun h => ?_⟩
    rw [happ]
    by_cases hh : h ∈ T
    · obtain ⟨h1, -⟩ := hkey h hh
      rcases h1 with e | e
      · simp [hh, e, (hne h).symm, (hT h).1 hh]
      · simp [hh, e]
    · have hph : p h ∈ T := (hT _).2 (by rwa [hp h])
      obtain ⟨h1, h2⟩ := hkey _ hph
      rw [hp h] at h1 h2
      rcases h2 with e | e
      · have e1 : σ (p h) = h := h1.resolve_left fun e' => hne h (σ.injective (e'.trans e.symm))
        simp [hph, hp h, e1, e]
      · have e1 : σ (p h) = p h := h1.resolve_right fun e' => hne h (σ.injective (e'.trans e.symm))
        simp [hh, hph, hp h, e1, e, hne h]
  rw [pairForm_apply, ← Finset.sum_subset (Finset.subset_univ (T.powerset.image flip))
      fun σ _ hσ => mul_eq_zero_of_right _ (by by_contra h; exact hσ (hout σ h)),
    Finset.sum_image hinj]
  have hterm : ∀ S ∈ T.powerset, ((Equiv.Perm.sign (flip S) : ℤ) : ℝ) *
      ∏ h ∈ T, solidAngleForm (y h) ![L h (w (flip S h)), L h (w (flip S (p h)))] =
      ∏ h ∈ T, solidAngleForm (y h) ![L h (w h), L h (w (p h))] := by
    intro S hS
    have hS' := Finset.mem_powerset.1 hS
    have hfac : ∀ h ∈ T, solidAngleForm (y h) ![L h (w (flip S h)), L h (w (flip S (p h)))] =
        (if h ∈ S then -1 else 1) * solidAngleForm (y h) ![L h (w h), L h (w (p h))] := by
      intro h hh
      have hph : p h ∉ S := fun e => (hT h).1 hh (hS' e)
      by_cases hs : h ∈ S
      · simp only [happ, hs, hp h, true_or, or_true, if_true, solidAngleForm_eq, tripleDet]
        ring
      · simp [happ, hs, hph, hp h]
    rw [hsign S hS', Finset.prod_congr rfl hfac, Finset.prod_mul_distrib, Finset.prod_ite_mem,
      Finset.inter_eq_right.2 hS', Finset.prod_const, ← mul_assoc, ← mul_pow]
    simp
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powerset, nsmul_eq_mul]
  norm_num

/-- If up to multiples of the points the edge `h` sees, at the combination `z` of the vectors,
the coefficients `h` and `p h` of `f z` along `U h` and `V h`, the value is the determinant of
`f` times the product over the edges. -/
theorem pairForm_eq_det_mul_prod (hp : Function.Involutive p) (hT : ∀ h, h ∈ T ↔ p h ∉ T)
    (y : H → Space) (L : H → M →ₗ[ℝ] Space) (w : H → M) (f : (H → ℝ) →ₗ[ℝ] (H → ℝ))
    (U V : H → Space) (hL : ∀ h ∈ T, ∀ z, ∃ r : ℝ, L h (Fintype.linearCombination ℝ w z) =
      f z h • U h + f z (p h) • V h + r • y h) :
    pairForm hp hT y L w =
      LinearMap.det f * (2 ^ T.card * ∏ h ∈ T, solidAngleForm (y h) ![U h, V h]) := by
  have hne : ∀ h, p h ≠ h := fun h e => by
    have := hT h
    rw [e] at this
    tauto
  let G : H → (H → ℝ) →ₗ[ℝ] Space := fun h =>
    (LinearMap.proj (R := ℝ) (φ := fun _ : H => ℝ) h).smulRight (U h) +
      (LinearMap.proj (R := ℝ) (φ := fun _ : H => ℝ) (p h)).smulRight (V h)
  have hw : ∀ b, w b = Fintype.linearCombination ℝ w (Pi.basisFun ℝ H b) := fun b => by simp
  calc pairForm hp hT y L w = pairForm hp hT y (fun h => (G h).comp f) (Pi.basisFun ℝ H) := by
        simp only [pairForm_apply, LinearMap.comp_apply]
        refine Finset.sum_congr rfl fun σ _ =>
          congrArg (_ * ·) (Finset.prod_congr rfl fun h hh => ?_)
        obtain ⟨r, hr⟩ := hL h hh (Pi.basisFun ℝ H (σ h))
        obtain ⟨r', hr'⟩ := hL h hh (Pi.basisFun ℝ H (σ (p h)))
        rw [hw (σ h), hw (σ (p h)), hr, hr', solidAngleForm_add_radial]
        simp [G]
    _ = _ := by
        rw [pairForm_comp, pairForm_eq_prod hp hT y G _ fun h _ b hb hb' => by
          simp [G, Ne.symm hb, Ne.symm hb']]
        congr 2
        refine Finset.prod_congr rfl fun h _ => ?_
        simp [G, hne h, (hne h).symm]

/-- The value of a diagram's direction forms at permuted vectors that decouple edge by edge. -/
theorem directionFormValue_eq_det_mul_prod {t s : ℕ} (D : Diagram (Fin t) (Fin s))
    {S : Finset (HalfEdge (Fin t) (Fin s))} (hS : D.IsEdgeDirection S)
    (q : Fin t ⊕ Fin s → Space) (v : HalfEdge (Fin t) (Fin s) → Fin t ⊕ Fin s → Space)
    (π : Equiv.Perm (HalfEdge (Fin t) (Fin s)))
    (f : (HalfEdge (Fin t) (Fin s) → ℝ) →ₗ[ℝ] (HalfEdge (Fin t) (Fin s) → ℝ))
    (U V : HalfEdge (Fin t) (Fin s) → Space)
    (hL : ∀ h ∈ S, ∀ z, ∃ r : ℝ,
      edgeVelocity D h (Fintype.linearCombination ℝ (v ∘ π) z) =
        f z h • U h + f z (D.pair h) • V h +
          r • (q (Diagram.vertexOf (D.pair h)) - q (Diagram.vertexOf h))) :
    D.directionFormValue S q v = ((Equiv.Perm.sign π : ℤ) : ℝ) * (LinearMap.det f *
      ∏ h ∈ S, solidAngleForm (q (Diagram.vertexOf (D.pair h)) - q (Diagram.vertexOf h))
        ![U h, V h]) := by
  have h1 := pairForm_eq_det_mul_prod (pair_involutive D) (mem_iff_pair_notMem hS)
    (fun h => q (Diagram.vertexOf (D.pair h)) - q (Diagram.vertexOf h)) (edgeVelocity D) (v ∘ π) f
    U V hL
  rw [AlternatingMap.map_perm, Units.smul_def, zsmul_eq_mul] at h1
  have hsq : ((Equiv.Perm.sign π : ℤ) : ℝ) * ((Equiv.Perm.sign π : ℤ) : ℝ) = 1 := by
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
  rw [directionFormValue_eq_pairForm D hS, ← one_mul (pairForm _ _ _ _ v), ← hsq, mul_assoc, h1]
  field_simp

end Jacobi.Convergence
