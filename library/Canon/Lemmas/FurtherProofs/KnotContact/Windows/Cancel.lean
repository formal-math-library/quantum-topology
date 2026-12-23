import Canon.Lemmas.FurtherProofs.KnotContact.Windows.Cylinder

/-!
# Cancelling one pair of generators

In a semifree algebra a generator `x` with `∂ x = u y + α`, where `u` is a unit and `α` does not
involve `x` and `y`, cancels with `y`: the quotient by `x` and `∂ x` is semifree on the other
generators and stably equivalent to the given algebra.
-/

noncomputable section

namespace KnotContact.Windows

open NgDGA

variable {R : Type*} [CommRing R] {W Z : Type*}

/-- A pair of generators `x`, `y` with `∂ x = u y + α`, where `α` does not involve them, cancels:
the quotient by `x` and `∂ x` is a semifree algebra on the other generators, stably equivalent to
the given one. -/
theorem IsSemifree.cancel [Finite Z] {deg : W → ℕ} {D : W → FreeAlgebra R W}
    (hD : IsSemifree deg D) (e : Z ⊕ (Unit ⊕ Unit) ≃ W)
    (hdeg : deg (e (.inr (.inl ()))) = deg (e (.inr (.inr ()))) + 1) (u : Rˣ) (α : FreeAlgebra R Z)
    (h : D (e (.inr (.inl ()))) = (u : R) • FreeAlgebra.ι R (e (.inr (.inr ()))) +
      rename R (fun z => e (.inl z)) α) :
    ∃ π : FreeAlgebra R W →ₐ[R] FreeAlgebra R Z,
      (∀ z, π (FreeAlgebra.ι R (e (.inl z))) = FreeAlgebra.ι R z) ∧
      π (FreeAlgebra.ι R (e (.inr (.inl ())))) = 0 ∧
      π (FreeAlgebra.ι R (e (.inr (.inr ())))) = -(((u⁻¹ : Rˣ) : R) • α) ∧
      IsSemifree (fun z => deg (e (.inl z))) (fun z => π (D (e (.inl z)))) ∧
      StableEquiv deg D (fun z => deg (e (.inl z))) fun z => π (D (e (.inl z))) := by
  let x := e (.inr (.inl ()))
  let y := e (.inr (.inr ()))
  let degZ : Z → ℕ := fun z => deg (e (.inl z))
  let lift (a : FreeAlgebra R Z) : FreeAlgebra R W →ₐ[R] FreeAlgebra R Z :=
    FreeAlgebra.lift R fun w =>
      Sum.elim (FreeAlgebra.ι R) (Sum.elim (fun _ => 0) fun _ => a) (e.symm w)
  have hl : ∀ a z, lift a (FreeAlgebra.ι R (e (.inl z))) = FreeAlgebra.ι R z := fun a z => by
    simp [lift]
  have hlx : ∀ a, lift a (FreeAlgebra.ι R x) = 0 := fun a => by simp [lift, x]
  have hly : ∀ a, lift a (FreeAlgebra.ι R y) = a := fun a => by simp [lift, y]
  have hlr : ∀ a p, lift a (rename R (fun z => e (.inl z)) p) = p := fun a p => by
    have : (lift a).comp (rename R fun z => e (.inl z)) = AlgHom.id R _ := by
      ext z
      simp [hl]
    exact DFunLike.congr_fun this p
  have hmem : ∀ a ∈ homog R degZ (deg y), ∀ w,
      lift a (FreeAlgebra.ι R w) ∈ homog R degZ (deg w) := by
    intro a ha w
    obtain ⟨w, rfl⟩ := e.surjective w
    rcases w with z | ⟨⟩ | ⟨⟩
    · rw [hl]
      exact ι_mem_homog degZ z
    · rw [show e (.inr (.inl ())) = x from rfl, hlx]
      exact zero_mem _
    · rw [show e (.inr (.inr ())) = y from rfl, hly]
      exact ha
  have hα : α ∈ homog R degZ (deg y) := by
    have h1 := hD.mem_homog x
    rw [show D x = _ from h, show deg x = deg y + 1 from hdeg, Nat.add_sub_cancel] at h1
    have h2 := map_mem_homog (hmem 0 (zero_mem _)) h1
    rwa [map_add, map_smul, hly, smul_zero, zero_add, hlr] at h2
  have hβ : -(((u⁻¹ : Rˣ) : R) • α) ∈ homog R degZ (deg y) := neg_mem (Submodule.smul_mem _ _ hα)
  let π := lift (-(((u⁻¹ : Rˣ) : R) • α))
  let dZ : Z → FreeAlgebra R Z := fun z => π (D (e (.inl z)))
  have hpar : ∀ p, parity R degZ (π p) = π (parity R deg p) := parity_map (hmem _ hβ)
  have hsub : ∀ p, π (signedDer deg D (rename R (fun z => e (.inl z)) p)) =
      signedDer degZ dZ p := by
    intro p
    induction p using FreeAlgebra.induction with
    | grade0 r => simp
    | grade1 z => simp [dZ]
    | mul a b ha hb =>
      rw [map_mul, signedDer_mul, map_add, map_mul, map_mul, ha, hb, ← hpar, signedDer_mul]
      simp only [π, hlr]
    | add a b ha hb => simp [ha, hb]
  have hπD : ∀ w, π (D w) = signedDer degZ dZ (π (FreeAlgebra.ι R w)) := by
    intro w
    obtain ⟨w, rfl⟩ := e.surjective w
    rcases w with z | ⟨⟩ | ⟨⟩
    · simp only [π, hl, signedDer_ι]
      rfl
    · rw [h, map_add, map_smul]
      simp only [π, hlr]
      rw [show e (.inr (.inl ())) = x from rfl, hlx, show e (.inr (.inr ())) = y from rfl, hly]
      simp [smul_smul]
    · have h1 := hD.signedDer_eq_zero x
      rw [show D x = _ from h, map_add, map_smul, signedDer_ι] at h1
      have h2 := congrArg π h1
      rw [map_add, map_smul, hsub, map_zero] at h2
      simp only [π] at h2 ⊢
      rw [show e (.inr (.inr ())) = y from rfl] at h2 ⊢
      rw [hly, map_neg, map_smul, eq_neg_of_add_eq_zero_right h2]
      simp [smul_smul]
  have hdZ : IsSemifree degZ dZ := by
    refine ⟨fun z => map_mem_homog (hmem _ hβ) (hD.mem_homog _), fun z hz => ?_, fun z => ?_⟩
    · rw [show dZ z = π (D (e (.inl z))) from rfl, hD.eq_zero _ hz, map_zero]
    · rw [show dZ z = π (D (e (.inl z))) from rfl,
        intertwine (hmem _ hβ) fun w => (hπD w).symm, hD.signedDer_eq_zero, map_zero]
  refine ⟨π, hl _, hlx _, hly _, hdZ, ?_⟩
  have he : ∀ w, deg (e w) = stabDeg degZ (fun _ : Unit => deg y) w := by
    rintro (z | ⟨⟩ | ⟨⟩)
    exacts [rfl, hdeg, rfl]
  classical
  obtain ⟨F, hF, h'⟩ := exists_tame_chain_of_cancellation_equiv e he hD.mem_homog
    hD.signedDer_eq_zero hD.eq_zero hdZ.mem_homog hdZ.signedDer_eq_zero hdZ.eq_zero π (hmem _ hβ)
    hπD (fun _ => hlx _) (hl _) (fun w => if w = y then 1 else 0) (fun _ => u) fun _ => by
      rw [h, add_sub_cancel_left]
      refine rename_mem_adjoin (s := Set.univ) (fun z _ => ?_)
        (by simp [FreeAlgebra.adjoin_range_ι])
      have : e (.inl z) ≠ y := e.injective.ne nofun
      simp [this, y]
  refine .of_chainEquiv_stab (k := fun _ : Unit => deg y) (.trans (.of_equiv e.symm (fun w => ?_)
    fun w => ?_) (.of_tame hF h'))
  · rw [← he, e.apply_symm_apply]
  · rw [e.apply_symm_apply]

end KnotContact.Windows
