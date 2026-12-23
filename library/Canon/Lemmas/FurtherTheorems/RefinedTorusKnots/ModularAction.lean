/-
The action of SL(2, ℤ) on the operators of the space of the torus.
-/
import Canon.Lemmas.DAHA.TypeA.RootOfUnity.Clauses
import Canon.Lemmas.FurtherTheorems.RefinedTorusKnots.Density

/-!
# The action of `SL(2, ℤ)` by conjugation

At a level with a compatible root the matrices `S` and `T⁻¹` satisfy the relations of `SL(2, ℤ)`
up to scalars.  So conjugation by them is an action of `SL(2, ℤ)` on the operators of the space of
the torus, and it carries the operator of a symmetric function of the `X` to that of its image
under the automorphisms of the double affine Hecke algebra.

## Main results

* `FurtherTheorems.RefinedTorusKnots.existsUnique_modularAction`: the action.
* `FurtherTheorems.RefinedTorusKnots.actsOnTorusSpace_modularAction`: its values on symmetric
  functions.
-/

noncomputable section

open DAHA.TypeA Matrix

namespace FurtherTheorems.RefinedTorusKnots

/-- Conjugation by an invertible element, as an automorphism of an algebra. -/
def conjEquiv {K A : Type*} [Field K] [Ring A] [_root_.Algebra K A] : Aˣ →* (A ≃ₐ[K] A) where
  toFun u := AlgEquiv.ofAlgHom (conj u) (conj u⁻¹)
    (AlgHom.ext fun a => by simp [conj, mul_assoc]) (AlgHom.ext fun a => by simp [conj, mul_assoc])
  map_one' := AlgEquiv.ext fun a => by simp [conj]
  map_mul' u w := AlgEquiv.ext fun a => by simp [conj, mul_assoc]

/-- The value of a conjugation. -/
theorem conjEquiv_apply {K A : Type*} [Field K] [Ring A] [_root_.Algebra K A] (u : Aˣ) (a : A) :
    conjEquiv (K := K) u a = u.val * a * (u⁻¹).val :=
  rfl

variable {K : Type*} [Field K] {n M β : ℕ} [NeZero M] {r v : Kˣ}
  {P : (Fin (n + 1) → ZMod M) → Laurent K n}
  (hβ : 0 < β) (hM : β * (n + 1) < M) (hq : IsPrimitiveRoot (r ^ 2) M)
  (ht : v ^ 2 = (r ^ 2) ^ β)
  (hP : ∀ p, IsAdmissiblePoint β p → IsPointEigenvector (r ^ 2) v p (P p))

/-- Every matrix of `SL(2, ℤ)` is that of a word in `σ` and `τ₋`. -/
theorem exists_word (g : SpecialLinearGroup (Fin 2) ℤ) : ∃ h : FreeGroup (Fin 2),
    modularImage (FreeGroup.lift ![sigmaWord, FreeGroup.of 1] h) = g := by
  obtain ⟨w, rfl⟩ := modularImage_surjective g
  obtain ⟨h, hh, -⟩ := exists_sigma_minus_word.{0} w
  exact ⟨h, hh⟩

variable {S T : (Module.End K (TorusSpace n r v))ˣ}
  (hact : ∀ H ∈ finiteHeckeCentralizer n r v, ∀ A, ActsOnTorusSpace H A →
    ActsOnTorusSpace (tauWord n r v sigmaWord H) (S.val * A * (S⁻¹).val) ∧
      ActsOnTorusSpace (tauWord n r v (FreeGroup.of 1) H) ((T⁻¹).val * A * T.val))

include hβ hM hq ht hP hact in
/-- Conjugation by a word in `S` and `T⁻¹` realises the word in `σ` and `τ₋`. -/
theorem actsOnTorusSpace_word (h : FreeGroup (Fin 2)) {H : DAHA.TypeA.Algebra n (r ^ 2) v}
    (hH : H ∈ finiteHeckeCentralizer n r v) {A : Module.End K (TorusSpace n r v)}
    (hA : ActsOnTorusSpace H A) :
    ActsOnTorusSpace (tauWord n r v (FreeGroup.lift ![sigmaWord, FreeGroup.of 1] h) H)
      (conjEquiv (K := K) (FreeGroup.lift ![S, T⁻¹] h) A) :=
  actsOnTorusSpace_lift hβ hM hq ht hP (w := ![sigmaWord, FreeGroup.of 1]) (X := ![S, T⁻¹])
    (fun i H hH A' hA' => by
      fin_cases i
      · exact (hact H hH A' hA').1
      · simpa using (hact H hH A' hA').2) h H hH A hA

include hβ hM hq ht hP hact in
/-- A word of trivial matrix acts trivially by conjugation. -/
theorem conjEquiv_word_eq_one {h : FreeGroup (Fin 2)}
    (hh : modularImage (FreeGroup.lift ![sigmaWord, FreeGroup.of 1] h) = 1) :
    conjEquiv (K := K) (FreeGroup.lift ![S, T⁻¹] h) = 1 := by
  set w := FreeGroup.lift ![sigmaWord, FreeGroup.of 1] h
  set C := conjEquiv (K := K) (FreeGroup.lift ![S, T⁻¹] h)
  have hr : r * r * 1 = r ^ 2 := by rw [mul_one, sq]
  have hfix : ∀ (f : symmetricLaurent K n) (g : FreeGroup (Fin 2))
      (A : Module.End K (TorusSpace n r v)),
      ActsOnTorusSpace (tauWord n r v g (ofLaurent (f : Laurent K n))) A → C A = A :=
    fun f g A hA => by
      have hC := tauWord_mem_finiteHeckeCentralizer g
        (ofLaurent_mem_finiteHeckeCentralizer (r := r) (v := v) f.2)
      have h1 := actsOnTorusSpace_word hβ hM hq ht hP hact h hC hA
      rw [← AlgEquiv.mul_apply, ← map_mul, tauWord_eq_scalarTauWord,
        scalarTauWord_ofLaurent_eq hr (mem_symmetricLaurent.1 f.2) (h := g)
          (by rw [map_mul, hh, one_mul]) (by rw [map_mul, hh, one_mul])] at h1
      exact actsOnTorusSpace_unique h1 hA
  set D : Subalgebra K (Module.End K (TorusSpace n r v)) :=
    AlgHom.equalizer C.toAlgHom (AlgHom.id K _)
  have hD : D = ⊤ := eq_top_of_symmetric_mem hβ hM hq ht hP D
    (fun f A hA => hfix f 1 A (by rwa [map_one, AlgEquiv.one_apply])) fun f A hA => hfix
      ⟨invertVars (f : Laurent K n),
        mem_symmetricLaurent.2 (simpleSwap_invertVars (mem_symmetricLaurent.1 f.2))⟩ sigmaWord A
      (by rwa [tauWord_eq_scalarTauWord, scalarTauWord_sigma_ofLaurent hr, invertVars_invertVars])
  refine AlgEquiv.ext fun A => ?_
  have hA : A ∈ D := hD ▸ Algebra.mem_top
  exact hA

include hβ hM hq ht hP hact in
/-- **The action of `SL(2, ℤ)` on the operators of the space of the torus**: there is exactly one
in which `σ` is conjugation by `S` and `τ₋` is conjugation by `T⁻¹`. -/
theorem existsUnique_modularAction :
    ∃! ρ : SpecialLinearGroup (Fin 2) ℤ →*
        (Module.End K (TorusSpace n r v) ≃ₐ[K] Module.End K (TorusSpace n r v)),
      (∀ A, ρ (modularImage sigmaWord) A = S.val * A * (S⁻¹).val) ∧
        ∀ A, ρ lowerLetter A = (T⁻¹).val * A * T.val := by
  set φ : FreeGroup (Fin 2) →* SpecialLinearGroup (Fin 2) ℤ :=
    modularImage.comp (FreeGroup.lift ![sigmaWord, FreeGroup.of 1]) with hφ
  have hsurj : Function.Surjective φ := exists_word
  set ψ : FreeGroup (Fin 2) →*
      (Module.End K (TorusSpace n r v) ≃ₐ[K] Module.End K (TorusSpace n r v)) :=
    conjEquiv.comp (FreeGroup.lift ![S, T⁻¹])
  have hker : φ.ker ≤ ψ.ker := fun h hh =>
    conjEquiv_word_eq_one hβ hM hq ht hP hact hh
  have h0 : φ (FreeGroup.of 0) = modularImage sigmaWord := by simp [hφ]
  have h1 : φ (FreeGroup.of 1) = lowerLetter := by simp [hφ, modularImage]
  have hψ0 : ∀ A, ψ (FreeGroup.of 0) A = S.val * A * (S⁻¹).val := fun A => by
    rw [MonoidHom.comp_apply, FreeGroup.lift_apply_of, conjEquiv_apply, Matrix.cons_val_zero]
  have hψ1 : ∀ A, ψ (FreeGroup.of 1) A = (T⁻¹).val * A * T.val := fun A => by
    rw [MonoidHom.comp_apply, FreeGroup.lift_apply_of, conjEquiv_apply, Matrix.cons_val_one,
      Matrix.cons_val_zero, inv_inv]
  obtain ⟨ρ₀, hρ₀⟩ : ∃ ρ₀ : SpecialLinearGroup (Fin 2) ℤ →*
      (Module.End K (TorusSpace n r v) ≃ₐ[K] Module.End K (TorusSpace n r v)),
      ∀ h, ρ₀ (φ h) = ψ h :=
    ⟨φ.liftOfSurjective hsurj ⟨ψ, hker⟩, φ.liftOfRightInverse_comp_apply _ _ ⟨ψ, hker⟩⟩
  clear_value φ ψ
  refine ⟨ρ₀, ⟨fun A => ?_, fun A => ?_⟩, fun ρ hρ => MonoidHom.ext fun g => ?_⟩
  · rw [← hψ0, ← hρ₀, h0]
  · rw [← hψ1, ← hρ₀, h1]
  · have e0 : ρ (φ (FreeGroup.of 0)) = ψ (FreeGroup.of 0) := (congrArg ρ h0).trans
      (AlgEquiv.ext fun A => (hρ.1 A).trans (hψ0 A).symm)
    have e1 : ρ (φ (FreeGroup.of 1)) = ψ (FreeGroup.of 1) := (congrArg ρ h1).trans
      (AlgEquiv.ext fun A => (hρ.2 A).trans (hψ1 A).symm)
    have hcomp : ρ.comp φ = ψ := FreeGroup.ext_hom _ _ (Fin.forall_fin_two.2 ⟨e0, e1⟩)
    obtain ⟨h, rfl⟩ := hsurj g
    rw [hρ₀, ← hcomp, MonoidHom.comp_apply]

/-- The action of a matrix is conjugation by any word in `S` and `T⁻¹` of that matrix. -/
theorem modularAction_word
    {ρ : SpecialLinearGroup (Fin 2) ℤ →*
      (Module.End K (TorusSpace n r v) ≃ₐ[K] Module.End K (TorusSpace n r v))}
    (hσ : ∀ A, ρ (modularImage sigmaWord) A = S.val * A * (S⁻¹).val)
    (hτ : ∀ A, ρ lowerLetter A = (T⁻¹).val * A * T.val) (h : FreeGroup (Fin 2)) :
    ρ (modularImage (FreeGroup.lift ![sigmaWord, FreeGroup.of 1] h)) =
      conjEquiv (FreeGroup.lift ![S, T⁻¹] h) := by
  refine DFunLike.congr_fun (FreeGroup.ext_hom
    (ρ.comp (modularImage.comp (FreeGroup.lift ![sigmaWord, FreeGroup.of 1])))
    (conjEquiv.comp (FreeGroup.lift ![S, T⁻¹])) fun i => AlgEquiv.ext fun A => ?_) h
  rw [MonoidHom.comp_apply, MonoidHom.comp_apply, MonoidHom.comp_apply, FreeGroup.lift_apply_of,
    FreeGroup.lift_apply_of, conjEquiv_apply]
  match i with
  | 0 => rw [Matrix.cons_val_zero, Matrix.cons_val_zero, hσ]
  | 1 =>
    rw [Matrix.cons_val_one, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val_zero,
      inv_inv, ← hτ]
    simp [modularImage]

include hβ hM hq ht hP hact in
/-- **The action carries the operator of `f(X)`, for symmetric `f`, to that of its image under
the automorphisms of the algebra**: if the word `w` in `τ₊`, `τ₋` has a matrix with the same first
column as `g`, then `ŵ(f(X))` acts as `g` carries `f(X)`. -/
theorem actsOnTorusSpace_modularAction
    {ρ : SpecialLinearGroup (Fin 2) ℤ →*
      (Module.End K (TorusSpace n r v) ≃ₐ[K] Module.End K (TorusSpace n r v))}
    (hσ : ∀ A, ρ (modularImage sigmaWord) A = S.val * A * (S⁻¹).val)
    (hτ : ∀ A, ρ lowerLetter A = (T⁻¹).val * A * T.val) {f : Laurent K n}
    (hf : f ∈ symmetricLaurent K n) {A : Module.End K (TorusSpace n r v)}
    (hA : ActsOnTorusSpace (ofLaurent f) A) {g : SpecialLinearGroup (Fin 2) ℤ}
    {w : FreeGroup (Fin 2)} (h0 : (modularImage w).1 0 0 = g.1 0 0)
    (h1 : (modularImage w).1 1 0 = g.1 1 0) :
    ActsOnTorusSpace (tauWord n r v w (ofLaurent f)) (ρ g A) := by
  obtain ⟨h, rfl⟩ := exists_word g
  rw [modularAction_word hσ hτ, tauWord_eq_scalarTauWord,
    scalarTauWord_ofLaurent_eq (by rw [mul_one, sq]) (mem_symmetricLaurent.1 hf) h0 h1]
  exact actsOnTorusSpace_word hβ hM hq ht hP hact h (ofLaurent_mem_finiteHeckeCentralizer hf) hA

end FurtherTheorems.RefinedTorusKnots

end
