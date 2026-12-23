import Canon.Lemmas.GarsideBaxter.Baxter.TensorList
import Canon.Lemmas.GarsideBaxter.Loop.Coproduct
import Canon.Lemmas.QuantumGroup.QuantumAffine.BorelModules
import Canon.Lemmas.QuantumGroup.QuantumAffine.Trivial

/-!
# Existence of tensor products of modules over the Borel algebra

A coproduct of the Borel algebra makes `M ⊗ N` a tensor product of any two modules, and the
counit makes the ground field an empty one.

## Main statements

* `GarsideBaxter.Borel.isTensorProduct_pair`
* `GarsideBaxter.Borel.exists_isTensorProduct_pair`
* `GarsideBaxter.Borel.exists_counit`, `GarsideBaxter.Borel.exists_isTensorProduct_zero`
* `GarsideBaxter.Borel.exists_isTensorProduct`
-/

open TensorProduct Module QuantumGroup QuantumGroup.QuantumAffine
open scoped ModuleCat

namespace GarsideBaxter.Borel

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}

/-- An identification of `T` with `A ⊗ B` under which the generators act by the coproduct makes
`T` a tensor product of the pair. -/
theorem isTensorProduct_pair {A B T : ModuleCat.{0} (borel C q)} (ψ : A ⊗[ℂ] B ≃ₗ[ℂ] T)
    (hk : ∀ s i a b, QuantumAffine.Borel.k C q s i • ψ (a ⊗ₜ b) =
      ψ ((QuantumAffine.Borel.k C q s i • a) ⊗ₜ (QuantumAffine.Borel.k C q s i • b)))
    (he : ∀ i a b, QuantumAffine.Borel.e C q i • ψ (a ⊗ₜ b) =
      ψ ((QuantumAffine.Borel.e C q i • a) ⊗ₜ b) +
        ψ ((QuantumAffine.Borel.k C q 1 i • a) ⊗ₜ (QuantumAffine.Borel.e C q i • b)))
    (h0 : ∀ p a b, eNought C q p • ψ (a ⊗ₜ b) = ψ ((eNought C q p • a) ⊗ₜ b) +
      ψ ((QuantumAffine.Borel.kZero C q 1 • a) ⊗ₜ (eNought C q p • b))) :
    QuantumAffine.Borel.IsTensorProduct C q ![A, B] T := by
  let S : Fin 2 → Type := fun r => ↥(![A, B] r)
  let χ : (⨂[ℂ] r, ↥(![A, B] r)) ≃ₗ[ℂ] T :=
    ((Baxter.consEquiv S).trans (TensorProduct.congr (LinearEquiv.refl ℂ _)
      (PiTensorProduct.subsingletonEquiv (s := fun r : Fin 1 => S r.succ) (0 : Fin 1)))).trans ψ
  have hχ : ∀ w : (r : Fin 2) → S r,
      χ (PiTensorProduct.tprod ℂ w) = ψ ((w 0 : A) ⊗ₜ[ℂ] (w 1 : B)) := fun w => by
    change ψ (TensorProduct.congr (LinearEquiv.refl ℂ (S 0))
      (PiTensorProduct.subsingletonEquiv (s := fun r : Fin 1 => S r.succ) (0 : Fin 1))
      (Baxter.consEquiv S (PiTensorProduct.tprod ℂ w))) = _
    rw [Baxter.consEquiv_tprod, TensorProduct.congr_tmul, LinearEquiv.refl_apply,
      PiTensorProduct.subsingletonEquiv_apply_tprod]
    rfl
  refine ⟨χ, fun v => ⟨fun s i => ?_, fun i => ?_, fun l j h => ?_⟩⟩
  · rw [hχ, hχ]
    exact hk s i _ _
  · rw [hχ, Fin.sum_univ_two, hχ, hχ]
    exact he i _ _
  · rw [hχ, Fin.sum_univ_two, hχ, hχ]
    exact h0 ⟨(l, j), h⟩ _ _

/-- **Binary tensor products exist.** -/
theorem exists_isTensorProduct_pair {Δ : borel C q →ₐ[ℂ] borel C q ⊗[ℂ] borel C q}
    (hΔ : ∀ a, Δ (generatorMap C q a) = comulGen C q a) (A B : ModuleCat.{0} (borel C q)) :
    ∃ T, QuantumAffine.Borel.IsTensorProduct C q ![A, B] T := by
  let τ : borel C q →ₐ[ℂ] End ℂ (A ⊗[ℂ] B) :=
    (Module.endTensorEndAlgHom.comp
      (Algebra.TensorProduct.map (Algebra.lsmul ℂ ℂ A) (Algebra.lsmul ℂ ℂ B))).comp Δ
  have hτ : ∀ g z, generatorMap C q g • RepModule.toCat τ z = RepModule.toCat τ
      ((Module.endTensorEndAlgHom (R := ℂ) (S := ℂ) (A := ℂ) (M := A) (N := B))
        (Algebra.TensorProduct.map (Algebra.lsmul ℂ ℂ A) (Algebra.lsmul ℂ ℂ B)
          (comulGen C q g)) z) := fun g z => by
    rw [RepModule.smul_toCat]
    exact congrArg _ (LinearMap.congr_fun
      (congrArg (fun x => Module.endTensorEndAlgHom
        (Algebra.TensorProduct.map (Algebra.lsmul ℂ ℂ A) (Algebra.lsmul ℂ ℂ B) x)) (hΔ g)) z)
  refine ⟨RepModule.cat τ, isTensorProduct_pair (RepModule.toCat τ) (fun s i a b => ?_)
    (fun i a b => ?_) fun p a b => ?_⟩
  · exact (hτ (.inl (s, i)) _).trans rfl
  · refine (hτ (.inr (.inl i)) _).trans ?_
    simp [comulGen, Module.endTensorEndAlgHom_apply, TensorProduct.AlgebraTensorModule.map_tmul]
  · refine (hτ (.inr (.inr p)) _).trans ?_
    simp [comulGen, Module.endTensorEndAlgHom_apply, TensorProduct.AlgebraTensorModule.map_tmul]

/-- **The counit of the Borel algebra**: `k_i ↦ 1` and `e_0, e_i ↦ 0`. -/
theorem exists_counit : ∃ ε : borel C q →ₐ[ℂ] ℂ, ∀ a,
    ε (generatorMap C q a) = match a with
      | .inl _ => 1
      | .inr _ => 0 := by
  let R : QuantumLoop C q →ₐ[ℂ] ℂ := RingQuot.liftAlgHom ℂ ⟨trivialHom C q, by
    rintro _ _ ⟨rfl, rfl⟩
    simp [trivialHom, cHalf, freeC, trivialGen]⟩
  have hR : ∀ u, R (toLoop C q u) = trivialHom C q u :=
    fun u => RingQuot.liftAlgHom_mkAlgHom_apply ℂ _ _ u
  refine ⟨R.comp (borel C q).val, fun a => ?_⟩
  rcases a with ⟨s, i⟩ | i | ⟨⟨l, j⟩, h⟩
  · refine (hR _).trans ?_
    simp [trivialHom, QuantumAffine.k, freeK, trivialGen]
  · refine (hR _).trans ?_
    simp [trivialHom, QuantumAffine.x, freeX, trivialGen]
  · refine (hR (eZero C q l j)).trans ?_
    rw [eZero, map_mul]
    suffices h : trivialHom C q (l.foldr (wOperator C q (-1)) (x C q (-1) j 1)) = 0 by simp [h]
    clear h
    induction l with
    | nil => simp [trivialHom, QuantumAffine.x, freeX, trivialGen]
    | cons i l ih => simp [wOperator, map_sub, map_mul, ih]

/-- **Empty tensor products exist**: the trivial module. -/
theorem exists_isTensorProduct_zero (M : Fin 0 → ModuleCat.{0} (borel C q)) :
    ∃ T, QuantumAffine.Borel.IsTensorProduct C q M T ∧ Module.finrank ℂ T = 1 := by
  obtain ⟨ε, hε⟩ := exists_counit (C := C) (q := q)
  let τ : borel C q →ₐ[ℂ] End ℂ ℂ := (Algebra.lmul ℂ ℂ).comp ε
  let φ : (⨂[ℂ] r, M r) ≃ₗ[ℂ] RepModule.cat τ :=
    (PiTensorProduct.isEmptyEquiv (Fin 0)).trans (RepModule.toCat τ)
  refine ⟨RepModule.cat τ, ⟨φ, fun v => ⟨fun s i => ?_, fun i => ?_, fun l j h => ?_⟩⟩, ?_⟩
  · have h1 : ε (QuantumAffine.Borel.k C q s i) = 1 := hε (.inl (s, i))
    rw [Subsingleton.elim (fun r => QuantumAffine.Borel.k C q s i • v r) v]
    simp [φ, τ, RepModule.smul_toCat, h1]
  · have h1 : ε (QuantumAffine.Borel.e C q i) = 0 := hε (.inr (.inl i))
    simp [φ, τ, RepModule.smul_toCat, h1]
  · have h1 : ε (eNought C q ⟨(l, j), h⟩) = 0 := hε (.inr (.inr ⟨(l, j), h⟩))
    rw [eNought] at h1
    simp [φ, τ, RepModule.smul_toCat, h1]
  · rw [(RepModule.toCat τ).symm.finrank_eq, Module.finrank_self]

/-- **Finite tensor products exist.** -/
theorem exists_isTensorProduct {Δ : borel C q →ₐ[ℂ] borel C q ⊗[ℂ] borel C q}
    (hΔ : ∀ a, Δ (generatorMap C q a) = comulGen C q a) {n : ℕ}
    (M : Fin n → ModuleCat.{0} (borel C q)) :
    ∃ T, QuantumAffine.Borel.IsTensorProduct C q M T := by
  obtain ⟨T, hT, -⟩ := Baxter.exists_isTensorProduct_of_binary (C := C) (q := q) (fun _ => True)
    (fun M => let ⟨T, hT, _⟩ := exists_isTensorProduct_zero M; ⟨T, hT, trivial⟩)
    (fun A B _ _ => let ⟨T, hT⟩ := exists_isTensorProduct_pair hΔ A B; ⟨T, hT, trivial⟩)
    n M fun _ => trivial
  exact ⟨T, hT⟩

end GarsideBaxter.Borel
