/-
Contractions of holonomic algebras.
-/
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.Contraction.Stages
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.Holonomic.InvariantQuotient

/-!
# Contractions keep Hamiltonian algebras holonomic

A contraction along one pair is the reduction by the diagonal action of the pair; more pairs go
in stages.

## Main results

* `GarsideBaxter.MooreTachikawa.IsContraction.isHolonomic`: contractions are holonomic.
-/

noncomputable section

open RightComodule
open HamiltonianAlgebra (isomorphic_iff)

namespace GarsideBaxter.MooreTachikawa

/-- A Poisson algebra isomorphic to a holonomic one is holonomic. -/
theorem IsHolonomic.of_algEquiv {A B : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
    {P : PoissonAlgebra ℂ A} {Q : PoissonAlgebra ℂ B} (hP : IsHolonomic P) (e : A ≃ₐ[ℂ] B)
    (he : ∀ a b, e (P.bracket a b) = Q.bracket (e a) (e b)) : IsHolonomic Q := by
  intro K _ _ _ φ δ hδ hker
  let L : (A →ₗ[ℂ] K) →ₗ[K] B →ₗ[ℂ] K :=
    { toFun := fun u ↦ u ∘ₗ e.symm.toLinearMap
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have h := hP K (φ.comp e.toAlgHom) (δ ∘ₗ e.toLinearMap)
    (fun a b ↦ by simpa using hδ (e a) (e b)) fun a ha ↦ hker _ ha
  have hle : (Submodule.span K (Set.range fun a ↦
      (φ.comp e.toAlgHom).toLinearMap ∘ₗ P.bracket a)).map L ≤
      Submodule.span K (Set.range fun b ↦ φ.toLinearMap ∘ₗ Q.bracket b) := by
    rw [Submodule.map_span_le]
    rintro _ ⟨a, rfl⟩
    exact Submodule.subset_span ⟨e a, LinearMap.ext fun b ↦ by simp [L, he]⟩
  exact (show δ = L (δ ∘ₗ e.toLinearMap) from LinearMap.ext fun b ↦ by simp [L]) ▸
    hle ⟨_, h, rfl⟩

variable {G : ComplexAlgebraicGroup} [Algebra.Smooth ℂ G.functions] {μ : G.functions →ₗ[ℂ] ℂ}

/-- A contraction of a holonomic algebra is holonomic. -/
theorem IsContraction.isHolonomic (hμ : IsNormalizedIntegral μ) {α β κ : Type} [Finite κ]
    {X : HamiltonianAlgebra fun _ : α ↦ G} [Algebra.FiniteType ℂ X.carrier]
    (hX : IsHolonomic X.poisson) {i j : κ → α} {e : β → α}
    (he : Function.Injective (Sum.elim e (Sum.elim i j))) {Z : HamiltonianAlgebra fun _ : β ↦ G}
    (hZ : IsContraction X i j e Z) : IsHolonomic Z.poisson := by
  obtain ⟨n, ⟨σ⟩⟩ := Finite.exists_equiv_fin κ
  replace hZ := hZ.comp_equiv σ.symm
  replace he : Function.Injective (Sum.elim e (Sum.elim (i ∘ σ.symm) (j ∘ σ.symm))) := by
    rw [show Sum.elim e (Sum.elim (i ∘ σ.symm) (j ∘ σ.symm)) =
      Sum.elim e (Sum.elim i j) ∘ Sum.map id (Sum.map σ.symm σ.symm) from funext fun x ↦ by
        rcases x with x | x | x <;> rfl]
    exact he.comp (Function.injective_id.sumMap (σ.symm.injective.sumMap σ.symm.injective))
  generalize i ∘ σ.symm = i, j ∘ σ.symm = j at hZ he
  clear σ
  induction n generalizing β Z with
  | zero =>
    obtain ⟨π, hπ⟩ := hZ
    exact hX.invariantQuotient hμ (HamiltonianAction.trivial X.poisson G)
      (fun x ↦ ⟨fun _ g ↦ HamiltonianAction.trivial_act g x,
        fun _ ↦ mem_pairInvariants.mpr fun k ↦ k.elim0⟩)
      (fun g x hx ↦ by rwa [HamiltonianAction.trivial_act]) (fun ξ ↦ by simp)
      hπ.isInvariantQuotient hπ.bracket
  | succ n ih =>
    let i₁ : Fin n → α := i ∘ Fin.castSucc
    let j₁ : Fin n → α := j ∘ Fin.castSucc
    let e₁ : β ⊕ (Unit ⊕ Unit) → α :=
      Sum.elim e (Sum.elim (fun _ ↦ i (Fin.last n)) fun _ ↦ j (Fin.last n))
    let r : (β ⊕ (Unit ⊕ Unit)) ⊕ (Fin n ⊕ Fin n) → β ⊕ (Fin (n + 1) ⊕ Fin (n + 1)) :=
      Sum.elim (Sum.map id (Sum.map (fun _ ↦ Fin.last n) fun _ ↦ Fin.last n))
        (Sum.inr ∘ Sum.map Fin.castSucc Fin.castSucc)
    have hr : Function.Injective r := by
      rintro ((a | a | a) | a | a) ((b | b | b) | b | b) h <;>
        simp [r, Fin.castSucc_ne_last, (Fin.castSucc_ne_last _).symm] at h ⊢ <;> exact h
    have he₁ : Function.Injective (Sum.elim e₁ (Sum.elim i₁ j₁)) := by
      rw [show Sum.elim e₁ (Sum.elim i₁ j₁) = Sum.elim e (Sum.elim i j) ∘ r from funext fun x ↦ by
        rcases x with (x | x | x) | x | x <;> rfl]
      exact he.comp hr
    obtain ⟨Y, hY⟩ := exists_isContraction he₁ (X := X)
    have hYh : IsHolonomic Y.poisson := ih i₁ j₁ hY he₁
    have : Algebra.FiniteType ℂ Y.carrier := hY.finiteType hμ (injective_pairs he₁)
    let i' : Unit → β ⊕ (Unit ⊕ Unit) := Sum.inr ∘ Sum.inl
    let j' : Unit → β ⊕ (Unit ⊕ Unit) := Sum.inr ∘ Sum.inr
    have he' : Function.Injective (Sum.elim Sum.inl (Sum.elim i' j')) := by
      rintro (a | a | a) (b | b | b) h <;> simp [i', j'] at h ⊢
      exact h
    obtain ⟨W, hW⟩ := exists_isContraction he' (X := Y)
    have hWZ : W.Isomorphic Z := by
      refine IsContraction.isomorphic ?_ hZ
      have h := (hY.stages hμ he₁ he' hW).comp_equiv
        (finSumFinEquiv.symm.trans ((Equiv.refl (Fin n)).sumCongr finOneEquiv))
      convert h using 1
      all_goals first
        | rfl
        | funext k
          refine Fin.lastCases ?_ (fun k ↦ ?_) k <;>
            simp [i₁, j₁, e₁, i', j', finSumFinEquiv_symm_apply_castAdd, Fin.castSucc]
    obtain ⟨f, hf, -, -⟩ := isomorphic_iff.1 hWZ
    refine IsHolonomic.of_algEquiv ?_ f hf
    obtain ⟨π, hπ⟩ := hW
    obtain ⟨d, hd, hdm⟩ := exists_pairAction Y (injective_pairs he') ()
    exact hYh.invariantQuotient hμ d
      (fun x ↦ mem_pairInvariants.trans
        ⟨fun h g ↦ by rw [hd]; exact h () g, fun h _ g ↦ by rw [← hd]; exact h g⟩)
      (fun g x hx ↦ hd g ▸ pairAct_mem_radical (injective_pairs he') () g hx)
      (fun ξ ↦ Ideal.le_radical (Ideal.subset_span (Set.mem_range.mpr ⟨((), ξ), (hdm ξ).symm⟩)))
      hπ.isInvariantQuotient hπ.bracket

end GarsideBaxter.MooreTachikawa
