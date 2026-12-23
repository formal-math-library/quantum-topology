/-
Blanchet's category with direct sums is modular.
-/
import Canon.Lemmas.Homfly.SUNSkein.VerlindeEquivalence
import Canon.Lemmas.TensorCat.CentralizerFunctor
import Canon.Lemmas.TensorCat.Equivalence.Modular

/-!
# The completion of `H^{N,K}` under direct sums

* `Homfly.SUNSkeinCategory.isModular_additiveCompletion`: it is modular, with one class of simple
  objects for each diagram of `Γ_{N,K}`.

It is read in the Verlinde category along `Homfly.SUNSkeinCategory.exists_verlindeEquivalence`.
-/

open CategoryTheory MonoidalCategory KazhdanWenzl YoungDiagram VerlindeSL

noncomputable section

namespace Homfly.SUNSkeinCategory

/-- **`H^{N,K}` with direct sums is modular**, and has as many simple objects as `Γ_{N,K}` has
diagrams. -/
theorem isModular_additiveCompletion {N K : ℕ} (hN : 2 ≤ N) (hK : 1 ≤ K) {x s : ℂˣ}
    (hx : IsPrimitiveRoot (x : ℂ) (2 * N * (N + K))) (hc : (x : ℂ) ^ N * (s : ℂ) = 1) :
    let H := TensorCat.additiveCompletion (SUNSkeinCategory ℂ N x s)
    TensorCat.IsModular ℂ (C := H) (TensorCat.additiveTwist (twist x s)) ∧
      Nat.card (TensorCat.SimpleClass H) = Nat.card (admissible N K) := by
  intro H
  have hnl : N < N + K := by omega
  have hKl : N + K - N = K := Nat.add_sub_cancel_left N K
  have hq : (s : ℂ) = ((x : ℂ) ^ N)⁻¹ := eq_inv_of_mul_eq_one_right hc
  have hl : orderOf (s ^ 2) = N + K :=
    orderOf_sq_of_isPrimitiveRoot (by omega) (by omega) hx hq
  let _ := Ver.braided hc
  have hFV : TensorCat.IsFusion ℂ (Ver s N).1 := Ver.isFusion s N hN (by omega)
  obtain ⟨hRig⟩ := hFV.rigid
  let hR : RightRigidCategory (Ver s N).1 := hRig.toRightRigidCategory
  have := hFV.monoidalPreadditiveB
  have := Ver.isIdempotentComplete s N
  obtain ⟨P, hP, hidem, F, hFb, hFa, hFl, hFe, hFt, hFy, -, -⟩ :=
    exists_verlindeEquivalence hN hK hx hc
  refine ⟨(TensorCat.isModular_iff_of_preservesTwist ℂ F hFt).2
    (Ver.isModular_twist hN hnl hx hq hc hR), ?_⟩
  let V : admissible N K → H := fun μ =>
    (TensorCat.additiveCompletion.embedding (SUNSkeinCategory ℂ N x s)).obj (young x s μ.1)
  have hsimp : ∀ μ, Simple (V μ) := fun μ => by
    obtain ⟨e⟩ := hFy μ.1 μ.2
    have := P.simple_T _ (Alc.ofReduced μ.1 (mem_reduced_of_admissible μ.2).1
      (mem_reduced_of_admissible μ.2).2)
    have : Simple (F.obj (V μ)) := Simple.of_iso e
    have : Simple ((F.asEquivalence.functor ⋙ F.asEquivalence.inverse).obj (V μ)) :=
      simple_obj F.inv (F.obj (V μ))
    exact Simple.of_iso (F.asEquivalence.unitIso.app (V μ))
  let f : admissible N K → TensorCat.SimpleClass H := fun μ =>
    @TensorCat.SimpleClass.mk H _ _ (V μ) (hsimp μ)
  refine (Nat.card_eq_of_bijective f ⟨fun μ ν h => ?_, fun a => ?_⟩).symm
  · obtain ⟨e⟩ := (@TensorCat.SimpleClass.mk_eq_mk_iff H _ _ _ _ (hsimp μ) (hsimp ν)).1 h
    obtain ⟨a⟩ := hFy μ.1 μ.2
    obtain ⟨b⟩ := hFy ν.1 ν.2
    exact Subtype.ext (Ver.eq_of_iso_reduced hN hl hnl hP hidem (mem_reduced_of_admissible μ.2).1
      (mem_reduced_of_admissible μ.2).2 (mem_reduced_of_admissible ν.2).1
      (mem_reduced_of_admissible ν.2).2 (a.symm ≪≫ F.mapIso e ≪≫ b))
  · obtain ⟨μ, h₁, h₂, ⟨e⟩⟩ := Ver.exists_reduced_of_simple hN hl hnl hP hidem (F.obj a.out)
      (simple_obj F a.out)
    have hμ : μ ∈ admissible N K := ⟨h₂.trans hKl.le, h₁⟩
    obtain ⟨b⟩ := hFy μ hμ
    have := hsimp ⟨μ, hμ⟩
    exact ⟨⟨μ, hμ⟩, ((TensorCat.SimpleClass.mk_eq_mk_iff _ _).2
      ⟨(F.preimageIso (e ≪≫ b.symm)).symm⟩).trans (TensorCat.SimpleClass.mk_out a)⟩

end Homfly.SUNSkeinCategory

end
