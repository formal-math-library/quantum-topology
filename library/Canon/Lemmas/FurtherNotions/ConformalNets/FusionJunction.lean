/-
Representations of a conformal net on a fusion, for an interval that meets both factors.
-/
import Canon.Lemmas.ConformalNet.HaagDuality
import Canon.Lemmas.VonNeumann.ConnesFusion.FirstFactorRep

/-!
# An interval across the junction of a fusion

Let the algebra of one half of an interval act on a Connes fusion through the first factor and that
of the other half through the second. If an isometry of the first factor into the standard space
turns the operators of the first half into elements of the middle algebra, and these act on the
second factor as the first half does in a representation of the whole interval there, then the two
actions come from a normal representation of the whole interval on the fusion.

## Main results

* `FurtherNotions.ConformalNets.exists_rep_of_pieces`: a representation from its restrictions to two
  halves, inside a larger one.
* `FurtherNotions.ConformalNets.exists_rep_of_junction`: the representation on the fusion.
-/

open ConformalNet ConformalNet.Net VonNeumannAlgebra

noncomputable section

namespace FurtherNotions.ConformalNets

variable {A : Net} {I J K : Interval} (i : Interval.Emb I K) (j : Interval.Emb J K)

/-- If an isometry carries operators for the two halves of an interval to a representation of the
interval, they come from a representation of the interval themselves. -/
theorem exists_rep_of_pieces (hA : A.IsConformal) (hcov : i.range ∪ j.range = K.carrier)
    {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (π : (A.alg K).Elements →⋆ₐ[ℂ] (F →L[ℂ] F)) (hπ : IsNormalMap fun x => π x)
    (σ : (A.alg I).Elements → (E →L[ℂ] E)) (σ' : (A.alg J).Elements → (E →L[ℂ] E))
    (Ψ : E →ₗᵢ[ℂ] F) (h : ∀ a v, Ψ (σ a v) = π (A.map i a) (Ψ v))
    (h' : ∀ a v, Ψ (σ' a v) = π (A.map j a) (Ψ v)) :
    ∃ f : (A.alg K).Elements →⋆ₐ[ℂ] (E →L[ℂ] E), IsNormalMap (fun x => f x) ∧
      (∀ a, f (A.map i a) = σ a) ∧ ∀ a, f (A.map j a) = σ' a := by
  obtain ⟨f, hf, hfπ⟩ := exists_rep_of_isometry (hA.le_generated i j hcov) π hπ Ψ (by
    rintro _ (⟨a, rfl⟩ | ⟨a, rfl⟩)
    · exact ⟨A.map i a, rfl, fun v => ⟨⟨_, h a v⟩, σ (star a) v, by rw [← A.map_star]; exact h _ v⟩⟩
    · exact ⟨A.map j a, rfl, fun v =>
        ⟨⟨_, h' a v⟩, σ' (star a) v, by rw [← A.map_star]; exact h' _ v⟩⟩)
  exact ⟨f, hf,
    fun a => ContinuousLinearMap.ext fun v => Ψ.injective ((hfπ _ v).trans (h a v).symm),
    fun a => ContinuousLinearMap.ext fun v => Ψ.injective ((hfπ _ v).trans (h' a v).symm)⟩

variable {H H' H'' : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']
  [NormedAddCommGroup H''] [InnerProductSpace ℂ H''] [CompleteSpace H'']
  {M : VonNeumannAlgebra H} {N : VonNeumannAlgebra H'} {P : VonNeumannAlgebra H''}
  {S : StandardForm N} {X : Bimodule M N} {Y : Bimodule N P}

/-- **An interval across the junction.** One half acts through operators `b` of the first factor
that the isometry `v` into the standard space turns into elements `n` of the middle algebra, the
other half through the second factor. -/
theorem exists_rep_of_junction (hA : A.IsConformal) (hcov : i.range ∪ j.range = K.carrier)
    (F : RelativeTensorProduct S X Y) (v : X.space →L[ℂ] S.space)
    (hv : ContinuousLinearMap.adjoint v ∘L v = 1)
    (hr : ∀ y, v ∘L (X.right y).unop = (S.right y).unop ∘L v)
    (π : (A.alg K).Elements →⋆ₐ[ℂ] (Y.space →L[ℂ] Y.space)) (hπ : IsNormalMap fun x => π x)
    (σ : (A.alg I).Elements → (F.toBimodule.space →L[ℂ] F.toBimodule.space))
    (σ' : (A.alg J).Elements → (F.toBimodule.space →L[ℂ] F.toBimodule.space))
    (h : ∀ a, ∃ (b : X.space →L[ℂ] X.space) (n : N.toStarSubalgebra),
      (∀ y, b ∘L (X.right y).unop = (X.right y).unop ∘L b) ∧ v ∘L b = S.rep n ∘L v ∧
        Y.left n = π (A.map i a) ∧ ∀ (ξ ξ' : S.boundedVectors X) η,
          (ξ'.1 : S.space →L[ℂ] X.space) = b ∘L ξ.1 → σ a (F.tmul ξ η) = F.tmul ξ' η)
    (h' : ∀ a, (∀ n, π (A.map j a) ∘L Y.left n = Y.left n ∘L π (A.map j a)) ∧
      ∀ ξ η, σ' a (F.tmul ξ η) = F.tmul ξ (π (A.map j a) η)) :
    ∃ f : (A.alg K).Elements →⋆ₐ[ℂ] (F.toBimodule.space →L[ℂ] F.toBimodule.space),
      IsNormalMap (fun x => f x) ∧ (∀ a, f (A.map i a) = σ a) ∧ ∀ a, f (A.map j a) = σ' a := by
  obtain ⟨Ψ, hΨ, hΨ'⟩ := F.exists_isometry_of_standard v hv hr
  -- an operator of the fusion is carried to one of the second factor if this holds on tensors
  have ext : ∀ (t : F.toBimodule.space →L[ℂ] F.toBimodule.space) (c : Y.space →L[ℂ] Y.space),
      (∀ ξ η, Ψ (t (F.tmul ξ η)) = c (Ψ (F.tmul ξ η))) → ∀ z, Ψ (t z) = c (Ψ z) := fun t c ht =>
    DFunLike.congr_fun (F.ext_tmul (A := Ψ.toContinuousLinearMap ∘L t)
      (B := c ∘L Ψ.toContinuousLinearMap) ht)
  refine exists_rep_of_pieces i j hA hcov π hπ σ σ' Ψ (fun a => ext _ _ fun ξ η => ?_) fun a =>
    ext _ _ fun ξ η => ?_
  · obtain ⟨b, n, hb, hn, hnπ, hσ⟩ := h a
    rw [hσ ξ (S.boundedVectorsComp b hb ξ) η rfl, hΨ b n ξ _ η rfl hn, hnπ]
  · rw [(h' a).2, hΨ' _ (h' a).1]

end FurtherNotions.ConformalNets
