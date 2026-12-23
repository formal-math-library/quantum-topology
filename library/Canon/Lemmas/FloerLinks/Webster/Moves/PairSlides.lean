/-
Slides over cups composed along reduced products.
-/
import Canon.Lemmas.FloerLinks.Webster.Moves.CupCapReduction
import Canon.Lemmas.FloerLinks.Webster.Moves.SlideZigzag
import Canon.Lemmas.FloerLinks.Webster.Moves.TorTransitive
import Canon.Lemmas.GradedModule.GradedBimoduleIso

/-!
# A cup slid over a pair of strands

If a cup slides to a second place along `σ` and from there to a third along `τ`, and the lengths
of the two permutations add up, it slides to the third place along `τσ`. So a cup at the left end
of a row slides over the next two strands.

## Main results

* `FloerLinks.Webster.nonempty_prodBimodule_assoc`: the products of bimodules are associative.
* `FloerLinks.Webster.IsSlidingCup.trans`: two slides compose.
* `FloerLinks.Webster.isSlidingCup_pair`: the slide over two strands.
-/

universe u v w

open CategoryTheory MulOpposite
open RightGradedModuleCat RightGradedModuleCat.GradedBimodule

noncomputable section

namespace FloerLinks.Webster

section Assoc

variable {k : Type w} [CommRing k] {A B B' E : Type u} [Ring A] [Algebra k A] [Ring B]
  [Algebra k B] [Ring B'] [Algebra k B'] [Ring E] [Algebra k E] {𝒜 : ℤ → Submodule k A}
  [GradedAlgebra 𝒜] {ℬ : ℤ → Submodule k B} [GradedAlgebra ℬ] {ℬ' : ℤ → Submodule k B'}
  [GradedAlgebra ℬ'] {ℰ : ℤ → Submodule k E}

omit [GradedAlgebra 𝒜] in
/-- Products of graded bimodules are associative. -/
theorem nonempty_prodBimodule_assoc (X : GradedBimodule 𝒜 ℬ ℤ) (G : GradedBimodule ℬ ℬ' ℤ)
    (H : GradedBimodule ℬ' ℰ ℤ) :
    Nonempty (prodBimodule (prodBimodule X G) H ≅ prodBimodule X (prodBimodule G H)) := by
  let f : (prodBimodule (prodBimodule X G) H).carrier →+
      (prodBimodule X (prodBimodule G H)).carrier := assocFun G H X.toRight
  have hl : ∀ (a : A) (x : (prodBimodule (prodBimodule X G) H).carrier), f (a • x) = a • f x :=
    fun a x => DFunLike.congr_fun (balanced_ext (A := B')
      (M := (prodBimodule X G).carrier) (P := H.carrier)
      (f := f.comp (leftAct (prodBimodule X G) H a))
      (g := (leftAct X (prodBimodule G H) a).comp f)
      fun y h => DFunLike.congr_fun (balanced_ext (A := B) (M := X.carrier) (P := G.carrier)
        (f := (f.comp (leftAct (prodBimodule X G) H a)).comp
          ((tmulHom (A := B') (M := (prodBimodule X G).carrier)).flip h))
        (g := ((leftAct X (prodBimodule G H) a).comp f).comp
          ((tmulHom (A := B') (M := (prodBimodule X G).carrier)).flip h)) fun _ _ => rfl) y) x
  exact ⟨isoOfBijective
    ⟨f, hl, fun b x => assocFun_rightAct G H X.toRight b x,
      fun z x hx => assocFun_mem G H X.toRight hx⟩
    ⟨Function.LeftInverse.injective (tensorAssocInv_assocFun G H X.toRight),
      Function.RightInverse.surjective (assocFun_assocInv G H X.toRight)⟩⟩

omit [GradedAlgebra 𝒜] in
/-- `IsTorAcyclic.tensor_right` for the products of graded bimodules. -/
theorem isTorAcyclic_prodBimodule {X : GradedBimodule 𝒜 ℬ ℤ} {G : GradedBimodule ℬ ℬ' ℤ}
    {H : GradedBimodule ℬ' ℰ ℤ} (h₁ : IsTorAcyclic B X.carrier G.carrier)
    (hG : IsTorAcyclic B' G.carrier H.carrier)
    (h : IsTorAcyclic B' (prodBimodule X G).carrier H.carrier) :
    IsTorAcyclic B X.carrier (prodBimodule G H).carrier :=
  IsTorAcyclic.tensor_right h₁ hG h

/-- An isomorphism of graded bimodules as one of right modules. -/
def rightLinearEquivOfIso {G G' : GradedBimodule 𝒜 ℬ ℤ} (i : G ≅ G') :
    G.carrier ≃ₗ[Bᵐᵒᵖ] G'.carrier where
  toFun := i.hom.1
  map_add' := map_add i.hom.1
  map_smul' := i.hom.2.2.1
  invFun := i.inv.1
  left_inv x := DFunLike.congr_fun (congrArg Subtype.val i.hom_inv_id) x
  right_inv x := DFunLike.congr_fun (congrArg Subtype.val i.inv_hom_id) x

/-- An isomorphism of graded bimodules as one of left modules. -/
def leftLinearEquivOfIso {G G' : GradedBimodule 𝒜 ℬ ℤ} (i : G ≅ G') :
    G.carrier ≃ₗ[A] G'.carrier where
  toFun := i.hom.1
  map_add' := map_add i.hom.1
  map_smul' := i.hom.2.1
  invFun := i.inv.1
  left_inv x := DFunLike.congr_fun (congrArg Subtype.val i.hom_inv_id) x
  right_inv x := DFunLike.congr_fun (congrArg Subtype.val i.inv_hom_id) x

end Assoc

open FoamCat.Webster KLR KLR.CupCap QuantumGroup KLR.WStendhalDiagram

variable {I : Type u} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} [Fact (IsParameterPolynomials C Q)] {w : List I} {D : ℕ}
  [NeZero D] {l : ℕ} {lam : Fin (l + 2) → I → ℕ} {j j' j'' : Fin (l + 1)}
  {σ τ : Equiv.Perm (Fin (l + 2))}

/-- A slide over a cup, with the rows and the block renamed. -/
theorem IsSlidingCup.cast (h : IsSlidingCup C Q w D lam j j' τ) {ls : Fin l → I → ℕ}
    {μ ν : Multiset I} (hls : lam ∘ gapSkip j = ls) (hμ : ν + capContent C w lam j = μ)
    (hls' : (lam ∘ ⇑τ⁻¹) ∘ gapSkip j' = ls)
    (hlab : lam j.castSucc = (lam ∘ ⇑τ⁻¹) j'.castSucc)
    (hμ' : ν + capContent C w (lam ∘ ⇑τ⁻¹) j' = μ) :
    IsTorAcyclic (TensorProductAlgebra Q lam μ)
        (castBimodule hls rfl rfl hμ (cupBimodule C Q D w lam j ν)).carrier
        (braidingGradedBimodule C D Q lam τ μ).carrier ∧
      Nonempty (prodBimodule (castBimodule hls rfl rfl hμ (cupBimodule C Q D w lam j ν))
          (braidingGradedBimodule C D Q lam τ μ) ≅
        castBimodule hls' rfl rfl hμ' (cupBimodule C Q D w (lam ∘ ⇑τ⁻¹) j' ν)) := by
  subst hls hμ
  exact h hls'.symm hlab ν

/-- **Slides over cups compose** along a reduced product. -/
theorem IsSlidingCup.trans (hP : HasReducedProducts k Q)
    (hlen : inversions (τ * σ) = inversions σ + inversions τ)
    (e₁ : lam ∘ gapSkip j = (lam ∘ ⇑σ⁻¹) ∘ gapSkip j')
    (hμ₁ : lam j.castSucc = (lam ∘ ⇑σ⁻¹) j'.castSucc)
    (h₁ : IsSlidingCup C Q w D lam j j' σ) (h₂ : IsSlidingCup C Q w D (lam ∘ ⇑σ⁻¹) j' j'' τ) :
    IsSlidingCup C Q w D lam j j'' (τ * σ) := by
  intro e hμ ν
  obtain ⟨hT₁, ⟨i₁⟩⟩ := h₁ e₁ hμ₁ ν
  obtain ⟨hT₂, ⟨i₂⟩⟩ := h₂.cast (μ := ν + capContent C w lam j) (ν := ν) e₁.symm
    (congrArg (fun μ => ν + content C w μ) hμ₁.symm) e.symm (hμ₁.symm.trans hμ)
    (congrArg (fun μ => ν + content C w μ) hμ.symm)
  let μ := ν + capContent C w lam j
  let B := braidingProductIso (C := C) (D := D) (lam := lam) (ν := μ) hlen hP
  obtain ⟨a⟩ := nonempty_prodBimodule_assoc (cupBimodule C Q D w lam j ν)
    (braidingGradedBimodule C D Q lam σ μ) (braidingGradedBimodule C D Q (lam ∘ ⇑σ⁻¹) τ μ)
  refine ⟨?_, ⟨((tensorOver _ _ _ ℤ).obj (cupBimodule C Q D w lam j ν)).mapIso B.symm ≪≫ a.symm ≪≫
    (((tensorOver _ _ _ ℤ).mapIso i₁).app
      (braidingGradedBimodule C D Q (lam ∘ ⇑σ⁻¹) τ μ)) ≪≫ i₂⟩⟩
  intro n
  refine TorVanishes.congr_right (leftLinearEquivOfIso B) ?_
  exact isTorAcyclic_prodBimodule hT₁ (hP lam _ σ τ hlen).1
    (fun m => (hT₂ m).congr_left (rightLinearEquivOfIso i₁).symm) n

/-- Exchanging the first two pairs of places, in two slides. -/
theorem inversions_pairExchange {a b c : Fin (l + 4 - 1)} (ha : (a : ℕ) = 0) (hb : (b : ℕ) = 1)
    (hc : (c : ℕ) = 2) :
    inversions (crossingPerm b * crossingPerm c * (crossingPerm a * crossingPerm b)) =
      inversions (crossingPerm a * crossingPerm b) +
        inversions (crossingPerm b * crossingPerm c) := by
  rw [inversions_crossingPerm_mul_adjacent (by omega), inversions_crossingPerm_mul_adjacent
    (by omega), inversions_redSwap, inversions_redSwap, inversions_redSwap, inversions]
  have hv : ∀ (i : Fin (l + 4 - 1)) (z : Fin (l + 4)), ((crossingPerm i z : Fin (l + 4)) : ℕ) =
      if (z : ℕ) = i then (i : ℕ) + 1 else if (z : ℕ) = i + 1 then (i : ℕ) else z :=
    fun i z => crossingPerm_inv_val i z
  have h : ∀ x : Fin (l + 4),
      ((crossingPerm b * crossingPerm c * (crossingPerm a * crossingPerm b)) x).val =
        if (x : ℕ) < 2 then (x : ℕ) + 2 else if (x : ℕ) < 4 then (x : ℕ) - 2 else x := by
    intro x
    simp only [Equiv.Perm.mul_apply, hv, ha, hb, hc]
    split_ifs <;> first | contradiction | omega
  rw [show (Finset.univ.filter fun x : Fin (l + 4) × Fin (l + 4) =>
      x.1 < x.2 ∧ (crossingPerm b * crossingPerm c * (crossingPerm a * crossingPerm b)) x.2 <
        (crossingPerm b * crossingPerm c * (crossingPerm a * crossingPerm b)) x.1) =
      ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin (l + 4))) ×ˢ
        ({⟨2, by omega⟩, ⟨3, by omega⟩} : Finset (Fin (l + 4))) from Finset.ext fun ⟨x, y⟩ => ?_]
  · rw [Finset.card_product, Finset.card_pair (by simp), Finset.card_pair (by simp)]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product, Finset.mem_insert,
    Finset.mem_singleton, Fin.lt_def, Fin.ext_iff, h]
  split_ifs <;> omega

/-- **A cup at the left end of a row slides over the two strands next to it.** -/
theorem isSlidingCup_pair (hS : HasSlidingArcs C Q w D) (hP : HasReducedProducts k Q)
    {lam : Fin (l + 4) → I → ℕ} {j j'' : Fin (l + 3)} {a b c : Fin (l + 4 - 1)}
    (hj : (j : ℕ) = 0) (hj'' : (j'' : ℕ) = 2) (ha : (a : ℕ) = 0) (hb : (b : ℕ) = 1)
    (hc : (c : ℕ) = 2) (h : lam j.succ = dualWeight C w (lam j.castSucc)) :
    IsSlidingCup C Q w D (l := l + 2) lam j j''
      (crossingPerm b * crossingPerm c * (crossingPerm a * crossingPerm b)) := by
  let j' : Fin (l + 3) := ⟨1, by omega⟩
  have hlab : ∀ x y : Fin (l + 4), (y : ℕ) = (x : ℕ) + 1 → (x : ℕ) < 2 →
      (lam ∘ ⇑(crossingPerm a * crossingPerm b)⁻¹) y = lam x := fun x y hy hx => by
    refine congrArg lam (Fin.ext ?_)
    simp only [mul_inv_rev, Equiv.Perm.mul_apply, crossingPerm_inv_val, ha, hb]
    split_ifs <;> first | contradiction | omega
  have h₁ : lam j.castSucc = (lam ∘ ⇑(crossingPerm a * crossingPerm b)⁻¹) j'.castSucc :=
    (hlab _ _ (by simp [j', hj]) (by simp [hj])).symm
  refine IsSlidingCup.trans hP (inversions_pairExchange ha hb hc) (j' := j') ?_ h₁
    (hS lam j j' b a (.inl ⟨by omega, by omega, by simp [j', hj]⟩) h).1
    (hS _ j' j'' c b (.inl ⟨by simp [j']; omega, by simp [j']; omega, by simp [j']; omega⟩)
      ?_).1
  · exact (swapped_comp_gapSkip_slide (n := l + 2) lam j j' b a (by simp [j', hj]) (by omega)
      (by omega)).symm
  · rw [← h₁, ← h]
    exact hlab _ _ (by simp [j', hj]) (by simp [hj])

end FloerLinks.Webster

end
