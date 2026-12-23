import Canon.Lemmas.Links3.Proofs.Hecke.OcneanuTrace
import Canon.Other.Proofs.Lemmas.KnotPolynomial.Skein.ClosedBraid.Trace
import Canon.Other.Proofs.Lemmas.KnotPolynomial.Skein.JonesValue

/-!
# The trace given by the skein values of closed braids

The proofs about the HOMFLY-PT polynomial make the skein values of closed braids into a functional
`Canon.BraidWord.closureTrace` on the Hecke algebras.  It is the official Ocneanu trace.

## Main results

* `Published3.Links.ClosedBraid.closureValue_addStrand`: an added strand without crossings
  multiplies the skein value of a closed braid by the value `μ` of a circle.
* `Published3.Links.ClosedBraid.closureTrace_apply_eq_ocneanuTrace`: for `μ ≠ 0` the functional is
  the official Ocneanu trace with parameter `v⁻¹ μ⁻¹`.
-/

namespace Published3.Links.ClosedBraid

open Canon Canon.BraidWord Canon.SkeinState

/-- A permutation of a non-empty finite set has a cycle. -/
private theorem one_le_numCycles {X : Type*} [Finite X] [Nonempty X] (σ : Equiv.Perm X) :
    1 ≤ numCycles σ :=
  have : Nonempty (Quotient (Equiv.Perm.SameCycle.setoid σ)) := ‹Nonempty X›.map (Quotient.mk _)
  Nat.card_pos

variable {K : Type*} [Field K] {v : Kˣ} {z μ : K} (hμ : z * μ = (↑v⁻¹ : K) - v)

/-- A strand without crossings multiplies the skein value of a closed braid by `μ`. -/
theorem closureValue_addStrand {n : ℕ} (w : BraidWord (n + 1)) :
    closureValue hμ (addStrand w) = μ * closureValue hμ w := by
  classical
  have hlen : (addStrand w).length = w.length := List.length_map ..
  obtain ⟨F, hF⟩ :=
    exists_isSkeinFunction (X := Fin w.length ⊕ Fin (n + 1 + 1)) (pow_rule hμ) w.length
  obtain ⟨F', hF'⟩ :=
    exists_isSkeinFunction (X := Fin w.length ⊕ Fin (n + 1)) (pow_rule hμ) w.length
  -- the multiple `μ F'` counts one more circle
  have hμF : IsSkeinFunction v z (fun c => powValue μ (c + 1)) w.length
      fun σ S o => μ * F' σ S o := by
    refine ⟨(hF'.const_mul μ).skein, (hF'.const_mul μ).dependsOn, fun σ S ts o hS hn hts ho => ?_⟩
    obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le' (one_le_numCycles σ)
    rw [hF'.value σ S ts o hS hn hts ho, hc]
    exact (pow_succ' μ c).symm
  let e : Fin (addStrand w).length ≃ Fin w.length := finCongr hlen
  let o : Fin w.length ⊕ Fin (n + 1 + 1) → Bool := Sum.elim (fun c => !(w.get c).2) fun _ => false
  let ι : Fin w.length ⊕ Fin (n + 1) → Fin w.length ⊕ Fin (n + 1 + 1) := Sum.map id Fin.castSucc
  have hι : Function.Injective ι := Function.injective_id.sumMap (Fin.castSucc_injective _)
  let l : List (Fin w.length × Fin (n + 1 + 1 - 1)) := w.letters.map (Prod.map id Fin.castSucc)
  have hl : l = (addStrand w).letters.map (Prod.map e id) := by
    refine List.ext_getElem (by simp [l, letters, hlen]) fun k h₁ h₂ => ?_
    simp [l, letters, e, addStrand]
    rfl
  have h₁ := skeinValue_closureDiagram_eq (addStrand w) (pow_rule hμ) hF e hlen.le hl (o := o)
    fun c => congrArg (fun a : Fin (n + 1 + 1 - 1) × Bool => !a.2)
      (List.getElem_map (Prod.map Fin.castSucc id) (l := w) (h := c.isLt)).symm
  have hret : IsReturn (closedPerm l) (closedPerm w.letters) ι := fun u =>
    ⟨[], closedPerm_map Function.injective_id (Fin.castSucc_injective _) (fun _ => rfl)
      (fun _ => rfl) w.letters u, by simp⟩
  -- the new strand closes up to a circle of its own
  have hlast : closedPerm l (.inr (Fin.last (n + 1)), true) = (.inr (Fin.last (n + 1)), false) := by
    refine closedPerm_apply_untouched fun a ha => ?_
    obtain ⟨⟨c, j⟩, -, rfl⟩ := List.mem_map.1 ha
    simp [BraidGroup.left, BraidGroup.right, Fin.ext_iff]
    omega
  have hS : (Finset.univ.map (.inl : Fin w.length ↪ Fin w.length ⊕ Fin (n + 1))).map ⟨ι, hι⟩ =
      Finset.univ.map .inl := by
    ext (c | p) <;> simp [ι]
  have h₂ := hF.eq_of_isReturn hμF hι (S' := Finset.univ.map .inl)
    (E := [[(.inr (Fin.last (n + 1)), false), (.inr (Fin.last (n + 1)), true)]]) (fun c => rfl)
    ?_ (by simp) (by simp [ι, Fin.castSucc_ne_last]) (fun a ha => ?_) hret
    (IsFlat.of_isReturn hret hι w.isFlat_closedPerm_letters) w.isFlat_closedPerm_letters (by simp)
    (by simp) o
  · rw [closureValue, closureValue, ← h₁, ← hS, h₂]
    exact congrArg (μ * ·) (skeinValue_closureDiagram_eq w (pow_rule hμ) hF' (Equiv.refl _) le_rfl
      (by simp) fun c => rfl)
  · simp only [List.mem_singleton, forall_eq]
    exact ⟨by simp, _, rfl, (closedPerm_apply_false _ _).symm,
      by rw [closedPerm_apply_false]; exact hlast⟩
  · obtain ⟨c | p, b⟩ := a
    · exact ⟨(.inl c, b), [], rfl, by simp⟩
    · induction p using Fin.lastCases with
      | last => cases b <;> simp at ha
      | cast p => exact ⟨(.inr p, b), [], rfl, by simp⟩

/-- An added strand does not change the renormalised value of a positive word. -/
theorem wordValue_castSucc (hμ0 : μ ≠ 0) {n : ℕ} (l : List (Fin (n + 1 - 1))) :
    wordValue hμ (n := n + 1 + 1) (l.map Fin.castSucc) = wordValue hμ l := by
  rw [wordValue, wordValue, positive_castSucc, closureValue_addStrand, List.length_map]
  simp only [Nat.add_sub_cancel, pow_succ]
  field_simp

/-- **The trace of closed braids.**  Let `e` be the isomorphism between the two Hecke algebras on
`n` strands that matches the generators.  For `μ ≠ 0` it carries the official Ocneanu trace with
parameter `v⁻¹ μ⁻¹` to the functional made of the skein values of closed braids. -/
theorem closureTrace_apply_eq_ocneanuTrace (hμ0 : μ ≠ 0) (n : ℕ)
    (e : HeckeAlgebraB K z 1 n ≃ₐ[K] HeckeAlgebra z 1 n)
    (he : ∀ i, e (HeckeAlgebraB.T z 1 i) = HeckeAlgebra.T z 1 n i) (x : HeckeAlgebraB K z 1 n) :
    closureTrace hμ n (e x) = HeckeAlgebraB.ocneanuTrace z 1 ((↑v⁻¹ : K) * μ⁻¹) n x := by
  choose φ hφ _ using existsUnique_heckeAlgebra_equiv z (1 : K)
  obtain rfl : e = φ n := (existsUnique_heckeAlgebra_equiv z 1 n).unique he (hφ n)
  have hi {m : ℕ} (y : HeckeAlgebraB K z 1 m) :
      φ (m + 1) (HeckeAlgebraB.incl z 1 m.le_succ y) = HeckeAlgebra.ofLE m.le_succ (φ m y) := by
    refine DFunLike.congr_fun (f := (φ (m + 1)).toAlgHom.comp (HeckeAlgebraB.incl z 1 m.le_succ))
      (g := (HeckeAlgebra.ofLE m.le_succ).comp (φ m).toAlgHom)
      (HeckeAlgebraB.algHom_ext z 1 fun i => ?_) y
    simp [HeckeAlgebraB.incl, HeckeAlgebraB.lift_T, hφ]
  have h1 (m : ℕ) : closureTrace hμ m 1 = 1 := by
    -- the closed empty word is a trivial link of `m` components
    have h0 : closureValue hμ ([] : BraidWord m) = μ ^ (m - 1) := by
      rw [closureValue, LinkDiagram.skeinValue_of_numCrossings_eq_zero _ rfl]
      exact congrArg (powValue μ) (by simp [closureDiagram])
    rw [← map_one (HeckeAlgebra.mk z (1 : K) m), closureTrace_mk,
      show (1 : FreeAlgebra K (Fin (m - 1))) = monomial [] from rfl, freeTrace_monomial, wordValue,
      positive_nil, h0, List.length_nil, pow_zero, one_mul, ← mul_pow, inv_mul_cancel₀ hμ0, one_pow]
  have h : HeckeAlgebraB.IsOcneanuTrace z 1 ((↑v⁻¹ : K) * μ⁻¹) fun m =>
      (closureTrace hμ m).comp (φ m).toLinearMap := by
    refine .of_markov_right (fun m => ?_) (fun m y => ?_) (fun m y z => ?_) fun m y => ?_
    · simp [h1]
    · simp only [LinearMap.coe_comp, Function.comp_apply, AlgEquiv.toLinearMap_apply, hi]
      obtain ⟨x, hx⟩ := RingQuot.mkAlgHom_surjective K (HeckeAlgebra.Rel z 1 m) (φ m y)
      rw [← hx]
      refine linearMap_ext_monomial (f := (closureTrace hμ (m + 1)).comp
        ((HeckeAlgebra.ofLE m.le_succ).toLinearMap.comp (HeckeAlgebra.mk z 1 m).toLinearMap))
        (f' := (closureTrace hμ m).comp (HeckeAlgebra.mk z 1 m).toLinearMap) (fun l => ?_) x
      simp only [LinearMap.coe_comp, Function.comp_apply, AlgHom.toLinearMap_apply]
      cases m with
      | zero =>
        obtain rfl : l = [] := List.eq_nil_iff_forall_not_mem.2 fun i => i.elim0
        rw [show monomial (K := K) ([] : List (Fin (0 - 1))) = 1 from rfl, map_one, map_one, h1, h1]
      | succ m =>
        rw [ofLE_mk_monomial, closureTrace_mk, closureTrace_mk, freeTrace_monomial,
          freeTrace_monomial, wordValue_castSucc hμ hμ0]
    · simp [closureTrace_mul_comm hμ (φ m y)]
    · simp only [LinearMap.coe_comp, Function.comp_apply, AlgEquiv.toLinearMap_apply, map_mul, hi,
        hφ]
      obtain ⟨x, hx⟩ := RingQuot.mkAlgHom_surjective K (HeckeAlgebra.Rel z 1 (m + 1)) (φ (m + 1) y)
      rw [← hx]
      refine linearMap_ext_monomial (f := (closureTrace hμ (m + 2)).comp
          ((LinearMap.mulRight K (HeckeAlgebra.T z 1 (m + 2) (Fin.last m))).comp
            ((HeckeAlgebra.ofLE (m + 1).le_succ).toLinearMap.comp
              (HeckeAlgebra.mk z 1 (m + 1)).toLinearMap)))
        (f' := ((↑v⁻¹ : K) * μ⁻¹) •
          (closureTrace hμ (m + 1)).comp (HeckeAlgebra.mk z 1 (m + 1)).toLinearMap) (fun l => ?_) x
      simp only [LinearMap.coe_comp, Function.comp_apply, AlgHom.toLinearMap_apply,
        LinearMap.mulRight_apply, LinearMap.smul_apply, smul_eq_mul]
      rw [closureTrace_mul_comm, ofLE_mk_monomial, HeckeAlgebra.T, ← map_mul, closureTrace_mk,
        closureTrace_mk, freeTrace_monomial, ← wordValue_stabilisation hμ l, ← freeTrace_monomial]
      simp [monomial]
  exact DFunLike.congr_fun (congrFun
    (h.eq (Classical.choose_spec (HeckeAlgebraB.exists_isOcneanuTrace z 1 _))) n) x

end Published3.Links.ClosedBraid
