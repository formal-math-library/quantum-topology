/-
The signature of Kirby diagrams side by side.
-/
import Canon.Lemmas.Kirby.SignatureBoundary
import Mathlib.LinearAlgebra.QuadraticForm.Prod

/-!
# Additivity of the signature

The closed charges of two diagrams side by side are pairs of closed charges, and the linking form
is the sum of the two forms.  The indices of positivity and of negativity are at least the sums of
those of the summands; the radicals add too, and the three numbers make up the dimension, so both
indices add exactly.

## Main results

* `Kirby.KirbyDiagram.signature_tensor`: signatures add side by side.
* `Kirby.HandlebodyCat.signature_tensorHom`: signatures add under boundary connected sum.
-/

noncomputable section

namespace Kirby.KirbyDiagram

open QuadraticMap

/-- A sum of two forms on a product has at least the sum of the positive indices. -/
theorem sigPos_add_le_prod {M M' : Type*} [AddCommGroup M] [Module ℝ M] [FiniteDimensional ℝ M]
    [AddCommGroup M'] [Module ℝ M'] [FiniteDimensional ℝ M'] (P : QuadraticForm ℝ M)
    (Q : QuadraticForm ℝ M') : sigPos P + sigPos Q ≤ sigPos (P.prod Q) := by
  obtain ⟨U, hU, hp⟩ := exists_finrank_eq_sigPos_and_posDef P
  obtain ⟨V, hV, hq⟩ := exists_finrank_eq_sigPos_and_posDef Q
  have h : ((P.prod Q).restrict (U.subtype.prodMap V.subtype).range).PosDef := by
    rintro ⟨_, ⟨u, v⟩, rfl⟩ hne
    have h₁ : 0 ≤ P (u : M) := hp.nonneg u
    have h₂ : 0 ≤ Q (v : M') := hq.nonneg v
    rcases eq_or_ne u 0 with rfl | hu
    · have hv : v ≠ 0 := fun hv => hne (Subtype.ext (by simp [hv]))
      have : 0 < Q (v : M') := hq v hv
      simpa using this
    · have : 0 < P (u : M) := hp u hu
      change 0 < P (u : M) + Q (v : M')
      linarith
  have hinj : Function.Injective (U.subtype.prodMap V.subtype) :=
    U.injective_subtype.prodMap V.injective_subtype
  rw [← hU, ← hV, ← Module.finrank_prod, ← LinearMap.finrank_range_of_inj hinj]
  exact le_sigPos_of_posDef _ h

/-- Positive and negative indices add for a sum of two forms on a product. -/
theorem sigPos_sigNeg_prod {M M' : Type*} [AddCommGroup M] [Module ℝ M] [FiniteDimensional ℝ M]
    [AddCommGroup M'] [Module ℝ M'] [FiniteDimensional ℝ M'] (P : QuadraticForm ℝ M)
    (Q : QuadraticForm ℝ M') :
    sigPos (P.prod Q) = sigPos P + sigPos Q ∧ sigNeg (P.prod Q) = sigNeg P + sigNeg Q := by
  have hn : -(P.prod Q) = (-P).prod (-Q) := by
    ext x
    simp [add_comm]
  have h₁ := sigPos_add_le_prod P Q
  have h₂ := sigPos_add_le_prod (-P) (-Q)
  rw [← hn] at h₂
  simp only [sigPos_neg] at h₂
  have hrad : P.radical.prod Q.radical ≤ (P.prod Q).radical := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    replace hx : x ∈ P.radical := hx
    replace hy : y ∈ Q.radical := hy
    rw [mem_radical_iff'] at hx hy ⊢
    refine ⟨by simp [hx.1, hy.1], fun z => ?_⟩
    simp [hx.2 z.1, hy.2 z.2]
  have hr : Module.finrank ℝ P.radical + Module.finrank ℝ Q.radical ≤
      Module.finrank ℝ (P.prod Q).radical := by
    refine le_of_eq_of_le ?_ (Submodule.finrank_mono hrad)
    have h := LinearMap.finrank_range_of_inj
      (f := P.radical.subtype.prodMap Q.radical.subtype)
      (P.radical.injective_subtype.prodMap Q.radical.injective_subtype)
    rw [LinearMap.range_prodMap, Submodule.range_subtype, Submodule.range_subtype,
      Module.finrank_prod] at h
    exact h.symm
  have e := QuadraticForm.sigPos_add_sigNeg_add_radical (Q := P.prod Q)
  have e₁ := QuadraticForm.sigPos_add_sigNeg_add_radical (Q := P)
  have e₂ := QuadraticForm.sigPos_add_sigNeg_add_radical (Q := Q)
  rw [Module.finrank_prod] at e
  omega

/-- A closed charge of diagrams side by side vanishes at the ends of each of them. -/
theorem cycle_split {a b c d : ℕ} (f : KirbyDiagram a b) (g : KirbyDiagram c d)
    (z : cycleSpace (f.tensor g)) :
    bottomCharge f (z.1 ∘ Sum.inl) = 0 ∧ topCharge f (z.1 ∘ Sum.inl) = 0 ∧
      bottomCharge g (z.1 ∘ Sum.inr) = 0 ∧ topCharge g (z.1 ∘ Sum.inr) = 0 := by
  have hb := LinearMap.mem_ker.1 z.2.1.2
  have ht := LinearMap.mem_ker.1 z.2.2
  rw [show z.1 = Sum.elim (z.1 ∘ Sum.inl) (z.1 ∘ Sum.inr) from (Sum.elim_comp_inl_inr _).symm]
    at hb ht
  erw [bottomCharge_tensor] at hb
  erw [topCharge_tensor] at ht
  exact ⟨funext fun i => by simpa [join] using congrFun hb (Fin.castAdd c i),
    funext fun i => by simpa [join] using congrFun ht (Fin.castAdd d i),
    funext fun i => by simpa [join] using congrFun hb (Fin.natAdd a i),
    funext fun i => by simpa [join] using congrFun ht (Fin.natAdd b i)⟩

/-- The closed charges of diagrams side by side are pairs of closed charges. -/
def cycleSpaceTensor {a b c d : ℕ} (f : KirbyDiagram a b) (g : KirbyDiagram c d) :
    cycleSpace (f.tensor g) ≃ₗ[ℝ] cycleSpace f × cycleSpace g where
  toFun z := (⟨z.1 ∘ Sum.inl, ⟨⟨z.2.1.1.1, (cycle_split f g z).1⟩, (cycle_split f g z).2.1⟩⟩,
    ⟨z.1 ∘ Sum.inr, ⟨⟨z.2.1.1.2, (cycle_split f g z).2.2.1⟩, (cycle_split f g z).2.2.2⟩⟩)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun z := ⟨Sum.elim z.1.1 z.2.1, ⟨⟨z.1.2.1.1, z.2.2.1.1⟩, by
      refine (bottomCharge_tensor f g z.1.1 z.2.1).trans ?_
      rw [LinearMap.mem_ker.1 z.1.2.1.2, LinearMap.mem_ker.1 z.2.2.1.2]
      funext i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp [join]⟩, by
      refine (topCharge_tensor f g z.1.1 z.2.1).trans ?_
      rw [LinearMap.mem_ker.1 z.1.2.2, LinearMap.mem_ker.1 z.2.2.2]
      funext i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp [join]⟩
  left_inv z := Subtype.ext (funext fun i => by cases i <;> rfl)
  right_inv z := rfl

/-- Signatures of diagrams side by side add. -/
theorem signature_tensor {a b c d : ℕ} (f : KirbyDiagram a b) (g : KirbyDiagram c d) :
    (f.tensor g).signature = f.signature + g.signature := by
  have e : ((linkingForm (f.tensor g)).restrict (cycleSpace (f.tensor g))).Equivalent
      (((linkingForm f).restrict (cycleSpace f)).prod ((linkingForm g).restrict (cycleSpace g))) :=
    ⟨{ cycleSpaceTensor f g with
      map_app' := fun _ => rfl }⟩
  obtain ⟨hp, hn⟩ := sigPos_sigNeg_prod ((linkingForm f).restrict (cycleSpace f))
    ((linkingForm g).restrict (cycleSpace g))
  simp only [signature, e.sigPos_eq, e.sigNeg_eq, hp, hn]
  push_cast
  ring

end Kirby.KirbyDiagram

namespace Kirby.KirbyDiagram

/-- Renaming the ends keeps the signature. -/
theorem signature_strands {a a' b b' : ℕ} (h : a = a') (D : KirbyDiagram a' b') (h' : b' = b) :
    ((strands h).comp (D.comp (strands h'))).signature = D.signature := by
  subst h h'
  exact ((TwoDeformation.id_comp _).trans (TwoDeformation.comp_id D)).signature_eq

end Kirby.KirbyDiagram

namespace Kirby.HandlebodyCat

open CategoryTheory MonoidalCategory KirbyTangleCat KirbyDiagram

/-- The signature of a boundary connected sum is the sum of the signatures. -/
theorem signature_tensorHom {X Y X' Y' : HandlebodyCat} (W : X ⟶ Y) (W' : X' ⟶ Y') :
    signature (W ⊗ₘ W') = signature W + signature W' := by
  obtain ⟨D, hD⟩ := homMk_surjective (tangle W)
  obtain ⟨D', hD'⟩ := homMk_surjective (tangle W')
  have e : tangle (W ⊗ₘ W') = homMk ((strands (Nat.mul_add 2 X.genus X'.genus)).comp
      ((D.tensor D').comp (strands (Nat.mul_add 2 Y.genus Y'.genus).symm))) := by
    rw [tangle_tensorHom, ← hD, ← hD', pairsTensor]
    simp only [homMk_comp, homMk_strands]
    rfl
  rw [signature_ofTangle e, signature_ofTangle hD.symm, signature_ofTangle hD'.symm,
    ← KirbyDiagram.signature_tensor]
  exact signature_strands _ _ _

end Kirby.HandlebodyCat

end
