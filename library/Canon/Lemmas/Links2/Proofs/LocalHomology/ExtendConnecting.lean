import Mathlib.Algebra.Homology.Embedding.ExtendHomology
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.HomologySequenceLemmas

/-!
# Connecting homomorphisms and extension of the degrees

A short exact sequence of complexes, extended by zero to a larger set of degrees, has the same
connecting homomorphisms.  The official singular chain complexes have degrees in `ℤ`, those of the
proofs have degrees in `ℕ`.

## Main result

* `Published2.Links.ExtendConnecting.δ_extend`: the connecting homomorphisms agree.
-/

open CategoryTheory Limits HomologicalComplex

namespace Published2.Links.ExtendConnecting

variable {C : Type*} [Category C] [Abelian C] {ι ι' : Type*} {c : ComplexShape ι}
  {c' : ComplexShape ι'} (e : c.Embedding c')

/-- Cycles of the extension, from cycles of the complex. -/
theorem liftCycles_extend (K : HomologicalComplex C c) {i : ι} {i' : ι'} (hi : e.f i = i') {A : C}
    (x : A ⟶ K.X i) {k : ι} {k' : ι'} (hk : c.next i = k) (hk' : c'.next i' = k')
    (hx : x ≫ K.d i k = 0) (hx' : (x ≫ (K.extendXIso e hi).inv) ≫ (K.extend e).d i' k' = 0) :
    (K.extend e).liftCycles (x ≫ (K.extendXIso e hi).inv) k' hk' hx' =
      K.liftCycles x k hk hx ≫ (K.extendCyclesIso e hi).inv := by
  rw [← cancel_mono ((K.extend e).iCycles i'), liftCycles_i, Category.assoc,
    extendCyclesIso_inv_iCycles, liftCycles_i_assoc]

/-- The extension by zero of a short complex of complexes. -/
noncomputable abbrev extendShortComplex (S : ShortComplex (HomologicalComplex C c)) :
    ShortComplex (HomologicalComplex C c') :=
  ShortComplex.mk (extendMap S.f e) (extendMap S.g e)
    (by rw [← extendMap_comp, S.zero, extendMap_zero])

/-- Extending a short exact sequence of complexes by zero does not change its connecting
homomorphisms. -/
theorem δ_extend {S : ShortComplex (HomologicalComplex C c)} (hS : S.ShortExact)
    (hS' : (extendShortComplex e S).ShortExact) {i j : ι} {i' j' : ι'} (hi : e.f i = i')
    (hj : e.f j = j') (hij : c.Rel i j) (hij' : c'.Rel i' j') :
    (S.X₃.extendHomologyIso e hi).inv ≫ hS'.δ i' j' hij' =
      hS.δ i j hij ≫ (S.X₁.extendHomologyIso e hj).inv := by
  have := hS.epi_g
  have hSj := (HomologicalComplex.shortExact_iff_degreewise_shortExact S).1 hS j
  have := hSj.mono_f
  obtain ⟨A, π, _, x₂, hx₂⟩ :=
    surjective_up_to_refinements_of_epi (S.g.f i) (S.X₃.iCycles i)
  have h₂ : (x₂ ≫ S.X₂.d i j) ≫ S.g.f j = 0 := by
    rw [Category.assoc, ← S.g.comm, ← reassoc_of% hx₂, iCycles_d, comp_zero]
  obtain ⟨x₁, hx₁⟩ : ∃ x₁ : A ⟶ S.X₁.X j, x₁ ≫ S.f.f j = x₂ ≫ S.X₂.d i j :=
    ⟨hSj.exact.lift _ h₂, hSj.exact.lift_f _ h₂⟩
  have hx₃ : (π ≫ S.X₃.iCycles i) ≫ S.X₃.d i j = 0 := by
    rw [Category.assoc, iCycles_d, comp_zero]
  have e₁ := hS.δ_eq i j hij _ hx₃ x₂ hx₂.symm x₁ hx₁ _ rfl
  have e₂ := hS'.δ_eq i' j' hij' ((π ≫ S.X₃.iCycles i) ≫ (S.X₃.extendXIso e hi).inv) ?_
    (x₂ ≫ (S.X₂.extendXIso e hi).inv) ?_ (x₁ ≫ (S.X₁.extendXIso e hj).inv) ?_ _ rfl
  · have hc₃ := liftCycles_extend e S.X₃ hi (π ≫ S.X₃.iCycles i) (c.next_eq' hij)
      (c'.next_eq' hij') hx₃
    have hc₁ := liftCycles_extend e S.X₁ hj x₁ (k := c.next j) (k' := c'.next j') rfl rfl (by
      have := hS.mono_f
      rw [← cancel_mono (S.f.f (c.next j)), Category.assoc, ← S.f.comm, reassoc_of% hx₁,
        d_comp_d, comp_zero, zero_comp])
    have hπ : S.X₃.liftCycles (π ≫ S.X₃.iCycles i) j (c.next_eq' hij) hx₃ = π := by
      rw [← cancel_mono (S.X₃.iCycles i), liftCycles_i]
    rw [hπ] at e₁ hc₃
    rw [← cancel_epi (S.X₃.homologyπ i), ← cancel_epi π]
    calc π ≫ S.X₃.homologyπ i ≫ (S.X₃.extendHomologyIso e hi).inv ≫ hS'.δ i' j' hij'
        = (π ≫ (S.X₃.extendCyclesIso e hi).inv) ≫ (S.X₃.extend e).homologyπ i' ≫
            hS'.δ i' j' hij' := by
          rw [homologyπ_extendHomologyIso_inv_assoc, Category.assoc]
      _ = (S.X₁.liftCycles x₁ (c.next j) rfl _ ≫ (S.X₁.extendCyclesIso e hj).inv) ≫
            (S.X₁.extend e).homologyπ j' := by
          rw [← hc₃, ← hc₁]
          exact e₂
      _ = π ≫ S.X₃.homologyπ i ≫ hS.δ i j hij ≫ (S.X₁.extendHomologyIso e hj).inv := by
          rw [Category.assoc, ← homologyπ_extendHomologyIso_inv, ← reassoc_of% e₁]
  · rw [Category.assoc, extend_d_eq _ e hi hj, Iso.inv_hom_id_assoc, ← Category.assoc, hx₃,
      zero_comp]
  · rw [Category.assoc, extendMap_f S.g e hi, Iso.inv_hom_id_assoc, ← reassoc_of% hx₂,
      Category.assoc]
  · rw [Category.assoc, extendMap_f S.f e hj, Iso.inv_hom_id_assoc, reassoc_of% hx₁,
      Category.assoc, extend_d_eq _ e hi hj, Iso.inv_hom_id_assoc]

/-- A map from an extended short exact sequence to another one commutes with the connecting
homomorphisms. -/
theorem δ_comp_extendHomologyIso_inv {S : ShortComplex (HomologicalComplex C c)}
    (hS : S.ShortExact) (hS' : (extendShortComplex e S).ShortExact)
    {T : ShortComplex (HomologicalComplex C c')} (hT : T.ShortExact)
    (φ : extendShortComplex e S ⟶ T) {i j : ι} {i' j' : ι'} (hi : e.f i = i') (hj : e.f j = j')
    (hij : c.Rel i j) (hij' : c'.Rel i' j') :
    hS.δ i j hij ≫ (S.X₁.extendHomologyIso e hj).inv ≫ homologyMap φ.τ₁ j' =
      (S.X₃.extendHomologyIso e hi).inv ≫ homologyMap φ.τ₃ i' ≫ hT.δ i' j' hij' := by
  rw [← Category.assoc, ← δ_extend e hS hS' hi hj hij hij', Category.assoc,
    HomologySequence.δ_naturality φ hS' hT i' j' hij']

/-- The same, when the last terms of the two sequences are replaced by complexes with the same
homology. -/
theorem inv_comp_δ_comp_extendHomologyIso_inv {S : ShortComplex (HomologicalComplex C c)}
    (hS : S.ShortExact) (hS' : (extendShortComplex e S).ShortExact)
    {T : ShortComplex (HomologicalComplex C c')} (hT : T.ShortExact)
    (φ : extendShortComplex e S ⟶ T) {i j : ι} {i' j' : ι'} (hi : e.f i = i') (hj : e.f j = j')
    (hij : c.Rel i j) (hij' : c'.Rel i' j') {Q : HomologicalComplex C c}
    {Q' : HomologicalComplex C c'} (r : S.X₃ ⟶ Q) (r' : T.X₃ ⟶ Q') (hr : IsIso (homologyMap r i))
    (hr' : IsIso (homologyMap r' i')) (θ : Q.extend e ⟶ Q') (hθ : extendMap r e ≫ θ = φ.τ₃ ≫ r') :
    (inv (homologyMap r i) ≫ hS.δ i j hij) ≫ (S.X₁.extendHomologyIso e hj).inv ≫
        homologyMap φ.τ₁ j' =
      ((Q.extendHomologyIso e hi).inv ≫ homologyMap θ i') ≫ inv (homologyMap r' i') ≫
        hT.δ i' j' hij' := by
  have h : homologyMap r i ≫ (Q.extendHomologyIso e hi).inv ≫ homologyMap θ i' =
      (S.X₃.extendHomologyIso e hi).inv ≫ homologyMap φ.τ₃ i' ≫ homologyMap r' i' := by
    rw [← homologyMap_comp, ← hθ, homologyMap_comp, ← Category.assoc, ← Category.assoc]
    congr 1
    rw [Iso.comp_inv_eq, Category.assoc, extendHomologyIso_hom_naturality, Iso.inv_hom_id_assoc]
  rw [Category.assoc, δ_comp_extendHomologyIso_inv e hS hS' hT φ hi hj hij hij', IsIso.inv_comp_eq]
  simp only [Category.assoc]
  rw [reassoc_of% h, IsIso.hom_inv_id_assoc]

end Published2.Links.ExtendConnecting
