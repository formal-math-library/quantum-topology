/-
Rigidity of the module of the box.
-/
import Canon.Lemmas.FloerLinks.Webster.RigidImage
import Canon.Lemmas.FloerLinks.Webster.Proofs.BoxSimple

/-!
# The module of the box is rigid

In the block of a cap any two nonzero modules that the idempotents of the triples with a black
strand on the right of both red strands kill are joined by a nonzero map up to a shift, the one
without idempotent endomorphisms is a shift of the module of the box, and this module has neither
idempotent endomorphisms nor maps to its other shifts. So an equivalence that keeps this property
sends the box of a cap to a shift of the other box, as in Webster's Proposition 7.11.

## Main results

* `FloerLinks.Webster.exists_hom_of_isKilledBy`
* `FloerLinks.Webster.exists_iso_boxModule`
* `FloerLinks.Webster.boxModule_rigid`
-/

noncomputable section

universe u v

open CategoryTheory QuantumGroup KLR KLR.CupCap FoamCat.Webster

namespace FloerLinks.Webster

section Graded

variable {A : Type u} [Ring A] {σ : Type v} [SetLike σ A] [AddSubgroupClass σ A] {𝒜 : ℤ → σ}
  [GradedRing 𝒜] {P : ObjectProperty (GradedModuleCatB 𝒜)}

/-- A module that is not a zero object has a nonzero element. -/
theorem exists_ne_zero_of_not_isZero {X : P.FullSubcategory} (h : ¬ Limits.IsZero X) :
    ∃ x : X.obj.carrier, x ≠ 0 := by
  by_contra hx
  simp only [not_exists, not_not] at hx
  exact h ((Limits.IsZero.iff_id_eq_zero X).2
    (ObjectProperty.hom_ext _ (GradedModuleCatB.hom_ext_apply fun x => hx x)))

/-- A module with a nonzero element is not a zero object. -/
theorem not_isZero_of_ne_zero {X : P.FullSubcategory} {x : X.obj.carrier} (hx : x ≠ 0) :
    ¬ Limits.IsZero X := fun h =>
  hx (congrArg (fun φ : X ⟶ X => φ.hom.1 x) ((Limits.IsZero.iff_id_eq_zero X).1 h))

/-- Modules with shifts of one module as retracts have a nonzero map between them, shifted. -/
theorem exists_hom_shift_ne_zero {L M N : GradedModuleCatB 𝒜} {b c a : ℤ} (ha : a = b - c)
    (hne : ∃ x : L.carrier, x ≠ 0)
    (hM : ∃ (f : L.shift b ⟶ M) (g : M ⟶ L.shift b), f ≫ g = 𝟙 _)
    (hN : ∃ (f : L.shift c ⟶ N) (g : N ⟶ L.shift c), f ≫ g = 𝟙 _) :
    ∃ φ : M ⟶ N.shift a, φ ≠ 0 := by
  obtain ⟨fM, gM, hfgM⟩ := hM
  obtain ⟨fN, gN, hfgN⟩ := hN
  obtain ⟨x, hx⟩ := hne
  let p : M.carrier →ₗ[A] L.carrier := gM.1
  let q : L.carrier →ₗ[A] N.carrier := fN.1
  refine ⟨GradedModuleCatB.ofLinearMap (N := N.shift a) (q.comp p) fun j y hy => ?_, fun h => ?_⟩
  · have h1 : p y ∈ L.deg (j - a - c) := by
      rw [show j - a - c = j - b by omega]
      exact GradedModuleCatB.hom_mem_deg gM hy
    exact GradedModuleCatB.hom_mem_deg fN (show p y ∈ (L.shift c).deg (j - a) from h1)
  · refine hx ?_
    have h1 : q (p (fM.1 x)) = 0 :=
      congrArg (fun φ : M ⟶ N.shift a => (φ.1 (fM.1 x) : N.carrier)) h
    have h2 : p (fM.1 x) = x :=
      congrArg (fun φ : L.shift b ⟶ L.shift b => (φ.1 x : L.carrier)) hfgM
    have h3 : gN.1 (q x) = x :=
      congrArg (fun φ : L.shift c ⟶ L.shift c => (φ.1 x : L.carrier)) hfgN
    rw [h2] at h1
    rw [← h3, h1]
    exact map_zero gN.1

/-- A retraction in a full subcategory is one of the underlying objects. -/
theorem exists_retraction_obj {X Y : P.FullSubcategory}
    (h : ∃ (f : X ⟶ Y) (g : Y ⟶ X), f ≫ g = 𝟙 X) :
    ∃ (f : X.obj ⟶ Y.obj) (g : Y.obj ⟶ X.obj), f ≫ g = 𝟙 X.obj := by
  obtain ⟨f, g, hfg⟩ := h
  exact ⟨f.hom, g.hom, congrArg InducedCategory.Hom.hom hfg⟩

/-- A map of the underlying objects that is not zero gives one in the full subcategory. -/
theorem exists_ne_zero_hom {X Y : P.FullSubcategory} (h : ∃ φ : X.obj ⟶ Y.obj, φ ≠ 0) :
    ∃ f : X ⟶ Y, f ≠ 0 := by
  obtain ⟨φ, hφ⟩ := h
  exact ⟨ObjectProperty.homMk φ, fun h => hφ (congrArg InducedCategory.Hom.hom h)⟩

end Graded

/-- A retract of an object without idempotent endomorphisms is isomorphic to it, if it is not
zero. -/
theorem nonempty_iso_of_retraction_of_idempotent {𝒞 : Type*} [Category 𝒞] [Preadditive 𝒞]
    {X Y : 𝒞} (f : X ⟶ Y) (g : Y ⟶ X) (hfg : f ≫ g = 𝟙 X) (hX : 𝟙 X ≠ 0)
    (hend : ∀ φ : Y ⟶ Y, φ ≫ φ = φ → φ = 0 ∨ φ = 𝟙 Y) : Nonempty (Y ≅ X) := by
  rcases hend (g ≫ f) (by rw [Category.assoc, ← Category.assoc f, hfg, Category.id_comp]) with
    h | h
  · refine absurd ?_ hX
    calc 𝟙 X = f ≫ (g ≫ f) ≫ g := by
          rw [Category.assoc g, hfg, Category.comp_id, hfg]
      _ = 0 := by rw [h, Limits.zero_comp, Limits.comp_zero]
  · exact ⟨⟨g, f, h, hfg⟩⟩

/-- An idempotent multiple of the identity is zero or the identity. -/
theorem eq_zero_or_eq_id_of_smul_id {k : Type*} [Field k] {𝒞 : Type*} [Category 𝒞]
    [Preadditive 𝒞] [Linear k 𝒞] {X : 𝒞} {φ : X ⟶ X} (hφ : φ ≫ φ = φ)
    (h : ∃ r : k, r • 𝟙 X = φ) : φ = 0 ∨ φ = 𝟙 X := by
  obtain ⟨r, rfl⟩ := h
  rcases eq_or_ne r 0 with rfl | hr
  · exact Or.inl (zero_smul k _)
  · refine Or.inr ?_
    rw [Linear.smul_comp, Category.id_comp] at hφ
    calc r • 𝟙 X = r⁻¹ • (r • (r • 𝟙 X)) := by rw [inv_smul_smul₀ hr]
      _ = 𝟙 X := by rw [hφ, inv_smul_smul₀ hr]

variable {I : Type u} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} [Fact (IsParameterPolynomials C Q)] {D : ℕ} {w : List I}
  (hC : C.IsFiniteType) (hw : C.IsLongestWord w) {μ : I → ℕ}

omit [Fintype I] [DecidableEq I] in
/-- What the idempotents of the last blocks kill is killed off the top. -/
theorem idem_smul_of_isKilledBy {M : Mod C Q D ![μ, dualWeight C w μ] (content C w μ)}
    (hM : IsKilledBy (lastBlockIdems Q ![μ, dualWeight C w μ] (content C w μ)) M)
    (s : StendhalTriple ![μ, dualWeight C w μ] (content C w μ))
    (hs : (s.kappa 1 : ℕ) < Multiset.card (content C w μ)) (x : M.obj.carrier) :
    TensorProductAlgebra.idem Q _ s • x = 0 :=
  hM _ ⟨s, show 0 < Multiset.card (content C w μ) - (s.kappa 1 : ℕ) by omega, rfl⟩ x

include hC hw

/-- The module of the box is not zero. -/
theorem exists_boxObj_ne_zero : ∃ x : (boxObj C D Q w μ).obj.carrier, x ≠ 0 :=
  ⟨boxGen C D Q w μ, boxClass_boxElt_ne_zero C D Q w μ hC hw⟩

/-- **Two nonzero modules killed off the top have a nonzero map between them, shifted.** -/
theorem exists_hom_of_isKilledBy {M N : Mod C Q D ![μ, dualWeight C w μ] (content C w μ)}
    (hM : IsKilledBy (lastBlockIdems Q ![μ, dualWeight C w μ] (content C w μ)) M)
    (hN : IsKilledBy (lastBlockIdems Q ![μ, dualWeight C w μ] (content C w μ)) N)
    (hM0 : ¬ Limits.IsZero M) (hN0 : ¬ Limits.IsZero N) :
    ∃ (a : ℤ) (f : M ⟶ (gradingShift C Q D ![μ, dualWeight C w μ] (content C w μ) (-a)).obj N),
      f ≠ 0 := by
  obtain ⟨b, hb⟩ := exists_retraction_boxObj C D Q w μ hC hw (idem_smul_of_isKilledBy hM)
    (exists_ne_zero_of_not_isZero hM0)
  obtain ⟨c, hc⟩ := exists_retraction_boxObj C D Q w μ hC hw (idem_smul_of_isKilledBy hN)
    (exists_ne_zero_of_not_isZero hN0)
  exact ⟨c - b, exists_ne_zero_hom (exists_hom_shift_ne_zero (L := (boxObj C D Q w μ).obj)
    (neg_sub c b) (exists_boxObj_ne_zero hC hw) (exists_retraction_obj hb)
    (exists_retraction_obj hc))⟩

/-- **A nonzero module killed off the top without idempotent endomorphisms is a shift of the
module of the box.** -/
theorem exists_iso_boxModule [NeZero D]
    {M : Mod C Q D ![μ, dualWeight C w μ] (content C w μ)}
    (hM : IsKilledBy (lastBlockIdems Q ![μ, dualWeight C w μ] (content C w μ)) M)
    (hM0 : ¬ Limits.IsZero M) (hend : HasNoIdempotent M) :
    ∃ a : ℤ, Nonempty (M ≅ (gradingShift C Q D ![μ, dualWeight C w μ] (content C w μ) (-a)).obj
      (boxModule C Q D w μ (dualWeight C w μ))) := by
  obtain ⟨b, f, g, hfg⟩ := exists_retraction_boxObj C D Q w μ hC hw (idem_smul_of_isKilledBy hM)
    (exists_ne_zero_of_not_isZero hM0)
  refine ⟨-b, ?_⟩
  rw [neg_neg]
  exact nonempty_iso_of_retraction_of_idempotent f g hfg
    (id_shift_ne_zero (L := (boxObj C D Q w μ).obj) (gen := boxGen C D Q w μ) (a := b)
      (boxShifted C D Q w μ b) rfl (boxClass_boxElt_ne_zero C D Q w μ hC hw)) hend

/-- **The module of the box is rigid**: it is killed off the top and not zero, has no maps to
its other shifts and no idempotent endomorphisms. -/
theorem boxModule_rigid [NeZero D] (μ μ' : I → ℕ) (hμ : μ' = dualWeight C w μ) :
    IsKilledBy (lastBlockIdems Q ![μ, μ'] (content C w μ)) (boxModule C Q D w μ μ') ∧
      ¬ Limits.IsZero (boxModule C Q D w μ μ') ∧
      HasNoShiftedEnd (boxModule C Q D w μ μ') ∧ HasNoIdempotent (boxModule C Q D w μ μ') := by
  subst hμ
  refine ⟨?_, ?_, fun a ha f => hom_boxObj_shift_eq_zero C D Q w μ hC hw (neg_ne_zero.2 ha) f,
    fun f hf => eq_zero_or_eq_id_of_smul_id hf (exists_smul_id_boxObj C D Q w μ hC hw f)⟩
  · rintro _ ⟨s, hs, rfl⟩ x
    refine idem_smul_boxObj_eq_zero C D Q w μ hC hw ?_ x
    have h : 0 < Multiset.card (content C w μ) - (s.kappa 1 : ℕ) := hs
    omega
  · exact not_isZero_of_ne_zero (X := boxObj C D Q w μ) (x := boxGen C D Q w μ)
      (boxClass_boxElt_ne_zero C D Q w μ hC hw)

end FloerLinks.Webster

end
