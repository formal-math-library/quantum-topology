/-
Associator and unitor classes of the circle are unique, for arbitrary gluings.
-/
import Canon.Lemmas.BordismPresentation.Model.CircleCellsUnique
import Canon.Lemmas.BordismPresentation.Signature.Forget.Lines

/-!
# Uniqueness of the associator and unitor classes of the circle

For standard models of a pair of pants and of a disc, only one class of bordisms commutes with the
reflections of the surfaces in each of the three cases of the associator and of the two unitors.
The composites, the disjoint unions, the identity and the structure bordisms are arbitrary ones,
not those of the bordism bicategory.

## Main results

* `FurtherNotions.CircleIsotopy.associatorClass_unique`,
  `FurtherNotions.CircleIsotopy.leftUnitorClass_unique`,
  `FurtherNotions.CircleIsotopy.rightUnitorClass_unique`.
-/

open scoped Manifold ContDiff ComplexConjugate
open CategoryTheory Bicategory Set
open BordismB BordismB.TwoBordism BordismB.MonoidalCells Oriented Oriented.CobBicat
open BordismPresentation.Model

noncomputable section

namespace FurtherNotions.CircleIsotopy

/-- The bijection of an isomorphism of bordisms. -/
def points {m : ℕ} {M N : ClosedOrientedManifold m} {S T : BordismB M N} (φ : CollarDiffeo S T) :
    S.carrier ≃ T.carrier :=
  ⟨φ, φ.symm, φ.symm_apply_apply, φ.apply_symm_apply⟩

/-- A class between two bordisms is determined by its composite with isomorphisms. -/
theorem eq_of_conj {m : ℕ} {M N : ClosedOrientedManifold m} {X X' Z Z' : BordismB M N}
    {a b : Class X Z} (Φ : CollarDiffeo X X') (Ψ : CollarDiffeo Z Z')
    (h : Class.vcomp (Class.ofDiffeo Φ.symm) (Class.vcomp a (Class.ofDiffeo Ψ)) =
      Class.vcomp (Class.ofDiffeo Φ.symm) (Class.vcomp b (Class.ofDiffeo Ψ))) : a = b := by
  have key : ∀ c : Class X Z, Class.vcomp (Class.ofDiffeo Φ) (Class.vcomp
      (Class.vcomp (Class.ofDiffeo Φ.symm) (Class.vcomp c (Class.ofDiffeo Ψ)))
        (Class.ofDiffeo Ψ.symm)) = c := fun c => by
    rw [← Class.vcomp_assoc, ← Class.vcomp_assoc, Class.vcomp_ofDiffeo_symm, Class.id_vcomp,
      Class.vcomp_assoc, Class.vcomp_ofDiffeo_symm, Class.vcomp_id]
  rw [← key a, h, key b]

variable {V : BordismB (circle.sum circle) circle} {ι : V.carrier → ℂ} {σ : V.carrier → V.carrier}
  {D : BordismB (ClosedOrientedManifold.empty 1) circle} {κ : D.carrier → ℂ}
  {δ : D.carrier → D.carrier} {C : BordismB circle circle}

/-- **An associator class is unique**, for all gluings and products. -/
theorem associatorClass_unique (hV : IsStandardPants V ι) (hσ : ∀ p, ι (σ p) = conj (ι p))
    (hC : IsProductOver C (id : Circle → Circle))
    {A : BordismB ((circle.sum circle).sum circle) (circle.sum (circle.sum circle))}
    (hA : IsProductOver A (Equiv.sumAssoc circle.carrier circle.carrier circle.carrier))
    {X : BordismB ((circle.sum circle).sum circle) circle} {i₁ : (V.sum C).carrier → X.carrier}
    {i₂ : V.carrier → X.carrier} (hX : IsGluing (V.sum C) V X i₁ i₂)
    {Y : BordismB (circle.sum (circle.sum circle)) circle} {k₁ : (C.sum V).carrier → Y.carrier}
    {k₂ : V.carrier → Y.carrier} (hY : IsGluing (C.sum V) V Y k₁ k₂)
    {Z : BordismB ((circle.sum circle).sum circle) circle} {l₁ : A.carrier → Z.carrier}
    {l₂ : Y.carrier → Z.carrier} (hZ : IsGluing A Y Z l₁ l₂) {a b : Class X Z}
    (ha : a.IsAssociatorClass σ i₁ i₂ Sum.inl Sum.inr l₁ l₂ k₁ k₂ Sum.inl Sum.inr)
    (hb : b.IsAssociatorClass σ i₁ i₂ Sum.inl Sum.inr l₁ l₂ k₁ k₂ Sum.inl Sum.inr) : a = b := by
  let φ := Tight.sumAssoc (CobBicat.of circle) (CobBicat.of circle) (CobBicat.of circle)
  let I : BordismB circle circle := cylinder circle
  let A' : BordismB ((circle.sum circle).sum circle) (circle.sum (circle.sum circle)) := companion φ
  obtain ⟨φC, hCi, hCo⟩ := exists_keepsCollars hC (T := I)
    ⟨id, _, HEq.rfl, isProduct_cylinder circle⟩
  obtain ⟨φA, hAi, hAo⟩ := exists_keepsCollars hA (T := A')
    ⟨_, _, HEq.rfl, isProduct_ofDiffeoChart φ.1 φ.2⟩
  obtain ⟨Φ, Φ₁, Φ₂⟩ := hX.exists_collarDiffeo (isGluing_glueL_glueR (V.sum I) V)
    ((CollarDiffeo.refl V).sum φC) (CollarDiffeo.refl V)
  obtain ⟨U, U₁, U₂⟩ := hY.exists_collarDiffeo (isGluing_glueL_glueR (I.sum V) V)
    (φC.sum (CollarDiffeo.refl V)) (CollarDiffeo.refl V)
  obtain ⟨Ψ, Ψ₁, Ψ₂⟩ := hZ.exists_collarDiffeo (isGluing_glueL_glueR A' (glue (I.sum V) V)) φA U
  have key : ∀ {a : Class X Z},
      a.IsAssociatorClass σ i₁ i₂ Sum.inl Sum.inr l₁ l₂ k₁ k₂ Sum.inl Sum.inr →
      (Class.vcomp (Class.ofDiffeo Φ.symm) (Class.vcomp a (Class.ofDiffeo Ψ))).IsAssociatorClass σ
        (glueL (V.sum I) V) (glueR (V.sum I) V) Sum.inl Sum.inr (glueL A' (glue (I.sum V) V))
        (glueR A' (glue (I.sum V) V)) (glueL (I.sum V) V) (glueR (I.sum V) V) Sum.inl Sum.inr :=
    fun h => h.transfer Φ Ψ (Equiv.refl _) (points φC) (points ((CollarDiffeo.refl V).sum φC))
      (points (φC.sum (CollarDiffeo.refl V))) (points φA) (points U) (fun _ => rfl)
      (fun t ht => ht.transfer φC hCi hCo) (fun t ht => ht.transfer φA hAi hAo)
      Φ₁ Φ₂ (fun _ => rfl) (fun _ => rfl) Ψ₁ Ψ₂ U₁ U₂ (fun _ => rfl) fun _ => rfl
  obtain ⟨ιC, ιL, ιR, hM⟩ := exists_treeModels (m := V) hV
  obtain ⟨P, F, -, hF, hP⟩ := exists_regroupDiffeo hM
  exact eq_of_conj Φ Ψ ((assocClass_eq_regroup hV hσ hM hF hP (key ha)).trans
    (assocClass_eq_regroup hV hσ hM hF hP (key hb)).symm)

/-- **A left unitor class is unique**, for all gluings and products. -/
theorem leftUnitorClass_unique (hV : IsStandardPants V ι) (hD : IsStandardDisc D κ)
    (hσ : ∀ p, ι (σ p) = conj (ι p)) (hδ : ∀ p, κ (δ p) = conj (κ p))
    (hC : IsProductOver C (id : Circle → Circle))
    {L : BordismB ((ClosedOrientedManifold.empty 1).sum circle) circle}
    (hL : IsProductOver L (Equiv.emptySum (ClosedOrientedManifold.empty 1).carrier circle.carrier))
    {X : BordismB ((ClosedOrientedManifold.empty 1).sum circle) circle}
    {i₁ : (D.sum C).carrier → X.carrier} {i₂ : V.carrier → X.carrier}
    (hX : IsGluing (D.sum C) V X i₁ i₂) {a b : Class X L}
    (ha : a.IsUnitorClass σ δ i₁ i₂ Sum.inl Sum.inr)
    (hb : b.IsUnitorClass σ δ i₁ i₂ Sum.inl Sum.inr) : a = b := by
  let φ := Tight.emptySum (CobBicat.of circle)
  let I : BordismB circle circle := cylinder circle
  let L' : BordismB ((ClosedOrientedManifold.empty 1).sum circle) circle := companion φ
  obtain ⟨φC, hCi, hCo⟩ := exists_keepsCollars hC (T := I)
    ⟨id, _, HEq.rfl, isProduct_cylinder circle⟩
  obtain ⟨φL, hLi, hLo⟩ := exists_keepsCollars hL (T := L')
    ⟨_, _, HEq.rfl, isProduct_ofDiffeoChart φ.1 φ.2⟩
  obtain ⟨Φ, Φ₁, Φ₂⟩ := hX.exists_collarDiffeo (isGluing_glueL_glueR (D.sum I) V)
    ((CollarDiffeo.refl D).sum φC) (CollarDiffeo.refl V)
  have key : ∀ {a : Class X L}, a.IsUnitorClass σ δ i₁ i₂ Sum.inl Sum.inr →
      (Class.vcomp (Class.ofDiffeo Φ.symm) (Class.vcomp a (Class.ofDiffeo φL))).IsUnitorClass σ δ
        (glueL (D.sum I) V) (glueR (D.sum I) V) Sum.inl Sum.inr :=
    fun h => h.transfer Φ φL (Equiv.refl _) (Equiv.refl _) (points φC)
      (points ((CollarDiffeo.refl D).sum φC)) (fun _ => rfl) (fun _ => rfl)
      (fun t ht => ht.transfer φC hCi hCo) (fun t ht => ht.transfer φL hLi hLo)
      Φ₁ Φ₂ (fun _ => rfl) fun _ => rfl
  exact eq_of_conj Φ φL
    (BordismPresentation.Model.leftUnitorClass_unique hV hD hσ hδ (key ha) (key hb))

/-- **A right unitor class is unique**, for all gluings and products. -/
theorem rightUnitorClass_unique (hV : IsStandardPants V ι) (hD : IsStandardDisc D κ)
    (hσ : ∀ p, ι (σ p) = conj (ι p)) (hδ : ∀ p, κ (δ p) = conj (κ p))
    (hC : IsProductOver C (id : Circle → Circle))
    {R : BordismB (circle.sum (ClosedOrientedManifold.empty 1)) circle}
    (hR : IsProductOver R (Equiv.sumEmpty circle.carrier (ClosedOrientedManifold.empty 1).carrier))
    {X : BordismB (circle.sum (ClosedOrientedManifold.empty 1)) circle}
    {i₁ : (C.sum D).carrier → X.carrier} {i₂ : V.carrier → X.carrier}
    (hX : IsGluing (C.sum D) V X i₁ i₂) {a b : Class X R}
    (ha : a.IsUnitorClass σ δ i₁ i₂ Sum.inr Sum.inl)
    (hb : b.IsUnitorClass σ δ i₁ i₂ Sum.inr Sum.inl) : a = b := by
  let φ := Tight.sumEmpty (CobBicat.of circle)
  let I : BordismB circle circle := cylinder circle
  let R' : BordismB (circle.sum (ClosedOrientedManifold.empty 1)) circle := companion φ
  obtain ⟨φC, hCi, hCo⟩ := exists_keepsCollars hC (T := I)
    ⟨id, _, HEq.rfl, isProduct_cylinder circle⟩
  obtain ⟨φR, hRi, hRo⟩ := exists_keepsCollars hR (T := R')
    ⟨_, _, HEq.rfl, isProduct_ofDiffeoChart φ.1 φ.2⟩
  obtain ⟨Φ, Φ₁, Φ₂⟩ := hX.exists_collarDiffeo (isGluing_glueL_glueR (I.sum D) V)
    (φC.sum (CollarDiffeo.refl D)) (CollarDiffeo.refl V)
  have key : ∀ {a : Class X R}, a.IsUnitorClass σ δ i₁ i₂ Sum.inr Sum.inl →
      (Class.vcomp (Class.ofDiffeo Φ.symm) (Class.vcomp a (Class.ofDiffeo φR))).IsUnitorClass σ δ
        (glueL (I.sum D) V) (glueR (I.sum D) V) Sum.inr Sum.inl :=
    fun h => h.transfer Φ φR (Equiv.refl _) (Equiv.refl _) (points φC)
      (points (φC.sum (CollarDiffeo.refl D))) (fun _ => rfl) (fun _ => rfl)
      (fun t ht => ht.transfer φC hCi hCo) (fun t ht => ht.transfer φR hRi hRo)
      Φ₁ Φ₂ (fun _ => rfl) fun _ => rfl
  exact eq_of_conj Φ φR
    (BordismPresentation.Model.rightUnitorClass_unique hV hD hσ hδ (key ha) (key hb))

end FurtherNotions.CircleIsotopy
