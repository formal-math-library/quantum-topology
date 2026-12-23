/-
Isomorphisms of the complexes of marked link diagrams in the category `K_w`, on chains.
-/
import Canon.Lemmas.KhovanovRozansky.ShiftedTerms

/-!
# Isomorphisms in the category `K_w` on chains

The maps of link homology in a movie are given by maps of chains.  Those that are isomorphisms of
complexes up to homotopy represent the isomorphisms `C(D) ≅ C(D')⟨p⟩` of the category `K_w` of
complexes over the homotopy category of graded factorizations, and all of these.

## Main definitions

* `KhovanovRozansky.LinkMarking.IsClass`: the morphism of `K_w` that a map of chains represents.

## Main results

* `KhovanovRozansky.LinkMarking.isHomotopyEquivalence_iff_exists_iso`: the isomorphisms.
* `KhovanovRozansky.LinkMarking.exists_isClass`, `KhovanovRozansky.LinkMarking.IsClass.eq`: every
  morphism is represented, and a map of chains represents at most one.
-/

noncomputable section

open CategoryTheory MatrixFactorization GradedFactorization FurtherTheorems.TangleMovie
open FurtherTheorems.TangleCobordism (hmfComplex exists_hom_of_homotopic)

namespace MatrixFactorization

variable {κ : Type} {n : ℕ} {w : MvPolynomial κ ℚ}
  {A B : CochainComplex (GradedFactorization κ n w) ℤ}

/-- The terms of two maps of one class differ by boundaries, up to homotopy. -/
theorem exists_homotopic_of_map_eq {ψ ψ' : hmfComplex A ⟶ hmfComplex B}
    {u u' : ∀ i, A.X i ⟶ B.X i} (hu : ∀ i, ψ.f i = (toHmfAll κ n w).map (u i))
    (hu' : ∀ i, ψ'.f i = (toHmfAll κ n w).map (u' i))
    (h : (HomotopyCategory.quotient (hmfAll κ n w) (ComplexShape.up ℤ)).map ψ =
      (HomotopyCategory.quotient (hmfAll κ n w) (ComplexShape.up ℤ)).map ψ') :
    ∃ s : ∀ i, A.X (i + 1) ⟶ B.X i, ∀ i, Homotopic (u (i + 1))
      (A.d (i + 1) (i + 1 + 1) ≫ s (i + 1) + s i ≫ B.d i (i + 1) + u' (i + 1)) := by
  let H := HomotopyCategory.homotopyOfEq _ _ h
  choose s hs using fun i =>
    (toHmfAll κ n w).map_surjective (X := A.X (i + 1)) (Y := B.X i) (H.hom (i + 1) i)
  refine ⟨s, fun i => (toHmfAll_map_eq_iff _ _).1 ?_⟩
  have := H.comm (i + 1)
  rw [dNext_eq H.hom (show (ComplexShape.up ℤ).Rel (i + 1) (i + 1 + 1) from rfl),
    prevD_eq H.hom (show (ComplexShape.up ℤ).Rel i (i + 1) from rfl), hu, hu', ← hs, ← hs] at this
  rw [this, Functor.map_add, Functor.map_add, Functor.map_comp, Functor.map_comp]
  rfl

/-- The terms of a map of complexes over the homotopy category commute with the differentials up to
homotopy. -/
theorem homotopic_comp_d {ψ : hmfComplex A ⟶ hmfComplex B} {u : ∀ i, A.X i ⟶ B.X i}
    (hu : ∀ i, ψ.f i = (toHmfAll κ n w).map (u i)) (i : ℤ) :
    Homotopic (u i ≫ B.d i (i + 1)) (A.d i (i + 1) ≫ u (i + 1)) := by
  refine (toHmfAll_map_eq_iff _ _).1 ?_
  rw [Functor.map_comp, Functor.map_comp, ← hu, ← hu]
  exact ψ.comm i (i + 1)

theorem homotopic_sub_iff {M N : GradedFactorization κ n w} {f g h : M ⟶ N} :
    Homotopic (f - h) g ↔ Homotopic f (g + h) :=
  exists_congr fun k => and_congr_right fun _ => by
    rw [show (f - h).1 - g.1 = f.1 - (g + h).1 from by
      show f.1 - h.1 - g.1 = f.1 - (g.1 + h.1)
      abel]

end MatrixFactorization

namespace KhovanovRozansky.LinkMarking

variable {X Y : Σ P : Diagram.PD, P.Orientation} {m : LinkMarking X} {m' : LinkMarking Y} {n : ℕ}
  {s t : ZMod 2 × ℤ} {p q : ZMod 2}

theorem hasTerms_of_ofTerm {u : ∀ i, (m.shiftedComplex n s).X i ⟶ (m'.shiftedComplex n t).X i}
    {f : m.Chain n →ₗ[ℚ] m'.Chain n}
    (hf : ∀ i x, f (m.ofTerm n i x) = m'.ofTerm n i (plain (u i).1 x)) :
    HasTerms u f := fun i v => by
  induction v using induction_ofTerm with
  | term k x =>
    rw [hf]
    by_cases hk : k = i
    · subst hk
      rw [element_ofTerm, element_ofTerm]
    · rw [element_ofTerm_of_ne m n hk, element_ofTerm_of_ne m' n hk, map_zero]
  | add v w hv hw => rw [element_add, map_add, map_add, element_add, hv, hw]

/-- The composite of two maps and the identity, on terms. -/
theorem HasTerms.comp_sub_id {u : ∀ i, (m.shiftedComplex n s).X i ⟶ (m'.shiftedComplex n t).X i}
    {v : ∀ i, (m'.shiftedComplex n t).X i ⟶ (m.shiftedComplex n s).X i}
    {f : m.Chain n →ₗ[ℚ] m'.Chain n} {g : m'.Chain n →ₗ[ℚ] m.Chain n} (hu : HasTerms u f)
    (hv : HasTerms v g) :
    HasTerms (fun i => u i ≫ v i - 𝟙 _) (g ∘ₗ f - LinearMap.id) := fun i w => by
  have e : plain (u i ≫ v i - 𝟙 _).1 (m.element n i w) =
    plain (v i).1 (plain (u i).1 (m.element n i w)) - m.element n i w := rfl
  rw [e, hu, hv, LinearMap.sub_apply, element_sub]
  rfl

/-- Maps of complexes whose values are inverse up to homotopy on chains are inverse. -/
theorem map_comp_eq_id {u : ∀ i, (m.shiftedComplex n s).X i ⟶ (m'.shiftedComplex n t).X i}
    {v : ∀ i, (m'.shiftedComplex n t).X i ⟶ (m.shiftedComplex n s).X i}
    {f : m.Chain n →ₗ[ℚ] m'.Chain n} {g : m'.Chain n →ₗ[ℚ] m.Chain n} (hu : HasTerms u f)
    (hv : HasTerms v g) {ψ : hmfComplex (m.shiftedComplex n s) ⟶ hmfComplex (m'.shiftedComplex n t)}
    {φ : hmfComplex (m'.shiftedComplex n t) ⟶ hmfComplex (m.shiftedComplex n s)}
    (hψ : ∀ i, ψ.f i = (toHmfAll _ n _).map (u i)) (hφ : ∀ i, φ.f i = (toHmfAll _ n _).map (v i)) :
    (HomotopyCategory.quotient _ (ComplexShape.up ℤ)).map ψ ≫
      (HomotopyCategory.quotient _ (ComplexShape.up ℤ)).map φ = 𝟙 _ ↔
        m.IsNullHomotopic n (g ∘ₗ f - LinearMap.id) := by
  rw [isNullHomotopic_iff_exists_homotopic (hu.comp_sub_id hv)]
  have h₁ : ∀ i, (ψ ≫ φ).f i = (toHmfAll _ n _).map (u i ≫ v i) := fun i => by
    rw [HomologicalComplex.comp_f, hψ, hφ, Functor.map_comp]
    rfl
  have h₂ : ∀ i, (𝟙 (hmfComplex (m.shiftedComplex n s)) : _ ⟶ _).f i =
      (toHmfAll _ n _).map (𝟙 ((m.shiftedComplex n s).X i)) := fun i =>
    ((toHmfAll _ n _).map_id _).symm
  rw [← Functor.map_comp, ← CategoryTheory.Functor.map_id]
  constructor
  · intro h
    obtain ⟨S, hS⟩ := exists_homotopic_of_map_eq h₁ h₂ h
    exact ⟨S, fun i => homotopic_sub_iff.2 (hS i)⟩
  · rintro ⟨S, hS⟩
    rw [← sub_eq_zero, ← Functor.map_sub]
    refine FurtherTheorems.TangleCobordism.quotient_map_eq_zero (u := fun i => u i ≫ v i - 𝟙 _)
      (fun i => ?_) S hS
    rw [HomologicalComplex.sub_f_apply, h₁, h₂, Functor.map_sub]
    rfl

/-- Every morphism of complexes over the homotopy category has terms, and they are those of a map of
chains. -/
theorem exists_hasTerms (ψ : hmfComplex (m.shiftedComplex n s) ⟶
    hmfComplex (m'.shiftedComplex n t)) :
    ∃ (u : ∀ i, (m.shiftedComplex n s).X i ⟶ (m'.shiftedComplex n t).X i)
      (f : m.Chain n →ₗ[ℚ] m'.Chain n),
        (∀ i, ψ.f i = (toHmfAll _ n _).map (u i)) ∧ HasTerms u f := by
  choose u hu using fun i => (toHmfAll _ n _).map_surjective (X := (m.shiftedComplex n s).X i)
    (Y := (m'.shiftedComplex n t).X i) (ψ.f i)
  obtain ⟨f, hf⟩ := exists_ofTerm_eq (m := m) (m' := m') (n := n) (a := id) (b := id)
    Function.bijective_id fun i => plain (u i).1
  exact ⟨u, f, fun i => (hu i).symm, hasTerms_of_ofTerm hf⟩

/-- **Isomorphisms on chains** are the isomorphisms of the category `K_w`, with shifts of both
complexes. -/
theorem isHomotopyEquivalence_iff_exists_hasTerms {f : m.Chain n →ₗ[ℚ] m'.Chain n} :
    m.IsHomotopyEquivalence n m' (p + q) f ↔
      ∃ (e : (HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj
          (hmfComplex (m.shiftedComplex n (p, 0))) ≅ (HomotopyCategory.quotient _ _).obj
            (hmfComplex (m'.shiftedComplex n (q, 0))))
        (ψ : hmfComplex (m.shiftedComplex n (p, 0)) ⟶ hmfComplex (m'.shiftedComplex n (q, 0)))
        (u : ∀ i, (m.shiftedComplex n (p, 0)).X i ⟶ (m'.shiftedComplex n (q, 0)).X i),
          e.hom = (HomotopyCategory.quotient _ _).map ψ ∧
            (∀ i, ψ.f i = (toHmfAll _ n _).map (u i)) ∧ HasTerms u f := by
  constructor
  · rintro ⟨hf, g, hg, h₁, h₂⟩
    rw [add_comm p q] at hg
    obtain ⟨u, hu, huf⟩ := (isChainMap_iff_exists_hasTerms (s := (p, 0)) (t := (q, 0))).1 hf
    obtain ⟨v, hv, hvg⟩ := (isChainMap_iff_exists_hasTerms (s := (q, 0)) (t := (p, 0))).1 hg
    obtain ⟨ψ, hψ⟩ := exists_hom_of_homotopic u hu
    obtain ⟨φ, hφ⟩ := exists_hom_of_homotopic v hv
    exact ⟨⟨(HomotopyCategory.quotient _ _).map ψ, (HomotopyCategory.quotient _ _).map φ,
      (map_comp_eq_id huf hvg hψ hφ).2 h₁, (map_comp_eq_id hvg huf hφ hψ).2 h₂⟩, ψ, u, rfl, hψ, huf⟩
  · rintro ⟨e, ψ, u, he, hψ, huf⟩
    obtain ⟨φ, hφ⟩ := (HomotopyCategory.quotient _ (ComplexShape.up ℤ)).map_surjective e.inv
    obtain ⟨v, g, hφ', hvg⟩ := exists_hasTerms φ
    refine ⟨(isChainMap_iff_exists_hasTerms (s := (p, 0)) (t := (q, 0))).2
      ⟨u, homotopic_comp_d hψ, huf⟩, g, ?_, (map_comp_eq_id huf hvg hψ hφ').1 ?_,
        (map_comp_eq_id hvg huf hφ' hψ).1 ?_⟩
    · rw [add_comm p q]
      exact (isChainMap_iff_exists_hasTerms (s := (q, 0)) (t := (p, 0))).2
        ⟨v, homotopic_comp_d hφ', hvg⟩
    · rw [← he, hφ, e.hom_inv_id]
    · rw [← he, hφ, e.inv_hom_id]

variable (m n) in
/-- The complex `C(D)` of a marked link diagram, an object of the category `K_w`. -/
abbrev object : Kw n fun _ : Fin 0 ⊕ Fin 0 => false :=
  (Kw.ofComplex n _).obj (complex n (TangleB.PD.ofLinkCode X.1) (linkOrientation X.1 X.2) m
    (fun _ => false) fun p => p.elim (fun i => i.elim0) fun i => i.elim0)

/-- The morphism `φ : C(D) → C(D')⟨p⟩` of `K_w` is the class of the map `f` of chains: of a chain
map whose terms are the classes of homomorphisms with the values of `f`. -/
def IsClass (φ : m.object n ⟶ (Kw.shift (p, 0)).obj (m'.object n))
    (f : m.Chain n →ₗ[ℚ] m'.Chain n) : Prop :=
  let A := (m.object n).as
  let B := ((Kw.shift (p, 0)).obj (m'.object n)).as
  ∃ ψ : A ⟶ B, φ = (Kw.ofComplex n _).map ψ ∧
    ∀ i, ∃ u : (A.X i).as ⟶ (B.X i).as, ψ.f i = (toHmfAll _ n _).map u ∧
      ∀ v, u.1 (m.element n i v) = m'.element n i (f v)

variable (m n) in
/-- The complex with the shift `⟨0⟩` is the complex itself. -/
def shiftZeroIso : m.strictComplex n ≅ m.shiftedComplex n 0 :=
  HomologicalComplex.Hom.isoOfComponents (fun _ => (Kw.identityIso (fun _ => add_zero _)
    (fun _ => add_zero _) (one_smul ℤ _)).symm) fun _ _ _ => rfl

/-- **The isomorphisms of the category `K_w` on chains.**  A map of chains is an isomorphism
`C(D) ≅ C(D')⟨p⟩` of complexes up to homotopy exactly if its class in `K_w` is an isomorphism. -/
theorem isHomotopyEquivalence_iff_exists_iso {f : m.Chain n →ₗ[ℚ] m'.Chain n} :
    m.IsHomotopyEquivalence n m' p f ↔
      ∃ e : m.object n ≅ (Kw.shift (p, 0)).obj (m'.object n), IsClass e.hom f := by
  let F := (toHmfAll (Fin 0 ⊕ Fin 0) n (boundaryPotential n fun _ => false)).mapHomologicalComplex
    (ComplexShape.up ℤ)
  let J := F.mapIso (m.shiftZeroIso n)
  let Q := HomotopyCategory.quotient (hmfAll (Fin 0 ⊕ Fin 0) n (boundaryPotential n fun _ => false))
    (ComplexShape.up ℤ)
  constructor
  · intro h
    rw [← zero_add p] at h
    obtain ⟨e, ψ, u, he, hψ, hu⟩ := isHomotopyEquivalence_iff_exists_hasTerms.1 h
    refine ⟨Q.mapIso J ≪≫ e, J.hom ≫ ψ, ?_, fun i => ⟨(m.shiftZeroIso n).hom.f i ≫ u i, ?_, hu i⟩⟩
    · exact (congrArg (Q.map J.hom ≫ ·) he).trans (Q.map_comp _ _).symm
    · exact (congrArg (J.hom.f i ≫ ·) (hψ i)).trans ((toHmfAll _ n _).map_comp _ _).symm
  · rintro ⟨e, ψ, he, h⟩
    choose u hψ hu using h
    rw [← zero_add p]
    refine isHomotopyEquivalence_iff_exists_hasTerms.2 ⟨(Q.mapIso J).symm ≪≫ e, J.inv ≫ ψ,
      fun i => (m.shiftZeroIso n).inv.f i ≫ u i, ?_, fun i => ?_, hu⟩
    · exact (congrArg (Q.map J.inv ≫ ·) he).trans (Q.map_comp _ _).symm
    · exact (congrArg (J.inv.f i ≫ ·) (hψ i)).trans ((toHmfAll _ n _).map_comp _ _).symm

/-- Every morphism of `K_w` between these complexes is the class of a map of chains. -/
theorem exists_isClass (φ : m.object n ⟶ (Kw.shift (p, 0)).obj (m'.object n)) :
    ∃ f : m.Chain n →ₗ[ℚ] m'.Chain n, IsClass φ f := by
  obtain ⟨ψ, hψ⟩ := (HomotopyCategory.quotient _ (ComplexShape.up ℤ)).map_surjective φ
  let F := (toHmfAll (Fin 0 ⊕ Fin 0) n (boundaryPotential n fun _ => false)).mapHomologicalComplex
    (ComplexShape.up ℤ)
  let J := F.mapIso (m.shiftZeroIso n)
  obtain ⟨u, f, hu, hf⟩ := exists_hasTerms (J.inv ≫ ψ)
  refine ⟨f, ψ, hψ.symm, fun i => ⟨(m.shiftZeroIso n).hom.f i ≫ u i, ?_, hf i⟩⟩
  exact (congrArg (fun χ => HomologicalComplex.Hom.f χ i) (J.hom_inv_id_assoc ψ).symm).trans
    ((congrArg (J.hom.f i ≫ ·) (hu i)).trans ((toHmfAll _ n _).map_comp _ _).symm)

/-- A map of chains has at most one class. -/
theorem IsClass.eq {φ φ' : m.object n ⟶ (Kw.shift (p, 0)).obj (m'.object n)}
    {f : m.Chain n →ₗ[ℚ] m'.Chain n} (h : IsClass φ f) (h' : IsClass φ' f) : φ = φ' := by
  obtain ⟨ψ, rfl, h⟩ := h
  obtain ⟨ψ', rfl, h'⟩ := h'
  refine congrArg _ (HomologicalComplex.hom_ext _ _ fun i => ?_)
  obtain ⟨u, hu, hf⟩ := h i
  obtain ⟨u', hu', hf'⟩ := h' i
  rw [hu, hu']
  refine congrArg _ (Subtype.ext (LinearMap.ext fun x => ?_))
  obtain ⟨v, -, rfl⟩ := m.exists_element_eq n i x
  exact (hf v).trans (hf' v).symm

end KhovanovRozansky.LinkMarking

end
