/-
Isomorphism classes of 2-morphisms of the Morita 3-category of finitely cocomplete categories on
composites of 1-morphisms.
-/
import Canon.Lemmas.HigherFusion.GappedBoundary.AlgCatC.Coherence
import Canon.Lemmas.HigherFusion.GappedBoundary.AssociatorExistsKelly
import Canon.Lemmas.Links5.BimoduleFunctorInverse
import Canon.Lemmas.TensorCat.InducedFunctorComp
import Canon.StatementNotions.HomotopyOneCategory

/-!
# Composition of isomorphism classes of 2-morphisms

* `HigherFusion.BimodCatC.Composite.induced c c' φ ψ`: the isomorphism class of 2-morphisms that two
  classes induce on composites.
* `HigherFusion.BimodCatC.Composite.associator`: the class of the associativity equivalence.
-/

open CategoryTheory TensorCat

open StatementNotions (HomotopyOneCategory)

open StatementNotions.HomotopyOneCategory (homMk homMk_eq_iff)

universe w

noncomputable section

namespace HigherFusion.BimodCatC.Composite

variable {k : Type w} [Field k] {A B C D E : TensorCatC k}

section Induced

variable {M M' M'' : BimodCatC k A B} {N N' N'' : BimodCatC k B C} {P P' P'' : BimodCatC k A C}

/-- The class that two isomorphism classes of 2-morphisms induce on composites. -/
def induced (c : Composite M N P) (c' : Composite M' N' P')
    (φ : (⟨M⟩ : HomotopyOneCategory (BimodCatC k A B)) ⟶ ⟨M'⟩)
    (ψ : (⟨N⟩ : HomotopyOneCategory (BimodCatC k B C)) ⟶ ⟨N'⟩) :
    (⟨P⟩ : HomotopyOneCategory (BimodCatC k A C)) ⟶ ⟨P'⟩ :=
  Quotient.map₂ (sa := isIsomorphicSetoid (M ⟶ M')) (sb := isIsomorphicSetoid (N ⟶ N'))
    (sc := isIsomorphicSetoid (P ⟶ P')) (fun F G => (exists_isInduced c c' F G).choose)
    (fun F F' ⟨α⟩ G G' ⟨β⟩ => (exists_isInduced c c' F G).choose_spec.iso_of_iso
      (exists_isInduced c c' F' G').choose_spec α β) φ ψ

/-- The class of an induced 2-morphism is the induced class. -/
theorem IsInduced.induced_eq {c : Composite M N P} {c' : Composite M' N' P'} {F : M ⟶ M'}
    {G : N ⟶ N'} {H : P ⟶ P'} (h : c.IsInduced c' F G H) :
    c.induced c' (homMk F) (homMk G) = homMk H :=
  homMk_eq_iff.2 ((exists_isInduced c c' F G).choose_spec.iso_of_iso h (Iso.refl F) (Iso.refl G))

/-- Identities induce identities. -/
theorem induced_id (c : Composite M N P) : c.induced c (𝟙 _) (𝟙 _) = 𝟙 _ :=
  IsInduced.induced_eq (isInducedFunctor_id c.functor)

/-- Induced classes compose. -/
theorem induced_comp (c : Composite M N P) (c' : Composite M' N' P') (c'' : Composite M'' N'' P'')
    (φ : (⟨M⟩ : HomotopyOneCategory (BimodCatC k A B)) ⟶ ⟨M'⟩)
    (ψ : (⟨N⟩ : HomotopyOneCategory (BimodCatC k B C)) ⟶ ⟨N'⟩)
    (φ' : (⟨M'⟩ : HomotopyOneCategory (BimodCatC k A B)) ⟶ ⟨M''⟩)
    (ψ' : (⟨N'⟩ : HomotopyOneCategory (BimodCatC k B C)) ⟶ ⟨N''⟩) :
    c.induced c' φ ψ ≫ c'.induced c'' φ' ψ' = c.induced c'' (φ ≫ φ') (ψ ≫ ψ') := by
  obtain ⟨F, rfl⟩ := Quotient.exists_rep φ
  obtain ⟨G, rfl⟩ := Quotient.exists_rep ψ
  obtain ⟨F', rfl⟩ := Quotient.exists_rep φ'
  obtain ⟨G', rfl⟩ := Quotient.exists_rep ψ'
  obtain ⟨H, hH⟩ := exists_isInduced c c' F G
  obtain ⟨K, hK⟩ := exists_isInduced c' c'' F' G'
  exact (congrArg₂ (· ≫ ·) hH.induced_eq hK.induced_eq).trans
    (IsInduced.induced_eq (IsInducedFunctor.comp hH hK)).symm

/-- The isomorphism of composites that two isomorphisms of classes induce. -/
@[simps]
def inducedIso (c : Composite M N P) (c' : Composite M' N' P')
    (i : (⟨M⟩ : HomotopyOneCategory (BimodCatC k A B)) ≅ ⟨M'⟩)
    (j : (⟨N⟩ : HomotopyOneCategory (BimodCatC k B C)) ≅ ⟨N'⟩) :
    (⟨P⟩ : HomotopyOneCategory (BimodCatC k A C)) ≅ ⟨P'⟩ where
  hom := c.induced c' i.hom j.hom
  inv := c'.induced c i.inv j.inv
  hom_inv_id := by rw [induced_comp, i.hom_inv_id, j.hom_inv_id, induced_id]
  inv_hom_id := by rw [induced_comp, i.inv_hom_id, j.inv_hom_id, induced_id]

end Induced

variable {M : BimodCatC k A B} {N : BimodCatC k B C} {L : BimodCatC k C D} {R : BimodCatC k B D}
  {Q : BimodCatC k A C} {X Y : BimodCatC k A D}

/-- Two composites of three 1-morphisms are isomorphic through an associativity equivalence. -/
theorem exists_associator (cR : Composite N L R) (cX : Composite M R X) (cQ : Composite M N Q)
    (cY : Composite Q L Y) : ∃ (i : (⟨X⟩ : HomotopyOneCategory (BimodCatC k A D)) ≅ ⟨Y⟩)
      (a : X ⟶ Y), IsAssociator cR cX cQ cY a ∧ i.hom = homMk a := by
  obtain ⟨a, ha, h⟩ := exists_isAssociator_isEquivalence cR cX cQ cY
  obtain ⟨η⟩ := Published5Lemmas.nonempty_id_iso_comp_inverse a
  obtain ⟨ε⟩ := Published5Lemmas.nonempty_inverse_comp_iso_id a
  exact ⟨⟨homMk a, homMk (Published5Lemmas.inverseBimoduleFunctor a), homMk_eq_iff.2 ⟨η.symm⟩,
    homMk_eq_iff.2 ⟨ε⟩⟩, a, ha, rfl⟩

/-- The class of the associativity equivalence. -/
def associator (cR : Composite N L R) (cX : Composite M R X) (cQ : Composite M N Q)
    (cY : Composite Q L Y) : (⟨X⟩ : HomotopyOneCategory (BimodCatC k A D)) ≅ ⟨Y⟩ :=
  (exists_associator cR cX cQ cY).choose

/-- Every associativity equivalence is in the class. -/
theorem IsAssociator.associator_hom {cR : Composite N L R} {cX : Composite M R X}
    {cQ : Composite M N Q} {cY : Composite Q L Y} {a : X ⟶ Y} (h : IsAssociator cR cX cQ cY a) :
    (associator cR cX cQ cY).hom = homMk a := by
  obtain ⟨b, hb, e⟩ := (exists_associator cR cX cQ cY).choose_spec
  refine e.trans (homMk_eq_iff.2 ?_)
  exact nonempty_iso_of_isAssociator cR.isRelativeDeligneKellyProduct
    cX.isRelativeDeligneKellyProduct (fun γ => R.rightAction_bilinear.1 γ)
    (fun α => X.leftAction_bilinear.1 α) (fun d => X.rightAction_bilinear.1 d)
    (fun α => Y.leftAction_bilinear.1 α) (fun d => Y.rightAction_bilinear.1 d) hb h

/-- The associativity equivalence is natural, on classes. -/
theorem induced_comp_associator {M' : BimodCatC k A B} {N' : BimodCatC k B C} {L' : BimodCatC k C D}
    {R' : BimodCatC k B D} {Q' : BimodCatC k A C} {X' Y' : BimodCatC k A D}
    (cR : Composite N L R) (cX : Composite M R X) (cQ : Composite M N Q) (cY : Composite Q L Y)
    (cR' : Composite N' L' R') (cX' : Composite M' R' X') (cQ' : Composite M' N' Q')
    (cY' : Composite Q' L' Y') (φ : (⟨M⟩ : HomotopyOneCategory (BimodCatC k A B)) ⟶ ⟨M'⟩)
    (ψ : (⟨N⟩ : HomotopyOneCategory (BimodCatC k B C)) ⟶ ⟨N'⟩)
    (χ : (⟨L⟩ : HomotopyOneCategory (BimodCatC k C D)) ⟶ ⟨L'⟩) :
    cX.induced cX' φ (cR.induced cR' ψ χ) ≫ (associator cR' cX' cQ' cY').hom =
      (associator cR cX cQ cY).hom ≫ cY.induced cY' (cQ.induced cQ' φ ψ) χ := by
  obtain ⟨F, rfl⟩ := Quotient.exists_rep φ
  obtain ⟨G, rfl⟩ := Quotient.exists_rep ψ
  obtain ⟨H, rfl⟩ := Quotient.exists_rep χ
  obtain ⟨-, a, ha, -⟩ := exists_associator cR cX cQ cY
  obtain ⟨-, a', ha', -⟩ := exists_associator cR' cX' cQ' cY'
  obtain ⟨GH, hGH⟩ := exists_isInduced cR cR' G H
  obtain ⟨h, hh⟩ := exists_isInduced cX cX' F GH
  obtain ⟨FG, hFG⟩ := exists_isInduced cQ cQ' F G
  obtain ⟨v, hv⟩ := exists_isInduced cY cY' FG H
  rw [ha.associator_hom, ha'.associator_hom]
  exact (congrArg (· ≫ _) ((congrArg (cX.induced cX' _) hGH.induced_eq).trans hh.induced_eq)).trans
    ((homMk_eq_iff.2 (ha.nonempty_iso_comp ha' hGH hh hFG hv)).trans (congrArg (homMk a ≫ ·)
      ((congrArg (cY.induced cY' · _) hFG.induced_eq).trans hv.induced_eq)).symm)

/-- The triangle, on classes. -/
theorem associator_hom_unit {M : BimodCatC k A B} {N : BimodCatC k B C} {X Y : BimodCatC k A C}
    (cX : Composite M N X) (cY : Composite M N Y) :
    (associator (rightUnit N) cX (leftUnit M) cY).hom = cX.induced cY (𝟙 _) (𝟙 _) := by
  obtain ⟨-, a, ha, -⟩ := exists_associator (rightUnit N) cX (leftUnit M) cY
  obtain ⟨h, hh⟩ := exists_isInduced cX cY (𝟙 M) (𝟙 N)
  exact ha.associator_hom.trans ((homMk_eq_iff.2 (ha.nonempty_iso_of_unit hh)).trans
    hh.induced_eq.symm)

/-- The pentagon, on classes. -/
theorem associator_pentagon {M : BimodCatC k A B} {N : BimodCatC k B C} {K : BimodCatC k C D}
    {L : BimodCatC k D E} {P : BimodCatC k A C} {Q : BimodCatC k B D} {R : BimodCatC k C E}
    {X Y : BimodCatC k A D} {U S : BimodCatC k B E} {W O V T Z : BimodCatC k A E}
    (cP : Composite M N P) (cQ : Composite N K Q) (cR : Composite K L R) (cX : Composite P K X)
    (cY : Composite M Q Y) (cU : Composite Q L U) (cS : Composite N R S) (cW : Composite X L W)
    (cO : Composite P R O) (cV : Composite Y L V) (cT : Composite M U T) (cZ : Composite M S Z) :
    cZ.inducedIso cT (Iso.refl _) (associator cR cS cQ cU) ≪≫ associator cU cT cY cV ≪≫
        cV.inducedIso cW (associator cQ cY cP cX) (Iso.refl _) =
      associator cS cZ cP cO ≪≫ associator cR cO cX cW := by
  obtain ⟨-, a₁, h₁, -⟩ := exists_associator cS cZ cP cO
  obtain ⟨-, a₂, h₂, -⟩ := exists_associator cR cO cX cW
  obtain ⟨-, b₁, k₁, -⟩ := exists_associator cR cS cQ cU
  obtain ⟨-, b₂, k₂, -⟩ := exists_associator cU cT cY cV
  obtain ⟨-, b₃, k₃, -⟩ := exists_associator cQ cY cP cX
  obtain ⟨f₁, l₁⟩ := exists_isInduced cZ cT (𝟙 M) b₁
  obtain ⟨f₃, l₃⟩ := exists_isInduced cV cW b₃ (𝟙 L)
  ext
  rw [Iso.trans_hom, Iso.trans_hom, Iso.trans_hom, inducedIso_hom, inducedIso_hom,
    h₁.associator_hom, h₂.associator_hom, k₁.associator_hom, k₂.associator_hom, k₃.associator_hom]
  exact (congrArg₂ (· ≫ ·) l₁.induced_eq (congrArg (_ ≫ ·) l₃.induced_eq)).trans
    (homMk_eq_iff.2 (h₁.pentagon h₂ k₁ l₁ k₂ k₃ l₃))

end HigherFusion.BimodCatC.Composite

end
