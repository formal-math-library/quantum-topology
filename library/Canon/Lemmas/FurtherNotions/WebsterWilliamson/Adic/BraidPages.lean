import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.BraidDuality
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.BraidSupport
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.ComplementDimension
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.FiltrationUniqueness
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.PerversePieces
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.VarietyDegrees
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Reduction.FiltrationPieces
import Canon.Lemmas.StatementNotions.WebsterWilliamson.TowerSpectralObject
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Transport.BraidSheaf
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Transport.Hypercohomology
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Transport.Weights
import Canon.StatementNotions.WebsterWilliamson.FilteredObject

/-!
# Pages of filtrations of the sheaf of a closed braid

A perverse complex of `ℓ`-adic systems that corresponds to the sheaf of a closed braid has exactly
one finite filtration whose graded pieces are pure, and perverse after a common shift. The second
page of its spectral sequence is the triply graded homology of the braid.

## Main results

* `FurtherNotions.WebsterWilliamson.exists_isFiltration`
* `FurtherNotions.WebsterWilliamson.nonempty_iso_of_isFiltration_braid`
* `FurtherNotions.WebsterWilliamson.nonempty_page_equiv_of_isFiltration`
-/

open CategoryTheory DerivedCategory Limits Triangulated WebsterWilliamson Charts QuotientStack
open StatementNotions.WebsterWilliamson WebsterWilliamson.SpectralObject

noncomputable section

namespace FurtherNotions.WebsterWilliamson

/-- A spectral object with values in the image of a fully faithful triangulated functor comes from a
spectral object. -/
theorem exists_spectralObject_of_essImage {C D : Type*} [Category* C] [HasZeroObject C]
    [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
    [Category* D] [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
    [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] (G : C ⥤ D) [G.CommShift ℤ]
    [G.IsTriangulated] [G.Full] [G.Faithful] {ι : Type*} [Category* ι] (W : SpectralObject D ι)
    (hW : ∀ X, G.essImage (W.ω₁.obj X)) :
    ∃ W' : SpectralObject C ι, ∀ X, Nonempty (G.obj (W'.ω₁.obj X) ≅ W.ω₁.obj X) := by
  let G₁ : C ⥤ G.essImage.FullSubcategory := G.essImage.lift G G.obj_mem_essImage
  have : G₁.EssSurj := ⟨fun X ↦ X.2.imp fun Y h ↦ h.map fun e ↦ G.essImage.isoMk e⟩
  have : G₁.IsEquivalence := {}
  obtain ⟨G', _, _, _, ⟨i⟩, _⟩ := exists_triangulated_inverse G₁
  exact ⟨(SpectralObject.lift W hW).mapTriangulatedFunctor G',
    fun X ↦ ⟨G.essImage.ι.mapIso (i.app _)⟩⟩

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)} {k : Type} [Field k] [Fintype k] {F : Type}
  [Field F] [Algebra k F] [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} [FiniteDimensional ℚ_[ℓ] E]

section

variable (r : SquareRoot E k)

/-- The graded pieces of a closed braid come from pure complexes of `ℓ`-adic systems that are
perverse after a common shift. -/
theorem exists_weightPieces_iso {Ψ : Charts.RationalComplex (braidStack w k) F E ⥤
      Weil.RationalComplex (braidStack w k) F E} [Ψ.CommShift ℤ]
    (i : Charts.ofLattice _ F E ⋙ Ψ ≅ toSystemComplex _ F E ⋙ Weil.ofLattice _ F E) (v : ℤ) :
    ∃ A : Adic.RationalComplex (braidStack w k) F E, Adic.IsPure v A ∧
      Adic.IsPerverse (A⟦(w.length * (n + 1) + n : ℤ)⟧) ∧
      HasPureLattice v ((toWeilRational _ F E).obj A) ∧
      Nonempty ((toWeilRational _ F E).obj A ≅ Ψ.obj (((weightPieces w F r).X (-v))⟦v⟧)) := by
  have : IsAlgClosed F := IsAlgClosure.isAlgClosed k
  have hK := isPureSum_wordComplex (hasPurity w k F ℓ) (-v)
  rw [neg_neg] at hK
  obtain ⟨L, ⟨e⟩, h₁, h₂⟩ := exists_lattice_of_isPureSum r hK
  obtain ⟨m, Z, u, hu, e'⟩ := hK.exists_iso r.2
  refine ⟨_, h₂, h₁, ⟨(toWeilLattice _ F E).obj L, ?_, ⟨(ofLatticeWeilIso _ F).symm.app L⟩⟩,
    ⟨(ofLatticeWeilIso _ F).app L ≪≫ ?_⟩⟩
  · exact (HasPureSupport _ F E v).prop_of_iso e.symm (hasPureSupport_toSystem hu e')
  · let T := (twistedExtension (braidStack w k) F ℤ_[ℓ] (r.1 ^ (-w.length : ℤ))).mapDerivedPlus
    let X := ((wordComplex w F ℓ (k := k)).X (-v))⟦(w.length : ℤ)⟧
    let M : (Charts.constructibleComplex (braidStack w k) F (IntegerRing E) ℓ).FullSubcategory :=
      ⟨T.obj X, constructibleComplex_integralPieces w F r (-v)⟩
    let Q := (toSystem (braidStack w k) F (IntegerRing E)).mapDerivedPlus
    let N := (toSystemComplex (braidStack w k) F E).obj M
    have f : (toWeilLattice _ F E).obj L ≅ N⟦v⟧ := ObjectProperty.isoMk _
      (e ≪≫ ((T ⋙ Q).commShiftIso v).app X ≪≫
        ((Weil.latticeComplex (braidStack w k) F E).ι.commShiftIso v).symm.app N)
    exact (Weil.ofLattice (braidStack w k) F E).mapIso f ≪≫
      ((Weil.ofLattice (braidStack w k) F E).commShiftIso v).app N ≪≫
        (shiftFunctor _ v).mapIso (i.symm.app M) ≪≫ (Ψ.commShiftIso v).symm.app _

/-- The sheaf of a closed braid has a finite filtration with pure graded pieces. They come from pure
complexes of `ℓ`-adic systems that are perverse after a common shift. The second page of its
spectral sequence is the triply graded homology of the braid. -/
theorem exists_spectralObject_pieces :
    ∃ W : SpectralObject (Weil.RationalComplex (braidStack w k) F E) EInt,
      Nonempty (W.quotient (bot_le : (⊥ : EInt) ≤ ⊤) ≅ Weil.braidSheaf w F r) ∧
      (∃ a b : ℤ, (∀ i ≤ a, IsZero (W.quotient (bot_le : ⊥ ≤ (i : EInt)))) ∧
        ∀ i ≥ b, IsZero (W.quotient (le_top : (i : EInt) ≤ ⊤))) ∧
      (∀ v, ∃ A : Adic.RationalComplex (braidStack w k) F E, Adic.IsPure v A ∧
        Adic.IsPerverse (A⟦(w.length * (n + 1) + n : ℤ)⟧) ∧
        HasPureLattice v ((toWeilRational _ F E).obj A) ∧
        Nonempty ((toWeilRational _ F E).obj A ≅ W.graded v)) ∧
      ∀ j a l : ℤ,
        letI := Functor.ShiftSequence.tautological (Weil.hypercohomology (braidStack w k) F E 0) ℤ
        Nonempty ((weightFunctor (Nat.card k) (j - a)).obj ((((W.mapHomologicalFunctor
          (Weil.hypercohomology (braidStack w k) F E 0)).spectralSequence
            Abelian.SpectralObject.coreE₁).page 2).X (-l, j)) ≃ₗ[AlgebraicClosure ℚ_[ℓ]]
          Soergel.tripleHomology (Soergel.rouquierEK (AlgebraicClosure ℚ_[ℓ]) n w) (-a)
            (j + a - Multiplicative.toAdd
              (Braid.BraidGroup.exponentSum n (Braid.BraidGroup.mk n (FreeGroup.mk w)))) (-l)) := by
  obtain ⟨Ψ, _, _, _, _, ⟨i⟩⟩ := exists_rationalComplex_equivalence (braidStack w k) F E
  obtain ⟨W, hW, ⟨a, b, ha, hb⟩, hg, hp⟩ := exists_spectralObject_weightPieces w F r
  refine ⟨W.mapTriangulatedFunctor Ψ, ⟨Ψ.mapIso hW.some ≪≫ (nonempty_braidSheaf_iso w F r i).some⟩,
    ⟨a, b, fun i hi ↦ Ψ.map_isZero (ha i hi), fun i hi ↦ Ψ.map_isZero (hb i hi)⟩, fun v ↦ ?_,
      fun j a l ↦ ?_⟩
  · obtain ⟨A, h₁, h₂, h₃, ⟨e⟩⟩ := exists_weightPieces_iso r i v
    exact ⟨A, h₁, h₂, h₃, ⟨e ≪≫ Ψ.mapIso (hg v).some.symm⟩⟩
  · obtain ⟨η⟩ := _root_.WebsterWilliamson.nonempty_hypercohomology_iso ⟨i⟩ 0
    obtain ⟨e₁⟩ := nonempty_page_iso Ψ W η 2 (-l, j)
    obtain ⟨e₂⟩ := hp j a l
    exact ⟨((weightFunctor (Nat.card k) (j - a)).mapIso e₁.symm).toLinearEquiv.trans e₂⟩

end

variable {r : SquareRoot E k} {K : Adic.RationalComplex (braidStack w k) F E}
  (e : Nonempty ((toWeilRational _ F E).obj K ≅ Weil.braidSheaf w F r))
  (hK : Adic.IsPerverse (K⟦(w.length * (n + 1) + n : ℤ)⟧))

include e hK

/-- The sheaf of a closed braid has a finite filtration whose graded pieces are pure, and perverse
after a common shift. -/
theorem exists_isFiltration : ∃ W : SpectralObject (Adic.RationalComplex (braidStack w k) F E) EInt,
    IsFiltration Adic.IsPerverse Adic.IsPure K W := by
  obtain ⟨W, ⟨e'⟩, ⟨a, b, ha, hb⟩, hg, -⟩ := exists_spectralObject_pieces (w := w) (F := F) r
  obtain ⟨e⟩ := e
  let G := toWeilRational (braidStack w k) F E
  obtain ⟨W', hW'⟩ := exists_spectralObject_of_essImage G W fun X ↦ by
    obtain ⟨i, j, f, rfl⟩ := ComposableArrows.mk₁_surjective X
    exact prop_quotient W ha hb (P := G.essImage) (fun _ ↦ G.essImage.prop_of_isZero)
      (fun T hT h₁ h₃ ↦ G.essImage.ext_of_isTriangulatedClosed₂ T hT h₁ h₃) (leOfHom f)
        fun q _ _ ↦ (hg q).imp fun _ h ↦ h.2.2.2
  have h₀ {X : Adic.RationalComplex (braidStack w k) F E} (h : IsZero (G.obj X)) : IsZero X :=
    (IsZero.iff_id_eq_zero X).2 (G.map_injective (h.eq_of_src _ _))
  have hg' (v : ℤ) : Adic.IsPure v (W'.graded v) ∧
      Adic.IsPerverse ((W'.graded v)⟦(w.length * (n + 1) + n : ℤ)⟧) := by
    obtain ⟨A, h₁, h₂, -, ⟨i⟩⟩ := hg v
    have i' : A ≅ W'.graded v := G.preimageIso (i ≪≫ (hW' _).some.symm)
    exact ⟨(Adic.IsPure v).prop_of_iso i' h₁,
      Adic.IsPerverse.prop_of_iso ((shiftFunctor _ _).mapIso i') h₂⟩
  exact ⟨W', ⟨G.preimageIso ((hW' _).some ≪≫ e' ≪≫ e.symm)⟩,
    ⟨a, b, fun i hi ↦ h₀ ((ha i hi).of_iso (hW' _).some),
      fun i hi ↦ h₀ ((hb i hi).of_iso (hW' _).some)⟩, ⟨_, hK, fun v ↦ (hg' v).2⟩, fun v ↦ (hg' v).1⟩

/-- Every such filtration corresponds to the same filtration of the complex of Weil systems. The
second page of its spectral sequence is the triply graded homology of the braid. -/
theorem exists_forall_isFiltration :
    ∃ W₀ : SpectralObject (Weil.RationalComplex (braidStack w k) F E) EInt,
      (∀ W, IsFiltration Adic.IsPerverse Adic.IsPure K W →
        Nonempty (W.mapTriangulatedFunctor (toWeilRational _ F E) ≅ W₀)) ∧ ∀ j a l : ℤ,
        letI := Functor.ShiftSequence.tautological (Weil.hypercohomology (braidStack w k) F E 0) ℤ
        Nonempty ((weightFunctor (Nat.card k) (j - a)).obj ((((W₀.mapHomologicalFunctor
          (Weil.hypercohomology (braidStack w k) F E 0)).spectralSequence
            Abelian.SpectralObject.coreE₁).page 2).X (-l, j)) ≃ₗ[AlgebraicClosure ℚ_[ℓ]]
          Soergel.tripleHomology (Soergel.rouquierEK (AlgebraicClosure ℚ_[ℓ]) n w) (-a)
            (j + a - Multiplicative.toAdd
              (Braid.BraidGroup.exponentSum n (Braid.BraidGroup.mk n (FreeGroup.mk w)))) (-l)) := by
  obtain ⟨W', ⟨e'⟩, hb, hg, hp⟩ := exists_spectralObject_pieces (w := w) (F := F) r
  obtain ⟨e⟩ := e
  let G := toWeilRational (braidStack w k) F E
  let P : ObjectProperty (Weil.RationalComplex (braidStack w k) F E) :=
    Weil.HasLattice (HasPerverseDegrees ℓ)
  have hP {X : Adic.RationalComplex (braidStack w k) F E} {Y}
      (h : Adic.IsPerverse (X⟦(w.length * (n + 1) + n : ℤ)⟧)) (i : G.obj X ≅ Y) :
      P (Y⟦(w.length * (n + 1) + n : ℤ)⟧) :=
    P.prop_of_iso ((G.commShiftIso _).app X ≪≫ (shiftFunctor _ _).mapIso i)
      (hasPerverseDegrees_toWeilRational h)
  have h₂ : IsFiltration P Weil.HasWeightLE (G.obj K) W' := by
    refine ⟨⟨e' ≪≫ e.symm⟩, hb, ⟨_, hP hK (.refl _), fun v ↦ ?_⟩, fun v ↦ ?_⟩
    · obtain ⟨A, -, h, -, ⟨i⟩⟩ := hg v
      exact hP h i
    · obtain ⟨A, h, -, -, ⟨i⟩⟩ := hg v
      exact (Weil.HasWeightLE v).prop_of_iso i (hasWeightLE_toWeilRational h.1)
  obtain ⟨V, hV⟩ := exists_openPart_eq_top (braidStack w k)
  exact ⟨W', fun W hW ↦ nonempty_iso_of_isFiltration (braidStack.isAtlas_universalPoint w k)
    (wellFounded_openPart_braidStack w k)
    (fun U hU ↦ exists_isComplementDim (fun _ _ _ ↦ braidStack.existsUnique_mapPoint) hU.1)
    (fun U hU ↦ exists_hasDualStalks_braidStack F E fun h ↦ hU.1 (top_le_iff.1 (hV ▸ h)))
    (hW.map G (P' := P) (Q' := fun v ↦ Weil.HasWeightLE v ⊓ HasDualWeights v)
      (fun _ ↦ hasPerverseDegrees_toWeilRational) (fun _ _ ↦ isPure_toWeilRational) (.refl _)) h₂
        fun v ↦
        (hg v).elim fun _ h ↦ (HasPureLattice v).prop_of_iso h.2.2.2.some h.2.2.1, hp⟩

variable {W W' : SpectralObject (Adic.RationalComplex (braidStack w k) F E) EInt}
  (hW : IsFiltration Adic.IsPerverse Adic.IsPure K W)

include hW

/-- The sheaf of a closed braid has only one such filtration. -/
theorem nonempty_iso_of_isFiltration_braid (hW' : IsFiltration Adic.IsPerverse Adic.IsPure K W') :
    Nonempty (W ≅ W') := by
  obtain ⟨_, h, -⟩ := exists_forall_isFiltration e hK
  exact ⟨((toWeilRational (braidStack w k) F E).mapTriangulatedSpectralObject EInt).preimageIso
    ((h _ hW).some ≪≫ (h _ hW').some.symm)⟩

/-- **The second page** of the spectral sequence of every such filtration is the triply graded
homology of the braid. -/
theorem nonempty_page_equiv_of_isFiltration (j a l : ℤ) :
    Nonempty ((weightFunctor (Nat.card k) (j - a)).obj (((filtrationSpectralSequence W hW.2.1
      (Adic.hypercohomology _ F E 0)).1.page 2).X (-l, j)) ≃ₗ[AlgebraicClosure ℚ_[ℓ]]
        Soergel.tripleHomology (Soergel.rouquierEK (AlgebraicClosure ℚ_[ℓ]) n w) (-a)
          (j + a - Multiplicative.toAdd
            (Braid.BraidGroup.exponentSum n (Braid.BraidGroup.mk n (FreeGroup.mk w)))) (-l)) := by
  obtain ⟨W₀, h, hp⟩ := exists_forall_isFiltration e hK
  obtain ⟨e₁⟩ := nonempty_page_iso (toWeilRational _ F E) W
    (nonempty_hypercohomology_iso _ _ _ 0).some 2 (-l, j)
  obtain ⟨e₂⟩ := nonempty_spectralSequence_iso (Weil.hypercohomology _ _ _ 0) (h W hW)
  obtain ⟨e₃⟩ := hp j a l
  exact ⟨((weightFunctor (Nat.card k) (j - a)).mapIso (e₁ ≪≫ (SpectralSequence.pageFunctor _ _ _ 2 ⋙
    HomologicalComplex.eval _ _ (-l, j)).mapIso e₂)).toLinearEquiv.trans e₃⟩

end FurtherNotions.WebsterWilliamson
