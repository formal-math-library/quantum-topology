import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.DegreeMaps
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.FiniteDimension
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.PerverseDegrees
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.Subvarieties

/-!
# The degrees of the sections with support of a perverse complex

The sections of a perverse complex with support in a closed subvariety of dimension `d` lie in
degrees at least `-d`, up to torsion. If the subvariety is irreducible, this holds by definition on
a nonempty open part. Here it is proved on the whole of the subvariety.

## Main results

* `FurtherNotions.WebsterWilliamson.isTorsion_homology_support`: the degrees.
* `FurtherNotions.WebsterWilliamson.isTorsion_closedSupport`: the same for `ℓ`-adic systems.
-/

open AlgebraicGeometry CategoryTheory DerivedCategory Limits Pretriangulated TopologicalSpace
open Triangulated WebsterWilliamson QuotientStack
open StatementNotions.WebsterWilliamson

noncomputable section

namespace FurtherNotions.WebsterWilliamson

/-- The open substacks of the quotient of a variety satisfy the ascending chain condition. -/
theorem wellFounded_openPart_of_isAlgebraic {k : Type} [Field k] (S : QuotientStack k)
    [S.IsAlgebraic] : WellFounded fun U V : OpenPart S ↦ V.1 < U.1 := by
  obtain ⟨X, hX, hX', -, ⟨e⟩⟩ := IsAlgebraic.exists_space (S := S)
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have : CompactSpace X.left := (quasiCompact_iff_compactSpace X.hom).1 hX'
  have : IsNoetherian X.left := { }
  refine Subrelation.wf (fun {U V} h ↦ ?_) (InvImage.wf
    (fun U : OpenPart S ↦ (⟨Adic.complement U e, isClosed_complement e⟩ : Closeds X.left))
      wellFounded_lt)
  exact lt_of_le_not_ge ((openPart_le_iff e).1 h.le) fun h' ↦ h.not_ge ((openPart_le_iff e).2 h')

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime] {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])}
  [FiniteDimensional ℚ_[ℓ] E]

/-- A map from a complex `X` in degrees at most `e` to the sections of `Y` with support outside `U`
vanishes on `V`, if these sections lie in larger degrees there. -/
theorem largeOpen_map_eq_zero_of_isLE {U U' V : OpenPart S} {e e' : ℤ} {X Y : LargeComplex S F E}
    {L M : Plus (WeilSystem S F (IntegerRing E))}
    (r : Retract X ((ScalarExtension.of _ _ _ ⋙ Idempotents.toKaroubi _).obj L))
    (s : Retract Y ((ScalarExtension.of _ _ _ ⋙ Idempotents.toKaroubi _).obj M)) (hU : U.1 ≤ U'.1)
    (hV : V.1 ⊓ U'.1 ≤ U.1) (hL : L.IsLE e) (hM : HasDegree ℓ U' V e' M) (he : e < e')
    (g : X ⟶ (largeSupport E U).obj Y) : (largeOpen E V).map g = 0 := by
  obtain ⟨s'⟩ := nonempty_retract_of_iso (largeSupportIso F E U) s
  have hL' := isLE_extendedPart V hL
  refine large_map_eq_zero_of_comp (G' := largeOpen E V) (H' := largeHomology E e)
    (fun f hf ↦ exists_smul_eq_zero_of_homology E hL'
      (fun j hj ↦ .of_isZero (Plus.isZero_homology_of_isLE _ e j hj))
        (fun j hj ↦ hM.isTorsion_homology hU hV (hj.trans he)) hf) r s' rfl rfl ?_
  exact IsZero.eq_of_tgt (isZero_of_retract_comp_comp s (largeSupportIso F E U)
    (largeOpenIso F E V) (largeHomologyIso S F E e)
      (ScalarExtension.isZero_iff.2 (hM.isTorsion_homology hU hV he))) _ _

section

variable (hS : WellFounded fun U V : OpenPart S ↦ V.1 < U.1)
  (hd : ∀ U : OpenPart S, Adic.IsIrreducibleComplement U → ∃ m, Adic.IsComplementDim U m)
  {M : Plus (WeilSystem S F (IntegerRing E))} (hM : HasPerverseDegrees ℓ M) {U : OpenPart S}
  {d : ℕ} (hU : Adic.IsComplementDim U d) {j : ℤ} (hj : j < -(d : ℤ))

include hS hd hM hU hj

/-- A map to a perverse complex is torsion, if its source lies in degrees less than `-d` and lives
on a closed substack of dimension `d`. -/
theorem exists_smul_eq_zero_of_hasPerverseDegrees {K : Plus (WeilSystem S F (IntegerRing E))}
    (hK : K.IsLE j) (hK₀ : IsZero ((Weil.restriction F U (IntegerRing E)).mapDerivedPlus.obj K))
    (f : K ⟶ M) : ∃ n : ℕ, ℓ ^ n • f = 0 := by
  let T : Plus (WeilSystem S F (IntegerRing E)) ⥤ LargeComplex S F E :=
    ScalarExtension.of _ _ _ ⋙ Idempotents.toKaroubi _
  have key : T.map f = 0 := by
    refine eq_zero_of_forall_largeSupport hS (fun V hV g ↦ ?_) _
    obtain ⟨V₀, hV₀⟩ := exists_openPart_eq_top S
    obtain ⟨U', V', hU', h₁, -, h₃, h₄⟩ := exists_isIrreducibleComplement hS (U := V) (V := V₀)
      fun h ↦ hV (top_le_iff.1 (hV₀ ▸ h))
    by_cases hle : U.1 ≤ U'.1
    · obtain ⟨m, hm⟩ := hd U' hU'
      have hmd := hm.le hU hle
      obtain ⟨W, hW, hWM⟩ := hM.exists_hasDegree hU' hm
      obtain ⟨W', hW₁, hW₂, hW₃⟩ := exists_le_of_isIrreducibleComplement hU' h₃ hW
      exact ⟨W', fun h ↦ hW₃ (h.trans h₁), largeOpen_map_eq_zero_of_isLE (Retract.refl (T.obj K))
        (Retract.refl (T.obj M)) h₁ ((inf_le_inf_right _ hW₁).trans h₄) hK (hWM.mono hW₂)
          (by lia) g⟩
    · have h₀ : IsZero ((largeOpen E U).obj (T.obj K)) := isZero_of_retract_comp₁
        (Retract.refl (T.obj K)) (ScalarExtension.ofKaroubiIso _ _) (isZero_extendedPart hK₀)
      exact ⟨U, fun h ↦ hle (h.trans h₁), h₀.eq_of_src _ _⟩
  exact (ScalarExtension.of_map_eq_zero_iff_exists_pow (E := E)).1
    congr(Idempotents.Karoubi.Hom.f $key)

/-- The sections of a perverse complex with support in a closed substack of dimension `d` lie in
degrees at least `-d`, up to torsion. -/
theorem isTorsion_homology_support : IsTorsion ℓ ((Plus.homologyFunctor _ j).obj
    ((supportPart F (IntegerRing E) U).rightDerivedFunctorPlus.obj M)) := by
  let adj := Adjunction.ofIsRightAdjoint (Weil.restriction F U (IntegerRing E))
  let adj' := Adjunction.ofIsLeftAdjoint (Weil.restriction F U (IntegerRing E))
  let A := (supportPart F (IntegerRing E) U).rightDerivedFunctorPlus
  let _ : A.CommShift ℤ := (supportPart F (IntegerRing E) U).rightDerivedPlusCommShift
  have : A.IsTriangulated := Functor.isTriangulated_rightDerivedFunctorPlus _
  let N := A.obj M
  let t : TStructure (Plus (WeilSystem S F (IntegerRing E))) := Plus.TStructure.t
  let K := (t.truncLE j).obj N
  let i : K ⟶ N := (t.truncLEι j).app N
  have hK : K.IsLE j := inferInstanceAs (t.IsLE _ _)
  have hN : ((t.truncGT j).obj N).IsGE (j + 1) := inferInstanceAs (t.IsGE _ _)
  have hT := t.triangleLEGT_distinguished j N
  have hmap {a : ℤ} (ha : a ≤ j) : Mono ((Plus.homologyFunctor _ a).map i) :=
    (HomologySequence.mono_homologyMap_mor₁_iff _ (Plus.ι.map_distinguished _ hT) (a - 1) a).2
      ((Plus.isZero_homology_of_isGE ((t.truncGT j).obj N) (j + 1) (a - 1) (by lia)).eq_of_src _ _)
  have hK₀ : IsZero ((Weil.restriction F U (IntegerRing E)).mapDerivedPlus.obj K) := by
    let G := Weil.restriction F U (IntegerRing E)
    rw [_root_.WebsterWilliamson.isZero_iff_homology]
    intro a
    refine IsZero.of_iso ?_ ((G.mapDerivedPlusHomologyIso a).app K)
    obtain ha | ha := le_or_gt a j
    · have := hmap ha
      exact .of_mono (G.map ((Plus.homologyFunctor _ a).map i))
        (((_root_.WebsterWilliamson.isZero_iff_homology _).1
          (isZero_restriction_support_self U M) a).of_iso
            ((G.mapDerivedPlusHomologyIso a).symm.app N))
    · exact G.map_isZero (Plus.isZero_homology_of_isLE K j a ha)
  have h := isLocalisation_directImage adj adj'
  let τ : A ⟶ 𝟭 _ := derivedMap (kernel.ι adj'.unit) ≫ (rightDerivedIdIso _).hom
  have hτ : IsIso (τ.app K) := by
    obtain ⟨δ, hδ⟩ := h.1 K
    obtain ⟨-, ⟨e⟩, -⟩ := nonempty_openExtension_comp_iso adj adj'
    exact (Triangle.isZero₃_iff_isIso₁ _ hδ).1 ((Functor.map_isZero _
      (isZero_extendedPart hK₀)).of_iso (e.symm.app K))
  obtain ⟨n, hn⟩ := exists_smul_eq_zero_of_hasPerverseDegrees hS hd hM hU hj hK hK₀ (i ≫ τ.app M)
  have hi : ℓ ^ n • i = 0 := by
    have := h.isIso_map_left M
    have h₁ : A.map (ℓ ^ n • i) = 0 := by
      rw [← cancel_mono (A.map (τ.app M)), zero_comp, ← A.map_comp, Preadditive.nsmul_comp, hn,
        A.map_zero]
    rw [← cancel_epi (τ.app K), comp_zero]
    exact (τ.naturality (ℓ ^ n • i)).symm.trans ((congrArg (· ≫ τ.app N) h₁).trans zero_comp)
  have : Epi ((Plus.homologyFunctor _ j).map i) :=
    (HomologySequence.epi_homologyMap_mor₁_iff _ (Plus.ι.map_distinguished _ hT) j).2
      ((Plus.isZero_homology_of_isGE ((t.truncGT j).obj N) (j + 1) j (by lia)).eq_of_tgt _ _)
  refine ⟨n, ?_⟩
  rw [← cancel_epi ((Plus.homologyFunctor _ j).map i), comp_zero, Preadditive.comp_nsmul,
    Category.comp_id, ← Functor.map_nsmul, hi, Functor.map_zero]

end

/-- **The sections of a perverse complex with support in a closed subvariety** of dimension `d` lie
in degrees at least `-d`, up to torsion. -/
theorem isTorsion_closedSupport [S.IsAlgebraic]
    [∀ (A : Type) [CommRing A] [Algebra k A], Subsingleton (S.Group A)]
    {L : Plus (Adic.ModuleSystem S F E)}
    (hL : HasPerverseDegrees ℓ ((adicι S F E).mapDerivedPlus.obj L)) {U V : OpenPart S} {d : ℕ}
    (hU : Adic.IsComplementDim U d) {j : ℤ} (hj : j < -(d : ℤ)) :
    IsTorsion ℓ ((Adic.closedSupport F E U ⋙ Plus.homologyFunctor _ j ⋙ Adic.closedImage F E U ⋙
      Adic.restriction F E V).obj L) := by
  let R := IntegerRing E
  refine (isTorsion_adicι_iff (nonempty_homology_closedSupport_iso F E U V j)).2
    (((isTorsion_homology_support (wellFounded_openPart_of_isAlgebraic S)
      (fun U hU ↦ exists_isComplementDim_of_ne_top hU.1) hL hU hj).map
        (Weil.restriction F V R)).of_iso ((Weil.restriction F V R).mapIso ?_))
  exact (((Weil.closedImage F R U).mapDerivedPlusHomologyIso j).app _).symm ≪≫
    (Plus.homologyFunctor _ j).mapIso ((nonempty_rightAdjoint_rightDerived_iso
      (.ofIsLeftAdjoint (Weil.restriction F U R))).some.app _)

end FurtherNotions.WebsterWilliamson
