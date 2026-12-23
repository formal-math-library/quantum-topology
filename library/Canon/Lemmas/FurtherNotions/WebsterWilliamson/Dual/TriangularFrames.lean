import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Images.ClosedClassMaps
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.AcyclicImages
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.UnitFrames

/-!
# Direct images from triangular frames

Let the matrices that relate two decompositions of the strands of a web into lines be triangular.
Then they are a bundle of affine spaces and tori over the first decomposition, and the tori are
those of the second one. So the constant sheaf on the triangular matrices has the constant sheaf as
its direct image, also over the zeros of some entries of the matrices of the vertices.

## Main results

* `FurtherNotions.WebsterWilliamson.nonempty_closedPart_directImage_iso`: a criterion by a third
  quotient stack.
* `FurtherNotions.WebsterWilliamson.bijective_unitLines`: the cohomology of triangular frames with the
  diagonal entries one.
* `FurtherNotions.WebsterWilliamson.nonempty_directImage_lower_iso`: the direct image.
-/

open CategoryTheory DerivedCategory Abelian WebsterWilliamson QuotientStack Web
open StatementNotions.EtaleCohomology _root_.StatementNotions.WebsterWilliamson

universe w w'

noncomputable section

namespace StatementNotions.EtaleCohomology

/-- An algebra over an algebraically closed field has the same cohomology of roots of unity as the
closed subscheme of an affine space over it where some coordinates vanish, also inside an open
subscheme that contains it. -/
theorem UnitsResolution.isTorsionEquiv_quotientMap_away {k A ι : Type} [CommRing k] [CommRing A]
    [Algebra k A] {s : Set ι} {I : Ideal A} {I' : Ideal (MvPolynomial ι A)}
    (hI : I' = I.map MvPolynomial.C ⊔ Ideal.span (MvPolynomial.X '' s))
    (J : UnitsResolution.{0, 0} k) {F : Type} [Field F] [IsAlgClosed F] [Algebra k F] [Algebra F A]
    [IsScalarTower k F A] {N : ℕ} (hN : (N : F) ≠ 0) [Finite ι] {d : MvPolynomial ι A}
    (hd : IsUnit (Ideal.Quotient.mk I' d)) {I'' : Ideal (Localization.Away d)}
    (hI' : I'.map (algebraMap _ _) = I'')
    (h : I ≤ I''.comap (IsScalarTower.toAlgHom k A (Localization.Away d))) :
    J.IsTorsionEquiv N
      (Ideal.quotientMapₐ I'' (IsScalarTower.toAlgHom k A (Localization.Away d)) h) := by
  have h₁ : I ≤ I'.comap (IsScalarTower.toAlgHom k A (MvPolynomial ι A)) := fun a ha ↦
    hI ▸ Ideal.mem_sup_left (Ideal.mem_map_of_mem MvPolynomial.C ha)
  have h₂ : I' ≤ I''.comap (IsScalarTower.toAlgHom k (MvPolynomial ι A) (Localization.Away d)) :=
    Ideal.map_le_iff_le_comap.1 hI'.le
  let e := AlgEquiv.ofBijective (Ideal.quotientMapₐ _ _ h₂) (bijective_quotientMap_away hd hI' h₂)
  have he : Ideal.quotientMapₐ I'' (IsScalarTower.toAlgHom k A (Localization.Away d)) h =
      (e : _ →ₐ[k] _).comp (Ideal.quotientMapₐ I' (IsScalarTower.toAlgHom k A _) h₁) :=
    Ideal.Quotient.algHom_ext _ <| AlgHom.ext fun a ↦ congrArg (Ideal.Quotient.mk I'')
      (IsScalarTower.algebraMap_apply A (MvPolynomial ι A) (Localization.Away d) a)
  exact (congrArg (J.IsTorsionEquiv N) he).mpr ((FlasqueComplex.isTorsionEquiv_algEquiv e).comp
    (J.isTorsionEquiv_quotientMap hI hN h₁))

end StatementNotions.EtaleCohomology

namespace FurtherNotions.WebsterWilliamson

open Charts

section Images

variable {k : Type} [Field k] [Fintype k] {S T V : QuotientStack k} {F : Type} [Field F]
  [Algebra k F] [Algebra.IsAlgebraic k F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  [HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))]
  [HasExt.{w} (Sheaf (etaleTopology T F) (ModuleCat.{0} ℤ_[ℓ]))]
  [HasExt.{w} (Sheaf (etaleTopology V F) (ModuleCat.{0} ℤ_[ℓ]))]
  {φ : Map S T} (hφ : φ.IsSmooth) {θ : Map V S} {hθ : θ.IsSmooth} {π : Map V T} {hπ : π.IsSmooth}
  (e : φ.comp θ = π) {U : OpenPart S} {U' : OpenPart T} {U'' : OpenPart V}
  {h : θ.RespectsClosed U'' U} {h' : π.RespectsClosed U'' U'} {b : ℤ}
  (hθ' : ∀ (X : Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])) (n : ℕ), Function.Bijective
    fun x : Ext X (closedTwist F ℓ U b) n ↦ (x.mapExactFunctor (inverseImage hθ ℤ_[ℓ])).comp
      (Ext.mk₀ (closedMap F ℓ hθ b h)) (add_zero n))
  (hπ' : ∀ (X : Sheaf (etaleTopology T F) (ModuleCat.{0} ℤ_[ℓ])) (n : ℕ), Function.Bijective
    fun x : Ext X (closedTwist F ℓ U' b) n ↦ (x.mapExactFunctor (inverseImage hπ ℤ_[ℓ])).comp
      (Ext.mk₀ (closedMap F ℓ hπ b h')) (add_zero n))

include hφ e hθ' hπ' in
/-- The constant sheaf on a closed part of the target is the direct image of that on a closed part
of the source, if both have the same cohomology as a closed part of a third quotient stack. -/
theorem nonempty_closedPart_directImage_iso :
    Nonempty ((closedPart F ℤ_[ℓ] U' false).obj (constantTwist F ℓ T b) ≅
      (inverseImage hφ ℤ_[ℓ]).rightAdjoint.rightDerivedFunctorPlus.obj
        ((closedPart F ℤ_[ℓ] U false).obj (constantTwist F ℓ S b))) := by
  let p := Adjunction.ofIsLeftAdjoint (inverseImage (F := F) hφ ℤ_[ℓ])
  let j := Adjunction.ofIsLeftAdjoint (inverseImage (F := F) hθ ℤ_[ℓ])
  let q := Adjunction.ofIsLeftAdjoint (inverseImage (F := F) hπ ℤ_[ℓ])
  obtain ⟨e₁⟩ := nonempty_shift_iso_rightDerived q hπ' (2 * b)
  obtain ⟨e₂⟩ := nonempty_shift_iso_rightDerived j hθ' (2 * b)
  let e₃ := q.derivedPlus.rightAdjointUniq ((p.derivedPlus.comp j.derivedPlus).ofNatIsoLeft
    (derivedPlusCompIso (compositeIso F ℓ hφ hθ hπ e)))
  exact ⟨(closedPartTwistIso F ℓ _ b).symm ≪≫ e₁ ≪≫ e₃.app _ ≪≫
    (Functor.mapIso _ (e₂.symm ≪≫ closedPartTwistIso F ℓ _ b))⟩

end Images

variable {N : ℕ} {W : Web N} {k : Type} [Field k] {ρ : W.Edge → Fin N → ℕ}
  (E : W.Vertex → Set (Fin N × Fin N))

section Equations

variable {A : Type} [CommRing A] [Algebra k A]

theorem entryIdeal_flags (y : (W.flags.stack k).Points A) :
    entryIdeal (W := W.flags) E y = entryIdeal E ((W.fromFlags.map k).onPoints y) :=
  rfl

theorem lowerIdeal_le (z : (W.framed.flags.stack k).Points A) : lowerIdeal ρ z ≤
    entryIdeal (W := W.framed.flags) (Sum.elim E (W.lowerEntries ρ)) z := by
  rw [entryIdeal_framed]
  exact le_sup_right

end Equations

variable [Fintype W.Edge]

theorem isSmooth_unitLines : (W.unitLines k).IsSmooth :=
  (W.isSmooth_firstLines k).comp (W.frameDiagonal k).openPart.isSmooth_inclusion

variable (W ρ k) in
/-- The open part of the frames with invertible diagonal entries where some entries have no common
zero. -/
abbrev unitOpen : OpenPart (W.unitFrames k) :=
  openPreimage (W.frameDiagonal k).openPart.inclusion
    (entryOpen (W := W.framed) (Sum.elim E (W.lowerEntries ρ)) k)

theorem entryIdeal_unitLines_le {A : Type} [CommRing A] [Algebra k A]
    (x : (W.unitFrames k).Points A) : entryIdeal (W := W.flags) E ((W.unitLines k).onPoints x) ≤
      entryIdeal (W := W.framed.flags) (Sum.elim E (W.lowerEntries ρ)) x.1 := by
  rw [entryIdeal_flags, entryIdeal_framed]
  exact le_sup_left

theorem respectsClosed_unitLines :
    (W.unitLines k).RespectsClosed (unitOpen W k ρ E) (entryOpen E k) :=
  fun _ _ _ x hx ↦ top_le_iff.1 ((show _ = ⊤ from hx).ge.trans (entryIdeal_unitLines_le E x))

variable [Fintype k] (F : Type) [Field F] [Algebra k F] [Algebra.IsAlgebraic k F] [IsAlgClosed F]
  (hρ : ∀ x p q, W.edge x p = W.edge x q → ρ x p = ρ x q → p = q)
  {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)] (b : ℤ)

include hρ

/-- The zeros of some entries for the first decomposition have the same cohomology as those of the
same entries and of the lower entries of the matrices with invertible diagonal entries. -/
theorem bijective_unitLines
    [HasExt.{w} (Sheaf (etaleTopology (W.unitFrames k) F) (ModuleCat.{0} ℤ_[ℓ]))]
    [HasExt.{w'} (Sheaf (etaleTopology (W.flags.stack k) F) (ModuleCat.{0} ℤ_[ℓ]))]
    (X : Sheaf (etaleTopology (W.flags.stack k) F) (ModuleCat.{0} ℤ_[ℓ])) (n : ℕ) :
    Function.Bijective fun x : Ext X (closedTwist F ℓ (entryOpen E k) b) n ↦
      (x.mapExactFunctor (inverseImage isSmooth_unitLines ℤ_[ℓ])).comp
        (Ext.mk₀ (closedMap F ℓ _ b (respectsClosed_unitLines (ρ := ρ) E))) (add_zero n) := by
  obtain ⟨J⟩ := exists_unitsResolution k
  let e := entryEquations (isBlockUnion_flags E) k
  let e' := (entryEquations (isBlockUnion_flags (W := W.framed) (Sum.elim E (W.lowerEntries ρ)))
    k).comap (W.frameDiagonal k).openPart.inclusion
  refine Equations.bijective_mapExactFunctor_comp_of_isUniversal isSmooth_unitLines b (E := e)
    (E' := e') (isOpenQuotient_toClosedPart _ _) (isOpenQuotient_toClosedPart _ _)
      (map_toClosedTwist _ (respectsClosed_unitLines (ρ := ρ) E))
        (B := fun q : Chart (W.flags.stack k) F ↦ Localization.Away (W.unitDet q.ring))
          (fun q ↦ isUniversal_universalFrame q.point) (entryIdeal_unitLines_le E) (J := J)
            (fun q h ↦ ?_) X n
  refine J.isTorsionEquiv_quotientMap_away rfl (F := F) ?_ (isUnit_mk_unitDet hρ fun p hp ↦ ?_)
    (entryIdeal_universalFrame E ρ q.point) h
  · rw [Nat.cast_pow, ← map_natCast (algebraMap k F)]
    exact pow_ne_zero _ ((map_ne_zero _).2 (NeZero.ne _))
  · exact Ideal.mem_sup_right (Ideal.subset_span ⟨p, hp, rfl⟩)

omit hρ [Fintype W.Edge] in
/-- The zeros of some entries where a function is invertible. -/
theorem bijective_entries_of_isUnit {f : SemiInvariant (W.flags.stack k)}
    (hf : ∀ (A : Type) [CommRing A] [Algebra k A] (x : (W.flags.stack k).Points A),
      IsUnit (Ideal.Quotient.mk (entryIdeal (W := W.flags) E x) (f.value x)))
    [HasExt.{w} (Sheaf (etaleTopology (Weil.openSubstack f.openPart) F) (ModuleCat.{0} ℤ_[ℓ]))]
    [HasExt.{w'} (Sheaf (etaleTopology (W.flags.stack k) F) (ModuleCat.{0} ℤ_[ℓ]))]
    (X : Sheaf (etaleTopology (W.flags.stack k) F) (ModuleCat.{0} ℤ_[ℓ])) (n : ℕ) :
    Function.Bijective fun x : Ext X (closedTwist F ℓ (entryOpen E k) b) n ↦
      (x.mapExactFunctor (inverseImage f.openPart.isSmooth_inclusion ℤ_[ℓ])).comp
        (Ext.mk₀ (closedMap F ℓ _ b (respectsClosed_openPreimage _ _))) (add_zero n) :=
  Equations.bijective_mapExactFunctor_comp_of_isUnit (E := entryEquations (isBlockUnion_flags E) k)
    hf b (isOpenQuotient_toClosedPart _ _) (isOpenQuotient_toClosedPart _ _)
      (map_toClosedTwist _ _) X n

omit [Fintype W.Edge] in
variable (W) in
/-- **The constant sheaf on triangular frames** over the zeros of some entries has the constant
sheaf on these zeros as its direct image. -/
theorem nonempty_directImage_lower_iso [Finite W.Edge] :
    Nonempty ((closedPart F ℤ_[ℓ] (entryOpen E k) false).obj
        (constantTwist F ℓ (W.flags.stack k) b) ≅
      (inverseImage (W.isSmooth_firstLines k) ℤ_[ℓ]).rightAdjoint.rightDerivedFunctorPlus.obj
        ((closedPart F ℤ_[ℓ] (entryOpen (W := W.framed) (Sum.elim E (W.lowerEntries ρ)) k)
          false).obj (constantTwist F ℓ (W.framed.flags.stack k) b))) := by
  let _ := Fintype.ofFinite W.Edge
  let _ := HasExt.standard (Sheaf (etaleTopology (W.unitFrames k) F) (ModuleCat.{0} ℤ_[ℓ]))
  let _ := HasExt.standard (Sheaf (etaleTopology (W.framed.flags.stack k) F) (ModuleCat.{0} ℤ_[ℓ]))
  let _ := HasExt.standard (Sheaf (etaleTopology (W.flags.stack k) F) (ModuleCat.{0} ℤ_[ℓ]))
  exact nonempty_closedPart_directImage_iso _ rfl (bijective_entries_of_isUnit (W := W.framed) _ F b
    fun _ _ _ z ↦ isUnit_mk_frameDiagonal hρ z (lowerIdeal_le E z)) (bijective_unitLines E F hρ b)

end FurtherNotions.WebsterWilliamson
