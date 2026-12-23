import Canon.Bridge.Proofs.DerivedGeometry.IndProper.QCohExact
import Canon.Lemmas.CategoryTheory.Triangulated.IsoDetection
import Canon.Lemmas.InfinityCat.Stable.ShiftObjects
import Canon.Lemmas.IntegralTransform.CofreeGenerators
import Canon.Lemmas.IntegralTransform.GeneratorUnits
import Canon.Lemmas.LanglandsStatement.RankOne.Proofs.DetectingFamily

/-!
# One component of the Fourier transform in rank one

On one component both sides are comonadic over a category `C` equivalent to the sheaves on a
prestack `U`, such as that of rigidified lines with connection, affine over a prestack `X` with an
ample line bundle.  The generators are the shifts of the pullbacks of inverse powers of the ample
bundle, and the skyscrapers tell their automorphisms.  So the component is an equivalence as soon
as both comonads are split by shifts and their map is invertible at the shifts of the skyscrapers.

## Main results

* `LanglandsStatement.RankOne.exists_generators`: the generators and the two properties asked of
  them.
* `LanglandsStatement.RankOne.isEquivalence_of_component`: the component is an equivalence.
-/

universe w v u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated SSet Simplicial
  MonoidalCategory Opposite DerivedGeometry DerivedGeometry.Prestack
  DerivedGeometry.PerfectStacks InfinityCat InfinityCat.Operators InfinityFoundations
open SSet.Truncated.HomotopyCategory (mk)

noncomputable section

namespace LanglandsStatement.RankOne

attribute [local instance] DivisionRing.toRatAlgebra InfinityCat.TwoCells.homCategoryQCat

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {U X : Prestack k} {π : U ⟶ X}
  (hU : IsSymmetricMonoidal (qcohProj U)) (hdiag : HasAffineDiagonal X.proj)
  (hcov : HasFiniteAffineOpenCover (animatedAlgebras.piZero k) X.proj)
  {L : (QCoh X : SSet.{u + 1}) _⦋0⦌} (hL : IsAmpleOnClassicalPoints X L)
  {G : hoFunctor.obj (QCoh U : SSet.{u + 1}) ⥤ hoFunctor.obj (QCoh X : SSet.{u + 1})}
  (adjπ : (hoFunctor.map (underlyingPullback π)).toFunctor ⊣ G)
  (hG : ∀ Z, IsZero (G.obj Z) → IsZero Z)
  {κ : Type w} {y : κ → (dgPoints U : SSet.{u + 1}) _⦋0⦌}
  (hy : ∀ i, IsAffineOpenPoint U (y i).1.1)
  (hyU : ∀ x, IsField (pointRing (animatedAlgebras.piZero k) U.proj x) →
    ∃ i, Nonempty (Edge (y i).1.1 x))
  (hft : ∀ i, Algebra.FiniteType k (schemeRing (y i)))
  (hsky : ∀ σ : Prestack.point k ⟶ U, ∃ s, IsSkyscraper σ s)

include hU hdiag hcov hL adjπ hG hy hyU hft hsky

/-- **The generators**: shifts of the inverse powers of the ample bundle detect isomorphisms, and
their automorphisms are seen by maps to the shifts of skyscrapers. -/
theorem exists_generators {C : Type v} [Category.{v} C] [HasZeroObject C] [Preadditive C]
    [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
    (T : hoFunctor.obj (QCoh U : SSet.{u + 1}) ⥤ C) [T.IsEquivalence]
    (hT : ∀ (n : ℤ) (x z : (QCoh U : SSet.{u + 1}) _⦋0⦌), IsShift (QCoh U : SSet.{u + 1}) n x z →
      Nonempty ((T.obj (hoObj x))⟦n⟧ ≅ T.obj (hoObj z)))
    {M M' : C ⥤ C} [M.Full] [M.Faithful] [M.PreservesZeroMorphisms] [M'.Faithful]
    [M'.PreservesZeroMorphisms] (hM : ∀ x, Nonempty (M.obj x ≅ x⟦(-1 : ℤ)⟧))
    (hM' : ∀ x, Nonempty (M'.obj x ≅ x⟦(-1 : ℤ)⟧)) {ι : Type*} (Y : ι → C)
    (hY : ∀ σ s, IsSkyscraper σ s → ∀ m : ℤ, ∃ i, Nonempty (Y i ≅ (T.obj (hoObj s))⟦m⟧)) :
    ∃ s : ℕ × ℤ → C,
      (∀ ⦃A B : C⦄ (m : A ⟶ B),
        (∀ j, Function.Bijective fun a : M.obj (s j) ⟶ A => a ≫ m) → IsIso m) ∧
      ∀ j (a : M.obj (s j) ⟶ M'.obj (s j)),
        (∀ i (φ : s j ⟶ Y i), M.map φ ≠ 0 → a ≫ M'.map φ ≠ 0) → IsIso a := by
  obtain ⟨x, hinv, hunit, hdet⟩ :=
    exists_detecting_invertible_of_adjunction π hU hdiag hcov hL adjπ hG
  let : Preadditive (hoFunctor.obj (QCoh U : SSet.{u + 1})) :=
    hoPreadditive (isStableCategory_qcoh U)
  have : Quasicategory (QCoh U : SSet.{u + 1}) := (isStableCategory_qcoh U).quasicategory
  have : Quasicategory (QCoh X : SSet.{u + 1}) := (isStableCategory_qcoh X).quasicategory
  let A := fun n => T.obj (hoObj ((underlyingPullback π).app _ (x n)))
  have add : ∀ (Z : C) (a b c : ℤ), a + b = c → Nonempty (Z⟦a⟧⟦b⟧ ≅ Z⟦c⟧) := fun Z a b c h =>
    ⟨((shiftFunctorAdd' C a b c h).app Z).symm⟩
  refine ⟨fun j => (A j.1)⟦j.2⟧, fun P Q m hm =>
    Triangulated.isIso_of_bijective_of_detects (fun j : ℕ × ℤ => (A j.1)⟦j.2⟧⟦(-1 : ℤ)⟧)
      (fun j p => ?_) (fun Z hZ => ?_) m (fun j => ?_), fun j a ha => ?_⟩
  · obtain ⟨e₁⟩ := add (A j.1) (j.2 + p) (-1) (j.2 - 1 + p) (by ring)
    obtain ⟨e₂⟩ := add (A j.1) (j.2 - 1) p (j.2 - 1 + p) rfl
    obtain ⟨e₃⟩ := add (A j.1) j.2 (-1) (j.2 - 1) rfl
    exact ⟨(j.1, j.2 + p), ⟨e₁ ≪≫ e₂.symm ≪≫ (shiftFunctor C p).mapIso e₃.symm⟩⟩
  · let Z₀ := T.objPreimage Z
    refine (T.map_isZero (hdet Z₀ fun n m z hz => ⟨fun a b => T.map_injective ?_⟩)).of_iso
      (T.objObjPreimageIso Z).symm
    obtain ⟨e⟩ := hT m _ _ (IsShift.map (fun _ _ h => isSuspension_map
      (fun d v hd => (preservesSmallColimits_iff _).1
        (preservesSmallColimits_underlyingPullback_field π) (Λ[2, 0] : SSet.{u + 1})
        (small_horn_two 0) d v hd)
      (fun v hv => isZeroVertex_app_of_preservesSmallColimits
        (preservesSmallColimits_underlyingPullback_field π) (isStableCategory_qcoh U).exists_zero
        hv) h) hz)
    obtain ⟨e'⟩ := add (A n) (m + 1) (-1) m (by ring)
    refine (cancel_epi (e' ≪≫ e).hom).1 ((cancel_mono (T.objObjPreimageIso Z).hom).1 ?_)
    exact (hZ (n, m + 1) _).trans (hZ (n, m + 1) _).symm
  · obtain ⟨e⟩ := hM ((A j.1)⟦j.2⟧)
    refine ⟨fun a b h => (cancel_epi e.hom).1 ((hm j).1 ?_), fun c => ?_⟩
    · simp only [Category.assoc, show a ≫ m = b ≫ m from h]
    · obtain ⟨a, ha⟩ := (hm j).2 (e.hom ≫ c)
      exact ⟨e.inv ≫ a, (Category.assoc _ _ _).trans ((congrArg (e.inv ≫ ·) ha).trans
        (e.inv_hom_id_assoc c))⟩
  · obtain ⟨N, ⟨eN⟩⟩ := hinv j.1
    refine CategoryTheory.isIso_of_forall_comp_map_ne_zero ((hM' _).some ≪≫ (hM _).some.symm)
      (fun i => ⟨(hM' (Y i)).some ≪≫ (hM (Y i)).some.symm⟩) (fun u hu => ?_) a ha
    obtain ⟨w, rfl⟩ := (shiftFunctor C j.2).map_surjective u
    obtain ⟨v, rfl⟩ := T.map_surjective w
    have : IsIso v := isIso_of_forall_skyscraper hU hy hyU hft eN (hunit j.1) hsky v
      fun σ s hs φ hφ => by
        obtain ⟨i, ⟨e⟩⟩ := hY σ s hs j.2
        obtain ⟨ψ, hψ⟩ := hu i ((shiftFunctor C j.2).map (T.map φ) ≫ e.inv) (fun h => hφ (by
          exact T.map_injective ((shiftFunctor C j.2).map_injective
            ((cancel_mono e.inv).1 (h.trans (by rw [T.map_zero, Functor.map_zero, zero_comp]))))))
        obtain ⟨ψ₁, hψ₁⟩ := (shiftFunctor C j.2).map_surjective (ψ ≫ e.hom)
        obtain ⟨ψ₂, rfl⟩ := T.map_surjective ψ₁
        refine ⟨ψ₂, fun h => hψ ?_⟩
        rw [← cancel_mono e.hom, zero_comp, Category.assoc, ← hψ₁, ← Functor.map_comp,
          ← T.map_comp, h, T.map_zero, Functor.map_zero]
    infer_instance

/-- **One component is an equivalence**: for two adjunctions over `C` with comonads split by
functors with the values of the shifts, compatible along the left adjoint `l`, the map of comonads
being invertible at a set of objects whose values include the shifts of the skyscrapers. -/
theorem isEquivalence_of_component {C D E : SSet.QCat.{u + 1}} {l : D ⟶ E} {r : E ⟶ D}
    {f : D ⟶ C} {g : C ⟶ D} {f' : E ⟶ C} {g' : C ⟶ E} {h : C ⟶ D}
    (adj : Bicategory.Adjunction l r) (adj₀ : Bicategory.Adjunction h f)
    (adj₁ : Bicategory.Adjunction f g) (adj₂ : Bicategory.Adjunction f' g')
    (β : l ≫ f' ⟶ f ≫ 𝟙 C) [IsIso β]
    (hf : IsConservative f.hom) (hf' : IsConservative f'.hom)
    (hlim : ∀ z : E.obj _⦋0⦌, ∃ (K : SSet.{u + 1}) (c : K ⊗ Δ[1] ⟶ E.obj.op),
      IsColimitCocone c (opObjEquiv.symm z) ∧
      IsColimitCocone (c ≫ opFunctor.map f'.hom) (opObjEquiv.symm (f'.hom.app _ z)) ∧
      ∀ i : K _⦋0⦌, ∃ x, opObjEquiv ((ι₀ ≫ c).app _ i) = g'.hom.app _ x)
    [HasZeroObject ((truncation 2).obj C.obj).HomotopyCategory]
    [Preadditive ((truncation 2).obj C.obj).HomotopyCategory]
    [HasShift ((truncation 2).obj C.obj).HomotopyCategory ℤ]
    [∀ n : ℤ, (shiftFunctor ((truncation 2).obj C.obj).HomotopyCategory n).Additive]
    [Pretriangulated ((truncation 2).obj C.obj).HomotopyCategory]
    [(InfinityCat.HoCat.functor (𝟙 C)).Additive] [(InfinityCat.HoCat.functor (h ≫ f)).Additive]
    (N : ((truncation 2).obj C.obj).HomotopyCategory ≌ ((truncation 2).obj C.obj).HomotopyCategory)
    [N.functor.Additive] (hN₁ : ∀ x, Nonempty (N.functor.obj x ≅ x⟦(1 : ℤ)⟧))
    {M' : ((truncation 2).obj C.obj).HomotopyCategory ⥤
      ((truncation 2).obj C.obj).HomotopyCategory}
    [M'.Full] [M'.Faithful] [M'.PreservesZeroMorphisms]
    (hM₁ : ∀ x, Nonempty (M'.obj x ≅ x⟦(-1 : ℤ)⟧))
    (q : TwoCells.toHo.obj (h ≫ f) ⟶ N.functor)
    (hq : ∀ a, (TwoCells.toHo.map adj₀.unit).app a ≫ q.app a = 0)
    (hN : ∀ a, Nonempty (ShortComplex.mk _ _ (hq a)).Splitting)
    {ι' : M' ⟶ TwoCells.toHo.obj (g' ≫ f')}
    (hι' : ∀ x, ι'.app x ≫ (TwoCells.toHo.map adj₂.counit).app x = 0)
    (hM' : ∀ x, Nonempty (ShortComplex.mk _ _ (hι' x)).Splitting)
    (T : hoFunctor.obj (QCoh U : SSet.{u + 1}) ⥤ ((truncation 2).obj C.obj).HomotopyCategory)
    [T.IsEquivalence]
    (hT : ∀ (n : ℤ) (x z : (QCoh U : SSet.{u + 1}) _⦋0⦌), IsShift (QCoh U : SSet.{u + 1}) n x z →
      Nonempty ((T.obj (hoObj x))⟦n⟧ ≅ T.obj (hoObj z)))
    (P : Set (D.obj _⦋0⦌))
    (hP : ∀ d ∈ P, IsIso ((TwoCells.toHo.map (Bicategory.comonadMap adj₁ adj₂ β)).app
      (mk (f.hom.app _ d))))
    (hPs : ∀ σ s, IsSkyscraper σ s → ∀ m : ℤ,
      ∃ d ∈ P, Nonempty (mk (f.hom.app _ d) ≅ (T.obj (hoObj s))⟦m⟧)) :
    InfinityCat.IsEquivalence l.hom := by
  have hM : ∀ x, Nonempty (N.inverse.obj x ≅ x⟦(-1 : ℤ)⟧) := fun x => by
    obtain ⟨e⟩ := hN₁ (N.inverse.obj x)
    exact ⟨(shiftFunctorCompIsoId _ (1 : ℤ) (-1) (add_neg_cancel 1)).symm.app _ ≪≫
      (shiftFunctor _ (-1 : ℤ)).mapIso (e.symm ≪≫ N.counitIso.app x)⟩
  obtain ⟨s, hdet, hs⟩ := exists_generators hU hdiag hcov hL adjπ hG hy hyU hft hsky T hT hM hM₁
    (fun d : P => mk (f.hom.app _ d.1)) fun σ s hσ m =>
      let ⟨d, hd, e⟩ := hPs σ s hσ m
      ⟨⟨d, hd⟩, e⟩
  exact TwoCells.isEquivalence_of_split_comonad adj₁ adj₂ adj adj₀ β hf hf' hlim N.toAdjunction q hq
    hN hι' hM' s hdet P hP fun j a ha => hs j a fun d φ => ha d.1 d.2 φ

end LanglandsStatement.RankOne

end
