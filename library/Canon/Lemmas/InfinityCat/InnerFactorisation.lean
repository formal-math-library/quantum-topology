import Canon.InfinityCat.FullSubcomplex
import Canon.Lemmas.InfinityCat.CoCartesian
import Canon.Lemmas.InfinityCat.EquivalenceCalculus
import Canon.Lemmas.InfinityCat.Filtered.CommaQuasicategory
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.PushoutProduct

/-!
# Replacing a map of quasicategories by an inner fibration

An inner anodyne map of quasicategories is an equivalence that is surjective on vertices: it has
a retraction, and a homotopy relative to the source from the composite to the identity.  By the
small object argument every map of quasicategories is such a map followed by an inner fibration.

## Main results

* `InfinityCat.innerFibration_fullSubcomplex_ι`
* `InfinityCat.exists_vertex_of_innerAnodyne`
* `InfinityCat.isEquivalence_of_innerAnodyne`
* `InfinityCat.exists_innerFibration_factorisation`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

variable {A B C D Z : SSet.{u}}

/-- The inclusion of a full simplicial subset is an inner fibration. -/
theorem innerFibration_fullSubcomplex_ι (P : Set (Z _⦋0⦌)) :
    InnerFibration (fullSubcomplex Z P).ι := by
  refine ⟨?_⟩
  rintro _ _ _ ⟨i, h₀, hn⟩
  rename_i n
  refine ⟨fun {σ τ} sq => ?_⟩
  have hrange : Subcomplex.range τ ≤ fullSubcomplex Z P := by
    rintro k _ ⟨a, rfl⟩ v
    rw [← NatTrans.naturality_apply]
    have hw : (Δ[n + 2] : SSet.{u}).map v.op a ∈ (Λ[n + 2, i] : Subcomplex.{u} _).obj (op ⦋0⦌) := by
      rw [horn_obj_eq_univ i 0]
      exact Set.mem_univ _
    have := congrArg (fun φ : (Λ[n + 2, i] : SSet.{u}) ⟶ Z => φ.app _ ⟨_, hw⟩) sq.w
    change (σ.app _ ⟨_, hw⟩).1 = τ.app _ _ at this
    refine this ▸ ?_
    have h := (σ.app _ ⟨_, hw⟩).2 (𝟙 _)
    rwa [op_id, Functor.map_id_apply] at h
  refine ⟨⟨{ l := Subcomplex.lift τ hrange, fac_left := ?_, fac_right := Subcomplex.lift_ι _ _ }⟩⟩
  rw [← cancel_mono (fullSubcomplex Z P).ι, Category.assoc, Subcomplex.lift_ι, sq.w]

/-- An inner anodyne map is surjective on vertices. -/
theorem exists_vertex_of_innerAnodyne {i : A ⟶ B} (hi : innerAnodyneExtensions i)
    (b : B _⦋0⦌) : ∃ a : A _⦋0⦌, i.app _ a = b := by
  let P : Set (B _⦋0⦌) := Set.range (i.app (op ⦋0⦌))
  have hrange : Subcomplex.range i ≤ fullSubcomplex B P := by
    rintro k _ ⟨a, rfl⟩ v
    exact ⟨A.map v.op a, NatTrans.naturality_apply i v.op a⟩
  have := innerFibration_fullSubcomplex_ι P
  have := hi _ (mem_innerFibrations (fullSubcomplex B P).ι)
  have sq : CommSq (Subcomplex.lift i hrange) i (fullSubcomplex B P).ι (𝟙 B) :=
    ⟨by rw [Subcomplex.lift_ι, Category.comp_id]⟩
  have h := (sq.lift.app _ b).2 (𝟙 _)
  rw [op_id, Functor.map_id_apply] at h
  have hb : (sq.lift.app _ b).1 = b :=
    congrArg (fun φ : B ⟶ B => φ.app _ b) sq.fac_right
  rwa [hb] at h

/-- An inner anodyne map of quasicategories is an equivalence. -/
theorem isEquivalence_of_innerAnodyne [Quasicategory A] [Quasicategory B] {i : A ⟶ B}
    (hi : innerAnodyneExtensions i) : IsEquivalence i := by
  have := hi _ (mem_innerFibrations (terminal.from A))
  have sq : CommSq (𝟙 A) i (terminal.from A) (terminal.from B) := ⟨terminal.hom_ext _ _⟩
  let r := sq.lift
  have hr : i ≫ r = 𝟙 A := sq.fac_left
  have : IsSplitMono i := IsSplitMono.mk' ⟨r, hr⟩
  let W : B.Subcomplex := Subcomplex.range i
  have hW : innerAnodyneExtensions W.ι := by
    have hT : IsIso (Subcomplex.toRange i) := inferInstance
    exact (innerAnodyneExtensions.arrow_mk_iso_iff
      (Arrow.isoMk (@asIso _ _ _ _ (Subcomplex.toRange i) hT) (Iso.refl B)
        (show Subcomplex.toRange i ≫ W.ι = i ≫ 𝟙 B by
          rw [Category.comp_id]; exact Subcomplex.toRange_ι i))).1 hi
  have hWr : W.ι ≫ r ≫ i = W.ι := by
    ext d ⟨y, x, rfl⟩
    exact congrArg (i.app d) (congrArg (fun φ : A ⟶ A => φ.app d x) hr)
  obtain ⟨H, hHW, hH₀, hH₁⟩ := SSet.exists_extension_ends_left_of_innerAnodyne W hW
    (snd _ _ ≫ W.ι) (r ≫ i) (𝟙 B)
    (by rw [lift_snd_assoc, Category.id_comp, hWr])
    (by rw [lift_snd_assoc, Category.id_comp, Category.comp_id])
  refine ⟨inferInstance, inferInstance, r, by rw [hr]; exact areNaturallyEquivalent_refl _,
    (β_ B Δ[1]).hom ≫ H, ?_, ?_, fun b => ?_⟩
  · rw [← hH₀]
    rfl
  · rw [← hH₁]
    rfl
  · obtain ⟨a, rfl⟩ := exists_vertex_of_innerAnodyne hi b
    have e : lift (SSet.const (i.app _ a)) (𝟙 Δ[1]) ≫ (β_ B Δ[1]).hom ≫ H =
        SSet.const (i.app _ a) := by
      calc lift (SSet.const (i.app _ a)) (𝟙 Δ[1]) ≫ (β_ B Δ[1]).hom ≫ H
          = lift (𝟙 Δ[1]) (SSet.const (⟨_, a, rfl⟩ : (W : SSet.{u}) _⦋0⦌)) ≫
              (Δ[1] ◁ W.ι ≫ H) := rfl
        _ = _ := by rw [hHW, lift_snd_assoc]; rfl
    refine isInvertibleEdge_of_edge_eq (f := Edge.id (i.app _ a)) ?_ (isInvertibleEdge_id _)
    refine Eq.trans ?_ (congrArg SSet.yonedaEquiv e.symm)
    change B.map (SimplexCategory.σ (0 : Fin 1)).op (i.app _ a) = B.map _ (i.app _ a)
    exact congrArg (fun φ : ⦋1⦌ ⟶ ⦋0⦌ => B.map φ.op (i.app _ a)) (Subsingleton.elim _ _)

/-- Every map of quasicategories is an equivalence that is surjective on vertices followed by an
inner fibration. -/
theorem exists_innerFibration_factorisation [Quasicategory D] [Quasicategory C] (F : D ⟶ C) :
    ∃ (E : SSet.{u}) (j : D ⟶ E) (q : E ⟶ C), Quasicategory E ∧ InnerFibration q ∧
      IsEquivalence j ∧ (∀ e : E _⦋0⦌, ∃ d, j.app _ d = e) ∧ j ≫ q = F := by
  let φ := MorphismProperty.factorizationData innerHornInclusions.{u}.rlp.llp
    innerHornInclusions.{u}.rlp F
  have hq : InnerFibration φ.p := ⟨φ.hp⟩
  have hE : Quasicategory φ.Z := quasicategory_of_innerFibration φ.p
  exact ⟨φ.Z, φ.i, φ.p, hE, hq, isEquivalence_of_innerAnodyne φ.hi,
    exists_vertex_of_innerAnodyne φ.hi, φ.fac⟩

end InfinityCat
