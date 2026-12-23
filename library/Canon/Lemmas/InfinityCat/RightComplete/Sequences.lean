import Canon.Lemmas.FurtherTheory.ProductTensor.InitialPieces
import Canon.Lemmas.InfinityCat.DiscreteColimitFamilies
import Canon.Lemmas.InfinityCat.RightComplete.CompletionFunctor
import Canon.Lemmas.InfinityCat.Stable.DegenerateSquare
import Canon.Lemmas.InfinityCat.Stable.ExactLift

/-!
# Sequences that are equivalent to their right completion

The sequences of objects of a stable infinity-category have a t-structure whose connective objects
are the sequences that begin with zero.  Its right completion keeps these alone, so that it is
equivalent to all sequences, although the first terms are lost.

## Main results

* `InfinityCat.DiscreteDiagram.isTStructure_vanishing`: families that vanish on a set.
* `InfinityCat.DiscreteDiagram.exists_isEquivalence_rightCompletion`: the equivalence.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat.DiscreteDiagram

variable {D : SSet.{u}} {I : Type u}

/-- Families of simplices are determined by their members. -/
theorem simplex_ext {n : ℕ} {x y : ((ihom (sset I)).obj D) _⦋n⦌}
    (h : ∀ s, (SSet.evalAt D s).app _ x = (SSet.evalAt D s).app _ y) : x = y :=
  SSet.yonedaEquiv.symm.injective (hom_ext_evalAt fun s => by
    rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp, h])

/-- Every family of simplices is a simplex of the families. -/
theorem exists_simplex {n : ℕ} (f : (sset I) _⦋0⦌ → D _⦋n⦌) :
    ∃ x : ((ihom (sset I)).obj D) _⦋n⦌, ∀ s, (SSet.evalAt D s).app _ x = f s := by
  obtain ⟨g, hg⟩ := exists_comp_evalAt_eq fun s => SSet.yonedaEquiv.symm (f s)
  refine ⟨SSet.yonedaEquiv g, fun s => ?_⟩
  rw [← SSet.yonedaEquiv_comp, hg, Equiv.apply_symm_apply]

/-- Parallel edges have the same class when a triangle with an identity joins them. -/
theorem nonempty_compStruct_id_iff {C : SSet.{u}} [Quasicategory C] {x y : C _⦋0⦌}
    (a b : Edge x y) : Nonempty (Edge.CompStruct a (.id y) b) ↔
      (Truncated.HomotopyCategory.homMk a.toTruncated : hoObj x ⟶ hoObj y) =
        Truncated.HomotopyCategory.homMk b.toTruncated := by
  rw [TwoCells.nonempty_compStruct_iff, Edge.toTruncated_id]
  erw [Truncated.HomotopyCategory.homMk_id, Category.comp_id]

/-- Maps of families of objects are determined by their members. -/
theorem hom_ext_of_evalAt [Quasicategory D] {x y : ((ihom (sset I)).obj D) _⦋0⦌}
    {f g : hoObj x ⟶ hoObj y}
    (h : ∀ s, (hoFunctor.map (SSet.evalAt D s)).toFunctor.map f =
      (hoFunctor.map (SSet.evalAt D s)).toFunctor.map g) : f = g := by
  obtain ⟨a, rfl⟩ := TwoCells.exists_homMk_eq f
  obtain ⟨b, rfl⟩ := TwoCells.exists_homMk_eq g
  let σ (s) := ((nonempty_compStruct_id_iff (a.map (SSet.evalAt D s))
    (b.map (SSet.evalAt D s))).2 (h s)).some
  obtain ⟨τ, hτ⟩ := exists_simplex fun s => (σ s).simplex
  refine (nonempty_compStruct_id_iff a b).1 ⟨.mk τ (simplex_ext fun s => ?_)
    (simplex_ext fun s => ?_) (simplex_ext fun s => ?_)⟩ <;>
    rw [SSet.δ_naturality_apply, hτ]
  · exact (σ s).d₂
  · exact (σ s).d₀.trans (SSet.σ_naturality_apply _ _ _).symm
  · exact (σ s).d₁

/-- Functors to families are naturally equivalent when their members are. -/
theorem areNaturallyEquivalent_of_evalAt [Quasicategory D] {A : SSet.{u}}
    {f g : A ⟶ (ihom (sset I)).obj D}
    (h : ∀ s, AreNaturallyEquivalent (f ≫ SSet.evalAt D s) (g ≫ SSet.evalAt D s)) :
    AreNaturallyEquivalent f g := by
  choose H h₀ h₁ hH using h
  obtain ⟨K, hK⟩ := exists_comp_evalAt_eq H
  refine ⟨K, hom_ext_evalAt fun s => ?_, hom_ext_evalAt fun s => ?_, fun x =>
    isInvertibleEdge_of_evalAt fun s => ?_⟩
  · rw [Category.assoc, hK, h₀]
  · rw [Category.assoc, hK, h₁]
  · have := hH s x
    rw [← hK] at this
    exact isInvertibleEdge_of_edge_eq
      (f := .mk' (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ K ≫ SSet.evalAt D s)))
      (SSet.yonedaEquiv_comp (lift (SSet.const x) (𝟙 Δ[1]) ≫ K) (SSet.evalAt D s)) this

variable (D) in
/-- The families of objects that vanish on a set. -/
def vanishing (S : Set ((sset I) _⦋0⦌)) : Set (((ihom (sset I)).obj D) _⦋0⦌) :=
  {x | ∀ s ∈ S, IsZeroVertex D ((SSet.evalAt D s).app _ x)}

variable (hD : IsStableCategory D)
include hD

/-- The members of a suspension are suspensions. -/
theorem isSuspension_evalAt_app {x y : ((ihom (sset I)).obj D) _⦋0⦌} (h : IsSuspension _ x y)
    (s : (sset I) _⦋0⦌) :
    IsSuspension D ((SSet.evalAt D s).app _ x) ((SSet.evalAt D s).app _ y) := by
  have := hD.quasicategory
  obtain ⟨G, hG, rfl, rfl⟩ := h
  obtain ⟨⟨h₀₁, hpo⟩, h₁₀⟩ := (vertex_mem_fullSubcomplex_iff_pred _ _).1 hG
  exact isSuspension_of_square (homOfVertex G ≫ SSet.evalAt D s) (isZeroVertex_evalAt_app hD h₀₁ s)
    (isZeroVertex_evalAt_app hD h₁₀ s)
    ((isPushoutSquare_iff_evalAt hD _ fun s => isZeroVertex_evalAt_app hD h₀₁ s).1 hpo s)

/-- An object is zero exactly when its suspension is. -/
theorem isZeroVertex_iff_of_isSuspension {x y : D _⦋0⦌} (h : IsSuspension D x y) :
    IsZeroVertex D x ↔ IsZeroVertex D y := by
  have := hD.quasicategory
  refine ⟨fun hx => isZeroVertex_of_isSuspension hx h, fun hy => ?_⟩
  obtain ⟨o, ho⟩ := hD.exists_zero
  obtain ⟨o', ho'⟩ := exists_isSuspension hD o
  obtain ⟨e⟩ := (nonempty_iso_iff_of_isSuspension hD ho' h).2
    ⟨(isZero_hoObj (isZeroVertex_of_isSuspension ho ho')).iso (isZero_hoObj hy)⟩
  exact isZeroVertex_of_iso e ho

/-- The families that vanish on a set and those that vanish off it are a t-structure. -/
theorem isTStructure_vanishing (S : Set ((sset I) _⦋0⦌)) :
    IsTStructure ((ihom (sset I)).obj D) (vanishing D S) (vanishing D Sᶜ) where
  isStableCategory := isStableCategory_ihom _ hD
  connective_of_iso := fun ⟨e⟩ hx s hs => by
    have := hD.quasicategory
    exact isZeroVertex_of_iso ((hoFunctor.map (SSet.evalAt D s)).toFunctor.mapIso e) (hx s hs)
  coconnective_of_iso := fun ⟨e⟩ hx s hs => by
    have := hD.quasicategory
    exact isZeroVertex_of_iso ((hoFunctor.map (SSet.evalAt D s)).toFunctor.mapIso e) (hx s hs)
  connective_suspension h hx s hs :=
    (isZeroVertex_iff_of_isSuspension hD (isSuspension_evalAt_app hD h s)).1 (hx s hs)
  coconnective_loop h hy s hs :=
    (isZeroVertex_iff_of_isSuspension hD (isSuspension_evalAt_app hD h s)).2 (hy s hs)
  hom_subsingleton {x y y'} hx hy h := by
    have := hD.quasicategory
    refine ⟨fun f g => hom_ext_of_evalAt fun s => ?_⟩
    by_cases hs : s ∈ S
    · exact (isZero_hoObj (hx s hs)).eq_of_src _ _
    · exact (isZero_hoObj ((isZeroVertex_iff_of_isSuspension hD
        (isSuspension_evalAt_app hD h s)).2 (hy s hs))).eq_of_tgt _ _
  exists_triangle x := by
    have := hD.quasicategory
    obtain ⟨o, ho⟩ := hD.exists_zero
    have hz (s) : ∃ z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ D,
        IsPushoutSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z) ∧
        IsZeroVertex D (z.app _ (unitSquareVertex 0 1)) ∧
        z.app _ (unitSquareVertex 1 0) = (SSet.evalAt D s).app _ x ∧
        (s ∈ S → IsZeroVertex D (z.app _ (unitSquareVertex 0 0))) ∧
        (s ∉ S → IsZeroVertex D (z.app _ (unitSquareVertex 1 1))) := by
      by_cases hs : s ∈ S
      · obtain ⟨e⟩ := (isStronglyInitial_of_isHomInitial ho.1).nonempty_edge
          ((SSet.evalAt D s).app _ x)
        have e₀ := (yonedaEquiv_symm_app_vertex_zero e.edge).trans e.src_eq
        exact ⟨fst _ _ ≫ SSet.yonedaEquiv.symm e.edge,
          (isPushoutSquareMap_iff _).1 (isPushoutSquareMap_fst _),
          (congrArg (IsZeroVertex D) e₀).mpr ho,
          (yonedaEquiv_symm_app_vertex_one e.edge).trans e.tgt_eq,
          fun _ => (congrArg (IsZeroVertex D) e₀).mpr ho, fun h => absurd hs h⟩
      · obtain ⟨e⟩ := ((isStronglyFinal_iff_isHomTerminal _).2 ho.2).nonempty_edge
          ((SSet.evalAt D s).app _ x)
        have e₁ := (yonedaEquiv_symm_app_vertex_one e.edge).trans e.tgt_eq
        exact ⟨snd _ _ ≫ SSet.yonedaEquiv.symm e.edge,
          (isPushoutSquareMap_iff _).1 (isPushoutSquareMap_snd _),
          (congrArg (IsZeroVertex D) e₁).mpr ho,
          (yonedaEquiv_symm_app_vertex_zero e.edge).trans e.src_eq,
          fun h => absurd h hs, fun _ => (congrArg (IsZeroVertex D) e₁).mpr ho⟩
    choose z hpo h₀₁ h₁₀ h₀₀ h₁₁ using hz
    obtain ⟨w, hw⟩ := exists_comp_evalAt_eq z
    have hw' (s) (a b : Fin 2) : (SSet.evalAt D s).app _ (squareCorner _ (diagramVertex w) a b) =
        (z s).app _ (unitSquareVertex a b) := by
      rw [squareCorner, homOfVertex_diagramVertex_eq]
      exact congrArg (fun φ => φ.app _ (unitSquareVertex a b)) (hw s)
    obtain ⟨y, hy⟩ := exists_isSuspension (isStableCategory_ihom (sset I) hD)
      (squareCorner _ (diagramVertex w) 1 1)
    refine ⟨diagramVertex w, ⟨isZeroVertex_of_evalAt fun s => ?_, ?_⟩, simplex_ext fun s => ?_,
      fun s hs => ?_, y, fun s hs => ?_, hy⟩
    · rw [hw']
      exact h₀₁ s
    · rw [homOfVertex_diagramVertex_eq]
      refine (isPushoutSquare_iff_evalAt hD w fun s => ?_).2 fun s => ?_
      · exact (congrArg (fun φ => φ.app _ (unitSquareVertex 0 1)) (hw s)) ▸ h₀₁ s
      · rw [hw]
        exact hpo s
    · rw [hw', h₁₀]
    · rw [hw']
      exact h₀₀ s hs
    · exact isZeroVertex_of_isSuspension (hw' s 1 1 ▸ h₁₁ s hs) (isSuspension_evalAt_app hD hy s)

/-- The families that vanish on a set are closed under shifts. -/
theorem mem_vanishing_iff_of_isShift {S : Set ((sset I) _⦋0⦌)} {n : ℤ}
    {x y : ((ihom (sset I)).obj D) _⦋0⦌} (h : IsShift _ n x y) :
    x ∈ vanishing D S ↔ y ∈ vanishing D S := by
  have ht := isTStructure_vanishing hD S
  have key (m : ℕ) : ∀ {x y : ((ihom (sset I)).obj D) _⦋0⦌}, IsIteratedSuspension _ m x y →
      (x ∈ vanishing D S ↔ y ∈ vanishing D S) := by
    induction m with
    | zero => exact fun e => ⟨ht.connective_of_iso e, ht.connective_of_iso (e.map Iso.symm)⟩
    | succ m ih =>
      exact fun ⟨_, hz, hy⟩ => (forall₂_congr fun s _ =>
        isZeroVertex_iff_of_isSuspension hD (isSuspension_evalAt_app hD hz s)).trans (ih hy)
  cases n with
  | ofNat m => exact key m h
  | negSucc m => exact (key (m + 1) h).symm

/-- The sequences that begin with zero are equivalent to all sequences. -/
theorem exists_isEquivalence_vanishing : ∃ σ : (ihom (sset (ULift.{u} ℕ))).obj D ⟶
    (fullSubcomplex _ (vanishing D {ULift.up 0}) : SSet.{u}), IsEquivalence σ := by
  have := hD.quasicategory
  obtain ⟨o, ho⟩ := hD.exists_zero
  let C := (ihom (sset (ULift.{u} ℕ))).obj D
  let V : Set (C _⦋0⦌) := vanishing D {ULift.up 0}
  let ev (n : ℕ) : C ⟶ D := SSet.evalAt D (K := sset (ULift.{u} ℕ)) (ULift.up n)
  obtain ⟨σ, hσ⟩ := exists_comp_evalAt_eq (I := ULift.{u} ℕ) (T := C) (E := D)
    fun s => Nat.casesOn s.down (SSet.const o) ev
  obtain ⟨τ, hτ⟩ := exists_comp_evalAt_eq (I := ULift.{u} ℕ) (T := C) (E := D)
    fun s => ev (s.down + 1)
  have hστ : σ ≫ τ = 𝟙 C := hom_ext_evalAt fun s => by
    rw [Category.assoc, hτ, Category.id_comp]
    exact hσ (ULift.up (s.down + 1))
  have hσ₀ : σ ≫ ev 0 = SSet.const o := hσ (ULift.up 0)
  let σ' : C ⟶ (fullSubcomplex C V : SSet.{u}) :=
    Subcomplex.lift σ (range_le_fullSubcomplex _ fun x => by
      rintro _ rfl
      exact (congrArg (fun φ : C ⟶ D => IsZeroVertex D (φ.app _ x)) hσ₀).mpr
        ((congrArg (IsZeroVertex D) (SSet.const_app_vertex _ _)).mpr ho))
  have hσ' : σ' ≫ (fullSubcomplex C V).ι = σ := Subcomplex.lift_ι _ _
  refine ⟨σ', inferInstance, quasicategory_fullSubcomplex _, (fullSubcomplex C V).ι ≫ τ, ?_,
    areNaturallyEquivalent_of_comp_ι (areNaturallyEquivalent_of_evalAt fun s => ?_)⟩
  · rw [reassoc_of% hσ', hστ]
    exact areNaturallyEquivalent_refl _
  · rw [Category.assoc, Category.assoc, Category.assoc, Category.assoc, reassoc_of% hσ',
      Category.id_comp]
    obtain ⟨_ | n⟩ := s
    · refine FurtherTheory.areNaturallyEquivalent_of_isHomInitial (fun x => ?_) fun x =>
        ((vertex_mem_fullSubcomplex_iff (P := V) _).1 x.2 _ rfl).1
      have e : (fullSubcomplex C V).ι ≫ τ ≫ σ ≫ ev 0 = SSet.const o := by
        rw [hσ₀, SSet.comp_const, SSet.comp_const]
      exact (congrArg (fun φ : (fullSubcomplex C V : SSet.{u}) ⟶ D =>
        IsHomInitial D (φ.app _ x)) e).mpr
          ((congrArg (IsHomInitial D) (SSet.const_app_vertex _ _)).mpr ho.1)
    · have e : τ ≫ σ ≫ ev (n + 1) = ev (n + 1) :=
        (congrArg (τ ≫ ·) (hσ (ULift.up (n + 1)))).trans (hτ (ULift.up n))
      exact (congrArg (fun φ => AreNaturallyEquivalent ((fullSubcomplex C V).ι ≫ φ) _) e).mpr
        (areNaturallyEquivalent_refl _)

/-- The sequences are equivalent to the right completion of the t-structure whose connective objects
are the sequences that begin with zero, although some sequence that is not zero has arbitrarily low
degree. -/
theorem exists_isEquivalence_rightCompletion {v : D _⦋0⦌} (hv : ¬ IsZeroVertex D v) :
    let C := (ihom (sset (ULift.{u} ℕ))).obj D
    let P : Set (C _⦋0⦌) := {x | IsZeroVertex D ((homOfVertex x).app (op ⦋0⦌) (ULift.up 0))}
    let Q : Set (C _⦋0⦌) :=
      {x | ∀ n ≠ 0, IsZeroVertex D ((homOfVertex x).app (op ⦋0⦌) (ULift.up n))}
    IsTStructure C P Q ∧ (∃ F : C ⟶ (rightCompletion C P Q : SSet.{u}), IsEquivalence F) ∧
      ∃ x, (∀ n, x ∈ coconnectiveUpTo C Q n) ∧ ¬ IsZeroVertex C x := by
  intro C P Q
  have := hD.quasicategory
  have hP : P = vanishing D {ULift.up 0} := Set.ext fun x => Iff.symm <| by
    simp only [vanishing, evalAt_app_eq_homOfVertex_app]
    exact forall_eq
  have hQ : Q = vanishing D {ULift.up 0}ᶜ := Set.ext fun x => Iff.symm <| by
    simp only [vanishing, evalAt_app_eq_homOfVertex_app]
    exact ⟨fun h n hn => h _ fun e => hn (congrArg ULift.down e),
      fun h s hs => h s.down fun e => hs (ULift.ext _ _ e)⟩
  have h : IsTStructure C P Q := hP ▸ hQ ▸ isTStructure_vanishing hD {ULift.up 0}
  have hPs {x y : C _⦋0⦌} {n : ℤ} (h : IsShift C n x y) : x ∈ P ↔ y ∈ P :=
    hP ▸ mem_vanishing_iff_of_isShift hD h
  have hC := h.isStableCategory
  refine ⟨h, ?_, ?_⟩
  · obtain ⟨F, hF⟩ := exists_isCoverFunctor h
    obtain ⟨G, -, hG⟩ := hF.isEquivalenceBetween h
    obtain ⟨σ, hσ⟩ := hP ▸ exists_isEquivalence_vanishing hD
    have : Quasicategory (rightCompletion C P Q : SSet.{u}) := quasicategory_fullSubcomplex _
    have hall : termMembers P Q P = Set.univ := Set.eq_univ_of_forall fun T k => by
      obtain ⟨y, hy, hyT⟩ := truncationTowers_subset h ((vertex_mem_fullSubcomplex_iff _).1 T.2) k
      exact (hPs hyT).1 hy
    have hι : IsIso (fullSubcomplex (rightCompletion C P Q : SSet.{u}) (termMembers P Q P)).ι := by
      rw [hall, show fullSubcomplex (rightCompletion C P Q : SSet.{u}) Set.univ = ⊤ from
        top_le_iff.1 fun _ _ _ _ => Set.mem_univ _]
      infer_instance
    have := hG.2.1
    exact ⟨σ ≫ G ≫ (fullSubcomplex _ _).ι, hσ.comp (hG.comp (isEquivalence_of_isIso _))⟩
  · obtain ⟨o, ho⟩ := hD.exists_zero
    obtain ⟨x, hx⟩ := exists_simplex (D := D) (I := ULift.{u} ℕ) (n := 0)
      fun s => Nat.casesOn s.down v fun _ => o
    refine ⟨x, fun n => ?_, fun h => hv ((congrArg (IsZeroVertex D) (hx (ULift.up 0))).mp
      (isZeroVertex_evalAt_app hD h (ULift.up 0)))⟩
    let := suspensionHasShift hC
    have hn : IsShift C n ((hoObj x)⟦-n⟧ : hoFunctor.obj C).as.as x :=
      (isShift_iff (suspensionShiftIso hC) hC n _ x).2
        ⟨(shiftFunctorCompIsoId _ (-n) n (neg_add_cancel n)).app (hoObj x)⟩
    refine ⟨_, hQ ▸ (mem_vanishing_iff_of_isShift hD hn).2 fun s hs => ?_, hn⟩
    obtain ⟨_ | m⟩ := s
    · exact absurd rfl hs
    · exact (congrArg (IsZeroVertex D) (hx (ULift.up (m + 1)))).mpr ho

end InfinityCat.DiscreteDiagram
