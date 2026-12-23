import Canon.Bridge.Proofs.InfinityCat.PresentableTensor.Inputs
import Canon.Bridge.Proofs.InfinityCat.Rigid.StableTensor
import Canon.Bridge.Proofs.InfinityCat.Rigid.SurjectiveLifts
import Canon.Bridge.Proofs.InfinityCat.SpectrumModules.TensorExists
import Canon.Lemmas.InfinityCat.BarExistence.Proofs.FibrationUniversal
import Canon.Lemmas.InfinityCat.BarExistence.TransportEntries

/-!
# The tensor products of the bar construction

A family over `[n]` in the two-sided bar construction is the family of its `n + 2` entries, one in
`M`, `n` in `A` and one in `N`. The functors on such families that preserve colimits in each
variable are the functors out of a tensor product `M ⊗ Aⁿ ⊗ N` of presentable infinity-categories
that preserve small colimits.

## Main results

* `InfinityCat.BarExistence.isEquivalence_entries`: a family is the family of its entries.
* `InfinityCat.BarExistence.exists_isUniversalIn`: the tensor product `M ⊗ Aⁿ ⊗ N`.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  FurtherTheory.StableRelativeTensor
open MonoidalClosed (pre)

noncomputable section

namespace InfinityCat.BarExistence

open BarRealization

section Multilinear

variable {ι : Type} [DecidableEq ι] {Y : ι → SSet.{u}} {K X E : SSet.{u}} [Quasicategory E]

/-- A functor that preserves colimits separately in each variable, at functors all but one of which
are essentially constant. -/
theorem preservesSmallColimits_piSSetLift_comp {F : piSSet Y ⟶ E}
    (hF : PreservesColimitsSeparately.{w} F) {y : ∀ i, K ⟶ Y i} (i : ι)
    (hi : SSet.PreservesSmallColimits.{w} (y i)) (h : ∀ k, k ≠ i → IsEssentiallyConstant (y k)) :
    SSet.PreservesSmallColimits.{w} (piSSetLift y ≫ F) := by
  choose x hx using h
  have e : AreNaturallyEquivalent (piSSetLift y) (y i ≫ piSSetInsert i x) := by
    rw [show y i ≫ piSSetInsert i x =
      piSSetLift fun k => if h : k = i then y k else SSet.const (x k h) from ?_]
    · refine AreNaturallyEquivalent.piSSet_lift fun k => ?_
      by_cases hk : k = i
      · rw [dif_pos hk]
        exact areNaturallyEquivalent_refl _
      · rw [dif_neg hk]
        exact hx k hk
    · refine piSSet_hom_ext fun k => ?_
      rw [Category.assoc, piSSetInsert, piSSetLift_proj, piSSetLift_proj]
      by_cases hk : k = i
      · subst hk
        rw [dif_pos rfl, dif_pos rfl]
        exact Category.comp_id _
      · rw [dif_neg hk, dif_neg hk, comp_const]
  refine (FoundationalLemmas.PrL.preservesSmallColimits_iff_of_areNaturallyEquivalent
    (e.comp_right F)).2 ?_
  rw [Category.assoc]
  exact PresentableObj.preservesSmallColimits_comp hi (hF i x)

/-- Maps of several variables that preserve colimits separately in each of them, in terms of an
equivalence to the product. -/
theorem preservesColimitsSeparately_iff [∀ i, Quasicategory (Y i)] {y : ∀ i, X ⟶ Y i}
    (hy : IsEquivalence (piSSetLift y)) (F : piSSet Y ⟶ E) :
    PreservesColimitsSeparately.{w} F ↔ ∀ (K : SSet.{u}) (j : K ⟶ X) (i : ι),
      SSet.PreservesSmallColimits.{w} (j ≫ y i) → (∀ k, k ≠ i → IsEssentiallyConstant (j ≫ y k)) →
        SSet.PreservesSmallColimits.{w} (j ≫ piSSetLift y ≫ F) := by
  refine ⟨fun h K j i hi hk => ?_, fun h i x => ?_⟩
  · have e : j ≫ piSSetLift y = piSSetLift fun i => j ≫ y i := piSSet_hom_ext fun i => by
      rw [Category.assoc, piSSetLift_proj, piSSetLift_proj]
    rw [← Category.assoc, e]
    exact preservesSmallColimits_piSSetLift_comp h i hi hk
  · obtain ⟨-, hq, G, -, hG⟩ := hy
    have e : AreNaturallyEquivalent ((piSSetInsert i x ≫ G) ≫ piSSetLift y) (piSSetInsert i x) := by
      have := hG.comp_left (piSSetInsert i x)
      rwa [Category.comp_id, ← Category.assoc] at this
    have e' : ∀ k, AreNaturallyEquivalent ((piSSetInsert i x ≫ G) ≫ y k)
        (piSSetInsert i x ≫ piSSetProj k) := fun k => by
      have := e.comp_right (piSSetProj k)
      rwa [Category.assoc, piSSetLift_proj] at this
    have h' := h _ (piSSetInsert i x ≫ G) i
      ((FoundationalLemmas.PrL.preservesSmallColimits_iff_of_areNaturallyEquivalent (e' i)).2 ?_)
      fun k hk => ⟨x k hk, ?_⟩
    · rw [← Category.assoc] at h'
      exact (FoundationalLemmas.PrL.preservesSmallColimits_iff_of_areNaturallyEquivalent
        (e.comp_right F)).1 h'
    · rw [piSSetInsert_proj_self]
      exact PresentableObj.preservesSmallColimits_id _
    · rw [← piSSetInsert_proj_of_ne i x hk]
      exact e' k

/-- A universal multilinear map, as a restriction of functors of one variable. -/
theorem isEquivalenceBetween_of_isUniversalMultilinear {T : SSet.{u}} {g : piSSet Y ⟶ T}
    (hg : IsUniversalMultilinear.{w} (Y := fun _ : Unit => T) (piSSetLift fun _ => g))
    (hE : ∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)), HasColimitsOfShape K E) :
    IsEquivalenceBetween ((pre g).app E) (cocontinuousMaps.{w} T E) (multilinearMaps.{w} Y E) := by
  let t := piSSetLift (X := fun _ : Unit => T) fun _ => 𝟙 T
  have : IsIso t := ⟨piSSetProj (), piSSetLift_proj _ _, piSSet_hom_ext fun _ =>
    (Category.assoc _ _ _).trans ((Category.comp_id _).trans (Category.id_comp _).symm)⟩
  have key : ∀ x, piSSetInsert (X := fun _ : Unit => T) () x = t := fun x => piSSet_hom_ext fun _ =>
    (piSSetInsert_proj_self () x).trans
      (piSSetLift_proj (X := fun _ : Unit => T) (fun _ => 𝟙 T) ()).symm
  refine RestrictsToEquivalence.of_comp_isIso (ψ := t) (fun v => ?_)
    ((congrArg (fun φ => RestrictsToEquivalence φ _ _) ?_).mp (hg E hE))
  · refine (iff_of_eq (congrArg SSet.PreservesSmallColimits.{w} (homOfVertex_pre t v))).trans
      ⟨fun h i x => (key x).symm ▸ h, fun h => ?_⟩
    exact key (fun i hi => (hi rfl).elim) ▸ h () _
  · exact piSSet_hom_ext fun _ => ((Category.assoc _ _ _).trans ((congrArg (g ≫ ·)
      (piSSetLift_proj (X := fun _ : Unit => T) _ _)).trans (Category.comp_id g))).symm

end Multilinear

section Entries

variable {A M N : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {r : M ⟶ A} {l : N ⟶ A} {n : ℕ}

variable (p r l n) in
/-- The infinity-categories of the entries of a family over `[n]`. -/
def entryCategory (i : Option (Option (Fin n))) : SSet.{u} :=
  match i with
  | none => tensoredUnderlying p l
  | some none => tensoredUnderlying p r
  | some (some _) => deltaUnderlying 1 p

/-- The entries of a family over `[n]`. -/
def entry (R : (fibre (r ≫ p) (NDelta.pt fun _ : Fin 1 => ⦋n⦌) : SSet.{u}) ⟶ tensoredUnderlying p r)
    (c : Fin n → ((fibre p (NDelta.pt fun _ : Fin 1 => ⦋n⦌) : SSet.{u}) ⟶ deltaUnderlying 1 p))
    (L : (fibre (l ≫ p) (NDelta.pt fun _ : Fin 1 => ⦋n⦌) : SSet.{u}) ⟶ tensoredUnderlying p l)
    (i : Option (Option (Fin n))) :
    (fibre (barToBase p r l) (NDelta.pt fun _ : Fin 1 => ⦋n⦌) : SSet.{u}) ⟶
      entryCategory p r l n i :=
  match i with
  | none => leftPart p r l n ≫ L
  | some none => rightPart p r l n ≫ R
  | some (some i) => middlePart p r l n ≫ c i

variable {R : (fibre (r ≫ p) (NDelta.pt fun _ : Fin 1 => ⦋n⦌) : SSet.{u}) ⟶ tensoredUnderlying p r}
  {c : Fin n → ((fibre p (NDelta.pt fun _ : Fin 1 => ⦋n⦌) : SSet.{u}) ⟶ deltaUnderlying 1 p)}
  {L : (fibre (l ≫ p) (NDelta.pt fun _ : Fin 1 => ⦋n⦌) : SSet.{u}) ⟶ tensoredUnderlying p l}

/-- A family of which one entry varies. -/
theorem exists_entry_iff {K : SSet.{u}}
    (j : K ⟶ fibre (barToBase p r l) (NDelta.pt fun _ : Fin 1 => ⦋n⦌)) :
    (SSet.PreservesSmallColimits.{w} (j ≫ rightPart p r l n ≫ R) ∧
        (∀ i, IsEssentiallyConstant (j ≫ middlePart p r l n ≫ c i)) ∧
          IsEssentiallyConstant (j ≫ leftPart p r l n ≫ L) ∨
      IsEssentiallyConstant (j ≫ rightPart p r l n ≫ R) ∧
        ((∃ i, SSet.PreservesSmallColimits.{w} (j ≫ middlePart p r l n ≫ c i) ∧
            (∀ k, k ≠ i → IsEssentiallyConstant (j ≫ middlePart p r l n ≫ c k)) ∧
              IsEssentiallyConstant (j ≫ leftPart p r l n ≫ L)) ∨
          (∀ i, IsEssentiallyConstant (j ≫ middlePart p r l n ≫ c i)) ∧
            SSet.PreservesSmallColimits.{w} (j ≫ leftPart p r l n ≫ L))) ↔
    ∃ i, SSet.PreservesSmallColimits.{w} (j ≫ entry R c L i) ∧
      ∀ k, k ≠ i → IsEssentiallyConstant (j ≫ entry R c L k) := by
  constructor
  · rintro (⟨hx, hy, hz⟩ | ⟨hx, ⟨i, hi, hy, hz⟩ | ⟨hy, hz⟩⟩)
    · refine ⟨some none, hx, ?_⟩
      rintro (_ | _ | k) hk
      exacts [hz, absurd rfl hk, hy k]
    · refine ⟨some (some i), hi, ?_⟩
      rintro (_ | _ | k) hk
      exacts [hz, hx, hy k fun h => hk (by rw [h])]
    · refine ⟨none, hz, ?_⟩
      rintro (_ | _ | k) hk
      exacts [absurd rfl hk, hx, hy k]
  · rintro ⟨_ | _ | i, hi, h⟩
    · exact Or.inr ⟨h (some none) nofun, Or.inr ⟨fun k => h (some (some k)) nofun, hi⟩⟩
    · exact Or.inl ⟨hi, fun k => h (some (some k)) nofun, h none nofun⟩
    · exact Or.inr ⟨h (some none) nofun, Or.inl ⟨i, hi, fun k hk => h (some (some k)) fun e =>
        hk (Option.some.inj (Option.some.inj e)), h none nofun⟩⟩

/-- Functors that preserve colimits separately in each variable, for given entries. -/
theorem preservesColimitsInEachEntry_iff_entry (hp : IsCoCartesianFibration p)
    (hrp : IsCoCartesianFibration (r ≫ p)) (hlp : IsCoCartesianFibration (l ≫ p))
    (hR : IsAssociatedFunctor (r ≫ p) (FurtherTheory.StableRelativeTensor.vertexEdge n 0) R)
    (hc : ∀ i, IsAssociatedFunctor p (cellEdgeAt n i) (c i))
    (hL : IsAssociatedFunctor (l ≫ p)
      (FurtherTheory.StableRelativeTensor.vertexEdge n (Fin.last n)) L) {E : SSet.{u}}
    (F : (fibre (barToBase p r l) (NDelta.pt fun _ : Fin 1 => ⦋n⦌) : SSet.{u}) ⟶ E) :
    PreservesColimitsInEachEntry.{w} p r l n F ↔ ∀ (K : SSet.{u})
      (j : K ⟶ fibre (barToBase p r l) (NDelta.pt fun _ : Fin 1 => ⦋n⦌))
      (i : Option (Option (Fin n))),
        SSet.PreservesSmallColimits.{w} (j ≫ entry R c L i) →
          (∀ k, k ≠ i → IsEssentiallyConstant (j ≫ entry R c L k)) →
            SSet.PreservesSmallColimits.{w} (j ≫ F) := by
  have := hp.1
  have := hrp.1
  have := hlp.1
  have : ∀ i, Quasicategory (entryCategory p r l n i) := by
    rintro (_ | _ | i)
    exacts [quasicategory_fibre (l ≫ p) _, quasicategory_fibre (r ≫ p) _, quasicategory_fibre p _]
  refine ⟨fun h K j i hi hk => h K j R c L hR hc hL ((exists_entry_iff j).2 ⟨i, hi, hk⟩),
    fun h K j R' c' L' hR' hc' hL' hj => ?_⟩
  obtain ⟨i, hi, hk⟩ := (exists_entry_iff j).1 hj
  have e : ∀ i, AreNaturallyEquivalent (entry R' c' L' i) (entry R c L i) := by
    rintro (_ | _ | i)
    · exact (IsAssociatedFunctor.areNaturallyEquivalent hlp rfl hL' hL).comp_left _
    · exact (IsAssociatedFunctor.areNaturallyEquivalent hrp rfl hR' hR).comp_left _
    · exact (IsAssociatedFunctor.areNaturallyEquivalent hp rfl (hc' i) (hc i)).comp_left _
  exact h K j i ((FoundationalLemmas.PrL.preservesSmallColimits_iff_of_areNaturallyEquivalent
    ((e i).comp_left j)).1 hi) fun k hki => (hk k hki).congr ((e k).comp_left j).symm

variable (p r l n) in
/-- The product of the infinity-categories of the entries. -/
def entriesIso :
    ((piSSet fun _ : DeltaN.Cell fun _ : Fin 1 => ⦋n⦌ => (deltaUnderlying 1 p : SSet.{u})) ⊗
      (tensoredUnderlying p r : SSet.{u})) ⊗ (tensoredUnderlying p l : SSet.{u}) ≅
    piSSet (entryCategory p r l n) where
  hom := piSSetLift fun i => match i with
    | none => snd _ _
    | some none => fst _ _ ≫ snd _ _
    | some (some i) => fst _ _ ≫ fst _ _ ≫ piSSetProj fun _ => i
  inv := lift
    (lift (piSSetLift fun c => piSSetProj (X := entryCategory p r l n) (some (some (c 0))))
      (piSSetProj (X := entryCategory p r l n) (some none)))
    (piSSetProj (X := entryCategory p r l n) none)
  hom_inv_id := by
    refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_
    refine Prod.ext (Prod.ext (funext fun c => ?_) rfl) rfl
    exact congrArg x.1.1 (funext fun k => congrArg c (Subsingleton.elim (α := Fin 1) 0 k))
  inv_hom_id := by
    refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => funext fun i => ?_
    obtain _ | _ | i := i <;> rfl

/-- **The Segal condition of the bar construction.** A family over `[n]` is the family of its
entries. -/
theorem isEquivalence_entries (hr : IsLeftTensored (reversedMonoidal p) r) (hl : IsLeftTensored p l)
    (hR : IsAssociatedFunctor (r ≫ p) (FurtherTheory.StableRelativeTensor.vertexEdge n 0) R)
    (hc : ∀ i, IsAssociatedFunctor p (cellEdgeAt n i) (c i))
    (hL : IsAssociatedFunctor (l ≫ p)
      (FurtherTheory.StableRelativeTensor.vertexEdge n (Fin.last n)) L) :
    IsEquivalence (piSSetLift (entry R c L)) := by
  have hp := hl.isDeltaMonoidal.isCoCartesianFibration
  have hrp := FurtherTheory.RightTensored.isCoCartesianFibration hr
  have hlp := hl.isCoCartesianFibration
  have := hp.1
  have := hrp.1
  have := hlp.1
  have : Quasicategory (deltaUnderlying 1 p : SSet.{u}) := quasicategory_fibre p _
  have : Quasicategory (tensoredUnderlying p r : SSet.{u}) := quasicategory_fibre (r ≫ p) _
  have : Quasicategory (tensoredUnderlying p l : SSet.{u}) := quasicategory_fibre (l ≫ p) _
  have := quasicategory_fibre (r ≫ p) (NDelta.pt fun _ : Fin 1 => ⦋n⦌)
  obtain ⟨L', hL', eL⟩ := hl.segal n
  obtain ⟨R', hR', eR⟩ := FurtherTheory.RightTensored.segal hr n
  obtain ⟨c', hc', ec⟩ := hl.isDeltaMonoidal.segal fun _ => ⦋n⦌
  have h₁ := IsEquivalence.of_isPullback_lift
    (isIsofibration_fibreMap (p := p) (r := l) hl.isIsofibration (NDelta.pt fun _ : Fin 1 => ⦋n⦌))
    eL (FurtherTheory.isPullback_fibre_bar (p := p) (r := r) (l := l)
      (NDelta.pt fun _ : Fin 1 => ⦋n⦌))
  have h₂ := eR.whiskerRight (tensoredUnderlying p l : SSet.{u})
  have h₃ := ((isEquivalence_piSSetLift_of_pi_lift ec).whiskerRight
    (tensoredUnderlying p r : SSet.{u})).whiskerRight (tensoredUnderlying p l : SSet.{u})
  have : Quasicategory (piSSet (entryCategory p r l n)) := quasicategory_of_iso (entriesIso p r l n)
  have h := ((h₁.comp h₂).comp h₃).comp (isEquivalence_of_isIso (entriesIso p r l n).hom)
  refine h.of_areNaturallyEquivalent ?_
  refine (congrArg (fun φ => AreNaturallyEquivalent φ _) (piSSet_hom_ext (g := piSSetLift
    (entry R' (fun i => c' fun _ => i) L')) fun i => ?_)).mpr
      (AreNaturallyEquivalent.piSSet_lift fun i => ?_)
  · obtain _ | _ | i := i <;> rfl
  · obtain _ | _ | i := i
    · exact (IsAssociatedFunctor.areNaturallyEquivalent hlp rfl hL' hL).comp_left _
    · exact (IsAssociatedFunctor.areNaturallyEquivalent hrp rfl hR' hR).comp_left _
    · exact (IsAssociatedFunctor.areNaturallyEquivalent hp rfl (hc' fun _ => i) (hc i)).comp_left _

end Entries

variable {A M N : SSet.{w + 1}} {p : A ⟶ NDelta.{w + 1} 1} {r : M ⟶ A} {l : N ⟶ A}

/-- **The tensor product `M ⊗ Aⁿ ⊗ N`** of presentable infinity-categories: the functors out of it
that preserve small colimits are the functors on families over `[n]` that preserve colimits in each
variable. It is presentable, and stable if `N` is. -/
theorem exists_isUniversalIn (hr : IsLeftTensored (reversedMonoidal p) r) (hl : IsLeftTensored p l)
    (hA : ∃ _ : Quasicategory (deltaUnderlying 1 p : SSet.{w + 1}),
      IsPresentable.{w} (deltaUnderlying 1 p : SSet.{w + 1}))
    (hM : ∃ _ : Quasicategory (tensoredUnderlying p r : SSet.{w + 1}),
      IsPresentable.{w} (tensoredUnderlying p r : SSet.{w + 1}))
    (hN : ∃ _ : Quasicategory (tensoredUnderlying p l : SSet.{w + 1}),
      IsPresentable.{w} (tensoredUnderlying p l : SSet.{w + 1})) (n : ℕ) :
    ∃ (Z : SSet.{w + 1})
      (g : (fibre (barToBase p r l) (NDelta.pt fun _ : Fin 1 => ⦋n⦌) : SSet.{w + 1}) ⟶ Z),
      (∃ _ : Quasicategory Z, IsPresentable.{w} Z) ∧
        (SSet.IsStableCategory (tensoredUnderlying p l : SSet.{w + 1}) → SSet.IsStableCategory Z) ∧
          IsUniversalIn.{w} IsCocompleteCategory.{w}
            (fun E F => PreservesColimitsInEachEntry.{w} p r l n (E := E) F) g := by
  have hpc := hl.isDeltaMonoidal.isCoCartesianFibration
  have hrp := FurtherTheory.RightTensored.isCoCartesianFibration hr
  have hlp := hl.isCoCartesianFibration
  have := hpc.1
  have := hrp.1
  have := hlp.1
  obtain ⟨R, hR⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hrp
    (FurtherTheory.StableRelativeTensor.vertexEdge.{w + 1} n 0)
  obtain ⟨L, hL⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hlp
    (FurtherTheory.StableRelativeTensor.vertexEdge.{w + 1} n (Fin.last n))
  choose c hc using fun i : Fin n =>
    IsAssociatedFunctor.exists_of_isCoCartesianFibration hpc (cellEdgeAt.{w + 1} n i)
  obtain ⟨hAq, hA⟩ := hA
  obtain ⟨hMq, hM⟩ := hM
  obtain ⟨hNq, hN⟩ := hN
  have hq : ∀ i, Quasicategory (entryCategory p r l n i) := fun i => by
    obtain _ | _ | i := i
    exacts [hNq, hMq, hAq]
  have hX : ∀ i, IsPresentable.{w} (entryCategory p r l n i) := fun i => by
    obtain _ | _ | i := i
    exacts [hN, hM, hA]
  let X : Option (Option (Fin n)) → PresentableObj.{w, w + 1} := fun i =>
    ⟨entryCategory p r l n i, hq i, hX i⟩
  have hS := isEquivalence_entries hr hl hR hc hL
  obtain ⟨T', g', hg'⟩ := exists_isUniversalMultilinear_of_nonempty
    hasUniversalBilinearMaps.{w, w + 1} (Option (Fin n)) fun a => X (some a)
  obtain ⟨T, b, hb⟩ := hasUniversalBilinearMaps.{w, w + 1} (X none) T'
  obtain ⟨g, hg⟩ := exists_isUniversalMultilinear_of_bilinear X T' g' hg' b hb
  refine ⟨T.carrier, piSSetLift (entry R c L) ≫ g, ⟨inferInstance, T.isPresentable⟩,
    fun hNs => isStableCategory_of_tensor hN hNs T.isPresentable
      (isPresentableTensorProduct_of_universal T b hb).braiding_comp,
    ⟨inferInstance, T.isPresentable.1⟩, fun E hE => ?_⟩
  obtain ⟨hEq, hE⟩ := id hE
  exact isEquivalenceBetween_pre_comp (isEquivalenceBetween_of_isUniversalMultilinear hg
      fun K hK => hasColimitsOfShape_of_isCocomplete hE hK)
    (isEquivalenceBetween_pre hS (c := fun F => PreservesColimitsSeparately.{w} F)
      (fun F => (preservesColimitsSeparately_iff hS F).trans
        (preservesColimitsInEachEntry_iff_entry hpc hrp hlp hR hc hL _).symm) fun e h => h.congr e)

end InfinityCat.BarExistence
