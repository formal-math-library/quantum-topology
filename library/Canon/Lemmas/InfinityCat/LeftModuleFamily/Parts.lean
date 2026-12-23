import Canon.Lemmas.FurtherNotions.SelfModule.Segal

/-!
# Splitting off the added steps

In a symmetric monoidal infinity-category inert maps of pointed sets that keep complementary sets
of points split a fibre as a product.  So in a module the fibre over a set with added steps is the
product of the fibre over the steps and of the objects of `q` over the set.

## Main results

* `InfinityCat.IsSymmetricMonoidal.isEquivalence_lift_of_complementary`
* `InfinityCat.IsCommutativeModule.isEquivalence_steps`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

variable {V M : SSet.{u}} {q : V ⟶ NFin.{u}}

/-- Inert maps that keep complementary sets of points split a fibre as a product. -/
theorem IsSymmetricMonoidal.isEquivalence_lift_of_complementary (hq : IsSymmetricMonoidal q)
    {N m k : ℕ} {α : FinPtd.of.{u} N ⟶ FinPtd.of m} {β : FinPtd.of.{u} N ⟶ FinPtd.of k}
    (hα : FinPtd.IsInert α) (hβ : FinPtd.IsInert β) (hαβ : ∀ j, α j = none ↔ β j ≠ none)
    {F : (fibre q (NFin.pt N) : SSet.{u}) ⟶ fibre q (NFin.pt m)}
    {G : (fibre q (NFin.pt N) : SSet.{u}) ⟶ fibre q (NFin.pt k)}
    (hF : IsAssociatedFunctor q (nerve.edgeMk α) F)
    (hG : IsAssociatedFunctor q (nerve.edgeMk β) G) : IsEquivalence (lift F G) := by
  let card (c : ULift.{u} Bool) : ℕ := bif c.down then k else m
  let γ (c : ULift.{u} Bool) : FinPtd.of.{u} N ⟶ FinPtd.of (card c) :=
    c.down.rec (motive := fun b => FinPtd.of.{u} N ⟶ FinPtd.of (bif b then k else m)) α β
  let P (c : ULift.{u} Bool) : SSet.{u} := fibre q (NFin.pt (card c))
  let H (c : ULift.{u} Bool) : (fibre q (NFin.pt N) : SSet.{u}) ⟶ P c :=
    c.down.rec (motive := fun b => (fibre q (NFin.pt N) : SSet.{u}) ⟶
      fibre q (NFin.pt (bif b then k else m))) F G
  have hE := isEquivalence_pi_lift_of_partition (p := q) (α := γ) (G := H)
    (by rintro ⟨_ | _⟩; exacts [hα, hβ])
    (fun j => by
      by_cases hj : β j = none
      · exact ⟨⟨false⟩, fun h => (hαβ j).1 h hj, by
          rintro ⟨_ | _⟩ hc
          exacts [rfl, absurd hj hc]⟩
      · exact ⟨⟨true⟩, hj, by
          rintro ⟨_ | _⟩ hc
          exacts [absurd ((hαβ j).2 hj) hc, rfl]⟩)
    (by rintro ⟨_ | _⟩; exacts [hF, hG])
  let split : ∏ᶜ P ⟶ (fibre q (NFin.pt m) : SSet.{u}) ⊗ (fibre q (NFin.pt k) : SSet.{u}) :=
    lift (Pi.π P ⟨false⟩) (Pi.π P ⟨true⟩)
  let merge : (fibre q (NFin.pt m) : SSet.{u}) ⊗ (fibre q (NFin.pt k) : SSet.{u}) ⟶ ∏ᶜ P :=
    Pi.lift fun c => c.down.rec (motive := fun b => _ ⟶ (fibre q (NFin.pt (bif b then k else m)) :
      SSet.{u})) (fst _ _) (snd _ _)
  have : IsIso split := by
    refine ⟨merge, Pi.hom_ext _ _ ?_, CartesianMonoidalCategory.hom_ext _ _ ?_ ?_⟩
    · rintro ⟨_ | _⟩
      · exact (Category.assoc _ _ _).trans ((congrArg (split ≫ ·) (Pi.lift_π _ _)).trans
          ((lift_fst _ _).trans (Category.id_comp _).symm))
      · exact (Category.assoc _ _ _).trans ((congrArg (split ≫ ·) (Pi.lift_π _ _)).trans
          ((lift_snd _ _).trans (Category.id_comp _).symm))
    · simp [split, merge]
    · simp [split, merge]
  have := hE.2.1
  have hs : Pi.lift H ≫ split = lift F G :=
    CartesianMonoidalCategory.hom_ext _ _
      ((Category.assoc _ _ _).trans ((congrArg (Pi.lift H ≫ ·) (lift_fst _ _)).trans
        ((Pi.lift_π H ⟨false⟩).trans (lift_fst F G).symm)))
      ((Category.assoc _ _ _).trans ((congrArg (Pi.lift H ≫ ·) (lift_snd _ _)).trans
        ((Pi.lift_π H ⟨true⟩).trans (lift_snd F G).symm)))
  exact hs ▸ hE.comp (isEquivalence_of_isIso split)

/-- The map of sets with a marked point that forgets the first part of a disjoint union. -/
def MarkedFin.forgetFirst (n k : ℕ) :
    MarkedFin.of.{u} (ι := Unit) (n + k) ⟶ MarkedFin.of (0 + k) :=
  (MarkedFin.sumInto.{u} ()).map (X := (MarkedFin.of.{u} n, MarkedFin.of.{u} k))
    (Y := (MarkedFin.of.{u} 0, MarkedFin.of.{u} k)) (fun _ => MarkedPos.base, 𝟙 _)

/-- Forgetting the first part and then all points forgets all points. -/
theorem MarkedFin.forgetFirst_comp_forget (n k : ℕ) :
    MarkedFin.forgetFirst.{u} n k ≫
        (fun _ => MarkedPos.base : MarkedFin.of.{u} (ι := Unit) (0 + k) ⟶ MarkedFin.of 0) =
      fun _ => MarkedPos.base := by
  funext i
  change (MarkedPos.sumMap _ _ _ i).bind _ = _
  induction i using Fin.addCases with
  | left i => simp [MarkedPos.sumMap, MarkedPos.bind, MarkedPos.mapElem]
  | right i =>
    simp only [MarkedPos.sumMap, Fin.addCases_right]
    rfl

/-- Keeping the first part of a disjoint union is inert. -/
theorem FinPtd.isInert_fstPart (n k : ℕ) :
    FinPtd.IsInert (MarkedPos.fstPart n k : FinPtd.of.{u} (n + k) ⟶ FinPtd.of n) := fun z => by
  refine ⟨Fin.castAdd k z, Fin.addCases_left z, fun j hj => ?_⟩
  induction j using Fin.addCases with
  | left i => exact congrArg (Fin.castAdd k) (Option.some.inj ((Fin.addCases_left i).symm.trans hj))
  | right i => exact absurd ((Fin.addCases_right i).symm.trans hj) nofun

/-- Of pointed sets, forgetting the first part is keeping the second. -/
theorem MarkedFin.collapse_map_forgetFirst (n k : ℕ) (i : Fin (n + k)) :
    MarkedFin.collapse.map (MarkedFin.forgetFirst.{u} n k) i =
      (MarkedPos.sndPart n k i).map (Fin.natAdd 0) := by
  change MarkedPos.elem? (MarkedPos.sumMap _ _ _ i) = _
  induction i using Fin.addCases with
  | left i => simp [MarkedPos.sumMap, MarkedPos.sndPart, MarkedPos.mapElem, MarkedPos.elem?]
  | right i =>
    simp only [MarkedPos.sumMap, MarkedPos.sndPart, Fin.addCases_right]
    rfl

/-- Forgetting the first part of a disjoint union sends it to the marked point. -/
theorem MarkedFin.collapse_map_forgetFirst_left (n k : ℕ) (i : Fin n) :
    MarkedFin.collapse.map (MarkedFin.forgetFirst.{u} n k) (Fin.castAdd k i) = none :=
  (collapse_map_forgetFirst n k _).trans
    (congrArg (Option.map _) (Fin.addCases_left (motive := fun _ => Option (Fin k)) i))

/-- Forgetting the first part of a disjoint union keeps the second. -/
theorem MarkedFin.collapse_map_forgetFirst_right (n k : ℕ) (i : Fin k) :
    MarkedFin.collapse.map (MarkedFin.forgetFirst.{u} n k) (Fin.natAdd n i) =
      some (Fin.natAdd 0 i) :=
  (collapse_map_forgetFirst n k _).trans
    (congrArg (Option.map _) (Fin.addCases_right (motive := fun _ => Option (Fin k)) i))

/-- Forgetting the first part of a disjoint union is inert. -/
theorem MarkedFin.isInert_collapse_map_forgetFirst (n k : ℕ) :
    FinPtd.IsInert (MarkedFin.collapse.map (MarkedFin.forgetFirst.{u} n k)) := fun z => by
  obtain ⟨z, rfl⟩ : ∃ i : Fin k, Fin.natAdd 0 i = z :=
    ⟨Fin.cast (zero_add k) z, Fin.ext (Nat.zero_add _)⟩
  refine ⟨Fin.natAdd n z, collapse_map_forgetFirst_right n k z, fun j hj => ?_⟩
  induction j using Fin.addCases with
  | left i => exact absurd ((collapse_map_forgetFirst_left n k i).symm.trans hj) nofun
  | right i =>
    exact congrArg (Fin.natAdd n) (Fin.natAdd_injective _ _ (Option.some.inj
      ((collapse_map_forgetFirst_right n k i).symm.trans hj)))

/-- The two parts of a disjoint union are complementary. -/
theorem MarkedFin.fstPart_eq_none_iff (n k : ℕ) (i : Fin (n + k)) :
    MarkedPos.fstPart n k i = none ↔
      MarkedFin.collapse.map (MarkedFin.forgetFirst.{u} n k) i ≠ none := by
  induction i using Fin.addCases with
  | left i =>
    exact iff_of_false
      (fun h => nomatch (Fin.addCases_left (motive := fun _ => Option (Fin n)) i).symm.trans h)
      fun h => h (collapse_map_forgetFirst_left n k i)
  | right i =>
    exact iff_of_true (Fin.addCases_right (motive := fun _ => Option (Fin n)) i)
      fun h => nomatch (collapse_map_forgetFirst_right n k i).symm.trans h

variable {s : M ⟶ NMarked.{u} Unit} {r : M ⟶ V}

/-- **Splitting off the steps.**  The fibre of a module over a disjoint union is the product of
the objects of `q` over the first part and the fibre over the second. -/
theorem IsCommutativeModule.isEquivalence_steps (h : IsCommutativeModule q s r)
    (n k : ℕ) {P : (fibre q (NFin.pt (n + k)) : SSet.{u}) ⟶ fibre q (NFin.pt n)}
    (hP : IsAssociatedFunctor q
      (nerve.edgeMk (MarkedPos.fstPart n k : FinPtd.of.{u} (n + k) ⟶ FinPtd.of n)) P)
    {T : (fibre s (NMarked.pt (n + k)) : SSet.{u}) ⟶ fibre s (NMarked.pt (0 + k))}
    (hT : IsAssociatedFunctor s (nerve.edgeMk (MarkedFin.forgetFirst n k)) T) :
    IsEquivalence
      (lift (fibreMapOver NMarked.collapse r h.comp_eq (NMarked.pt (n + k)) ≫ P) T) := by
  have hc := h.isSymmetricMonoidal.isCoCartesianFibration
  have hs := h.isCoCartesianFibration
  have := hc.1
  have := hs.1
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve _))
  have : Quasicategory (NMarked.{u} Unit) := inferInstanceAs (Quasicategory (nerve _))
  have := fun l => quasicategory_fibre q (NFin.pt l)
  have := fun l => quasicategory_fibre s (NMarked.pt l)
  let Vn : SSet.{u} := fibre q (NFin.pt n)
  let Vk : SSet.{u} := fibre q (NFin.pt (0 + k))
  let M₀ : SSet.{u} := fibre s (NMarked.pt 0)
  obtain ⟨Q, hQ⟩ : ∃ Q : (fibre q (NFin.pt (n + k)) : SSet.{u}) ⟶ Vk, IsAssociatedFunctor q
      (nerve.edgeMk (MarkedFin.collapse.map (MarkedFin.forgetFirst.{u} n k))) Q :=
    hc.exists_isAssociatedFunctor _
  obtain ⟨U, hU, hEU⟩ := h.segal (n + k)
  obtain ⟨U', hU', hEU'⟩ := h.segal (0 + k)
  let R : ∀ l, (fibre s (NMarked.pt l) : SSet.{u}) ⟶ fibre q (NFin.pt l) :=
    fun l => fibreMapOver NMarked.collapse r h.comp_eq (NMarked.pt l)
  -- the functor of `q` under the map that forgets the first part
  have hQT : AreNaturallyEquivalent (T ≫ R (0 + k)) (R (n + k) ≫ Q) := by
    obtain ⟨g, ⟨hg, hg'⟩, hg₀, hg₁⟩ := hT
    refine FurtherNotions.areNaturallyEquivalent_of_transformation hc hQ (h := g ≫ r)
      ⟨?_, fun x => ?_⟩ ?_ ?_
    · erw [Category.assoc, h.comp_eq, reassoc_of% hg, SSet.yonedaEquiv_symm_comp]
      exact congrArg (fun z => snd _ _ ≫ SSet.yonedaEquiv.symm z) (nerveMap_app_mk₁ _ _)
    · rw [← Category.assoc _ g, SSet.yonedaEquiv_comp]
      exact h.isCoCartesianEdge_map _ (hg' x)
    · rw [reassoc_of% hg₀]
      exact (Subcomplex.lift_ι _ _).symm
    · rw [reassoc_of% hg₁]
      exact (Category.assoc _ _ _).trans
        ((congrArg (T ≫ ·) (Subcomplex.lift_ι _ _).symm).trans (Category.assoc _ _ _).symm)
  have hUT : AreNaturallyEquivalent (T ≫ U') U :=
    IsAssociatedFunctor.areNaturallyEquivalent_comp (C := MarkedFin.{u} Unit) hs
      (MarkedFin.forgetFirst_comp_forget n k) hT hU' hU
  have hsplit : IsEquivalence (lift P Q) :=
    h.isSymmetricMonoidal.isEquivalence_lift_of_complementary (FinPtd.isInert_fstPart n k)
      (MarkedFin.isInert_collapse_map_forgetFirst n k) (MarkedFin.fstPart_eq_none_iff n k) hP hQ
  have : Quasicategory (Vk ⊗ M₀) := quasicategory_tensorObj _ _
  have : Quasicategory (Vn ⊗ Vk) := quasicategory_tensorObj _ _
  have : Quasicategory ((Vn ⊗ Vk) ⊗ M₀) := quasicategory_tensorObj _ _
  have : Quasicategory (Vn ⊗ (Vk ⊗ M₀)) := quasicategory_tensorObj _ _
  have e₁ : lift (R (n + k)) U ≫ lift P Q ▷ M₀ ≫ (α_ Vn Vk M₀).hom =
      lift (R (n + k) ≫ P) (lift (R (n + k) ≫ Q) U) := by
    simp [Vn, Vk, M₀]
  have e₂ : lift (R (n + k) ≫ P) T ≫ Vn ◁ lift (R (0 + k)) U' =
      lift (R (n + k) ≫ P) (lift (T ≫ R (0 + k)) (T ≫ U')) := by
    simp [Vn, Vk, M₀]
  have hV : IsEquivalence (Vn ◁ lift (R (0 + k)) U') := by
    refine (congrArg IsEquivalence ?_).mp (IsEquivalence.iso_comp_iso (hEU'.whiskerRight Vn)
      (β_ Vn (fibre s (NMarked.pt (0 + k)) : SSet.{u})) (β_ (Vk ⊗ M₀) Vn))
    exact (BraidedCategory.braiding_naturality_right_assoc _ _ _).symm.trans
      ((congrArg (_ ≫ ·) (SymmetricCategory.symmetry _ _)).trans (Category.comp_id _))
  have htot := (hEU.comp ((hsplit.whiskerRight M₀).comp
    (isEquivalence_of_isIso (α_ Vn Vk M₀).hom))).of_areNaturallyEquivalent
      ((congrArg (AreNaturallyEquivalent · _) e₁).mpr
        ((areNaturallyEquivalent_refl _).prod_lift (hQT.symm.prod_lift hUT.symm)))
  exact hV.of_comp_right ((congrArg IsEquivalence e₂).mpr htot)

end InfinityCat
