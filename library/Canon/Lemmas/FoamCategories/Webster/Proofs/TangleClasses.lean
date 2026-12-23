import Canon.Lemmas.FoamCategories.Webster.Proofs.DrawnTangles

/-!
# Tangles are isotopy classes of ribbon tangles in space

The tangles between two rows of coloured ends, `FoamCat.Webster.Tangle obj r s`, are the isotopy
classes of the oriented, coloured ribbon tangles in `ℝ² × [0, 1]` with these ends. Tangles are
composed by stacking, and a diagram draws the class of the ribbon tangle that it draws in space.

## Main results

* `FoamCat.Webster.exists_isotopyClasses_equiv_tangle`: the bijections.
-/

open CategoryTheory RibbonDiagramB TangleStacking ComparisonTheorems.RibbonTangleFunctor

noncomputable section

universe v u w

namespace FoamCat.Webster

variable {V : Type u} {P : Type w} {obj : P → V} {n m p : ℕ} {r : Fin n → P × Bool}
  {s : Fin m → P × Bool} {t : Fin p → P × Bool}

/-! ### Ribbon tangles between rows -/

/-- The word of a row of ribbon graphs is the list of its ends, with the opposite directions. -/
theorem map_reverseLetter_rowList (r : Fin n → P × Bool) :
    (rowList obj r).map reverseLetter = word (rowObj obj r) :=
  (word_listRow _).symm

/-- The ribbon tangles in space with the ends of two rows, and with objects as colours. -/
abbrev Between (obj : P → V) (r : Fin n → P × Bool) (s : Fin m → P × Bool) : Type u :=
  {K : RibbonTangle V // K.source = rowList obj r ∧ K.target = rowList obj s}

/-- The class of a ribbon tangle after all its ribbons are reversed. -/
def Between.hom (K : Between obj r s) :
    @Quiver.Hom (TangObjCS V) _ (word (rowObj obj r)) (word (rowObj obj s)) :=
  TangHomCS.mk ⟨reverse K.1, (congrArg (List.map reverseLetter) K.2.1).trans
    (map_reverseLetter_rowList r), (congrArg (List.map reverseLetter) K.2.2).trans
    (map_reverseLetter_rowList s)⟩

/-- Ribbon tangles have the same class exactly when they are isotopic. -/
theorem Between.hom_eq_iff {K K' : Between obj r s} : K.hom = K'.hom ↔ K.1.Isotopic K'.1 :=
  (TangHomCS.mk_eq_mk_iff _ _).trans (isotopicCS_iff_isotopic.trans reverse_isotopic_iff)

/-- Every class is that of a ribbon tangle after all its ribbons are reversed. -/
theorem Between.exists_hom_eq
    (f : @Quiver.Hom (TangObjCS V) _ (word (rowObj obj r)) (word (rowObj obj s))) :
    ∃ K : Between obj r s, K.hom = f := by
  obtain ⟨K, rfl⟩ := TangHomCS.exists_mk f
  refine ⟨⟨reverse K.1, ?_, ?_⟩, (TangHomCS.mk_eq_mk_iff _ _).2
    (isotopicCS_of_isotopic (reverse_reverse_isotopic K.1))⟩
  · exact ((congrArg (List.map reverseLetter) K.2.1).trans (congrArg (List.map reverseLetter)
      (map_reverseLetter_rowList r).symm)).trans (map_reverseLetter_map _)
  · exact ((congrArg (List.map reverseLetter) K.2.2).trans (congrArg (List.map reverseLetter)
      (map_reverseLetter_rowList s).symm)).trans (map_reverseLetter_map _)

/-- The class of a stacked tangle is the composite of the classes. -/
theorem Between.hom_comp {K : Between obj r s} {L : Between obj s t} {M : Between obj r t}
    (h : K.1.IsStacking L.1 M.1) : K.hom ≫ L.hom = M.hom := by
  unfold Between.hom
  exact TangHomCS.mk_comp (x := word (rowObj obj r)) (y := word (rowObj obj s))
    (z := word (rowObj obj t)) ⟨reverse K.1, _⟩ ⟨reverse L.1, _⟩ ⟨reverse M.1, _⟩
    (isStacking_reverse h)

/-! ### Readings -/

variable [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]

/-- Every ribbon tangle between two rows is read as a tangle. -/
theorem Between.exists_reads (K : Between obj r s) : ∃ f : Tangle obj r s, Reads K.hom f.1 := by
  obtain ⟨E, hE, hR⟩ := exists_isReadAs (K := reverse K.1) (X := rowObj obj r) (Y := rowObj obj s)
    ((congrArg (List.map reverseLetter) K.2.1).trans (map_reverseLetter_rowList r))
    ((congrArg (List.map reverseLetter) K.2.2).trans (map_reverseLetter_rowList s))
  exact ⟨⟨GraphCat.homMk E, E, hE, rfl⟩, _, E, hR, rfl, rfl⟩

/-- Every tangle is read from a ribbon tangle between the two rows. -/
theorem exists_reads_hom (f : Tangle obj r s) : ∃ K : Between obj r s, Reads K.hom f.1 := by
  obtain ⟨f, E, hE, rfl⟩ := f
  obtain ⟨g, hg⟩ := exists_reads (x := word (rowObj obj r)) (y := word (rowObj obj s)) rfl rfl hE
  obtain ⟨K, rfl⟩ := Between.exists_hom_eq g
  exact ⟨K, hg⟩

/-- **The tangles between two rows are the isotopy classes of ribbon tangles in space with these
ends**. They are composed by stacking, and a diagram draws a tangle exactly when this is the class
of the ribbon tangle that the diagram draws in space. -/
theorem exists_isotopyClasses_equiv_tangle (obj : P → V) :
    ∃ e : ∀ {n m : ℕ} (r : Fin n → P × Bool) (s : Fin m → P × Bool), Quot (fun K K' :
        {K : RibbonTangle V // K.source = rowList obj r ∧ K.target = rowList obj s} =>
          K.1.Isotopic K'.1) ≃ Tangle obj r s,
      (∀ {n m p : ℕ} {r : Fin n → P × Bool} {s : Fin m → P × Bool} {t : Fin p → P × Bool} K L M,
        K.1.IsStacking L.1 M.1 →
          (e r t (Quot.mk _ M)).1 = (e r s (Quot.mk _ K)).1 ≫ (e s t (Quot.mk _ L)).1) ∧
      ∀ {n m : ℕ} {r : Fin n → P × Bool} {s : Fin m → P × Bool} (T : Diagram r s) K hK,
        T.DrawsRibbon K → ∀ f, T.Draws obj f ↔ e r s (Quot.mk _ ⟨recolour obj K, hK⟩) = f := by
  choose F hF using fun (n m : ℕ) (r : Fin n → P × Bool) (s : Fin m → P × Bool)
    (K : Between obj r s) => K.exists_reads
  have key {n m : ℕ} {r : Fin n → P × Bool} {s : Fin m → P × Bool} (K K' : Between obj r s) :
      F n m r s K = F n m r s K' ↔ K.1.Isotopic K'.1 :=
    Subtype.ext_iff.trans ((Reads.eq_iff (hF _ _ _ _ K) (hF _ _ _ _ K')).symm.trans
      Between.hom_eq_iff)
  refine ⟨fun {n m} r s => Equiv.ofBijective (Quot.lift (F n m r s) fun K K' => (key K K').2)
    ⟨?_, fun f => ?_⟩, fun K L M h => ?_, fun T K hK h f => ?_⟩
  · rintro ⟨K⟩ ⟨K'⟩ h
    exact Quot.sound ((key K K').1 h)
  · obtain ⟨K, hK⟩ := exists_reads_hom f
    exact ⟨Quot.mk _ K, Subtype.ext ((Reads.eq_iff (hF _ _ _ _ K) hK).1 rfl)⟩
  · exact (Reads.eq_iff (hF _ _ _ _ M) ((hF _ _ _ _ K).comp (hF _ _ _ _ L))).1
      (Between.hom_comp h).symm
  · have hT := (Reads.eq_iff (h.reads (obj := obj) _) (hF _ _ _ _ ⟨recolour obj K, hK⟩)).1 rfl
    exact (Eq.congr_left hT).trans Subtype.ext_iff.symm

end FoamCat.Webster

end
