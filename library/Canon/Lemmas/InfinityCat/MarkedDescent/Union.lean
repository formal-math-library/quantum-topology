import Canon.Lemmas.InfinityCat.MarkedSubcomplexExtension
import Mathlib.Order.SetNotation
import Mathlib.Order.Zorn
import Mathlib.SetTheory.Cardinal.Order
import Mathlib.SetTheory.Cardinal.Regular

/-!
# Extension to a directed union

If coCartesian sections extend from `P` to every member of a monotone family indexed by a
well-order, they extend from `P` to the union.  It follows for families indexed by the finite
subsets of any type, ordered by inclusion.

## Main results

* `InfinityCat.MarkedPair.Extends.sup_iSup_of_wellOrder`.
* `InfinityCat.MarkedPair.Extends.iSup_finset`.
-/

universe u w

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat.MarkedPair.Extends

variable {X S C : SSet.{u}} {p : X ⟶ S} {v : C ⟶ S} {P : C.Subcomplex}

/-- Membership in the union of `P` and some members of a family. -/
theorem mem_sup_biSup {ι : Type w} {Q : ι → C.Subcomplex} {D : Set ι} {Δ : SimplexCategoryᵒᵖ}
    {x : C.obj Δ} :
    x ∈ (P ⊔ ⨆ i ∈ D, Q i : C.Subcomplex).obj Δ ↔ x ∈ P.obj Δ ∨ ∃ i ∈ D, x ∈ (Q i).obj Δ := by
  simp [Subfunctor.max_obj, Subfunctor.iSup_obj]

/-- Extension to a union of a well-ordered family from extension at each of its stages. -/
theorem of_steps {ι : Type w} [LinearOrder ι] [WellFoundedLT ι] (Q : ι → C.Subcomplex)
    (E : Set ι)
    (hstep : ∀ a ∈ E, Extends p v (P ⊔ ⨆ i ∈ E ∩ Set.Iio a, Q i)
      (P ⊔ ⨆ i ∈ E ∩ Set.Iic a, Q i)) :
    Extends p v P (P ⊔ ⨆ i ∈ E, Q i) := by
  classical
  refine ⟨le_sup_left, fun T T' f hf => ?_⟩
  let R : Set ι → C.Subcomplex := fun D => P ⊔ ⨆ i ∈ D, Q i
  have hR : ∀ {D D' : Set ι}, D ⊆ D' → R D ≤ R D' := fun h Δ x hx =>
    mem_sup_biSup.2 ((mem_sup_biSup.1 hx).imp id fun ⟨i, hi, hx⟩ => ⟨i, h hi, hx⟩)
  let Good : (Σ D : Set ι, (over T (R D) : SSet.{u}) ⟶ X) → Prop := fun z =>
    z.1 ⊆ E ∧ (∀ i j, i ∈ E → i ≤ j → j ∈ z.1 → i ∈ z.1) ∧ IsMarkedOver p v z.2 ∧
      ∀ Δ (x : (C ⊗ T).obj Δ) (h : x ∈ (over T (R z.1)).obj Δ)
        (h' : x ∈ (rim P (R E) T').obj Δ), z.2.app Δ ⟨x, h⟩ = f.app Δ ⟨x, h'⟩
  let r : {z // Good z} → {z // Good z} → Prop := fun a b =>
    a.1.1 ⊆ b.1.1 ∧ ∀ Δ (x : (C ⊗ T).obj Δ) (h : x ∈ (over T (R a.1.1)).obj Δ)
      (h' : x ∈ (over T (R b.1.1)).obj Δ), a.1.2.app Δ ⟨x, h⟩ = b.1.2.app Δ ⟨x, h'⟩
  have hPR : over T (R ∅) ≤ rim P (R E) T' := fun Δ x hx => by
    have h : x.1 ∈ P.obj Δ := (mem_sup_biSup.1 hx).resolve_right fun ⟨i, hi, _⟩ => hi
    exact mem_rim.2 ⟨mem_sup_biSup.2 (Or.inl h), Or.inr h⟩
  have hne : Nonempty {z // Good z} := ⟨⟨⟨∅, Subcomplex.homOfLE hPR ≫ f⟩, Set.empty_subset E,
    fun i j _ _ hj => hj.elim, hf.of_le _, fun Δ x h h' => rfl⟩⟩
  obtain ⟨⟨⟨D, F⟩, hDE, hDlow, hF, hFf⟩, hmax⟩ := exists_maximal_of_nonempty_chains_bounded (r := r)
    (fun c hc hcne => by
      have hcomp : ∀ a ∈ c, ∀ b ∈ c, ∀ Δ (x : (C ⊗ T).obj Δ)
          (h : x ∈ (over T (R a.1.1)).obj Δ) (h' : x ∈ (over T (R b.1.1)).obj Δ),
          a.1.2.app Δ ⟨x, h⟩ = b.1.2.app Δ ⟨x, h'⟩ := fun a ha b hb Δ x h h' => by
        by_cases hab : a = b
        · subst hab; rfl
        rcases hc ha hb hab with hr | hr
        · exact hr.2 Δ x h h'
        · exact (hr.2 Δ x h' h).symm
      obtain ⟨k, hk⟩ := exists_desc_iSup (fun a : c => over T (R a.1.1.1)) (fun a => a.1.1.2)
        fun a b => hcomp a.1 a.2 b.1 b.2
      let U : Set ι := {i | ∃ a ∈ c, i ∈ a.1.1}
      have hU : over T (R U) ≤ ⨆ a : c, over T (R a.1.1.1) := fun Δ x hx => by
        simp only [Subfunctor.iSup_obj, Set.mem_iUnion]
        rcases mem_sup_biSup.1 hx with hP | ⟨i, ⟨a, ha, hia⟩, hx⟩
        · obtain ⟨a, ha⟩ := hcne
          exact ⟨⟨a, ha⟩, mem_sup_biSup.2 (Or.inl hP)⟩
        · exact ⟨⟨a, ha⟩, mem_sup_biSup.2 (Or.inr ⟨i, hia, hx⟩)⟩
      have hmem : ∀ {Δ} (x : (over T (R U) : SSet.{u}).obj Δ),
          ∃ a : c, x.1 ∈ (over T (R a.1.1.1)).obj Δ := fun {Δ} x => by
        have h := hU Δ x.2
        simp only [Subfunctor.iSup_obj, Set.mem_iUnion] at h
        exact h
      refine ⟨⟨⟨U, Subcomplex.homOfLE hU ≫ k⟩, fun i ⟨a, ha, hia⟩ => a.2.1 hia,
        fun i j hi hij ⟨a, ha, hja⟩ => ⟨a, ha, a.2.2.1 i j hi hij hja⟩, ⟨?_, fun e he => ?_⟩,
        fun Δ x h h' => ?_⟩, fun a ha => ⟨fun i hi => ⟨a, ha, hi⟩, fun Δ x h h' => ?_⟩⟩
      · ext Δ x
        obtain ⟨a, ha⟩ := hmem x
        exact (congrArg (p.app Δ) (hk a Δ x.1 ha (hU Δ x.2))).trans
          (a.1.2.2.2.1.app_eq ⟨x.1, ha⟩)
      · obtain ⟨a, ha⟩ := hmem e
        exact (congrArg (IsCoCartesianEdge p) (hk a _ e.1 ha (hU _ e.2))).mpr
          (a.1.2.2.2.1.edge ⟨e.1, ha⟩ he)
      · obtain ⟨a, ha⟩ := hmem ⟨x, h⟩
        exact (hk a Δ x ha (hU Δ h)).trans (a.1.2.2.2.2 Δ x ha h')
      · exact (hk ⟨a, ha⟩ Δ x h (hU Δ h')).symm)
    (fun {a b c} hab hbc => ⟨hab.1.trans hbc.1, fun Δ x h h' =>
      (hab.2 Δ x h (hR hab.1 _ h)).trans (hbc.2 Δ x (hR hab.1 _ h) h')⟩)
  have hDEeq : D = E := by
    by_contra hne
    obtain ⟨a, ⟨ha, haD⟩, hamin⟩ := wellFounded_lt.has_min (E \ D)
      (Set.nonempty_of_ssubset (hDE.ssubset_of_ne hne))
    have hD : D = E ∩ Set.Iio a := by
      ext i
      refine ⟨fun hi => ⟨hDE hi, lt_of_not_ge fun h => haD (hDlow a i ha h hi)⟩, fun hi => ?_⟩
      by_contra h
      exact hamin i ⟨hi.1, h⟩ hi.2
    subst hD
    let D' : Set ι := E ∩ Set.Iic a
    have hle : R (E ∩ Set.Iio a) ≤ R D' := hR fun i hi => ⟨hi.1, (le_of_lt hi.2 : i ≤ a)⟩
    have hrim : rim P (R D') T' ≤ rim P (R E) T' := fun Δ x hx =>
      ⟨hR (fun i hi => hi.1) _ hx.1, hx.2⟩
    obtain ⟨k, hk, hkF, hkf⟩ := hF.exists_glue (hf.of_le hrim) fun Δ x hx hx' =>
      hFf Δ x hx (hrim _ hx')
    have hcover : rim (R (E ∩ Set.Iio a)) (R D') T' ≤
        over T (R (E ∩ Set.Iio a)) ⊔ rim P (R D') T' := fun Δ x hx => by
      rcases (mem_rim.1 hx).2 with h | h
      · exact Or.inr (mem_rim.2 ⟨hx.1, Or.inl h⟩)
      · exact Or.inl h
    obtain ⟨G, hG, hGk⟩ := (hstep a ha).2 T T' _ (hk.of_le hcover)
    have h := hmax ⟨⟨D', G⟩, fun i hi => hi.1, fun i j hi hij hj => ⟨hi, hij.trans hj.2⟩, hG,
      fun Δ x h h' => ?_⟩ ⟨fun i hi => ⟨hi.1, (le_of_lt hi.2 : i ≤ a)⟩, fun Δ x h h' => ?_⟩
    · exact lt_irrefl a (h.1 ⟨ha, le_refl a⟩).2
    · have hx : x ∈ (rim (R (E ∩ Set.Iio a)) (R D') T').obj Δ :=
        mem_rim.2 ⟨h, (mem_rim.1 h').2.imp id fun hP => mem_sup_biSup.2 (Or.inl hP)⟩
      exact (hGk Δ x hx).trans (hkf Δ x (mem_rim.2 ⟨h, (mem_rim.1 h').2⟩))
    · have hx : x ∈ (rim (R (E ∩ Set.Iio a)) (R D') T').obj Δ := mem_rim.2 ⟨h', Or.inr h⟩
      exact ((hGk Δ x hx).trans (hkF Δ x h)).symm
  subst hDEeq
  exact ⟨F, hF, fun Δ x hx => hFf Δ x hx.1 hx⟩

variable [Quasicategory S] (hp : IsCoCartesianFibration p)
include hp

/-- **Extension to the union of a well-ordered monotone family.** -/
theorem sup_iSup_of_wellOrder {ι : Type w} [LinearOrder ι] [WellFoundedLT ι]
    (Q : ι → C.Subcomplex) (hQ : Monotone Q) (h : ∀ i, Extends p v P (Q i)) :
    Extends p v P (P ⊔ ⨆ i, Q i) := by
  have hseg : ∀ (a : ι), P ⊔ ⨆ i ∈ Set.univ ∩ Set.Iic a, Q i = Q a := fun a =>
    le_antisymm (sup_le (h a).le (iSup₂_le fun i hi => hQ hi.2))
      (le_sup_of_le_right (le_biSup Q ⟨trivial, le_refl a⟩))
  have key : ∀ a, Extends p v P (P ⊔ ⨆ i ∈ Set.univ ∩ Set.Iio a, Q i) := fun a => by
      refine wellFounded_lt.induction (C := fun a =>
        Extends p v P (P ⊔ ⨆ i ∈ Set.univ ∩ Set.Iio a, Q i)) a fun a ih => ?_
      refine of_steps Q _ fun b hb => ?_
      have hlo : (Set.univ ∩ Set.Iio a) ∩ Set.Iio b = Set.univ ∩ Set.Iio b := by
        ext i
        exact ⟨fun hi => ⟨trivial, hi.2⟩, fun hi => ⟨⟨trivial, lt_trans hi.2 hb.2⟩, hi.2⟩⟩
      have hhi : (Set.univ ∩ Set.Iio a) ∩ Set.Iic b = Set.univ ∩ Set.Iic b := by
        ext i
        exact ⟨fun hi => ⟨trivial, hi.2⟩, fun hi => ⟨⟨trivial, lt_of_le_of_lt hi.2 hb.2⟩, hi.2⟩⟩
      rw [hlo, hhi, hseg]
      refine Extends.cancel hp (ih b hb.2) (h b) ?_
      exact sup_le (h b).le (iSup₂_le fun i hi => hQ hi.2.le)
  have := of_steps Q Set.univ fun b _ => by
    rw [hseg]
    exact Extends.cancel hp (key b) (h b) (sup_le (h b).le (iSup₂_le fun i hi => hQ hi.2.le))
  rwa [iSup_univ] at this

open Cardinal in
/-- **Extension to the union over finite subsets.** If sections extend from `P` to the member of
every finite subset, they extend to the union. -/
theorem iSup_finset {ι : Type w} (Q : Finset ι → C.Subcomplex) (hQ : Monotone Q)
    (h : ∀ F, Extends p v P (Q F)) : Extends p v P (⨆ F, Q F) := by
  classical
  suffices key : ∀ A : Set ι, Extends p v P (P ⊔ ⨆ F ∈ {F : Finset ι | ↑F ⊆ A}, Q F) by
    have h' := key Set.univ
    rw [show {F : Finset ι | ↑F ⊆ (Set.univ : Set ι)} = Set.univ from
      Set.eq_univ_of_forall fun F => Set.subset_univ _, iSup_univ,
      sup_eq_right.2 ((h ∅).le.trans (le_iSup Q ∅))] at h'
    exact h'
  intro A
  induction hA : Cardinal.mk A using WellFoundedLT.induction generalizing A with
  | _ κ ih =>
  rcases A.finite_or_infinite with hfin | hinf
  · have e : P ⊔ ⨆ F ∈ {F : Finset ι | ↑F ⊆ A}, Q F = Q hfin.toFinset :=
      le_antisymm (sup_le (h _).le (iSup₂_le fun F hF => hQ fun i hi =>
        hfin.mem_toFinset.2 (hF hi)))
        (le_sup_of_le_right (le_biSup Q (show hfin.toFinset ∈ {F : Finset ι | ↑F ⊆ A} from
          fun i hi => hfin.mem_toFinset.1 hi)))
    rw [e]
    exact h _
  · -- a well-order of `A` with segments of smaller cardinality
    obtain ⟨hlin, hwf, hord⟩ := Cardinal.exists_ord_eq_type_lt A
    have : IsWellOrder A (· < ·) := { }
    let R : A → C.Subcomplex := fun a =>
      P ⊔ ⨆ F ∈ {F : Finset ι | ↑F ⊆ Subtype.val '' Set.Iio a}, Q F
    have hlt : ∀ a : A, mk (Subtype.val '' Set.Iio a : Set ι) < κ := fun a => by
      rw [mk_image_eq Subtype.val_injective, ← hA]
      exact (Ordinal.card_typein (r := (· < ·)) a).symm.trans_lt (card_typein_lt a hord)
    have hR := sup_iSup_of_wellOrder hp R
      (fun a b hab => sup_le_sup_left (biSup_mono fun F hF =>
        hF.trans (Set.image_mono (Set.Iio_subset_Iio hab))) P)
      (fun a => ih _ (hlt a) _ rfl)
    have : NoMaxOrder A := by
      have : Infinite A := hinf.to_subtype
      refine ⟨fun a => ?_⟩
      by_contra hmax
      push Not at hmax
      have hcard : mk (Set.Iio a) < mk A :=
        (Ordinal.card_typein (r := (· < ·)) a).symm.trans_lt (card_typein_lt a hord)
      have hcov : (Set.univ : Set A) ⊆ insert a (Set.Iio a) := fun b _ =>
        (hmax b).eq_or_lt
      have : mk A ≤ mk (Set.Iio a) + 1 := by
        rw [← mk_univ]
        exact (mk_le_mk_of_subset hcov).trans mk_insert_le
      exact absurd this (not_le.2 (add_lt_of_lt (aleph0_le_mk A) hcard
        (one_lt_aleph0.trans_le (aleph0_le_mk A))))
    have e : P ⊔ ⨆ a, R a = P ⊔ ⨆ F ∈ {F : Finset ι | ↑F ⊆ A}, Q F := by
      refine le_antisymm (sup_le le_sup_left (iSup_le fun a => sup_le le_sup_left ?_))
        (sup_le le_sup_left (iSup₂_le fun F hF => ?_))
      · refine le_sup_of_le_right (biSup_mono fun F hF i hi => ?_)
        obtain ⟨b, -, rfl⟩ := hF hi
        exact b.2
      · obtain ⟨a, ha⟩ : ∃ a : A, ∀ b : A, b.1 ∈ F → b < a := by
          have hf := (F.finite_toSet.preimage (Subtype.val_injective.injOn (s :=
            (Subtype.val : A → ι) ⁻¹' (↑F : Set ι))))
          have : Nonempty A := hinf.nonempty.to_subtype
          obtain ⟨a, ha⟩ := hf.exists_le
          obtain ⟨a', ha'⟩ := exists_gt a
          exact ⟨a', fun b hb => (ha b hb).trans_lt ha'⟩
        exact le_sup_of_le_right (le_trans (le_sup_of_le_right (le_biSup Q
          (show F ∈ {F : Finset ι | ↑F ⊆ Subtype.val '' Set.Iio a} from
            fun i hi => ⟨⟨i, hF hi⟩, ha _ hi, rfl⟩))) (le_iSup R a))
    rw [← e]
    exact hR

end InfinityCat.MarkedPair.Extends
