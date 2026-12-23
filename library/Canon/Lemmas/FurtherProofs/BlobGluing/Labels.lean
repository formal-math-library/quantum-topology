/-
The labelled diagrams of a configuration as combinations of fields.
-/
import Canon.Lemmas.FurtherProofs.BlobGluing.BlobCuts
import Canon.Lemmas.FurtherProofs.BlobGluing.Twigs
import Canon.StatementNotions.PLBlobComplex

/-!
# Labelled diagrams as combinations of fields

Over a field, gluing the labels of the twigs into the field embeds the labelled diagrams of a
configuration into the combinations of fields.  The image consists of the combinations of fields
that split along the configuration and are null at all its blobs.

## Main results

* `FurtherProofs.BlobGluing.exists_labels_embedding`
-/

open PLBlob SystemOfFields Function TensorProduct DirectSum
open scoped Classical

universe w

noncomputable section

namespace FurtherProofs.BlobGluing

variable {n : ℕ} {S : SystemOfFields (n + 1)} {K : Type w} [Field K] {U : LocalRelations S K}
  {X : Manifold (n + 1)} {C : Set (S.Field X.boundary)} {Q : Finset (Blob X)}

variable (U X) in
/-- The fields on `X` and the blobs of `X`, as names of themselves. -/
abbrev ownCuts : Cuts K (Blob X) (S.Field X) := blobCuts U (Equiv.refl (Blob X))

theorem isCut_own {x : S.Field X} : (ownCuts U X).IsCut Q x ↔ S.IsCut Q x := by
  change S.IsCut (Q.map (Equiv.refl (Blob X)).toEmbedding) x ↔ _
  rw [show Q.map (Equiv.refl (Blob X)).toEmbedding = Q from Finset.map_refl]

theorem isTwigs_val : (ownCuts U X).IsTwigs Q (Subtype.val : Twig Q → Blob X) where
  injective := Subtype.val_injective
  mem t := t.2.1
  not_inside t _ hq h := t.2.not_lt hq h
  exists_eq t ht h := ⟨⟨t, minimal_iff_forall_lt.2 ⟨ht, fun _ h' hq => h _ hq h'⟩⟩, rfl⟩

instance : Finite (Twig Q) :=
  Finite.of_injective (fun t : Twig Q => (⟨t.1, t.2.1⟩ : Q)) fun _ _ h =>
    Subtype.ext (congrArg (fun q : Q => q.1) h)

instance : Fintype (Twig Q) := Fintype.ofFinite _

/-- The class of a field outside the twigs. -/
def fieldsOutside (s : Outside C Q) : Set (S.Field X) := {y | ∃ h, outside ⟨y, h⟩ = s}

/-- Fields that agree outside a twig are the same outside the twigs. -/
theorem outside_eq_of_sameOutside {x y : CutField C Q} {t : Blob X} (ht : Minimal (· ∈ Q) t)
    (h : S.SameOutside t.map x.1 y.1) : outside x = outside y :=
  Quot.sound ⟨⟨t, ht⟩, _, (replace_restrict_eq y.2.1 ht.1 h).symm⟩

/-- Changing the entries of a tuple one after the other. -/
theorem pi_induction {τ : Type*} [Finite τ] {E : τ → Type*} {P : (∀ t, E t) → Prop}
    {e₀ : ∀ t, E t} (h₀ : P e₀) (h : ∀ t e e', (∀ s ≠ t, e s = e' s) → P e → P e')
    (e : ∀ t, E t) : P e := by
  have := Fintype.ofFinite τ
  suffices ∀ A : Finset τ, P (A.piecewise e e₀) by simpa using this Finset.univ
  intro A
  induction A using Finset.induction_on with
  | empty => simpa using h₀
  | insert t A _ ih =>
    refine h t _ _ (fun s hs => ?_) ih
    rw [Finset.piecewise_insert, update_of_ne hs]

theorem range_fill_eq {x : CutField C Q}
    {f : (∀ t : Twig Q, (ownCuts U X).Inner x.1 t.1) → S.Field X}
    (hcut : ∀ e, (ownCuts U X).IsCut Q (f e))
    (hres : ∀ e, ∀ t : Twig Q, (ownCuts U X).res t.1 (f e) = e t)
    (hfx : f (fun t => ⟨(ownCuts U X).res t.1 x.1, rfl⟩) = x.1)
    (hout : ∀ (t : Twig Q) e e', (∀ s ≠ t, e s = e' s) →
      (ownCuts U X).out t.1 (f e) = (ownCuts U X).out t.1 (f e')) :
    Set.range f = fieldsOutside (outside x) := by
  have hcut' : ∀ e, S.IsCut Q (f e) := fun e => isCut_own.1 (hcut e)
  have h₀ : f (fun t => ⟨(ownCuts U X).res t.1 x.1, rfl⟩) ∈ fieldsOutside (outside x) := by
    rw [hfx]
    exact ⟨x.2, rfl⟩
  refine Set.Subset.antisymm ?_ fun y ⟨hy, h⟩ => ?_
  · rintro _ ⟨e, rfl⟩
    refine pi_induction (P := fun e => f e ∈ fieldsOutside (outside x)) h₀
      (fun t e e' hee' ⟨he, h⟩ => ?_) e
    have h1 := (outside_eq_iff (hcut' _) t.2.1).1 (hout t _ _ hee')
    exact ⟨⟨hcut' _, h1.bd_eq ▸ he.2⟩, (outside_eq_of_sameOutside t.2 h1).symm.trans h⟩
  · have key : ∀ {y y'} (t : Twig Q), S.IsCut Q y → S.IsCut Q y' → S.SameOutside t.1.map y y' →
        y ∈ Set.range f → y' ∈ Set.range f := by
      rintro _ y' t hy hy' h ⟨e, rfl⟩
      have hb : S.bd (S.restrict t.1 y') = S.bd (S.restrict t.1 x.1) :=
        (bd_restrict_eq hy hy' t.2.1 h).symm.trans ((congrArg S.bd (hres e t)).trans (e t).2)
      refine ⟨update e t ⟨S.restrict t.1 y', hb⟩, (ownCuts U X).eq_of_parts
        (Cuts.isCut_singleton (hcut _) t.2.1) (Cuts.isCut_singleton (isCut_own.2 hy') t.2.1) ?_ ?_⟩
      · rw [hres, update_self]
        rfl
      · rw [hout t _ e fun s hs => by rw [update_of_ne hs]]
        exact Quot.sound h
    have h' := Quot.eqvGen_exact h
    suffices ∀ a b : CutField C Q, Relation.EqvGen _ a b →
        (a.1 ∈ Set.range f ↔ b.1 ∈ Set.range f) from (this _ _ h').2 ⟨_, hfx⟩
    intro a b hab
    induction hab with
    | rel a b hab =>
      obtain ⟨t, e, hb⟩ := hab
      have h1 : S.SameOutside t.1.map a.1 b.1 := hb ▸ a.2.1.sameOutside_replace t.2 e
      exact ⟨key t a.2.1 b.2.1 h1, key t b.2.1 a.2.1 h1.symm⟩
    | refl a => exact Iff.rfl
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ ih ih' => exact ih.trans ih'

variable (U) in
/-- Local relations are combinations of fields with the given boundary value. -/
theorem exists_relEquiv (x : CutField C Q) (t : Twig Q) :
    ∃ δ : (ownCuts U X).innerRel x.1 t.1 ≃ₗ[K] U.relOutside (outside x) t,
      ∀ u, (δ u).1 = u.1.mapDomain Subtype.val := by
  let δ : (ownCuts U X).innerRel x.1 t.1 →ₗ[K] U.relOutside (outside x) t :=
    (Finsupp.lmapDomain K K Subtype.val).restrict fun _ h => h
  refine ⟨.ofBijective δ ⟨fun u v h => Subtype.ext (Finsupp.mapDomain_injective
    Subtype.val_injective (congrArg Subtype.val h)), fun v => ?_⟩, fun _ => rfl⟩
  have hv : v.1 = (v.1.comapDomain Subtype.val Subtype.val_injective.injOn).mapDomain Subtype.val :=
    (Finsupp.mapDomain_comapDomain _ Subtype.val_injective _ fun a ha =>
      ⟨⟨a, U.bd_eq_of_mem v.2 a ha⟩, rfl⟩).symm
  exact ⟨⟨_, Submodule.mem_comap.2 (hv ▸ v.2 :)⟩, Subtype.ext hv.symm⟩

theorem exists_summand_embedding (s : Outside C Q) :
    ∃ E : (⨂[K] t : Twig Q, U.relOutside s t) →ₗ[K] (S.Field X →₀ K), Injective E ∧
      LinearMap.range E = (ownCuts U X).labels {x | S.bd x ∈ C} Q ⊓
        Finsupp.supported K K (fieldsOutside s) ∧
      ∀ w y, E (PiTensorProduct.tprod K w) y =
        if y ∈ fieldsOutside s then ∏ t : Twig Q, (w t).1 (S.restrict t.1 y) else 0 := by
  obtain ⟨x, rfl⟩ : ∃ x : CutField C Q, outside x = s := Quot.exists_rep s
  obtain ⟨f, hcut, hres, hfx, hout⟩ :=
    (isTwigs_val (U := U) (Q := Q)).exists_fill (x := x.1) (isCut_own.2 x.2.1)
  have hrange := range_fill_eq hcut hres hfx hout
  have hinj : Injective f := fun e e' h => funext fun t => Subtype.ext (by
    rw [← hres, ← hres, h])
  choose δ hδ using fun t : Twig Q => exists_relEquiv U x t
  refine ⟨(Finsupp.lmapDomain K K f ∘ₗ productCombination.toLinearMap ∘ₗ
    PiTensorProduct.mapIncl fun t : Twig Q => (ownCuts U X).innerRel x.1 t.1) ∘ₗ
      (PiTensorProduct.congr fun t => (δ t).symm).toLinearMap, ?_, ?_, fun w y => ?_⟩
  · exact ((Finsupp.mapDomain_injective hinj).comp (productCombination.injective.comp
      (mapIncl_injective _))).comp (LinearEquiv.injective _)
  · rw [LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range _),
      isTwigs_val.range_fill hcut hres hout fun e => ?_, hrange]
    obtain ⟨h, -⟩ := hrange ▸ Set.mem_range_self e
    exact h.2
  · rw [← hrange]
    split_ifs with h
    · obtain ⟨e, rfl⟩ := h
      refine (Finsupp.mapDomain_apply hinj _ _).trans ?_
      rw [LinearEquiv.coe_coe, PiTensorProduct.congr_tprod, LinearMap.comp_apply,
        PiTensorProduct.mapIncl, PiTensorProduct.map_tprod, LinearEquiv.coe_coe,
        productCombination_tprod]
      refine Finset.prod_congr rfl fun t _ => ?_
      have h := hδ t ((δ t).symm (w t))
      rw [LinearEquiv.apply_symm_apply] at h
      rw [h]
      refine (Finsupp.mapDomain_apply Subtype.val_injective _ _).symm.trans ?_
      exact congrArg _ (hres e t).symm
    · exact Finsupp.mapDomain_of_notMem_range _ _ h

theorem eq_of_mem_fieldsOutside {s s' : Outside C Q} {y : S.Field X} (h : y ∈ fieldsOutside s)
    (h' : y ∈ fieldsOutside s') : s = s' := by
  obtain ⟨_, rfl⟩ := h
  obtain ⟨_, rfl⟩ := h'
  rfl

/-- Maps to combinations with disjoint supports combine to an injective map. -/
theorem toModule_injective {ι F : Type*} {M : ι → Type*} [∀ i, AddCommMonoid (M i)]
    [∀ i, Module K (M i)] {E : ∀ i, M i →ₗ[K] (F →₀ K)} (hE : ∀ i, Injective (E i)) {A : ι → Set F}
    (hA : ∀ i j y, y ∈ A i → y ∈ A j → i = j) (h : ∀ i w, ∀ y ∉ A i, E i w y = 0) :
    Injective (DirectSum.toModule K ι _ E) := by
  have key : ∀ i, ∀ y ∈ A i, ∀ u, DirectSum.toModule K ι _ E u y = E i (u i) y := fun i y hy u => by
    induction u using DirectSum.induction_on with
    | zero => simp
    | of j w =>
      rw [← DirectSum.lof_eq_of K, DirectSum.toModule_lof, DirectSum.lof_eq_of]
      rcases eq_or_ne j i with rfl | hj
      · rw [DirectSum.of_eq_same]
      · rw [DirectSum.of_eq_of_ne _ _ _ hj.symm, map_zero]
        exact h j w y fun h' => hj (hA j i y h' hy)
    | add u v hu hv => simp only [map_add, Finsupp.add_apply, DirectSum.add_apply, hu, hv]
  refine fun u v huv => DFinsupp.ext fun i => hE i (Finsupp.ext fun y => ?_)
  by_cases hy : y ∈ A i
  · rw [← key i y hy, ← key i y hy, huv]
  · rw [h i _ y hy, h i _ y hy]

theorem range_toModule_le {ι A : Type*} {M : ι → Type*} [∀ i, AddCommMonoid (M i)]
    [∀ i, Module K (M i)] [AddCommMonoid A] [Module K A] {E : ∀ i, M i →ₗ[K] A} {N : Submodule K A}
    (h : ∀ i, LinearMap.range (E i) ≤ N) : LinearMap.range (DirectSum.toModule K ι _ E) ≤ N := by
  rintro _ ⟨u, rfl⟩
  induction u using DirectSum.induction_on with
  | zero => simp
  | of i w =>
    rw [← DirectSum.lof_eq_of K, DirectSum.toModule_lof]
    exact h i ⟨w, rfl⟩
  | add u v hu hv =>
    rw [map_add]
    exact add_mem hu hv

/-- **Labelled diagrams as combinations of fields.** -/
theorem exists_labels_embedding :
    ∃ E : U.Labels C Q →ₗ[K] (S.Field X →₀ K), Injective E ∧
      LinearMap.range E = (ownCuts U X).labels {x | S.bd x ∈ C} Q ∧
      ∀ x v, ∀ h : U.IsDiagram C Q x v, ∀ y, E (U.diagram C Q x v) y =
        if y ∈ fieldsOutside (outside ⟨x, h.1⟩) then
          ∏ t : Twig Q, v t.1 (S.restrict t.1 y) else 0 := by
  choose E hinj hrange hE using exists_summand_embedding (U := U) (C := C) (Q := Q)
  have hsupp : ∀ s w, ∀ y ∉ fieldsOutside s, E s w y = 0 := fun s w y hy => by
    have h : E s w ∈ LinearMap.range (E s) := ⟨w, rfl⟩
    rw [hrange s] at h
    exact Finsupp.notMem_support_iff.1 fun hs => hy (h.2 hs)
  let Φ : U.Labels C Q →ₗ[K] (S.Field X →₀ K) := DirectSum.toModule K _ _ E
  have hΦ : ∀ s w, Φ (U.summand s w) = E s w := fun s w => DirectSum.toModule_lof K (φ := E) s w
  refine ⟨Φ, toModule_injective hinj (fun _ _ _ => eq_of_mem_fieldsOutside) hsupp,
    le_antisymm (range_toModule_le fun s => (hrange s).le.trans inf_le_left) fun u hu => ?_,
    fun x v h y => ?_⟩
  · obtain ⟨hcut, hnull⟩ := (isTwigs_val.mem_labels_iff).1 hu
    let κ (y : S.Field X) : Option (Outside C Q) :=
      if h : S.IsCut Q y ∧ S.bd y ∈ C then some (outside ⟨y, h⟩) else none
    rw [← Cuts.sum_filter_eq κ u]
    refine Submodule.sum_mem _ fun a ha => ?_
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 ha
    have hκ : ∀ y (h : S.IsCut Q y ∧ S.bd y ∈ C), κ y = some (outside ⟨y, h⟩) :=
      fun y h => dif_pos h
    have hc : ∀ y ∈ u.support, S.IsCut Q y ∧ S.bd y ∈ C := fun y hy =>
      ⟨isCut_own.1 (hcut y hy).2, (hcut y hy).1⟩
    have hsub : ∀ y ∈ (u.filter fun y => κ y = κ x).support, y ∈ u.support ∧ κ y = κ x :=
      fun y hy => by rwa [Finsupp.support_filter, Finset.mem_filter] at hy
    have hmem : (u.filter fun y => κ y = κ x) ∈ LinearMap.range (E (outside ⟨x, hc x hx⟩)) := by
      rw [hrange]
      refine ⟨isTwigs_val.mem_labels_iff.2 ⟨fun y hy => hcut y (hsub y hy).1, fun t =>
        Cuts.filter_mem_null (fun y hy => Cuts.isCut_singleton (hcut y hy).2 t.2.1) (hnull t) _
          fun y hy z hz hyz hyx => ?_⟩, fun y hy => ?_⟩
      · rw [← hyx, hκ y (hc y hy), hκ z (hc z hz)]
        exact congrArg some (outside_eq_of_sameOutside t.2
          ((outside_eq_iff (hc y hy).1 t.2.1).1 hyz)).symm
      · have h := hc y (hsub y hy).1
        exact ⟨h, Option.some_injective _
          ((hκ y h).symm.trans ((hsub y hy).2.trans (hκ x (hc x hx))))⟩
    obtain ⟨w, hw⟩ := hmem
    exact ⟨U.summand _ w, (hΦ _ w).trans hw⟩
  · rw [LocalRelations.diagram, dif_pos h, hΦ]
    exact hE _ _ y

end FurtherProofs.BlobGluing

end
