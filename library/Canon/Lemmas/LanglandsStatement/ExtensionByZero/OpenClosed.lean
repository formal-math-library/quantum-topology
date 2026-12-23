import Canon.Lemmas.LanglandsStatement.ExtensionByZero.Stalks

/-!
# Open and closed pieces of an extension by zero

A map `M_Z ⟶ M_{Z'}` is canonical if it is the identity of the stalk of `M` at the points of
`Z ∩ Z'`. Canonical maps are unique. One exists when `Z` is open in `Z'` or `Z'` is closed in `Z`,
and a locally closed `Z = Z₁ ⊔ Z₂` with `Z₁` open in `Z` gives a short exact sequence
`M_{Z₁} → M_Z → M_{Z₂}`.

## Main results

* `LanglandsStatement.exists_isCanonical_of_open`,
  `LanglandsStatement.isCanonical_extendByZeroTrans`.
* `LanglandsStatement.shortExact_of_isCanonical`.
-/

universe u

open CategoryTheory Limits TopologicalSpace Opposite SheafOfModules

noncomputable section

namespace LanglandsStatement

variable {X : TopCat.{u}} {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  {M : SheafOfModules.{u} R} {Z Z' Z'' : Set X} {hZ : IsLocallyClosed Z}
  {hZ' : IsLocallyClosed Z'} {hZ'' : IsLocallyClosed Z''}

/-- A map of extensions by zero that is the identity of the sheaf on their common stalks. -/
def IsCanonical (f : (extendByZero hZ).obj M ⟶ (extendByZero hZ').obj M) : Prop :=
  ∀ x (h : x ∈ Z) (h' : x ∈ Z'),
    (stalkAb R x).map f ≫ (stalkExtendByZeroIso hZ' M h').hom = (stalkExtendByZeroIso hZ M h).hom

/-- Canonical maps are unique. -/
theorem IsCanonical.eq {f g : (extendByZero hZ).obj M ⟶ (extendByZero hZ').obj M}
    (hf : IsCanonical f) (hg : IsCanonical g) : f = g := by
  refine hom_ext_stalkAb fun x => ?_
  by_cases h : x ∈ Z
  · by_cases h' : x ∈ Z'
    · exact (cancel_mono (stalkExtendByZeroIso hZ' M h').hom).1
        ((hf x h h').trans (hg x h h').symm)
    · exact (isZero_stalkAb_extendByZero hZ' M h').eq_of_tgt _ _
  · exact (isZero_stalkAb_extendByZero hZ M h).eq_of_src _ _

/-- A composite of canonical maps is canonical if the middle subset meets the overlap. -/
theorem IsCanonical.comp {f : (extendByZero hZ).obj M ⟶ (extendByZero hZ').obj M}
    {g : (extendByZero hZ').obj M ⟶ (extendByZero hZ'').obj M}
    (hf : IsCanonical f) (hg : IsCanonical g) (hi : Z ∩ Z'' ⊆ Z') : IsCanonical (f ≫ g) := by
  intro x h h''
  rw [Functor.map_comp, Category.assoc, hg x (hi ⟨h, h''⟩) h'', hf x h (hi ⟨h, h''⟩)]

/-- The identity is canonical. -/
theorem isCanonical_id : IsCanonical (𝟙 ((extendByZero hZ).obj M)) := fun x h _ => by
  simp

/-- A composite of canonical maps through disjoint subsets vanishes. -/
theorem comp_eq_zero_of_disjoint {f : (extendByZero hZ).obj M ⟶ (extendByZero hZ').obj M}
    {g : (extendByZero hZ').obj M ⟶ (extendByZero hZ'').obj M}
    (hd : Disjoint Z Z'') : f ≫ g = 0 := by
  refine hom_ext_stalkAb fun x => ?_
  by_cases h : x ∈ Z
  · exact (isZero_stalkAb_extendByZero hZ'' M (Set.disjoint_left.1 hd h)).eq_of_tgt _ _
  · exact (isZero_stalkAb_extendByZero hZ M h).eq_of_src _ _

/-- The maps of the extensions by zero are canonical. -/
theorem isCanonical_extendByZeroTrans (hc : coborder Z ⊆ coborder Z')
    (he : closure Z' ⊆ closure Z) :
    IsCanonical ((extendByZeroTrans (R := R) hZ hZ' hc he).app M) := by
  intro x h h'
  have := isIso_stalkAb_extendByZeroπ hZ M h
  have hc' : coborderOpens hZ ≤ coborderOpens hZ' := hc
  have hπ : extendByZeroπ hZ M ≫ (extendByZeroTrans hZ hZ' hc he).app M =
      sectionsSupportedInOfLE M hc' ≫ extendByZeroπ hZ' M :=
    cokernel.π_desc _ _ _
  rw [← cancel_epi ((stalkAb R x).map (extendByZeroπ hZ M)), ← Category.assoc,
    ← Functor.map_comp, hπ, Functor.map_comp, Category.assoc,
    map_extendByZeroπ_stalkExtendByZeroIso, ← Functor.map_comp, sectionsSupportedInOfLE_ι,
    map_extendByZeroπ_stalkExtendByZeroIso]

/-- An open piece of a locally closed subset extends by zero into it. -/
theorem exists_isCanonical_of_open (hZ : IsLocallyClosed Z) (hZ' : IsLocallyClosed Z')
    (hsub : Z ⊆ Z') {O : Set X} (hO : IsOpen O) (hOZ : O ∩ Z' = Z) (M : SheafOfModules.{u} R) :
    ∃ f : (extendByZero hZ).obj M ⟶ (extendByZero hZ').obj M, IsCanonical f := by
  let U₀ : Opens X := ⟨O, hO⟩ ⊓ coborderOpens hZ ⊓ coborderOpens hZ'
  let W₀ : Opens X := U₀ ⊓ exteriorOpens Z ⊓ exteriorOpens Z'
  have hU : U₀ ≤ coborderOpens hZ := inf_le_left.trans inf_le_right
  have hU' : U₀ ≤ coborderOpens hZ' := inf_le_right
  have hW : W₀ ≤ exteriorOpens Z := inf_le_left.trans inf_le_right
  have hW' : W₀ ≤ exteriorOpens Z' := inf_le_right
  have hWU : W₀ ≤ U₀ := inf_le_left.trans inf_le_left
  have hmem : ∀ x, x ∈ Z ↔ x ∈ U₀ ∧ x ∉ W₀ := fun x => by
    refine ⟨fun h => ⟨⟨⟨(hOZ.symm.subset h).1, subset_coborder h⟩, subset_coborder (hsub h)⟩,
      fun hW₀ => hW hW₀ (subset_closure h)⟩, fun ⟨⟨⟨hxO, hxc⟩, hxc'⟩, hxW⟩ => ?_⟩
    by_contra hx
    have hxe : x ∈ exteriorOpens Z :=
      by_contra fun he => hx ((mem_iff_mem_coborder_not_mem_exterior hZ).2 ⟨hxc, he⟩)
    have hxe' : x ∈ exteriorOpens Z' := by_contra fun he => hx (hOZ.subset
      ⟨hxO, (mem_iff_mem_coborder_not_mem_exterior hZ').2 ⟨hxc', he⟩⟩)
    exact hxW ⟨⟨⟨⟨hxO, hxc⟩, hxc'⟩, hxe⟩, hxe'⟩
  let p := cokernel.π (sectionsSupportedInOfLE M hWU)
  let q : cokernel (sectionsSupportedInOfLE M hWU) ⟶ (extendByZero hZ).obj M :=
    cokernel.map _ _ (sectionsSupportedInOfLE M hW) (sectionsSupportedInOfLE M hU) rfl
  let q' : cokernel (sectionsSupportedInOfLE M hWU) ⟶ (extendByZero hZ').obj M :=
    cokernel.map _ _ (sectionsSupportedInOfLE M hW') (sectionsSupportedInOfLE M hU') rfl
  have hp : p ≫ q = sectionsSupportedInOfLE M hU ≫ extendByZeroπ hZ M := cokernel.π_desc _ _ _
  have hp' : p ≫ q' = sectionsSupportedInOfLE M hU' ≫ extendByZeroπ hZ' M := cokernel.π_desc _ _ _
  have key : ∀ x (h : x ∈ Z), (stalkAb R x).map p ≫
      ((stalkAb R x).map q ≫ (stalkExtendByZeroIso hZ M h).hom) =
      (stalkAb R x).map (sectionsSupportedInι M U₀) := fun x h => by
    rw [← Category.assoc, ← Functor.map_comp, hp, Functor.map_comp, Category.assoc,
      map_extendByZeroπ_stalkExtendByZeroIso, ← Functor.map_comp, sectionsSupportedInOfLE_ι]
  have : IsIso q := isIso_of_stalkAb q fun x => by
    by_cases h : x ∈ Z
    · have h₁ := isIso_stalkAb_supportedQuotientπ M hWU ((hmem x).1 h).2
      have h₂ := isIso_stalkAb_sectionsSupportedInι M ((hmem x).1 h).1
      have : IsIso ((stalkAb R x).map q ≫ (stalkExtendByZeroIso hZ M h).hom) :=
        IsIso.of_isIso_fac_left (key x h)
      exact IsIso.of_isIso_comp_right _ (stalkExtendByZeroIso hZ M h).hom
    · have h₀ := isZero_stalkAb_supportedQuotient M hWU (x := x) fun hu =>
        by_contra fun hw => h ((hmem x).2 ⟨hu, hw⟩)
      exact isIso_of_source_target_iso_zero _ h₀.isoZero
        (isZero_stalkAb_extendByZero hZ M h).isoZero
  refine ⟨inv q ≫ q', fun x h h' => ?_⟩
  have h₁ := isIso_stalkAb_supportedQuotientπ M hWU ((hmem x).1 h).2
  rw [← cancel_epi ((stalkAb R x).map q), ← Category.assoc, ← Functor.map_comp,
    IsIso.hom_inv_id_assoc, ← cancel_epi ((stalkAb R x).map p), key x h, ← Category.assoc,
    ← Functor.map_comp, hp', Functor.map_comp, Category.assoc,
    map_extendByZeroπ_stalkExtendByZeroIso, ← Functor.map_comp, sectionsSupportedInOfLE_ι]

/-- Restriction to a piece closed in the subset. -/
theorem exists_isCanonical_of_closed (hZ : IsLocallyClosed Z) (hZ' : IsLocallyClosed Z')
    (hsub : Z' ⊆ Z) {F : Set X} (hF : IsClosed F) (hFZ : F ∩ Z = Z') (M : SheafOfModules.{u} R) :
    ∃ f : (extendByZero hZ).obj M ⟶ (extendByZero hZ').obj M, IsCanonical f := by
  refine ⟨_, isCanonical_extendByZeroTrans (fun x hx => ?_) (closure_mono hsub)⟩
  rw [coborder_eq_union_closure_compl] at hx ⊢
  by_cases h' : x ∈ closure Z'
  · have hxF : x ∈ F := closure_minimal (hFZ.symm.subset.trans Set.inter_subset_left) hF h'
    exact Or.inl (hFZ.subset ⟨hxF, hx.resolve_right fun h => h (closure_mono hsub h')⟩)
  · exact Or.inr h'

/-- An open piece and its closed complement give a short exact sequence. -/
theorem shortExact_of_isCanonical {f : (extendByZero hZ).obj M ⟶ (extendByZero hZ').obj M}
    {g : (extendByZero hZ').obj M ⟶ (extendByZero hZ'').obj M}
    (hf : IsCanonical f) (hg : IsCanonical g) (hd : Disjoint Z Z'') (hu : Z ∪ Z'' = Z') :
    (ShortComplex.mk f g (comp_eq_zero_of_disjoint hd)).ShortExact := by
  rw [shortExact_iff_stalkAb]
  intro x
  by_cases h : x ∈ Z
  · have h'' : x ∉ Z'' := Set.disjoint_left.1 hd h
    have : IsIso ((stalkAb R x).map f ≫
        (stalkExtendByZeroIso hZ' M (hu.subset (Or.inl h))).hom) := by
      rw [hf x h (hu.subset (Or.inl h))]
      infer_instance
    have : IsIso ((stalkAb R x).map f) := IsIso.of_isIso_comp_right _
      (stalkExtendByZeroIso hZ' M (hu.subset (Or.inl h))).hom
    have h0 := isZero_stalkAb_extendByZero hZ'' M h''
    exact ShortComplex.ShortExact.mk' ((ShortComplex.exact_iff_epi _ (h0.eq_of_tgt _ _)).2
      (inferInstanceAs (Epi ((stalkAb R x).map f)))) (inferInstanceAs (Mono ((stalkAb R x).map f)))
      ⟨fun _ _ _ => h0.eq_of_src _ _⟩
  · have h0 := isZero_stalkAb_extendByZero hZ M h
    by_cases h'' : x ∈ Z''
    · have : IsIso ((stalkAb R x).map g ≫ (stalkExtendByZeroIso hZ'' M h'').hom) := by
        rw [hg x (hu.subset (Or.inr h'')) h'']
        infer_instance
      have : IsIso ((stalkAb R x).map g) :=
        IsIso.of_isIso_comp_right _ (stalkExtendByZeroIso hZ'' M h'').hom
      exact ShortComplex.ShortExact.mk' ((ShortComplex.exact_iff_mono _ (h0.eq_of_src _ _)).2
        (inferInstanceAs (Mono ((stalkAb R x).map g)))) ⟨fun _ _ _ => h0.eq_of_tgt _ _⟩
        (inferInstanceAs (Epi ((stalkAb R x).map g)))
    · have h1 := isZero_stalkAb_extendByZero hZ'' M h''
      have h2 := isZero_stalkAb_extendByZero hZ' M fun h' =>
        (hu.symm.subset h').elim h h''
      exact ShortComplex.ShortExact.mk' (ShortComplex.exact_of_isZero_X₂ _ h2)
        ⟨fun _ _ _ => h0.eq_of_tgt _ _⟩ ⟨fun _ _ _ => h1.eq_of_src _ _⟩

/-- Restriction to a closed subset is the identity on its stalks. -/
theorem restrictToClosed_stalk (hc : IsClosed Z) {x : X} (h : x ∈ Z) :
    (stalkAb R x).map (restrictToClosed M hc) ≫ (stalkExtendByZeroIso hc.isLocallyClosed M h).hom =
      𝟙 _ := by
  have hr : restrictToClosed M hc = toSectionsSupportedIn M (U := coborderOpens hc.isLocallyClosed)
      (fun x => by simp [coborderOpens, coborder_eq_univ_iff.2 hc]) ≫ extendByZeroπ _ M := rfl
  rw [hr, Functor.map_comp, Category.assoc, map_extendByZeroπ_stalkExtendByZeroIso,
    ← Functor.map_comp]
  exact (congrArg (stalkAb R x).map (rfl : toSectionsSupportedIn M _ ≫
    sectionsSupportedInι M _ = 𝟙 M)).trans ((stalkAb R x).map_id M)

/-- The extension by zero from the empty subset vanishes. -/
theorem isZero_extendByZero_of_empty (hZ : IsLocallyClosed Z) (he : Z = ∅)
    (M : SheafOfModules.{u} R) : IsZero ((extendByZero hZ).obj M) :=
  isZero_of_stalkAb _ fun _ => isZero_stalkAb_extendByZero hZ M (by simp [he])

end LanglandsStatement
