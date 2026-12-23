import Canon.Lemmas.InfinityCat.CoCartesianInitialExtension
import Canon.Lemmas.InfinityCat.CoCartesianSections
import Canon.Lemmas.InfinityCat.MarkedSubcomplexExtension

/-!
# Extendable pairs and restriction of coCartesian sections

Let `q : X ⟶ S` be a map, `g : K ⊗ T ⟶ S` a family of maps to the base and `i : C ⟶ K` a
monomorphism.  Restriction along `i` on the coCartesian sections over a vertex `t` of `T` lifts
against all monomorphisms exactly when coCartesian sections extend from the image of `i` to `K`.

## Main definitions and results

* `InfinityCat.MarkedPair.baseAt`, `InfinityCat.MarkedPair.sectionFamily`.
* `InfinityCat.MarkedPair.exists_lift_restrict`: the lifts of one square.
* `InfinityCat.MarkedPair.rlp_restrict_iff_extends`: the comparison.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open MorphismProperty

namespace InfinityCat.MarkedPair

variable {X S T C K L L' : SSet.{u}} {q : X ⟶ S}

/-- The map to the base of a family at a vertex of the parameters. -/
noncomputable abbrev baseAt (g : K ⊗ T ⟶ S) (t : T _⦋0⦌) : K ⟶ S :=
  lift (𝟙 K) (SSet.const t) ≫ g

/-- The coCartesian sections at a vertex of the parameters. -/
abbrev sectionsAt (q : X ⟶ S) (g : K ⊗ T ⟶ S) (t : T _⦋0⦌) :
    (coCartesianSections q g : SSet.{u}).Subcomplex :=
  fibre (coCartesianSectionsProj q g) t

/-- The family of the coCartesian sections at a vertex. -/
noncomputable abbrev sectionFamily (q : X ⟶ S) (g : K ⊗ T ⟶ S) (t : T _⦋0⦌) :
    K ⊗ (sectionsAt q g t : SSet.{u}) ⟶ X :=
  MonoidalClosed.uncurry ((sectionsAt q g t).ι ≫ (coCartesianSections q g).ι ≫ fst _ _)

variable {g : K ⊗ T ⟶ S} {g' : C ⊗ T ⟶ S} {t : T _⦋0⦌} {i : C ⟶ K}

/-- The family of sections at a vertex lies over the family at that vertex. -/
theorem sectionFamily_comp : sectionFamily q g t ≫ q = fst _ _ ≫ baseAt g t := by
  refine (uncurry_coCartesianSections_comp (sectionsAt q g t).ι).trans ?_
  rw [← Category.assoc (fst _ _)]
  congr 1
  refine CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_
  rw [whiskerLeft_snd, Category.assoc, lift_snd, fibre_ι_comp, SSet.comp_const, SSet.comp_const]

/-- The family of sections at a vertex has coCartesian edges along `K`. -/
theorem isCoCartesianEdge_sectionFamily (e : K _⦋1⦌) (y : (sectionsAt q g t : SSet.{u}) _⦋0⦌) :
    IsCoCartesianEdge q ((sectionFamily q g t).app _ (e, (sectionsAt q g t : SSet.{u}).σ 0 y)) :=
  isCoCartesianEdge_uncurry_coCartesianSections (sectionsAt q g t).ι e y

/-- A family over the base at a vertex with coCartesian edges along `K` is the family of a map to
the sections at that vertex. -/
theorem exists_hom_sectionsAt (l : K ⊗ L ⟶ X) (hl : l ≫ q = fst _ _ ≫ baseAt g t)
    (he : ∀ (e : K _⦋1⦌) (y : L _⦋0⦌), IsCoCartesianEdge q (l.app _ (e, L.σ 0 y))) :
    ∃ h : L ⟶ (sectionsAt q g t : SSet.{u}), K ◁ h ≫ sectionFamily q g t = l := by
  obtain ⟨h, h₁, h₂⟩ := exists_hom_coCartesianSections l (SSet.const t) (g := g) (by
    rw [hl, ← Category.assoc]
    congr 1) he
  refine ⟨Subcomplex.lift h (range_le_fibre _ _ _ h₂), ?_⟩
  rw [← MonoidalClosed.uncurry_natural_left, Subcomplex.lift_ι_assoc, h₁]

/-- Maps to the sections at a vertex are determined by their families. -/
theorem sectionsAt_hom_ext {h h' : L ⟶ (sectionsAt q g t : SSet.{u})}
    (e : K ◁ h ≫ sectionFamily q g t = K ◁ h' ≫ sectionFamily q g t) : h = h' := by
  rw [← MonoidalClosed.uncurry_natural_left, ← MonoidalClosed.uncurry_natural_left] at e
  rw [← cancel_mono (sectionsAt q g t).ι]
  refine coCartesianSections_hom_ext (by simpa only [Category.assoc] using e) ?_
  change (h ≫ (sectionsAt q g t).ι) ≫ coCartesianSectionsProj q g =
    (h' ≫ (sectionsAt q g t).ι) ≫ coCartesianSectionsProj q g
  rw [Category.assoc, Category.assoc, fibre_ι_comp, SSet.comp_const, SSet.comp_const]

/-- A map between sections at a vertex that restricts families along `i`, applied to a map. -/
theorem whiskerLeft_restrict_sectionFamily
    {F : (sectionsAt q g t : SSet.{u}) ⟶ (sectionsAt q g' t : SSet.{u})}
    (hF : C ◁ F ≫ sectionFamily q g' t = i ▷ _ ≫ sectionFamily q g t)
    (l : L ⟶ (sectionsAt q g t : SSet.{u})) :
    C ◁ (l ≫ F) ≫ sectionFamily q g' t = i ▷ L ≫ K ◁ l ≫ sectionFamily q g t := by
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, hF, whisker_exchange_assoc]

/-- A map that restricts families along `i` in the form of `MonoidalClosed.pre`. -/
theorem whiskerLeft_sectionFamily_of_pre
    {F : (sectionsAt q g t : SSet.{u}) ⟶ (sectionsAt q g' t : SSet.{u})}
    (hF : F ≫ (sectionsAt q g' t).ι ≫ (coCartesianSections q g').ι ≫ fst _ _ =
      ((sectionsAt q g t).ι ≫ (coCartesianSections q g).ι ≫ fst _ _) ≫
        (MonoidalClosed.pre i).app X) :
    C ◁ F ≫ sectionFamily q g' t = i ▷ _ ≫ sectionFamily q g t := by
  rw [← MonoidalClosed.uncurry_natural_left, hF, MonoidalClosed.uncurry_pre_app]

/-- The part of an edge in a simplicial subset is degenerate when the edge is. -/
theorem exists_eq_σ_of_app_eq (j : L' ⟶ L) [Mono j] {l' : L' _⦋1⦌} {s : L _⦋0⦌}
    (h : j.app _ l' = L.σ 0 s) : ∃ s', l' = L'.σ 0 s' := by
  refine ⟨L'.δ 0 l', (mono_iff_injective (j.app _)).1 inferInstance ?_⟩
  rw [σ_naturality_apply, δ_naturality_apply, h]
  exact congrArg (L.σ 0) (δ_comp_σ_self_apply (i := (0 : Fin 1)) s).symm

variable [Mono i] {v : K ⟶ S}

omit [Mono i] in
/-- An edge of a marked map with degenerate parameter. -/
theorem IsMarkedOver.edge_pair {R : (K ⊗ L).Subcomplex} {f : (R : SSet.{u}) ⟶ X}
    (hf : IsMarkedOver q v f) {e : K _⦋1⦌} {y : L _⦋0⦌}
    (h : (e, L.σ 0 y) ∈ R.obj (op ⦋1⦌)) : IsCoCartesianEdge q (f.app _ ⟨(e, L.σ 0 y), h⟩) :=
  hf.edge _ ⟨y, rfl⟩

/-- Families on the image of `i` and over the smaller parameters that agree form a marked map on
the rim; an extension of it is a family on all of `K` with both as restrictions. -/
theorem exists_family_extension (j : L' ⟶ L) [Mono j] (uC : C ⊗ L ⟶ X) (uK : K ⊗ L' ⟶ X)
    (hagree : C ◁ j ≫ uC = i ▷ L' ≫ uK) (hC : uC ≫ q = fst _ _ ≫ i ≫ v)
    (hK : uK ≫ q = fst _ _ ≫ v)
    (eC : ∀ (e : C _⦋1⦌) (y : L _⦋0⦌), IsCoCartesianEdge q (uC.app _ (e, L.σ 0 y)))
    (eK : ∀ (e : K _⦋1⦌) (y : L' _⦋0⦌), IsCoCartesianEdge q (uK.app _ (e, L'.σ 0 y)))
    (hext : ∀ f : (rim (Subcomplex.range i) ⊤ (Subcomplex.range j) : SSet.{u}) ⟶ X,
      IsMarkedOver q v f → ∃ G : (over L (⊤ : K.Subcomplex) : SSet.{u}) ⟶ X,
        IsMarkedOver q v G ∧ ∀ (Δ : SimplexCategoryᵒᵖ) (x : (K ⊗ L).obj Δ)
          (h : x ∈ (rim (Subcomplex.range i) ⊤ (Subcomplex.range j)).obj Δ),
          G.app Δ ⟨x, h.1⟩ = f.app Δ ⟨x, h⟩) :
    ∃ G : K ⊗ L ⟶ X, G ≫ q = fst _ _ ≫ v ∧
      (∀ (e : K _⦋1⦌) (y : L _⦋0⦌), IsCoCartesianEdge q (G.app _ (e, L.σ 0 y))) ∧
      i ▷ L ≫ G = uC ∧ K ◁ j ≫ G = uK := by
  have : Mono (i ▷ L) := (NatTrans.mono_iff_mono_app _).2 fun Δ =>
    (mono_iff_injective _).2 fun x y h => Prod.ext
      ((mono_iff_injective (i.app Δ)).1 inferInstance (congrArg Prod.fst h :))
      (congrArg Prod.snd h :)
  have : Mono (K ◁ j) := (NatTrans.mono_iff_mono_app _).2 fun Δ =>
    (mono_iff_injective _).2 fun x y h => Prod.ext (congrArg Prod.fst h :)
      ((mono_iff_injective (j.app Δ)).1 inferInstance (congrArg Prod.snd h :))
  obtain ⟨f, hf₁, hf₂⟩ := exists_map_on_union (i ▷ L) (K ◁ j) uC uK (by
    rintro Δ ⟨c, l⟩ ⟨x, l'⟩ h
    obtain rfl : i.app Δ c = x := (congrArg Prod.fst h :)
    obtain rfl : l = j.app Δ l' := (congrArg Prod.snd h :)
    exact ConcreteCategory.congr_hom (NatTrans.congr_app hagree Δ) ((c, l') : (C ⊗ L').obj Δ))
  have hle : rim (Subcomplex.range i) ⊤ (Subcomplex.range j) ≤
      Subcomplex.range (i ▷ L) ⊔ Subcomplex.range (K ◁ j) := by
    intro Δ x hx
    rcases (mem_rim.1 hx).2 with ⟨l', hl'⟩ | ⟨c, hc⟩
    · exact Or.inr ⟨(x.1, l'), Prod.ext rfl hl'⟩
    · exact Or.inl ⟨(c, x.2), Prod.ext hc rfl⟩
  obtain ⟨G, hG, hGf⟩ := hext (Subcomplex.homOfLE hle ≫ f) ⟨by
    ext Δ ⟨x, hx⟩
    rcases hle _ hx with ⟨c, rfl⟩ | ⟨c, rfl⟩
    · exact (congrArg (q.app Δ) (hf₁ Δ c _)).trans
        (ConcreteCategory.congr_hom (NatTrans.congr_app hC Δ) c)
    · exact (congrArg (q.app Δ) (hf₂ Δ c _)).trans
        (ConcreteCategory.congr_hom (NatTrans.congr_app hK Δ) c), by
    rintro ⟨x, hx⟩ ⟨s, hs⟩
    rcases hle _ hx with ⟨⟨c, l⟩, rfl⟩ | ⟨⟨e, l'⟩, rfl⟩
    · obtain rfl : l = L.σ 0 s := hs
      exact (congrArg (IsCoCartesianEdge q) (hf₁ _ _ _)).mpr (eC c s)
    · obtain ⟨s', rfl⟩ := exists_eq_σ_of_app_eq j hs
      exact (congrArg (IsCoCartesianEdge q) (hf₂ _ _ _)).mpr (eK e s')⟩
  refine ⟨Subcomplex.lift (B := over L (⊤ : K.Subcomplex)) (𝟙 _) (fun _ _ _ => trivial) ≫ G,
    by rw [Category.assoc, hG.comp]; rfl, fun e y => hG.edge_pair (trivial : _ ∈ _), ?_, ?_⟩
  · ext Δ x
    exact (hGf Δ _ (mem_rim.2 ⟨trivial, Or.inr ⟨x.1, rfl⟩⟩)).trans (hf₁ Δ x _)
  · ext Δ x
    exact (hGf Δ _ (mem_rim.2 ⟨trivial, Or.inl ⟨x.2, rfl⟩⟩)).trans (hf₂ Δ x _)

omit [Mono i] in
/-- If agreeing families on the image of `i` and over smaller parameters always extend to
families on `K`, then coCartesian sections extend from that image. -/
theorem extends_of_family_extension
    (H : ∀ (U : SSet.{u}) (U' : U.Subcomplex) (uC : C ⊗ U ⟶ X) (uK : K ⊗ (U' : SSet.{u}) ⟶ X),
      C ◁ U'.ι ≫ uC = i ▷ _ ≫ uK → uC ≫ q = fst _ _ ≫ i ≫ v → uK ≫ q = fst _ _ ≫ v →
      (∀ (e : C _⦋1⦌) (y : U _⦋0⦌), IsCoCartesianEdge q (uC.app _ (e, U.σ 0 y))) →
      (∀ (e : K _⦋1⦌) (y : (U' : SSet.{u}) _⦋0⦌),
        IsCoCartesianEdge q (uK.app _ (e, (U' : SSet.{u}).σ 0 y))) →
      ∃ G : K ⊗ U ⟶ X, G ≫ q = fst _ _ ≫ v ∧
        (∀ (e : K _⦋1⦌) (y : U _⦋0⦌), IsCoCartesianEdge q (G.app _ (e, U.σ 0 y))) ∧
        i ▷ U ≫ G = uC ∧ K ◁ U'.ι ≫ G = uK) :
    Extends q v (Subcomplex.range i) ⊤ := by
  refine ⟨le_top, fun U U' f hf => ?_⟩
  let rC : C ⊗ U ⟶ (rim (Subcomplex.range i) ⊤ U' : SSet.{u}) :=
    Subcomplex.lift (i ▷ U) (by
      rintro Δ _ ⟨c, rfl⟩
      exact mem_rim.2 ⟨trivial, Or.inr ⟨c.1, rfl⟩⟩)
  let rK : K ⊗ (U' : SSet.{u}) ⟶ (rim (Subcomplex.range i) ⊤ U' : SSet.{u}) :=
    Subcomplex.lift (K ◁ U'.ι) (by
      rintro Δ _ ⟨c, rfl⟩
      exact mem_rim.2 ⟨trivial, Or.inl c.2.2⟩)
  obtain ⟨G, hG, hGe, hGC, hGK⟩ := H U U' (rC ≫ f) (rK ≫ f) rfl
    (by rw [Category.assoc, hf.comp]; rfl) (by rw [Category.assoc, hf.comp]; rfl)
    (fun e y => hf.edge _ ⟨y, rfl⟩) (fun e y => hf.edge _ ⟨y.1, rfl⟩)
  refine ⟨(over U ⊤).ι ≫ G, ⟨by rw [Category.assoc, hG], ?_⟩, fun Δ x hx => ?_⟩
  · rintro ⟨⟨e, y⟩, he⟩ ⟨s, hs⟩
    obtain rfl : y = U.σ 0 s := hs
    exact hGe e s
  · obtain ⟨x₁, x₂⟩ := x
    rcases (mem_rim.1 hx).2 with h | ⟨c, hc⟩
    · exact ConcreteCategory.congr_hom (NatTrans.congr_app hGK Δ)
        ((x₁, ⟨x₂, h⟩) : (K ⊗ (U' : SSet.{u})).obj Δ)
    · obtain rfl : i.app Δ c = x₁ := hc
      exact ConcreteCategory.congr_hom (NatTrans.congr_app hGC Δ) ((c, x₂) : (C ⊗ U).obj Δ)

omit [Mono i] in
/-- The map to the base at a vertex of the restricted family. -/
theorem baseAt_whiskerRight (g : K ⊗ T ⟶ S) (t : T _⦋0⦌) (i : C ⟶ K) :
    baseAt (i ▷ T ≫ g) t = i ≫ baseAt g t := by
  rw [baseAt, lift_whiskerRight_assoc, Category.id_comp, comp_lift_assoc, Category.comp_id,
    SSet.comp_const]

omit [Mono i] in
/-- The family of a map into the sections at a vertex. -/
theorem whiskerLeft_sectionFamily_spec (k : L ⟶ (sectionsAt q g t : SSet.{u})) :
    (K ◁ k ≫ sectionFamily q g t) ≫ q = fst _ _ ≫ baseAt g t ∧
      ∀ (e : K _⦋1⦌) (y : L _⦋0⦌),
        IsCoCartesianEdge q ((K ◁ k ≫ sectionFamily q g t).app _ (e, L.σ 0 y)) := by
  refine ⟨by rw [Category.assoc, sectionFamily_comp, whiskerLeft_fst_assoc], ?_⟩
  rw [← MonoidalClosed.uncurry_natural_left, ← Category.assoc k]
  exact fun e y => isCoCartesianEdge_uncurry_coCartesianSections (k ≫ (sectionsAt q g t).ι) e y

variable {F : (sectionsAt q g t : SSet.{u}) ⟶ (sectionsAt q g' t : SSet.{u})}

/-- A lifting problem for restriction along `i` is solved by extending the marked map on the rim
that it gives. -/
theorem exists_lift_restrict (hg : i ▷ T ≫ g = g')
    (hF : C ◁ F ≫ sectionFamily q g' t = i ▷ _ ≫ sectionFamily q g t)
    (j : L' ⟶ L) [Mono j] (k : L' ⟶ (sectionsAt q g t : SSet.{u}))
    (b : L ⟶ (sectionsAt q g' t : SSet.{u})) (w : k ≫ F = j ≫ b)
    (hext : ∀ f : (rim (Subcomplex.range i) ⊤ (Subcomplex.range j) : SSet.{u}) ⟶ X,
      IsMarkedOver q (baseAt g t) f →
        ∃ G : (over L (⊤ : K.Subcomplex) : SSet.{u}) ⟶ X, IsMarkedOver q (baseAt g t) G ∧
          ∀ (Δ : SimplexCategoryᵒᵖ) (x : (K ⊗ L).obj Δ)
            (h : x ∈ (rim (Subcomplex.range i) ⊤ (Subcomplex.range j)).obj Δ),
            G.app Δ ⟨x, h.1⟩ = f.app Δ ⟨x, h⟩) :
    ∃ l : L ⟶ (sectionsAt q g t : SSet.{u}), j ≫ l = k ∧ l ≫ F = b := by
  obtain ⟨hkq, hke⟩ := whiskerLeft_sectionFamily_spec k
  obtain ⟨hbq, hbe⟩ := whiskerLeft_sectionFamily_spec b
  obtain ⟨G, hG, hGe, hGC, hGK⟩ := exists_family_extension j _ _
    (by rw [← MonoidalCategory.whiskerLeft_comp_assoc, ← w, whiskerLeft_restrict_sectionFamily hF])
    (hbq.trans (by rw [← hg, baseAt_whiskerRight])) hkq hbe hke hext
  obtain ⟨l, hl⟩ := exists_hom_sectionsAt G hG hGe
  refine ⟨l, sectionsAt_hom_ext ?_, sectionsAt_hom_ext ?_⟩
  · rw [MonoidalCategory.whiskerLeft_comp_assoc, hl, hGK]
  · rw [whiskerLeft_restrict_sectionFamily hF, hl, hGC]

/-- **Extendable pairs and restriction.** Restriction of coCartesian sections along `i` lifts
against all monomorphisms exactly when coCartesian sections extend from the image of `i`. -/
theorem rlp_restrict_iff_extends (hg : i ▷ T ≫ g = g')
    (hF : C ◁ F ≫ sectionFamily q g' t = i ▷ _ ≫ sectionFamily q g t) :
    (monomorphisms SSet.{u}).rlp F ↔ Extends q (baseAt g t) (Subcomplex.range i) ⊤ := by
  refine ⟨fun hR => extends_of_family_extension fun U U' uC uK hw hC hK eC eK => ?_,
    fun h L' L j hj => ?_⟩
  · obtain ⟨k, hk⟩ := exists_hom_sectionsAt uK hK eK
    obtain ⟨b, hb⟩ := exists_hom_sectionsAt (g := g') (t := t) uC
      (hC.trans (by rw [← hg, baseAt_whiskerRight])) eC
    have sq : CommSq k U'.ι F b := ⟨sectionsAt_hom_ext (by
      rw [whiskerLeft_restrict_sectionFamily hF, hk, MonoidalCategory.whiskerLeft_comp_assoc, hb,
        hw])⟩
    have := hR U'.ι (monomorphisms.infer_property U'.ι)
    obtain ⟨hlq, hle⟩ := whiskerLeft_sectionFamily_spec sq.lift
    refine ⟨_, hlq, hle, ?_, ?_⟩
    · rw [← whiskerLeft_restrict_sectionFamily hF, sq.fac_right, hb]
    · rw [← MonoidalCategory.whiskerLeft_comp_assoc, sq.fac_left, hk]
  · have : Mono j := hj
    refine ⟨fun {k b} sq => ?_⟩
    obtain ⟨l, hl₁, hl₂⟩ := exists_lift_restrict hg hF j k b sq.w fun f hf => h.2 L _ f hf
    exact ⟨⟨⟨l, hl₁, hl₂⟩⟩⟩

end InfinityCat.MarkedPair
