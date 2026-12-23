import Canon.Lemmas.InfinityCat.CoCartesianSectionsRestriction
import Canon.Lemmas.InfinityCat.MappingSimplexPairs
import Canon.Lemmas.InfinityCat.MarkedSubcomplexExtension

/-!
# Extending families over the mapping simplex along a subdiagram

Let `ι : G' ⟶ G` be a monomorphism of diagrams of simplicial sets over a cocone, with coCartesian
sections extending stably from `G' c` to `G c` for every object `c`. Then a family over the pairs
of `K` given on the pairs over `L ⊆ K` and on those of `G'` extends to all pairs: a simplex of `K`
outside `L` whose boundary is in `L` adds the cell `G c ⊗ Δ[n]` along `(G c ⊗ ∂Δ[n]) ∪ (G' c ⊗
Δ[n])`.

## Main results

* `InfinityCat.diagramMappingSimplex.exists_family_extension`: the extension.
-/

universe v u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet

noncomputable section

namespace InfinityCat

/-- A map on a simplicial subset and one out of a simplicial set over it glue on the union with
its image, if the second is injective outside the subset. -/
theorem exists_desc_sup_range {W X Y : SSet.{u}} (P : X.Subcomplex) (w : W ⟶ X)
    (f : (P : SSet.{u}) ⟶ Y) (F : W ⟶ Y)
    (hf : ∀ (d : SimplexCategoryᵒᵖ) (a : W.obj d) (h : w.app d a ∈ P.obj d),
      f.app d ⟨_, h⟩ = F.app d a)
    (hinj : ∀ (d : SimplexCategoryᵒᵖ) (a a' : W.obj d),
      w.app d a = w.app d a' → w.app d a ∉ P.obj d → a = a') :
    ∃ g : ((P ⊔ Subcomplex.range w : X.Subcomplex) : SSet.{u}) ⟶ Y,
      (∀ (d : SimplexCategoryᵒᵖ) (x : X.obj d) (h : x ∈ P.obj d),
        g.app d ⟨x, Or.inl h⟩ = f.app d ⟨x, h⟩) ∧
      ∀ (d : SimplexCategoryᵒᵖ) (a : W.obj d),
        g.app d ⟨w.app d a, Or.inr ⟨a, rfl⟩⟩ = F.app d a := by
  have huniq : ∀ (d : SimplexCategoryᵒᵖ) (a a' : W.obj d),
      w.app d a = w.app d a' → F.app d a = F.app d a' := fun d a a' h => by
    by_cases ha : w.app d a ∈ P.obj d
    · have ha' : w.app d a' ∈ P.obj d := h ▸ ha
      rw [← hf d a ha, ← hf d a' ha']
      exact congrArg (fun z => f.app d z) (Subtype.ext h)
    · rw [hinj d a a' h ha]
  have hpre : ∀ {d : SimplexCategoryᵒᵖ} (x : (Subcomplex.range w : SSet.{u}).obj d),
      ∃ a, w.app d a = x.1 := fun x => x.2
  choose pre hpre using @hpre
  let R : (Subcomplex.range w : SSet.{u}) ⟶ Y :=
    { app := fun d => ↾fun x => F.app d (pre x)
      naturality := fun d d' θ => by
        ext x
        refine (huniq _ _ (W.map θ (pre x)) ?_).trans (NatTrans.naturality_apply F θ (pre x))
        rw [hpre, NatTrans.naturality_apply, hpre]
        rfl }
  obtain ⟨g, hg, hg'⟩ := exists_desc_sup P (Subcomplex.range w) f R fun d x hP hR => by
    refine Eq.trans ?_ (hf d (pre ⟨x, hR⟩) ((hpre ⟨x, hR⟩).symm ▸ hP))
    exact congrArg (fun z => f.app d z) (Subtype.ext (hpre ⟨x, hR⟩).symm)
  exact ⟨g, hg, fun d a => (hg' d _ ⟨a, rfl⟩).trans (huniq _ _ _ (hpre ⟨_, _⟩))⟩

/-- A trivial fibration of coCartesian sections gives marked extensions over every map of
parameters. -/
theorem hasMarkedExtensions_of_rlp_restrict {X S L Z Q : SSet.{u}} {q : X ⟶ S} {K : L.Subcomplex}
    {g : L ⊗ Z ⟶ S}
    (h : (MorphismProperty.monomorphisms SSet.{u}).rlp (coCartesianSectionsRestrict q g K.ι))
    (P : Q.Subcomplex) (z : Q ⟶ Z) :
    HasMarkedExtensions q (K.unionProd P)
      (markProd (Set.univ : Set (L _⦋1⦌)) (∅ : Set (Q _⦋1⦌))) (L ◁ z ≫ g) := by
  intro f hf hfM
  let iL : L ⊗ (P : SSet.{u}) ⟶ (K.unionProd P : SSet.{u}) := Subcomplex.unionProd.ι₁ K P
  let iK : (K : SSet.{u}) ⊗ Q ⟶ (K.unionProd P : SSet.{u}) := Subcomplex.unionProd.ι₂ K P
  obtain ⟨a, ha, haz⟩ := exists_hom_coCartesianSections (g := g) (iL ≫ f) (P.ι ≫ z)
    (by
      rw [Category.assoc, hf, Subcomplex.unionProd.ι₁_ι_assoc,
        MonoidalCategory.whiskerLeft_comp_assoc])
    fun e y => hfM (iL.app _ (e, (P : SSet.{u}).σ 0 y)) (Or.inl ⟨Set.mem_univ _, y.1, rfl⟩)
  obtain ⟨b, hb, hbz⟩ := exists_hom_coCartesianSections (g := K.ι ▷ Z ≫ g) (iK ≫ f) z
    (by rw [Category.assoc, hf, Subcomplex.unionProd.ι₂_ι_assoc, whisker_exchange_assoc])
    fun e y => hfM (iK.app _ (e, Q.σ 0 y)) (Or.inl ⟨Set.mem_univ _, y, rfl⟩)
  have sq : CommSq a P.ι (coCartesianSectionsRestrict q g K.ι) b := ⟨by
    refine coCartesianSections_hom_ext ?_ ?_
    · rw [uncurry_comp_coCartesianSectionsRestrict, ha, Category.assoc,
        MonoidalClosed.uncurry_natural_left, hb, ← Category.assoc, ← Category.assoc]
      exact congrArg (· ≫ f) ((cancel_mono (K.unionProd P).ι).1 (by
        rw [Category.assoc, Category.assoc, Subcomplex.unionProd.ι₁_ι,
          Subcomplex.unionProd.ι₂_ι, whisker_exchange]))
    · rw [Category.assoc, Category.assoc, hbz]
      exact (congrArg (a ≫ ·) (coCartesianSectionsRestrict_proj q g K.ι)).trans haz⟩
  have := h P.ι (MorphismProperty.monomorphisms.infer_property _)
  refine ⟨MonoidalClosed.uncurry (sq.lift ≫ (coCartesianSections q g).ι ≫ fst _ _), ?_, ?_, ?_⟩
  · apply (Subcomplex.unionProd.isPushout K P).hom_ext
    · refine (Subcomplex.unionProd.ι₁_ι_assoc _ _ _).trans ?_
      refine (MonoidalClosed.uncurry_natural_left _ _).symm.trans ?_
      rw [← Category.assoc, sq.fac_left, ha]
    · refine (Subcomplex.unionProd.ι₂_ι_assoc _ _ _).trans ?_
      refine (uncurry_comp_coCartesianSectionsRestrict K.ι sq.lift).symm.trans ?_
      rw [sq.fac_right, hb]
  · rw [uncurry_coCartesianSections_comp]
    refine congrArg (L ◁ · ≫ g) ?_
    refine ((congrArg (sq.lift ≫ ·) (coCartesianSectionsRestrict_proj q g K.ι)).symm.trans ?_)
    rw [← Category.assoc, sq.fac_right]
    exact hbz
  · rintro ⟨e, y⟩ (⟨-, y', hy⟩ | h')
    · obtain rfl : y = Q.σ 0 y' := hy
      exact isCoCartesianEdge_uncurry_coCartesianSections sq.lift e y'
    · exact absurd h'.1 (Set.notMem_empty _)

/-- Outside a proper simplicial subset some nondegenerate simplex has all lower simplices inside. -/
theorem exists_nonDegenerate_notMem {K : SSet.{u}} (L : K.Subcomplex) (hL : L ≠ ⊤) :
    ∃ (n : ℕ) (σ : K _⦋n⦌), σ ∈ K.nonDegenerate n ∧ σ ∉ L.obj _ ∧
      ∀ m < n, ∀ τ : K _⦋m⦌, τ ∈ L.obj _ := by
  classical
  have h : ∃ n, ∃ σ : K _⦋n⦌, σ ∉ L.obj _ := by
    by_contra! h
    exact hL (top_le_iff.1 fun d x _ => h d.unop.len x)
  obtain ⟨σ, hσ⟩ := Nat.find_spec h
  have hmin : ∀ m < Nat.find h, ∀ τ : K _⦋m⦌, τ ∈ L.obj _ := fun m hm τ => by
    by_contra hτ
    exact Nat.find_min h hm ⟨τ, hτ⟩
  refine ⟨_, σ, ?_, hσ, hmin⟩
  obtain ⟨m, f, hf, y, rfl⟩ := K.exists_nonDegenerate σ
  rcases (SimplexCategory.len_le_of_epi f).lt_or_eq with hm | hm
  · exact absurd (L.map f.op (hmin m hm y.1)) hσ
  · obtain rfl : m = Nat.find h := hm
    obtain rfl : f = 𝟙 _ := SimplexCategory.eq_id_of_epi f
    simp only [op_id, CategoryTheory.Functor.map_id_apply]
    exact y.2

/-- A nondegenerate simplex with boundary in `L` and outside of it: exactly the epimorphic images
are outside. -/
theorem map_mem_iff_not_epi {K : SSet.{u}} {n : ℕ} {σ : K _⦋n⦌} {L : K.Subcomplex}
    (hσ : σ ∉ L.obj _)
    (hmin : ∀ m < n, ∀ τ : K _⦋m⦌, τ ∈ L.obj _) {d : SimplexCategory} (θ : d ⟶ ⦋n⦌) :
    K.map θ.op σ ∈ L.obj _ ↔ ¬ Epi θ := by
  refine ⟨fun h he => ?_, fun h => ?_⟩
  · obtain ⟨⟨s⟩⟩ := isSplitEpi_of_epi θ
    have h' := L.map s.section_.op h
    rw [Set.mem_preimage, ← Functor.map_comp_apply, ← op_comp, s.id, op_id,
      Functor.map_id_apply] at h'
    exact hσ h'
  · rw [SimplexCategory.epi_iff_surjective] at h
    obtain _ | m := n
    · exact absurd (fun i => ⟨0, Subsingleton.elim (α := Fin 1) _ _⟩) h
    · obtain ⟨i, θ', rfl⟩ := SimplexCategory.eq_comp_δ_of_not_surjective θ h
      rw [op_comp, Functor.map_comp_apply]
      exact L.map θ'.op (hmin m m.lt_succ_self _)

namespace diagramMappingSimplex

variable {C : Type u} [Category.{v} C] {G G' : C ⥤ SSet.{max u v}}
  {K : SSet.{max u v}} {b : K ⟶ nerve Cᵒᵖ}

/-- The value of the diagram along the last map of a chain is the identity at the last object. -/
theorem bijective_map_last {n : ℕ} (ch : ComposableArrows Cᵒᵖ n) {d : SimplexCategoryᵒᵖ}
    (i : Fin (n + 1)) (h : i ≤ Fin.last n) (hi : i = Fin.last n) :
    Function.Bijective ((G.map (ch.map (homOfLE h)).unop).app d) := by
  subst hi
  have e : (G.map (ch.map (homOfLE h)).unop).app d = 𝟙 _ := by
    rw [show homOfLE h = 𝟙 _ from rfl, ch.map_id, unop_id, G.map_id]
    rfl
  rw [e]
  exact Function.bijective_id

/-- An epimorphism onto a simplex sends the last vertex to the last vertex. -/
theorem toOrderHom_last_of_epi {m n : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) [Epi θ] :
    θ.toOrderHom (Fin.last m) = Fin.last n := by
  obtain ⟨j, hj⟩ := (SimplexCategory.epi_iff_surjective (f := θ)).1 inferInstance (Fin.last n)
  exact le_antisymm (Fin.le_last _) (hj.symm.le.trans (θ.toOrderHom.monotone (Fin.le_last j)))

/-- A map of diagrams carries cells to cells. -/
theorem cell_app_pairsMap (ι : G' ⟶ G) {n : ℕ} (σ : K _⦋n⦌) {d : SimplexCategoryᵒᵖ}
    (z : (G'.obj ((b.app (op ⦋n⦌) σ : ComposableArrows Cᵒᵖ n).obj (Fin.last n)).unop).obj d)
    (a : (Δ[n] : SSet.{max u v}).obj d) :
    (cell b G σ).app d ((ι.app _).app d z, a) =
      (pairsMap ι).app d ((cell b G' σ).app d (z, a)) := by
  refine Subtype.ext (Prod.ext rfl (Sigma.ext rfl (heq_of_eq ?_)))
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app (ι.naturality _) d) z).symm

variable {n : ℕ} (σ : K _⦋n⦌)

/-- The pairs over an epimorphic image of a simplex come from its cell. -/
theorem exists_cell_app_eq {d : SimplexCategoryᵒᵖ} (a : (Δ[n] : SSet.{max u v}).obj d)
    (ha : (stdSimplex.objEquiv a).toOrderHom (Fin.last _) = Fin.last n)
    (p : (pairs b G : SSet.{max u v}).obj d) (hp : p.1.1 = K.map (stdSimplex.objEquiv a).op σ) :
    ∃ z, (cell b G σ).app d (z, a) = p := by
  obtain ⟨⟨k, c, x⟩, hk⟩ := p
  dsimp only at hp
  subst hp
  obtain rfl : c = (nerve Cᵒᵖ).map (stdSimplex.objEquiv a).op (b.app _ σ) :=
    (show _ = c from hk).symm.trans (NatTrans.naturality_apply b _ σ)
  obtain ⟨z, hz⟩ := (bijective_map_last (G := G) (b.app _ σ : ComposableArrows Cᵒᵖ n) _
    (Fin.le_last _) ha).2 x
  exact ⟨z, Subtype.ext (Prod.ext rfl (Sigma.ext rfl (heq_of_eq hz)))⟩

variable {σ}

/-- Cells are injective on the interiors of nondegenerate simplices. -/
theorem cell_app_injective (hσ : σ ∈ K.nonDegenerate n) {d : SimplexCategoryᵒᵖ}
    {z z' : (G.obj ((b.app (op ⦋n⦌) σ : ComposableArrows Cᵒᵖ n).obj (Fin.last n)).unop).obj d}
    {a a' : (Δ[n] : SSet.{max u v}).obj d} (ha : Epi (stdSimplex.objEquiv a))
    (ha' : Epi (stdSimplex.objEquiv a'))
    (h : (cell b G σ).app d (z, a) = (cell b G σ).app d (z', a')) : z = z' ∧ a = a' := by
  have he : stdSimplex.objEquiv a = stdSimplex.objEquiv a' :=
    K.unique_nonDegenerate_map _ (stdSimplex.objEquiv a) ⟨σ, hσ⟩ rfl (stdSimplex.objEquiv a')
      ⟨σ, hσ⟩ (congrArg (fun p => p.1.1) h)
  obtain rfl : a = a' := stdSimplex.objEquiv.injective he
  refine ⟨(bijective_map_last (G := G) (b.app _ σ : ComposableArrows Cᵒᵖ n) _ (Fin.le_last _)
    (toOrderHom_last_of_epi (stdSimplex.objEquiv a))).1 ?_, rfl⟩
  exact eq_of_heq (Sigma.ext_iff.1 (congrArg (fun p => p.1.2) h)).2

/-- The pairs over `L` together with those of the subdiagram. -/
abbrev part (ι : G' ⟶ G) (L : K.Subcomplex) : (pairs b G : SSet.{max u v}).Subcomplex :=
  L.preimage ((pairs b G).ι ≫ fst _ _) ⊔ Subcomplex.range (pairsMap ι)

theorem part_mono (ι : G' ⟶ G) {L L' : K.Subcomplex} (h : L ≤ L') :
    part (b := b) ι L ≤ part ι L' :=
  sup_le_sup_right (fun _ _ hx => h _ hx) _

/-- The part already filled on a cell is the boundary and the subdiagram. -/
theorem preimage_cell_part (ι : G' ⟶ G) {L : K.Subcomplex} (hσ₀ : σ ∈ K.nonDegenerate n)
    (hσ : σ ∉ L.obj _) (hmin : ∀ m < n, ∀ τ : K _⦋m⦌, τ ∈ L.obj _) :
    (part (b := b) ι L).preimage (cell b G σ) =
      (Subcomplex.range (ι.app ((b.app (op ⦋n⦌) σ :
        ComposableArrows Cᵒᵖ n).obj (Fin.last n)).unop)).unionProd (boundary n) := by
  ext d ⟨z, a⟩
  refine Iff.trans ?_ (Subcomplex.mem_unionProd_iff _ _ _).symm
  have hbd : a ∈ (boundary n).obj d ↔ ¬ Epi (stdSimplex.objEquiv a) := by
    rw [SimplexCategory.epi_iff_surjective]
    rfl
  refine ⟨fun h => ?_, fun h => ?_⟩
  · by_cases ha : Epi (stdSimplex.objEquiv a)
    · rcases h with h | ⟨p', hp'⟩
      · exact absurd ha ((map_mem_iff_not_epi hσ hmin _).1 h)
      · obtain ⟨z', hz'⟩ := exists_cell_app_eq (G := G') σ a (toOrderHom_last_of_epi _) p'
          (congrArg (fun p => p.1.1) hp')
        refine Or.inr ⟨z', (cell_app_injective (b := b) hσ₀ ha ha ?_).1⟩
        refine (cell_app_pairsMap (b := b) ι σ z' a).trans ?_
        exact (congrArg ((pairsMap ι).app d) hz').trans hp'
    · exact Or.inl (hbd.2 ha)
  · rcases h with h | ⟨z', rfl⟩
    · exact Or.inl ((map_mem_iff_not_epi hσ hmin _).2 (hbd.1 h))
    · exact Or.inr ⟨(cell b G' σ).app d (z', a),
        (cell_app_pairsMap (b := b) ι σ z' a).symm⟩

variable {D Z S M : SSet.{max u v}} {q : M ⟶ S} {ν : K ⟶ Z}
  {α : G ⟶ (CategoryTheory.Functor.const C).obj D} {χ : D ⊗ Z ⟶ S} {ι : G' ⟶ G}

/-- A family on a part extends over one more simplex. -/
theorem exists_family_step
    (hι : ∀ c, (MorphismProperty.monomorphisms SSet.{max u v}).rlp
      (coCartesianSectionsRestrict q (α.app c ▷ Z ≫ χ) (Subcomplex.range (ι.app c)).ι))
    {L : K.Subcomplex} (hσ₀ : σ ∈ K.nonDegenerate n) (hσ : σ ∉ L.obj _)
    (hmin : ∀ m < n, ∀ τ : K _⦋m⦌, τ ∈ L.obj _)
    (f : (part (b := b) ι L : SSet.{max u v}) ⟶ M)
    (hf : IsFamily ν α χ q (part ι L).ι f) :
    ∃ (L' : K.Subcomplex) (hL : L ≤ L') (f' : (part (b := b) ι L' : SSet.{max u v}) ⟶ M),
      σ ∈ L'.obj _ ∧ IsFamily ν α χ q (part ι L').ι f' ∧
        Subcomplex.homOfLE (part_mono ι hL) ≫ f' = f := by
  let c := ((b.app (op ⦋n⦌) σ : ComposableArrows Cᵒᵖ n).obj (Fin.last n)).unop
  let B : (G.obj c ⊗ (Δ[n] : SSet.{max u v})).Subcomplex := (part ι L).preimage (cell b G σ)
  have hB : B = (Subcomplex.range (ι.app c)).unionProd (boundary n) :=
    preimage_cell_part ι hσ₀ hσ hmin
  let toPart : (B : SSet.{max u v}) ⟶ (part (b := b) ι L : SSet.{max u v}) :=
    Subcomplex.lift (B.ι ≫ cell b G σ) (by rintro d _ ⟨x, rfl⟩; exact x.2)
  have hcell := cell_pairsBase (b := b) ν α χ σ
  obtain ⟨F, hF, hFq, hFe⟩ := hasMarkedExtensions_of_rlp_restrict (hι c) (boundary n)
    (SSet.yonedaEquiv.symm σ ≫ ν) (Subcomplex.homOfLE hB.ge ≫ toPart ≫ f)
    (by
      rw [Category.assoc, Category.assoc, hf.comp]
      exact congrArg (fun w => Subcomplex.homOfLE hB.ge ≫ B.ι ≫ w) hcell)
    (by
      rintro ⟨⟨z, t⟩, he⟩ (⟨-, t', ht⟩ | h')
      · obtain rfl : t = (Δ[n] : SSet.{max u v}).σ 0 t' := ht
        exact hf.edge _ ⟨_, cell_app_fst_degenerate σ z t'⟩
      · exact absurd h'.1 (Set.notMem_empty _))
  -- on the filled part the new values are the old ones
  have hagree : ∀ (d : SimplexCategoryᵒᵖ) (x : (G.obj c ⊗ (Δ[n] : SSet.{max u v})).obj d)
      (h : (cell b G σ).app d x ∈ (part ι L).obj d), f.app d ⟨_, h⟩ = F.app d x := fun d x h => by
    have hx : x ∈ ((Subcomplex.range (ι.app c)).unionProd (boundary n)).obj d := hB ▸ h
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app hF d) ⟨x, hx⟩).symm
  obtain ⟨g, hgP, hgw⟩ := exists_desc_sup_range (part ι L) (cell b G σ) f F hagree
    fun d x x' hxx hx => by
      have hepi : ∀ y : (G.obj c ⊗ (Δ[n] : SSet.{max u v})).obj d,
          (cell b G σ).app d y ∉ (part ι L).obj d → Epi (stdSimplex.objEquiv y.2) := fun y hy => by
        by_contra he
        exact hy (Or.inl ((map_mem_iff_not_epi hσ hmin _).2 he))
      obtain ⟨h₁, h₂⟩ := cell_app_injective (b := b) hσ₀ (hepi x hx) (hepi x' (hxx ▸ hx)) hxx
      exact Prod.ext h₁ h₂
  let L' : K.Subcomplex := L ⊔ Subcomplex.range (SSet.yonedaEquiv.symm σ)
  have hle : part (b := b) ι L' ≤ part ι L ⊔ Subcomplex.range (cell b G σ) := by
    rintro d p (hp | hp)
    · rcases hp with hp | ⟨a, ha⟩
      · exact Or.inl (Or.inl hp)
      · by_cases hpL : p ∈ (part ι L).obj d
        · exact Or.inl hpL
        · have hk : p.1.1 = K.map (stdSimplex.objEquiv a).op σ := ha.symm
          have hepi : Epi (stdSimplex.objEquiv a) := by
            by_contra he
            exact hpL (Or.inl (show p.1.1 ∈ L.obj d from
              hk ▸ (map_mem_iff_not_epi hσ hmin _).2 he))
          obtain ⟨z, hz⟩ := exists_cell_app_eq σ a (toOrderHom_last_of_epi _) p hk
          exact Or.inr ⟨(z, a), hz⟩
    · exact Or.inl (Or.inr hp)
  refine ⟨L', le_sup_left, Subcomplex.homOfLE hle ≫ g, Or.inr ⟨stdSimplex.objEquiv.symm (𝟙 _),
    yonedaEquiv_symm_app_id σ⟩, ⟨?_, ?_⟩, ?_⟩
  · ext d ⟨p, hp⟩
    rcases hle _ hp with h | ⟨x, rfl⟩
    · refine (congrArg (q.app d) (hgP d p h)).trans ?_
      exact ConcreteCategory.congr_hom (NatTrans.congr_app hf.comp d) ⟨p, h⟩
    · refine (congrArg (q.app d) (hgw d x)).trans ?_
      refine (ConcreteCategory.congr_hom (NatTrans.congr_app hFq d) x).trans ?_
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app hcell d) x).symm
  · rintro ⟨p, hp⟩ ⟨s, hs⟩
    by_cases hpL : p ∈ (part ι L).obj _
    · exact (congrArg (IsCoCartesianEdge q) (hgP _ p hpL)).mpr (hf.edge ⟨p, hpL⟩ ⟨s, hs⟩)
    · obtain ⟨⟨z, t⟩, rfl⟩ := (hle _ hp).resolve_left hpL
      refine (congrArg (IsCoCartesianEdge q) (hgw _ (z, t))).mpr (hFe _ (Or.inl
        ⟨Set.mem_univ _, ?_⟩))
      obtain _ | n := n
      · exact ⟨stdSimplex.obj₀Equiv.symm 0,
          SSet.stdSimplex.ext _ _ fun _ => Subsingleton.elim (α := Fin 1) _ _⟩
      · -- a degenerate image of a nondegenerate simplex is not an epimorphic one
        have hepi : Epi (stdSimplex.objEquiv t) := by
          by_contra he
          exact hpL (Or.inl ((map_mem_iff_not_epi hσ hmin _).2 he))
        have hle' := SimplexCategory.len_le_of_epi (stdSimplex.objEquiv t)
        obtain _ | n := n
        · obtain rfl : t = stdSimplex.objEquiv.symm (𝟙 _) :=
            stdSimplex.objEquiv.injective (((stdSimplex.objEquiv).apply_symm_apply _).symm ▸
              SimplexCategory.eq_id_of_epi (stdSimplex.objEquiv t))
          refine absurd ?_ hσ₀
          have e : σ = K.σ 0 s := (yonedaEquiv_symm_app_id σ).symm.trans hs
          rw [e]
          exact SSet.σ_mem_degenerate _ _ _
        · simp at hle'
  · ext d ⟨p, hp⟩
    exact hgP d p hp

/-- **Extension of families along a subdiagram.** If coCartesian sections extend stably from
every `G' c` to `G c`, a family on the pairs over `L` and of the subdiagram extends to all pairs. -/
theorem exists_family_extension
    (hι : ∀ c, (MorphismProperty.monomorphisms SSet.{max u v}).rlp
      (coCartesianSectionsRestrict q (α.app c ▷ Z ≫ χ) (Subcomplex.range (ι.app c)).ι))
    (L : K.Subcomplex) (f : (part (b := b) ι L : SSet.{max u v}) ⟶ M)
    (hf : IsFamily ν α χ q (part ι L).ι f) :
    ∃ Φ : (pairs b G : SSet.{max u v}) ⟶ M,
      IsFamily ν α χ q (𝟙 _) Φ ∧ (part ι L).ι ≫ Φ = f := by
  classical
  let E := {x : Σ L' : K.Subcomplex, (part (b := b) ι L' : SSet.{max u v}) ⟶ M //
    IsFamily ν α χ q (part ι x.1).ι x.2 ∧
      ∃ h : L ≤ x.1, Subcomplex.homOfLE (part_mono ι h) ≫ x.2 = f}
  let r : E → E → Prop := fun x y =>
    ∃ h : x.1.1 ≤ y.1.1, Subcomplex.homOfLE (part_mono ι h) ≫ y.1.2 = x.1.2
  have htrans : ∀ {x y z : E}, r x y → r y z → r x z := fun {x y z} h h' =>
    ⟨h.1.trans h'.1, by rw [← h.2, ← h'.2]; rfl⟩
  obtain ⟨⟨⟨L', f'⟩, hf', hLL', hrest⟩, hmax⟩ := exists_maximal_of_chains_bounded (r := r)
    (fun c hc => by
      rcases c.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
      · exact ⟨⟨⟨L, f⟩, hf, le_rfl, rfl⟩, fun a ha => absurd ha (Set.notMem_empty a)⟩
      let U : K.Subcomplex := ⨆ x : c, x.1.1.1
      have hU : part (b := b) ι U = ⨆ x : c, part (b := b) ι x.1.1.1 := by
        refine le_antisymm ?_ (iSup_le fun x => part_mono ι (le_iSup (fun y : c => y.1.1.1) x))
        rintro d p (hp | hp)
        · have hp' : p.1.1 ∈ (⨆ x : c, x.1.1.1 : K.Subcomplex).obj d := hp
          rw [Subfunctor.iSup_obj, Set.mem_iUnion] at hp' ⊢
          obtain ⟨x, hx⟩ := hp'
          exact ⟨x, Or.inl hx⟩
        · simp only [Subfunctor.iSup_obj, Set.mem_iUnion]
          exact ⟨⟨x₀, hx₀⟩, Or.inr hp⟩
      obtain ⟨g, hg⟩ := exists_desc_iSup (fun x : c => part (b := b) ι x.1.1.1)
        (fun x => x.1.1.2) fun x y d p hx hy => by
          rcases eq_or_ne x y with rfl | hne
          · rfl
          · rcases hc x.2 y.2 (fun h => hne (Subtype.ext h)) with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
            · exact (ConcreteCategory.congr_hom (NatTrans.congr_app h₂ d) ⟨p, hx⟩).symm
            · exact ConcreteCategory.congr_hom (NatTrans.congr_app h₂ d) ⟨p, hy⟩
      have hr : ∀ (x : E) (hx : x ∈ c),
          Subcomplex.homOfLE (part_mono ι (le_iSup (fun y : c => y.1.1.1) ⟨x, hx⟩)) ≫
            Subcomplex.homOfLE hU.le ≫ g = x.1.2 := fun x hx => by
        ext d ⟨p, hp⟩
        exact hg ⟨x, hx⟩ d p hp _
      refine ⟨⟨⟨U, Subcomplex.homOfLE hU.le ≫ g⟩, ⟨?_, ?_⟩, ?_⟩,
        fun a ha => ⟨le_iSup (fun y : c => y.1.1.1) ⟨a, ha⟩, hr a ha⟩⟩
      · ext d ⟨p, hp⟩
        have hp' := hU.le _ hp
        simp only [Subfunctor.iSup_obj, Set.mem_iUnion] at hp'
        obtain ⟨x, hx⟩ := hp'
        refine (congrArg (q.app d) (hg x d p hx _)).trans ?_
        exact ConcreteCategory.congr_hom (NatTrans.congr_app x.1.2.1.comp d) ⟨p, hx⟩
      · rintro ⟨p, hp⟩ he
        have hp' := hU.le _ hp
        simp only [Subfunctor.iSup_obj, Set.mem_iUnion] at hp'
        obtain ⟨x, hx⟩ := hp'
        exact (congrArg (IsCoCartesianEdge q) (hg x _ p hx _)).mpr (x.1.2.1.edge ⟨p, hx⟩ he)
      · obtain ⟨-, h₀, h₀'⟩ := x₀.2
        exact ⟨h₀.trans (le_iSup (fun y : c => y.1.1.1) ⟨x₀, hx₀⟩),
          (congrArg (Subcomplex.homOfLE (part_mono ι h₀) ≫ ·) (hr x₀ hx₀)).trans h₀'⟩)
    htrans
  by_cases htop : L' = ⊤
  · subst htop
    have htop' : (⊤ : (pairs b G : SSet.{max u v}).Subcomplex) ≤ part ι ⊤ :=
      fun _ _ _ => Or.inl trivial
    let j : (pairs b G : SSet.{max u v}) ⟶ (part (b := b) ι ⊤ : SSet.{max u v}) :=
      Subcomplex.lift (𝟙 _) (le_top.trans htop')
    exact ⟨j ≫ f', hf'.comp_left ν α χ j, hrest⟩
  · obtain ⟨n, σ, hσ₀, hσ, hmin⟩ := exists_nonDegenerate_notMem L' htop
    obtain ⟨L'', hle, f'', hσ'', hf'', hr''⟩ := exists_family_step hι hσ₀ hσ hmin f' hf'
    obtain ⟨h, -⟩ := hmax ⟨⟨L'', f''⟩, hf'', hLL'.trans hle, by rw [← hrest, ← hr'']; rfl⟩
      ⟨hle, hr''⟩
    exact absurd (h _ hσ'') hσ

end diagramMappingSimplex

end InfinityCat

end
