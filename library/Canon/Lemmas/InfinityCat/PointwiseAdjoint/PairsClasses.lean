import Canon.Lemmas.HigherCat.DiscretePullback
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.PairsMap
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.SectionClasses

/-!
# The pointwise criterion on morphisms of coCartesian sections

Let `F` restrict coCartesian sections along `z : Z ⟶ K` and let `ε : F b ⟶ N` be a morphism.  The
composites with `ε` of the arrows into values of `b` give a map out of pairs.  If composition
with it is a weak equivalence on the arrows out of every vertex of `K`, then `f ↦ F f ≫ ε` is a
bijection from morphisms `a ⟶ b` to morphisms `F a ⟶ N` of the homotopy categories: `b` is then
the value at `N` of the right adjoint of `F`, computed pointwise.

## Main results

* `InfinityCat.sectionsAt.exists_composite`: the map out of pairs.
* `InfinityCat.sectionsAt.homMk_comp_of_prism`: composites from prisms of sections.
* `InfinityCat.sectionsAt.bijective_of_image`: the criterion for a map of classes.
* `InfinityCat.sectionsAt.bijective_map_comp`: the criterion.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Limits Opposite
open SSet.ArrowRetraction

noncomputable section

namespace InfinityCat

variable {K Z B E T : SSet.{u}}

/-- A vertex of a space of maps over the base, as a map. -/
abbrev mapOverVertex {S X : SSet.{u}} {p : S ⟶ B} {r : X ⟶ B} (x : (mapOver p r) _⦋0⦌) : S ⟶ X :=
  lift (𝟙 S) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ x.1

/-- A map over the base as a vertex of the space of maps. -/
abbrev vertexOfMap {S X : SSet.{u}} {p : S ⟶ B} {r : X ⟶ B} (f : S ⟶ X) (hf : f ≫ r = p) :
    (mapOver p r) _⦋0⦌ :=
  ⟨fst _ _ ≫ f, by rw [Category.assoc, hf]⟩

/-- A vertex is the vertex of its map. -/
theorem vertexOfMap_mapOverVertex {S X : SSet.{u}} {p : S ⟶ B} {r : X ⟶ B}
    (x : (mapOver p r) _⦋0⦌) (hx : mapOverVertex x ≫ r = p) :
    vertexOfMap (mapOverVertex x) hx = x := by
  refine Subtype.ext ?_
  change fst S Δ[0] ≫ lift (𝟙 S) _ ≫ x.1 = x.1
  rw [← Category.assoc]
  refine (congrArg (· ≫ x.1) ?_).trans (Category.id_comp _)
  exact CartesianMonoidalCategory.hom_ext _ _ (by simp)
    (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)

/-- A vertex lies over the base. -/
theorem mapOverVertex_comp {S X : SSet.{u}} {p : S ⟶ B} {r : X ⟶ B}
    (x : (mapOver p r) _⦋0⦌) : mapOverVertex x ≫ r = p := by
  rw [mapOverVertex, Category.assoc, x.2, lift_fst_assoc, Category.id_comp]

/-- An edge of a space of maps is a homotopy between the maps of its ends. -/
theorem exists_homotopy_of_mapOverEdge {S X : SSet.{u}} {p : S ⟶ B} {r : X ⟶ B}
    {x y : (mapOver p r) _⦋0⦌} (e : Edge x y) :
    ∃ H : S ⊗ Δ[1] ⟶ X, H ≫ r = fst _ _ ≫ p ∧ ι₀ ≫ H = mapOverVertex x ∧
      ι₁ ≫ H = mapOverVertex y := by
  refine ⟨e.edge.1, e.edge.2, ?_, ?_⟩
  · rw [mapOverVertex, ← congrArg Subtype.val e.src_eq]
    change _ = lift (𝟙 S) _ ≫ (S ◁ stdSimplex.δ 1) ≫ e.edge.1
    rw [← Category.assoc _ (S ◁ _), lift_whiskerLeft, stdSimplex.δ_one_eq_const, comp_const]
    rfl
  · rw [mapOverVertex, ← congrArg Subtype.val e.tgt_eq]
    change _ = lift (𝟙 S) _ ≫ (S ◁ stdSimplex.δ 0) ≫ e.edge.1
    rw [← Category.assoc _ (S ◁ _), lift_whiskerLeft, stdSimplex.δ_zero_eq_const, comp_const]
    rfl

/-- A homotopy over constant paths of the base connects the vertices of its ends. -/
theorem π₀_mk_eq_of_homotopy {S X : SSet.{u}} {p : S ⟶ B} {r : X ⟶ B}
    {x y : (mapOver p r) _⦋0⦌} (H : S ⊗ Δ[1] ⟶ X) (hH : H ≫ r = fst _ _ ≫ p)
    (h₀ : ι₀ ≫ H = mapOverVertex x) (h₁ : ι₁ ≫ H = mapOverVertex y) :
    π₀.mk x = π₀.mk y := by
  let e : (mapOver p r) _⦋1⦌ := ⟨H, hH⟩
  refine π₀.sound (Edge.mk e ?_ ?_)
  · rw [← vertexOfMap_mapOverVertex x (mapOverVertex_comp x)]
    refine Subtype.ext ?_
    change (S ◁ stdSimplex.δ 1) ≫ H = fst _ _ ≫ mapOverVertex x
    rw [← h₀, stdSimplex.δ_one_eq_const, ← Category.assoc]
    refine congrArg (· ≫ H) ?_
    exact CartesianMonoidalCategory.hom_ext _ _ (by simp [SSet.ι₀]) (by simp [SSet.ι₀, comp_const])
  · rw [← vertexOfMap_mapOverVertex y (mapOverVertex_comp y)]
    refine Subtype.ext ?_
    change (S ◁ stdSimplex.δ 0) ≫ H = fst _ _ ≫ mapOverVertex y
    rw [← h₁, stdSimplex.δ_zero_eq_const, ← Category.assoc]
    refine congrArg (· ≫ H) ?_
    exact CartesianMonoidalCategory.hom_ext _ _ (by simp [SSet.ι₁]) (by simp [SSet.ι₁, comp_const])

namespace sectionsAt

variable {q : E ⟶ B} {G : K ⊗ T ⟶ B} {G' : Z ⊗ T ⟶ B} {t : T _⦋0⦌} {z : Z ⟶ K}
  {F : (sectionsAt q G t : SSet.{u}) ⟶ (sectionsAt q G' t : SSet.{u})}

/-- A restriction carries a section to its composite. -/
theorem value_app (hF : Z ◁ F ≫ family q G' t = z ▷ _ ≫ family q G t)
    (a : (sectionsAt q G t : SSet.{u}) _⦋0⦌) :
    value q G' t (F.app _ a) = z ≫ value q G t a := by
  rw [value, ← const_comp, ← lift_whiskerLeft_assoc, hF, value, lift_whiskerRight_assoc,
    comp_lift_assoc, Category.comp_id, Category.id_comp, comp_const]

/-- A restriction carries the cylinder of an edge to its composite. -/
theorem cylinder_map (hF : Z ◁ F ≫ family q G' t = z ▷ _ ≫ family q G t)
    {a b : (sectionsAt q G t : SSet.{u}) _⦋0⦌} (e : Edge a b) :
    cylinder (e.map F) = z ▷ Δ[1] ≫ cylinder e := by
  have h : (SSet.yonedaEquiv.symm (e.map F).edge : Δ[1] ⟶ _) =
      SSet.yonedaEquiv.symm e.edge ≫ F :=
    SSet.yonedaEquiv.injective ((Equiv.apply_symm_apply _ _).trans
      (((SSet.yonedaEquiv_comp _ _).trans
        (congrArg (F.app _) (Equiv.apply_symm_apply _ _))).symm))
  rw [cylinder, h, MonoidalCategory.whiskerLeft_comp, Category.assoc, hF, whisker_exchange_assoc]

variable {a b : (sectionsAt q G t : SSet.{u}) _⦋0⦌} {N : (sectionsAt q G' t : SSet.{u}) _⦋0⦌}

/-- The pairs of an arrow into a value of `b` and a point of `Z` at which it is taken. -/
abbrev arrowPoints (a b : (sectionsAt q G t : SSet.{u}) _⦋0⦌) (z : Z ⟶ K) : SSet.{u} :=
  pullback (sectionArrows.proj q (value q G t a) (value q G t b)) z

/-- **Composites with `ε`**: a map out of pairs with the prism that exhibits its composites. -/
theorem exists_composite [InnerFibration q]
    (hF : Z ◁ F ≫ family q G' t = z ▷ _ ≫ family q G t) (ε : Edge (F.app _ b) N) :
    ∃ (c : arrowPoints a b z ⟶ sectionArrows q (value q G' t (F.app _ a)) (value q G' t N))
      (P : arrowPoints a b z ⊗ Δ[2] ⟶ E),
      c ≫ sectionArrows.proj q _ _ = pullback.snd _ z ∧
      P ≫ q = fst _ _ ≫ pullback.snd _ z ≫ base G' t ∧
      (_ ◁ stdSimplex.δ 2) ≫ P =
        (β_ _ Δ[1]).hom ≫ sectionArrows.arrow (pullback.fst _ z) ∧
      (_ ◁ stdSimplex.δ 0) ≫ P = pullback.snd _ z ▷ Δ[1] ≫ cylinder ε ∧
      (_ ◁ stdSimplex.δ 1) ≫ P = (β_ _ Δ[1]).hom ≫ sectionArrows.arrow c := by
  let L := arrowPoints a b z
  let w : L ⟶ Z := pullback.snd _ z
  let f : L ⟶ sectionArrows q (value q G t a) (value q G t b) := pullback.fst _ z
  have hw : f ≫ sectionArrows.proj q _ _ = w ≫ z := pullback.condition
  have hbase : base G' t = z ≫ base G t := by
    rw [← value_comp (F.app _ a), value_app hF, Category.assoc, value_comp]
  let A : L ⊗ Δ[1] ⟶ E := (β_ _ _).hom ≫ sectionArrows.arrow f
  have hA : A ≫ q = fst _ _ ≫ w ≫ base G' t := by
    rw [Category.assoc, sectionArrows.arrow_comp_proj, reassoc_of% hw, value_comp, hbase,
      braiding_hom_snd_assoc]
  have h : ι₁ ≫ A = ι₀ ≫ w ▷ Δ[1] ≫ cylinder ε := by
    rw [ι₀_comp_assoc, ι₀_cylinder, value_app hF, SSet.ι₁, ← Category.assoc, lift_braiding_hom,
      sectionArrows.endIncl_one_arrow, reassoc_of% hw]
  obtain ⟨P, hPq, hP₂, hP₀⟩ := exists_vertical_comp q A (w ▷ Δ[1] ≫ cylinder ε) (w ≫ base G' t) hA
    (by rw [Category.assoc, cylinder_comp, whiskerRight_fst_assoc]) h
  obtain ⟨c, hc, hc'⟩ := sectionArrows.exists_lift (q := q) (a := value q G' t (F.app _ a))
    (b := value q G' t N) w ((β_ Δ[1] L).hom ≫ (L ◁ stdSimplex.δ 1) ≫ P)
    (by
      rw [← Category.assoc, endIncl_braiding, ← SSet.ι₀, ← Category.assoc,
        show ι₀ ≫ L ◁ stdSimplex.δ 1 = ι₀ ≫ L ◁ stdSimplex.δ 2 from
          CartesianMonoidalCategory.hom_ext _ _ (by simp) (by
            simp [SSet.ι₀, const_comp]
            congr 1), Category.assoc, hP₂, SSet.ι₀, ← Category.assoc, lift_braiding_hom,
        sectionArrows.endIncl_zero_arrow, reassoc_of% hw, value_app hF])
    (by
      rw [← Category.assoc, endIncl_braiding, ← SSet.ι₁, ← Category.assoc,
        show ι₁ ≫ L ◁ stdSimplex.δ 1 = ι₁ ≫ L ◁ stdSimplex.δ 0 from
          CartesianMonoidalCategory.hom_ext _ _ (by simp) (by
            simp [SSet.ι₁, const_comp]
            congr 1), Category.assoc, hP₀, ι₁_comp_assoc, ι₁_cylinder])
    (by
      rw [Category.assoc, Category.assoc, hPq, whiskerLeft_fst_assoc, braiding_hom_fst_assoc,
        value_comp])
  exact ⟨c, P, hc, hPq, hP₂, hP₀, by rw [hc', SymmetricCategory.symmetry_assoc]⟩

/-- A prism of sections over the base exhibits the composite in the homotopy category. -/
theorem homMk_comp_of_prism {x₁ x₂ x₃ : (sectionsAt q G' t : SSet.{u}) _⦋0⦌} (e₁₂ : Edge x₁ x₂)
    (e₂₃ : Edge x₂ x₃) (e₁₃ : Edge x₁ x₃) (l : Z ⊗ Δ[2] ⟶ E)
    (hl : l ≫ q = fst _ _ ≫ base G' t) (h₂ : (Z ◁ stdSimplex.δ 2) ≫ l = cylinder e₁₂)
    (h₀ : (Z ◁ stdSimplex.δ 0) ≫ l = cylinder e₂₃)
    (h₁ : (Z ◁ stdSimplex.δ 1) ≫ l = cylinder e₁₃) :
    Truncated.HomotopyCategory.homMk e₁₂.toTruncated ≫
        Truncated.HomotopyCategory.homMk e₂₃.toTruncated =
      Truncated.HomotopyCategory.homMk e₁₃.toTruncated := by
  have hv : ∀ v : (Δ[2] : SSet.{u}) _⦋0⦌, ∃ x, lift (𝟙 Z) (SSet.const v) ≫ l = value q G' t x := by
    intro v
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
    have hpt : ∀ (j : Fin 3) (k : Fin 2) (i : Fin 3),
        (stdSimplex.δ j : Δ[1] ⟶ Δ[2]).app _ (stdSimplex.obj₀Equiv.symm k) =
          stdSimplex.obj₀Equiv.symm i →
        lift (𝟙 Z) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ l =
          lift (𝟙 Z) (SSet.const (stdSimplex.obj₀Equiv.symm k)) ≫ (Z ◁ stdSimplex.δ j) ≫ l := by
      intro j k i h
      rw [← Category.assoc _ (Z ◁ _), lift_whiskerLeft, const_comp, h]
    match i with
    | 0 =>
      exact ⟨_, (hpt 2 0 0 (stdSimplex.objEquiv.injective (by ext (l : Fin 1); fin_cases l; rfl))).trans
        (by rw [h₂]; exact ι₀_cylinder e₁₂)⟩
    | 1 =>
      exact ⟨_, (hpt 2 1 1 (stdSimplex.objEquiv.injective (by ext (l : Fin 1); fin_cases l; rfl))).trans
        (by rw [h₂]; exact ι₁_cylinder e₁₂)⟩
    | 2 =>
      exact ⟨_, (hpt 1 1 2 (stdSimplex.objEquiv.injective (by ext (l : Fin 1); fin_cases l; rfl))).trans
        (by rw [h₁]; exact ι₁_cylinder e₁₃)⟩
  obtain ⟨φ, hφ⟩ := exists_lift (q := q) (G := G') (t := t) l
    hl
    (fun v e' => by
      obtain ⟨x, hx⟩ := hv v
      rw [hx]
      exact isCoCartesianEdge_value x e')
  have hface : ∀ (i : Fin 3) {x y : (sectionsAt q G' t : SSet.{u}) _⦋0⦌} (d' : Edge x y),
      (Z ◁ stdSimplex.δ i) ≫ l = cylinder d' →
      (sectionsAt q G' t : SSet.{u}).δ i (SSet.yonedaEquiv φ) = d'.edge := fun i x y d' h => by
    rw [← stdSimplex.yonedaEquiv_δ_comp]
    exact edge_eq d' (by rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, hφ, h])
  exact Truncated.HomotopyCategory.homMk_comp_homMk
    (Edge.CompStruct.mk (e₀₁ := e₁₂) (e₁₂ := e₂₃) (e₀₂ := e₁₃) (SSet.yonedaEquiv φ)
      (hface 2 _ h₂) (hface 0 _ h₀) (hface 1 _ h₁)).toTruncated

/-- The image of a section composed with `ε` is the composite in the homotopy category. -/
theorem homMk_map_comp (hF : Z ◁ F ≫ family q G' t = z ▷ _ ≫ family q G t)
    {ε : Edge (F.app _ b) N}
    {c : arrowPoints a b z ⟶ sectionArrows q (value q G' t (F.app _ a)) (value q G' t N)}
    {P : arrowPoints a b z ⊗ Δ[2] ⟶ E} (hPq : P ≫ q = fst _ _ ≫ pullback.snd _ z ≫ base G' t)
    (hP₂ : (_ ◁ stdSimplex.δ 2) ≫ P =
      (β_ _ Δ[1]).hom ≫ sectionArrows.arrow (pullback.fst _ z))
    (hP₀ : (_ ◁ stdSimplex.δ 0) ≫ P = pullback.snd _ z ▷ Δ[1] ≫ cylinder ε)
    (hP₁ : (_ ◁ stdSimplex.δ 1) ≫ P = (β_ _ Δ[1]).hom ≫ sectionArrows.arrow c)
    {e : Edge a b} {m : K ⟶ sectionArrows q (value q G t a) (value q G t b)}
    (hm : IsSectionOf m e) {d : Edge (F.app _ a) N} (w : Z ⟶ arrowPoints a b z)
    (hw₁ : w ≫ pullback.fst _ z = z ≫ m) (hw₂ : w ≫ pullback.snd _ z = 𝟙 Z)
    (hd : IsSectionOf (w ≫ c) d) :
    Truncated.HomotopyCategory.homMk (e.map F).toTruncated ≫
        Truncated.HomotopyCategory.homMk ε.toTruncated =
      Truncated.HomotopyCategory.homMk d.toTruncated := by
  let l : Z ⊗ Δ[2] ⟶ E := w ▷ Δ[2] ≫ P
  have h₂ : (Z ◁ stdSimplex.δ 2) ≫ l = cylinder (e.map F) := by
    rw [whisker_exchange_assoc, hP₂, cylinder_map hF, ← (cancel_epi (β_ Δ[1] Z).hom)]
    rw [BraidedCategory.braiding_naturality_left_assoc,
      SymmetricCategory.symmetry_assoc, ← sectionArrows.arrow_comp, hw₁, sectionArrows.arrow_comp,
      hm.2, BraidedCategory.braiding_naturality_right_assoc]
  have h₀ : (Z ◁ stdSimplex.δ 0) ≫ l = cylinder ε := by
    rw [whisker_exchange_assoc, hP₀, ← comp_whiskerRight_assoc, hw₂, id_whiskerRight,
      Category.id_comp]
  have h₁ : (Z ◁ stdSimplex.δ 1) ≫ l = cylinder d := by
    rw [whisker_exchange_assoc, hP₁, ← (cancel_epi (β_ Δ[1] Z).hom)]
    rw [BraidedCategory.braiding_naturality_left_assoc, SymmetricCategory.symmetry_assoc,
      ← sectionArrows.arrow_comp, hd.2]
  exact homMk_comp_of_prism (e.map F) ε d l
    (by rw [Category.assoc, hPq, whiskerRight_fst_assoc, reassoc_of% hw₂]) h₂ h₀ h₁

variable [Quasicategory (sectionsAt q G t : SSet.{u})]
  [Quasicategory (sectionsAt q G' t : SSet.{u})]

/-- **The criterion for a map of classes.**  A map of classes that sends a section of arrows to
its image under a map out of pairs is bijective as soon as the map out of pairs is a weak
equivalence on the arrows out of every vertex. -/
theorem bijective_of_image [Quasicategory K] {x₀ y₀ : (sectionsAt q G' t : SSet.{u}) _⦋0⦌}
    (hM' : SSet.leftFibrations (sectionArrows.proj q (value q G t a) (value q G t b)))
    (hW' : SSet.leftFibrations (sectionArrows.proj q (value q G' t x₀) (value q G' t y₀)))
    (c : arrowPoints a b z ⟶ sectionArrows q (value q G' t x₀) (value q G' t y₀))
    (hc : c ≫ sectionArrows.proj q _ _ = pullback.snd _ z)
    (h : ∀ y : K _⦋0⦌, HigherCat.IsWeakEquivalence
      (pairsPush c hc (outArrows (SSet.const y : Δ[0] ⟶ K))))
    (Ψ : (Truncated.HomotopyCategory.mk
        (V := (truncation 2).obj (sectionsAt q G t : SSet.{u})) a ⟶
          Truncated.HomotopyCategory.mk b) →
      (Truncated.HomotopyCategory.mk
        (V := (truncation 2).obj (sectionsAt q G' t : SSet.{u})) x₀ ⟶
          Truncated.HomotopyCategory.mk y₀))
    (hΨ : ∀ {e : Edge a b} {m : K ⟶ sectionArrows q (value q G t a) (value q G t b)},
      IsSectionOf m e → ∀ {d : Edge x₀ y₀} (w : Z ⟶ arrowPoints a b z),
        w ≫ pullback.fst _ z = z ≫ m → w ≫ pullback.snd _ z = 𝟙 Z → IsSectionOf (w ≫ c) d →
          Ψ (Truncated.HomotopyCategory.homMk e.toTruncated) =
            Truncated.HomotopyCategory.homMk d.toTruncated) :
    Function.Bijective Ψ := by
  have hπ := (isWeakEquivalence_pairsPush hM' hW' c hc h).bijective_mapπ₀
  let graph : Z ⟶ pullback (𝟙 K) z := pullback.lift z (𝟙 Z) (by simp)
  have hgraph : graph ≫ pullback.snd (𝟙 K) z = 𝟙 Z := pullback.lift_snd _ _ _
  have hgraph' : pullback.snd (𝟙 K) z ≫ graph = 𝟙 _ := by
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, pullback.lift_fst, Category.id_comp, ← pullback.condition, Category.comp_id]
    · rw [Category.assoc, pullback.lift_snd, Category.comp_id, Category.id_comp]
  -- the sections of the vertices
  let M := mapOver (𝟙 K) (sectionArrows.proj q (value q G t a) (value q G t b))
  let W := mapOver (pullback.snd (𝟙 K) z)
    (sectionArrows.proj q (value q G' t x₀) (value q G' t y₀))
  have hs : ∀ x : M _⦋0⦌, mapOverVertex x ≫ sectionArrows.proj q _ _ = 𝟙 K := mapOverVertex_comp
  have ht : ∀ y : W _⦋0⦌, (graph ≫ mapOverVertex y) ≫ sectionArrows.proj q _ _ = 𝟙 Z :=
    fun y => by rw [Category.assoc, mapOverVertex_comp, hgraph]
  let eOf : M _⦋0⦌ → Edge a b := fun x => (exists_edge _ (hs x)).choose
  have heOf : ∀ x, IsSectionOf (mapOverVertex x) (eOf x) :=
    fun x => (exists_edge _ (hs x)).choose_spec
  let dOf : W _⦋0⦌ → Edge x₀ y₀ := fun y => (exists_edge _ (ht y)).choose
  have hdOf : ∀ y, IsSectionOf (graph ≫ mapOverVertex y) (dOf y) :=
    fun y => (exists_edge _ (ht y)).choose_spec
  have hM : ∀ x x', π₀.mk x = π₀.mk x' → Truncated.HomotopyCategory.homMk (eOf x).toTruncated =
      Truncated.HomotopyCategory.homMk (eOf x').toTruncated := fun x x' hx => by
    induction (π₀.mk_eq_mk_iff x x').1 hx with
    | rel x y r =>
      obtain ⟨r⟩ := r
      obtain ⟨H, hH, h₀, h₁⟩ := exists_homotopy_of_mapOverEdge r
      exact homMk_eq_of_homotopy (heOf x) (heOf y) H (by rw [hH, Category.comp_id]) h₀ h₁
    | refl x => rfl
    | symm _ _ _ ih => exact (ih (π₀.mk_eq_mk_iff _ _ |>.2 ‹_›)).symm
    | trans x y z h₁ h₂ ih₁ ih₂ =>
      exact (ih₁ ((π₀.mk_eq_mk_iff _ _).2 h₁)).trans (ih₂ ((π₀.mk_eq_mk_iff _ _).2 h₂))
  have hW : ∀ y y', π₀.mk y = π₀.mk y' → Truncated.HomotopyCategory.homMk (dOf y).toTruncated =
      Truncated.HomotopyCategory.homMk (dOf y').toTruncated := fun y y' hy => by
    induction (π₀.mk_eq_mk_iff y y').1 hy with
    | rel x y r =>
      obtain ⟨r⟩ := r
      obtain ⟨H, hH, h₀, h₁⟩ := exists_homotopy_of_mapOverEdge r
      refine homMk_eq_of_homotopy (hdOf x) (hdOf y) (graph ▷ Δ[1] ≫ H) ?_ ?_ ?_
      · rw [Category.assoc, hH, whiskerRight_fst_assoc, hgraph, Category.comp_id]
      · rw [ι₀_comp_assoc, h₀]
      · rw [ι₁_comp_assoc, h₁]
    | refl x => rfl
    | symm _ _ _ ih => exact (ih (π₀.mk_eq_mk_iff _ _ |>.2 ‹_›)).symm
    | trans x y z h₁ h₂ ih₁ ih₂ =>
      exact (ih₁ ((π₀.mk_eq_mk_iff _ _).2 h₁)).trans (ih₂ ((π₀.mk_eq_mk_iff _ _).2 h₂))
  -- the image of a section is the composite
  have himage : ∀ x : M _⦋0⦌,
      Ψ (Truncated.HomotopyCategory.homMk (eOf x).toTruncated) =
      Truncated.HomotopyCategory.homMk
        (dOf ((pairsPush c hc (Over.mk (𝟙 K))).app _ x)).toTruncated := fun x => by
    let w : Z ⟶ arrowPoints a b z := pullback.lift (z ≫ mapOverVertex x) (𝟙 Z)
      (by rw [Category.assoc, hs, Category.comp_id, Category.id_comp])
    have hw : graph ≫ mapOverVertex ((pairsPush c hc (Over.mk (𝟙 K))).app _ x) = w ≫ c := by
      change graph ≫ lift (𝟙 _) _ ≫ mappingFibration.cylinderPair (𝟙 K) z _ ≫ pairsMap x.1 x.2 z ≫ c
        = w ≫ c
      simp only [← Category.assoc]
      refine congrArg (· ≫ c) (pullback.hom_ext ?_ ?_)
      · simp only [w, Category.assoc, pullback.lift_fst, mappingFibration.cylinderPair, pairsMap,
          pullback.lift_fst_assoc, mapOverVertex, comp_lift_assoc, lift_fst_assoc, lift_snd,
          Category.comp_id, comp_const, graph]
      · simp only [w, Category.assoc, pullback.lift_snd, mappingFibration.cylinderPair, pairsMap,
          lift_fst_assoc, Category.id_comp, graph]
    exact hΨ (heOf x) w (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _) (hw ▸ hdOf _)
  refine ⟨fun f f' hff => ?_, fun g => ?_⟩
  · have hlift : ∀ f : Truncated.HomotopyCategory.mk
        (V := (truncation 2).obj (sectionsAt q G t : SSet.{u})) a ⟶
          Truncated.HomotopyCategory.mk b,
        ∃ x : M _⦋0⦌, Truncated.HomotopyCategory.homMk (eOf x).toTruncated = f := fun f => by
      obtain ⟨e, rfl⟩ := TwoCells.exists_homMk_eq f
      obtain ⟨m, hm⟩ := exists_section e
      refine ⟨vertexOfMap m hm.1, ?_⟩
      have hx : mapOverVertex (vertexOfMap (r := sectionArrows.proj q _ _) m hm.1) = m := by
        rw [mapOverVertex, lift_fst_assoc, Category.id_comp]
      exact homMk_eq_of_homotopy (heOf _) hm (fst _ _ ≫ m) (by rw [Category.assoc, hm.1,
        Category.comp_id]) (by rw [ι₀_fst_assoc, hx]) (ι₁_fst_assoc _ _)
    obtain ⟨x, rfl⟩ := hlift f
    obtain ⟨x', rfl⟩ := hlift f'
    refine hM _ _ (hπ.1 ?_)
    rw [mapπ₀_mk, mapπ₀_mk]
    have hff := (himage x).symm.trans (hff.trans (himage x'))
    obtain ⟨H, hH, h₀, h₁⟩ := exists_homotopy (hdOf _) (hdOf _) hff
    refine π₀_mk_eq_of_homotopy (pullback.snd (𝟙 K) z ▷ Δ[1] ≫ H)
      (by rw [Category.assoc, hH, whiskerRight_fst]; rfl) ?_ ?_
    · rw [ι₀_comp_assoc, h₀, reassoc_of% hgraph']; rfl
    · rw [ι₁_comp_assoc, h₁, reassoc_of% hgraph']; rfl
  · obtain ⟨d, rfl⟩ := TwoCells.exists_homMk_eq g
    obtain ⟨n, hn⟩ := exists_section d
    let y : W _⦋0⦌ := vertexOfMap (pullback.snd (𝟙 K) z ≫ n)
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hn.1).trans (Category.comp_id _)))
    obtain ⟨c', hc'⟩ := hπ.2 (π₀.mk y)
    obtain ⟨x, rfl⟩ := π₀.mk_surjective c'
    refine ⟨Truncated.HomotopyCategory.homMk (eOf x).toTruncated, (himage x).trans ?_⟩
    rw [mapπ₀_mk] at hc'
    refine (hW _ _ hc').trans ?_
    have hy : graph ≫ mapOverVertex y = n := by
      rw [mapOverVertex, lift_fst_assoc, Category.id_comp]
      exact (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ n) hgraph).trans (Category.id_comp _))
    exact homMk_eq_of_homotopy (hdOf y) hn (fst _ _ ≫ n)
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hn.1).trans (Category.comp_id _)))
      ((ι₀_fst_assoc _ _).trans hy.symm) (ι₁_fst_assoc _ _)

/-- **The pointwise criterion in homotopy categories.** -/
theorem bijective_map_comp [Quasicategory K] (hq : IsCoCartesianFibration q)
    (hF : Z ◁ F ≫ family q G' t = z ▷ _ ≫ family q G t) {ε : Edge (F.app _ b) N}
    {c : arrowPoints a b z ⟶ sectionArrows q (value q G' t (F.app _ a)) (value q G' t N)}
    {P : arrowPoints a b z ⊗ Δ[2] ⟶ E} (hc : c ≫ sectionArrows.proj q _ _ = pullback.snd _ z)
    (hPq : P ≫ q = fst _ _ ≫ pullback.snd _ z ≫ base G' t)
    (hP₂ : (_ ◁ stdSimplex.δ 2) ≫ P =
      (β_ _ Δ[1]).hom ≫ sectionArrows.arrow (pullback.fst _ z))
    (hP₀ : (_ ◁ stdSimplex.δ 0) ≫ P = pullback.snd _ z ▷ Δ[1] ≫ cylinder ε)
    (hP₁ : (_ ◁ stdSimplex.δ 1) ≫ P = (β_ _ Δ[1]).hom ≫ sectionArrows.arrow c)
    (h : ∀ y : K _⦋0⦌, HigherCat.IsWeakEquivalence
      (pairsPush c hc (outArrows (SSet.const y : Δ[0] ⟶ K)))) :
    Function.Bijective (fun f : Truncated.HomotopyCategory.mk
        (V := (truncation 2).obj (sectionsAt q G t : SSet.{u})) a ⟶
          Truncated.HomotopyCategory.mk b =>
      (Truncated.mapHomotopyCategory ((truncation 2).map F)).map f ≫
        Truncated.HomotopyCategory.homMk ε.toTruncated) := by
  exact bijective_of_image
    (sectionArrows.leftFibrations_proj hq (by rw [value_comp, value_comp])
      (isCoCartesianEdge_value a) (isCoCartesianEdge_value b))
    (sectionArrows.leftFibrations_proj hq (by rw [value_comp, value_comp])
      (isCoCartesianEdge_value (F.app _ a)) (isCoCartesianEdge_value N)) c hc h _
    fun {_ _} hm {_} w hw₁ hw₂ hd => homMk_map_comp hF hPq hP₂ hP₀ hP₁ hm w hw₁ hw₂ hd

end sectionsAt

end InfinityCat
