import Canon.InfinityCat.Adjunction
import Canon.Lemmas.IntegralTransform.TotalisationConservative

/-!
# Adjunctions on coCartesian sections

A map over the base that preserves coCartesian edges acts on coCartesian sections, and so does a
transformation over the base between such maps.  Hence an adjunction over the base in which both
adjoints preserve coCartesian edges gives an adjunction of the coCartesian sections whose right
adjoint is computed pointwise.  For the family of categories of sheaves on the affines over a
stack, the condition on the right adjoints is base change for maps of affines, and the conclusion
is that the pushforward along a map of stacks is computed on an affine cover.

## Main results

* `InfinityCat.sectionsMap`, `InfinityCat.sectionsTransformation`: the induced maps and
  transformations.
* `InfinityCat.exists_sectionsAdjunction`: the induced adjunction.
* `InfinityCat.sectionEval_sectionsMap`: evaluation commutes with the induced maps.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

noncomputable section

namespace InfinityCat

variable {P B X X' X'' Z S T : SSet.{u}}
  {q : X ⟶ B} {q' : X' ⟶ B} {q'' : X'' ⟶ B} {g : P ⊗ Z ⟶ B}

/-- A map preserves coCartesian edges. -/
abbrev MapsCoCartesianEdges (q : X ⟶ B) (q' : X' ⟶ B) (F : X ⟶ X') : Prop :=
  ∀ e : X _⦋1⦌, IsCoCartesianEdge q e → IsCoCartesianEdge q' (F.app _ e)

/-- The family of the identity of the coCartesian sections. -/
abbrev sectionFamily (q : X ⟶ B) (g : P ⊗ Z ⟶ B) :
    P ⊗ (coCartesianSections q g : SSet.{u}) ⟶ X :=
  MonoidalClosed.uncurry ((coCartesianSections q g).ι ≫ fst _ _)

/-- The projection of the coCartesian sections to the parameters. -/
abbrev sectionBase (q : X ⟶ B) (g : P ⊗ Z ⟶ B) :
    (coCartesianSections q g : SSet.{u}) ⟶ Z :=
  (coCartesianSections q g).ι ≫ snd _ _

/-- The family of the coCartesian sections lies over `g`. -/
theorem sectionFamily_comp : sectionFamily q g ≫ q = P ◁ sectionBase q g ≫ g := by
  simpa using uncurry_coCartesianSections_comp (q := q) (g := g) (𝟙 _)

/-- The family of the coCartesian sections has coCartesian edges along `P`. -/
theorem isCoCartesianEdge_sectionFamily (e : (P) _⦋1⦌)
    (s : (coCartesianSections q g : SSet.{u}) _⦋0⦌) :
    IsCoCartesianEdge q ((sectionFamily q g).app _
      (e, (coCartesianSections q g : SSet.{u}).σ 0 s)) := by
  simpa using isCoCartesianEdge_uncurry_coCartesianSections (q := q) (g := g) (𝟙 _) e s

/-- Maps to coCartesian sections are determined by family and projection. -/
theorem sectionFamily_hom_ext {L : SSet.{u}} {h h' : L ⟶ (coCartesianSections q g : SSet.{u})}
    (e₁ : P ◁ h ≫ sectionFamily q g = P ◁ h' ≫ sectionFamily q g)
    (e₂ : h ≫ sectionBase q g = h' ≫ sectionBase q g) : h = h' :=
  coCartesianSections_hom_ext (by simpa [MonoidalClosed.uncurry_natural_left] using e₁) e₂

section Map

variable {F : X ⟶ X'}

/-- The map of coCartesian sections induced by a map over the base preserving coCartesian edges. -/
def sectionsMap (hF : F ≫ q' = q) (hFc : MapsCoCartesianEdges q q' F) :
    (coCartesianSections q g : SSet.{u}) ⟶ (coCartesianSections q' g : SSet.{u}) :=
  (exists_hom_coCartesianSections (sectionFamily q g ≫ F) (sectionBase q g)
    (by rw [Category.assoc, hF, sectionFamily_comp])
    (fun e s => hFc _ (isCoCartesianEdge_sectionFamily e s))).choose

/-- The family of the induced map is the family followed by the map. -/
theorem whiskerLeft_sectionsMap (hF : F ≫ q' = q) (hFc : MapsCoCartesianEdges q q' F) :
    P ◁ sectionsMap (g := g) hF hFc ≫ sectionFamily q' g = sectionFamily q g ≫ F := by
  refine (MonoidalClosed.uncurry_natural_left _ _).symm.trans ?_
  exact (exists_hom_coCartesianSections (q := q') (g := g) (sectionFamily q g ≫ F)
    (sectionBase q g) (by rw [Category.assoc, hF, sectionFamily_comp])
    (fun e s => hFc _ (isCoCartesianEdge_sectionFamily e s))).choose_spec.1

/-- The induced map lies over the parameters. -/
theorem sectionsMap_base (hF : F ≫ q' = q) (hFc : MapsCoCartesianEdges q q' F) :
    sectionsMap (g := g) hF hFc ≫ sectionBase q' g = sectionBase q g :=
  (exists_hom_coCartesianSections (q := q') (g := g) (sectionFamily q g ≫ F)
    (sectionBase q g) (by rw [Category.assoc, hF, sectionFamily_comp])
    (fun e s => hFc _ (isCoCartesianEdge_sectionFamily e s))).choose_spec.2

/-- Evaluation at a vertex commutes with the induced map. -/
theorem sectionEval_sectionsMap (hF : F ≫ q' = q) (hFc : MapsCoCartesianEdges q q' F)
    (x : P _⦋0⦌) :
    sectionsMap (g := g) hF hFc ≫ coCartesianSectionsEval q' g x =
      coCartesianSectionsEval q g x ≫ F := by
  refine (comp_lift_const_assoc _ _ _).trans ?_
  exact (congrArg (_ ≫ ·) (whiskerLeft_sectionsMap hF hFc)).trans (Category.assoc _ _ _).symm

end Map

section Transformation

variable {h : X ⊗ S ⟶ X'}

/-- A family of sections times the parameters of a transformation, as a family. -/
abbrev shiftFamily (q : X ⟶ B) (g : P ⊗ Z ⟶ B) (S : SSet.{u}) :
    P ⊗ ((coCartesianSections q g : SSet.{u}) ⊗ S) ⟶ X ⊗ S :=
  (α_ _ _ _).inv ≫ sectionFamily q g ▷ S

/-- A transformation over the base whose values preserve coCartesian edges acts on coCartesian
sections. -/
theorem exists_sectionsTransformation (hq : h ≫ q' = fst X S ≫ q)
    (hc : ∀ v : S _⦋0⦌, MapsCoCartesianEdges q q' (lift (𝟙 X) (SSet.const v) ≫ h)) :
    ∃ k : (coCartesianSections q g : SSet.{u}) ⊗ S ⟶ (coCartesianSections q' g : SSet.{u}),
      P ◁ k ≫ sectionFamily q' g = shiftFamily q g S ≫ h ∧
        k ≫ sectionBase q' g = fst _ _ ≫ sectionBase q g := by
  have e : (α_ (P) (coCartesianSections q g : SSet.{u}) S).inv ≫ fst _ S =
      P ◁ fst _ S := by ext : 1 <;> simp
  obtain ⟨k, k₁, k₂⟩ := exists_hom_coCartesianSections (q := q') (g := g) (shiftFamily q g S ≫ h)
    (fst _ _ ≫ sectionBase q g)
    (by
      rw [Category.assoc, hq, Category.assoc, whiskerRight_fst_assoc, reassoc_of% e,
        sectionFamily_comp, ← MonoidalCategory.whiskerLeft_comp_assoc])
    (fun a y => by
      have he := hc y.2 _ (isCoCartesianEdge_sectionFamily (q := q) (g := g) a y.1)
      rwa [NatTrans.comp_app_apply, lift_id_const_app_one] at he)
  exact ⟨k, (MonoidalClosed.uncurry_natural_left _ _).symm.trans k₁, k₂⟩

/-- The induced transformation of coCartesian sections. -/
def sectionsTransformation (hq : h ≫ q' = fst X S ≫ q)
    (hc : ∀ v : S _⦋0⦌, MapsCoCartesianEdges q q' (lift (𝟙 X) (SSet.const v) ≫ h)) :
    (coCartesianSections q g : SSet.{u}) ⊗ S ⟶ (coCartesianSections q' g : SSet.{u}) :=
  (exists_sectionsTransformation hq hc).choose

/-- The family of the induced transformation is the family followed by the transformation. -/
theorem whiskerLeft_sectionsTransformation (hq : h ≫ q' = fst X S ≫ q)
    (hc : ∀ v : S _⦋0⦌, MapsCoCartesianEdges q q' (lift (𝟙 X) (SSet.const v) ≫ h)) :
    P ◁ sectionsTransformation (g := g) hq hc ≫ sectionFamily q' g =
      shiftFamily q g S ≫ h :=
  (exists_sectionsTransformation hq hc).choose_spec.1

/-- The induced transformation lies over the parameters. -/
theorem sectionsTransformation_base (hq : h ≫ q' = fst X S ≫ q)
    (hc : ∀ v : S _⦋0⦌, MapsCoCartesianEdges q q' (lift (𝟙 X) (SSet.const v) ≫ h)) :
    sectionsTransformation (g := g) hq hc ≫ sectionBase q' g = fst _ _ ≫ sectionBase q g :=
  (exists_sectionsTransformation hq hc).choose_spec.2

/-- A map into coCartesian sections is the induced transformation as soon as its family is the
family followed by the transformation and it lies over the parameters. -/
theorem eq_sectionsTransformation (hq : h ≫ q' = fst X S ≫ q)
    (hc : ∀ v : S _⦋0⦌, MapsCoCartesianEdges q q' (lift (𝟙 X) (SSet.const v) ≫ h))
    (k : (coCartesianSections q g : SSet.{u}) ⊗ S ⟶ (coCartesianSections q' g : SSet.{u}))
    (k₁ : P ◁ k ≫ sectionFamily q' g = shiftFamily q g S ≫ h)
    (k₂ : k ≫ sectionBase q' g = fst _ _ ≫ sectionBase q g) :
    k = sectionsTransformation hq hc :=
  sectionFamily_hom_ext (k₁.trans (whiskerLeft_sectionsTransformation hq hc).symm)
    (k₂.trans (sectionsTransformation_base hq hc).symm)

/-- Restriction along a map of the parameters commutes with the induced transformations. -/
theorem whiskerLeft_comp_sectionsTransformation (hq : h ≫ q' = fst X S ≫ q)
    (hc : ∀ v : S _⦋0⦌, MapsCoCartesianEdges q q' (lift (𝟙 X) (SSet.const v) ≫ h)) (j : T ⟶ S)
    {h' : X ⊗ T ⟶ X'} (e : X ◁ j ≫ h = h') (hq' : h' ≫ q' = fst X T ≫ q)
    (hc' : ∀ v : T _⦋0⦌, MapsCoCartesianEdges q q' (lift (𝟙 X) (SSet.const v) ≫ h')) :
    _ ◁ j ≫ sectionsTransformation (g := g) hq hc = sectionsTransformation hq' hc' := by
  refine eq_sectionsTransformation hq' hc' _ ?_ ?_
  · rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, whiskerLeft_sectionsTransformation,
      ← e, Category.assoc, associator_inv_naturality_right_assoc, whisker_exchange_assoc,
      Category.assoc]
  · rw [Category.assoc, sectionsTransformation_base, whiskerLeft_fst_assoc]

/-- The end of the induced transformation at a vertex is the map induced by the end. -/
theorem lift_const_sectionsTransformation (hq : h ≫ q' = fst X S ≫ q)
    (hc : ∀ v : S _⦋0⦌, MapsCoCartesianEdges q q' (lift (𝟙 X) (SSet.const v) ≫ h))
    (v : S _⦋0⦌) {F : X ⟶ X'} (e : lift (𝟙 X) (SSet.const v) ≫ h = F) (hF : F ≫ q' = q)
    (hFc : MapsCoCartesianEdges q q' F) :
    lift (𝟙 _) (SSet.const v) ≫ sectionsTransformation (g := g) hq hc = sectionsMap hF hFc := by
  have w : P ◁ lift (𝟙 (coCartesianSections q g : SSet.{u})) (SSet.const v) ≫
      (α_ _ _ _).inv = lift (𝟙 _) (SSet.const v) := by
    refine CartesianMonoidalCategory.hom_ext _ _
      (CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)) (by simp [SSet.comp_const])
  refine sectionFamily_hom_ext ?_ ?_
  · rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, whiskerLeft_sectionsTransformation,
      whiskerLeft_sectionsMap, ← e, Category.assoc, reassoc_of% w, lift_whiskerRight_assoc,
      Category.id_comp, ← Category.assoc (sectionFamily q g), comp_lift, Category.comp_id,
      SSet.comp_const]
  · rw [Category.assoc, sectionsTransformation_base, lift_fst_assoc, Category.id_comp,
      sectionsMap_base]

end Transformation

section Compose

variable {F : X ⟶ X'} {G : X' ⟶ X''}

/-- The map induced by the identity is the identity. -/
theorem sectionsMap_id (hF : 𝟙 X ≫ q = q) (hFc : MapsCoCartesianEdges q q (𝟙 X)) :
    sectionsMap (g := g) hF hFc = 𝟙 _ :=
  sectionFamily_hom_ext (by simp [whiskerLeft_sectionsMap]) (by simp [sectionsMap_base])

/-- The map induced by a composite is the composite of the induced maps. -/
theorem sectionsMap_comp (hF : F ≫ q' = q) (hFc : MapsCoCartesianEdges q q' F)
    (hG : G ≫ q'' = q') (hGc : MapsCoCartesianEdges q' q'' G) (hFG : (F ≫ G) ≫ q'' = q)
    (hFGc : MapsCoCartesianEdges q q'' (F ≫ G)) :
    sectionsMap (g := g) hFG hFGc = sectionsMap hF hFc ≫ sectionsMap hG hGc :=
  sectionFamily_hom_ext
    (by rw [whiskerLeft_sectionsMap, MonoidalCategory.whiskerLeft_comp, Category.assoc,
      whiskerLeft_sectionsMap, reassoc_of% whiskerLeft_sectionsMap (g := g) hF hFc])
    (by rw [sectionsMap_base, Category.assoc, sectionsMap_base, sectionsMap_base])

/-- A transformation followed by a map induces the transformation followed by the induced map. -/
theorem sectionsTransformation_comp {h : X ⊗ S ⟶ X'} (hq : h ≫ q' = fst X S ≫ q)
    (hc : ∀ v : S _⦋0⦌, MapsCoCartesianEdges q q' (lift (𝟙 X) (SSet.const v) ≫ h))
    (hG : G ≫ q'' = q') (hGc : MapsCoCartesianEdges q' q'' G)
    (hq' : (h ≫ G) ≫ q'' = fst X S ≫ q)
    (hc' : ∀ v : S _⦋0⦌, MapsCoCartesianEdges q q'' (lift (𝟙 X) (SSet.const v) ≫ h ≫ G)) :
    sectionsTransformation (g := g) hq' hc' =
      sectionsTransformation hq hc ≫ sectionsMap hG hGc :=
  (eq_sectionsTransformation hq' hc' _
    (by rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, whiskerLeft_sectionsMap,
      ← Category.assoc, whiskerLeft_sectionsTransformation, Category.assoc])
    (by rw [Category.assoc, sectionsMap_base, sectionsTransformation_base])).symm

/-- A map followed by a transformation induces the induced map followed by the transformation. -/
theorem sectionsTransformation_whiskerRight {h : X' ⊗ S ⟶ X''}
    (hq : h ≫ q'' = fst X' S ≫ q')
    (hc : ∀ v : S _⦋0⦌, MapsCoCartesianEdges q' q'' (lift (𝟙 X') (SSet.const v) ≫ h))
    (hF : F ≫ q' = q) (hFc : MapsCoCartesianEdges q q' F)
    (hq' : ((F ▷ S) ≫ h) ≫ q'' = fst X S ≫ q)
    (hc' : ∀ v : S _⦋0⦌,
      MapsCoCartesianEdges q q'' (lift (𝟙 X) (SSet.const v) ≫ (F ▷ S) ≫ h)) :
    sectionsTransformation (g := g) hq' hc' =
      sectionsMap hF hFc ▷ S ≫ sectionsTransformation hq hc :=
  (eq_sectionsTransformation hq' hc' _
    (by
      rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, whiskerLeft_sectionsTransformation,
        shiftFamily, shiftFamily, Category.assoc, associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc,
        whiskerLeft_sectionsMap, comp_whiskerRight_assoc, Category.assoc])
    (by rw [Category.assoc, sectionsTransformation_base, whiskerRight_fst_assoc,
      sectionsMap_base])).symm

/-- The constant transformation induces the constant transformation. -/
theorem sectionsTransformation_fst (hF : F ≫ q' = q) (hFc : MapsCoCartesianEdges q q' F)
    (hq : (fst X S ≫ F) ≫ q' = fst X S ≫ q)
    (hc : ∀ v : S _⦋0⦌, MapsCoCartesianEdges q q' (lift (𝟙 X) (SSet.const v) ≫ fst X S ≫ F)) :
    sectionsTransformation (g := g) hq hc = fst _ _ ≫ sectionsMap hF hFc := by
  have e : (α_ (P) (coCartesianSections q g : SSet.{u}) S).inv ≫ fst _ S =
      P ◁ fst _ S := by ext : 1 <;> simp
  refine (eq_sectionsTransformation hq hc _ ?_ ?_).symm
  · rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, whiskerLeft_sectionsMap,
      Category.assoc, whiskerRight_fst_assoc, reassoc_of% e]
  · rw [Category.assoc, sectionsMap_base]

end Compose

section Adjunction

/-- The ends of a prism are the ends of two of its sides. -/
theorem lift_const_prism {σ : X ⊗ Δ[2] ⟶ X'} {a b : X ⊗ Δ[1] ⟶ X'}
    (h₂ : (X ◁ stdSimplex.δ 2) ≫ σ = a) (h₀ : (X ◁ stdSimplex.δ 0) ≫ σ = b)
    (v : (Δ[2] : SSet.{u}) _⦋0⦌) :
    lift (𝟙 X) (SSet.const v) ≫ σ = ι₀ ≫ a ∨ lift (𝟙 X) (SSet.const v) ≫ σ = ι₁ ≫ a ∨
      lift (𝟙 X) (SSet.const v) ≫ σ = ι₁ ≫ b := by
  have key : ∀ (i : Fin 3) (j : Fin 2) (c : X ⊗ Δ[1] ⟶ X'), (X ◁ stdSimplex.δ i) ≫ σ = c →
      v = (stdSimplex.δ i).app _ (stdSimplex.obj₀Equiv.symm j) →
      lift (𝟙 X) (SSet.const v) ≫ σ =
        lift (𝟙 X) (SSet.const (stdSimplex.obj₀Equiv.symm j)) ≫ c := by
    intro i j c hc hv
    rw [← hc, ← Category.assoc, hv]
    refine congrArg (· ≫ σ) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
    · simp
    · simp [SSet.const_comp]
  obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
  fin_cases i
  · exact Or.inl (key 2 0 a h₂ (by ext l; fin_cases l; rfl))
  · exact Or.inr (Or.inl (key 2 1 a h₂ (by ext l; fin_cases l; rfl)))
  · exact Or.inr (Or.inr (key 0 1 b h₀ (by ext l; fin_cases l; rfl)))

/-- The two vertices of the interval give the two ends. -/
theorem lift_const_interval (h : X ⊗ Δ[1] ⟶ X') (v : (Δ[1] : SSet.{u}) _⦋0⦌) :
    lift (𝟙 X) (SSet.const v) ≫ h = ι₀ ≫ h ∨ lift (𝟙 X) (SSet.const v) ≫ h = ι₁ ≫ h := by
  obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
  fin_cases i
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- The quasicategory of coCartesian sections. -/
def sectionsQCat (q : X ⟶ B) [InnerFibration q] (g : P ⊗ Z ⟶ B)
    [Quasicategory Z] : SSet.QCat.{u} :=
  ⟨(coCartesianSections q g : SSet.{u}), quasicategory_coCartesianSections_of_innerFibration q g⟩

/-- **Adjunctions on coCartesian sections.**  An adjunction over the base in which both adjoints
preserve coCartesian edges induces an adjunction of coCartesian sections, whose adjoints are
computed pointwise. -/
theorem exists_sectionsAdjunction [InnerFibration q] [InnerFibration q'] [Quasicategory Z]
    {F : X ⟶ X'} {G : X' ⟶ X} (hF : F ≫ q' = q) (hG : G ≫ q = q')
    (hFc : MapsCoCartesianEdges q q' F) (hGc : MapsCoCartesianEdges q' q G)
    (η : X ⊗ Δ[1] ⟶ X) (ε : X' ⊗ Δ[1] ⟶ X') (hη : η ≫ q = fst _ _ ≫ q)
    (hε : ε ≫ q' = fst _ _ ≫ q') (η₀ : ι₀ ≫ η = 𝟙 X) (η₁ : ι₁ ≫ η = F ≫ G)
    (ε₀ : ι₀ ≫ ε = G ≫ F) (ε₁ : ι₁ ≫ ε = 𝟙 X')
    (σ : X ⊗ Δ[2] ⟶ X') (hσ : σ ≫ q' = fst _ _ ≫ q)
    (σ₂ : (X ◁ stdSimplex.δ 2) ≫ σ = η ≫ F) (σ₀ : (X ◁ stdSimplex.δ 0) ≫ σ = (F ▷ Δ[1]) ≫ ε)
    (σ₁ : (X ◁ stdSimplex.δ 1) ≫ σ = fst _ _ ≫ F)
    (τ : X' ⊗ Δ[2] ⟶ X) (hτ : τ ≫ q = fst _ _ ≫ q')
    (τ₂ : (X' ◁ stdSimplex.δ 2) ≫ τ = (G ▷ Δ[1]) ≫ η)
    (τ₀ : (X' ◁ stdSimplex.δ 0) ≫ τ = ε ≫ G)
    (τ₁ : (X' ◁ stdSimplex.δ 1) ≫ τ = fst _ _ ≫ G) :
    ∃ adj : Adjunction (C := sectionsQCat q g) (D := sectionsQCat q' g)
        (ObjectProperty.homMk (sectionsMap hF hFc)) (ObjectProperty.homMk (sectionsMap hG hGc)),
      P ◁ adj.unit ≫ sectionFamily q g = shiftFamily q g Δ[1] ≫ η ∧
        P ◁ adj.counit ≫ sectionFamily q' g = shiftFamily q' g Δ[1] ≫ ε ∧
        adj.counit ≫ sectionBase q' g = fst _ _ ≫ sectionBase q' g := by
  have idc : ∀ {Y : SSet.{u}} (r : Y ⟶ B), MapsCoCartesianEdges r r (𝟙 Y) :=
    fun _ _ he => he
  have FGc : MapsCoCartesianEdges q q (F ≫ G) := fun e he => hGc _ (hFc e he)
  have GFc : MapsCoCartesianEdges q' q' (G ≫ F) := fun e he => hFc _ (hGc e he)
  have FG : (F ≫ G) ≫ q = q := by rw [Category.assoc, hG, hF]
  have GF : (G ≫ F) ≫ q' = q' := by rw [Category.assoc, hF, hG]
  have hηc : ∀ v, MapsCoCartesianEdges q q (lift (𝟙 X) (SSet.const v) ≫ η) := fun v => by
    rcases lift_const_interval η v with e | e <;> rw [e]
    exacts [η₀ ▸ idc q, η₁ ▸ FGc]
  have hεc : ∀ v, MapsCoCartesianEdges q' q' (lift (𝟙 X') (SSet.const v) ≫ ε) := fun v => by
    rcases lift_const_interval ε v with e | e <;> rw [e]
    exacts [ε₀ ▸ GFc, ε₁ ▸ idc q']
  have hσc : ∀ v, MapsCoCartesianEdges q q' (lift (𝟙 X) (SSet.const v) ≫ σ) := fun v => by
    rcases lift_const_prism σ₂ σ₀ v with e | e | e <;> rw [e]
    · rw [← Category.assoc, η₀, Category.id_comp]; exact hFc
    · rw [← Category.assoc, η₁]; exact fun a ha => hFc _ (FGc a ha)
    · rw [ι₁_comp_assoc, ε₁, Category.comp_id]; exact hFc
  have hτc : ∀ v, MapsCoCartesianEdges q' q (lift (𝟙 X') (SSet.const v) ≫ τ) := fun v => by
    rcases lift_const_prism τ₂ τ₀ v with e | e | e <;> rw [e]
    · rw [ι₀_comp_assoc, η₀, Category.comp_id]; exact hGc
    · rw [ι₁_comp_assoc, η₁]; exact fun a ha => FGc _ (hGc a ha)
    · rw [← Category.assoc, ε₁, Category.id_comp]; exact hGc
  let u := sectionsTransformation (g := g) hη hηc
  let c := sectionsTransformation (g := g) hε hεc
  have u₀ : ι₀ ≫ u = 𝟙 _ :=
    (lift_const_sectionsTransformation hη hηc _ η₀ (Category.id_comp q) (idc q)).trans
      (sectionsMap_id _ _)
  have u₁ : ι₁ ≫ u = sectionsMap hF hFc ≫ sectionsMap hG hGc :=
    (lift_const_sectionsTransformation hη hηc _ η₁ FG FGc).trans
      (sectionsMap_comp hF hFc hG hGc FG FGc)
  have c₀ : ι₀ ≫ c = sectionsMap hG hGc ≫ sectionsMap hF hFc :=
    (lift_const_sectionsTransformation hε hεc _ ε₀ GF GFc).trans
      (sectionsMap_comp hG hGc hF hFc GF GFc)
  have c₁ : ι₁ ≫ c = 𝟙 _ :=
    (lift_const_sectionsTransformation hε hεc _ ε₁ (Category.id_comp q') (idc q')).trans
      (sectionsMap_id _ _)
  refine ⟨{ unit := u, counit := c, ι₀_unit := u₀, ι₁_unit := u₁, ι₀_counit := c₀,
            ι₁_counit := c₁
            left_triangle := ⟨sectionsTransformation hσ hσc, ?_, ?_, ?_⟩
            right_triangle := ⟨sectionsTransformation hτ hτc, ?_, ?_, ?_⟩ },
    whiskerLeft_sectionsTransformation hη hηc, whiskerLeft_sectionsTransformation hε hεc,
    sectionsTransformation_base hε hεc⟩
  · refine (whiskerLeft_comp_sectionsTransformation hσ hσc _ σ₂
      (by rw [Category.assoc, hF, hη]) ?_).trans
      (sectionsTransformation_comp hη hηc hF hFc (by rw [Category.assoc, hF, hη]) ?_)
    all_goals exact fun v a ha => hFc _ (hηc v a ha)
  · refine (whiskerLeft_comp_sectionsTransformation hσ hσc _ σ₀
      (by rw [Category.assoc, hε, whiskerRight_fst_assoc, hF]) ?_).trans
      (sectionsTransformation_whiskerRight hε hεc hF hFc
        (by rw [Category.assoc, hε, whiskerRight_fst_assoc, hF]) ?_)
    all_goals
      intro v
      rw [lift_whiskerRight_assoc, Category.id_comp]
      intro a ha
      have := hεc v _ (hFc a ha)
      rwa [← NatTrans.comp_app_apply, ← Category.assoc, comp_lift, Category.comp_id,
        SSet.comp_const] at this
  · refine (whiskerLeft_comp_sectionsTransformation hσ hσc _ σ₁
      (by rw [Category.assoc, hF]) ?_).trans
      (sectionsTransformation_fst hF hFc (by rw [Category.assoc, hF]) ?_)
    all_goals intro v; rw [lift_fst_assoc, Category.id_comp]; exact hFc
  · refine (whiskerLeft_comp_sectionsTransformation hτ hτc _ τ₂
      (by rw [Category.assoc, hη, whiskerRight_fst_assoc, hG]) ?_).trans
      (sectionsTransformation_whiskerRight hη hηc hG hGc
        (by rw [Category.assoc, hη, whiskerRight_fst_assoc, hG]) ?_)
    all_goals
      intro v
      rw [lift_whiskerRight_assoc, Category.id_comp]
      intro a ha
      have := hηc v _ (hGc a ha)
      rwa [← NatTrans.comp_app_apply, ← Category.assoc, comp_lift, Category.comp_id,
        SSet.comp_const] at this
  · refine (whiskerLeft_comp_sectionsTransformation hτ hτc _ τ₀
      (by rw [Category.assoc, hG, hε]) ?_).trans
      (sectionsTransformation_comp hε hεc hG hGc (by rw [Category.assoc, hG, hε]) ?_)
    all_goals exact fun v a ha => hGc _ (hεc v a ha)
  · refine (whiskerLeft_comp_sectionsTransformation hτ hτc _ τ₁
      (by rw [Category.assoc, hG]) ?_).trans
      (sectionsTransformation_fst hG hGc (by rw [Category.assoc, hG]) ?_)
    all_goals intro v; rw [lift_fst_assoc, Category.id_comp]; exact hGc

end Adjunction

end InfinityCat
