import Canon.Lemmas.InfinityCat.PointwiseAdjoint.PairsClasses
import Canon.Lemmas.LanglandsSpectral.SL.PushforwardArrows

/-!
# Lifts and pushforwards read on classes of morphisms of sections

Maps over the base into a fibration with universal structure arrows are the morphisms out of the
restricted algebra to the unit in the homotopy category of coCartesian sections, and composition
with the structure map of a pushforward is a bijection from morphisms into the pushforward.
Together they identify the morphisms from the algebra of an affine morphism to a pushforward of
units with the lifts of the source.

## Main results

* `LanglandsSpectral.StructureArrows.exists_bijective_lifts`: lifts are classes of morphisms.
* `LanglandsSpectral.StructureArrows.bijective_map_comp`: morphisms into a pushforward.
-/

universe u

open CategoryTheory Limits SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat InfinityCat.sectionsAt SSet.ArrowRetraction

noncomputable section

namespace LanglandsSpectral.StructureArrows

variable {E D K T S X : SSet.{u}} {p : E ⟶ D} {s : D ⟶ E}

/-- A vertex of a space of maps over the base is the evaluation at it. -/
theorem lift_const_ev {A W C : SSet.{u}} {q : A ⟶ C} {r : W ⟶ C} (a : (mapOver q r) _⦋0⦌) :
    lift (𝟙 A) (SSet.const a) ≫ mapOver.ev q r = mapOverVertex a := by
  have h := mapOver.whiskerLeft_yonedaEquiv_symm_ev (p := q) (q := r) a
  rw [mapOverVertex, ← h, lift_whiskerLeft_assoc, SSet.yonedaEquiv_symm_zero, const_comp]
  rfl

/-- **Lifts are classes of morphisms.**  If composition with a structure map of `z` is an
equivalence on maps over `j`, the classes of maps over `j` to `z` are the morphisms from the
restriction of `B` to that of `s` in coCartesian sections over `T`, a lift going to the cylinder
of its arrows. -/
theorem exists_bijective_lifts {G' : T ⊗ X ⟶ D} {t : X _⦋0⦌}
    [Quasicategory (sectionsAt p G' t : SSet.{u})] {P : SSet.{u}} {z : P ⟶ K} {v : K ⟶ D}
    {B : K ⟶ E} {j : T ⟶ K} (m : P ⟶ sectionArrows p B (v ≫ s))
    (hm : m ≫ sectionArrows.proj p B (v ≫ s) = z)
    (hw : HigherCat.IsWeakEquivalence (mapOver.postcomp j m hm))
    {x y : (sectionsAt p G' t : SSet.{u}) _⦋0⦌} (hx : j ≫ B = value p G' t x)
    (hy : j ≫ v ≫ s = value p G' t y) :
    ∃ Ψ : π₀ (mapOver j z) → (Truncated.HomotopyCategory.mk
        (V := (truncation 2).obj (sectionsAt p G' t : SSet.{u})) x ⟶
          Truncated.HomotopyCategory.mk y),
      Function.Bijective Ψ ∧ ∀ g : (mapOver j z) _⦋0⦌, ∃ d : Edge x y,
        cylinder d = (β_ T Δ[1]).hom ≫ sectionArrows.arrow (mapOverVertex g ≫ m) ∧
          Ψ (π₀.mk g) = Truncated.HomotopyCategory.homMk d.toTruncated := by
  obtain ⟨I, hI, hIe⟩ := sectionArrows.exists_transfer (q := p) (a := B) (b := v ≫ s)
    (a' := value p G' t x) (b' := value p G' t y) j (𝟙 T) (hx.trans (Category.id_comp _).symm)
    (hy.trans (Category.id_comp _).symm)
  have hπ := (hw.comp (HigherCat.isWeakEquivalence_of_isIso I)).bijective_mapπ₀
  let M := mapOver (𝟙 T) (sectionArrows.proj p (value p G' t x) (value p G' t y))
  have hs : ∀ a : M _⦋0⦌, mapOverVertex a ≫ sectionArrows.proj p _ _ = 𝟙 T := mapOverVertex_comp
  let eOf : M _⦋0⦌ → Edge x y := fun a => (exists_edge _ (hs a)).choose
  have heOf : ∀ a, IsSectionOf (mapOverVertex a) (eOf a) :=
    fun a => (exists_edge _ (hs a)).choose_spec
  let cl : π₀ M → (Truncated.HomotopyCategory.mk
      (V := (truncation 2).obj (sectionsAt p G' t : SSet.{u})) x ⟶
        Truncated.HomotopyCategory.mk y) :=
    π₀.lift (fun a => Truncated.HomotopyCategory.homMk (eOf a).toTruncated) fun a b r => by
      obtain ⟨H, hH, h₀, h₁⟩ := exists_homotopy_of_mapOverEdge r
      exact homMk_eq_of_homotopy (heOf a) (heOf b) H (by rw [hH, Category.comp_id]) h₀ h₁
  have hcl : Function.Bijective cl := by
    refine ⟨fun c c' h => ?_, fun f => ?_⟩
    · obtain ⟨a, rfl⟩ := π₀.mk_surjective c
      obtain ⟨b, rfl⟩ := π₀.mk_surjective c'
      obtain ⟨H, hH, h₀, h₁⟩ := exists_homotopy (heOf a) (heOf b) h
      exact π₀_mk_eq_of_homotopy H (by rw [hH, Category.comp_id]) h₀ h₁
    · obtain ⟨e, rfl⟩ := TwoCells.exists_homMk_eq f
      obtain ⟨n, hn⟩ := exists_section e
      refine ⟨π₀.mk (vertexOfMap n hn.1), homMk_eq_of_homotopy (heOf _) hn (fst _ _ ≫ n)
        (by rw [Category.assoc, hn.1, Category.comp_id]) ?_ (ι₁_fst_assoc _ _)⟩
      rw [ι₀_fst_assoc, mapOverVertex, lift_fst_assoc, Category.id_comp]
  refine ⟨cl ∘ SSet.mapπ₀ (mapOver.postcomp j m hm ≫ I), hcl.comp hπ,
    fun g => ⟨eOf ((mapOver.postcomp j m hm ≫ I).app _ g), ?_, ?_⟩⟩
  · have e : ∀ a : (mapOver j (sectionArrows.proj p B (v ≫ s))) _⦋0⦌,
        sectionArrows.arrow (mapOverVertex (I.app _ a)) =
          sectionArrows.arrow (mapOverVertex a) := fun a => by
      rw [← lift_const_ev, ← lift_const_ev, sectionArrows.arrow_comp _ (mapOver.ev j _), ← hIe,
        ← sectionArrows.arrow_comp, lift_whiskerLeft_assoc, const_comp]
    have hc := congrArg ((β_ T Δ[1]).hom ≫ ·) (heOf ((mapOver.postcomp j m hm ≫ I).app _ g)).2
    simp only [SymmetricCategory.symmetry_assoc] at hc
    rw [← hc, NatTrans.comp_app_apply, e]
    exact congrArg (fun k => (β_ T Δ[1]).hom ≫ sectionArrows.arrow k) (Category.assoc _ _ _).symm
  · rw [Function.comp_apply, SSet.mapπ₀_mk]
    rfl

/-- **Morphisms into a pushforward.**  If `ε` is the cylinder of a structure map of `h` with
Cartesian composites at initial points of the commas, `f ↦ F f ≫ ε` is bijective, for `F` the
restriction along `h`. -/
theorem bijective_map_comp [Quasicategory K] {G : K ⊗ X ⟶ D} {G' : T ⊗ X ⟶ D} {t : X _⦋0⦌}
    [Quasicategory (sectionsAt p G t : SSet.{u})] [Quasicategory (sectionsAt p G' t : SSet.{u})]
    (hp : IsCoCartesianFibration p) (hs : s ≫ p = 𝟙 D) {h : T ⟶ K}
    {F : (sectionsAt p G t : SSet.{u}) ⟶ (sectionsAt p G' t : SSet.{u})}
    (hF : T ◁ F ≫ family p G' t = h ▷ _ ≫ family p G t)
    (a b : (sectionsAt p G t : SSet.{u}) _⦋0⦌) {N : (sectionsAt p G' t : SSet.{u}) _⦋0⦌}
    (ε : Edge (F.app _ b) N) (hN : h ≫ base G t ≫ s = value p G' t N)
    (mC : T ⟶ sectionArrows p (value p G t b) (base G t ≫ s))
    (hmC : mC ≫ sectionArrows.proj p _ _ = h)
    (hε : cylinder ε = (β_ T Δ[1]).hom ≫ sectionArrows.arrow mC)
    (hy : ∀ y, ∃ u : (Δ[0] : SSet.{u}) ⟶ underObjects h y,
      IsStronglyInitial (SSet.yonedaEquiv u) ∧
        HasCartesianComposites (u ≫ structureUnder mC hmC y)) :
    Function.Bijective (fun f : Truncated.HomotopyCategory.mk
        (V := (truncation 2).obj (sectionsAt p G t : SSet.{u})) a ⟶
          Truncated.HomotopyCategory.mk b =>
      (Truncated.mapHomotopyCategory ((truncation 2).map F)).map f ≫
        Truncated.HomotopyCategory.homMk ε.toTruncated) := by
  have := hp.1
  obtain ⟨c, P, hc, hPq, hP₂, hP₀, hP₁⟩ := exists_composite hF (a := a) ε
  have hbase : base G' t = h ≫ base G t := by
    rw [← value_comp (F.app _ a), value_app hF, Category.assoc, value_comp]
  refine InfinityCat.sectionsAt.bijective_map_comp hp hF hc hPq hP₂ hP₀ hP₁ fun y => ?_
  obtain ⟨u, hu, huc⟩ := hy y
  exact isWeakEquivalence_pairsPush_outArrows_of_hasCartesianComposites hs (value_comp a)
    (value_comp b) (isCoCartesianEdge_value a) mC hmC (value_app hF a).symm hN c hc
    (by rw [hPq, hbase]) hP₂ (by rw [hP₀, hε]) hP₁ y u hu huc

end LanglandsSpectral.StructureArrows

end
