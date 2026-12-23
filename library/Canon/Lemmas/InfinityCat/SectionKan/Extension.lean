import Canon.Lemmas.InfinityCat.CoreflectionSectionsFinal
import Canon.Lemmas.InfinityCat.KanExtension.ColimitCriterion
import Canon.Lemmas.InfinityCat.KanExtension.Single
import Canon.Lemmas.InfinityCat.SectionKan.InitialOver

/-!
# Sections at time `0` have left Kan extensions to the stage

If the diagram of a section on the subcategory at time `0` has a colimit cone over `p` at every
object of time `1`, the section extends to the stage by a left Kan extension, which is initial
over restriction (Lurie, *Higher topos theory*, Lemma 4.3.2.13 and Proposition 4.3.2.15).

## Main results

* `InfinityCat.SectionKan.exists_leftKanExtension_restrictBottom`
* `InfinityCat.SectionKan.exists_isInitialOver_restrictBottom`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat.SectionKan

open KanExtension

variable {B D : Type u} [Category.{0} B] [Category.{0} D] {O : B → Prop} {W : MorphismProperty B}
  [W.IsMultiplicative] {X : SSet.{u}} {p : X ⟶ nerve D} {G : B ⥤ D}
  {P₀ : Set (((ihom (nerve (Stage.Bottom O W))).obj X) _⦋0⦌)}
  {P₁ : Set (((ihom (nerve B)).obj X) _⦋0⦌)}

/-- **Sections at time `0` extend to left Kan extensions on the stage, initial over
restriction**, given a colimit cone over `p` at each object of time `1` and that such extensions
satisfy the condition at time `1`. -/
theorem exists_leftKanExtension_restrictBottom [InnerFibration p]
    (hcone : ∀ s : nerve (Stage.Bottom O W) ⟶ X,
      s ≫ p = nerveMap (Stage.bottom O W ⋙ Stage.proj O W ⋙ G) → homVertexEquiv _ X s ∈ P₀ →
      ∀ b, ¬ Stage.IsBottom O W b →
        ∃ F : nerve (Join (Below (Stage.IsBottom O W) b) (Fin 1)) ⟶ X,
          F ≫ p = nerveMap (cone (Stage.IsBottom O W) (ComposableArrows.mk₀ b)) ≫
              nerveMap (Stage.proj O W ⋙ G) ∧
            NerveCone.IsColimitOver p F ∧
            nerveMap (Join.inclLeft _ _) ≫ F = nerveMap (CostructuredArrow.proj _ b) ≫ s)
    (htop : ∀ t : nerve (Stage O W) ⟶ X, t ≫ p = nerveMap (Stage.proj O W ⋙ G) →
      homVertexEquiv _ X (nerveMap (Stage.bottom O W) ≫ t) ∈ P₀ →
      (∀ b, ¬ Stage.IsBottom O W b → NerveCone.IsColimitOver p
        (nerveMap (cone (Stage.IsBottom O W) (ComposableArrows.mk₀ b)) ≫ t)) →
      homVertexEquiv _ X (nerveMap (Stage.top O W) ≫ t) ∈ P₁)
    (a : (fullSections p (nerveMap (Stage.bottom O W ⋙ Stage.proj O W ⋙ G)) P₀ : SSet.{u}) _⦋0⦌) :
    ∃ m, (restrictBottom p G P₀ P₁).app (op ⦋0⦌) m = a ∧
      IsInitialOver (restrictBottom p G P₀ P₁) m ∧ ∀ b, ¬ Stage.IsBottom O W b →
        NerveCone.IsColimitOver p (nerveMap (cone (Stage.IsBottom O W) (ComposableArrows.mk₀ b)) ≫
          (homVertexEquiv _ X).symm m.1) := by
  let v := nerveMap (Stage.proj O W ⋙ G)
  let R : (nerve (Stage O W)).Subcomplex :=
    chainsIn fun c : (Stage O W)ᵒᵖ ↦ Stage.IsBottom O W c.unop
  let s := (homVertexEquiv _ X).symm a.1
  have hsp : s ≫ p = nerveMap (Stage.bottom O W ⋙ Stage.proj O W ⋙ G) :=
    sections_vertex_comp ((Subcomplex.homOfLE inf_le_left).app _ a)
  have hsP : homVertexEquiv _ X s ∈ P₀ := by
    rw [Equiv.apply_symm_apply]
    exact (vertex_mem_fullSubcomplex_iff _).1 a.2.2
  obtain ⟨t, htR, htp, htc⟩ := exists_extension_single (Y := Stage.IsBottom O W) R
    (fun x hx ↦ hx) (fun r x hx hxR ↦ absurd (hxR 0) hx) (bottomChains O W ≫ s) v
    (by rw [Category.assoc, hsp]; rfl) fun b hb ↦ by
      obtain ⟨F, hFp, hF, hFl⟩ := hcone s hsp hsP b hb
      refine ⟨F, hFp, hF, fun d x hx ↦ ?_⟩
      obtain ⟨y, rfl⟩ := NerveCone.exists_comp_inclLeft_eq
        (x : ComposableArrows (Join (Below (Stage.IsBottom O W) b) (Fin 1)) d.unop.len)
        fun i ↦ by
          rcases hxi : (x : ComposableArrows _ d.unop.len).obj i with c | j
          · exact ⟨c, rfl⟩
          · refine absurd ?_ hb
            obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
            have h := hx i
            change Stage.IsBottom O W ((cone _ _).obj
              ((x : ComposableArrows _ d.unop.len).obj i)) at h
            rw [hxi] at h
            exact h
      exact (congrArg (fun φ ↦ φ.app d y) hFl).trans
        (congrArg (s.app d) (CategoryTheory.Functor.hext (fun _ ↦ rfl) fun _ _ _ ↦ HEq.rfl))
  have hbot : nerveMap (Stage.bottom O W) ≫ t = s := by
    ext d x
    exact congrArg (fun φ ↦ φ.app d ⟨(nerveMap (Stage.bottom O W)).app d x,
      fun i ↦ ((x : ComposableArrows (Stage.Bottom O W) _).obj i).property⟩) htR
  obtain ⟨g, hg⟩ := exists_hom_sections (T := Δ[0]) (fst _ _ ≫ t)
    (by rw [Category.assoc, htp])
  let z := g.app _ (stdSimplex.obj₀Equiv.symm 0)
  have hz : (homVertexEquiv _ X).symm z.1 = t := by
    refine (homVertexEquiv_symm_app_eq_lift_comp_uncurry (g ≫ (sections p v).ι) _).trans ?_
    rw [hg, lift_fst_assoc, Category.id_comp]
  have hpre₀ : ((MonoidalClosed.pre (nerveMap (Stage.bottom O W))).app X).app _ z.1 = a.1 :=
    (homVertexEquiv _ X).symm.injective (by
      rw [homVertexEquiv_symm_pre_app, hz, hbot])
  have hpre₁ : ((MonoidalClosed.pre (nerveMap (Stage.top O W))).app X).app _ z.1 =
      homVertexEquiv _ X (nerveMap (Stage.top O W) ≫ t) :=
    (homVertexEquiv _ X).symm.injective (by
      rw [homVertexEquiv_symm_pre_app, hz, Equiv.symm_apply_apply])
  have hzP : z.1 ∈ stageCondition P₀ P₁ := by
    refine ⟨?_, ?_⟩
    · rw [hpre₀]
      exact (vertex_mem_fullSubcomplex_iff _).1 a.2.2
    · rw [hpre₁]
      exact htop t htp (by rw [hbot]; exact hsP) htc
  let m : (stageSections p G P₀ P₁ : SSet.{u}) _⦋0⦌ :=
    ⟨z.1, z.2, (vertex_mem_fullSubcomplex_iff _).2 hzP⟩
  have hm : ∀ b, ¬ Stage.IsBottom O W b → NerveCone.IsColimitOver p
      (nerveMap (cone (Stage.IsBottom O W) (ComposableArrows.mk₀ b)) ≫
        (homVertexEquiv _ X).symm m.1) := fun b hb ↦ by
    rw [hz]
    exact htc b hb
  refine ⟨m, Subtype.ext ?_, isInitialOver_restrictBottom m hm, hm⟩
  exact (congrArg (fun φ : (stageSections p G P₀ P₁ : SSet.{u}) ⟶ _ ↦ φ.app (op ⦋0⦌) m)
      (restrict_ι (u := nerveMap (Stage.bottom O W ⋙ Stage.proj O W ⋙ G)) _ rfl
        fun _ h _ ↦ h.1)).trans hpre₀

/-- The extensions are initial over restriction. -/
theorem exists_isInitialOver_restrictBottom [InnerFibration p]
    (hcone : ∀ s : nerve (Stage.Bottom O W) ⟶ X,
      s ≫ p = nerveMap (Stage.bottom O W ⋙ Stage.proj O W ⋙ G) → homVertexEquiv _ X s ∈ P₀ →
      ∀ b, ¬ Stage.IsBottom O W b →
        ∃ F : nerve (Join (Below (Stage.IsBottom O W) b) (Fin 1)) ⟶ X,
          F ≫ p = nerveMap (cone (Stage.IsBottom O W) (ComposableArrows.mk₀ b)) ≫
              nerveMap (Stage.proj O W ⋙ G) ∧
            NerveCone.IsColimitOver p F ∧
            nerveMap (Join.inclLeft _ _) ≫ F = nerveMap (CostructuredArrow.proj _ b) ≫ s)
    (htop : ∀ t : nerve (Stage O W) ⟶ X, t ≫ p = nerveMap (Stage.proj O W ⋙ G) →
      homVertexEquiv _ X (nerveMap (Stage.bottom O W) ≫ t) ∈ P₀ →
      (∀ b, ¬ Stage.IsBottom O W b → NerveCone.IsColimitOver p
        (nerveMap (cone (Stage.IsBottom O W) (ComposableArrows.mk₀ b)) ≫ t)) →
      homVertexEquiv _ X (nerveMap (Stage.top O W) ≫ t) ∈ P₁)
    (a : (fullSections p (nerveMap (Stage.bottom O W ⋙ Stage.proj O W ⋙ G)) P₀ : SSet.{u}) _⦋0⦌) :
    ∃ m, (restrictBottom p G P₀ P₁).app (op ⦋0⦌) m = a ∧
      IsInitialOver (restrictBottom p G P₀ P₁) m :=
  (exists_leftKanExtension_restrictBottom hcone htop a).imp fun _ h ↦ ⟨h.1, h.2.1⟩

end InfinityCat.SectionKan
