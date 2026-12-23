import Canon.Lemmas.InfinityCat.KanExtension.LeftExists
import Canon.Lemmas.InfinityCat.KanExtension.TerminalExtension
import Canon.Lemmas.InfinityCat.KanExtension.Transitivity
import Canon.Lemmas.InfinityCat.Proofs.ConeFaces

/-!
# CoCartesian arrows out of colimits

Let `r : X ⟶ S` be an inner fibration over a quasicategory and `a` an arrow of `S`.  If coCartesian
arrows over `a` start at the values of a diagram over the source of `a`, and diagrams over the
target have colimit cones, then such an arrow starts at the apex of a colimit cone as well.  These
arrows extend the diagram to the cylinder `K × [1]`, as a left Kan extension from the start.  A
colimit cone of its end extends to one of the cylinder, which restricts to a colimit cone of the
diagram over `a`.  The arrow to this cone from the given one is coCartesian.

## Main results

* `InfinityCat.NerveCone.IsColimitOver.exists_isCoCartesianEdge`
-/

universe v u

open CategoryTheory SSet Simplicial Opposite Limits
open InfinityCat.KanExtension InfinityCat.Reflective InfinityCat.JoinChains

noncomputable section

namespace InfinityCat.NerveCone

section Along

variable {B : Type u} [Category.{v} B] {S : SSet.{max u v}}

/-- The map of a nerve to a simplicial set along an arrow, for a functor to the interval. -/
def along (G : B ⥤ Fin 2) (a : S _⦋1⦌) : nerve B ⟶ S where
  app m := ↾fun x ↦ S.map (SimplexCategory.mkHom (n := m.unop.len) (m := 1)
    ⟨fun k ↦ G.obj ((x : ComposableArrows B m.unop.len).obj k), fun _ _ h ↦
      leOfHom (G.map ((x : ComposableArrows B m.unop.len).map (homOfLE h)))⟩).op a
  naturality m m' f := by
    refine ConcreteCategory.hom_ext _ _ fun x ↦ ?_
    exact (ConcreteCategory.congr_hom (S.map_comp (SimplexCategory.mkHom (n := m.unop.len) (m := 1)
      ⟨fun k ↦ G.obj ((x : ComposableArrows B m.unop.len).obj k), fun _ _ h ↦
        leOfHom (G.map ((x : ComposableArrows B m.unop.len).map (homOfLE h)))⟩).op f) a)

variable {G G' : B ⥤ Fin 2} (a : S _⦋1⦌)

/-- The map along an arrow depends on the values of the functor only. -/
theorem along_congr (h : ∀ b, G.obj b = G'.obj b) : along G a = along G' a := by
  obtain rfl : G = G' := CategoryTheory.Functor.hext h fun i j f ↦
    Subsingleton.helim (congrArg₂ Quiver.Hom (h i) (h j)) _ _
  rfl

/-- A functor to the start gives the constant map to the source. -/
theorem along_eq_const_source (h : ∀ b, G.obj b = 0) : along G a = SSet.const (S.δ 1 a) := by
  refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_
  refine Eq.trans ?_ (ConcreteCategory.congr_hom (S.map_comp (SimplexCategory.δ 1).op
    (SimplexCategory.const m.unop ⦋0⦌ 0).op) a)
  refine congrArg (fun f : m.unop ⟶ ⦋1⦌ ↦ S.map f.op a) ?_
  ext k : 3
  exact h _

/-- A functor to the end gives the constant map to the target. -/
theorem along_eq_const_target (h : ∀ b, G.obj b = 1) : along G a = SSet.const (S.δ 0 a) := by
  refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_
  refine Eq.trans ?_ (ConcreteCategory.congr_hom (S.map_comp (SimplexCategory.δ 0).op
    (SimplexCategory.const m.unop ⦋0⦌ 0).op) a)
  refine congrArg (fun f : m.unop ⟶ ⦋1⦌ ↦ S.map f.op a) ?_
  ext k : 3
  exact h _

/-- The value at an arrow from the start to the end. -/
theorem along_app_edge (x : ComposableArrows B 1) (h₀ : G.obj (x.obj 0) = 0)
    (h₁ : G.obj (x.obj 1) = 1) : (along G a).app (op ⦋1⦌) x = a := by
  refine Eq.trans ?_ (ConcreteCategory.congr_hom (S.map_id _) a)
  refine congrArg (fun f : ⦋1⦌ ⟶ ⦋1⦌ ↦ S.map f.op a) ?_
  ext k : 3
  fin_cases k
  exacts [h₀, h₁]

end Along

variable {K : Type u} [Category.{0} K] {X S : SSet.{u}} {r : X ⟶ S}

/-- A functor to the interval on a cone, with the apex at the end. -/
abbrev coneToTarget {B : Type*} [Category* B] (G : B ⥤ Fin 2) : Join B (Fin 1) ⥤ Fin 2 :=
  Join.mkFunctor G ((Functor.const _).obj 1) { app := fun _ ↦ homOfLE (Fin.le_last _) }

variable (K) in
/-- An end of the cylinder. -/
abbrev level (j : Fin 2) : K × Fin 2 → Prop := fun q ↦ q.2 = j

variable (K) in
/-- The projection of an end of the cylinder. -/
abbrev levelProj (j : Fin 2) : ObjectProperty.FullSubcategory (level K j) ⥤ K :=
  ObjectProperty.ι (level K j) ⋙ CategoryTheory.Prod.fst K (Fin 2)

variable (K) in
/-- The inclusion in an end of the cylinder. -/
abbrev levelSect (j : Fin 2) : K ⥤ ObjectProperty.FullSubcategory (level K j) :=
  ObjectProperty.lift (level K j) (Prod.sectL K j) fun _ ↦ rfl

/-- The inclusion of an end of the cylinder, through the projection. -/
theorem levelProj_comp_sectL (j : Fin 2) :
    levelProj K j ⋙ Prod.sectL K j = ObjectProperty.ι (level K j) := by
  refine CategoryTheory.Functor.hext (fun b ↦ Prod.ext rfl b.property.symm) ?_
  rintro ⟨⟨k, i⟩, (rfl : i = j)⟩ ⟨⟨k', i'⟩, h⟩ f
  obtain rfl : i' = i := h
  exact heq_of_eq (Prod.ext rfl (Subsingleton.elim _ _))

/-- An end of the cylinder is isomorphic to the category. -/
theorem levelProj_comp_levelSect (j : Fin 2) : levelProj K j ⋙ levelSect K j = 𝟭 _ := by
  refine CategoryTheory.Functor.hext (fun b ↦
    ObjectProperty.FullSubcategory.ext (Prod.ext rfl b.property.symm)) ?_
  rintro ⟨⟨k, i⟩, (rfl : i = j)⟩ ⟨⟨k', i'⟩, h⟩ f
  obtain rfl : i' = i := h
  exact heq_of_eq (ObjectProperty.hom_ext _ (Prod.ext rfl (Subsingleton.elim _ _)))

/-- **CoCartesian arrows start at a colimit** over an arrow `a` if they start at the values of its
diagram and diagrams over the target of `a` have colimit cones. -/
theorem IsColimitOver.exists_isCoCartesianEdge [InnerFibration r] [Quasicategory S] {a : S _⦋1⦌}
    {F : nerve (Join K (Fin 1)) ⟶ X} (hF : IsColimitOver r F) (hFr : F ≫ r = SSet.const (S.δ 1 a))
    (hlift : ∀ k : (nerve K) _⦋0⦌, ∃ e : X _⦋1⦌,
      X.δ 1 e = (nerveMap (Join.inclLeft K (Fin 1)) ≫ F).app _ k ∧ r.app _ e = a ∧
        IsCoCartesianEdge r e)
    (hcol : ∀ E : nerve K ⟶ X, E ≫ r = SSet.const (S.δ 0 a) →
      ∃ F' : nerve (Join K (Fin 1)) ⟶ X, nerveMap (Join.inclLeft K (Fin 1)) ≫ F' = E ∧
        F' ≫ r = SSet.const (S.δ 0 a) ∧ IsColimitOver r F') :
    ∃ e : X _⦋1⦌, X.δ 1 e = F.app _ (rightVertex K 0 0) ∧ r.app _ e = a ∧
      IsCoCartesianEdge r e := by
  let pr : K × Fin 2 ⥤ Fin 2 := CategoryTheory.Prod.snd K (Fin 2)
  -- extend the diagram by the lifts of the arrow
  let D₀ : nerve (ObjectProperty.FullSubcategory (level K 0)) ⟶ X :=
    nerveMap (levelProj K 0) ≫ nerveMap (Join.inclLeft K (Fin 1)) ≫ F
  have hD₀ : D₀ ≫ r = nerveMap (ObjectProperty.ι (level K 0)) ≫ along pr a := by
    refine Eq.trans ?_ (along_eq_const_source (G := ObjectProperty.ι (level K 0) ⋙ pr) a
      fun b ↦ b.2).symm
    exact (Category.assoc _ _ _).trans ((congrArg (nerveMap (levelProj K 0) ≫ ·)
      ((Category.assoc _ _ _).trans (congrArg (nerveMap (Join.inclLeft K (Fin 1)) ≫ ·) hFr))).trans
        rfl)
  obtain ⟨H, hH₀, hHr, hHc⟩ := exists_leftKanExtension (Y := level K 0) (q := r) (D := D₀)
    (v := along pr a) hD₀ fun b hb ↦ by
      have hb : b.2 = 1 := by
        have h : b.2 ≠ 0 := hb
        revert h
        generalize b.2 = i
        revert i
        decide
      let s₀ : ObjectProperty.FullSubcategory (level K 0) := ⟨(b.1, 0), rfl⟩
      let f₀ : (ObjectProperty.ι (level K 0)).obj s₀ ⟶ b :=
        Prod.mkHom (𝟙 b.1) (homOfLE (Fin.zero_le _))
      have ht : IsTerminal (CostructuredArrow.mk f₀) :=
        IsTerminal.ofUniqueHom (fun A ↦ CostructuredArrow.homMk
          (ObjectProperty.homMk (Prod.mkHom A.hom.1 (homOfLE A.left.2.le))) (Prod.ext
            (Category.comp_id _) (Subsingleton.elim _ _))) fun A m ↦ by
          refine CostructuredArrow.hom_ext _ _ (ObjectProperty.hom_ext _ (Prod.ext ?_
            (Subsingleton.elim _ _)))
          exact (Category.comp_id _).symm.trans (congrArg Prod.fst (CostructuredArrow.w m))
      obtain ⟨e, he₀, hea, he⟩ := hlift (nerveEquiv.symm b.1)
      obtain ⟨F', h₁, h₂, h₃, -⟩ := exists_isColimitOver_of_isTerminal (p := r) ht
        (nerveMap (CostructuredArrow.proj (ObjectProperty.ι (level K 0)) b) ≫ D₀)
        (nerveMap (cone (level K 0) (ComposableArrows.mk₀ b)) ≫ along pr a)
        (congrArg (nerveMap (CostructuredArrow.proj (ObjectProperty.ι (level K 0)) b) ≫ ·) hD₀) e
        (he₀.trans rfl) (hea.trans (along_app_edge a _ rfl hb).symm) he
      exact ⟨F', h₁, h₂, h₃⟩
  -- the colimit cone of the lifts
  obtain ⟨F₁, hF₁, hF₁r, hF₁c⟩ := hcol (nerveMap (Prod.sectL K 1) ≫ H) (by
    rw [Category.assoc, hHr]
    exact along_eq_const_target (G := Prod.sectL K 1 ⋙ pr) a fun _ ↦ rfl)
  -- the colimit cone of the extension
  have hP₁ : HasReflections (level K 1) := fun e he ↦ by
    refine ⟨(e.1, 1), Prod.mkHom (𝟙 e.1) (homOfLE (Fin.le_last _)), rfl, fun {z'} hz g ↦
      ⟨Prod.mkHom g.1 (homOfLE hz.symm.le), Prod.ext (Category.id_comp _)
        (Subsingleton.elim _ _), fun k hk ↦ Prod.ext ?_ (Subsingleton.elim _ _)⟩⟩
    exact (Category.id_comp _).symm.trans (congrArg Prod.fst hk)
  let w : nerve (Join (K × Fin 2) (Fin 1)) ⟶ S := along (coneToTarget pr) a
  obtain ⟨G, -, hGH, hGr, hGc⟩ := exists_isColimitOver_extension (P := level K 1) hP₁
    (nerveMap (Join.mapPair (levelProj K 1) (𝟭 (Fin 1))) ≫ F₁) H w
    (by
      rw [Category.assoc, hF₁r]
      refine Eq.trans ?_ (along_eq_const_target (G := inclFull (level K 1) 0 ⋙ coneToTarget pr) a
        fun b ↦ ?_).symm
      · rfl
      · rcases b with b | b
        exacts [b.property, rfl])
    (hHr.trans rfl)
    (by
      rw [← levelProj_comp_sectL]
      refine (congrArg (nerveMap (levelProj K 1) ≫ ·) hF₁).symm.trans ?_
      exact (congrArg (fun Φ ↦ nerveMap Φ ≫ F₁)
        (inclLeft_comp_mapPair (levelProj K 1) (𝟭 (Fin 1)))).symm)
    (hF₁c.comp_inverse (levelProj K 1) (levelSect K 1) (levelProj_comp_levelSect 1) rfl)
  -- its restriction to the source
  have hrestr := isColimitOver_restriction (P := level K 0) (q := r) (F := G) (fun b hb ↦ by
    rw [hGH]; exact hHc b hb) hGc
  have hF₂c := hrestr.comp_inverse (levelSect K 0) (levelProj K 0) rfl (levelProj_comp_levelSect 0)
  -- the arrow between the two colimit cones
  let F₂ : nerve (Join K (Fin 1)) ⟶ X :=
    nerveMap (Join.mapPair (levelSect K 0) (𝟭 (Fin 1))) ≫ nerveMap (part 0 (level K 0)) ≫ G
  have hF₂ : nerveMap (Join.inclLeft K (Fin 1)) ≫ F = nerveMap (Join.inclLeft K (Fin 1)) ≫ F₂ := by
    refine Eq.trans ?_ (congrArg (fun Φ ↦ nerveMap (Φ ⋙ part 0 (level K 0)) ≫ G)
      (inclLeft_comp_mapPair (levelSect K 0) (𝟭 (Fin 1))).symm)
    refine Eq.trans ?_ (congrArg (nerveMap (levelSect K 0 ⋙ ObjectProperty.ι (level K 0)) ≫ ·)
      hGH).symm
    exact (congrArg (nerveMap (levelSect K 0) ≫ ·) hH₀).symm
  let ends : Join K (Fin 2) ⥤ Fin 2 :=
    Join.mkFunctor ((Functor.const K).obj 0) (𝟭 (Fin 2)) { app := fun _ ↦ homOfLE (Fin.zero_le _) }
  obtain ⟨T, hT₀, hT₁, hTr⟩ := hF.exists_interval F₂ hF₂ (along ends a)
    (hFr ▸ along_eq_const_source (G := mapVertices K (endVertex 0).toOrderHom ⋙ ends) a fun b ↦ by
      rcases b with b | b <;> rfl)
    (Eq.trans (along_congr a (G := mapVertices K (endVertex 1).toOrderHom ⋙ ends)
      (G' := (Join.mapPair (levelSect K 0) (𝟭 (Fin 1)) ⋙ part 0 (level K 0)) ⋙ coneToTarget pr)
        fun b ↦ by rcases b with b | b <;> rfl)
      (congrArg (nerveMap (Join.mapPair (levelSect K 0) (𝟭 (Fin 1)) ⋙ part 0 (level K 0)) ≫ ·)
        hGr).symm)
  have hone : succVertices 0 = (endVertex 1).toOrderHom :=
    OrderHom.ext _ _ (funext fun i ↦ by fin_cases i; rfl)
  refine ⟨_, ?_, ?_, IsColimitOver.isCoCartesianEdge T
    (by rw [nerveMap_inclZero_eq_endCone, hT₀]; exact hF) (by rw [hone]; exact hT₁ ▸ hF₂c)⟩
  · rw [SSet.yonedaEquiv_comp, ← hT₀]
    exact (NatTrans.naturality_apply T _ _).symm.trans
      (congrArg (T.app _) (ComposableArrows.ext₀ rfl))
  · rw [SSet.yonedaEquiv_comp]
    exact (congrArg (fun φ ↦ φ.app (op ⦋1⦌) (Join.inclRight K (Fin 2))) hTr).trans
      (along_app_edge a _ rfl rfl)

end InfinityCat.NerveCone
