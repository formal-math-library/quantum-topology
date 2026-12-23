import Canon.CobordismLurie.SegalDiagram

/-!
# Composites in a diagram of categories and its triangles

In a diagram of categories over labelled simplices with the Segal condition, an object over a
2-simplex compares the composite of its short edges with its long edge. These comparisons are
natural, the unitors are those of degenerate objects, and the associator compares the four faces of
an object over a 3-simplex.

## Main definitions and results

* `Published3.Links.SegalTriangle.compIso`: the comparison.
* `Published3.Links.SegalTriangle.compIso_hom_comp`: naturality.
* `Published3.Links.SegalTriangle.compIso_hom_eq_leftIso`, `compIso_hom_eq_rightIso`,
  `compIso_assoc`: the coherence isomorphisms.
-/

noncomputable section

open CategoryTheory CategoryTheory.Prod Opposite
open CobordismLurie CobordismLurie.LabelledSimplex CobordismLurie.IsSegalDiagram

namespace Published3.Links.SegalTriangle

variable {O : Type} {P : (LabelledSimplex O)ᵒᵖ ⥤ Cat.{0, 0}} (hP : IsSegalDiagram P)
  {t : LabelledSimplex O} {x y z : O}

/-- The 2-simplex over a triple. -/
def triangle (x y z : O) : TriangleOn (edge₀₁ x y z) (edge₁₂ x y z) (edge₀₂ x y z) :=
  TriangleOn.ofValues rfl rfl rfl

/-- An object over a triple compares the composite of its short edges with the long one. -/
def compIso {V : level P (triple x y z)} {f : level P (pair x y)} {g : level P (pair y z)}
    {h : level P (pair x z)} (e₁ : f = (pr P (edge₀₁ x y z)).obj V)
    (e₂ : g = (pr P (edge₁₂ x y z)).obj V) (e₃ : (pr P (edge₀₂ x y z)).obj V = h) :
    (hP.compFunctor x y z).obj (f, g) ≅ h :=
  hP.foldIso (triangle x y z) (eqToIso e₁) (eqToIso e₂) ≪≫ eqToIso e₃

/-- The comparison with an object identified with the first edge. -/
theorem map_eqToHom_comp_compIso {V : level P (triple x y z)} {f f' : level P (pair x y)}
    {g g' : level P (pair y z)} {h : level P (pair x z)} (i : f = f') (j : g = g')
    (e₁ : f' = (pr P (edge₀₁ x y z)).obj V) (e₂ : g' = (pr P (edge₁₂ x y z)).obj V)
    (e₃ : (pr P (edge₀₂ x y z)).obj V = h) :
    (hP.compFunctor x y z).map (eqToHom i ×ₘ eqToHom j) ≫ (compIso hP e₁ e₂ e₃).hom =
      (compIso hP (i.trans e₁) (j.trans e₂) e₃).hom := by
  subst i j
  exact (congrArg (· ≫ _) ((hP.compFunctor x y z).map_id _)).trans (Category.id_comp _)

/-- The comparison is natural. -/
theorem compIso_hom_comp {V V' : level P (triple x y z)} (Φ : V ⟶ V') {f f' : level P (pair x y)}
    {g g' : level P (pair y z)} {h h' : level P (pair x z)}
    {e₁ : f = (pr P (edge₀₁ x y z)).obj V} {e₂ : g = (pr P (edge₁₂ x y z)).obj V}
    {e₃ : (pr P (edge₀₂ x y z)).obj V = h} {e₁' : f' = (pr P (edge₀₁ x y z)).obj V'}
    {e₂' : g' = (pr P (edge₁₂ x y z)).obj V'} {e₃' : (pr P (edge₀₂ x y z)).obj V' = h'}
    {a : f ⟶ f'} {b : g ⟶ g'} {c : h ⟶ h'}
    (ha : (pr P (edge₀₁ x y z)).map Φ = eqToHom e₁.symm ≫ a ≫ eqToHom e₁')
    (hb : (pr P (edge₁₂ x y z)).map Φ = eqToHom e₂.symm ≫ b ≫ eqToHom e₂')
    (hc : (pr P (edge₀₂ x y z)).map Φ = eqToHom e₃ ≫ c ≫ eqToHom e₃'.symm) :
    (compIso hP e₁ e₂ e₃).hom ≫ c =
      (hP.compFunctor x y z).map (a ×ₘ b) ≫ (compIso hP e₁' e₂' e₃').hom := by
  have k := hP.fold_comp_map (triangle x y z) (eqToHom e₁) (eqToHom e₂) Φ
  rw [ha, hb, hc, eqToHom_trans_assoc, eqToHom_trans_assoc, eqToHom_refl, eqToHom_refl,
    Category.id_comp, Category.id_comp, ← hP.map_comp_fold] at k
  simp only [compIso, foldIso, Iso.trans_hom, asIso_hom, eqToIso.hom, Category.assoc]
  rw [← Category.assoc _ _ (eqToHom e₃'), ← k]
  simp

/-- The comparison for a triangle of a simplex. -/
theorem fold_eq_compIso {ea : pair x y ⟶ t} {eb : pair y z ⟶ t} {ec : pair x z ⟶ t}
    (s : TriangleOn ea eb ec) {W : level P t} {V : level P (triple x y z)}
    (hV : (pr P s.map).obj W = V) {f : level P (pair x y)} {g : level P (pair y z)}
    {h : level P (pair x z)} (d₁ : f = (pr P ea).obj W) (d₂ : g = (pr P eb).obj W)
    (d₃ : (pr P ec).obj W = h) (e₁ : f = (pr P (edge₀₁ x y z)).obj V)
    (e₂ : g = (pr P (edge₁₂ x y z)).obj V) (e₃ : (pr P (edge₀₂ x y z)).obj V = h) :
    hP.fold s (eqToHom d₁) (eqToHom d₂) ≫ eqToHom d₃ = (compIso hP e₁ e₂ e₃).hom := by
  have k := hP.fold_comp (triangle x y z) s.map s.fst_eq s.snd_eq s.long_eq s (eqToHom d₁)
    (eqToHom d₂)
  subst hV d₃
  simp only [IsSegalDiagram.cmp, Iso.app_hom, eqToIso.hom, eqToHom_app, eqToHom_trans] at k
  simp only [compIso, foldIso, Iso.trans_hom, asIso_hom, eqToIso.hom, ← k, Category.assoc,
    eqToHom_trans]

/-- The comparison of the unit with an object over it is an identification. -/
theorem exists_baseIso_hom_eq (base : ∀ a, level P (point a)) (w : point x ⟶ t) {W : level P t}
    (h : base x = (pr P w).obj W) :
    ∃ h' : unitObj base x = (pr P (degen x ≫ w)).obj W, (hP.baseIso base w W).hom = eqToHom h' := by
  refine ⟨(congrArg (pr P (degen x)).obj h).trans (Functor.congr_obj (pr_comp _ w rfl) W).symm, ?_⟩
  simp only [baseIso, IsSegalDiagram.cmp, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom,
    Iso.app_inv, eqToIso.inv, eqToHom_app]
  rw [hP.zero_hom_ext (hP.zeroIso _ _).hom (eqToHom h), eqToHom_map, eqToHom_trans]

/-- The left unitor as the comparison of a degenerate object over a triple. -/
theorem compIso_hom_eq_leftIso (base : ∀ a, level P (point a)) {V : level P (triple x x y)}
    {g : level P (pair x y)} (h : base x = (pr P ((triple x x y).vertex 0)).obj V)
    (hV : (pr P (TriangleOn.unitLeft ((triple x x y).vertex 0) (edge₀₂ x x y) rfl).map).obj V = V)
    (e₁ : unitObj base x = (pr P (edge₀₁ x x y)).obj V) (e₂ : g = (pr P (edge₁₂ x x y)).obj V)
    (e₃ : (pr P (edge₀₂ x x y)).obj V = g) :
    (compIso hP e₁ e₂ e₃).hom = (hP.leftIso base g).hom := by
  obtain ⟨h', e'⟩ := exists_baseIso_hom_eq hP base _ h
  have k := hP.leftIso_fold base _ rfl (TriangleOn.unitLeft ((triple x x y).vertex 0)
    (edge₀₂ x x y) rfl) (W := V) (eqToHom e₃.symm)
  rw [e'] at k
  rw [← fold_eq_compIso hP _ hV h' e₃.symm e₃ e₁ e₂ e₃, ← k, Category.assoc, eqToHom_trans,
    eqToHom_refl, Category.comp_id]

/-- The right unitor as the comparison of a degenerate object over a triple. -/
theorem compIso_hom_eq_rightIso (base : ∀ a, level P (point a)) {V : level P (triple x y y)}
    {f : level P (pair x y)} (h : base y = (pr P ((triple x y y).vertex 2)).obj V)
    (hV : (pr P (TriangleOn.unitRight (edge₀₂ x y y) ((triple x y y).vertex 2) rfl).map).obj V = V)
    (e₁ : f = (pr P (edge₀₁ x y y)).obj V) (e₂ : unitObj base y = (pr P (edge₁₂ x y y)).obj V)
    (e₃ : (pr P (edge₀₂ x y y)).obj V = f) :
    (compIso hP e₁ e₂ e₃).hom = (hP.rightIso base f).hom := by
  obtain ⟨h', e'⟩ := exists_baseIso_hom_eq hP base _ h
  have k := hP.rightIso_fold base _ rfl (TriangleOn.unitRight (edge₀₂ x y y)
    ((triple x y y).vertex 2) rfl) (W := V) (eqToHom e₃.symm)
  rw [e'] at k
  rw [← fold_eq_compIso hP _ hV e₃.symm h' e₃ e₁ e₂ e₃, ← k, Category.assoc, eqToHom_trans,
    eqToHom_refl, Category.comp_id]

/-- An edge of a face. -/
theorem eq_obj_of_face {a b c x y : O} (s : triple a b c ⟶ t) {e : pair x y ⟶ triple a b c}
    {e' : pair x y ⟶ t} (h : e ≫ s = e') {W : level P t} {V : level P (triple a b c)}
    (hV : (pr P s).obj W = V) {f : level P (pair x y)} (hf : f = (pr P e).obj V) :
    f = (pr P e').obj W := by
  subst hV hf
  exact (Functor.congr_obj (pr_comp _ _ h) W).symm

/-- The comparisons of the faces of a 3-simplex. -/
theorem compIso_assoc {a b c d : O} {W : level P (quadruple a b c d)} {p : level P (pair a b)}
    {q : level P (pair b c)} {s : level P (pair c d)} {pq : level P (pair a c)}
    {qs : level P (pair b d)} {r : level P (pair a d)} {V₀ : level P (triple b c d)}
    {V₁ : level P (triple a c d)} {V₂ : level P (triple a b d)} {V₃ : level P (triple a b c)}
    (h₀ : (pr P (face₁₂₃ a b c d).map).obj W = V₀) (h₁ : (pr P (face₀₂₃ a b c d).map).obj W = V₁)
    (h₂ : (pr P (face₀₁₃ a b c d).map).obj W = V₂) (h₃ : (pr P (face₀₁₂ a b c d).map).obj W = V₃)
    (a₀ : q = (pr P (edge₀₁ b c d)).obj V₀) (b₀ : s = (pr P (edge₁₂ b c d)).obj V₀)
    (c₀ : (pr P (edge₀₂ b c d)).obj V₀ = qs) (a₁ : pq = (pr P (edge₀₁ a c d)).obj V₁)
    (b₁ : s = (pr P (edge₁₂ a c d)).obj V₁) (c₁ : (pr P (edge₀₂ a c d)).obj V₁ = r)
    (a₂ : p = (pr P (edge₀₁ a b d)).obj V₂) (b₂ : qs = (pr P (edge₁₂ a b d)).obj V₂)
    (c₂ : (pr P (edge₀₂ a b d)).obj V₂ = r) (a₃ : p = (pr P (edge₀₁ a b c)).obj V₃)
    (b₃ : q = (pr P (edge₁₂ a b c)).obj V₃) (c₃ : (pr P (edge₀₂ a b c)).obj V₃ = pq) :
    (hP.compFunctor a c d).map ((compIso hP a₃ b₃ c₃).hom ×ₘ 𝟙 s) ≫ (compIso hP a₁ b₁ c₁).hom =
      (hP.assocIso p q s).hom ≫ (hP.compFunctor a b d).map (𝟙 p ×ₘ (compIso hP a₀ b₀ c₀).hom) ≫
        (compIso hP a₂ b₂ c₂).hom := by
  have dp := eq_obj_of_face _ (face₀₁₂ a b c d).fst_eq h₃ a₃
  have dq := eq_obj_of_face _ (face₀₁₂ a b c d).snd_eq h₃ b₃
  have ds := eq_obj_of_face _ (face₁₂₃ a b c d).snd_eq h₀ b₀
  have dpq := eq_obj_of_face _ (face₀₁₂ a b c d).long_eq h₃ c₃.symm
  have dqs := eq_obj_of_face _ (face₁₂₃ a b c d).long_eq h₀ c₀.symm
  have dr := eq_obj_of_face _ (face₀₁₃ a b c d).long_eq h₂ c₂.symm
  have k := hP.assocIso_fold (face₀₁₂ a b c d) (face₁₂₃ a b c d) (face₀₂₃ a b c d)
    (face₀₁₃ a b c d) (W := W) (eqToHom dp) (eqToHom dq) (eqToHom ds)
  have F₃ := fold_eq_compIso hP (face₀₁₂ a b c d) h₃ dp dq dpq.symm a₃ b₃ c₃
  have F₀ := fold_eq_compIso hP (face₁₂₃ a b c d) h₀ dq ds dqs.symm a₀ b₀ c₀
  have F₁ := fold_eq_compIso hP (face₀₂₃ a b c d) h₁ dpq ds dr.symm a₁ b₁ c₁
  have F₂ := fold_eq_compIso hP (face₀₁₃ a b c d) h₂ dp dqs dr.symm a₂ b₂ c₂
  rw [← F₁, ← F₂, ← Category.assoc, hP.map_comp_fold, ← Category.assoc, ← Category.assoc,
    Category.assoc _ _ (hP.fold _ _ _), hP.map_comp_fold, ← F₃, ← F₀]
  simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id, Category.id_comp]
  rw [← k, Category.assoc]

end Published3.Links.SegalTriangle
