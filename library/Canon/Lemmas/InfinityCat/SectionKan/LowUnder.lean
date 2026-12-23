import Canon.Lemmas.InfinityCat.KanExtension.ReflectivePairing
import Canon.Lemmas.InfinityCat.KanExtension.Cells
import Canon.Lemmas.InfinityCat.SectionKan.LowCells

/-!
# The low objects under an object of a pointed stage

An object of the pointed stage outside the low part is at time `1`.  The low objects under it
are the arrows in `W` to `o` and to `z`; the null ones to `o` reflect, in the opposite category,
into those to `z`, so what remains are the cells and the arrows to `z`, and there are no arrows
between different cells and none from `z` to a cell.

## Main definitions and results

* `InfinityCat.SectionKan.IsZeroUnder`, `InfinityCat.SectionKan.underArrow`
* `InfinityCat.SectionKan.IsCellFamily.hasReflections_isPiece`
-/

universe w u

open CategoryTheory Opposite

namespace InfinityCat.SectionKan

open KanExtension Reflective

variable {B : Type u} [Category.{0} B] {W : MorphismProperty B} [W.IsMultiplicative] {o z : B}

variable (W) in
/-- The projection of the pointed stage to the base. -/
abbrev pointedProj (o : B) : Pointed W o ⥤ B := Stage.proj _ _ ⋙ subIncl W

variable (W o z) in
/-- The objects over `o` and `z`, in the opposite of the pointed stage. -/
abbrev IsLowOp : (Pointed W o)ᵒᵖ → Prop := fun a ↦ isLow W o z a.unop

/-- An object outside the low part is at time `1`. -/
theorem time_eq_one {a : Pointed W o} (h : ¬ isLow W o z a) : a.time = 1 := by
  rcases Fin.exists_fin_two.1 ⟨a.time, rfl⟩ with h₀ | h₁
  · exact absurd (Or.inl (a.mem h₀)) h
  · exact h₁

/-- An object at time `1` is determined by the object under it. -/
theorem pointed_ext {a a' : Pointed W o} (ha : a.time = 1) (ha' : a'.time = 1)
    (h : (pointedProj W o).obj a = (pointedProj W o).obj a') : a = a' :=
  Stage.ext (sub_ext W h) (ha.trans ha'.symm)

/-- An arrow of the pointed stage is determined by the arrow under it. -/
theorem pointedHom_ext {a a' : Pointed W o} {f g : a ⟶ a'}
    (h : (pointedProj W o).map f = (pointedProj W o).map g) : f = g :=
  Stage.hom_ext (ObjectProperty.hom_ext _ (Stage.hom_ext h))

/-- An arrow of the pointed stage lies in `W`. -/
theorem pointedHom_mem {a a' : Pointed W o} (f : a ⟶ a') : W ((pointedProj W o).map f) :=
  f.1.hom.2.2 a'.obj.property

/-- An arrow of the pointed stage to an object at time `1`. -/
def pointedHomMk {a a' : Pointed W o} (ha' : a'.time = 1)
    (f : (pointedProj W o).obj a ⟶ (pointedProj W o).obj a') (hf : W f) : a ⟶ a' :=
  ⟨ObjectProperty.homMk ⟨f, a.obj.property.trans_le (Fin.zero_le _), fun _ ↦ hf⟩,
    ha' ▸ Fin.le_last a.time, fun h ↦ absurd (ha'.symm.trans h) (by decide)⟩

variable {b : (Pointed W o)ᵒᵖ}

/-- The arrow of the base to an object under `b`. -/
abbrev underArrow (e : Below (IsLowOp W o z) b) :
    (pointedProj W o).obj b.unop ⟶ (pointedProj W o).obj e.left.obj.unop :=
  (pointedProj W o).map e.hom.unop

/-- The objects under an object outside the low part are at time `1`. -/
theorem under_time (hb : ¬ IsLowOp W o z b) (e : Below (IsLowOp W o z) b) :
    e.left.obj.unop.time = 1 :=
  le_antisymm (Fin.le_last _) ((time_eq_one hb).symm.le.trans e.hom.unop.2.1)

variable (hP : IsPointedPair W o z)

/-- The objects under `b` over `z`. -/
abbrev IsZeroUnder (e : Below (IsLowOp W o z) b) : Prop :=
  (pointedProj W o).obj e.left.obj.unop = z

/-- An arrow in `W` to `o` or `z`, as an object under `b`. -/
def mkUnder {c : B} (hc : c = o ∨ c = z) (f : (pointedProj W o).obj b.unop ⟶ c) (hf : W f) :
    Below (IsLowOp W o z) b :=
  CostructuredArrow.mk
    (Y := (⟨op ((Stage.top _ _).obj (toSub W c)), hc⟩ :
      ObjectProperty.FullSubcategory (IsLowOp W o z)))
    (pointedHomMk (a := b.unop) (a' := (Stage.top _ _).obj (toSub W c)) rfl f hf).op

/-- Every object under an object outside the low part is one of these. -/
theorem exists_eq_mkUnder (hb : ¬ IsLowOp W o z b) (e : Below (IsLowOp W o z) b) :
    ∃ (c : B) (hc : c = o ∨ c = z) (f : (pointedProj W o).obj b.unop ⟶ c) (hf : W f),
      e = mkUnder hc f hf := by
  have ht := under_time hb e
  obtain ⟨⟨⟨a⟩, ha⟩, ⟨⟨⟩⟩, k⟩ := e
  obtain ⟨c, rfl⟩ : ∃ c, a = (Stage.top _ _).obj (toSub W c) :=
    ⟨(pointedProj W o).obj a, pointed_ext ht rfl rfl⟩
  exact ⟨_, ha, _, pointedHom_mem k.unop, congrArg CostructuredArrow.mk
    (Quiver.Hom.unop_inj (pointedHom_ext rfl))⟩

/-- An arrow between objects under `b`, from one of the base. -/
def mkUnderHom {c c' : B} {hc : c = o ∨ c = z} {hc' : c' = o ∨ c' = z}
    {f : (pointedProj W o).obj b.unop ⟶ c} {hf : W f}
    {f' : (pointedProj W o).obj b.unop ⟶ c'} {hf' : W f'}
    (g : c ⟶ c') (hg : W g) (h : f ≫ g = f') : mkUnder hc' f' hf' ⟶ mkUnder hc f hf :=
  CostructuredArrow.homMk
    (ObjectProperty.homMk (pointedHomMk (a := (Stage.top _ _).obj (toSub W c))
      (a' := (Stage.top _ _).obj (toSub W c')) rfl g hg).op)
    (Quiver.Hom.unop_inj (pointedHom_ext h))

/-- The triangle of an arrow between objects under `b`. -/
theorem underHom_comm {e e' : Below (IsLowOp W o z) b} (k : e ⟶ e') :
    underArrow e' ≫ (pointedProj W o).map k.left.hom.unop = underArrow e := by
  rw [← (pointedProj W o).map_comp]
  exact congrArg (fun q ↦ (pointedProj W o).map (Quiver.Hom.unop q)) (CostructuredArrow.w k)

/-- An arrow between objects under `b` is determined by the arrow of the base. -/
theorem underHom_ext {e e' : Below (IsLowOp W o z) b} {k k' : e ⟶ e'}
    (h : (pointedProj W o).map k.left.hom.unop = (pointedProj W o).map k'.left.hom.unop) :
    k = k' :=
  CostructuredArrow.hom_ext _ _ (ObjectProperty.hom_ext _ (Quiver.Hom.unop_inj (pointedHom_ext h)))

section Cells

variable {ι : Type w} (ρ : ι → ((pointedProj W o).obj b.unop ⟶ o))

variable (z) in
/-- The objects under `b` given by cells. -/
abbrev IsCellUnder : ObjectProperty (Below (IsLowOp W o z) b) := fun e ↦
  ∃ i, Arrow.mk (underArrow e) = Arrow.mk (ρ i)

variable (z) in
/-- The cells and the arrows to `z`. -/
abbrev IsPiece : ObjectProperty (Below (IsLowOp W o z) b) := fun e ↦
  IsZeroUnder e ∨ IsCellUnder z ρ e

variable {ρ} (hρ : IsCellFamily W o z ((pointedProj W o).obj b.unop) ρ)
  (hb : ¬ IsLowOp W o z b)

/-- The object of the `i`th cell. -/
abbrev cellUnder (i : ι) : Below (IsLowOp W o z) b := mkUnder (Or.inl rfl) (ρ i) (hρ.mem i)

theorem isCellUnder_cellUnder (i : ι) : IsCellUnder z ρ (cellUnder hρ i) := ⟨i, rfl⟩

include hb in
/-- A cell is one of these objects. -/
theorem exists_eq_cellUnder {e : Below (IsLowOp W o z) b} (he : IsCellUnder z ρ e) :
    ∃ i, e = cellUnder hρ i := by
  obtain ⟨c, hc, f, hf, rfl⟩ := exists_eq_mkUnder hb e
  obtain ⟨i, hi⟩ := he
  obtain rfl : o = c := (congrArg (fun a : Arrow B ↦ a.right) hi).symm
  obtain rfl : f = ρ i := Arrow.mk_injective _ _ hi
  exact ⟨i, rfl⟩

include hP hρ in
/-- An arrow of `W` from `o` that keeps a cell or leads to another one is the identity. -/
theorem cell_hom_eq_id {i j : ι} {u : o ⟶ o} (hu : W u) (h : ρ j ≫ u = ρ i) :
    u = 𝟙 o ∧ i = j := by
  rcases hP.id_or_null u hu with rfl | ⟨g, k, hg, hk, rfl⟩
  · exact ⟨rfl, hρ.injective (h.symm.trans (Category.comp_id _))⟩
  · exact absurd ((Category.assoc _ _ _).trans h)
      (hρ.not_null i _ _ (W.comp_mem _ _ (hρ.mem j) hg) hk)

include hP hρ hb in
/-- An arrow between cells is the identity. -/
theorem eq_of_cellHom {e e' : Below (IsLowOp W o z) b} (he : IsCellUnder z ρ e)
    (he' : IsCellUnder z ρ e') (k : e ⟶ e') : e = e' := by
  obtain ⟨i, rfl⟩ := exists_eq_cellUnder hρ hb he
  obtain ⟨j, rfl⟩ := exists_eq_cellUnder hρ hb he'
  rw [(cell_hom_eq_id hP hρ (pointedHom_mem k.left.hom.unop) (underHom_comm k)).2]

include hP hρ hb in
/-- There is at most one arrow between cells. -/
theorem subsingleton_cellHom {e e' : Below (IsLowOp W o z) b} (he : IsCellUnder z ρ e)
    (he' : IsCellUnder z ρ e') : Subsingleton (e ⟶ e') := by
  obtain ⟨i, rfl⟩ := exists_eq_cellUnder hρ hb he
  obtain ⟨j, rfl⟩ := exists_eq_cellUnder hρ hb he'
  refine ⟨fun k k' ↦ underHom_ext ?_⟩
  rw [(cell_hom_eq_id hP hρ (pointedHom_mem k.left.hom.unop) (underHom_comm k)).1,
    (cell_hom_eq_id hP hρ (pointedHom_mem k'.left.hom.unop) (underHom_comm k')).1]

include hρ hb in
/-- No arrow leads from a cell to an arrow to `z`. -/
theorem isEmpty_cell_to_zero {e e' : Below (IsLowOp W o z) b} (he : IsCellUnder z ρ e)
    (he' : IsZeroUnder e') : IsEmpty (e ⟶ e') := by
  obtain ⟨i, rfl⟩ := exists_eq_cellUnder hρ hb he
  obtain ⟨c, hc, f, hf, rfl⟩ := exists_eq_mkUnder hb e'
  obtain rfl : c = z := he'
  exact ⟨fun k ↦ hρ.not_null i f _ hf (pointedHom_mem k.left.hom.unop) (underHom_comm k)⟩

include hP hρ hb in
/-- **The null arrows to `o` reflect into the arrows to `z`.** -/
theorem IsCellFamily.hasReflections_isPiece : HasReflections (IsPiece z ρ) := by
  intro e he
  obtain ⟨c, hc, f, hf, rfl⟩ := exists_eq_mkUnder hb e
  obtain rfl : o = c := (hc.resolve_right fun h ↦ he (Or.inl h)).symm
  rcases hρ.cell_or_null f hf with ⟨i, rfl⟩ | ⟨g, h, hg, hh, rfl⟩
  · exact absurd (Or.inr ⟨i, rfl⟩) he
  refine ⟨mkUnder (Or.inr rfl) g hg, mkUnderHom h hh rfl, Or.inl rfl, fun {e'} he' k ↦ ?_⟩
  obtain ⟨c', hc', f', hf', rfl⟩ := exists_eq_mkUnder hb e'
  let u : c' ⟶ o := (pointedProj W o).map k.left.hom.unop
  have hu : W u := pointedHom_mem k.left.hom.unop
  have huf : f' ≫ u = g ≫ h := underHom_comm k
  rcases he' with hz | ⟨i, hi⟩
  · obtain rfl : c' = z := hz
    have huh : u = h := hP.existsUnique.unique hu hh
    obtain rfl : f' = g := hρ.cancel _ _ _ hf' hg hh (huh ▸ huf)
    refine ⟨mkUnderHom (𝟙 _) (W.id_mem _) (Category.comp_id _),
      underHom_ext (((pointedProj W o).map_comp _ _).trans
        ((Category.id_comp _).trans huh.symm)), fun l _ ↦ underHom_ext ?_⟩
    exact hP.eq_id _ (pointedHom_mem l.left.hom.unop)
  · obtain rfl : o = c' := (congrArg (fun a : Arrow B ↦ a.right) hi).symm
    obtain rfl : f' = ρ i := Arrow.mk_injective _ _ hi
    rcases hP.id_or_null u hu with hid | ⟨g', h', hg', hh', hgh⟩
    · refine absurd ?_ (hρ.not_null i g h hg hh)
      rw [← huf, hid, Category.comp_id]
    obtain rfl : h' = h := hP.existsUnique.unique hh' hh
    have hfac : ρ i ≫ g' = g :=
      hρ.cancel _ _ _ (W.comp_mem _ _ hf' hg') hg hh (by rw [Category.assoc, hgh, huf])
    refine ⟨mkUnderHom g' hg' hfac, underHom_ext (((pointedProj W o).map_comp _ _).trans hgh), fun l hl ↦ underHom_ext ?_⟩
    exact hP.cancel _ _ _ (pointedHom_mem l.left.hom.unop) hg' hh
      (((pointedProj W o).map_comp _ _).symm.trans
        ((congrArg (fun m ↦ (pointedProj W o).map m.left.hom.unop) hl).trans hgh.symm))

end Cells

end InfinityCat.SectionKan
