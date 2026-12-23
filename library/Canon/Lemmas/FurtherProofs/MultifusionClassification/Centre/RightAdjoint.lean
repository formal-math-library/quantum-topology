import Canon.Lemmas.FurtherProofs.MultifusionClassification.Centre.Invertible

/-!
# Cofree central endomorphisms

In a linear Gray category with duals whose 2-categories of morphisms are finite semisimple, the
universal natural families for an endomorphism of a unit form a central endomorphism, cofree on it.

## Main result

* `exists_cofree`: the cofree central endomorphism on an endomorphism of a unit.
-/

universe w u

open CategoryTheory Bicategory HigherFusion LinearTwoCat ShortProofs.HigherFusion.WittBimodule

namespace FurtherProofs.MultifusionClassification

variable {k : Type w} [Field k] {ι : Type} {D : LinearGrayCat.{w, u} k ι} {i j l m : ι}
  {b : D.EndUnit l}

/-- The half-braiding of a central endomorphism past a unit is trivial. -/
theorem CentralEnd.cell_halfBraiding_unit (z : D.CentralEnd) (i : ι) :
    cell (z.halfBraiding (D.unit i)).hom = idCell (arr (z.app i)) := by
  have h := (congrArg (fun t => cell (z.halfBraiding t).hom) (D.unit_tensor (D.unit i))).symm.trans
    (cell_halfBraiding_tensor z (D.unit i) (D.unit i))
  have h' : (z.halfBraiding (D.unit i)).hom ≫ eqToHom (eq_of_arr (by simp)) ≫
      (z.halfBraiding (D.unit i)).hom = (z.halfBraiding (D.unit i)).hom := by
    apply eq_of_cell
    simpa using h.symm
  rw [← Iso.eq_inv_comp, Iso.inv_hom_id] at h'
  have := congrArg cell h'
  simpa using this

/-- The 2-morphism past `x` of a 2-morphism from a central endomorphism. -/
def centralMap (z : D.CentralEnd) (f : z.app l ⟶ b) (x : D.hom j l) :
    ((D.right x).map _ _).obj (z.app j) ⟶ (D.actLeft (D.tensor (D.unit j) x)).obj b :=
  castCell ((z.halfBraiding x).hom ≫ (D.actLeft x).map f) (by simp) (by simp [D.unit_tensor])

@[simp]
theorem cell_centralMap (z : D.CentralEnd) (f : z.app l ⟶ b) (x : D.hom j l) :
    cell (centralMap z f x) = vcomp (cell (z.halfBraiding x).hom) (cell ((D.actLeft x).map f)) :=
  (cell_castCell _ _ _).trans (cell_comp_eq _ _)

/-- The natural family of a 2-morphism from a central endomorphism. -/
def centralFamily (z : D.CentralEnd) (f : z.app l ⟶ b) (j : ι) : families b (z.app j) :=
  ⟨centralMap z f, fun x x' g => by
    have h := LegsComm.comp (z.natural g) (legsComm_swapLeft D f g)
    unfold LegsComm at h
    apply eq_of_cell
    simpa [-comp_whiskerRight, -whiskerLeft_comp, D.unit_tensor] using congrArg cell h⟩

section

variable {J : ∀ j, D.EndUnit j} {u : ∀ j, families b (J j)} (hu : ∀ j, IsUniversal (u j))
  (hD : ∀ i j, IsFiniteSemisimpleTwoCategory (D.hom i j).Obj k) (hd : D.HasDuals)

/-- The half-braiding of the universal families past a unit is trivial. -/
theorem halfBraiding_unit (i : ι) : halfBraiding hu hD hd (D.unit i) =
    eqToHom (eq_of_arr (by simp)) := by
  refine ((hu i).leftFamily hD hd (D.unit i) _).1 (Subtype.ext (funext fun x => ?_))
  refine (halfBraiding_comp hu hD hd (D.unit i) x).trans ?_
  apply eq_of_cell
  refine ((cell_shift _ _ _).trans
    (congrArg (fun t => cell ((u i).1 t)) (D.unit_tensor x))).trans ?_
  simp [precompFamilies, eqToHom_map]

/-- **The universal families form a central endomorphism.** -/
noncomputable def cofree : D.CentralEnd where
  app := J
  halfBraiding x := @asIso _ _ _ _ (halfBraiding hu hD hd x)
    (isIso_halfBraiding (halfBraiding hu hD hd) (halfBraiding_natural hu hD hd)
      (halfBraiding_tensor hu hD hd)
      (fun i => by rw [halfBraiding_unit hu hD hd i]; infer_instance) hd x)
  natural := halfBraiding_natural hu hD hd
  tensor := halfBraiding_tensor hu hD hd

/-- The counit of the universal families. -/
def counit {J : D.EndUnit l} (u : families b J) : J ⟶ b :=
  castCell (u.1 (D.unit l)) (by simp) (by simp [D.unit_tensor])

@[simp]
theorem cell_counit {J : D.EndUnit l} (u : families b J) :
    cell (counit u) = cell (u.1 (D.unit l)) :=
  cell_castCell _ _ _

/-- The universal families are those of the counit. -/
theorem centralFamily_counit (j : ι) : centralFamily (cofree hu hD hd) (counit (u l)) j = u j := by
  refine Subtype.ext (funext fun x => ?_)
  have h := congrArg cell (halfBraiding_comp hu hD hd x (D.unit l))
  replace h := h.trans ((cell_shift _ _ _).trans
    (congrArg (fun t => cell ((u j).1 t)) (D.tensor_unit x)))
  simp at h
  apply eq_of_cell
  exact (cell_centralMap _ _ _).trans ((congrArg (vcomp _) ((cell_actLeft _ _ _).trans
    (congrArg (leftCell D x) (cell_counit (u l))))).trans h)

/-- The natural family of a composite. -/
theorem precomp_centralFamily {z z' : D.CentralEnd} (g : z ⟶ z') (f : z'.app l ⟶ b) (j : ι) :
    precompFamilies b _ _ (g.app j) (centralFamily z' f j) = centralFamily z (g.app l ≫ f) j := by
  refine Subtype.ext (funext fun x => ?_)
  have h := congrArg cell (g.comm x =≫ (D.actLeft x).map f)
  apply eq_of_cell
  simpa [precompFamilies, centralFamily] using h

/-- The composite of a morphism to the universal families with the counit determines it. -/
theorem cofree_hom_ext {z : D.CentralEnd} {g g' : z ⟶ cofree hu hD hd}
    (h : g.app l ≫ counit (u l) = g'.app l ≫ counit (u l)) : g = g' := by
  refine CentralEnd.hom_ext fun j => (hu j _).1 ?_
  have key (g : z ⟶ cofree hu hD hd) := precomp_centralFamily g (counit (u l)) j
  rw [centralFamily_counit] at key
  exact (key g).trans ((congrArg (fun t => centralFamily z t j) h).trans (key g').symm)

/-- Every 2-morphism from a central endomorphism factors through the counit. -/
theorem exists_comp_counit (z : D.CentralEnd) (f : z.app l ⟶ b) :
    ∃ g : z ⟶ cofree hu hD hd, g.app l ≫ counit (u l) = f := by
  choose g hg using fun j => (hu j (z.app j)).2 (centralFamily z f j)
  have hg' (j : ι) (x : D.hom j l) :
      ((D.right x).map _ _).map (g j) ≫ (u j).1 x = centralMap z f x :=
    congrFun (congrArg Subtype.val (hg j)) x
  refine ⟨{ app := g, comm := fun {i j} x => ?_ }, ?_⟩
  · refine ((hu j).leftFamily hD hd x _).1 (Subtype.ext (funext fun y => ?_))
    change ((D.right y).map _ _).map ((D.actRight x).map (g i) ≫ halfBraiding hu hD hd x) ≫
      (leftFamily x (u j)).1 y = ((D.right y).map _ _).map ((z.halfBraiding x).hom ≫
        (D.actLeft x).map (g j)) ≫ (leftFamily x (u j)).1 y
    rw [Functor.map_comp, Category.assoc, halfBraiding_comp]
    have h₁ := congrArg cell (hg' i (D.tensor x y))
    have h₂ := congrArg (fun t => cell (((D.left x).map _ _).map t)) (hg' j y)
    apply eq_of_cell
    simp [leftCell_rightCell] at h₁ h₂ ⊢
    rw [h₁, h₂, leftCell_vcomp D x (by simp), leftCell_leftCell,
      CentralEnd.cell_halfBraiding_tensor, vcomp_assoc (by simp [leftArr_rightArr]) (by simp)]
  · have h := congrArg cell (hg' l (D.unit l))
    simp [CentralEnd.cell_halfBraiding_unit] at h
    apply eq_of_cell
    rw [cell_comp_eq]
    refine (congrArg (vcomp _) (cell_counit (u l))).trans (h.trans ?_)
    exact (cell_comp_eq (𝟙 _) f).symm.trans (congrArg cell (Category.id_comp f))

include hD hd in
variable (b) in
/-- **There is a central endomorphism with a universal 2-morphism to a given endomorphism**, and its
natural families are universal. -/
theorem exists_cofree [IsAlgClosed k] : ∃ (R : D.CentralEnd) (κ : R.app l ⟶ b),
    (∀ (z : D.CentralEnd) (f : z.app l ⟶ b), ∃! g : z ⟶ R, g.app l ≫ κ = f) ∧
      ∀ j, IsUniversal (centralFamily R κ j) := by
  choose J u hu using fun j => exists_universal_family b (D.unit j)
    ((hD j j).isFiniteSemisimple _ _) (hD j l)
  refine ⟨cofree hu hD hd, counit (u l), fun z f => ?_, fun j => ?_⟩
  · obtain ⟨g, hg⟩ := exists_comp_counit hu hD hd z f
    exact ⟨g, hg, fun g' hg' => cofree_hom_ext hu hD hd (hg'.trans hg.symm)⟩
  · rw [centralFamily_counit]
    exact hu j

end

end FurtherProofs.MultifusionClassification
