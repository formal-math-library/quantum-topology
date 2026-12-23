import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.HoPoint
import Canon.Lemmas.HigherCat.AdjunctionNamed
import Canon.Lemmas.InfinityCat.DualWords.Basic

/-!
# Reading a bisimplicial space in words

The simplices of the first direction of a bisimplicial space are read as objects over the objects
of `Δᵒᵖ`, with their arrows and their faces.  The parts of one simplex, with the arrows between
them, are then words and morphisms of words.

## Main definitions and results

* `Supplements.CellReading`: a reading.
* `Supplements.CellReading.part`, `Supplements.CellReading.face`,
  `Supplements.CellReading.cell`: the parts of a simplex, their faces and the arrows between them.
* `Supplements.CellReading.cell_face`: arrows commute with faces.
-/

universe u v w

open CategoryTheory Simplicial Opposite HigherCat InfinityCat InfinityCat.DualWords
open InfinityCat.HomotopyAction (ordinal)

noncomputable section

namespace Supplements

variable {Y : SimplicialObject (SimplicialObject SSet.{u})} {𝒜 : Type w} [Category.{v} 𝒜]

/-- A reading of the simplices of the first direction of `Y`, and of the arrows between them, as
objects and arrows over the objects of `Δᵒᵖ`. -/
structure CellReading (hY : ∀ k, IsSegalSpace (Y.obj k)) (q : 𝒜 ⥤ (DeltaN.{u} 1)ᵒᵖ) where
  /-- The objects and the arrows between simplices of one dimension. -/
  functor (k : ℕ) : HoPoint (hY (op ⦋k⦌)) ⥤ 𝒜
  /-- A simplex of dimension `k` lies over `[k]`. -/
  obj_functor (k : ℕ) (x : HoPoint (hY (op ⦋k⦌))) : q.obj ((functor k).obj x) = ordinal k
  /-- The arrows between simplices lie over identities. -/
  isHomLift_map {k : ℕ} {x y : HoPoint (hY (op ⦋k⦌))} (f : x ⟶ y) :
    q.IsHomLift (𝟙 (ordinal k)) ((functor k).map f)
  /-- The arrows to the faces and the degeneracies. -/
  cut {m n : ℕ} (g : (⦋n⦌ : SimplexCategory) ⟶ ⦋m⦌)
    (x : HoPoint (hY (op ⦋m⦌))) :
    (functor m).obj x ⟶ (functor n).obj ((HoPoint.map (Y.map g.op)).obj x)
  /-- They are natural. -/
  cut_naturality {m n : ℕ} (g : (⦋n⦌ : SimplexCategory) ⟶ ⦋m⦌) {x y : HoPoint (hY (op ⦋m⦌))}
    (f : x ⟶ y) : (functor m).map f ≫ cut g y =
      cut g x ≫ (functor n).map ((HoPoint.map (hZ' := hY (op ⦋n⦌)) (Y.map g.op)).map f)
  /-- They are strongly cocartesian. -/
  isStronglyCocartesian_cut {m n : ℕ} (g : (⦋n⦌ : SimplexCategory) ⟶ ⦋m⦌)
    (x : HoPoint (hY (op ⦋m⦌))) : q.IsStronglyCocartesian (ordHom g) (cut g x)
  /-- The arrow to the simplex itself is the identity. -/
  cut_id {m : ℕ} (x : HoPoint (hY (op ⦋m⦌)))
    (h : x = (HoPoint.map (Y.map (𝟙 (⦋m⦌ : SimplexCategory)).op)).obj x) :
    cut (𝟙 (⦋m⦌ : SimplexCategory)) x = (functor m).map (eqToHom h)
  /-- The arrow to a face of a face. -/
  cut_comp {l m n : ℕ} (g : (⦋m⦌ : SimplexCategory) ⟶ ⦋l⦌) (k : (⦋n⦌ : SimplexCategory) ⟶ ⦋m⦌)
    (x : HoPoint (hY (op ⦋l⦌)))
    (h : (HoPoint.map (hZ' := hY (op ⦋n⦌)) (Y.map (k ≫ g).op)).obj x =
      (HoPoint.map (Y.map k.op)).obj ((HoPoint.map (hZ' := hY (op ⦋m⦌)) (Y.map g.op)).obj x)) :
    cut g x ≫ cut k _ = cut (k ≫ g) x ≫ (functor n).map (eqToHom h)

namespace CellReading

variable {hY : ∀ k, IsSegalSpace (Y.obj k)} {q : 𝒜 ⥤ (DeltaN.{u} 1)ᵒᵖ} (R : CellReading hY q)
  {N : ℕ} (ω : ((Y _⦋N⦌) _⦋0⦌) _⦋0⦌)

variable (hY) in
/-- A part of a simplex. -/
def sub {m : ℕ} (θ : (⦋m⦌ : SimplexCategory) ⟶ ⦋N⦌) : HoPoint (hY (op ⦋m⦌)) :=
  ⟨((Y.map θ.op).app (op ⦋0⦌)).app (op ⦋0⦌) ω⟩

variable {ω}

/-- A part of a part. -/
theorem map_sub {m n : ℕ} {θ : (⦋m⦌ : SimplexCategory) ⟶ ⦋N⦌} {g : (⦋n⦌ : SimplexCategory) ⟶ ⦋m⦌}
    {θ' : (⦋n⦌ : SimplexCategory) ⟶ ⦋N⦌} (h : g ≫ θ = θ') :
    (HoPoint.map (hZ' := hY (op ⦋n⦌)) (Y.map g.op)).obj (sub hY ω θ) = sub hY ω θ' := by
  subst h
  refine congrArg HoPoint.mk ?_
  rw [op_comp, Y.map_comp]
  rfl

/-- The source of a face of an arrow between parts. -/
theorem src_map {m n : ℕ} {u : HoArrow (Y _⦋m⦌)} {θ : (⦋m⦌ : SimplexCategory) ⟶ ⦋N⦌}
    {g : (⦋n⦌ : SimplexCategory) ⟶ ⦋m⦌} {θ' : (⦋n⦌ : SimplexCategory) ⟶ ⦋N⦌}
    (hs : u.src = (sub hY ω θ).point) (h : g ≫ θ = θ') :
    (u.map (Y.map g.op)).src = (sub hY ω θ').point := by
  rw [← map_sub (hY := hY) h]
  exact congrArg (((Y.map g.op).app (op ⦋0⦌)).app (op ⦋0⦌)) hs

/-- The target of a face of an arrow between parts. -/
theorem tgt_map {m n : ℕ} {u : HoArrow (Y _⦋m⦌)} {θ : (⦋m⦌ : SimplexCategory) ⟶ ⦋N⦌}
    {g : (⦋n⦌ : SimplexCategory) ⟶ ⦋m⦌} {θ' : (⦋n⦌ : SimplexCategory) ⟶ ⦋N⦌}
    (ht : u.tgt = (sub hY ω θ).point) (h : g ≫ θ = θ') :
    (u.map (Y.map g.op)).tgt = (sub hY ω θ').point := by
  rw [← map_sub (hY := hY) h]
  exact congrArg (((Y.map g.op).app (op ⦋0⦌)).app (op ⦋0⦌)) ht

variable (ω) in
/-- The object of a part of a simplex. -/
abbrev part {m : ℕ} (θ : (⦋m⦌ : SimplexCategory) ⟶ ⦋N⦌) : 𝒜 :=
  (R.functor m).obj (sub hY ω θ)

/-- A part of dimension `m` lies over `[m]`. -/
theorem obj_part {m : ℕ} (θ : (⦋m⦌ : SimplexCategory) ⟶ ⦋N⦌) : q.obj (R.part ω θ) = ordinal m :=
  R.obj_functor m _

/-- The arrow to a part of a part. -/
def face {m n : ℕ} {θ : (⦋m⦌ : SimplexCategory) ⟶ ⦋N⦌} {θ' : (⦋n⦌ : SimplexCategory) ⟶ ⦋N⦌}
    (g : (⦋n⦌ : SimplexCategory) ⟶ ⦋m⦌) (h : g ≫ θ = θ' := by as_aux_lemma => decide) :
    R.part ω θ ⟶ R.part ω θ' :=
  R.cut g (sub hY ω θ) ≫ (R.functor n).map (eqToHom (map_sub h))

/-- The arrow of an arrow between two parts. -/
def cell {m : ℕ} {θ θ' : (⦋m⦌ : SimplexCategory) ⟶ ⦋N⦌} (u : HoArrow (Y _⦋m⦌))
    (hs : u.src = (sub hY ω θ).point) (ht : u.tgt = (sub hY ω θ').point) :
    R.part ω θ ⟶ R.part ω θ' :=
  (R.functor m).map (HoPoint.exists_arrow_eq u hs ht).choose

/-- The arrow of a class. -/
theorem map_eq_cell {m : ℕ} {θ θ' : (⦋m⦌ : SimplexCategory) ⟶ ⦋N⦌} {u : HoArrow (Y _⦋m⦌)}
    (f : sub hY ω θ ⟶ sub hY ω θ') (hf : HoPoint.arrow f = u) (hs : u.src = (sub hY ω θ).point)
    (ht : u.tgt = (sub hY ω θ').point) : (R.functor m).map f = R.cell u hs ht :=
  congrArg (R.functor m).map (HoPoint.arrow_injective
    (hf.trans (HoPoint.exists_arrow_eq u hs ht).choose_spec.symm))

section Cell

variable {m : ℕ} {θ θ' θ'' : (⦋m⦌ : SimplexCategory) ⟶ ⦋N⦌} {u u' u'' : HoArrow (Y _⦋m⦌)}

instance isHomLift_cell (hs : u.src = (sub hY ω θ).point) (ht : u.tgt = (sub hY ω θ').point) :
    q.IsHomLift (𝟙 (ordinal m)) (R.cell u hs ht) :=
  R.isHomLift_map _

/-- The arrow of a composite. -/
theorem cell_comp (h : HoArrow.IsComposite u u' u'') (hs : u.src = (sub hY ω θ).point)
    (ht : u.tgt = (sub hY ω θ').point) (hs' : u'.src = (sub hY ω θ').point)
    (ht' : u'.tgt = (sub hY ω θ'').point) (hs'' : u''.src = (sub hY ω θ).point)
    (ht'' : u''.tgt = (sub hY ω θ'').point) :
    R.cell u hs ht ≫ R.cell u' hs' ht' = R.cell u'' hs'' ht'' := by
  rw [cell, cell, ← Functor.map_comp]
  refine R.map_eq_cell _ ?_ _ _
  obtain ⟨g, hg⟩ := HoPoint.exists_arrow_eq (hZ := hY (op ⦋m⦌)) u'' hs'' ht''
  rw [← hg]
  refine congrArg HoPoint.arrow ((HoPoint.isComposite_arrow_iff _ _ _).1 ?_)
  rw [(HoPoint.exists_arrow_eq u hs ht).choose_spec,
    (HoPoint.exists_arrow_eq u' hs' ht').choose_spec, hg]
  exact h

/-- The arrow of an identity. -/
theorem cell_id (h : u = HoArrow.id (sub hY ω θ).point) (hs : u.src = (sub hY ω θ).point)
    (ht : u.tgt = (sub hY ω θ).point) : R.cell u hs ht = 𝟙 _ :=
  (R.map_eq_cell (𝟙 _) h.symm hs ht).symm.trans ((R.functor m).map_id _)

end Cell

section Face

variable {l m n : ℕ} {θ : (⦋l⦌ : SimplexCategory) ⟶ ⦋N⦌} {θ' : (⦋m⦌ : SimplexCategory) ⟶ ⦋N⦌}
  {θ'' : (⦋n⦌ : SimplexCategory) ⟶ ⦋N⦌}

instance isStronglyCocartesian_face (g : (⦋m⦌ : SimplexCategory) ⟶ ⦋l⦌) (h : g ≫ θ = θ') :
    q.IsStronglyCocartesian (ordHom g) (R.face (ω := ω) g h) := by
  have := R.isStronglyCocartesian_cut g (sub hY ω θ)
  have h₁ := R.isHomLift_map (eqToHom (map_sub (hY := hY) (ω := ω) h))
  have h₂ : q.IsStronglyCocartesian (𝟙 (ordinal m))
      ((R.functor m).map (eqToHom (map_sub (hY := hY) (ω := ω) h))) :=
    Functor.IsStronglyCocartesian.of_isIso _ _ _
  have : q.IsStronglyCocartesian (ordHom g ≫ 𝟙 (ordinal m)) (R.face (ω := ω) g h) :=
    inferInstanceAs (q.IsStronglyCocartesian _ (R.cut g (sub hY ω θ) ≫ (R.functor m).map _))
  rwa [Category.comp_id] at this

/-- The arrow to the whole part is the identity. -/
theorem face_id {g : (⦋l⦌ : SimplexCategory) ⟶ ⦋l⦌}
    (hg : g = 𝟙 _) (h : g ≫ θ = θ) : R.face (ω := ω) g h = 𝟙 _ := by
  subst hg
  rw [face, R.cut_id _ (map_sub h).symm, ← Functor.map_comp, eqToHom_trans, eqToHom_refl,
    CategoryTheory.Functor.map_id]

/-- The arrow to a part of a part of a part. -/
theorem face_comp {g : (⦋m⦌ : SimplexCategory) ⟶ ⦋l⦌} {k : (⦋n⦌ : SimplexCategory) ⟶ ⦋m⦌}
    {g' : (⦋n⦌ : SimplexCategory) ⟶ ⦋l⦌} (h : g ≫ θ = θ') (h' : k ≫ θ' = θ'') (hg : k ≫ g = g')
    (h'' : g' ≫ θ = θ'') :
    R.face (ω := ω) g h ≫ R.face k h' = R.face g' h'' := by
  subst hg
  have key : ∀ {x y : HoPoint (hY (op ⦋m⦌))} (e : x = y)
      (e' : (HoPoint.map (hZ' := hY (op ⦋n⦌)) (Y.map k.op)).obj x =
        (HoPoint.map (Y.map k.op)).obj y),
      (R.functor m).map (eqToHom e) ≫ R.cut k y =
        R.cut k x ≫ (R.functor n).map (eqToHom e') := by
    rintro x _ rfl _
    simp
  have e := map_sub (hY := hY) (ω := ω) h
  have e₂ : (HoPoint.map (hZ' := hY (op ⦋n⦌)) (Y.map (k ≫ g).op)).obj (sub hY ω θ) =
      (HoPoint.map (Y.map k.op)).obj
        ((HoPoint.map (hZ' := hY (op ⦋m⦌)) (Y.map g.op)).obj (sub hY ω θ)) := by
    rw [map_sub h'', e, map_sub h']
  rw [face, face, face, Category.assoc, ← Category.assoc ((R.functor m).map _),
    key e (congrArg (HoPoint.map (Y.map k.op)).obj e), Category.assoc,
    ← Functor.map_comp, eqToHom_trans,
    ← Category.assoc, R.cut_comp g k _ e₂, Category.assoc, ← Functor.map_comp, eqToHom_trans]

/-- Two ways to the same part. -/
theorem face_comp_eq {m' : ℕ} {θ₁ : (⦋m'⦌ : SimplexCategory) ⟶ ⦋N⦌}
    {g : (⦋m⦌ : SimplexCategory) ⟶ ⦋l⦌} {k : (⦋n⦌ : SimplexCategory) ⟶ ⦋m⦌}
    {g' : (⦋m'⦌ : SimplexCategory) ⟶ ⦋l⦌} {k' : (⦋n⦌ : SimplexCategory) ⟶ ⦋m'⦌}
    (h : g ≫ θ = θ') (h' : k ≫ θ' = θ'') (h₁ : g' ≫ θ = θ₁) (h₁' : k' ≫ θ₁ = θ'')
    (hg : k ≫ g = k' ≫ g') :
    R.face (ω := ω) g h ≫ R.face k h' = R.face g' h₁ ≫ R.face k' h₁' := by
  rw [R.face_comp h h' rfl (by rw [Category.assoc, h, h']),
    R.face_comp h₁ h₁' hg.symm (by rw [Category.assoc, h, h'])]

/-- Arrows commute with faces. -/
theorem cell_face {θ₁ : (⦋l⦌ : SimplexCategory) ⟶ ⦋N⦌} {θ₁' : (⦋m⦌ : SimplexCategory) ⟶ ⦋N⦌}
    {g : (⦋m⦌ : SimplexCategory) ⟶ ⦋l⦌} {u : HoArrow (Y _⦋l⦌)} {u' : HoArrow (Y _⦋m⦌)}
    (hu : u.map (Y.map g.op) = u') (hs : u.src = (sub hY ω θ).point)
    (ht : u.tgt = (sub hY ω θ₁).point) (h₁ : g ≫ θ₁ = θ₁') (h : g ≫ θ = θ')
    (hs' : u'.src = (sub hY ω θ').point) (ht' : u'.tgt = (sub hY ω θ₁').point) :
    R.cell u hs ht ≫ R.face g h₁ = R.face g h ≫ R.cell u' hs' ht' := by
  obtain ⟨f, hf⟩ := HoPoint.exists_arrow_eq (hZ := hY (op ⦋l⦌)) u hs ht
  have key : ∀ {x y x' y' : HoPoint (hY (op ⦋m⦌))} (e : x = x') (e' : y = y') (f : x ⟶ y),
      HoPoint.arrow (eqToHom e.symm ≫ f ≫ eqToHom e') = HoPoint.arrow f := by
    rintro x y _ _ rfl rfl f
    simp
  have hn := R.cut_naturality g f
  rw [← R.map_eq_cell f hf hs ht, ← R.map_eq_cell (eqToHom (map_sub h).symm ≫
    (HoPoint.map (Y.map g.op)).map f ≫ eqToHom (map_sub h₁))
    ((key (map_sub h) (map_sub h₁) _).trans
      ((HoPoint.arrow_map _ f).trans ((congrArg _ hf).trans hu))) hs' ht', face, face]
  rw [← Category.assoc, hn, Category.assoc, Category.assoc, ← Functor.map_comp,
    ← Functor.map_comp, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

end Face

end CellReading

end Supplements

end
