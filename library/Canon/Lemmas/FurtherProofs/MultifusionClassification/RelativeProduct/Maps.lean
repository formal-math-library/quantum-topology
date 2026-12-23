/-
Equivariant 2-functors act on pure tensors.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.RelativeProduct.Equivariant

/-!
# Images of pure tensors

Two equivariant 2-functors take the pure tensors of one relative tensor product to those of another,
compatibly with composition, whiskering and moves of morphisms of `E`.
-/

universe w u v v'

open CategoryTheory Bicategory HigherFusion TensorCat

namespace FurtherProofs.RelativeProduct

open Cells LinearTwoCat

variable {k : Type w} [Field k] {ι ι' : Type} {E : Type v} [Category.{u} E] [Preadditive E]
  [Linear k E] [MonoidalCategory E] [BraidedCategory E] {E' : Type v'} [Category.{u} E']
  [Preadditive E'] [Linear k E'] [MonoidalCategory E'] [BraidedCategory E'] {t : E ⥤ E'}
  [t.LaxMonoidal] {X D : CentralCat.{w, u} k ι E} {Y D' : CentralCat.{w, u} k ι' E'} {i j : ι}
  {i' j' : ι'} (F : EquivariantFun t X Y i j i' j') (G : EquivariantFun t D D' i j i' j')
  {O P Q R : Pair X D i j}

namespace EquivariantFun

variable {x y : X.toGrayCat.hom i j} {f g : x ⟶ y} {e : E}

/-- The value of the first factor of a pure tensor. -/
def mapFst (a : f ⟶ g ≫ act X y e) :
    (F.fn.map x y).obj f ⟶ (F.fn.map x y).obj g ≫ act Y (F.obj y) (t.obj e) :=
  (F.fn.map x y).map a ≫ eqToHom (F.fn.map_comp _ _) ≫ _ ◁ (F.iso y e).hom

/-- The value of the second factor of a pure tensor. -/
def mapSnd (b : act X x e ≫ f ⟶ g) :
    act Y (F.obj x) (t.obj e) ≫ (F.fn.map x y).obj f ⟶ (F.fn.map x y).obj g :=
  (F.iso x e).inv ▷ _ ≫ eqToHom (F.fn.map_comp _ _).symm ≫ (F.fn.map x y).map b

theorem cell_mapFst (a : f ⟶ g ≫ act X y e) : cell (F.mapFst a) =
    mapFun F.fn (cell a) * left ((F.fn.map _ _).obj g) (cell (F.iso y e).hom) := by
  rw [mapFst, cell_comp, cell_comp, cell_eqToHom, one_mul, left_cell, mapFun_cell]

theorem cell_mapSnd (b : act X x e ≫ f ⟶ g) : cell (F.mapSnd b) =
    right ((F.fn.map _ _).obj f) (cell (F.iso x e).inv) * mapFun F.fn (cell b) := by
  rw [mapSnd, cell_comp, cell_comp, cell_eqToHom, one_mul, right_cell, mapFun_cell]

theorem mapFst_add (a a' : f ⟶ g ≫ act X y e) : F.mapFst (a + a') = F.mapFst a + F.mapFst a' := by
  have := (F.fn.linear x y).1
  rw [mapFst, CategoryTheory.Functor.map_add, Preadditive.add_comp, mapFst, mapFst]

theorem mapFst_smul (c : k) (a : f ⟶ g ≫ act X y e) : F.mapFst (c • a) = c • F.mapFst a := by
  have := (F.fn.linear x y).1
  have := (F.fn.linear x y).2
  rw [mapFst, CategoryTheory.Functor.map_smul, Linear.smul_comp, mapFst]

end EquivariantFun

/-- The value of a pair of objects. -/
abbrev Pair.map (P : Pair X D i j) : Pair Y D' i' j' := ⟨F.obj P.fst, G.obj P.snd⟩

/-- The value of a pair of 1-morphisms. -/
abbrev PairHom.map (p : PairHom P Q) : PairHom (P.map F G) (Q.map F G) :=
  ⟨(F.fn.map _ _).obj p.fst, (G.fn.map _ _).obj p.snd⟩

namespace PureTensor

variable {p q r : PairHom P Q}

/-- The value of a pure tensor. -/
def map (a : PureTensor p q) : PureTensor (p.map F G) (q.map F G) :=
  ⟨t.obj a.coeff, F.mapFst a.fst, G.mapSnd a.snd⟩

theorem cell_map_fst (a : PureTensor p q) : cell (a.map F G).fst =
    mapFun F.fn (cell a.fst) *
      left ((F.fn.map _ _).obj q.fst) (cell (F.iso Q.fst a.coeff).hom) := F.cell_mapFst a.fst

theorem cell_map_snd (a : PureTensor p q) : cell (a.map F G).snd =
    right ((G.fn.map _ _).obj p.snd) (cell (G.iso P.snd a.coeff).inv) *
      mapFun G.fn (cell a.snd) := G.cell_mapSnd a.snd

/-- Values of pure tensors respect moving a morphism of coefficients. -/
theorem Moves.map {a a' : PureTensor p q} (h : a.Moves a') :
    (a.map F G).Moves (a'.map F G) := by
  obtain ⟨s, h₁, h₂⟩ := h
  have e₁ : mapFun F.fn (left q.fst (actMap X Q.fst s)) = _ := mapFun_left _ _ _
  have e₂ : mapFun G.fn (right p.snd (actMap D P.snd s)) = _ := mapFun_right _ _ _
  refine ⟨t.map s, ?_, ?_⟩
  · rw [cell_map_fst, cell_map_fst, ← h₁, map_mul, e₁, mul_assoc, mul_assoc]
    refine congrArg (_ * ·) ?_
    refine (map_mul _ _ _).symm.trans ((congrArg _ (F.natural Q.fst s).symm).trans
      (map_mul _ _ _))
  · rw [cell_map_snd, cell_map_snd, ← h₂, map_mul, e₂, ← mul_assoc, ← mul_assoc]
    refine congrArg (· * _) ?_
    refine (map_mul _ _ _).symm.trans ((congrArg _ (G.inv_natural P.snd s).symm).trans
      (map_mul _ _ _))

/-- The value of the pure tensor of a pair. -/
theorem moves_map_ofPair (a : p.fst ⟶ q.fst) (b : p.snd ⟶ q.snd) :
    (ofPair (p := p.map F G) (q := q.map F G) ((F.fn.map _ _).map a)
      ((G.fn.map _ _).map b)).Moves ((ofPair a b).map F G) := by
  refine ⟨Functor.LaxMonoidal.ε t, ?_, ?_⟩
  · have e : mapFun F.fn (left q.fst (cell (actUnit X Q.fst).hom)) = _ :=
      mapFun_left _ _ _
    rw [cell_ofPair_fst, cell_map_fst, cell_ofPair_fst, map_mul, e, mul_assoc, mul_assoc]
    refine congrArg (_ * ·) ?_
    exact (map_mul _ _ _).symm.trans ((congrArg _ (F.unit Q.fst).symm).trans (map_mul _ _ _))
  · have e : mapFun G.fn (right p.snd (cell (actUnit D P.snd).inv)) = _ :=
      mapFun_right _ _ _
    rw [cell_ofPair_snd, cell_map_snd, cell_ofPair_snd, map_mul, e, ← mul_assoc, ← mul_assoc]
    refine congrArg (· * _) ?_
    have h := congrArg (right ((G.fn.map _ _).obj p.snd)) (G.inv_unit P.snd)
    rwa [map_mul, map_mul] at h

private theorem word_fst {M : Type*} [Monoid M] (L R : M →* M) {a b b' c d u v w x y z : M}
    (h₁ : u * v = R b' * L w) (h₂ : b' = b * L x) (h₃ : R (L x) = L (R x))
    (h₄ : y * z = R x * w * c * d) : a * u * v * L c * L d = a * R b * L y * L z := by
  calc a * u * v * L c * L d = a * (u * v) * L c * L d := by rw [mul_assoc a]
    _ = a * R b * L (R x * w * c * d) := by
      rw [h₁, h₂]
      simp only [map_mul, h₃, mul_assoc]
    _ = _ := by rw [← h₄, map_mul, mul_assoc (a * R b)]

private theorem word_snd {M : Type*} [Monoid M] (L R : M →* M) {a b c d s u v w x y z : M}
    (h₁ : L v * u = R w * a) (h₂ : b = R x * v) (h₃ : L (R x) = R (L x))
    (h₄ : d * z * y = c * L x * w) : R d * (R z * (R y * a * s)) = R c * L b * (u * s) := by
  calc R d * (R z * (R y * a * s)) = R (d * z * y) * a * s := by simp only [map_mul, mul_assoc]
    _ = R c * L (R x) * (R w * a) * s := by
      rw [h₄, h₃]
      simp only [map_mul, mul_assoc]
    _ = _ := by
      rw [← h₁, h₂, map_mul]
      simp only [mul_assoc]

/-- The value of a composite. -/
theorem moves_map_comp (a : PureTensor p q) (b : PureTensor q r) :
    ((a.map F G).comp (b.map F G)).Moves ((a.comp b).map F G) := by
  refine ⟨Functor.LaxMonoidal.μ t b.coeff a.coeff, ?_, ?_⟩
  · have e₁ : mapFun F.fn (right (act X Q.fst a.coeff) (cell b.fst)) = _ :=
      mapFun_right _ _ _
    have e₂ : mapFun F.fn
      (left r.fst (cell (actTensor X Q.fst b.coeff a.coeff).hom)) = _ := mapFun_left _ _ _
    rw [cell_comp_fst, cell_map_fst, cell_map_fst F G (a.comp b), cell_comp_fst, map_mul, map_mul,
      e₁, e₂]
    exact word_fst _ _ ((exchange (b.map F G).fst (F.iso Q.fst a.coeff).hom).trans
      (congrArg (_ * ·) (left_comp_apply _ _ _))) (cell_map_fst F G b)
      (left_right_apply _ _ _).symm (F.tensor Q.fst b.coeff a.coeff)
  · have e₁ : mapFun G.fn (right p.snd (cell (actTensor D P.snd b.coeff a.coeff).inv)) =
      _ := mapFun_right _ _ _
    have e₂ : mapFun G.fn (left (act D P.snd b.coeff) (cell a.snd)) = _ :=
      mapFun_left _ _ _
    have e₃ := (exchange (G.iso P.snd b.coeff).inv
      ((G.fn.map _ _).map a.snd)).trans (congrArg (· * _)
        ((congrArg (fun f => right f _) (G.fn.map_comp _ _)).trans
          (right_comp_apply _ _ _)))
    rw [cell_comp_snd, cell_map_snd, cell_map_snd F G b, cell_comp_snd, map_mul, map_mul, e₁, e₂]
    exact word_snd _ _ e₃ (cell_map_snd F G a) (left_right_apply _ _ _)
      (G.inv_tensor P.snd b.coeff a.coeff)

/-- Pure tensors with the same coefficient and the same elements. -/
theorem moves_of_cell {X D : CentralCat.{w, u} k ι E} {P Q P' Q' : Pair X D i j} {p q : PairHom P Q}
    {p' q' : PairHom P' Q'} {a : PureTensor p q} {a' : PureTensor p' q'} (h : a.coeff = a'.coeff)
    (h₁ : cell a.fst = cell a'.fst) (h₂ : cell a.snd = cell a'.snd) : a.Moves a' := by
  have e {Z : CentralCat.{w, u} k ι E} (z : Z.toGrayCat.hom i j) : actMap Z z (eqToHom h) = 1 := by
    rw [actMap, eqToHom_map, cell_eqToHom]
  exact ⟨eqToHom h, by rw [e, map_one, mul_one, h₁], by rw [e, map_one, one_mul, h₂]⟩

/-- The value of a whiskering on the left. -/
theorem moves_map_whiskerLeft (o : PairHom O P) (a : PureTensor p q) :
    (whiskerLeft (o.map F G) (a.map F G)).Moves ((whiskerLeft o a).map F G) := by
  refine moves_of_cell rfl ?_ ?_
  · have e₁ : mapFun F.fn (left o.fst (cell a.fst)) = _ := mapFun_left _ _ _
    rw [cell_whiskerLeft_fst, cell_map_fst, cell_map_fst, cell_whiskerLeft_fst, e₁, map_mul]
    exact congrArg (_ * ·) ((left_comp_apply _ _ _).symm.trans
      (congrArg (fun f => left f _) (F.fn.map_comp _ _).symm))
  · have e₁ : mapFun G.fn (right p.snd (cell (pass D a.coeff o.snd).hom)) = _ :=
      mapFun_right _ _ _
    have e₂ : mapFun G.fn (left o.snd (cell a.snd)) = _ := mapFun_left _ _ _
    have e₃ := congrArg (right ((G.fn.map _ _).obj p.snd))
      (G.inv_pass a.coeff o.snd)
    have e₄ : right ((G.fn.map _ _).obj (o.comp p).snd) (cell (G.iso O.snd a.coeff).inv) =
        right ((G.fn.map _ _).obj p.snd) (right ((G.fn.map _ _).obj o.snd)
          (cell (G.iso O.snd a.coeff).inv)) :=
      (congrArg (fun f => right f _) (G.fn.map_comp _ _)).trans (right_comp_apply _ _ _)
    rw [map_mul, map_mul] at e₃
    rw [cell_whiskerLeft_snd, cell_map_snd, cell_map_snd, cell_whiskerLeft_snd, map_mul, map_mul,
      e₁, e₂, ← mul_assoc, ← mul_assoc, left_right_apply]
    refine congrArg (· * _) (e₃.symm.trans (congrArg (· * _) e₄.symm))

/-- The value of a whiskering on the right. -/
theorem moves_map_whiskerRight (a : PureTensor p q) (o : PairHom Q R) :
    (whiskerRight (a.map F G) (o.map F G)).Moves ((whiskerRight a o).map F G) := by
  refine moves_of_cell rfl ?_ ?_
  · have e₁ : mapFun F.fn (left q.fst (cell (pass X a.coeff o.fst).hom)) = _ :=
      mapFun_left _ _ _
    have e₂ : mapFun F.fn (right o.fst (cell a.fst)) = _ := mapFun_right _ _ _
    have e₃ := congrArg (left ((F.fn.map _ _).obj q.fst)) (F.passage a.coeff o.fst)
    have e₄ : left ((F.fn.map _ _).obj (q.comp o).fst) (cell (F.iso R.fst a.coeff).hom) =
        left ((F.fn.map _ _).obj q.fst) (left ((F.fn.map _ _).obj o.fst)
          (cell (F.iso R.fst a.coeff).hom)) :=
      (congrArg (fun f => left f _) (F.fn.map_comp _ _)).trans (left_comp_apply _ _ _)
    rw [map_mul, map_mul] at e₃
    rw [cell_whiskerRight_fst, cell_map_fst, cell_map_fst, cell_whiskerRight_fst, map_mul, map_mul,
      e₁, e₂, mul_assoc, mul_assoc, ← left_right_apply]
    exact congrArg (_ * ·) (e₃.symm.trans (congrArg (_ * ·) e₄.symm))
  · have e₁ : mapFun G.fn (right o.snd (cell a.snd)) = _ := mapFun_right _ _ _
    rw [cell_whiskerRight_snd, cell_map_snd, cell_map_snd, cell_whiskerRight_snd, e₁, map_mul]
    exact congrArg (· * _) ((right_comp_apply _ _ _).symm.trans
      (congrArg (fun f => right f _) (G.fn.map_comp _ _).symm))

end PureTensor

end FurtherProofs.RelativeProduct
