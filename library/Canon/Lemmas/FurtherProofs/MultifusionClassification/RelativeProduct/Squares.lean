/-
Commutative squares of equivariant 2-functors.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.RelativeProduct.Ends

/-!
# Squares of equivariant 2-functors

Two composites of equivariant 2-functors which agree, together with their isomorphisms, give the
same 2-functor of relative tensor products.
-/

universe w u v v₁ v₂ v'

open CategoryTheory Bicategory HigherFusion TensorCat

namespace FurtherProofs.RelativeProduct

open Cells LinearTwoCat
open GrayCategories (cell_eq_iff)
open CoherentSections (left_arr right_arr)

variable {k : Type w} [Field k] {ι ι₁ ι₂ ι' : Type} {E : Type v} [Category.{u} E] [Preadditive E]
  [Linear k E] [MonoidalCategory E] [BraidedCategory E] {E₁ : Type v₁} [Category.{u} E₁]
  [Preadditive E₁] [Linear k E₁] [MonoidalCategory E₁] [BraidedCategory E₁] {E₂ : Type v₂}
  [Category.{u} E₂] [Preadditive E₂] [Linear k E₂] [MonoidalCategory E₂] [BraidedCategory E₂]
  {E' : Type v'} [Category.{u} E'] [Preadditive E'] [Linear k E'] [MonoidalCategory E']
  [BraidedCategory E'] {t : E ⥤ E₁} [t.LaxMonoidal] {t' : E₁ ⥤ E'} [t'.LaxMonoidal] {s : E ⥤ E₂}
  [s.LaxMonoidal] {s' : E₂ ⥤ E'} [s'.LaxMonoidal] {X D : CentralCat.{w, u} k ι E}
  {Y C : CentralCat.{w, u} k ι₁ E₁} {W B : CentralCat.{w, u} k ι₂ E₂}
  {Z A : CentralCat.{w, u} k ι' E'} {i j : ι} {i₁ j₁ : ι₁} {i₂ j₂ : ι₂} {i' j' : ι'}

private theorem inverse_mul {M : Type*} [Monoid M] {a b c d e a' b' c' d' : M}
    (h : a * b * e = c * d) (ha : a' * a = 1) (hb : b' * b = 1) (hc : c * c' = 1)
    (hd : d * d' = 1) : b' * a' = e * d' * c' := by
  calc b' * a' = b' * a' * (c * d) * d' * c' := by
        simp only [mul_assoc]
        rw [← mul_assoc d, hd, one_mul, hc, mul_one]
    _ = _ := by
        rw [← h]
        simp only [mul_assoc]
        rw [← mul_assoc a', ha, one_mul, ← mul_assoc b', hb, one_mul]

namespace EquivariantFun

/-- A square of equivariant functors commutes up to isomorphisms of coefficients. -/
structure Commutes (F : EquivariantFun t X Y i j i₁ j₁) (F' : EquivariantFun t' Y Z i₁ j₁ i' j')
    (K : EquivariantFun s X W i j i₂ j₂) (K' : EquivariantFun s' W Z i₂ j₂ i' j')
    (τ : ∀ e, t'.obj (t.obj e) ≅ s'.obj (s.obj e)) : Prop where
  /-- The square of 2-functors commutes. -/
  fn {x y : X.toGrayCat.hom i j} {f g : x ⟶ y} (α : f ⟶ g) :
    GrayCategories.cell ((F'.fn.map _ _).map ((F.fn.map _ _).map α)) =
      GrayCategories.cell ((K'.fn.map _ _).map ((K.fn.map _ _).map α))
  /-- It commutes with the actions. -/
  iso (x : X.toGrayCat.hom i j) (e : E) :
    mapFun F'.fn (cell (F.iso x e).hom) * cell (F'.iso (F.obj x) (t.obj e)).hom *
        actMap Z (F'.obj (F.obj x)) (τ e).hom =
      mapFun K'.fn (cell (K.iso x e).hom) * cell (K'.iso (K.obj x) (s.obj e)).hom

namespace Commutes

variable {F : EquivariantFun t X Y i j i₁ j₁} {F' : EquivariantFun t' Y Z i₁ j₁ i' j'}
  {K : EquivariantFun s X W i j i₂ j₂} {K' : EquivariantFun s' W Z i₂ j₂ i' j'}
  {τ : ∀ e, t'.obj (t.obj e) ≅ s'.obj (s.obj e)} (h : F.Commutes F' K K' τ)

include h

theorem arr {x y : X.toGrayCat.hom i j} (f : x ⟶ y) :
    GrayCategories.arr ((F'.fn.map _ _).obj ((F.fn.map _ _).obj f)) =
      GrayCategories.arr ((K'.fn.map _ _).obj ((K.fn.map _ _).obj f)) := by
  have h' := h.fn (𝟙 f)
  simpa only [CategoryTheory.Functor.map_id] using h'

theorem mapFun (a : Cells (X.toGrayCat.hom i j)) :
    Cells.mapFun F'.fn (Cells.mapFun F.fn a) = Cells.mapFun K'.fn (Cells.mapFun K.fn a) := by
  have e : (Cells.mapFun F'.fn).comp (Cells.mapFun F.fn) =
      (Cells.mapFun K'.fn).comp (Cells.mapFun K.fn) := hom_ext fun α => cell_of_cell (h.fn α)
  exact DFunLike.congr_fun e a

theorem inv (x : X.toGrayCat.hom i j) (e : E) :
    cell (F'.iso (F.obj x) (t.obj e)).inv * Cells.mapFun F'.fn (cell (F.iso x e).inv) =
      actMap Z (F'.obj (F.obj x)) (τ e).hom * cell (K'.iso (K.obj x) (s.obj e)).inv *
        Cells.mapFun K'.fn (cell (K.iso x e).inv) :=
  inverse_mul (h.iso x e) (by rw [← map_mul, cell_inv_hom, map_one]) (cell_inv_hom _)
    (by rw [← map_mul, cell_hom_inv, map_one]) (cell_hom_inv _)

end Commutes

end EquivariantFun

variable {F : EquivariantFun t X Y i j i₁ j₁} {F' : EquivariantFun t' Y Z i₁ j₁ i' j'}
  {K : EquivariantFun s X W i j i₂ j₂} {K' : EquivariantFun s' W Z i₂ j₂ i' j'}
  {G : EquivariantFun t D C i j i₁ j₁} {G' : EquivariantFun t' C A i₁ j₁ i' j'}
  {L : EquivariantFun s D B i j i₂ j₂} {L' : EquivariantFun s' B A i₂ j₂ i' j'}
  {τ : ∀ e, t'.obj (t.obj e) ≅ s'.obj (s.obj e)} (h : F.Commutes F' K K' τ)
  (h' : G.Commutes G' L L' τ) {P Q : Pair X D i j} {p q : PairHom P Q}

include h h'

theorem PureTensor.moves_map_map (a : PureTensor p q) :
    ((a.map F G).map F' G').Moves ((a.map K L).map K' L') := by
  refine ⟨(τ a.coeff).hom, ?_, ?_⟩
  · have e : mapFun F'.fn (left ((F.fn.map _ _).obj q.fst) (cell (F.iso Q.fst a.coeff).hom)) = _ :=
      mapFun_left _ _ _
    have e' : mapFun K'.fn (left ((K.fn.map _ _).obj q.fst) (cell (K.iso Q.fst a.coeff).hom)) = _ :=
      mapFun_left _ _ _
    rw [cell_map_fst, cell_map_fst, cell_map_fst, cell_map_fst, map_mul, map_mul, h.mapFun, e, e',
      ← left_arr (h.arr q.fst)]
    simp only [mul_assoc]
    refine congrArg (_ * ·) ?_
    have h₁ := congrArg (left ((F'.fn.map _ _).obj ((F.fn.map _ _).obj q.fst)))
      (h.iso Q.fst a.coeff)
    rw [map_mul, map_mul, map_mul, mul_assoc] at h₁
    exact h₁
  · have e : mapFun G'.fn (right ((G.fn.map _ _).obj p.snd) (cell (G.iso P.snd a.coeff).inv)) = _ :=
      mapFun_right _ _ _
    have e' : mapFun L'.fn (right ((L.fn.map _ _).obj p.snd)
        (cell (L.iso P.snd a.coeff).inv)) = _ := mapFun_right _ _ _
    rw [cell_map_snd, cell_map_snd, cell_map_snd, cell_map_snd, map_mul, map_mul, h'.mapFun, e, e',
      ← right_arr (h'.arr p.snd)]
    simp only [← mul_assoc]
    refine congrArg (· * _) ?_
    have h₁ := congrArg (right ((G'.fn.map _ _).obj ((G.fn.map _ _).obj p.snd)))
      (h'.inv P.snd a.coeff)
    rw [map_mul, map_mul, map_mul] at h₁
    exact h₁.symm

variable [IsAlgClosed k] [IsMultifusion k E] [IsMultifusion k E₁] [IsMultifusion k E₂]
  [IsMultifusion k E']

theorem cell_map_map {P Q : Pair X D i j} {p q : PairHom P Q} (α : p ⟶ q) :
    GrayCategories.cell (B := (homCore Z A i' j').toTwoCat)
        ((mapFunctor F' G' _ _).map ((mapFunctor F G P Q).map α)) =
      GrayCategories.cell (B := (homCore Z A i' j').toTwoCat)
        ((mapFunctor K' L' _ _).map ((mapFunctor K L P Q).map α)) := by
  refine (congrArg (GrayCategories.cell (B := (homCore Z A i' j').toTwoCat))
    (TwoHom.map_toHom F' G' _)).trans (Eq.trans ?_
      (congrArg (GrayCategories.cell (B := (homCore Z A i' j').toTwoCat))
        (TwoHom.map_toHom K' L' _)).symm)
  exact (PureTensor.moves_map_map h h' (PureTensor.ofHom α)).cell_eq (h.arr _) (h'.arr _)
    (h.arr _) (h'.arr _)

end FurtherProofs.RelativeProduct
