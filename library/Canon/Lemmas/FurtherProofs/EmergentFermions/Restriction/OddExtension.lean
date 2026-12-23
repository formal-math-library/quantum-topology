/-
Squares at all 1-morphisms respect the monoidality cells.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.PointParticles.CentralSum
import Canon.Lemmas.FurtherProofs.EmergentFermions.Restriction.OddSquares

/-!
# Extension of half-braidings past marked objects

Squares at all 1-morphisms between marked objects that extend the identifications of the components
at opposite marks are compatible with tensor products. So they extend the half-braiding past marked
objects.

## Main results

* `FurtherProofs.EmergentFermions.MarkedBraiding.Squares.Extends.squareComm_target`: the squares
  for two opposite marks of the target.
* `FurtherProofs.EmergentFermions.MarkedBraiding.Squares.Extends.exists_extension`: the extension.
-/

universe w₀ x w v u

open CategoryTheory Bicategory HigherFusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions.MarkedBraiding

variable {M : Type u} [Bicategory.{w, v} M] {MC : MonoidalBicategory M} {R : Restriction.{x} MC}
  {a : M} {B : MarkedBraiding R a} {y y' z z' : M} {s : R.Mark y} {s' s'' : R.Mark y'}
  {t : R.Mark z} {t' t'' : R.Mark z'}

section Cells

variable {q : B.Squares} {f f' : y ⟶ y'} {g g' : z ⟶ z'}

variable (q s s' t t' f g) in
/-- The monoidality cells commute with the squares at two 1-morphisms and at their tensor
product. -/
private def Squares.RespectsCells : Prop :=
  SquareComm
    (pasteNat (MC.assocNat (𝟙 a) f g) (pasteNat
      (q.square (R.tensorMark s t) (R.tensorMark s' t') (MC.tensorHom f g))
        (MC.assocNat f g (𝟙 a))))
    (pasteNat (MC.tensorNat (q.square s s' f) (idNat g))
      (pasteNat (MC.assocNat f (𝟙 a) g) (MC.tensorNat (idNat f) (q.square t t' g))))
    (B.monoidality s t).hom (B.monoidality s' t').hom

/-- The monoidality cells commute with the squares if they commute with those for other marks of the
targets, along pasted 2-morphisms. -/
private theorem Squares.RespectsCells.of_isPasted {e : B.app s' ⟶ B.app s''}
    {e' : B.app t' ⟶ B.app t''}
    {l : B.app (R.tensorMark s' t') ⟶ B.app (R.tensorMark s'' t'')} (h : B.IsPasted e e' l)
    (he : SquareComm (q.square s s' f) (q.square s s'' f) (𝟙 _) e)
    (he' : SquareComm (q.square t t' g) (q.square t t'' g) (𝟙 _) e')
    (hl : SquareComm (q.square (R.tensorMark s t) _ (MC.tensorHom f g)) (q.square _ _ _) (𝟙 _) l)
    (H : q.RespectsCells s s'' t t'' f g) : q.RespectsCells s s' t t' f g := by
  have h₁ := ((hl.whiskerRight (MC.assocNat f g (𝟙 a))).whiskerLeft (MC.assocNat (𝟙 a) f g)).comp H
  have h₂ := ((MC.tensorNat_squareComm he (SquareComm.refl (idNat g))).whiskerRight
    (pasteNat (MC.assocNat f (𝟙 a) g) (MC.tensorNat (idNat f) (q.square t t' g)))).comp
      (((MC.tensorNat_squareComm (SquareComm.refl (idNat f)) he').whiskerLeft
        (MC.assocNat f (𝟙 a) g)).whiskerLeft (MC.tensorNat (q.square s s'' f) (idNat g)))
  have h₃ {x y z w : M} (p : x ⟶ y) (q : z ⟶ w) :
      MC.tensor.map₂ (𝟙 p ×ₘ 𝟙 q) = 𝟙 (MC.tensorHom p q) := MC.tensor.map₂_id (p ×ₘ q)
  rw [h₃, h₃, id_whiskerRight, whiskerLeft_id, whiskerLeft_id, Category.comp_id] at h₂
  rw [id_whiskerRight, whiskerLeft_id, Category.id_comp] at h₁
  unfold RespectsCells SquareComm at *
  rw [← h₁]
  refine Eq.trans ?_ (congrArg (fun r => _ ◁ r ≫ _) h).symm
  rw [whiskerLeft_comp, Category.assoc]
  refine (congrArg (_ ◁ _ ≫ ·) (h₂.trans ?_)).symm
  rw [id_whiskerRight, Category.comp_id]

/-- The first side of the monoidality law is natural in the two 1-morphisms. -/
private theorem legsComm_source (η : f ⟶ f') (θ : g ⟶ g') :
    LegsComm
      (pasteNat (MC.assocNat (𝟙 a) f g) (pasteNat
        (q.square (R.tensorMark s t) (R.tensorMark s' t') (MC.tensorHom f g))
          (MC.assocNat f g (𝟙 a))))
      (pasteNat (MC.assocNat (𝟙 a) f' g') (pasteNat
        (q.square (R.tensorMark s t) (R.tensorMark s' t') (MC.tensorHom f' g'))
          (MC.assocNat f' g' (𝟙 a))))
      (MC.tensor.map₂ (MC.tensor.map₂ (𝟙 (𝟙 a) ×ₘ η) ×ₘ θ))
      (MC.tensor.map₂ (η ×ₘ MC.tensor.map₂ (θ ×ₘ 𝟙 (𝟙 a)))) :=
  (MC.assocNat_legsComm (𝟙 (𝟙 a)) η θ).pasteNat (LegsComm.pasteNat
    (q.naturality (R.tensorMark s t) (R.tensorMark s' t') (MC.tensor.map₂ (η ×ₘ θ)))
    (MC.assocNat_legsComm η θ (𝟙 (𝟙 a))))

/-- The second side of the monoidality law is natural in the two 1-morphisms. -/
private theorem legsComm_target (η : f ⟶ f') (θ : g ⟶ g') :
    LegsComm
      (pasteNat (MC.tensorNat (q.square s s' f) (idNat g))
        (pasteNat (MC.assocNat f (𝟙 a) g) (MC.tensorNat (idNat f) (q.square t t' g))))
      (pasteNat (MC.tensorNat (q.square s s' f') (idNat g'))
        (pasteNat (MC.assocNat f' (𝟙 a) g') (MC.tensorNat (idNat f') (q.square t t' g'))))
      (MC.tensor.map₂ (MC.tensor.map₂ (𝟙 (𝟙 a) ×ₘ η) ×ₘ θ))
      (MC.tensor.map₂ (η ×ₘ MC.tensor.map₂ (θ ×ₘ 𝟙 (𝟙 a)))) :=
  LegsComm.pasteNat (MC.tensorNat_legs (q.naturality s s' η) (LegsComm.idNat θ))
    ((MC.assocNat_legsComm η (𝟙 (𝟙 a)) θ).pasteNat
      (MC.tensorNat_legs (LegsComm.idNat η) (q.naturality t t' θ)))

end Cells

variable [∀ a b : M, Preadditive (a ⟶ b)] {P : R.Parity} {ν : B.OddFamily P} {q : B.Squares}

/-- The squares at a 1-morphism, for two opposite marks of its target. -/
theorem Squares.Extends.squareComm_target (hq : q.Extends ν) (h : P.Opposite s' s'')
    (f : y ⟶ y') : SquareComm (q.square s s' f) (q.square s s'' f) (𝟙 (B.app s)) (ν.iso h).hom := by
  have h₁ := ν.naturality h h (R.id_mem s')
  rw [← q.square_eq, ← q.square_eq] at h₁
  have h₂ := h₁.comp (hq (P.symm h))
  rw [ν.iso_comp_symm, Category.comp_id] at h₂
  exact SquareComm.of_legsComm_iso ((tensorLeftBy MC.toTensorAssociator a).map₂Iso (ρ_ f))
    ((tensorRightBy MC.toTensorAssociator a).map₂Iso (ρ_ f)) (q.naturality s s' (ρ_ f).hom)
    (q.naturality s s'' (ρ_ f).hom) (SquareComm.of_legsComm_iso (leftComp a f _).symm
      (rightComp f _ a).symm (q.comp s s' s' f _) (q.comp s s' s'' f _)
      ((SquareComm.refl (q.square s s' f)).sqVPaste h₂))

variable {k : Type w₀} [Field k] [∀ a b : M, Linear k (a ⟶ b)] (hC : MC.IsLinear k)
include hC

/-- The tensor product of two identities that are sums is a sum. -/
private theorem sum_tensor {I J : Type*} [Fintype I] [Fintype J] {b b' c c' : M} {f : b ⟶ b'}
    {g : c ⟶ c'} {f' : I → (b ⟶ b')} {g' : J → (c ⟶ c')} {p : ∀ i, f ⟶ f' i} {r : ∀ i, f' i ⟶ f}
    {p' : ∀ j, g ⟶ g' j} {r' : ∀ j, g' j ⟶ g} (h : ∑ i, p i ≫ r i = 𝟙 f)
    (h' : ∑ j, p' j ≫ r' j = 𝟙 g) :
    ∑ i : I × J, MC.tensor.map₂ (p i.1 ×ₘ p' i.2) ≫ MC.tensor.map₂ (r i.1 ×ₘ r' i.2) =
      𝟙 (MC.tensorHom f g) := by
  have e (η : f ⟶ f) : MC.tensorHom₂ η (∑ j, p' j ≫ r' j) =
      ∑ j, MC.tensorHom₂ η (p' j ≫ r' j) :=
    map_sum (AddMonoidHom.mk' (fun t : g ⟶ g => MC.tensorHom₂ η t)
      fun x y => by simpa using hC.map₂_add_smul_right η x y 1) _ _
  refine Eq.trans ?_ (MC.tensor.map₂_id (f ×ₘ g))
  have h₁ := tensorHom₂_sum hC Finset.univ (fun i => p i ≫ r i) (∑ j, p' j ≫ r' j)
  rw [h, h'] at h₁
  rw [Fintype.sum_prod_type]
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h₁.symm
  rw [← h', e]
  exact Finset.sum_congr rfl fun j _ => (MC.tensor.map₂_comp _ _).symm

/-- **Squares that extend identified components at opposite marks are an extension.** -/
theorem Squares.Extends.exists_extension (hq : q.Extends ν) :
    ∃ q' : B.Extension, q'.toSquares = q := by
  refine ⟨⟨q, fun {y y' z z'} s s' t t' f g => ?_⟩, rfl⟩
  obtain ⟨s'', hs⟩ := P.exists_opposite s'
  obtain ⟨t'', ht⟩ := P.exists_opposite t'
  obtain ⟨n, d, ⟨p⟩⟩ := P.generates s hs f
  obtain ⟨m, e, ⟨p'⟩⟩ := P.generates t ht g
  have := hC.toLocallyLinear
  refine squareComm_of_cover (k := k) Finset.univ
    (sum_tensor hC (sum_tensor hC (I := Unit) (p := fun _ => 𝟙 (𝟙 a)) (r := fun _ => 𝟙 _)
      (by simp) p.sum_s_r) p'.sum_s_r) (fun i => legsComm_source (p.r i.1.2) (p'.r i.2))
    (fun i => legsComm_target (p.r i.1.2) (p'.r i.2)) fun i => ?_
  have h₁ {s' : R.Mark y'} {t' : R.Mark z'} {f : y ⟶ y'} {g : z ⟶ z'} (hf : R.Mem s s' f)
      (hg : R.Mem t t' g) : q.RespectsCells s s' t t' f g := by
    unfold Squares.RespectsCells
    rw [q.square_eq hf, q.square_eq hg, q.square_eq (R.tensor_mem hf hg)]
    exact B.monoidality_naturality hf hg
  have h₂ {t' : R.Mark z'} {f : y ⟶ y'} {g : z ⟶ z'} (H : q.RespectsCells s s'' t t' f g) :
      q.RespectsCells s s' t t' f g :=
    .of_isPasted (ν.monoidality_left hs t') (hq.squareComm_target hs f) (SquareComm.refl _)
      (hq.squareComm_target (P.tensor_left hs t') _) H
  have h₃ {s' : R.Mark y'} {f : y ⟶ y'} {g : z ⟶ z'} (H : q.RespectsCells s s' t t'' f g) :
      q.RespectsCells s s' t t' f g :=
    .of_isPasted (ν.monoidality_right s' ht) (SquareComm.refl _) (hq.squareComm_target ht g)
      (hq.squareComm_target (P.tensor_right s' ht) _) H
  generalize d i.1.2 = f, e i.2 = g
  obtain (⟨f, hf⟩ | ⟨f, hf⟩) := f <;> obtain (⟨g, hg⟩ | ⟨g, hg⟩) := g
  · exact h₁ hf hg
  · exact h₃ (h₁ hf hg)
  · exact h₂ (h₁ hf hg)
  · exact h₂ (h₃ (h₁ hf hg))

end FurtherProofs.EmergentFermions.MarkedBraiding

end
