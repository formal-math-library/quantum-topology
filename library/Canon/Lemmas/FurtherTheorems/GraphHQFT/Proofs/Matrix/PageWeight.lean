/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Matrix.CouponWeight

/-!
# The weight of two labelled pages of a coupon

The page of a coupon, the rectangle less the holes of its slots, has four triangles for every slot.
Labels and states on the two copies of the page, below and above the coupon, give its weight, with a
slit for the colour of every strand.

## Main definitions

* `FurtherTheorems.GraphHQFT.SlitMap`: slits for colours.
* `FurtherTheorems.GraphHQFT.slitHom`: a morphism between rows of colours as one between slits.
* `FurtherTheorems.GraphHQFT.pageCells`: the cells of a labelled page.
* `FurtherTheorems.GraphHQFT.pageWeight`: the weight.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat DefectTQFT
open DefectTQFT.TetraSystem
open FieldTheoryResults.SurgeryHQFT FieldTheoryResults.CouponRows FieldTheoryResults.CutExterior FurtherProofs.HQFTComparison
open HQFT HQFT.StateSum TensorCat.Grading TensorCat.Grading.GCentre DefectTQFT.SurgeryHQFT
open CenterInduction CategoryTheory.Semisimple DefectTQFT.SurgeryHQFT.OpenBook.Stages

universe w w' v u

noncomputable section

namespace FurtherTheorems.GraphHQFT

section Page

variable {r : ℕ} (hr : 0 < r)

/-- The middle of the side between the corners `l` and `l'` of the triangle `m` of a slot. -/
def pageSide (j : Fin r) (m : Fin 4) (l l' : Fin 3) : couponPage r :=
  stdFace hr (cellTriangle j m) (edgeMiddle l l')

/-- The middle of the triangle `m` of a slot. -/
def pageMiddle (j : Fin r) (m : Fin 4) : couponPage r :=
  stdFace hr (cellTriangle j m) stdSimplex.barycenter

/-- The cells of a page with labels and states. -/
def pageCells {J I₀ : Type*} (χ : couponPage r → J) (s : couponPage r → I₀) : List (Cell J I₀) :=
  List.ofFn fun j => ⟨χ (pageSide hr j 0 1 2), χ (pageSide hr j 0 0 1), χ (pageSide hr j 3 1 2),
    χ (pageSide hr j 3 0 1), χ (pageSide hr j 3 0 2), fun m => s (pageMiddle hr j m)⟩

theorem pageCells_congr {J I₀ : Type*} {χ χ' : couponPage r → J} {s s' : couponPage r → I₀}
    (h : ∀ j m l l', l < l' → χ (pageSide hr j m l l') = χ' (pageSide hr j m l l'))
    (h' : ∀ j m, s (pageMiddle hr j m) = s' (pageMiddle hr j m)) :
    pageCells hr χ s = pageCells hr χ' s' := by
  simp (disch := decide) only [pageCells, h, h']

end Page

attribute [local instance] PivotalCategoryB.leftDualPairing summandPairing

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RightRigidCategory C] [PivotalCategoryB C] [IsAdditiveSpherical k C] {γ : Grading G C}
  (R : Reps k γ) [∀ (g : G) (V : C), HasBiproduct (summand (R.S g) (duals (R.S g)) V)]

/-- A slit for a colour: two labels and maps between the colour and that of their slit. -/
structure SlitMap (A : γ.GCentre) where
  /-- The upper label. -/
  hi : R.Label
  /-- The lower label. -/
  lo : R.Label
  /-- The map to the colour of the slit. -/
  p : A ⟶ induced (R.isRepresentative 1) (R.obj lo ⊗ ((R.obj hi)ᘁ : C))
  /-- The map from the colour of the slit. -/
  q : induced (R.isRepresentative 1) (R.obj lo ⊗ ((R.obj hi)ᘁ : C)) ⟶ A

variable {R}

/-- The slit of a summand of a colour. -/
def splitMap {a : G} {A : γ.GCentre} (D : ColourSplit R a A) (l : D.ι) : SlitMap R A :=
  ⟨D.hi l, D.lo l, D.p l, D.q l⟩

/-- A slit for a colour is one for every isomorphic colour. -/
def SlitMap.ofIso {A A' : γ.GCentre} (θ : A ≅ A') (m : SlitMap R A') : SlitMap R A :=
  ⟨m.hi, m.lo, θ.hom ≫ m.p, m.q ≫ θ.inv⟩

variable (hγ : γ.IsGFusion k) [IsIdempotentComplete C]
  (cr : ∀ (g : G) (A : γ.GCentre), Crossing γ g A) {ι : Type} {V : ι → γ.GCentre}
  (m : ∀ a, SlitMap R (V a)) {r r' : List (G × ι)}
  (f : rowObj (Crossing.structure' hγ.anchor cr) V r ⟶
    rowObj (Crossing.structure' hγ.anchor cr) V r')

/-- A morphism between rows of colours as one between slits. -/
def slitHom :
    rowObj (Crossing.structure' hγ.anchor cr) (slit (fun a => (m a).hi) fun a => (m a).lo) r ⟶
      rowObj (Crossing.structure' hγ.anchor cr) (slit (fun a => (m a).hi) fun a => (m a).lo) r' :=
  rowMap _ r (fun _ a => (m a).q) ≫ f ≫ rowMap _ r' fun _ a => (m a).p

/-- **The weight of a coupon** with labels and states on the copies of its page below (`true`) and
above it. -/
def pageWeight [Finite ι] {n : ℕ} (hn : 0 < n) (χ : Bool → couponPage n → R.Label)
    (s : Bool → couponPage n → ℕ) : k :=
  couponWeight hγ cr (slitHom hγ cr m f) (χ false (pageSide hn ⟨0, hn⟩ 0 0 2))
      (χ false (pageSide hn ⟨n - 1, Nat.sub_one_lt hn.ne'⟩ 3 0 2))
      (pageCells hn (χ true) (s true)) (pageCells hn (χ false) (s false)) *
    ((pageCells hn (χ false) (s false)).map fun y => R.weight y.cut).prod⁻¹

/-- The weight sees the labels at the middles of the sides and the states at those of the
triangles. -/
theorem pageWeight_congr [Finite ι] {n : ℕ} (hn : 0 < n) {χ χ' : Bool → couponPage n → R.Label}
    {s s' : Bool → couponPage n → ℕ}
    (h : ∀ b j m l l', l < l' → χ b (pageSide hn j m l l') = χ' b (pageSide hn j m l l'))
    (h' : ∀ b j m, s b (pageMiddle hn j m) = s' b (pageMiddle hn j m)) :
    pageWeight hγ cr m f hn χ s = pageWeight hγ cr m f hn χ' s' := by
  simp (disch := decide) only [pageWeight, h, pageCells_congr hn (h _) (h' _)]

end FurtherTheorems.GraphHQFT

end
