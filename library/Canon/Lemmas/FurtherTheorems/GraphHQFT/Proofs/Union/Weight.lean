/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Part
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Cut.Rim
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Matrix.GraphWeight
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Matrix.Rename

/-!
# The weight of a coloured graph made of two parts

The colours of a part of a graph are isomorphic to those in the graph.  Slits and splittings of the
colours in the graph give some for the part, and every coupon has the same weight in both.  So for
slits at all strands the weight of a graph made of two parts is the product of their weights.  An
arc that is whole in the graph and cut in both parts gives a sum over the summands of its colour.

## Main definitions

* `FurtherTheorems.GraphHQFT.CutGraph.Part.ColouringIso`: isomorphisms of a colouring with that of a
  larger graph.
* `FurtherTheorems.GraphHQFT.CutGraph.Part.ColouringIso.slits`, `splits`: slits and splittings for the
  colours of a part.
* `FurtherTheorems.GraphHQFT.ColouredCutGraph.AgreeOnSheets`: labels or states on the sheets of a part
  that are those in the larger graph.

## Main results

* `FurtherTheorems.GraphHQFT.CutGraph.Part.ColouringIso.pageWeight_eq`: the weight of a coupon.
* `FurtherTheorems.GraphHQFT.ColouredCutGraph.slitWeight_eq_mul`: the weight for slits at all strands.
* `FurtherTheorems.GraphHQFT.ColouredCutGraph.weight_eq_sum`: the weight for slits at the cut strands.
-/

open Set CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat DefectTQFT
open DefectTQFT.TetraSystem (edgeMiddle map_edgeMiddle)
open FieldTheoryResults.SurgeryHQFT FieldTheoryResults.CouponRows FieldTheoryResults.CutExterior FurtherProofs.HQFTComparison
open HQFT HQFT.StateSum TensorCat.Grading TensorCat.Grading.GCentre DefectTQFT.SurgeryHQFT
open CenterInduction CategoryTheory.Semisimple

universe w w' v' v u

noncomputable section

namespace FurtherTheorems.GraphHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {φ : FundamentalGroup.Concat X x ≃* G} {V W : HQFT.Cobordism.{0} 2} {Γ : CutGraph V}
  {Δ : CutGraph W} {g : C(↥Γ.supportᶜ, X)} {h : C(↥Δ.supportᶜ, X)}

/-- The slits at the two ends of an arc that is not cut are one. -/
theorem CutGraph.slitSide_eq_of_notMem {a : Γ.Arc} (ha : a ∉ Γ.cut) (u : Bool) :
    Γ.slitSide a true u = Γ.slitSide a false u := by
  have key : ∀ e, ∃ z : couponPage (Γ.size (Γ.foot a e).1),
      Γ.slitSide a e u = Γ.sheet (Γ.foot a e).1 e z ∧
        (z : ℂ) = ((Γ.foot a e).2 : ℕ) + slitOffset u (edgeMiddle 0 1) := fun e => by
    cases u
    · refine ⟨_, rfl, ?_⟩
      have := coe_stdFace_slit (Γ.size_pos _) (Γ.foot a e).2 false (cellTriangle _ 2) rfl
        (edgeMiddle 0 1)
      rwa [map_edgeMiddle] at this
    · refine ⟨_, rfl, ?_⟩
      have := coe_stdFace_slit (Γ.size_pos _) (Γ.foot a e).2 true (cellTriangle _ 1) rfl
        (edgeMiddle 0 1)
      rwa [map_edgeMiddle] at this
  obtain ⟨z, hz, ez⟩ := key true
  obtain ⟨z', hz', ez'⟩ := key false
  rw [hz, hz']
  exact Γ.sheet_eq_of_notMem (b := true) (j := (Γ.foot a true).2) (j' := (Γ.foot a false).2)
    ((Γ.sideArc_foot a true).trans (Γ.sideArc_foot a false).symm) (by rwa [Γ.sideArc_foot])
    (by rw [ez, add_sub_cancel_left, norm_slitOffset])
    (by rw [ez, ez', add_sub_cancel_left, add_sub_cancel_left])

namespace CutGraph.Part

/-- **Isomorphisms of a colouring with that of a larger graph**: the elements at the coupons are the
same, and the morphisms of the coupons agree along the isomorphisms. -/
structure ColouringIso {B : Type u} [Category.{v} B] [Preadditive B] [Linear k B]
    [MonoidalCategory B] {S : BraidedGCrossed k G B} (F : Part Γ Δ) (u : Γ.Colouring S φ g)
    (v : Δ.Colouring S φ h) where
  /-- The isomorphism of the colours of a strand. -/
  iso : ∀ r, u.colour r ≅ v.colour (F.strand r)
  degree_eq : ∀ r, u.degree r = v.degree (F.strand r)
  inElem_eq : ∀ c j, v.inElem (F.coupon c) (j.cast (F.size_eq c)) = u.inElem c j
  outElem_eq : ∀ c j, v.outElem (F.coupon c) (j.cast (F.size_eq c)) = u.outElem c j
  hom_heq : ∀ c, rowMap S (u.inputs c) (fun _ r => (iso r).inv) ≫ u.hom c ≫
    rowMap S (u.outputs c) (fun _ r => (iso r).hom) ≍ v.hom (F.coupon c)

namespace ColouringIso

variable {B : Type u} [Category.{v} B] [Preadditive B] [Linear k B] [MonoidalCategory B]
  {S : BraidedGCrossed k G B} {F : Part Γ Δ} {u : Γ.Colouring S φ g} {v : Δ.Colouring S φ h}
  (E : F.ColouringIso u v)

include E in
theorem inputs_eq (c : Fin Γ.coupons) :
    v.inputs (F.coupon c) = (u.inputs c).map (Prod.map id F.strand) := by
  rw [Colouring.inputs, Colouring.inputs, List.map_ofFn, List.ofFn_congr (F.size_eq c).symm]
  exact congrArg _ (funext fun j => Prod.ext (E.inElem_eq c j) (F.strand_strand ⟨c, j⟩ false).symm)

include E in
theorem outputs_eq (c : Fin Γ.coupons) :
    v.outputs (F.coupon c) = (u.outputs c).map (Prod.map id F.strand) := by
  rw [Colouring.outputs, Colouring.outputs, List.map_ofFn, List.ofFn_congr (F.size_eq c).symm]
  refine congrArg _ (funext fun j => Prod.ext (E.outElem_eq c j) (Eq.symm ?_))
  refine (F.strand_strand (Γ.perm.symm ⟨c, j⟩) true).trans (congrArg (fun a => Δ.strand a true) ?_)
  exact congrArg (fun a => Δ.perm.symm (F.slot a)) (Γ.perm.apply_symm_apply ⟨c, j⟩)

end ColouringIso

end CutGraph.Part

attribute [local instance] PivotalCategoryB.leftDualPairing summandPairing

variable {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RightRigidCategory C] [PivotalCategoryB C] [IsAdditiveSpherical k C] {γ : Grading G C}
  {R : Reps k γ} [∀ (g : G) (V : C), HasBiproduct (summand (R.S g) (duals (R.S g)) V)]

/-- A splitting of a colour is one of every isomorphic colour. -/
def _root_.FurtherProofs.HQFTComparison.ColourSplit.ofIso {a a' : G} {A A' : γ.GCentre}
    (h : a = a') (θ : A ≅ A') (D : ColourSplit R a' A') : ColourSplit R a A where
  ι := D.ι
  hi := D.hi
  lo := D.lo
  deg_hi l := h ▸ D.deg_hi l
  deg_lo := D.deg_lo
  p l := θ.hom ≫ D.p l
  q l := D.q l ≫ θ.inv
  sum_p_q := by
    have key : ∀ l, (θ.hom ≫ D.p l) ≫ D.q l ≫ θ.inv = θ.hom ≫ (D.p l ≫ D.q l) ≫ θ.inv := by simp
    rw [Finset.sum_congr rfl fun l _ => key l, ← Preadditive.comp_sum, ← Preadditive.sum_comp,
      D.sum_p_q, Category.id_comp, θ.hom_inv_id]
  p_q_p l := by simp [D.p_q_p l]
  q_p_q l := by simp [reassoc_of% D.q_p_q l]

variable {hγ : γ.IsGFusion k} [IsIdempotentComplete C]
  {cr : ∀ (g : G) (A : γ.GCentre), Crossing γ g A}

/-- Values on the copies of a page that are the same, up to the name of the number of slots. -/
def AgreeOnPages {J : Type*} {n n' : ℕ} (χ : Bool → couponPage n → J)
    (χ' : Bool → couponPage n' → J) : Prop :=
  ∀ b (z : couponPage n) (z' : couponPage n'), (z' : ℂ) = z → χ' b z' = χ b z

/-- The weight of two labelled pages does not see the name of the number of slots. -/
theorem pageWeight_cast {ι : Type} [Finite ι] {A : ι → γ.GCentre} (m : ∀ a, SlitMap R (A a))
    {r r' : List (G × ι)} (f : rowObj (Crossing.structure' hγ.anchor cr) A r ⟶
      rowObj (Crossing.structure' hγ.anchor cr) A r') {n n' : ℕ} (e : n = n') (hn : 0 < n)
    (hn' : 0 < n') {χ : Bool → couponPage n → R.Label} {χ' : Bool → couponPage n' → R.Label}
    {s : Bool → couponPage n → ℕ} {s' : Bool → couponPage n' → ℕ}
    (hχ : AgreeOnPages χ χ') (hs : AgreeOnPages s s') :
    pageWeight hγ cr m f hn χ s = pageWeight hγ cr m f hn' χ' s' := by
  subst e
  rw [show χ' = χ from funext₂ fun b z => hχ b z z rfl,
    show s' = s from funext₂ fun b z => hs b z z rfl]

namespace CutGraph.Part.ColouringIso

variable {F : Part Γ Δ} {u : Γ.Colouring (Crossing.structure' hγ.anchor cr) φ g}
  {v : Δ.Colouring (Crossing.structure' hγ.anchor cr) φ h} (E : F.ColouringIso u v)

/-- The slits for the colours of a part. -/
def slits (m : ∀ r, SlitMap R (v.colour r)) (r : Γ.Strand) : SlitMap R (u.colour r) :=
  (m (F.strand r)).ofIso (E.iso r)

/-- The splittings of the colours of a part. -/
def splits (D : ∀ r : {r : Δ.Strand // r.1.1 ∉ Δ.cut}, ColourSplit R (v.degree r.1) (v.colour r.1))
    (r : {r : Γ.Strand // r.1.1 ∉ Γ.cut}) : ColourSplit R (u.degree r.1) (u.colour r.1) :=
  (D (F.whole r)).ofIso (E.degree_eq r) (E.iso r)

/-- **The weight of a coupon in a part** is its weight in the larger graph. -/
theorem pageWeight_eq (m : ∀ r, SlitMap R (v.colour r)) (c : Fin Γ.coupons)
    {χ : Bool → couponPage (Γ.size c) → R.Label}
    {χ' : Bool → couponPage (Δ.size (F.coupon c)) → R.Label}
    {s : Bool → couponPage (Γ.size c) → ℕ} {s' : Bool → couponPage (Δ.size (F.coupon c)) → ℕ}
    (hχ : AgreeOnPages χ χ') (hs : AgreeOnPages s s') :
    pageWeight hγ cr (E.slits m) (u.hom c) (Γ.size_pos c) χ s =
      pageWeight hγ cr m (v.hom (F.coupon c)) (Δ.size_pos _) χ' s' := by
  have hf : slitHom hγ cr (E.slits m) (u.hom c) =
      slitHom hγ cr (fun r => m (F.strand r)) (rowMap _ (u.inputs c) (fun _ r => (E.iso r).inv) ≫
        u.hom c ≫ rowMap _ (u.outputs c) fun _ r => (E.iso r).hom) := by
    simp only [Colouring.inputs, Colouring.outputs, slitHom, slits, SlitMap.ofIso, ← rowMap_comp,
      Category.assoc]
  have key := pageWeight_rename hγ cr F.strand (V := v.colour)
    (V' := fun r => v.colour (F.strand r)) rfl (m := m) (m' := fun r => m (F.strand r))
    (fun _ => HEq.rfl) (E.inputs_eq c) (E.outputs_eq c) (E.hom_heq c).symm
    (Γ.size_pos c) χ s
  refine Eq.trans ?_ (key.symm.trans (pageWeight_cast m _ (F.size_eq c) _ _ hχ hs))
  exact congrArg (fun f => couponWeight hγ cr f _ _ _ _ * _) hf

end CutGraph.Part.ColouringIso

namespace ColouredCutGraph

open scoped Classical

section Strands

variable (P : ColouredCutGraph (Crossing.structure' hγ.anchor cr) φ)
  (m : ∀ r, SlitMap R (P.colouring.colour r)) (χ : P.space.W → R.Label)

/-- The labels at the halves of the slit at the end of an arc are the given ones. -/
def endWeight (a : P.graph.Arc) : k :=
  if χ (P.graph.slitSide a true true) = (m (P.graph.strand a true)).hi ∧
    χ (P.graph.slitSide a true false) = (m (P.graph.strand a true)).lo then 1 else 0

/-- **The weights of the strands** as those of the starts and of the ends of arcs. -/
theorem prod_strandWeight : ∏ r, P.strandWeight m χ r =
    (∏ a, P.strandWeight m χ (P.graph.strand a false)) * ∏ a, P.endWeight m χ a := by
  have hcut : ∏ a : P.graph.cut, P.strandWeight m χ (P.graph.strand a.1 true) =
      ∏ a, if a ∈ P.graph.cut then P.endWeight m χ a else 1 := by
    rw [← Finset.prod_filter, Finset.prod_subtype (p := (· ∈ P.graph.cut)) _ fun a => by simp]
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [strandWeight, endWeight, P.graph.coe_strand_true a.2]
    rfl
  rw [← P.graph.strandEquiv.prod_comp, Fintype.prod_sum_type]
  refine (congrArg₂ (· * ·) rfl hcut).trans ?_
  simp only [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun a _ => ?_
  by_cases ha : a ∈ P.graph.cut
  · rw [if_pos ha]
    rfl
  · have ha' : P.graph.strand a true = P.graph.strand a false := by simp [CutGraph.strand, ha]
    have hs := P.graph.coe_strand_false a
    show P.strandWeight m χ (P.graph.strand a false) * _ = _
    rw [if_neg ha, mul_one, strandWeight, endWeight, P.graph.slitSide_eq_of_notMem ha,
      P.graph.slitSide_eq_of_notMem ha, ha', hs]
    split_ifs <;> simp

end Strands

section Part

variable {P Q : ColouredCutGraph (Crossing.structure' hγ.anchor cr) φ} {F : P.graph.Part Q.graph}
  (E : F.ColouringIso P.colouring Q.colouring)

variable (F) in
/-- Values on the manifold of a part and on that of the larger graph that agree on the sheets. -/
def AgreeOnSheets {J : Type*} (χ' : P.space.W → J) (χ : Q.space.W → J) : Prop :=
  ∀ c, AgreeOnPages (fun b => χ' ∘ P.graph.sheet c b) fun b => χ ∘ Q.graph.sheet (F.coupon c) b

theorem coe_stdFace_cast {n n' : ℕ} (e : n = n') (hn : 0 < n) (hn' : 0 < n') (j : Fin n) (l : Fin 4)
    (q : stdSimplex ℝ (Fin 3)) :
    (stdFace hn' (cellTriangle (j.cast e) l) q : ℂ) = stdFace hn (cellTriangle j l) q := by
  subst e
  rfl

variable {χ' : P.space.W → R.Label} {χ : Q.space.W → R.Label} (hχ : AgreeOnSheets F χ' χ)
  (m : ∀ r, SlitMap R (Q.colouring.colour r))

omit [∀ (g : G) (V : C), HasBiproduct (summand (R.S g) (duals (R.S g)) V)] in
include hχ in
theorem slitSide_eq (a : P.graph.Arc) (e u : Bool) :
    χ (Q.graph.slitSide (F.arc a e) e u) = χ' (P.graph.slitSide a e u) := by
  rw [CutGraph.slitSide, CutGraph.slitSide, F.foot_arc]
  cases u <;> exact hχ _ _ _ _ (coe_stdFace_cast (F.size_eq _) _ _ _ _ _)

omit hχ in
theorem slit_congr {r r' : Q.graph.Strand} (h : r = r') :
    (m r).hi = (m r').hi ∧ (m r).lo = (m r').lo := by
  subst h
  exact ⟨rfl, rfl⟩

include hχ in
theorem strandWeight_part (a : P.graph.Arc) :
    Q.strandWeight m χ (Q.graph.strand (F.arc a false) false) =
      P.strandWeight (E.slits m) χ' (P.graph.strand a false) := by
  have h : ∀ u, χ (Q.graph.slitSide (F.arc a false) false u) = χ' (P.graph.slitSide a false u) :=
    slitSide_eq hχ a false
  obtain ⟨h₁, h₂⟩ := slit_congr m (F.strand_strand a false)
  simp only [strandWeight, CutGraph.coe_strand_false, h, CutGraph.Part.ColouringIso.slits,
    SlitMap.ofIso, h₁, h₂]

include hχ in
theorem endWeight_part (a : P.graph.Arc) :
    Q.endWeight m χ (F.arc a true) = P.endWeight (E.slits m) χ' a := by
  have h : ∀ u, χ (Q.graph.slitSide (F.arc a true) true u) = χ' (P.graph.slitSide a true u) :=
    slitSide_eq hχ a true
  obtain ⟨h₁, h₂⟩ := slit_congr m (F.strand_strand a true)
  simp only [endWeight, h, CutGraph.Part.ColouringIso.slits, SlitMap.ofIso, h₁, h₂]

end Part

section Two

/-- The sum over choices on three sets of a product of functions of those on the first and the
second. -/
theorem sum_pi_eq {K : Type*} [CommSemiring K] {U A B N : Type*} {ι : U → Type*} {a : A → U}
    {b : B → U} {n : N → U} [Fintype (∀ u, ι u)] [Fintype (∀ i, ι (a i))] [Fintype (∀ i, ι (b i))]
    [Fintype (∀ i, ι (n i))] (h : Function.Bijective (Sum.elim (Sum.elim a b) n))
    (f : (∀ i, ι (a i)) → (∀ i, ι (n i)) → K) (g : (∀ i, ι (b i)) → (∀ i, ι (n i)) → K) :
    ∑ κ : ∀ u, ι u, f (fun i => κ (a i)) (fun i => κ (n i)) *
      g (fun i => κ (b i)) (fun i => κ (n i)) = ∑ ν, (∑ x, f x ν) * ∑ y, g y ν := by
  let Φ : (∀ u, ι u) ≃ ((∀ i, ι (a i)) × ∀ i, ι (b i)) × ∀ i, ι (n i) :=
    ((Equiv.piCongrLeft' ι (Equiv.ofBijective _ h).symm).trans (Equiv.sumPiEquivProdPi _)).trans
      (Equiv.prodCongr (Equiv.sumPiEquivProdPi _) (Equiv.refl _))
  refine (Φ.sum_comp fun x => f x.1.1 x.2 * g x.1.2 x.2).trans ?_
  rw [Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [Fintype.sum_prod_type, Finset.sum_mul_sum]

variable {P₁ P₂ Q : ColouredCutGraph (Crossing.structure' hγ.anchor cr) φ}
  {F₁ : P₁.graph.Part Q.graph} {F₂ : P₂.graph.Part Q.graph}
  (E₁ : F₁.ColouringIso P₁.colouring Q.colouring) (E₂ : F₂.ColouringIso P₂.colouring Q.colouring)
  {χ : Q.space.W → R.Label} {s : Q.space.W → ℕ} {χ₁ : P₁.space.W → R.Label} {s₁ : P₁.space.W → ℕ}
  {χ₂ : P₂.space.W → R.Label} {s₂ : P₂.space.W → ℕ}

/-- **The weight of a graph made of two parts** is the product of their weights, for slits at all
strands. -/
theorem slitWeight_eq_mul (hF : Function.Bijective (Sum.elim F₁.coupon F₂.coupon))
    (hχ₁ : AgreeOnSheets F₁ χ₁ χ) (hs₁ : AgreeOnSheets F₁ s₁ s) (hχ₂ : AgreeOnSheets F₂ χ₂ χ)
    (hs₂ : AgreeOnSheets F₂ s₂ s) (m : ∀ r, SlitMap R (Q.colouring.colour r)) :
    Q.slitWeight m χ s =
      P₁.slitWeight (E₁.slits m) χ₁ s₁ * P₂.slitWeight (E₂.slits m) χ₂ s₂ := by
  rw [slitWeight, slitWeight, slitWeight, Q.prod_strandWeight m χ, P₁.prod_strandWeight _ χ₁,
    P₂.prod_strandWeight _ χ₂,
    ← (Equiv.ofBijective _ (F₁.bijective_arc hF false)).prod_comp,
    ← (Equiv.ofBijective _ (F₁.bijective_arc hF true)).prod_comp,
    ← (Equiv.ofBijective _ hF).prod_comp, Fintype.prod_sum_type, Fintype.prod_sum_type,
    Fintype.prod_sum_type]
  refine (congrArg₂ (· * ·) rfl (congrArg₂ (· * ·)
    (Finset.prod_congr rfl fun c _ => (E₁.pageWeight_eq m c (hχ₁ c) (hs₁ c)).symm)
    (Finset.prod_congr rfl fun c _ => (E₂.pageWeight_eq m c (hχ₂ c) (hs₂ c)).symm))).trans ?_
  simp only [Equiv.ofBijective_apply, Sum.elim_inl, Sum.elim_inr, strandWeight_part E₁ hχ₁,
    strandWeight_part E₂ hχ₂, endWeight_part E₁ hχ₁, endWeight_part E₂ hχ₂]
  exact (congrArg (· * _) (mul_mul_mul_comm _ _ _ _)).trans (mul_mul_mul_comm _ _ _ _)

/-- **The weight of a graph made of two parts**: the sum over the summands of the colours of the
arcs that are whole only in the graph. -/
theorem weight_eq_sum (hF : Function.Bijective (Sum.elim F₁.coupon F₂.coupon))
    (hχ₁ : AgreeOnSheets F₁ χ₁ χ) (hs₁ : AgreeOnSheets F₁ s₁ s) (hχ₂ : AgreeOnSheets F₂ χ₂ χ)
    (hs₂ : AgreeOnSheets F₂ s₂ s) (D : Q.Splits R) (m : Q.CutSlits R) {N : Type} [Fintype N]
    (seam : N → {r : Q.graph.Strand // r.1.1 ∉ Q.graph.cut})
    (hN : Function.Bijective (Sum.elim (Sum.elim F₁.whole F₂.whole) seam))
    (m₁ : (∀ n, (D (seam n)).ι) → P₁.CutSlits R) (m₂ : (∀ n, (D (seam n)).ι) → P₂.CutSlits R)
    (hm₁ : ∀ (κ : ∀ r, (D r).ι) r hr,
      m₁ (fun n => κ (seam n)) r hr = E₁.slits (Q.slits D m κ) r)
    (hm₂ : ∀ (κ : ∀ r, (D r).ι) r hr,
      m₂ (fun n => κ (seam n)) r hr = E₂.slits (Q.slits D m κ) r) :
    Q.weight D m χ s = ∑ κ, P₁.weight (E₁.splits D) (m₁ κ) χ₁ s₁ *
      P₂.weight (E₂.splits D) (m₂ κ) χ₂ s₂ := by
  have key : ∀ {P : ColouredCutGraph (Crossing.structure' hγ.anchor cr) φ}
      {F : P.graph.Part Q.graph} (E : F.ColouringIso P.colouring Q.colouring)
      (κ : ∀ r, (D r).ι) (m' : P.CutSlits R) (_ : ∀ r hr, m' r hr = E.slits (Q.slits D m κ) r),
      E.slits (Q.slits D m κ) = P.slits (E.splits D) m' fun r => κ (F.whole r) := by
    intro P F E κ m' hm'
    funext r
    by_cases hr : r.1.1 ∈ P.graph.cut
    · exact (hm' r hr).symm.trans (dif_pos hr).symm
    · have h₁ : Q.slits D m κ (F.strand r) = splitMap (D (F.whole ⟨r, hr⟩)) (κ _) := dif_neg _
      have h₂ : P.slits (E.splits D) m' (fun r => κ (F.whole r)) r =
        splitMap (E.splits D ⟨r, hr⟩) (κ (F.whole ⟨r, hr⟩)) := dif_neg hr
      rw [h₂, CutGraph.Part.ColouringIso.slits, h₁]
      rfl
  have hinst : ∀ {A : Type} (i₁ i₂ : Fintype A) (f : A → k),
      (@Finset.univ A i₁).sum f = (@Finset.univ A i₂).sum f := fun i₁ i₂ f => by
    rw [Subsingleton.elim i₁ i₂]
  let f₁ := fun (κ : ∀ r, (D (F₁.whole r)).ι) (ν : ∀ n, (D (seam n)).ι) =>
    P₁.slitWeight (P₁.slits (E₁.splits D) (m₁ ν) κ) χ₁ s₁
  let f₂ := fun (κ : ∀ r, (D (F₂.whole r)).ι) (ν : ∀ n, (D (seam n)).ι) =>
    P₂.slitWeight (P₂.slits (E₂.splits D) (m₂ ν) κ) χ₂ s₂
  have h : Q.weight D m χ s = ∑ κ : ∀ r, (D r).ι,
      f₁ (fun i => κ (F₁.whole i)) (fun n => κ (seam n)) *
        f₂ (fun i => κ (F₂.whole i)) fun n => κ (seam n) := by
    refine Finset.sum_congr rfl fun κ _ => ?_
    rw [slitWeight_eq_mul E₁ E₂ hF hχ₁ hs₁ hχ₂ hs₂, key E₁ κ _ (hm₁ κ), key E₂ κ _ (hm₂ κ)]
  rw [h, sum_pi_eq (ι := fun r => (D r).ι) hN f₁ f₂]
  exact Finset.sum_congr rfl fun ν _ => congrArg₂ (· * ·) (hinst _ _ _) (hinst _ _ _)

end Two

end ColouredCutGraph

end FurtherTheorems.GraphHQFT

end
