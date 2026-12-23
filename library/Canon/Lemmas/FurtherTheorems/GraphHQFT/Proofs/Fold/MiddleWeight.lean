/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Plexus.DualBases
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Fold.CouponStrands
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Fold.UprightPage

/-!
# The weights of an upright graph

The strips and coupons of an upright graph have a weight. Its pages with slits in the middles of the
arcs have a weight, too. For dual labels and the bases of the strips, the weights are the same: both
are sums, over the states in the middles of the arcs, of products over the coupons.

## Main results

* `FurtherTheory.GraphHQFT.RibbonGraph.IsUpright.graphWeight_eq_middleWeight`: the weights agree.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat TensorCat.Grading
open TensorCat.Grading.GCentre CategoryTheory.Semisimple CenterInduction Pivotal
open DefectTQFT DefectTQFT.SurgeryHQFT DefectTQFT.SurgeryHQFT.OpenBook.Stages HQFT HQFT.StateSum
open FurtherProofs.HQFTComparison FieldTheoryResults.CouponRows FieldTheoryResults.CutExterior FieldTheoryResults.SurgeryHQFT
open FieldTheoryResults.DeltaSurface (sideMiddlePoint)
open FurtherTheorems.GraphHQFT (cellNumber pageWeight)

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

theorem fromMiddle_eq_zero {k : Type*} [Field k] {C : Type*} [Category C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    [RightRigidCategory C] [PivotalCategoryB C] [IsAdditiveSpherical k C]
    {D : Type*} [Category D] [MonoidalCategory D] (F : D ⥤ C) [F.Monoidal]
    [RightRigidCategory D] [PivotalCategoryB D] {V : D} {L R : C} {n : ℕ}
    (h : Module.finrank k (L ⟶ F.obj V ⊗ R) ≤ n) {e : Bool} (he : e = true) :
    fromMiddle k F V n L R e = 0 := by
  subst he
  exact dif_neg h.not_gt

namespace RibbonGraph.IsUpright

attribute [local instance] PivotalCategoryB.leftDualPairing summandPairing

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RightRigidCategory C] [PivotalCategoryB C] [IsAdditiveSpherical k C] [IsIdempotentComplete C]
  {γ : Grading G C} [RightRigidCategory γ.GCentre] [PivotalCategoryB γ.GCentre]
  {R R' : Reps k γ} (D : R.Dual R')
  [∀ (g : G) (V : C), HasBiproduct (summand (R.S g) (duals (R.S g)) V)]
  (hB : R'.B = fun a b c n => vec k (R'.obj b) (R'.obj a ⊗ R'.obj c) n)
  (hB' : R'.B' = fun a b c n => covec k (R'.obj b) (R'.obj a ⊗ R'.obj c) n)
  (hγ : γ.IsGFusion k) {cr : ∀ (g : G) (A : γ.GCentre), Crossing γ g A}
  (hS : IsGCentreConstruction γ (Crossing.structure' (k := k) hγ.anchor cr))
  {X : Type v'} [TopologicalSpace X] {x : X} {φ : FundamentalGroup.Concat X x ≃* G}
  {W : HQFT.Cobordism.{0} 2} {Γ : RibbonGraph W} (h : Γ.IsUpright)
  {g : C(↥h.cutGraph.supportᶜ, X)}
  (u : h.cutGraph.Colouring (Crossing.structure' (k := k) hγ.anchor cr) φ g)
  (p : ∀ r (hi lo : R.Label), ℕ → (u.colour r ⟶ slitObj R hi lo))
  (q : ∀ r (hi lo : R.Label), ℕ → (slitObj R hi lo ⟶ u.colour r))
  (hq : ∀ r {hi lo : R.Label} {a b : R'.Label} (ha : D.label a = hi) (hb : D.label b = lo)
    (hb₁ : γ.component 1 (R'.obj b)) n,
    letI := D.pairingOf ha; letI := D.pairingOf hb
    rightMate (R'.obj a) (R.obj hi) (R'.obj b ⊗ (u.colour r).1) (((u.colour r).1ᘁ : C) ⊗ R.obj lo)
      (vec k (R'.obj a) ((u.colour r).1 ⊗ R'.obj b) n ≫ ((u.colour r).2.β (R'.obj b) hb₁).hom) =
        FurtherTheorems.GraphHQFT.slitCovector R (q r hi lo n) ((u.colour r).1ᘁ : C))
  (hp : ∀ r {hi lo : R.Label} {a b : R'.Label} (ha : D.label a = hi) (hb : D.label b = lo)
    (hb₁ : γ.component 1 (R'.obj b)) n,
    letI := D.pairingOf ha; letI := D.pairingOf hb
    rightMate (R'.obj b ⊗ (u.colour r).1) (((u.colour r).1ᘁ : C) ⊗ R.obj lo) (R'.obj a) (R.obj hi)
      (((u.colour r).2.β (R'.obj b) hb₁).inv ≫
        covec k (R'.obj a) ((u.colour r).1 ⊗ R'.obj b) n) =
        FurtherTheorems.GraphHQFT.slitVector R hγ (p r hi lo n) ((u.colour r).1ᘁ : C))
  (χ : W.W → R'.Label) (s : W.W → ℕ)
  (hlo : ∀ r : h.cutGraph.Strand,
    γ.component 1 (R'.obj (χ (h.cutGraph.slitSide r.1.1 r.1.2 false))))
  (hF : ∀ g, IsPivotalFunctor ((Crossing.structure' (k := k) hγ.anchor cr).action.F g))
  {U : Γ.Leg → γ.GCentre} {V₀ : Fin Γ.arcs → γ.GCentre}
  (hV : ∀ l, V₀ l.tip.1 = u.colour (legLabel h u l).2)
  (θ₀ : ∀ l, U l ≅ ((Crossing.structure' (k := k) hγ.anchor cr).action.F (legLabel h u l).1).obj
    (V₀ l.tip.1))
  {κ : ∀ (l : Γ.Leg) (A : C),
    A ⊗ (GCentre.forget γ).obj (signed (l.tip.2 != false) (V₀ l.tip.1)) ⟶
      (GCentre.forget γ).obj (signed (l.tip.2 != false) (U l)) ⊗ A}
  (hκ : ∀ l A (hA : γ.component (legLabel h u l).1 A),
    κ l A = (hS.inverseBraiding hA (signed (l.tip.2 != false) (V₀ l.tip.1))).hom ≫
      (signedIso ((Crossing.structure' (k := k) hγ.anchor cr).action.F (legLabel h u l).1) (θ₀ l)
        (rfl : (l.tip.2 != false) = (l.tip.2 != false))).inv.f ▷ A)
  (hκ' : ∀ l A, ¬ γ.component (legLabel h u l).1 A → κ l A = 0)
  (θ : ∀ l, signed (l.tip.2 != l.2.1) (U l) ≅
    ((Crossing.structure' (k := k) hγ.anchor cr).action.F (legLabel h u l).1).obj
      (u.colour (legLabel h u l).2))
  (hθ : ∀ l, (θ l).hom ≍ (θ₀ l).hom)
  {f : ∀ c, tensorObj (fun i => signed (((Γ.legs c false).get i).2 != false) (U ⟨c, false, i⟩)) ⟶
    tensorObj fun i => signed (((Γ.legs c true).get i).2 != true) (U ⟨c, true, i⟩)}
  (hf : ∀ c, f c ≫ (rowIso (Crossing.structure' hγ.anchor cr) u.colour (h.2 c).1
      (l := fun j => legLabel h u ⟨c, true, j.cast (h.2 c).1.symm⟩) fun i => θ ⟨c, true, i⟩).hom =
    (rowIso (Crossing.structure' hγ.anchor cr) u.colour rfl
      (l := fun j => legLabel h u ⟨c, false, j⟩) fun i => θ ⟨c, false, i⟩).hom ≫ u.hom c)

/-- The weight of the pages, for states in the middles of the strands. -/
abbrev middleTerm (n : h.cutGraph.Strand → ℕ) : k :=
  ∏ c, pageWeight hγ cr ((h.coloured hγ u).middleSlit p q (D.label ∘ χ) n) (u.hom c)
    (h.cutGraph.size_pos c) (fun b => (D.label ∘ χ) ∘ h.cutGraph.sheet c b)
    fun b => s ∘ h.cutGraph.sheet c b

include hB hB' hS hq hp hlo hF hV hκ hκ' hθ hf

/-- **The weights of the coupons** and of the pages, for states in the middles of the arcs. -/
theorem prod_strandWeight_eq (m : Fin Γ.arcs → ℕ) :
    ∏ c, strandWeight k (GCentre.forget γ) R'.obj (h.sides χ) (h.legCell χ s)
        (fun l => χ (h.cutGraph.slitSide (legLabel h u l).2.1.1 (legLabel h u l).2.1.2 true))
        (fun l => χ (h.cutGraph.slitSide (legLabel h u l).2.1.1 (legLabel h u l).2.1.2 false))
        U V₀ κ f rises m c = h.middleTerm D hγ u p q χ s (m ∘ h.arcOf) := by
  classical
  have key := h.pageWeight_eq_trace D hB hB' hγ u p q hq hp χ s hlo (m ∘ h.arcOf)
  have h₀ := h.sides_zero χ
  have h₁ := h.sides_last χ
  have hz := h.side_legCell χ s
  generalize h.sides χ = v, h.legCell χ s = z at *
  exact Finset.prod_congr rfl fun c _ => (couponWeight_stripStrand (T := R'.obj) (deg := Sigma.fst)
    (hi := fun r => χ (h.cutGraph.slitSide r.1.1 r.1.2 true))
    (lo := fun r => χ (h.cutGraph.slitSide r.1.1 r.1.2 false)) (lab := legLabel h u)
    (V := u.colour) hγ hS R'.component_obj_iff h hz hV θ₀ hκ hκ' θ hθ (n := m ∘ h.arcOf)
    (fun l => congrArg m (h.arcOf_legLabel u l)) hlo hF c (h₀ c) (h₁ c) (hf c)).trans (key c).symm

/-- If a state is beyond the rank, then the weight is zero. -/
theorem middleTerm_eq_zero {n : h.cutGraph.Strand → ℕ} {r : h.cutGraph.Strand}
    (hr : Module.finrank k (R'.obj (χ (h.cutGraph.slitSide r.1.1 r.1.2 true)) ⟶
      (u.colour r).1 ⊗ R'.obj (χ (h.cutGraph.slitSide r.1.1 r.1.2 false))) ≤ n r) :
    h.middleTerm D hγ u p q χ s n = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, m ∘ h.arcOf = n := ⟨n ∘ h.arcOf.symm, by simp [Function.comp_assoc]⟩
  refine (h.prod_strandWeight_eq D hB hB' hγ hS u p q hq hp χ s hlo hF hV θ₀ hκ hκ' θ hθ hf
    m).symm.trans ?_
  let l : Γ.Leg := ⟨r.1.1.1, false, r.1.1.2⟩
  have hl : (legLabel h u l).2 = r :=
    (FurtherTheorems.GraphHQFT.CutGraph.strand_ofUncut h.byInputs r.1.1 false).trans
      ((FurtherTheorems.GraphHQFT.CutGraph.uncutStrand h.byInputs).apply_symm_apply r)
  rw [← hl, Function.comp_apply, h.arcOf_legLabel u l, ← hV] at hr
  refine prod_strandWeight_eq_zero (GCentre.forget γ) hγ.isNonDegenerate R'.obj (h.sides χ)
    (h.legCell χ s) _ _ U V₀ κ f rises (c₀ := r.1.1.1) (j₀ := r.1.1.2) ?_
  refine halfStrand_eq_zero_of_middle (GCentre.forget γ) (fun o => ?_)
    (fromMiddle_eq_zero (GCentre.forget γ) hr (h.tip_leg_snd r.1.1.1 false r.1.1.2))
  refine (h.rises_leg r.1.1.1 false r.1.1.2 _).trans ?_
  cases o <;> rfl

/-- **The weights of an upright graph** are equal. -/
theorem graphWeight_eq_middleWeight :
    graphWeight (GCentre.forget γ) U V₀ κ f rises
        (fun l near o i => R'.obj (χ (h.cutGraph.cellFace
          (h.slotOf l (cellNumber near (bif l.2.1 then !o else o))) (sideMiddlePoint i.rev))))
        (fun l near o => s (h.cutGraph.cellFace
          (h.slotOf l (cellNumber near (bif l.2.1 then !o else o))) stdSimplex.barycenter)) =
      (h.coloured hγ u).middleWeight p q (fun r hi lo => Module.finrank k
        (R'.obj (D.label.symm hi) ⟶ (u.colour r).1 ⊗ R'.obj (D.label.symm lo)))
        (D.label ∘ χ) s := by
  classical
  have h₁ : (fun (l : Γ.Leg) near o i => R'.obj (χ (h.cutGraph.cellFace
      (h.slotOf l (cellNumber near (bif l.2.1 then !o else o))) (sideMiddlePoint i.rev)))) =
      fun l near o i => R'.obj (foldLabel (h.sides χ) (h.legCell χ s)
        (fun l => χ (h.cutGraph.slitSide (legLabel h u l).2.1.1 (legLabel h u l).2.1.2 true))
        (fun l => χ (h.cutGraph.slitSide (legLabel h u l).2.1.1 (legLabel h u l).2.1.2 false))
        l near o i) :=
    funext fun l => funext fun near => funext fun o => funext fun i =>
      congrArg R'.obj (h.cellFace_slotOf u χ s l near o i)
  rw [h₁, h.state_slotOf χ s, graphWeight_eq_finsum_prod _ hγ.isNonDegenerate _ _ _ _ _ _ _ _ _ _
    (h.sides_zero χ) h.cutGraph.size_pos]
  refine (finsum_congr (h.prod_strandWeight_eq D hB hB' hγ hS u p q hq hp χ s hlo hF hV θ₀ hκ hκ' θ
    hθ hf)).trans ((finsum_comp_equiv (h.arcOf.symm.arrowCongr (.refl ℕ))
      (f := h.middleTerm D hγ u p q χ s)).trans ?_)
  refine finsum_eq_sum_of_support_subset _ fun n hn => ?_
  refine Finset.mem_coe.2 (Fintype.mem_piFinset.2 fun r => Finset.mem_range.2
    (not_le.1 fun hr => ?_))
  exact hn (h.middleTerm_eq_zero D hB hB' hγ hS u p q hq hp χ s hlo hF hV θ₀ hκ hκ' θ hθ hf
    ((congrArg₂ (fun a b => Module.finrank k (R'.obj a ⟶ (u.colour r).1 ⊗ R'.obj b))
      (D.label.symm_apply_apply _) (D.label.symm_apply_apply _)).symm.trans_le hr))

end RibbonGraph.IsUpright

end FurtherTheory.GraphHQFT

end
