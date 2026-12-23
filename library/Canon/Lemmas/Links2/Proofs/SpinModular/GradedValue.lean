import Canon.Bridge.Proofs.SpinModular.Link.ClosureValue
import Canon.Bridge.Proofs.TensorCat.RibbonFusion
import Canon.Lemmas.Braid.ClosureFraming
import Canon.Lemmas.Links2.Proofs.Braid.LabelledClosure
import Canon.Lemmas.Links2.Proofs.Knot.SpatialFramedLink
import Canon.Published2.LinkCombination
import Canon.ReshetikhinTuraev.Refined.RootNormalisation

/-!
# Framed links with a degree on each component

In the proofs on spin modular categories the components of a framed link carry degrees, and each is
coloured by the part of the Kirby colour of its degree.  These parts are the official refined Kirby
colours, and the normalised values of the links are the official ones, for all ribbon fusion
categories over a field in which simple objects have scalar endomorphisms only, all functions from
the classes of simple objects to degrees, all scalars `D` and all framed links.  The official
values are read from closed braids whose letters are composed against the strands, so a component
that has the colour `X` there has the dual colour in the proofs.

## Main results

* `Published2.Links.SpinModular.degreeWeight_eq`: the parts of the Kirby colour.
* `Published2.Links.SpinModular.isGradedEvaluation_iff`: the values before normalisation.
* `Published2.Links.SpinModular.exists_rootNormalisedEvaluation_iff`: the normalised values.
-/

noncomputable section

open CategoryTheory MonoidalCategory Limits Function
open Canon Canon.SpinModular
open scoped Manifold ContDiff

universe w v u g

namespace Published2.Links.SpinModular

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Abelian C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [BraidedCategory C] [RibbonCategory C] [IsFusionCategory k C]

/-- The coefficients `degreeWeight` of the proofs are those of the official refined Kirby colour of
degree `g`, for every degree function, every degree and every class of simple objects. -/
theorem degreeWeight_eq {G : Type g} (deg : SimpleClass C → G) (g : G) (s : SimpleClass C) :
    degreeWeight k deg g s = LinkCombination.refinedKirbyColour k (TensorCat.otherTwist C)
      (deg ∘ TensorCat.otherSimpleClassEquiv.symm) g (TensorCat.otherSimpleClassEquiv s) := by
  have h := TensorCat.qdim_eq_ribbonScalarDim k (TensorCat.isRibbon_otherTwist C) s.rep
  exact congrArg (fun x => @ite _ (deg s = g) (Classical.propDecidable _) x 0) h

variable (k C) in
include k in
/-- The dual of a simple object is simple, and duality is an involution of the classes. -/
private theorem exists_dual : ∃ d : SimpleClass C ≃ SimpleClass C,
    ∀ s, Nonempty ((s.repᘁ : C) ≅ (d s).rep) ∧ Nonempty (((d s).repᘁ : C) ≅ s.rep) := by
  have hs (s : SimpleClass C) : Simple (s.repᘁ : C) := SimpleDuals.simple_rightDual s.rep
  have h (s : SimpleClass C) : Nonempty (((SimpleClass.mk (s.repᘁ : C)).repᘁ : C) ≅ s.rep) := by
    obtain ⟨e⟩ := SimpleClass.rep_mk (s.repᘁ : C)
    exact ⟨rightDualMapIso e.symm ≪≫ (PivotalCategory.pivotalIso s.rep).symm⟩
  refine ⟨Involutive.toPerm (fun s => SimpleClass.mk (s.repᘁ : C)) fun s =>
    (SimpleClass.mk_eq_mk_iff.2 (h s)).trans (SimpleClass.mk_rep s),
    fun s => ⟨(SimpleClass.rep_mk (s.repᘁ : C)).map Iso.symm, h s⟩⟩

variable [Fintype (SimpleClass C)] {G : Type g} {deg : SimpleClass C → G}
  {deg' : TensorCat.SimpleClass C → G}

/-- Let the function `deg'` give to each class of simple objects the degree that `deg` gives to the
class of the dual.  A scalar is an official value of the framed link `F` of space, seen in the
3-sphere, with the degrees `v` on its components in the sense of `deg'` exactly when it is the value
that the proofs give to `F` in the parts of the Kirby colour of the degrees `v` in the sense of
`deg`. -/
theorem isGradedEvaluation_iff
    (hdeg : ∀ (s : SimpleClass C) (a : TensorCat.SimpleClass C),
      Nonempty ((a.outᘁ : C) ≅ s.rep) → deg' a = deg s)
    (F : SpatialFramedLink) (v : Fin F.numComponents → G) (z : k) :
    ReshetikhinTuraev.IsGradedEvaluation k (TensorCat.otherTwist C) deg'
      (SpatialFramedLink.sphereLink F) v z ↔
      z = RibbonValue.weightedValue k F (fun s : SimpleClass C => s.rep)
        fun i => degreeWeight k deg (v i) := by
  classical
  -- the value of every closed braid
  have key : ∀ {n : ℕ} {w : List (Fin (n - 1) × Bool)}
      {e : Fin F.numComponents → ReshetikhinTuraev.Component w}
      {d' : ReshetikhinTuraev.Component w → G},
      Braid.IsFramedClosure w (SpatialFramedLink.sphereLink F) e → (∀ i, d' (e i) = v i) →
      ∀ (_ : Fintype (TensorCat.SimpleClass C))
        (_ : HasBiproduct fun a : TensorCat.SimpleClass C => a.out),
      ReshetikhinTuraev.braidClosureValue.gradedKirbySum k (TensorCat.otherTwist C)
        (fun a : TensorCat.SimpleClass C => a.out) deg' w d' =
      RibbonValue.weightedValue k F (fun s : SimpleClass C => s.rep)
        fun i => degreeWeight k deg (v i) := by
    intro n w e d' hcl hd' _ _
    let Φ : ReshetikhinTuraev.Component w ≃ Fin F.numComponents :=
      (Equiv.ofBijective e hcl.bijective).symm
    have he (c) : e (Φ c) = c := (Equiv.ofBijective e hcl.bijective).apply_symm_apply c
    have hlab : BraidGroup.IsLabelledClosure (BraidGroup.ofWord w) F
        fun p => Φ (ReshetikhinTuraev.Component.mk w p) :=
      (LabelledClosure.isLabelledClosure_iff w F _).2 ⟨e, hcl, fun p => he _⟩
    rcases n with _ | n
    · -- no strands: no components
      have hm : IsEmpty (ReshetikhinTuraev.Component w) :=
        ⟨fun x => Quotient.inductionOn x fun p => p.elim0⟩
      have hm0 : IsEmpty (Fin F.numComponents) := Φ.symm.isEmpty
      obtain ⟨D, hD⟩ := F.exists_isNumberedDiagram
      have h1 := ReshetikhinTuraev.kirbySum_eq_colouringSum (k := k) (TensorCat.otherTwist C)
        (fun _ => rfl) (fun a : TensorCat.SimpleClass C => a.out)
        TensorCat.otherSimpleClassEquiv.symm (fun _ => ⟨Iso.refl _⟩) w hlab.isFramedClosure D
        hD.isComponentLabelled hD.representsFramed
      rw [RibbonValue.weightedValue_eq_sum_eval F hD]
      refine (Eq.trans ?_ h1).trans ?_
      · rw [ReshetikhinTuraev.braidClosureValue.gradedKirbySum,
          ReshetikhinTuraev.braidClosureValue.kirbySum]
        exact Finset.sum_congr rfl fun col _ => if_pos fun c => hm.elim c
      · rw [colouringSum]
        refine Finset.sum_congr (Finset.ext fun _ => by simp) fun f _ => ?_
        simp only [Finset.univ_eq_empty, Finset.prod_empty]
        rfl
    · obtain ⟨dual, hdual⟩ := exists_dual k C
      refine Eq.trans ?_ (RibbonValue.valueWithLoops_of_disjoint
        (RibbonValue.disjoint_emptyGraph F.toFramedLink) _ _).symm
      rw [ReshetikhinTuraev.braidClosureValue.gradedKirbySum]
      set E := Φ.arrowCongr (TensorCat.otherSimpleClassEquiv.symm.trans dual)
      have hE (col) (c) : E col (Φ c) = dual (TensorCat.otherSimpleClassEquiv.symm (col c)) :=
        congrArg (fun c => dual (TensorCat.otherSimpleClassEquiv.symm (col c)))
          (Φ.symm_apply_apply c)
      have hd (a) : deg' a = deg (dual (TensorCat.otherSimpleClassEquiv.symm a)) :=
        hdeg _ _ (hdual (TensorCat.otherSimpleClassEquiv.symm a)).1
      have hv (c) : d' c = v (Φ c) := (congrArg d' (he c)).symm.trans (hd' (Φ c))
      refine Fintype.sum_equiv E _ _ fun col => ?_
      by_cases hc : ∀ c, deg' (col c) = d' c
      · rw [if_pos hc]
        refine congrArg₂ (· * ·) (Fintype.prod_equiv Φ _ _ fun c => ?_) ?_
        · rw [hE, degreeWeight, if_pos (by rw [← hd, ← hv, hc])]
          obtain ⟨i⟩ := (hdual (TensorCat.otherSimpleClassEquiv.symm (col c))).1
          rw [← qdim_congr i, qdim_rightDual]
          exact (TensorCat.qdim_eq_ribbonScalarDim k
            (TensorCat.isRibbon_otherTwist C) (col c).out).symm
        · refine colouredTrace_eq_value (fun _ => rfl) hlab col _ fun p => ?_
          have h := (hdual (TensorCat.otherSimpleClassEquiv.symm
            (col (ReshetikhinTuraev.Component.mk w p)))).2
          rwa [← hE] at h
      · rw [if_neg hc]
        obtain ⟨c, hc⟩ := not_forall.1 hc
        refine (mul_eq_zero_of_left (Finset.prod_eq_zero (Finset.mem_univ (Φ c)) ?_) _).symm
        rw [hE, degreeWeight, if_neg]
        rwa [← hd, ← hv]
  constructor
  · rintro ⟨n, w, e, d', hcl, hd', h1, h2, rfl⟩
    exact key hcl hd' h1 h2
  · rintro rfl
    obtain ⟨n, w, e, hcl⟩ := (SpatialFramedLink.sphereLink F).exists_isFramedClosure
    have : Fintype (TensorCat.SimpleClass C) := Fintype.ofEquiv _ TensorCat.otherSimpleClassEquiv
    have := Abelian.hasFiniteBiproducts (C := C)
    have hv (i) : v ((Equiv.ofBijective e hcl.bijective).symm (e i)) = v i :=
      congrArg v ((Equiv.ofBijective e hcl.bijective).symm_apply_apply i)
    exact ⟨n, w, e, v ∘ (Equiv.ofBijective e hcl.bijective).symm, hcl, hv, inferInstance,
      inferInstance, (key hcl hv _ _).symm⟩

variable [∀ s : SimpleClass C, HasScalarEnd_o k s.rep]

/-- Let the function `deg'` give to each class of simple objects the degree that `deg` gives to the
class of the dual.  The number `gradedValue` that the proofs give to a framed link `F` of space with
the degrees `v` on its components is the official graded evaluation of `F`, seen in the 3-sphere, in
the normalisation of the 3-manifold invariant, for every scalar `D`. -/
theorem exists_rootNormalisedEvaluation_iff (D : k)
    (hdeg : ∀ (s : SimpleClass C) (a : TensorCat.SimpleClass C),
      Nonempty ((a.outᘁ : C) ≅ s.rep) → deg' a = deg s)
    (F : SpatialFramedLink) (v : Fin F.numComponents → G) (z : k) :
    (∃ w, ReshetikhinTuraev.IsGradedEvaluation k (TensorCat.otherTwist C) deg'
        (SpatialFramedLink.sphereLink F) v w ∧
      z = FurtherTheory.rootNormalisedEvaluation k (TensorCat.otherTwist C) D
        (SpatialFramedLink.sphereLink F) w) ↔ z = gradedValue k D deg F v := by
  have hθ := TensorCat.isRibbon_otherTwist C
  have hg := TensorCat.otherGaussSumInv_eq k hθ ⟨TensorCat.IsFusion.of_otherFusionCategory k C, hθ⟩
  rw [TensorCat.toOtherRibbonCategory_otherTwist] at hg
  have hg' : gaussSumInv k C = TensorCat.gaussSum k (TensorCat.otherTwist C) (-1) := by
    convert hg
  set L := SpatialFramedLink.sphereLink F
  set B := (L.toLink.linkingMatrix L.framing).map (Int.cast : ℤ → ℝ)
  have hs : B.signature = (F.sigmaPos : ℤ) - F.sigmaNeg := by
    rw [SpatialFramedLink.sigmaPos_eq, SpatialFramedLink.sigmaNeg_eq,
      SpatialFramedLink.linkingMatrix_eq]
    rfl
  have hle : B.posInertia + B.negInertia ≤ F.numComponents :=
    (Matrix.posInertia_add_negInertia_le B).trans_eq (Fintype.card_fin _)
  have hn (w : k) : FurtherTheory.rootNormalisedEvaluation k (TensorCat.otherTwist C) D L w =
      (D ^ (F.numComponents + 1))⁻¹ *
        (gaussSumInv k C / D) ^ ((F.sigmaPos : ℤ) - F.sigmaNeg) * w := by
    rw [FurtherTheory.rootNormalisedEvaluation, ← hg', ← hs]
    refine congrArg (· * w) ?_
    rcases eq_or_ne D 0 with rfl | hD
    · have h0 : -B.signature - (F.numComponents : ℤ) - 1 ≠ 0 := by
        rw [Matrix.signature]
        omega
      rw [zero_zpow _ h0, zero_pow (Nat.succ_ne_zero _), inv_zero, mul_zero, zero_mul]
    · rw [div_zpow, show -B.signature - (F.numComponents : ℤ) - 1 =
        -B.signature - ((F.numComponents + 1 : ℕ) : ℤ) by push_cast; ring, zpow_sub₀ hD,
        zpow_natCast, zpow_neg]
      ring
  refine ⟨?_, fun h => ⟨_, (isGradedEvaluation_iff hdeg F v _).2 rfl, h.trans (hn _).symm⟩⟩
  rintro ⟨w, hw, rfl⟩
  rw [hn, (isGradedEvaluation_iff hdeg F v w).1 hw, gradedValue]

end Published2.Links.SpinModular

end
