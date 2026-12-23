/-
Over a commutative ring: associativity of the product of separated links.
-/
import Canon.Lemmas.KhovanovStudies.LasagnaAlgebra.Proofs.LinkAssoc
import Canon.Lemmas.KhovanovStudies.RingMachine.Proofs.Mirror.TranslatedBeside
import Canon.Lemmas.KhovanovStudies.RingMachine.Theory.Ball.HalfTurn
import Canon.Lemmas.KhovanovStudies.RingMachine.Proofs.Product.Mul

/-!
# Over a commutative ring: associativity of the product of separated links

The statements of
`Canon.Lemmas.KhovanovStudies.LasagnaAlgebra.Proofs.LinkAssoc`
for theories with coefficients in a commutative ring.

Route: the proofs given there for a field, unchanged.

## Main definitions and results

* `splitMul_assoc_redraw`: **Split products of three drawn links in strips**, read in another
  drawing of the union.
* `linkMap_sideMul_assoc`: **The product of separated links is associative.**
-/

open Knot Set Filter GlFoam FoamCat Lasagna.GlTwo FloerLinks FloerLinks.Ball
open FurtherProofs.LasagnaAlgebra
open FurtherProofs.SplitProduct (Beside IsBeside exists_isBeside exists_beside splitMul
  movieMap_splitMul_redraw isMovieMap_translated)
open scoped Manifold ContDiff Topology

noncomputable section

open Lasagna KhovanovStudies.LasagnaAlgebra

namespace KhovanovStudies.RingMachine

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N : ℕ} {k : Type} [CommRing k]

set_option maxHeartbeats 1600000 in
-- the instances of modules of homology are long to compare
/-- **Split products of three drawn links in strips**, read in another drawing of the union. -/
theorem splitMul_assoc_redraw (hone : HasOneMovieMap N k) {X₁ X₂ X₁₂ X₃ W U Z : DrawnLink}
    {w : ℝ} (h₀ : IsBeside X₁ X₂ X₁₂) (h₁ : IsBeside (translatedLink X₁₂ (-w, 0)) X₃ W)
    (h' : IsBeside (translatedLink X₂ (-w, 0)) X₃ U) (hw : 0 ≤ w)
    (hs : IsStripSpanned N X₂.diagram w) (h₂ : IsBeside X₁ (translatedLink U (w, 0)) Z)
    {I : LinkCobordism W.link Z.link} (hI : (LinkCobordism.cylinder W.link).SameFrames I)
    {m : KhR N k (translatedLink W (w, 0)).diagram →ₗ[k] KhR N k Z.diagram}
    (hm : IsMovieMap N k (translatedLink W (w, 0)) Z I m) (a : KhR N k X₁.diagram)
    (b : KhR N k X₂.diagram) (c : KhR N k X₃.diagram) :
    m (((shiftPlane (w, 0)).movedMap N W.diagram).homologyMap k (splitMul N k h₁.sideBySide
        (((shiftPlane (-w, 0)).movedMap N X₁₂.diagram).homologyMap k
          (splitMul N k h₀.sideBySide a b)) c)) =
      splitMul N k h₂.sideBySide a (((shiftPlane (w, 0)).movedMap N U.diagram).homologyMap k
        (splitMul N k h'.sideBySide
          (((shiftPlane (-w, 0)).movedMap N X₂.diagram).homologyMap k b) c)) := by
  have hreg := isBeside_regroup (w := w) h₀ h₁ h' hw
  refine (congrArg m (splitMul_assoc_shift k X₁.uncoloured X₂.uncoloured X₁₂.uncoloured
    X₃.uncoloured W.uncoloured U.uncoloured h₀.sideBySide h₁.sideBySide h'.sideBySide
    hreg.sideBySide hw hs a b c)).trans ?_
  exact movieMap_splitMul_redraw hone hreg h₂ (LinkCobordism.SameFrames.refl _)
    (LinkCobordism.SameFrames.refl _) hI (isMovieMap_cylinder k _) (isMovieMap_cylinder k _) hm _ _

variable (hone : HasOneMovieMap N k) (hD : HasMovieDegree N k)
  (hM : HasLinkMaps N k) (hμ : IsMovieNatural (diagramMul N k))

set_option maxHeartbeats 1600000 in
-- the pictures and their translations unfold slowly
include hM hμ in
/-- **The product of separated links is associative.** -/
theorem linkMap_sideMul_assoc {L K M : SpaceLink} (hLK : IsSeparated L K) (hKM : IsSeparated K M)
    (h₁ : IsSeparated (L.join K hLK) M) (h₂ : IsSeparated L (K.join M hKM))
    {C : LinkCobordism ((L.join K hLK).join M h₁).2 (L.join (K.join M hKM) h₂).2}
    (hC : IsProductOver C) (x : LinkKhR N k L.2) (y : LinkKhR N k K.2) (z : LinkKhR N k M.2) :
    linkMap hM C (sideMul hone hD h₁ (sideMul hone hD hLK x y) z) =
      sideMul hone hD h₂ x (sideMul hone hD hKM y z) := by
  obtain ⟨c₁, hLKc, hMc⟩ := id h₁
  obtain ⟨c₂, hLc, hKMc⟩ := id h₂
  simp only [SpaceLink.mem_carrier_join] at hLKc hKMc
  set P := min c₁ c₂
  set Q := max c₁ c₂
  have hPQ : P ≤ Q := min_le_max
  obtain ⟨PL, hPL, hPLc⟩ := exists_linkPicture_mem L.2
    (isOpen_lt (f := fun x : R3 => x 0) (by fun_prop) (continuous_const (y := P)))
    fun x hx => lt_min (hLKc x (Or.inl hx)) (hLc x hx)
  obtain ⟨PK, hPK, hPKc⟩ := exists_linkPicture_mem K.2
    ((isOpen_lt (continuous_const (y := P)) (g := fun x : R3 => x 0) (by fun_prop)).inter
      (isOpen_lt (f := fun x : R3 => x 0) (by fun_prop) (continuous_const (y := Q))))
    fun x hx => ⟨(min_le_right _ _).trans_lt (hKMc x (Or.inl hx)),
      (hLKc x (Or.inr hx)).trans_le (le_max_left _ _)⟩
  obtain ⟨PM, hPM, hPMc⟩ := exists_linkPicture_mem M.2
    (isOpen_lt (continuous_const (y := Q)) (g := fun x : R3 => x 0) (by fun_prop))
    fun x hx => max_lt (hMc x hx) (hKMc x (Or.inr hx))
  obtain ⟨u, hu⟩ := exists_tail_lt PL.target
  obtain ⟨v, hv⟩ := exists_tail_gt PK.target
  obtain ⟨v', hv'⟩ := exists_tail_gt PM.target
  set PL' := translatedPicture PL u
  set PK' := translatedPicture PK v
  set PM' := translatedPicture PM v'
  -- the width of the middle strip
  obtain ⟨w, hw, hs, hKw⟩ : ∃ w : ℝ, 0 ≤ w ∧ IsStripSpanned N PK'.target.diagram w ∧
      ∀ e, (PK'.target.diagram.tail e).1 < w :=
    ((eventually_ge_atTop (0 : ℝ)).and ((eventually_isStripSpanned N hv).and
      (eventually_all.2 fun e => eventually_gt_atTop _))).exists
  -- the first two
  obtain ⟨W₀, hb₀, hu₀, ht₀, hvL₀, hvK₀⟩ := exists_whole_velocity hLK PL' PK' hPLc
    (fun p hp => (hPKc p hp).1) hu hv hPL hPK
  let σ₀ : SplitPictures hLK P P := ⟨PL', PK', W₀, hb₀, hu₀, hPLc, fun p hp => (hPKc p hp).1⟩
  obtain ⟨B₀⟩ := exists_beside hb₀.sideBySide PL'.target.uncoloured PK'.target.uncoloured
    W₀.target.uncoloured
  -- with the third
  set W₀' := translatedPicture W₀ (-w, 0)
  have hW₀c : ∀ p ∈ W₀'.track.carrier, p.1 0 < Q := fun p hp => by
    rcases (hu₀.1 ▸ hp : p ∈ PL'.track.carrier ∪ PK'.track.carrier) with h | h
    · exact (hPLc p h).trans_le hPQ
    · exact (hPKc p h).2
  have hW₀t : ∀ e, (W₀'.target.diagram.tail e).1 < 0 := fun e => by
    show ((shiftPlane (-w, 0)).map (W₀.target.diagram.tail e)).1 < 0
    obtain ⟨s, rfl⟩ := B₀.edge.surjective e
    rw [B₀.tail_eq, shiftPlane_apply]
    rcases s with s | s
    · show -w + (PL'.target.diagram.tail s).1 < 0
      linarith [(B₀.left s).1]
    · show -w + (PK'.target.diagram.tail s).1 < 0
      linarith [hKw s]
  obtain ⟨W₁, hb₁, hu₁, ht₁, hvL₁, hvM₁⟩ := exists_whole_velocity h₁ W₀' PM' hW₀c hPMc hW₀t hv'
    ht₀ hPM
  let σ₁ : SplitPictures h₁ Q Q := ⟨W₀', PM', W₁, hb₁, hu₁, hW₀c, hPMc⟩
  -- the last two
  set PK'' := translatedPicture PK' (-w, 0)
  have hPK''t : ∀ e, (PK''.target.diagram.tail e).1 < 0 := fun e => by
    show -w + (PK'.target.diagram.tail e).1 < 0
    linarith [hKw e]
  obtain ⟨V, hb', hu', ht', hvK', hvM'⟩ := exists_whole_velocity hKM PK'' PM'
    (fun p hp => (hPKc p hp).2) hPMc hPK''t hv' hPK hPM
  let σ' : SplitPictures hKM Q Q :=
    ⟨PK'', PM', V, hb', hu', fun p hp => (hPKc p hp).2, hPMc⟩
  -- with the first
  set V' := translatedPicture V (w, 0)
  have hreg : IsBeside PL'.target V'.target (translatedPicture W₁ (w, 0)).target :=
    isBeside_regroup (w := w) hb₀ hb₁ hb' hw
  have hV'c : ∀ p ∈ V'.track.carrier, P < p.1 0 := fun p hp => by
    rcases (hu'.1 ▸ hp : p ∈ PK''.track.carrier ∪ PM'.track.carrier) with h | h
    · exact (hPKc p h).1
    · exact hPQ.trans_lt (hPMc p h)
  obtain ⟨W₂, hb₂, hu₂, -, hvL₂, hvV₂⟩ := exists_whole_velocity h₂ PL' V' hPLc hV'c hu
    hreg.sideBySide.2.1 hPL ht'
  let σ₂ : SplitPictures h₂ P P := ⟨PL', V', W₂, hb₂, hu₂, hPLc, hV'c⟩
  -- the product between the two unions
  have hc : W₁.target.link.carrier = W₂.target.link.carrier :=
    hreg.carrier_eq.trans hb₂.carrier_eq.symm
  have hvel : ∀ r, W₁.target.link.velocityAt r = W₂.target.link.velocityAt r := by
    refine velocityAt_eq_of_forall_mem hc fun r hr => ?_
    rw [hb₁.carrier_eq] at hr
    rcases hr with hr | hr
    · rw [hvL₁ r hr]
      rcases (hb₀.carrier_eq ▸ hr : r ∈ PL'.target.link.carrier ∪ PK'.target.link.carrier)
        with hr | hr
      · exact (hvL₀ r hr).trans (hvL₂ r hr).symm
      · refine (hvK₀ r hr).trans (((hvV₂ r ?_).trans (hvK' r hr)).symm)
        exact hb'.carrier_eq ▸ Or.inl hr
    · exact (hvM₁ r hr).trans (((hvV₂ r (hb'.carrier_eq ▸ Or.inr hr)).trans (hvM' r hr)).symm)
  let I : LinkCobordism W₁.target.link W₂.target.link := LinkCobordism.cylinderTo _ _ hc hvel
  have hI : (LinkCobordism.cylinder W₁.target.link).SameFrames I := fun _ _ _ => Iff.rfl
  obtain ⟨m, hm, -⟩ := hone (translatedPicture W₁ (w, 0)).target W₂.target I
  have hcar : W₂.track.carrier = W₁.track.carrier := by
    rw [hu₂.1, hu₁.1]
    show PL'.track.carrier ∪ V.track.carrier = W₀.track.carrier ∪ PM'.track.carrier
    rw [hu₀.1, hu'.1, union_assoc]
    rfl
  have hiso : (W₁.track.stack I).IsotopicB (C.stack W₂.track) :=
    (isotopicB_product_stack ht₁ hC hcar fun _ _ => Iff.rfl).symm
  refine FloerLinks.Ball.eval_injective hone W₂ ?_
  rw [eval_sideMul hone hD hμ hM h₂ le_rfl σ₂,
    ← isKhRMap_linkMap hM C _ (translatedPicture W₁ (w, 0)) W₂ _ m hm hiso,
    eval_translatedPicture hM W₁, eval_translatedPicture hM V,
    eval_sideMul hone hD hμ hM h₁ le_rfl σ₁, eval_sideMul hone hD hμ hM hKM le_rfl σ',
    eval_translatedPicture hM W₀, eval_translatedPicture hM PK',
    eval_sideMul hone hD hμ hM hLK le_rfl σ₀]
  exact splitMul_assoc_redraw hone hb₀ hb₁ hb' hw hs hb₂ hI hm _ _ _

end KhovanovStudies.RingMachine

end
