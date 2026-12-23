/-
The values of framed links of space in weighted colours are the official values of framed links
coloured by linear combinations.
-/
import Canon.Bridge.Proofs.SpinModular.Link.ClosureValue
import Canon.Bridge.Proofs.TensorCat.RibbonCategory
import Canon.Lemmas.Links2.Proofs.Knot.NamedIsotopy
import Canon.Lemmas.Links2.Proofs.Knot.SpatialFramedLink
import Canon.Published2.LinkCombination

/-!
# Framed links in weighted colours

In the proofs a framed link of `ℝ³` whose components carry formal combinations of colours has the
value `Canon.RibbonValue.weightedValue`, that of the ribbon graph with these loops.  The official
`Published2.LinkCombination.IsValue` reads a framed link of the 3-sphere as the closure of a braid
word.  The two agree for all ribbon categories, all finite families of colours and all framed links
that correspond under the stereographic projection.  The strands of a closed braid run in opposite
directions in the two versions, so the colours of the one are the duals of those of the other.

## Main results

* `Published2.Links.ReshetikhinTuraev.isValue_iff_eq_weightedValue`: the two values agree, for a
  ribbon category of the proofs.
* `Published2.Links.ReshetikhinTuraev.isValue_iff`: the same for an official ribbon structure.
-/

open CategoryTheory MonoidalCategory Limits
open scoped Manifold
open Canon (SpatialFramedLink RibbonCategory HasScalarEnd_o catTrace tensorList endObject)
open Canon.BraidGroup (ofWord IsLabelledClosure)
open Canon.SlicedTangle (dualEnds)
open Canon.BraidLine Canon.BraidWord Canon.CableFormula
open ReshetikhinTuraev (Component)

universe w v u

namespace Published2.Links.ReshetikhinTuraev

variable {F : SpatialFramedLink} {n : ℕ}
  {L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) F.numComponents}

/-- If a framed closure of a word corresponds to a framed link of space, then this one is a labelled
closure of the braid of the word. -/
private theorem exists_isLabelledClosure {w : List (Fin (n - 1) × Bool)}
    {e : Fin F.numComponents → Component w} (h : Braid.IsFramedClosure w L e)
    (hL : L.toLink.IsotopicB (SpatialFramedLink.sphereLink F).toLink)
    (hfr : L.framing = F.framingNumber) :
    ∃ g : Fin n → Fin F.numComponents,
      IsLabelledClosure (ofWord w) F g ∧ ∀ p, e (g p) = Component.mk w p := by
  obtain ⟨L₀, v, hv, g, hiso, ⟨w', hw', l, hl, strand, e', hs, hlab, he⟩, heg, hnum⟩ :=
    h.exists_isLabelledClosure
  have hL₀ : L₀.IsotopicB (Knot.Link.ofPeriodOne F.toLink (Equiv.refl _)) :=
    Knot.Link.isotopic_of_isotopic_toSphere (hiso.symm.trans hL)
  have hP : Knot.Link.ofPeriodOne L₀.toPeriodOne (Equiv.refl _) = L₀ :=
    Knot.Link.ofPeriodOne_toPeriodOne L₀
  obtain ⟨E, ψ, r, H, hE⟩ :=
    (NamedIsotopy.isIsotopicMatching_iff (M := L₀.toPeriodOne) (M' := F.toLink) (Equiv.refl _)
      (Equiv.refl _)).2 (NamedIsotopy.orderedLinkAmbientIsotopic_iff_isotopicB.2 (hP.symm ▸ hL₀))
  have hE' : ∀ i, E i = i := hE
  have hvia := SpatialFramedLink.isIsotopicVia_of_framingNumber_eq
    (F := ⟨L₀.toPeriodOne, v, hv⟩) (G := F) E ψ r H fun i =>
      (congrArg F.framingNumber (hE' i)).trans ((congrFun hfr i).symm.trans (hnum i).symm)
  refine ⟨g, ⟨w', hw', l, hl, strand, e'.trans E, hs, ?_, he.trans hvia⟩, heg⟩
  convert hlab using 1
  exact funext fun p => congrArg e'.symm (E.symm_apply_eq.2 (hE' (g p)).symm)

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C] [BraidedCategory C]
  [HasScalarEnd_o k (𝟙_ C)] {J : Type*} {V : J → C} [HasBiproduct V]

section Ribbon

variable [RibbonCategory C]

/-- The coloured trace of a word is the value of every labelled closure of its braid in colours
whose duals are those of the word. -/
private theorem colouredTrace_eq_value {w : List (Fin (n + 1 - 1) × Bool)}
    {g : Fin (n + 1) → Fin F.numComponents} (hF : IsLabelledClosure (ofWord w) F g)
    (col : Fin F.numComponents → J) (Y : Fin F.numComponents → C)
    (e : ∀ i, V (col i) ≅ ((Y i)ᘁ : C)) {c : Component w → J}
    (hcol : ∀ p, c (Component.mk w p) = col (g p)) :
    TensorCat.endScalar k (ReshetikhinTuraev.braidClosureValue.colouredTrace
        (TensorCat.otherTwist C) V w c) =
      Canon.RibbonValue.value k (Canon.RibbonValue.withLoops (Canon.RibbonValue.emptyGraph C)
        F.toFramedLink Y (Canon.RibbonValue.disjoint_emptyGraph _)) := by
  obtain ⟨u, hu, hc, hd⟩ := hF.exists_isNumberedDiagram
  rw [Canon.RibbonValue.value_loops_eq_eval F hd Y, eval_closeUp_cutClosure,
    ReshetikhinTuraev.braidClosureValue.colouredTrace, ReshetikhinTuraev.endScalar_eq_other]
  refine congrArg (Canon.endScalar k) (Eq.symm ?_)
  have hcongr : ∀ {α : Type} (f : α → C) {L L' : List α} {v v' : List (ℕ × Bool)} (_ : L = L')
      (_ : v = v') (e : top L v = L) (e' : top L' v' = L'),
      catTrace (act f L v ≫ eqToHom (congrArg (tensorList f) e)) =
        catTrace (act f L' v' ≫ eqToHom (congrArg (tensorList f) e')) := by
    rintro α f L _ v _ rfl rfl e e'
    rfl
  have hlen : (upEnds (g ∘ Fin.rev)).length = n + 1 := by rw [upEnds_eq_ofFn, List.length_ofFn]
  have hdual : dualEnds (upEnds (g ∘ Fin.rev)) = (List.ofFn g).map fun j => (j, false) :=
    (dualEnds_upEnds _).trans (by simp [Function.comp_assoc, Fin.rev_involutive.comp_self])
  have hm : mirrorLetters (upEnds (g ∘ Fin.rev)).length (natLetters (u.map (Prod.map Fin.rev id) :
      Canon.BraidWord (n + 1))) = natLetters u.reverse := by
    rw [hlen, mirrorLetters_natLetters_map_rev]
  have htop : top (List.ofFn g) (natLetters u.reverse) = List.ofFn g :=
    top_natLetters_reverse_eq hc
  have ht (b : Bool) : top ((List.ofFn g).map fun j => (j, b)) (natLetters u.reverse) =
      (List.ofFn g).map fun j => (j, b) := by rw [top_map, htop]
  have hup : top (upEnds g) (natLetters u.reverse) = upEnds g := by rw [upEnds_eq_map, ht]
  have hd' := (congrArg₂ top hdual hm).trans ((ht false).trans hdual.symm)
  let Y' : Fin F.numComponents → C := fun i => (Y i)ᘁ
  calc
    _ = catTrace (act (endObject Y) ((List.ofFn g).map fun j => (j, false))
          (natLetters u.reverse) ≫ eqToHom (congrArg (tensorList (endObject Y)) (ht false))) :=
      (catTrace_act_mirror Y _ _ (fun x hx => by
        have := add_two_le_of_mem_natLetters hx
        omega) ((top_natLetters _ _).trans (congrArg upEnds hc)) hd').symm.trans
          (hcongr _ hdual hm hd' (ht false))
    _ = catTrace (act (endObject Y') (upEnds g) (natLetters u.reverse) ≫
        eqToHom (congrArg (tensorList (endObject Y')) hup)) :=
      (catTrace_act_relabel (endObject Y) (fun j => (j, false)) htop (ht false)).trans
        ((catTrace_act_relabel (endObject Y') (fun j => (j, true)) htop (ht true)).symm.trans
          (hcongr _ (upEnds_eq_map g).symm rfl (ht true) hup))
    _ = TensorCat.ribbonTrace (TensorCat.otherTwist C) _ := rfl
    _ = _ := by
      have h : (fun p => biproduct.π V (c (Component.mk w p)) ≫
          biproduct.ι V (c (Component.mk w p))) =
            fun p => biproduct.π V (col (g p)) ≫ biproduct.ι V (col (g p)) :=
        funext fun p => by rw [hcol]
      rw [h, ReshetikhinTuraev.ribbonTrace_act_upEnds _ Y' (⨁ V)
        (fun i => (e i).inv ≫ biproduct.ι V (col i)) (fun i => biproduct.π V (col i) ≫ (e i).hom)
        (fun i => by simp) g u.reverse hup, List.reverse_reverse,
        Canon.SpinModular.rep_mk_eq_of_ofWord_eq _ hu]
      simp

variable [Fintype J]

/-- The weighted sum of the coloured traces of a word is the weighted value of every framed link
of space that corresponds to a framed closure of the word, in the dual colours. -/
private theorem sum_colouredTrace_eq_weightedValue {w : List (Fin (n - 1) × Bool)}
    {e : Fin F.numComponents → Component w} (h : Braid.IsFramedClosure w L e)
    (hL : L.toLink.IsotopicB (SpatialFramedLink.sphereLink F).toLink)
    (hfr : L.framing = F.framingNumber) (c : Fin F.numComponents → J → k) :
    ∑ col : Component w → J, (∏ i, c i (col (e i))) * TensorCat.endScalar k
        (ReshetikhinTuraev.braidClosureValue.colouredTrace (TensorCat.otherTwist C) V w col) =
      Canon.RibbonValue.weightedValue k F (fun j => ((V j)ᘁ : C)) c := by
  classical
  obtain ⟨g, hg, heg⟩ := exists_isLabelledClosure h hL hfr
  refine Eq.trans ?_ (Canon.RibbonValue.valueWithLoops_of_disjoint
    (Canon.RibbonValue.disjoint_emptyGraph F.toFramedLink) _ _).symm
  refine Fintype.sum_equiv ((Equiv.ofBijective e h.bijective).symm.arrowCongr (Equiv.refl J)) _ _
    fun col => congrArg _ ?_
  rcases n with _ | n
  · have hF : IsEmpty (Fin F.numComponents) :=
      ⟨fun i => Quotient.inductionOn (e i) fun p => p.elim0⟩
    obtain rfl : w = [] := List.eq_nil_iff_forall_not_mem.2 fun a _ => a.1.elim0
    obtain ⟨⟨_ | ⟨⟨_, a, _⟩, _⟩, _⟩, hd⟩ := F.exists_isNumberedDiagram
    · refine Eq.trans ?_ (Canon.RibbonValue.value_loops_eq_eval F hd _).symm
      have h1 : FreeGroup.mk ([] : List (Fin (0 - 1) × Bool)) = 1 := rfl
      rw [ReshetikhinTuraev.braidClosureValue.colouredTrace, ReshetikhinTuraev.endScalar_eq_other,
        h1, map_one, map_one]
      refine congrArg (Canon.endScalar k) ?_
      show catTrace (𝟙 (𝟙_ C) ≫ 𝟙 (𝟙_ C)) = 𝟙 (𝟙_ C)
      rw [Category.comp_id]
      exact (Canon.catTrace_id _).trans Canon.catDim_unit
    · cases a with
      | coupon a => exact a.elim
      | crossing a | cup a | cap a => exact hF.elim a.1
  · exact colouredTrace_eq_value hg (col ∘ e) _ (fun i => Canon.PivotalCategory.pivotalIso _)
      fun p => congrArg col (heg p).symm

/-- **Values of coloured links.**  Let the framed link `L` of the 3-sphere be the stereographic
projection of the framed link `F` of space, up to isotopy and with the same framing numbers.  The
official value of `L`, whose component `i` is coloured by the linear combination
`∑ j, c i j • V j`, is the weighted value of `F` with the coefficients `c` and the dual colours. -/
theorem isValue_iff_eq_weightedValue
    (hL : L.toLink.IsotopicB (SpatialFramedLink.sphereLink F).toLink)
    (hfr : L.framing = F.framingNumber) (c : Fin F.numComponents → J → k) (z : k) :
    LinkCombination.IsValue k (TensorCat.otherTwist C) V L c z ↔
      z = Canon.RibbonValue.weightedValue k F (fun j => ((V j)ᘁ : C)) c := by
  constructor
  · rintro ⟨-, n, w, e, h, rfl⟩
    exact sum_colouredTrace_eq_weightedValue h hL hfr c
  · rintro rfl
    obtain ⟨n, w, e, h⟩ := L.exists_isFramedClosure
    exact ⟨TensorCat.isRibbon_otherTwist C, n, w, e, h,
      (sum_colouredTrace_eq_weightedValue h hL hfr c).symm⟩

end Ribbon

/-- The official values of coloured links are the weighted values of the proofs, for every official
ribbon structure `θ`. -/
theorem isValue_iff [Fintype J] {θ : 𝟭 C ≅ 𝟭 C} (hθ : TensorCat.IsRibbon θ)
    (hL : L.toLink.IsotopicB (SpatialFramedLink.sphereLink F).toLink)
    (hfr : L.framing = F.framingNumber) (c : Fin F.numComponents → J → k) (z : k) :
    letI := TensorCat.toOtherRibbonCategory θ hθ
    LinkCombination.IsValue k θ V L c z ↔
      z = Canon.RibbonValue.weightedValue k F (fun j => ((V j)ᘁ : C)) c :=
  letI := TensorCat.toOtherRibbonCategory θ hθ
  isValue_iff_eq_weightedValue hL hfr c z

end Published2.Links.ReshetikhinTuraev
