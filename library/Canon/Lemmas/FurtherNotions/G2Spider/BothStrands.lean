/-
The functor on G2 webs of both kinds of strands.
-/
import Canon.Lemmas.FurtherNotions.G2Spider.DoubleProjection
import Canon.Lemmas.FurtherNotions.G2Spider.Writing
import Canon.Lemmas.Skein.Spider.G2.Interpretation

/-!
# The functor on webs of both kinds of strands

Webs of both kinds of strands are written by webs of single strands, a double strand by two single
ones with an idempotent.  The idempotent projects onto the fourteen-dimensional module, so the
functor on single strands extends to all webs.

* `FurtherNotions.G2Spider.writing`: the substitution with the direct summands.
* `FurtherNotions.G2Spider.bothInterpretation`: the functor, a `SpiderFunctor` on all webs.
-/

open CategoryTheory MonoidalCategory QuantumGroup PresentedBicategory

namespace FurtherNotions.G2Spider

open Skein Skein.G2 Skein.PlanarWebSignature WrittenWebs
open FurtherTheory.G2Spider (idem idem_mem Inverses expandStrand expandWord retract retract_whisk
  retract_mem retractPiece proj nestedAbove besideAbove)

noncomputable section

variable {K : Type} [Field K] {q : Kˣ} [hq : Fact (∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1)] {a b k : K}
  (h : Inverses q a b k)

/-- Webs of both kinds of strands written by webs of single strands. -/
def writing : Writing (realization q) signature where
  word := expandStrand
  sub := retract q a b k
  sub_whisk := retract_whisk q a b k
  obj := strandRep q signature
  incl
    | Strand.single => (ρ_ (QuantumGroup.G2Fundamental.V q)).inv
    | Strand.double => (exists_double_summand h).choose
  proj
    | Strand.single => (ρ_ (QuantumGroup.G2Fundamental.V q)).hom
    | Strand.double => (exists_double_summand h).choose_spec.choose
  incl_proj
    | Strand.single => Iso.inv_hom_id _
    | Strand.double => (exists_double_summand h).choose_spec.choose_spec.1

omit hq in
/-- A product of two retractions, read one after the other. -/
theorem conj_tensorHom {C : Type*} [Category* C] [MonoidalCategory C] {X X' Y Y' Z : C}
    (e : X ⊗ Y ≅ Z) (p : X ⟶ X') (i : X' ⟶ X) (p' : Y ⟶ Y') (i' : Y' ⟶ Y) :
    (e.inv ≫ (p ≫ i) ▷ Y ≫ e.hom) ≫ e.inv ≫ X ◁ (p' ≫ i') ≫ e.hom =
      (e.inv ≫ (p ⊗ₘ p')) ≫ (i ⊗ₘ i') ≫ e.hom := by
  simp only [Category.assoc, Iso.hom_inv_id_assoc, tensorHom_comp_tensorHom_assoc]
  rw [tensorHom_def, Category.assoc]

/-- The projection along a word is the idempotent of the word. -/
theorem realizes_proj : ∀ x : List Strand, (realization q).Realizes (proj a b k x)
    ((writing h).projWord x ≫ (writing h).inclWord x)
  | [] => StrandRealization.realizes_id []
  | c :: x => by
    have h₁ : (realization q).Realizes (bif c then idem a b k 0 0 else 1)
        ((writing h).proj c ≫ (writing h).incl c) := by
      cases c
      · exact (Iso.hom_inv_id (ρ_ (QuantumGroup.G2Fundamental.V q))).symm ▸
          StrandRealization.realizes_id (strands 1)
      · exact (exists_double_summand h).choose_spec.choose_spec.2
    exact conj_tensorHom (tensorWordAppend (realization q).obj (expandStrand c) (expandWord x))
      ((writing h).proj c) ((writing h).incl c) ((writing h).projWord x) ((writing h).inclWord x) ▸
        (h₁.whiskerRight (expandWord x)).comp ((realizes_proj x).whiskerLeft (expandStrand c))

/-- The idempotent of a word fixes the tensor product along the word. -/
theorem stateOp_proj (x : List Strand) (w : (tensorWord (writing h).obj x).V) :
    stateOp (model q).loc (proj a b k x) ((writing h).coord x w) = (writing h).coord x w :=
  (realizes_proj h x (((writing h).inclWord x).1 w)).symm.trans
    (congrArg ((writing h).coord x) (LinearMap.congr_fun
      (congrArg Subtype.val ((writing h).inclWord_projWord x)) w))

/-- Every combination of webs is realized. -/
theorem exists_realizes {x y : List Strand} {m : signature.Diagram K} (hm : m ∈ webSpan K x y) :
    ∃ φ : tensorWord (writing h).obj x ⟶ tensorWord (writing h).obj y,
      (writing h).Realizes m φ := by
  obtain ⟨ψ, hψ⟩ := StrandRealization.exists_realizes (R := realization q)
    (exists_realizes_piece q) (retract_mem q a b k hm)
  refine ⟨(writing h).inclWord x ≫ ψ ≫ (writing h).projWord y, fun w => ?_⟩
  have e := stateOp_ideal q (h.natural hm).sub_mem ((writing h).coord_mem x w)
  rw [map_sub, LinearMap.sub_apply, sub_eq_zero, stateOp_mul, stateOp_mul, LinearMap.comp_apply,
    LinearMap.comp_apply, stateOp_proj] at e
  exact (realizes_proj h y _).trans ((congrArg _ (hψ _)).trans e.symm)

/-- What vanishes among webs acts by zero. -/
theorem stateOp_sub_eq_zero {x y : List Strand} {m : signature.Diagram K}
    (hm : m ∈ ideal K (fun _ _ => ()) (fun _ => ()) Piece.dom Piece.cod
      (PlanarWebCategory.allRelations (relations q)) () x y)
    (w : (tensorWord (writing h).obj x).V) :
    stateOp (model q).loc ((writing h).sub m) ((writing h).coord x w) = 0 := by
  have e := stateOp_ideal q (h.retract_relSpan (PlanarWebCategory.relSpan_mono
    (FurtherTheory.G2Spider.relations_le_faceRelations q) x y hm)) ((writing h).coord_mem x w)
  rwa [stateOp_mul, LinearMap.comp_apply, stateOp_proj] at e

/-- Combinations of webs that are equal in the spider act alike. -/
theorem stateOp_eq_of_diagEq {x y : List singleSignature.Colour} {m m' : singleSignature.Diagram K}
    (e : PlanarWebCategory.DiagEq (singleRelations q) x y m m') {w : List Label →₀ K}
    (hw : w ∈ Finsupp.supported K K ((model q).states x)) :
    stateOp (model q).loc m w = stateOp (model q).loc m' w := by
  have e' := stateOp_ideal q e.sub_mem hw
  rwa [map_sub, LinearMap.sub_apply, sub_eq_zero] at e'

include h in
/-- The single strands that stand for a vertex do not act by zero. -/
theorem stateOp_vertex_ne_zero (i : signature.Vertex) :
    stateOp (model q).loc (retractPiece q a b k (.vertex i)) (Finsupp.single [] 1) ≠ 0 := by
  have hnil : (Finsupp.single [] 1 : List Label →₀ K) ∈
      Finsupp.supported K K ((model q).states (strands 0)) :=
    Finsupp.single_mem_supported K 1 ((mem_states_iff q).2 rfl)
  have h02 : stateOp (model q).loc (sliceDiagram 0 nestedAbove * idem a b k 0 2)
      (Finsupp.single [] 1) ≠ 0 := fun h0 => by
    have e := stateOp_eq_of_diagEq h.idem_closed hnil
    rw [stateOp_mul, LinearMap.comp_apply, h0, map_zero, map_smul, stateOp_one,
      LinearMap.smul_apply, LinearMap.id_apply, eq_comm, smul_eq_zero] at e
    exact e.elim (right_ne_zero_of_mul (doubleLoop_scalar_ne_zero q)) (by simp)
  rcases i with _ | i
  · intro h0
    have h1 := congrArg (fun v : List Label →₀ K => v [6, 3, 0])
      ((stateOp_piece q (.vertex ()) []).symm.trans h0)
    simp [vec_apply, pieceList, vertexList, B2.Mono.eval_mk] at h1
    exact qInt_two_ne_zero q h1
  · fin_cases i
    · exact fun h0 => h02 ((stateOp_eq_of_diagEq
        (FurtherTheory.G2Spider.arcsAbove_idem a b k) hnil).trans h0)
    · intro h0
      refine h02 ((stateOp_eq_of_diagEq (FurtherTheory.G2Spider.turn_middle a b k)
        hnil).symm.trans ?_)
      rw [stateOp_mul, stateOp_mul, LinearMap.comp_apply, LinearMap.comp_apply]
      have hcup := (model q).stateOp_mem (sliceDiagram_mem (K := K) (n := 0) (m := 2)
        (l := [(0, .cup ())]) rfl) hnil
      refine (congrArg _ (map_eq_of_forall_single _ 0 (fun s hs => ?_) hcup)).trans (map_zero _)
      obtain ⟨i, j, rfl⟩ := List.length_eq_two.1 ((mem_states_iff q).1 hs)
      have e := LinearMap.congr_fun (stateOp_whisk_comp_embed (model q).loc (strands 1) (strands 1)
        (pre := [i]) (post := [j]) rfl rfl
        (sliceDiagram 0 besideAbove * idem a b k 1 1)) (Finsupp.single [] 1)
      rw [LinearMap.comp_apply, LinearMap.comp_apply, embed_single] at e
      exact e.trans ((congrArg _ h0).trans (map_zero _))
    · exact h02

/-- The functor on webs of both kinds of strands. -/
def bothFunctor : PlanarWebCategory signature (relations q) ⥤
    Hopf.FDRep K (Uq K q (RootDatum.rootLattice CartanDatum.typeG2)) :=
  (writing h).functor (exists_realizes h) fun hm => stateOp_sub_eq_zero h hm

/-- The functor does not kill a vertex. -/
theorem map_vertex_ne_zero (i : signature.Vertex) :
    (bothFunctor h).map (PlanarWebCategory.vertex (relations q) i) ≠ 0 := by
  intro h0
  have hm : (layer K [] (.vertex i) [] : signature.Diagram K) ∈ webSpan K [] (signature.legs i) :=
    ι_mem_cells ⟨rfl, rfl, by simp [Piece.dom], by simp [isDiag_nil_iff, Piece.cod]⟩
  have e : PlanarWebCategory.vertex (relations q) i = PlanarWebCategory.homMk
      (s := (⟨[]⟩ : PlanarWebCategory signature (relations q))) (t := ⟨signature.legs i⟩) _ hm := by
    rw [PlanarWebCategory.vertex, PlanarWebCategory.eqToHom_eq_homMk]
    exact Hom₂.mk_congr (mul_one _)
  have h1 := (writing h).realizes_map (exists_realizes h) (fun hm => stateOp_sub_eq_zero h hm)
    (X := ⟨[]⟩) (Y := ⟨signature.legs i⟩) hm (1 : K)
  have hw : (writing h).sub (layer K [] (.vertex i) []) = retractPiece q a b k (.vertex i) := by
    change retract q a b k (layer K [] (.vertex i) []) = _
    simp [retract, layer, expandWord]
  refine stateOp_vertex_ne_zero h i (Eq.symm ?_)
  rw [hw] at h1
  refine Eq.trans ?_ h1
  refine Eq.symm ((congrArg (fun f => (writing h).coord (signature.legs i) (f.1 (1 : K)))
    (e ▸ h0)).trans (map_zero _))

/-- The interpretation of the webs of both kinds of strands. -/
def bothInterpretation : SpiderFunctor q signature where
  functor := bothFunctor h
  monoidal := (writing h).functorMonoidal ..
  additive := (writing h).functor_additive ..
  linear := (writing h).functor_linear ..
  strandIso c := ρ_ (strandRep q signature c)
  map_vertex_ne_zero := map_vertex_ne_zero h _

end

end FurtherNotions.G2Spider
