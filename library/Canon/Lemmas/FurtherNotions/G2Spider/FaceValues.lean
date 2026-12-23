/-
Interpretations of G2 webs give the faces with double legs their values.
-/
import Canon.Lemmas.FurtherNotions.G2Fundamental.Irreducible
import Canon.Lemmas.FurtherNotions.G2Spider.Joins

/-!
# The values of the smallest faces with double legs are forced

Take a linear monoidal functor to representations of `U_q(g_2)` on G2 webs modulo the printed
relations alone, which sends a double strand to the fourteen-dimensional module and the vertex with
a double leg not to zero.  This module is irreducible, and two single strands that join and open
again are a multiple of an idempotent.  So the functor gives the two smallest faces with double legs
the values that they have in the G2 spider.

* `FurtherNotions.G2Spider.map_splitDouble_joinDouble`: a double strand that is opened and closed.
* `FurtherNotions.G2Spider.map_faceRelation`: the functor respects all relations of the G2 spider.
* `FurtherNotions.G2Spider.onSpider`: so every interpretation is a functor on the G2 spider.
-/

open CategoryTheory MonoidalCategory PresentedBicategory QuantumGroup

namespace FurtherNotions.G2Spider

open Skein Skein.G2 Skein.PlanarWebSignature Skein.PlanarWebCategory
open FurtherTheory.G2Spider (inclusion Inverses spiderInclusion toSpider)

variable {K : Type} [Field K] {q : Kˣ}

section Irreducible

variable [Fact (∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1)]
  {M N : Hopf.FDRep K (Uq K q (RootDatum.rootLattice CartanDatum.typeG2))}

/-- A non-zero homomorphism from the module of a double strand can be cancelled. -/
theorem mono_of_ne_zero {f : M ⟶ N} (e : M ≅ FurtherNotions.G2Fundamental.V₂ q) (hf : f ≠ 0) :
    Mono f := by
  let f' := e.inv ≫ f
  have hker : LinearMap.ker f'.1 = ⊥ := by
    by_contra hne
    have htop := G2Fundamental.eq_top_of_invariant q (LinearMap.ker f'.1) hne fun a x hx =>
      (LinearMap.congr_fun (f'.2 a) x).trans ((congrArg (N.ρ a) hx).trans (map_zero _))
    have h0 : f' = 0 := Hopf.FDRep.hom_ext (LinearMap.ker_eq_top.1 htop)
    exact hf (by simpa [f'] using congrArg (e.hom ≫ ·) h0)
  refine Preadditive.mono_of_cancel_zero f fun {P} g hg => ?_
  have h0 : (g ≫ e.hom) ≫ f' = 0 := by simp [f', hg]
  have h1 : g ≫ e.hom = 0 := Hopf.FDRep.hom_ext (LinearMap.ext fun x =>
    LinearMap.ker_eq_bot'.1 hker _ (LinearMap.congr_fun (congrArg Subtype.val h0) x))
  simpa using congrArg (· ≫ e.inv) h1

/-- A non-zero homomorphism to the module of a double strand can be cancelled. -/
theorem epi_of_ne_zero {f : N ⟶ M} (e : M ≅ FurtherNotions.G2Fundamental.V₂ q) (hf : f ≠ 0) :
    Epi f := by
  let f' := f ≫ e.hom
  have hrange : LinearMap.range f'.1 = ⊤ := by
    refine G2Fundamental.eq_top_of_invariant q (LinearMap.range f'.1) (fun hb => hf ?_) ?_
    · have h0 : f' = 0 := Hopf.FDRep.hom_ext (LinearMap.range_eq_bot.1 hb)
      simpa [f'] using congrArg (· ≫ e.inv) h0
    · rintro a _ ⟨x, rfl⟩
      exact ⟨N.ρ a x, LinearMap.congr_fun (f'.2 a) x⟩
  refine Preadditive.epi_of_cancel_zero f fun {P} g hg => ?_
  have h0 : f' ≫ e.inv ≫ g = 0 := by simp [f', hg]
  have h1 : e.inv ≫ g = 0 := Hopf.FDRep.hom_ext (LinearMap.ext fun x => by
    obtain ⟨y, rfl⟩ := LinearMap.range_eq_top.1 hrange x
    exact LinearMap.congr_fun (congrArg Subtype.val h0) y)
  simpa using congrArg (e.hom ≫ ·) h1

end Irreducible

/-- An equation between the values of slices holds inside further slices. -/
theorem map_ofSlices_inside {C : Type*} [Category* C] [MonoidalCategory C] [Preadditive C]
    [MonoidalPreadditive C] [Linear K C] [MonoidalLinear K C] {S : PlanarWebSignature}
    [DecidableEq S.Colour] {rel : S.Relations K} (F : PlanarWebCategory S rel ⥤ C) [F.Monoidal]
    {w t x y l r : List S.Colour} {a b p q : List S.Slice} {c : K} (ha : run x a = some y)
    (hb : run x b = some y) (e : F.map (ofSlices rel x y a) = c • F.map (ofSlices rel x y b))
    (hp : run w p = some (l ++ x ++ r)) :
    F.map (ofSlices rel w t (p ++ PlanarWebSignature.shift l.length a ++ q)) =
      c • F.map (ofSlices rel w t (p ++ PlanarWebSignature.shift l.length b ++ q)) := by
  rw [List.append_assoc, List.append_assoc, ofSlices_append hp, ofSlices_append hp,
    ofSlices_append (runs_shift ha l r), ofSlices_append (runs_shift hb l r), ← whisker_ofSlices ha,
    ← whisker_ofSlices hb]
  simp only [F.map_comp, Functor.Monoidal.map_whiskerRight, Functor.Monoidal.map_whiskerLeft, e]
  simp

open Strand

/-- The vertex in slices. -/
theorem vertex_eq_ofSlices (v : Kˣ) : PlanarWebCategory.vertex (relations v) (some 0) =
    ofSlices (relations v) [] [single, single, double] [(0, .vertex (some 0))] := by
  rw [PlanarWebCategory.vertex, PlanarWebCategory.eqToHom_eq_homMk]
  refine Eq.trans ?_ (ofSlices_eq (rel := relations v) (w := []) (t := [single, single, double])
    (a := [(0, .vertex (some 0))]) rfl).symm
  exact Hom₂.mk_congr (by simp [layerProd, layersOf, layer, Piece.dom])

/-- The join of two strands in slices. -/
theorem joinDouble_eq_ofSlices (v : Kˣ) :
    joinDouble v = ofSlices (relations v) [single, single] [double] (joinSlices 0) :=
  (ofSlices_eq (rel := relations v) (w := [single, single]) (t := [double])
    (a := joinSlices 0) rfl).symm

/-- The slices that open a double strand into two single ones. -/
def splitSlices : List signature.Slice :=
  [(0, .vertex (some 0)), (2, .cap double)]

/-- The opening of a double strand in slices. -/
theorem splitDouble_eq_ofSlices (v : Kˣ) :
    splitDouble v = ofSlices (relations v) [double] [single, single] splitSlices :=
  (ofSlices_eq (rel := relations v) (w := [double]) (t := [single, single])
    (a := splitSlices) rfl).symm

variable (F : PlanarWebCategory signature (relations q) ⥤
    Hopf.FDRep K (Uq K q (RootDatum.rootLattice CartanDatum.typeG2))) [F.Monoidal]
  (hF : F.map (PlanarWebCategory.vertex (relations q) (some 0)) ≠ 0)

section

include hF

/-- Two strands are not joined by zero. -/
theorem map_joinDouble_ne_zero : F.map (joinDouble q) ≠ 0 := by
  intro h0
  refine hF ((congrArg F.map (vertex_eq_ofSlices q)).trans ?_)
  have e₃ : ofSlices (relations q) [] [single, single, double]
      ([(0, .cup single), (1, .cup single)] ++ PlanarWebSignature.shift 2 (joinSlices 0) ++ []) =
        ofSlices (relations q) [] [single, single, double] [(0, .vertex (some 0))] :=
    ofSlices_of_script [(2, .twist (some 1)), (4, .fromLeft), (3, .fromLeft), (2, .straightLeft),
      (1, .fromLeft), (1, .twist (some 0)), (4, .straightLeft), (3, .fromLeft), (2, .fromLeft),
      (1, .straightLeft), (0, .fromLeft), (1, .straightLeft)] (by decide +kernel)
  rw [← e₃]
  exact (map_ofSlices_inside F (l := [single, single]) (r := []) (b := joinSlices 0) (c := 0) rfl
    rfl ((joinDouble_eq_ofSlices q ▸ h0).trans (zero_smul K _).symm) rfl).trans (zero_smul K _)

/-- A double strand is not opened by zero. -/
theorem map_splitDouble_ne_zero : F.map (splitDouble q) ≠ 0 := by
  intro h0
  refine hF ((congrArg F.map (vertex_eq_ofSlices q)).trans ?_)
  have e₃ : ofSlices (relations q) [] [single, single, double]
      ([(0, .cup double)] ++ PlanarWebSignature.shift 0 splitSlices ++ []) =
        ofSlices (relations q) [] [single, single, double] [(0, .vertex (some 0))] :=
    ofSlices_of_script [(0, .fromRight), (1, .straightRight)] (by decide +kernel)
  rw [← e₃]
  exact (map_ofSlices_inside F (l := []) (r := [double])
    (b := splitSlices) (c := 0) rfl rfl
    ((splitDouble_eq_ofSlices q ▸ h0).trans (zero_smul K _).symm) rfl).trans (zero_smul K _)

end

/-- Two strands that are joined and opened twice. -/
theorem joinDouble_splitDouble_comp {v : Kˣ} {a b k : K} (h : Inverses v a b k) :
    (joinDouble v ≫ splitDouble v) ≫ joinDouble v ≫ splitDouble v =
      (power v 2 + 2 + power v (-2)) • (joinDouble v ≫ splitDouble v) := by
  have e : ((a * b) • doubleEdge v) ≫ ((a * b) • doubleEdge v) =
      (power v 2 + 2 + power v (-2)) • ((a * b) • doubleEdge v) := by
    rw [Linear.smul_comp, Linear.comp_smul, doubleEdge_comp_doubleEdge, smul_smul, smul_smul,
      smul_smul]
    congr 1
    have hl := h.left
    have hr := h.right
    grind
  have hJ := joinDouble_comp_splitDouble h
  exact (congrArg₂ (· ≫ ·) hJ hJ).trans (((inclusion v).map_comp _ _).symm.trans
    ((congrArg (inclusion v).map e).trans (((inclusion v).map_smul _ _).trans
      (congrArg (_ • ·) hJ.symm))))

variable [Fact (∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1)] [F.Linear K]
  (e : F.obj ⟨[double]⟩ ≅ FurtherNotions.G2Fundamental.V₂ q)

include hF e

/-- A double strand that is opened and closed again gets the multiple of the two values. -/
theorem map_splitDouble_joinDouble : F.map (splitDouble q) ≫ F.map (joinDouble q) =
    (power q 2 + 2 + power q (-2)) • 𝟙 _ := by
  obtain ⟨a, b, k, h⟩ := FurtherTheory.G2Spider.exists_inverses q Fact.out
  have : Epi (F.map (joinDouble q)) := epi_of_ne_zero e (map_joinDouble_ne_zero F hF)
  have : Mono (F.map (splitDouble q)) := mono_of_ne_zero e (map_splitDouble_ne_zero F hF)
  have e := congrArg F.map (joinDouble_splitDouble_comp h)
  rw [F.map_smul, F.map_comp, F.map_comp] at e
  rw [← cancel_epi (F.map (joinDouble q)), ← cancel_mono (F.map (splitDouble q))]
  simpa using e

/-- A face with one side and a double leg goes to zero. -/
theorem map_doubleMonogon [F.Additive] :
    F.map (ofSlices (relations q) [] [double] (slicesOf (faceLayers [double]))) = 0 := by
  obtain ⟨a, b, k, h⟩ := FurtherTheory.G2Spider.exists_inverses q Fact.out
  have e' : ofSlices (relations q) [] [double] (slicesOf (faceLayers [double])) =
      (inclusion q).map (arcAbove q) ≫ joinDouble q := by
    refine (ofSlices_of_script (rel := relations q) (a := [(0, .cup single)] ++ joinSlices 0)
      [(0, .fromRight), (1, .straightRight), (0, .twist (some 1))]
      (by decide +kernel)).symm.trans ?_
    refine (ofSlices_append (rel := relations q) (w := []) (m := [single, single]) rfl).trans ?_
    exact congrArg₂ (· ≫ ·) (inclusion_sliceHom (n := 0) (m := 2) (l := [(0, .cup ())]) rfl).symm
      (joinDouble_eq_ofSlices q).symm
  exact (congrArg F.map e').trans ((F.map_comp _ _).trans (map_comp_joinDouble_eq_zero h F
    (map_splitDouble_joinDouble F hF e) (cup_doubleEdge q)))

/-- A face with two sides and two double legs goes to a multiple of a double strand. -/
theorem map_doubleBigon :
    F.map (ofSlices (relations q) [] [double, double] (slicesOf (faceLayers [double, double]))) =
      (power q 2 + 2 + power q (-2)) •
        F.map (ofSlices (relations q) [] [double, double] [(0, .cup double)]) := by
  let x : List signature.Slice := splitSlices ++ joinSlices 0
  have e' : ofSlices (relations q) [] [double, double] (slicesOf (faceLayers [double, double])) =
      ofSlices (relations q) [] [double, double] ([(0, .cup double)] ++
        PlanarWebSignature.shift 1 x) :=
    (ofSlices_of_script (rel := relations q) [(1, .twist (some 2)), (3, .fromLeft),
      (2, .fromLeft), (1, .straightLeft), (1, .twist (some 1)), (4, .fromLeft), (5, .fromLeft),
      (4, .twist (some 1)), (6, .fromLeft), (5, .fromLeft), (4, .straightLeft), (6, .fromLeft),
      (0, .fromLeft), (1, .fromLeft), (2, .fromLeft), (3, .fromLeft), (4, .fromLeft),
      (5, .fromLeft), (6, .straightLeft)] (by decide +kernel)).symm
  have hx : F.map (ofSlices (relations q) [double] [double] x) = (power q 2 + 2 + power q (-2)) •
      F.map (ofSlices (relations q) [double] [double] []) := by
    have e₁ : ofSlices (relations q) [double] [double] x = splitDouble q ≫ joinDouble q :=
      (ofSlices_append (rel := relations q) (w := [double]) (m := [single, single]) rfl).trans
        (congrArg₂ (· ≫ ·) (splitDouble_eq_ofSlices q).symm (joinDouble_eq_ofSlices q).symm)
    have e₂ : ofSlices (relations q) [double] [double] [] = 𝟙 _ :=
      ofSlices_eq (rel := relations q) (w := [double]) (t := [double]) (a := []) rfl
    rw [e₁, e₂, F.map_comp, F.map_id]
    exact map_splitDouble_joinDouble F hF e
  exact (congrArg F.map e').trans (map_ofSlices_inside F (p := [(0, .cup double)]) (q := [])
    (l := [double]) (r := []) rfl rfl hx rfl)

omit e hF in
/-- The morphism of a web in slices. -/
theorem ofSlices_slicesOf {v : Kˣ} {s t : List Strand} {d : List signature.Layer}
    (h : signature.IsWeb s t d) :
    ofSlices (relations v) s t (slicesOf d) = homMk (layerProd K d) (prod_mem_cells h) :=
  (ofSlices_eq (runs_slicesOf h)).trans
    (homMk_congr (congrArg (layerProd K) (layersOf_slicesOf h)))

/-- Every relation of the G2 spider holds for the functor. -/
theorem map_faceRelation [F.Additive] {s t : List signature.Colour} {m : signature.Diagram K}
    (h : m ∈ faceRelations q s t) (hm : m ∈ webSpan K s t) :
    F.map (homMk (s := ⟨s⟩) (t := ⟨t⟩) m hm) = 0 := by
  cases h with
  | relation hR =>
    exact (congrArg F.map (Hom₂.mk_eq_zero_iff.2 (mem_ideal_of_mem (.inr hR) hm))).trans
      (F.map_zero _ _)
  | doubleMonogon =>
    exact (congrArg F.map (ofSlices_slicesOf (faceLayers_isWeb [double])).symm).trans
      (map_doubleMonogon F hF e)
  | doubleBigon =>
    have hf := faceLayers_isWeb [double, double]
    have hc : signature.IsWeb [] [double, double] [([], .cup double, [])] := by
      repeat' constructor
    have ef : ofSlices (relations q) [] [double, double] (slicesOf (faceLayers [double, double])) =
        homMk _ (prod_mem_cells hf) := ofSlices_slicesOf hf
    have ec : ofSlices (relations q) [] [double, double] [(0, .cup double)] =
        homMk _ (prod_mem_cells hc) := ofSlices_slicesOf hc
    have h : F.map (homMk _ (prod_mem_cells hf)) = (power q 2 + 2 + power q (-2)) •
        F.map (homMk _ (prod_mem_cells hc)) := ef ▸ ec ▸ map_doubleBigon F hF e
    rw [← F.map_smul, ← sub_eq_zero, ← F.map_sub] at h
    exact h

omit F hF e

/-- Every relation of the G2 spider holds for an interpretation of the webs of both kinds of
strands. -/
theorem interpretation_map_faceRelation (Φ : SpiderFunctor q signature)
    (s t : List signature.Colour) (m : signature.Diagram K) (hm : m ∈ webSpan K s t)
    (h : m ∈ faceRelations q s t) : Φ.functor.map (homMk (s := ⟨s⟩) (t := ⟨t⟩) m hm) = 0 :=
  have : Functor.Monoidal Φ.functor := Φ.monoidal
  have : Functor.Additive Φ.functor := Φ.additive
  have : Functor.Linear K Φ.functor := Φ.linear
  map_faceRelation Φ.functor (Φ.map_vertex_ne_zero (i := some 0)) (Φ.strandIso double) h hm

/-- The functor on the G2 spider given by an interpretation of the webs of both kinds of strands. -/
noncomputable def onSpider (Φ : SpiderFunctor q signature) :
    G2.Spider q ⥤ Hopf.FDRep K (Uq K q (RootDatum.rootLattice CartanDatum.typeG2)) :=
  have : Functor.Monoidal Φ.functor := Φ.monoidal
  have : Functor.Additive Φ.functor := Φ.additive
  have : Functor.Linear K Φ.functor := Φ.linear
  descend Φ.functor (interpretation_map_faceRelation Φ)

/-- The interpretation is this functor on webs modulo the printed relations. -/
theorem toSpider_comp_onSpider (Φ : SpiderFunctor q signature) :
    toSpider q ⋙ onSpider Φ = Φ.functor :=
  have : Functor.Monoidal Φ.functor := Φ.monoidal
  have : Functor.Additive Φ.functor := Φ.additive
  have : Functor.Linear K Φ.functor := Φ.linear
  moreRelations_comp_descend _ _ (interpretation_map_faceRelation Φ)

/-- On webs of single strands it is the restriction of the interpretation. -/
theorem spiderInclusion_comp_onSpider (Φ : SpiderFunctor q signature) :
    spiderInclusion q ⋙ onSpider Φ = (restrict Φ).functor :=
  congrArg (inclusion q ⋙ ·) (toSpider_comp_onSpider Φ)

end FurtherNotions.G2Spider
