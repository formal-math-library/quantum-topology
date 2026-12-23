/-
Colourings of G2 webs that see the faces with double legs.
-/
import Canon.Lemmas.FurtherTheory.G2Spider.Inclusion
import Canon.Lemmas.Skein.Spider.G2.ThreeModel

/-!
# Colourings that see the faces with double legs

The relations that the source prints are those between webs with single ends.  Over `ℤ/13` at a
twelfth root of unity, where the denominators `-2` and `2` of the expansion of a double edge are
units, they hold for the following colourings.  A single strand carries the two-dimensional
representation of the symmetric group on three letters, in the two eigenvectors of a rotation.  A
double strand carries the sign and four more colours whose signed number is zero.  One of these is
isotropic, and a vertex may take it at its double leg, with the form of its single legs.

If vertices take this colour, a face with one side and a double leg has the value `2` there, so the relations between webs with single ends do not make it zero.

If they do not
relations between webs with single ends do not make it zero.  If they do not, this face is zero, but the face with two
sides and two double legs vanishes at the four colours, so it is no multiple of a double strand.

* `FurtherTheory.G2Spider.legModel`: the strand model of the colourings.
* `FurtherTheory.G2Spider.doubleMonogon_ne_zero`: the face with one side, modulo the relations
  between webs with single ends.
* `FurtherTheory.G2Spider.doubleBigon_ne_smul`: the face with two sides, modulo all other relations.
-/

namespace FurtherTheory.G2Spider

open CategoryTheory PresentedBicategory Skein Skein.G2 Skein.PlanarWebSignature

/-- A twelfth root of unity in `ℤ/13`. -/
def rootTwelve : (ZMod 13)ˣ :=
  ⟨2, 7, by decide, by decide⟩

/-- The weights of the colourings: two colours for a single strand, five for a double one.  If `leg`
is true, a vertex may take the isotropic colour `1` at its double leg. -/
def legValue (leg : Bool) : signature.Piece → List (Fin 5) → List (ZMod 13 × List (Fin 5))
  | .cup Strand.single, _ => [(1, [0, 1]), (1, [1, 0])]
  | .cup Strand.double, _ => [(5, [0, 0]), (1, [1, 2]), (1, [2, 1]), (-1, [3, 4]), (1, [4, 3])]
  | .cap Strand.single, t => if t = [0, 1] ∨ t = [1, 0] then [(1, [])] else []
  | .cap Strand.double, t =>
    if t = [0, 0] then [(8, [])] else
      if t = [1, 2] ∨ t = [2, 1] ∨ t = [3, 4] then [(1, [])] else
        if t = [4, 3] then [(-1, [])] else []
  | .vertex none, _ => [(1, [0, 0, 0]), (2, [1, 1, 1])]
  | .vertex (some i), _ =>
    [(1, [0, 1, 0]), (-1, [1, 0, 0]), (cond leg 1 0, [0, 1, 1]), (cond leg 1 0, [1, 0, 1])].map
      fun r => (r.1, r.2.rotate i)

/-- The strand model of the colourings. -/
noncomputable def legModel (leg : Bool) :
    StrandModel (ZMod 13) Piece.dom (Piece.cod (S := signature)) (Fin 5) where
  ok c i := c = Strand.double ∨ i < 2
  loc := StateSum.locOf (legValue leg)
  loc_mem p t _ := by
    have key : ∀ q ∈ legValue leg p t,
        List.Forall₂ (fun c i => c = Strand.double ∨ i < (2 : Fin 5)) p.cod q.2 := by
      intro q hq
      rcases p with (_ | _) | (_ | _) | _ | i
      · simp only [legValue, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl <;> simp [Piece.cod]
      · simp only [legValue, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl <;> simp [Piece.cod]
      · simp only [legValue] at hq
        split_ifs at hq <;> simp_all [Piece.cod]
      · simp only [legValue] at hq
        split_ifs at hq <;> simp_all [Piece.cod]
      · simp only [legValue, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl <;> simp [Piece.cod]
      · fin_cases i <;>
        · simp [legValue] at hq
          rcases hq with rfl | rfl | rfl | rfl <;> simp [Piece.cod]
    rw [StateSum.locOf, StateSum.toFinsupp]
    refine list_sum_mem fun x hx => ?_
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx
    exact Finsupp.single_mem_supported (ZMod 13) _ (key q hq)

variable {leg : Bool}

/-- The colourings respect isotopy. -/
theorem leg_isotopy {x y : List signature.Colour} {ρ : signature.Diagram (ZMod 13)}
    (hρ : ρ ∈ signature.isotopyRelations (ZMod 13) x y) {s : List (Fin 5)}
    (hs : s ∈ (legModel leg).states x) :
    stateOp (legModel leg).loc ρ (Finsupp.single s 1) = 0 := by
  have hs' := (List.Forall₂.length_eq hs).symm
  obtain ⟨u, w, hm, rfl⟩ := hρ
  cases hm with
  | exchange a p b p' c =>
    refine (legModel leg).stateOp_exch (act := fun _ _ => ()) (reg := fun _ => ()) (a := ())
      (y := a ++ p.cod ++ b ++ p'.cod ++ c)
      ⟨a, p, b, p', c, ⟨rfl, rfl, by simp [List.append_assoc], rfl, rfl,
        by simp [List.append_assoc], by simp [isDiag_nil_iff]⟩, ⟨rfl, rfl,
        by simp [List.append_assoc], rfl, rfl, by simp [List.append_assoc],
        by simp [isDiag_nil_iff]⟩, ?_⟩ hs
    simp [layerProd]
  | zigzagLeft c =>
    refine StateSum.stateOp_eq_zero_of_evalTerms (legValue leg)
      [(1, [([], .cup c, [c]), ([c], .cap c, [])]), (-1, [])] s
      (by simp [layerProd, sub_eq_add_neg, Algebra.smul_def]) ?_
    obtain ⟨i, rfl⟩ := List.length_eq_one_iff.1 hs'
    have hi : c = Strand.double ∨ i < 2 := (List.forall₂_cons.1 hs).1
    clear hs hs'
    revert c i leg
    decide +kernel
  | zigzagRight c =>
    refine StateSum.stateOp_eq_zero_of_evalTerms (legValue leg)
      [(1, [([c], .cup c, []), ([], .cap c, [c])]), (-1, [])] s
      (by simp [layerProd, sub_eq_add_neg, Algebra.smul_def]) ?_
    obtain ⟨i, rfl⟩ := List.length_eq_one_iff.1 hs'
    have hi : c = Strand.double ∨ i < 2 := (List.forall₂_cons.1 hs).1
    clear hs hs'
    revert c i leg
    decide +kernel
  | turn e c t h =>
    obtain rfl := List.length_eq_zero_iff.1 hs'
    refine StateSum.stateOp_eq_zero_of_evalTerms (legValue leg)
      [(1, [([], .cup c, []), ([c], .vertex e, [c]), ([], .cap c, t ++ [c])]),
        (-1, [([], .vertex (signature.turn e), [])])] []
      (by simp [layerProd, sub_eq_add_neg, Algebra.smul_def]) ?_
    clear hs hs'
    rcases e with _ | i
    · obtain ⟨rfl, rfl⟩ := List.cons.inj h.symm
      cases leg <;> decide +kernel
    · fin_cases i <;> obtain ⟨rfl, rfl⟩ := List.cons.inj h.symm <;> cases leg <;> decide +kernel

/-- Turning a list of layers repeatedly. -/
theorem rotated_iterate_layerProd {K : Type} [CommRing K] (k : ℕ) (d : List singleSignature.Layer) :
    ∀ i, (rotated k)^[i] (layerProd K d) = layerProd K ((ThreeModel.turnedLayers k)^[i] d)
  | 0 => rfl
  | i + 1 => by
    rw [Function.iterate_succ_apply', rotated_iterate_layerProd k d i,
      ThreeModel.rotated_layerProd, Function.iterate_succ_apply']

/-- The colourings respect the relations between webs with single ends, and the face with one side
and a double leg is zero if vertices do not take the isotropic colour. -/
theorem leg_relation {x y : List Strand} {ρ : signature.Diagram (ZMod 13)}
    (hρ : ρ ∈ relations rootTwelve x y) (hy : y ≠ [Strand.double, Strand.double])
    (hleg : leg = true → Strand.double ∉ x ++ y) {s : List (Fin 5)}
    (hs : s ∈ (legModel leg).states x) :
    stateOp (legModel leg).loc ρ (Finsupp.single s 1) = 0 := by
  have hs' := (List.Forall₂.length_eq hs).symm
  have h : Relation rootTwelve x y ρ := hρ
  clear hρ
  cases h with
  | doubleBigon => exact absurd rfl hy
  | doubleMonogon =>
    obtain rfl : leg = false := by simpa using hleg
    refine StateSum.stateOp_eq_zero_of_evalTerms (legValue false)
      [(1, faceLayers [Strand.double])] s (by simp [layerProd]) ?_
    obtain rfl := List.length_eq_zero_iff.1 hs'
    decide +kernel
  | loop =>
    have e : power rootTwelve 10 + power rootTwelve 8 + power rootTwelve 2 + 1 +
        power rootTwelve (-2) + power rootTwelve (-8) + power rootTwelve (-10) = (2 : ZMod 13) := by
      decide
    refine StateSum.stateOp_eq_zero_of_evalTerms (legValue leg)
      [(1, loopLayers.map allLayer), (-2, [])] s
      (by rw [e, map_sub, embedSingle_layerProd]; simp [layerProd, sub_eq_add_neg]) ?_
    obtain rfl := List.length_eq_zero_iff.1 hs'
    cases leg <;> decide +kernel
  | monogon =>
    refine StateSum.stateOp_eq_zero_of_evalTerms (legValue leg) [(1, monogonLayers.map allLayer)] s
      (by rw [embedSingle_layerProd]; simp [layerProd]) ?_
    obtain rfl := List.length_eq_zero_iff.1 hs'
    cases leg <;> decide +kernel
  | bigon =>
    have e : power rootTwelve 6 + power rootTwelve 4 + power rootTwelve 2 + power rootTwelve (-2) +
        power rootTwelve (-4) + power rootTwelve (-6) = (-2 : ZMod 13) := by decide
    refine StateSum.stateOp_eq_zero_of_evalTerms (legValue leg)
      [(1, bigonLayers.map allLayer), (-2, [])] s
      (by rw [e, map_add, embedSingle_layerProd]; simp [layerProd]) ?_
    obtain ⟨i, rfl⟩ := List.length_eq_one_iff.1 hs'
    have hi : i < 2 := (List.forall₂_cons.1 hs).1.resolve_left (by simp)
    clear hs hs' hleg
    revert i leg
    decide +kernel
  | triangle =>
    have e : power rootTwelve 4 + 1 + power rootTwelve (-4) = (0 : ZMod 13) := by decide
    refine StateSum.stateOp_eq_zero_of_evalTerms (legValue leg)
      [(1, (polygonLayers 1).map allLayer)] s
      (by rw [e, zero_smul, sub_zero, embedSingle_layerProd]; simp [layerProd]) ?_
    obtain rfl := List.length_eq_zero_iff.1 hs'
    cases leg <;> decide +kernel
  | square =>
    have e₁ : power rootTwelve 2 + power rootTwelve (-2) = (1 : ZMod 13) := by decide
    have e₂ : power rootTwelve 2 + 1 + power rootTwelve (-2) = (2 : ZMod 13) := by decide
    refine StateSum.stateOp_eq_zero_of_evalTerms (legValue leg)
      [(1, (polygonLayers 2).map allLayer), (1, treeLayers.map allLayer),
        (1, (ThreeModel.turnedLayers 4 treeLayers).map allLayer),
        (-2, [between 0 (.cup ()) 0, between 2 (.cup ()) 0].map allLayer),
        (-2, [between 0 (.cup ()) 0, between 1 (.cup ()) 1].map allLayer)] s
      (by
        rw [e₁, e₂, ThreeModel.rotated_layerProd]
        simp only [map_sub, map_add, map_smul, embedSingle_layerProd]
        simp [layerProd, sub_eq_add_neg, smul_add, add_assoc]; abel) ?_
    obtain rfl := List.length_eq_zero_iff.1 hs'
    cases leg <;> decide +kernel
  | pentagon =>
    refine StateSum.stateOp_eq_zero_of_evalTerms (legValue leg)
      ((1, (polygonLayers 3).map allLayer) :: (List.range 5).flatMap fun i =>
        [(-1, ((ThreeModel.turnedLayers 5)^[i] fiveTreeLayers).map allLayer),
          (1, ((ThreeModel.turnedLayers 5)^[i] strandVertexLayers).map allLayer)]) s
      (by
        simp only [ThreeModel.rotated_iterate_sub, rotated_iterate_layerProd, map_sub, map_sum,
          embedSingle_layerProd]
        simp [layerProd, List.range_succ, Finset.sum_range_succ]; abel) ?_
    obtain rfl := List.length_eq_zero_iff.1 hs'
    cases leg <;> decide +kernel
  | doubleLoop =>
    have e : power rootTwelve 18 + power rootTwelve 12 + power rootTwelve 10 + power rootTwelve 8 +
        power rootTwelve 6 + power rootTwelve 2 + 2 + power rootTwelve (-2) +
        power rootTwelve (-6) + power rootTwelve (-8) + power rootTwelve (-10) +
        power rootTwelve (-12) + power rootTwelve (-18) = (1 : ZMod 13) := by decide
    refine StateSum.stateOp_eq_zero_of_evalTerms (legValue leg) [(1, doubleLoopLayers), (-1, [])] s
      (by rw [e]; simp [layerProd, sub_eq_add_neg]) ?_
    obtain rfl := List.length_eq_zero_iff.1 hs'
    cases leg <;> decide +kernel
  | doubleEdge a b ha hb =>
    obtain rfl : a = 6 := by clear hb; revert a; decide
    obtain rfl : b = 7 := by clear ha; revert b; decide
    refine StateSum.stateOp_eq_zero_of_evalTerms (legValue leg)
      [(1, doubleEdgeLayers), (-1, []), (1, rungLayers.map allLayer), (6, arcsLayers.map allLayer),
        (7, verticesLayers.map allLayer)] s
      (by
        simp only [doubleEdgeExpansion, map_sub, map_smul, map_one, embedSingle_layerProd]
        simp [layerProd, sub_eq_add_neg]; abel) ?_
    obtain ⟨i, j, rfl⟩ := List.length_eq_two.1 hs'
    have hi : i < 2 := (List.forall₂_cons.1 hs).1.resolve_left (by simp)
    have hj : j < 2 := (List.forall₂_cons.1 (List.forall₂_cons.1 hs).2).1.resolve_left (by simp)
    clear hs hs' ha hb hy hleg
    revert i j leg
    decide +kernel

/-- Modulo the relations between webs with single ends a face with one side and a double leg is not
zero. -/
theorem doubleMonogon_ne_zero :
    (PlanarWebCategory.homMk (layerProd (ZMod 13) (faceLayers [Strand.double]))
      (prod_mem_cells (faceLayers_isWeb _)) :
        (⟨[]⟩ : PlanarWebCategory signature fun s t =>
          {m | m ∈ relations rootTwelve s t ∧ Strand.double ∉ s ++ t}) ⟶ ⟨[Strand.double]⟩) ≠
      0 := by
  intro h
  have e := PlanarWebCategory.stateOp_eq_of_homMk_eq (legModel true)
    (fun _ _ _ hρ _ _ hs => hρ.elim (leg_isotopy · hs) fun h =>
      leg_relation h.1 (fun hy => h.2 (by simp [hy])) (fun _ => h.2) hs) (hn := zero_mem _)
    (h.trans Hom₂.mk_zero.symm) (σ := ([] : List (Fin 5))) List.Forall₂.nil
  have e' : stateOp (legModel true).loc (layerProd (ZMod 13) (faceLayers [Strand.double]))
      (Finsupp.single [] 1) [1] = 2 := by
    rw [show (legModel true).loc = StateSum.locOf (legValue true) from rfl, layerProd,
      StateSum.stateOp_prod, StateSum.toFinsupp_apply]
    decide +kernel
  rw [e, map_zero] at e'
  exact absurd e' (by simp only [LinearMap.zero_apply, Finsupp.coe_zero, Pi.zero_apply]; decide)

/-- Modulo the other relations a face with two sides and two double legs is no multiple of a double
strand. -/
theorem doubleBigon_ne_smul (c : ZMod 13) :
    (PlanarWebCategory.homMk (layerProd (ZMod 13) (faceLayers [Strand.double, Strand.double]))
      (prod_mem_cells (faceLayers_isWeb _)) :
        (⟨[]⟩ : PlanarWebCategory signature fun s t =>
          {m | m ∈ relations rootTwelve s t ∧ t ≠ [Strand.double, Strand.double]}) ⟶
          ⟨[Strand.double, Strand.double]⟩) ≠
      c • PlanarWebCategory.homMk (layerProd (ZMod 13) [([], .cup Strand.double, [])])
        (prod_mem_cells (by repeat' constructor)) := by
  intro h
  have e := PlanarWebCategory.stateOp_eq_of_homMk_eq (legModel false)
    (fun _ _ _ hρ _ _ hs => hρ.elim (leg_isotopy · hs) fun h =>
      leg_relation (leg := false) h.1 h.2 (fun h => absurd h (by decide)) hs)
    (h.trans (Hom₂.mk_smul c (prod_mem_cells (by repeat' constructor))).symm)
    (σ := ([] : List (Fin 5))) List.Forall₂.nil
  rw [map_smul, LinearMap.smul_apply, layerProd, show (legModel false).loc =
    StateSum.locOf (legValue false) from rfl, StateSum.stateOp_prod, StateSum.stateOp_prod] at e
  have e₁ := DFunLike.congr_fun e [1, 2]
  have e₂ := DFunLike.congr_fun e [0, 0]
  rw [Finsupp.smul_apply, StateSum.toFinsupp_apply, StateSum.toFinsupp_apply] at e₁ e₂
  clear e h
  revert c
  decide +kernel

end FurtherTheory.G2Spider
