/-
The coordinates of a positive polygon of flags with pairings.
-/
import Canon.FockGoncharov.HigherTeichmuller.Hitchin
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Cell.DevelopCoordinates
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Cell.PositiveConfiguration
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Cell.PositiveCoordinates
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Positivity.TupleSymmetry

/-!
# The coordinates of a positive polygon

Where the flags at the vertices form a positive tuple, so do those of each face and those round
each diagonal.  If also the four flags round each side of the polygon are positive, all values
that are read are positive: their logarithms determine the polygon up to one element of
`PGL_m(ℝ)` and depend continuously on the flags and the pairings.

## Main statements

* `GarsideBaxter.HigherTeichmuller.exists_sideQuad_polygonSide`: the flags round a side of the
  polygon.
* `GarsideBaxter.HigherTeichmuller.edgeCoordinate_sideQuad_pos`: all edge functions are positive.
* `GarsideBaxter.HigherTeichmuller.exists_smul_vertexFlag_eq_of_isPositiveTuple`: recognition.
* `GarsideBaxter.HigherTeichmuller.continuous_pglSmul`: the action on flags is continuous.
* `GarsideBaxter.HigherTeichmuller.continuousAt_polygonCoord`: the coordinates are continuous.
-/

open FockGoncharov GarsideBaxter.DonaldsonThomas
open scoped MatrixGroups Topology

noncomputable section

namespace GarsideBaxter.HigherTeichmuller

variable {r m : ℕ}

/-- The three corners of a face are at different vertices. -/
theorem cornerVertex_injective (t : CellFace r) :
    Function.Injective fun k : Fin 3 => cornerVertex (t, k) := by
  intro a b h
  fin_cases a <;> fin_cases b <;> simp [cornerVertex] at h ⊢

/-- **The flags round a side of the polygon**: its ends, a flag off the opposite side carried
back, and a flag off the side. -/
theorem exists_sideQuad_polygonSide (G : Fin (4 * r + 6) → Flag ℝ m) (j : Fin (4 * r + 6)) :
    ∃ k w, k ≠ j + ⟨2 * r + 3, by omega⟩ ∧ k ≠ j + ⟨2 * r + 3, by omega⟩ + 1 ∧ w ≠ j ∧
      w ≠ j + 1 ∧ ∀ M : PGL(m, ℝ),
        sideQuad G M (polygonSide j) = ![G j, M⁻¹ • G k, G (j + 1), G w] := by
  set o : Fin (4 * r + 6) := j + ⟨2 * r + 3, by omega⟩
  have ne : ∀ (i : Fin (4 * r + 6)) (d : Fin 3), d ≠ 0 → d ≠ 1 →
      (⟨cornerVertex ((polygonSide i).1, (polygonSide i).2 + d), cornerVertex_lt _⟩ :
        Fin (4 * r + 6)) ≠ i ∧
      (⟨cornerVertex ((polygonSide i).1, (polygonSide i).2 + d), cornerVertex_lt _⟩ :
        Fin (4 * r + 6)) ≠ i + 1 := fun i d hd0 hd1 => by
    refine ⟨fun e => hd0 ?_, fun e => hd1 ?_⟩
    · have e' := (congrArg Fin.val e).trans (cornerVertex_polygonSide i).symm
      exact add_left_cancel ((cornerVertex_injective _ e').trans (add_zero _).symm)
    · have e' := (congrArg Fin.val e).trans (cornerVertex_polygonSide_add_one i).symm
      exact add_left_cancel (cornerVertex_injective _ e')
  refine ⟨_, _, (ne o 2 (by decide) (by decide)).1, (ne o 2 (by decide) (by decide)).2,
    (ne j 2 (by decide) (by decide)).1, (ne j 2 (by decide) (by decide)).2, fun M => ?_⟩
  rw [sideQuad, mateSide_polygonSide, faceFlags_polygonSide, faceFlags_polygonSide_add_one]
  rfl

variable {G : Fin (4 * r + 6) → RealFlag m} {h : Fin (4 * r + 6) → PGL(m, ℝ)}

/-- The faces of a positive polygon are positive. -/
theorem isPositiveTuple_faceFlags (hG : IsPositiveTuple G) (t : CellFace r) :
    IsPositiveTuple fun k => faceFlags G (t, k) :=
  IsPositiveTuple.comp_strictMono hG
    (f := fun k : Fin 3 => ⟨cornerVertex (t, k), cornerVertex_lt _⟩)
    (Fin.strictMono_iff_lt_succ.2 fun i => Fin.lt_def.2 (by fin_cases i <;> simp [cornerVertex]))

/-- The flags round a diagonal of a positive polygon are positive, from both of its sides. -/
theorem isPositiveTuple_sideQuad_diagonal (hG : IsPositiveTuple G) (t : Fin (4 * r + 3)) :
    IsPositiveTuple (sideQuad G 1 (t.succ, 0)) ∧
      IsPositiveTuple (sideQuad G 1 (t.castSucc, 2)) := by
  have hm' : mateSide (r := r) (t.succ, 0) = (t.castSucc, 2) := by
    rw [← mateSide_diagonal, mateSide_mateSide]
  have := t.isLt
  have e : sideQuad G 1 (t.succ, 0) = G ∘
      ![0, ⟨(t : ℕ) + 1, by omega⟩, ⟨(t : ℕ) + 2, by omega⟩, ⟨(t : ℕ) + 3, by omega⟩] := by
    funext i
    fin_cases i <;> simp [sideQuad, hm', faceFlags, cornerVertex]
  have hpos : IsPositiveTuple (sideQuad G 1 (t.succ, 0)) := by
    rw [e]
    refine IsPositiveTuple.comp_strictMono hG
      (Fin.strictMono_iff_lt_succ.2 fun i => Fin.lt_def.2 ?_)
    fin_cases i <;> simp
  refine ⟨hpos, ?_⟩
  rw [show sideQuad G 1 (t.castSucc, 2) = sideQuad G 1 (t.succ, 0) ∘ ⇑((finRotate 4) ^ 2) from ?_]
  · exact IsPositiveTuple.rotate_pow hpos 2
  funext i
  fin_cases i <;>
    simp [sideQuad, hm', mateSide_diagonal, pow_two, faceFlags, cornerVertex]

/-- **All edge functions of a positive polygon with positive sides are positive.** -/
theorem edgeCoordinate_sideQuad_pos (hG : IsPositiveTuple G)
    (hQ : ∀ j, IsPositiveTuple (sideQuad G (h j) (polygonSide j)))
    (q : CellFace r × Fin 3) {a : ℕ} (ha : 0 < a) (ham : a < m) :
    0 < edgeCoordinate (sideQuad G (sideJump h q) q) a := by
  refine edgeCoordinate_pos ?_ ha ham
  obtain ⟨⟨d | j, b⟩, rfl⟩ := (sideEquiv r).symm.surjective q
  · have e : sideJump h ((sideEquiv r).symm (.inl d, b)) = 1 := by
      simp [sideEquiv, sideJump, sideEdge_edgeSide]
    rw [e]
    cases b
    · exact (isPositiveTuple_sideQuad_diagonal hG d).1
    · exact (isPositiveTuple_sideQuad_diagonal hG d).2
  · obtain ⟨k, hk⟩ := exists_polygonSide_eq (q := (sideEquiv r).symm (.inr j, b))
      (by simp [sideEquiv, sideEdge_edgeSide])
    rw [← hk, sideJump_polygonSide]
    exact hQ k

/-- **A positive polygon is the developed polygon of its coordinates**, up to one element of
`PGL_m(ℝ)`. -/
theorem exists_smul_vertexFlag_eq_of_isPositiveTuple (hm : 0 < m) (hG : IsPositiveTuple G)
    (hQ : ∀ j, IsPositiveTuple (sideQuad G (h j) (polygonSide j)))
    (hinv : ∀ j, h (j + ⟨2 * r + 3, by omega⟩) = (h j)⁻¹)
    (h0 : ∀ j, h j • G j = G (j + ⟨2 * r + 3, by omega⟩ + 1))
    (h1 : ∀ j, h j • G (j + 1) = G (j + ⟨2 * r + 3, by omega⟩)) :
    ∃ A : PGL(m, ℝ), (∀ j, A • vertexFlag (polygonCoord G h) j = G j) ∧
      ∀ j, A * vertexMove (polygonCoord G h) j * A⁻¹ = h j :=
  exists_smul_vertexFlag_polygonCoord hm
    (fun t => isGenericTriple_of_isPositiveTuple (isPositiveTuple_faceFlags hG t))
    (fun t w => vertexCoordinate_pos (isPositiveTuple_faceFlags hG t) w) hinv h0 h1
    fun q _ ha ham => edgeCoordinate_sideQuad_pos hG hQ q ha ham

/-- **The action of `PGL_m(ℝ)` on flags is continuous.** -/
theorem continuous_pglSmul :
    Continuous fun p : RealPGL m × RealFlag m => (show PGL(m, ℝ) from p.1) • p.2 := by
  refine (IsOpenQuotientMap.prodMap QuotientGroup.isOpenQuotientMap_mk
    QuotientGroup.isOpenQuotientMap_mk).continuous_comp_iff.1 ?_
  exact QuotientGroup.continuous_mk.comp (continuous_fst.mul continuous_snd)

/-- The element of a side is continuous in the pairings. -/
theorem continuousAt_sideJump {Z : Type*} [TopologicalSpace Z]
    {h : Z → Fin (4 * r + 6) → RealPGL m} {z : Z}
    (hh : ∀ j, ContinuousAt (fun y => h y j) z) (q : CellFace r × Fin 3) :
    ContinuousAt (Y := RealPGL m) (fun y => sideJump (h y) q) z := by
  unfold sideJump
  rcases sideEdge q with ⟨d | j, _ | _⟩
  exacts [continuousAt_const, continuousAt_const, hh _, hh _]

/-- **The coordinates are continuous** at a positive polygon with positive sides. -/
theorem continuousAt_polygonCoord {Z : Type*} [TopologicalSpace Z]
    {G : Z → Fin (4 * r + 6) → RealFlag m} {h : Z → Fin (4 * r + 6) → RealPGL m} {z : Z}
    (hGc : ∀ j, ContinuousAt (fun y => G y j) z) (hhc : ∀ j, ContinuousAt (fun y => h y j) z)
    (hG : IsPositiveTuple (G z))
    (hQ : ∀ j, IsPositiveTuple (sideQuad (G z) (h z j) (polygonSide j))) :
    ContinuousAt (fun y => polygonCoord (G y) (h y)) z := by
  refine continuousAt_pi.2 ?_
  rintro (⟨t, w⟩ | ⟨e, k⟩) <;> simp only [polygonCoord, Sum.elim_inl, Sum.elim_inr]
  · have hpos := vertexCoordinate_pos (isPositiveTuple_faceFlags hG t) w
    have hc : ContinuousAt (fun y (i : Fin 3) => faceFlags (G y) (t, i)) z :=
      continuousAt_pi.2 fun i => hGc _
    exact ContinuousAt.log (ContinuousAt.comp'
      (g := fun F : Fin 3 → RealFlag m => vertexCoordinate F w.1)
      (f := fun y i => faceFlags (G y) (t, i)) (continuousAt_vertexCoordinate hpos.ne') hc) hpos.ne'
  · have hk := k.isLt
    set q := edgeSide (r := r) (e, false)
    have hpos : 0 < edgeCoordinate (sideQuad (G z) (sideJump (h z) q) q) ((k : ℕ) + 1) :=
      edgeCoordinate_sideQuad_pos hG hQ q k.val.succ_pos (by omega)
    have hc : ContinuousAt (fun y => sideQuad (G y) (sideJump (h y) q) q) z := by
      refine continuousAt_pi.2 fun i => ?_
      fin_cases i
      · exact hGc _
      · exact continuous_pglSmul.continuousAt.comp
          (((continuousAt_sideJump hhc q).inv).prodMk (hGc _))
      · exact hGc _
      · exact hGc _
    exact ContinuousAt.log (ContinuousAt.comp'
      (g := fun F : Fin 4 → RealFlag m => edgeCoordinate F ((k : ℕ) + 1))
      (f := fun y => sideQuad (G y) (sideJump (h y) q) q)
      (continuousAt_edgeCoordinate hpos.ne') hc) hpos.ne'

end GarsideBaxter.HigherTeichmuller
