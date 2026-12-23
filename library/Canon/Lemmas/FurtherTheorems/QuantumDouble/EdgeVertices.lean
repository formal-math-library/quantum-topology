import Canon.Lemmas.Checks.Cluster.InternalEdges
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.Flip.SquareRun
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.SeedRun
import Canon.FurtherTheorems.QuantumModularAction

/-!
# Flips and pentagons of `2`-triangulations

For `m = 2` the vertices of an `m`-triangulation with a coordinate are the middle points of the
internal edges.  A flip of the triangulation is then one mutation, at the middle of the diagonal,
and the two diagonals of a pentagon are joined by one arrow.

## Main definitions and results

* `FurtherTheorems.QuantumDouble.OnEdge`: a vertex is on an edge.
* `FurtherTheorems.QuantumDouble.exists_flip_mutation`: a flip is a mutation.
* `FurtherTheorems.QuantumDouble.exchange_of_isPentagon`: the diagonals of a pentagon.
-/

namespace FurtherTheorems.QuantumDouble

open Cluster Cluster.FlipSeed GarsideBaxter.DonaldsonThomas SideFlip Surface QuantumModularAction

/-- For `m = 2` the flip of a square has one mutation, at its centre. -/
theorem quadMutations_two : quadMutations 2 = [⟨(0, 0), by simp [InQuad]⟩] := by
  rw [quadMutations_eq le_rfl]
  simpa [quadSteps, squareCentres, squarePoint] using quadVertex_label le_rfl _

variable {F E : Type*} {side : F → Fin 3 → E}

variable (side) in
/-- A vertex of the `2`-triangulation is on an edge. -/
def OnEdge (v : Quot (VertexGlued side 2)) (e : E) : Prop :=
  ∃ (f : F) (k : Fin 3) (p : TriangleVertex 2),
    side f k = e ∧ faceWeight p (k + 2) = 0 ∧ v = Quot.mk _ (f, p)

variable [DecidableEq F] {f₁ f₂ : F} {k₁ k₂ : Fin 3}

/-- A flip keeps the vertices on their edges, and that on the old diagonal is on the new one. -/
theorem OnEdge.flip (hf : f₁ ≠ f₂) (hd : side f₁ k₁ = side f₂ k₂) (hle : SideLeTwo side)
    {v : Quot (VertexGlued side 2)} {e : E} (h : OnEdge side v e) :
    OnEdge (flipSide side f₁ k₁ f₂ k₂) ((vertexEquiv hf hd hle).symm v) e := by
  obtain ⟨f, k, p, rfl, hp, rfl⟩ := h
  change OnEdge _ (Quot.mk _ (toNew f₁ k₁ f₂ k₂ (f, p))) _
  by_cases h1 : (f, k) = (f₁, k₁)
  · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h1
    obtain ⟨q, rfl⟩ := (rotate (k + 1)).surjective p
    have e₁ := faceWeight_rotate_one (k + 1) q
    rw [(fin_three_shift k).1] at e₁
    have := q.valid
    rw [← oldFirst, toNew_fst, fromFirst, dif_pos (by omega)]
    refine ⟨f, k, _, flipSide_fst _ _ _ _ _ hf, ?_, rfl⟩
    rw [faceWeight_rotate_two, nearFirst]
    dsimp only
    omega
  by_cases h2 : (f, k) = (f₂, k₂)
  · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h2
    obtain ⟨q, rfl⟩ := (rotate (k + 1)).surjective p
    have e₁ := faceWeight_rotate_one (k + 1) q
    rw [(fin_three_shift k).1] at e₁
    have := q.valid
    rw [← oldSecond, toNew_snd hf, fromSecond, dif_pos (by omega)]
    refine ⟨f₁, k₁, _, (flipSide_fst _ _ _ _ _ hf).trans hd, ?_, rfl⟩
    rw [faceWeight_rotate_two, nearSecond]
    dsimp only
    omega
  · obtain ⟨h3, h4, -⟩ := (isSideMap_toNew hf hd hle).map_side (f, k) h1 h2 p hp
    exact ⟨_, _, _, (isSideMap_toNew hf hd hle (m := 2)).side_eq (f, k), h4, congrArg _
      (Prod.ext h3 rfl)⟩

/-- **The mutation of a flip**: a flip is the mutation at the vertex on its diagonal. -/
theorem exists_flip_mutation {S : Type*} [TopologicalSpace S] [Fintype F]
    {T T' : IdealTriangulation S F E} (hf : f₁ ≠ f₂) (h : T.IsDiagonalExchange T' f₁ k₁ f₂ k₂)
    (hT : ∀ f, Function.Injective (T.side f)) (hT' : ∀ f, Function.Injective (T'.side f)) :
    ∃ (d : InnerVertex T.side 2) (μ : InnerVertex T.side 2 ≃ InnerVertex T'.side 2),
      OnEdge T.side d.1 (T.side f₁ k₁) ∧
      (∀ v e, OnEdge T.side v.1 e → OnEdge T'.side (μ v).1 e) ∧
      ∀ a b, mTriangulationExchange T' 2 (μ a) (μ b) =
        matrixMutation id (mTriangulationExchange T 2) d a b := by
  obtain ⟨-, hd, hside, -⟩ := h
  obtain ⟨d, σ, h1, h2, h3⟩ : ∃ (d : InnerVertex T.side 2)
      (σ : InnerVertex T'.side 2 ≃ InnerVertex T.side 2), OnEdge T.side d.1 (T.side f₁ k₁) ∧
      (∀ v e, OnEdge T.side v.1 e → OnEdge T'.side (σ.symm v).1 e) ∧
      IsSeedRun T.side T'.side 2 [d] σ := by
    have h1 := hT' f₁
    have h2 := hT' f₂
    revert h1 h2
    rw [hside]
    intro h1 h2
    have hne₁ : T.side f₁ (k₁ + 2) ≠ T.side f₂ (k₂ + 1) := fun e =>
      fin_three_add_two_ne_add_one k₁ (h1 ((flipSide_fst_add_two _ _ _ _ _ hf).trans
        (e.symm.trans (flipSide_fst_add_one _ _ _ _ _ hf).symm)))
    have hne₂ : T.side f₂ (k₂ + 2) ≠ T.side f₁ (k₁ + 1) := fun e =>
      fin_three_add_two_ne_add_one k₂ (h2 ((flipSide_snd_add_two _ _ _ _ _ hf).trans
        (e.symm.trans (flipSide_snd_add_one _ _ _ _ _ hf).symm)))
    have h3 := isSeedRun_flip le_rfl hf hd T.sideLeTwo (hT f₁) (hT f₂) hne₁ hne₂
      (C := fun _ => True) trivial
    have h4 := flipRun_map_val le_rfl hf hd T.sideLeTwo
    rw [quadMutations_two, List.map_singleton, List.map_eq_singleton_iff] at h4
    obtain ⟨d, hd', h5⟩ := h4
    rw [hd'] at h3
    refine ⟨d, innerVertexEquiv hf hd T.sideLeTwo,
      ⟨f₁, k₁, rotate (k₁ + 1) (.of 1 1 0 (by omega)), rfl, ?_, h5⟩,
      fun v e hv => hv.flip hf hd T.sideLeTwo, h3⟩
    rw [← (fin_three_shift k₁).1, faceWeight_rotate_one]
  exact ⟨d, σ.symm, h1, h2, fun a b => by
    rw [← h3.exchange, σ.apply_symm_apply, σ.apply_symm_apply]
    rfl⟩

omit [DecidableEq F] in
/-- Two vertices of the `2`-triangulations of faces are glued when they are on one edge. -/
theorem mk_two_eq_mk_iff (a b : F × TriangleVertex 2) :
    Quot.mk (VertexGlued side 2) a = Quot.mk _ b ↔
      side a.1 (Checks.midpointSide a.2) = side b.1 (Checks.midpointSide b.2) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · exact congrArg (Quot.lift (fun a : F × TriangleVertex 2 => side a.1 (Checks.midpointSide a.2))
      fun a b h => ((Checks.vertexGlued_two_iff ..).1 h).2) h
  · by_cases hab : a = b
    · rw [hab]
    · exact Quot.sound ((Checks.vertexGlued_two_iff ..).2 ⟨hab, h⟩)

/-- The arrow between two middle points of the sides of a triangle. -/
theorem triangleExchange_two {p r : TriangleVertex 2} (h : p ≠ r) :
    triangleExchange p.toSmallVertex r.toSmallVertex = 1 ∨
      triangleExchange p.toSmallVertex r.toSmallVertex = -1 := by
  revert p r
  decide

omit [DecidableEq F] in
/-- An internal edge between two faces has no other vertices of faces on it. -/
theorem eq_or_eq_of_mk_eq (hle : SideLeTwo side) {v : Quot (VertexGlued side 2)} {f g h : F}
    (hfg : f ≠ g) {p r s : TriangleVertex 2} (h1 : v = Quot.mk _ (f, p))
    (h2 : v = Quot.mk _ (g, r)) (h3 : Quot.mk _ (h, s) = v) :
    (h = f ∧ s = p) ∨ (h = g ∧ s = r) := by
  have e1 := (mk_two_eq_mk_iff _ _).1 (h3.trans h1)
  have e2 := (mk_two_eq_mk_iff _ _).1 (h1.symm.trans h2)
  rcases hle (h, _) (f, _) (g, _) e1 e2 with e | e | e
  · exact .inl ⟨congrArg Prod.fst e, Checks.bijective_midpointSide.1 (congrArg Prod.snd e)⟩
  · exact absurd (congrArg Prod.fst e) hfg
  · exact .inr ⟨congrArg Prod.fst e, Checks.bijective_midpointSide.1 (congrArg Prod.snd e)⟩

omit [DecidableEq F] in
/-- **The diagonals of a pentagon** are different and joined by one arrow. -/
theorem exchange_of_isPentagon {S : Type*} [TopologicalSpace S] [Fintype F]
    {T : IdealTriangulation S F E} {d d' : InnerVertex T.side 2} (h : IsPentagon T d d') :
    d ≠ d' ∧ (mTriangulationExchange T 2 d d' = 1 ∨ mTriangulationExchange T 2 d d' = -1) := by
  obtain ⟨hne, f, hf, ⟨p, r, h1, h2⟩, p', r', h3, h4⟩ := h
  have h01 : f 0 ≠ f 1 := fun e => by simpa using hf e
  have h12 : f 1 ≠ f 2 := fun e => by simpa using hf e
  have h02 : f 0 ≠ f 2 := fun e => by simpa using hf e
  have hd : ∀ {g s}, Quot.mk _ (g, s) = d.1 → (g = f 0 ∧ s = p) ∨ (g = f 1 ∧ s = r) :=
    fun e => eq_or_eq_of_mk_eq T.sideLeTwo h01 h1 h2 e
  have hd' : ∀ {g s}, Quot.mk _ (g, s) = d'.1 → (g = f 1 ∧ s = p') ∨ (g = f 2 ∧ s = r') :=
    fun e => eq_or_eq_of_mk_eq T.sideLeTwo h12 h3 h4 e
  have hrp : r ≠ p' := by
    rintro rfl
    exact hne (Subtype.ext (h2.trans h3.symm))
  refine ⟨hne, ?_⟩
  classical
  have key : mTriangulationExchange T 2 d d' =
      triangleExchange r.toSmallVertex p'.toSmallVertex := by
    rw [mTriangulationExchange_apply, Finset.sum_eq_single (f 1), Finset.sum_eq_single r,
      Finset.sum_eq_single p', if_pos ⟨h2.symm, h3.symm⟩]
    · refine fun s _ hs => if_neg fun e => ?_
      rcases hd' e.2 with e | e
      exacts [hs e.2, h12 e.1]
    · simp
    · refine fun s _ hs => Finset.sum_eq_zero fun t _ => if_neg fun e => ?_
      rcases hd e.1 with e | e
      exacts [h01 e.1.symm, hs e.2]
    · simp
    · refine fun g _ hg => Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun t _ =>
        if_neg fun e => ?_
      rcases hd e.1 with e₁ | e₁
      · rcases hd' e.2 with e₂ | e₂
        exacts [hg e₂.1, h02 (e₁.1.symm.trans e₂.1)]
      · exact hg e₁.1
    · simp
  rw [key]
  exact triangleExchange_two hrp

end FurtherTheorems.QuantumDouble
