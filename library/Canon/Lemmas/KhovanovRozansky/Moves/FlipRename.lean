/-
The dart wiring of a tangle diagram with a strand moved across a triangle.
-/
import Canon.Lemmas.KhovanovRozansky.Moves.FrameWiring
import Canon.Lemmas.KhovanovRozansky.Moves.MultiContract
import Canon.Lemmas.KhovanovRozansky.Moves.Relabel
import Canon.Lemmas.Tangle.CodeMoves

/-!
# The dart wiring of a flipped triangle

Moving a strand across a triangle of a tangle diagram conjugates the arcs of the diagram by the
exchange of passages `TangleB.RawPD.trianglePerm` and keeps the crossings.  Read on the dart wiring,
with the variables renamed by the inverse of the exchange, this is a change of the codes of the
crossings only: the arcs along the edges and the circles are those of the diagram itself.

## Main results

* `KhovanovRozansky.trianglePerm_inr`: the exchange of passages keeps the end points.
* `KhovanovRozansky.crossingCode_flipTriangle`: a crossing of the flipped diagram has the code it
  has in the diagram.
* `KhovanovRozansky.dartCodes_flipTriangle_map_perm`: the dart wiring of the flipped diagram,
  renamed, is a permutation of the dart wiring of the diagram with renamed crossing codes.
* `KhovanovRozansky.WiringCalculus.complexEquiv_dartComplex_flipTriangle_rename`: the complex of
  the dart wiring of the flipped diagram is equivalent to the complex of that wiring.
* `KhovanovRozansky.perm_renamed_frame`: a dart wiring in which the codes of some crossings are
  renamed is, up to the order, their renamed local wiring in frame coordinates followed by the
  rest of the dart wiring.
* `KhovanovRozansky.WiringCalculus.complexEquiv_dartComplex_flipTriangle_frame`: the complex of
  the dart wiring of the flipped diagram is equivalent to the complex of the wiring made of the
  renamed local wiring and the rest of the dart wiring of the diagram.
-/

open MatrixFactorization

namespace KhovanovRozansky

variable {a b : ℕ} {n : ℕ}

/-- The exchange of passages at a triangle keeps the end points of the diagram. -/
theorem trianglePerm_inr (D : TangleB.RawPD a b) (p q s : D.Crossing × ZMod 4)
    (e : Fin a ⊕ Fin b) : D.trianglePerm p q s (Sum.inr e) = Sum.inr e := by
  simp only [TangleB.RawPD.trianglePerm, Equiv.Perm.mul_apply,
    Equiv.swap_apply_of_ne_of_ne Sum.inr_ne_inl Sum.inr_ne_inl]

/-- The inverse of the exchange of passages at a triangle keeps the end points. -/
theorem trianglePerm_symm_inr (D : TangleB.RawPD a b) (p q s : D.Crossing × ZMod 4)
    (e : Fin a ⊕ Fin b) : (D.trianglePerm p q s).symm (Sum.inr e) = Sum.inr e := by
  rw [Equiv.symm_apply_eq, trianglePerm_inr]

/-- A crossing of the diagram with a triangle flipped has the same code as in the diagram, when
the directions are the same. -/
theorem crossingCode_flipTriangle (D : TangleB.RawPD a b) (o : D.Orientation)
    (p q s : D.Crossing × ZMod 4) (o' : (D.flipTriangle p q s).Orientation)
    (ho' : ∀ d, o'.out d = o.out d) (c : D.Crossing) :
    Raw.crossingCode (D.flipTriangle p q s) o' c = Raw.crossingCode D o c := by
  have hi : Raw.outIndex o' c = Raw.outIndex o c := by
    unfold Raw.outIndex
    rw [ho', ho']
  unfold Raw.crossingCode Raw.isPositive
  rw [hi]
  rfl

/-- **The dart wiring of a flipped triangle.**  The dart wiring of the diagram with a strand
moved across a triangle, with its variables renamed by the inverse of the exchange of passages,
is a permutation of the dart wiring of the diagram in which the codes of the crossings are
renamed in this way: the arcs along the edges and the circles are not changed. -/
theorem dartCodes_flipTriangle_map_perm (D : TangleB.RawPD a b) (o : D.Orientation)
    (p q s : D.Crossing × ZMod 4) (o' : (D.flipTriangle p q s).Orientation)
    (ho' : ∀ d, o'.out d = o.out d)
    (hout : ∀ d, o.out (D.trianglePerm p q s d) = o.out d) :
    ((Raw.dartCodes (D.flipTriangle p q s) o').map
        (PieceCode.map (D.trianglePerm p q s).symm)).Perm
      ((List.finRange D.numCrossings).map
          (fun c => (Raw.crossingCode D o c).map (D.trianglePerm p q s).symm) ++
        Raw.edgeCodes D o ++ List.replicate D.loops PieceCode.circle) := by
  have hflat : ((List.finRange (D.flipTriangle p q s).numCrossings).flatMap fun c =>
        if c ∈ ([] : List (D.flipTriangle p q s).Crossing) then
          Raw.throughCodes (D.flipTriangle p q s) o' c
        else [Raw.crossingCode (D.flipTriangle p q s) o' c]) =
      (List.finRange D.numCrossings).map (Raw.crossingCode D o) := by
    rw [← List.flatMap_pure_eq_map]
    refine List.flatMap_congr fun c _ => ?_
    rw [if_neg List.not_mem_nil, crossingCode_flipTriangle D o p q s o' ho' c]
    rfl
  unfold Raw.dartCodes Raw.dartCodesErased
  rw [hflat, List.map_append, List.map_append]
  refine (List.Perm.append ?_ ?_).append ?_
  · -- the crossings
    rw [List.map_map]
    exact List.Perm.refl _
  · -- the arcs along the edges
    unfold Raw.edgeCodes
    rw [List.map_map]
    have h2 : (PieceCode.map (D.trianglePerm p q s).symm ∘
          fun d => PieceCode.arc d ((D.flipTriangle p q s).edge d)) =
        (fun d => PieceCode.arc d (D.edge d)) ∘ (D.trianglePerm p q s).symm :=
      funext fun d => by
        change PieceCode.arc ((D.trianglePerm p q s).symm d)
            ((D.trianglePerm p q s).symm
              (D.trianglePerm p q s (D.edge ((D.trianglePerm p q s).symm d)))) = _
        rw [Equiv.symm_apply_apply]
        rfl
    rw [h2, ← List.map_map]
    refine List.Perm.map _ ?_
    have h3 : ((Raw.allDarts (D.flipTriangle p q s)).filter fun d => o'.out d).map
          (D.trianglePerm p q s).symm =
        ((Raw.allDarts D).map (D.trianglePerm p q s).symm).filter fun d => o.out d := by
      rw [List.filter_map]
      congr 1
      refine List.filter_congr fun d _ => ?_
      simp only [Function.comp_apply]
      rw [ho', ← hout ((D.trianglePerm p q s).symm d), Equiv.apply_symm_apply]
    rw [h3]
    refine List.Perm.filter _ ?_
    exact (List.perm_ext_iff_of_nodup
      ((nodup_allDarts D).map (D.trianglePerm p q s).symm.injective)
      (nodup_allDarts D)).2 fun d =>
      ⟨fun _ => Raw.mem_allDarts D d, fun _ => List.mem_map.2
        ⟨D.trianglePerm p q s d, Raw.mem_allDarts D _, Equiv.symm_apply_apply _ d⟩⟩
  · -- the circles
    rw [List.map_replicate]
    exact List.Perm.refl _

/-- **The complex of the dart wiring of a flipped triangle.**  The complex of the dart wiring of
the diagram with a strand moved across a triangle is equivalent to the complex of the dart wiring
of the diagram in which the codes of the crossings are renamed by the inverse of the exchange of
passages. -/
theorem WiringCalculus.complexEquiv_dartComplex_flipTriangle_rename (C : WiringCalculus n)
    (D : TangleB.RawPD a b) (o : D.Orientation) (p q s : D.Crossing × ZMod 4)
    (o' : (D.flipTriangle p q s).Orientation) (ho' : ∀ d, o'.out d = o.out d)
    (hout : ∀ d, o.out (D.trianglePerm p q s d) = o.out d) (ε : Fin a ⊕ Fin b → Bool) :
    ComplexEquiv (Raw.dartComplex n (D.flipTriangle p q s) o' ε)
      (wiringComplex n
        ((List.finRange D.numCrossings).map
            (fun c => (Raw.crossingCode D o c).map (D.trianglePerm p q s).symm) ++
          Raw.edgeCodes D o ++ List.replicate D.loops PieceCode.circle)
        (Sum.inr : Fin a ⊕ Fin b → D.Dart) (boundaryPotential n ε)) := by
  unfold Raw.dartComplex
  have h1 := C.mapEquiv (D.trianglePerm p q s).symm (Raw.dartCodes (D.flipTriangle p q s) o')
    (Sum.inr : Fin a ⊕ Fin b → D.Dart) (boundaryPotential n ε)
  have h2 : (⇑(D.trianglePerm p q s).symm ∘ (Sum.inr : Fin a ⊕ Fin b → D.Dart)) = Sum.inr :=
    funext fun e => trianglePerm_symm_inr D p q s e
  rw [h2] at h1
  exact h1.trans (C.perm (dartCodes_flipTriangle_map_perm D o p q s o' ho' hout) _ _)

section

variable (D : TangleB.RawPD a b) (o : D.Orientation) {k : ℕ} {cs : Fin k → D.Crossing}
  (hcs : Function.Injective cs) {es : List ((Fin k × ZMod 4) × (Fin k × ZMod 4))}
  (hes : ∀ p ∈ es, o.out (frameDart D o cs p.1) = true ∧
    D.edge (frameDart D o cs p.1) = frameDart D o cs p.2)
  (hnd : (es.map Prod.fst).Nodup)
  (g : D.Dart → D.Dart) (τ : Fin k × ZMod 4 → Fin k × ZMod 4)
  (hτ : ∀ x, g (frameDart D o cs x) = frameDart D o cs (τ x))
  (hg : ∀ c, (∀ i, cs i ≠ c) → ∀ t, g (Sum.inl (c, t)) = Sum.inl (c, t))

include hcs hes hnd hτ hg in
/-- **A dart wiring with renamed crossing codes, in frame coordinates.**  Let `g` rename the
darts of a diagram so that it acts on the darts of the crossings `cs` as `τ` does on their frame
coordinates and keeps the darts of the other crossings.  Then the dart wiring in which the code
of every crossing is renamed by `g`, the arcs along the edges being kept, is up to the order of
its factors the local wiring of `cs` and the edges `es` with its crossing codes renamed by `τ`,
at the darts of the diagram, followed by the rest of the dart wiring. -/
theorem perm_renamed_frame :
    ((List.finRange D.numCrossings).map (fun c => (Raw.crossingCode D o c).map g) ++
        Raw.edgeCodes D o ++ List.replicate D.loops PieceCode.circle).Perm
      (((List.ofFn fun i => (frameCrossing (Raw.isPositive D o (cs i)) i).map τ) ++
          es.map fun p : (Fin k × ZMod 4) × (Fin k × ZMod 4) => PieceCode.arc p.1 p.2).map
            (PieceCode.map (frameDart D o cs)) ++
        frameRest D o cs es) := by
  have h1 : (List.ofFn fun i => (frameCrossing (Raw.isPositive D o (cs i)) i).map τ).map
      (PieceCode.map (frameDart D o cs)) =
      (List.ofFn cs).map (fun c => (Raw.crossingCode D o c).map g) := by
    rw [List.map_ofFn, List.map_ofFn]
    congr 1
    funext i
    simp only [Function.comp_apply]
    rw [← map_frameCrossing D o cs i, PieceCode.map_map, PieceCode.map_map]
    simp only [frameCrossing, PieceCode.map, Function.comp_apply, hτ]
  have h2 : (List.ofFn cs).Perm
      ((List.finRange D.numCrossings).filter fun c => ¬ ∀ i, cs i ≠ c) := by
    refine (List.perm_ext_iff_of_nodup (List.nodup_ofFn.2 hcs)
      ((List.nodup_finRange _).filter _)).2 fun c => ?_
    simp [List.mem_ofFn]
  have h3 := List.filter_append_perm (fun c => decide (∀ i, cs i ≠ c))
    (List.finRange D.numCrossings)
  have h4 : ((List.finRange D.numCrossings).filter fun c => decide (∀ i, cs i ≠ c)).map
      (fun c => (Raw.crossingCode D o c).map g) =
      ((List.finRange D.numCrossings).filter fun c => ∀ i, cs i ≠ c).map
        (Raw.crossingCode D o) := by
    refine List.map_congr_left fun c hc => ?_
    have hc' := (List.mem_filter.1 hc).2
    simp only [decide_eq_true_eq] at hc'
    simp only [Raw.crossingCode, PieceCode.map, hg c hc']
  have hcross : ((List.finRange D.numCrossings).map (fun c => (Raw.crossingCode D o c).map g)).Perm
      ((List.ofFn fun i => (frameCrossing (Raw.isPositive D o (cs i)) i).map τ).map
          (PieceCode.map (frameDart D o cs)) ++
        ((List.finRange D.numCrossings).filter fun c => ∀ i, cs i ≠ c).map
          (Raw.crossingCode D o)) := by
    rw [h1]
    refine (h3.symm.map _).trans ?_
    rw [List.map_append, h4]
    refine List.perm_append_comm.trans (List.Perm.append_right _ ?_)
    refine List.Perm.map _ (List.Perm.trans ?_ h2.symm)
    refine List.Perm.of_eq (List.filter_congr fun c _ => ?_)
    rw [decide_not]
  unfold frameRest
  rw [List.map_append, ← List.append_assoc]
  refine List.Perm.append_right _ ?_
  refine (hcross.append (perm_edgeCodes_frame D o hcs hes hnd)).trans ?_
  simp only [List.append_assoc]
  exact List.Perm.append_left _ (List.perm_append_comm_assoc _ _ _)

end

/-- **The complex of the dart wiring of a flipped triangle, in frame coordinates.**  Let `cs` be
crossings of an oriented tangle diagram that contain the three crossings of a triangle, `es`
edges between their darts, and let the inverse of the exchange of passages act on the darts of
`cs` as `τ` does on their frame coordinates.  Then the complex of the dart wiring of the diagram
with the triangle flipped is equivalent to the complex of the wiring made of the local wiring of
`cs` and `es` with its crossing codes renamed by `τ`, followed by the rest of the dart wiring of
the diagram. -/
theorem WiringCalculus.complexEquiv_dartComplex_flipTriangle_frame (C : WiringCalculus n)
    (D : TangleB.RawPD a b) (o : D.Orientation) (p q s : D.Crossing × ZMod 4)
    (o' : (D.flipTriangle p q s).Orientation) (ho' : ∀ d, o'.out d = o.out d)
    (hout : ∀ d, o.out (D.trianglePerm p q s d) = o.out d) (ε : Fin a ⊕ Fin b → Bool)
    {k : ℕ} {cs : Fin k → D.Crossing} (hcs : Function.Injective cs)
    {es : List ((Fin k × ZMod 4) × (Fin k × ZMod 4))}
    (hes : ∀ e ∈ es, o.out (frameDart D o cs e.1) = true ∧
      D.edge (frameDart D o cs e.1) = frameDart D o cs e.2)
    (hnd : (es.map Prod.fst).Nodup) (τ : Fin k × ZMod 4 → Fin k × ZMod 4)
    (hτ : ∀ x, (D.trianglePerm p q s).symm (frameDart D o cs x) = frameDart D o cs (τ x))
    (hg : ∀ c, (∀ i, cs i ≠ c) → ∀ t,
      (D.trianglePerm p q s).symm (Sum.inl (c, t)) = Sum.inl (c, t)) :
    ComplexEquiv (Raw.dartComplex n (D.flipTriangle p q s) o' ε)
      (wiringComplex n
        (((List.ofFn fun i => (frameCrossing (Raw.isPositive D o (cs i)) i).map τ) ++
            es.map fun e : (Fin k × ZMod 4) × (Fin k × ZMod 4) => PieceCode.arc e.1 e.2).map
              (PieceCode.map (frameDart D o cs)) ++
          frameRest D o cs es)
        (Sum.inr : Fin a ⊕ Fin b → D.Dart) (boundaryPotential n ε)) :=
  (C.complexEquiv_dartComplex_flipTriangle_rename D o p q s o' ho' hout ε).trans
    (C.perm (perm_renamed_frame D o hcs hes hnd _ τ hτ hg) _ _)

end KhovanovRozansky
