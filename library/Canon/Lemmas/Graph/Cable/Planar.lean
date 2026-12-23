import Canon.Lemmas.Graph.Cable.Basic
import Canon.Lemmas.Graph.PlanarEdgeList
import Canon.Lemmas.Graph.TruncationPlanar

/-!
# The cable graphs of a code are planar

The cable graph of a four-valent map is the graph of the truncation of the map, and the second
cable is the cable graph of the medial map of that truncation. Truncation and the medial map
keep genus zero, and the edge list of the truncation of a map of genus zero is planar. So the
two cables of the code of a link diagram, whose map has genus zero, are planar instances.

* `Graph.Cable.isPlanarInstance_graph`: the cable graph of a map of genus zero.
* `Graph.Cable.isPlanarInstance_graph₂`: the second cable of a map of genus zero.
* `Graph.Cable.isPlanarInstance_ofCode`, `Graph.Cable.isPlanarInstance_ofCode₂`: the two cables
  of the code of a diagram.
-/

namespace Graph.Cable

open CombinatorialMapB Diagram Equiv

/-- **The cable graph of a map of genus zero is a planar instance.** Let `ε`, a pairing without
fixed points, and `ρ` be the arcs and the rotation of a map of genus zero on numbered darts.
The cable graph of the map, with any classes of its edges, is a planar instance. -/
theorem isPlanarInstance_graph {N r : ℕ} (ε ρ : Perm (Fin N)) (hε : ∀ d, ε (ε d) = d)
    (hε' : ∀ d, ε d ≠ d) (h : IsGenusZero ρ ε) (c₀ : Fin r) (cl : Fin N → Fin r) :
    IsPlanarInstance (graph ε ρ c₀ cl).toSym := by
  refine isPlanar_toGraph_truncation (ρ := ρ) (ε := ε) h hε (ν := id) Function.injective_id
    (P := (List.finRange N).filter fun d => d < ε d) ((List.nodup_finRange N).filter _)
    (fun d => ?_) (List.nodup_finRange N) List.mem_finRange _ ?_
  · simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq, hε, not_lt]
    exact ⟨fun h => h.le, fun h => lt_of_le_of_ne h (hε' d).symm⟩
  · simp only [Classed.toSym, graph, List.map_append, List.map_map, id]
    congr 1 <;> refine List.map_congr_left fun d _ => ?_ <;>
      exact Sym2.sortEquiv.symm_apply_apply _

/-- The map of a code on the numbers of its darts has genus zero. -/
theorem isGenusZero_permCongr_dartEquiv (D : PD) :
    IsGenusZero (D.dartEquiv.permCongr D.rotPerm) (D.dartEquiv.permCongr D.edgePerm) :=
  (isGenusZero_permCongr_iff D.dartEquiv D.rotPerm D.edgePerm).2 D.isGenusZero

/-- **The first cable of a code is a planar instance.** -/
theorem isPlanarInstance_ofCode (D : PD) : IsPlanarInstance (ofCode D).toSym := by
  refine isPlanarInstance_graph (D.dartEquiv.permCongr D.edgePerm)
    (D.dartEquiv.permCongr D.rotPerm) (fun d => ?_) (fun d hd => ?_)
    (isGenusZero_permCongr_dartEquiv D) 0 (classFin D)
  · rw [permCongr_apply, permCongr_apply, symm_apply_apply]
    exact (congrArg D.dartEquiv (D.edge_edge _)).trans (D.dartEquiv.apply_symm_apply d)
  · rw [permCongr_apply] at hd
    exact D.edge_ne _ ((eq_symm_apply _).2 hd)

/-- The darts of the truncation of a map on numbered darts in their two namings: the end of the
arc at `d` is `(d, 0)`, the end at `d` of the corner edge to the next dart is `(d, 1)`, the end
at `d` of the corner edge from the dart before is `(d, 2)`. -/
def truncEquiv (N : ℕ) : Fin N ⊕ Fin N × Bool ≃ Fin N × Fin 3 where
  toFun
    | Sum.inl d => (d, 0)
    | Sum.inr (d, true) => (d, 1)
    | Sum.inr (d, false) => (d, 2)
  invFun y :=
    if y.2 = 0 then Sum.inl y.1 else if y.2 = 1 then Sum.inr (y.1, true) else Sum.inr (y.1, false)
  left_inv := by rintro (d | ⟨d, _ | _⟩) <;> rfl
  right_inv := by
    rintro ⟨d, t⟩
    fin_cases t <;> rfl

/-- The pairing of the corners of the truncation in the two namings of its darts. -/
theorem truncEquiv_medFlip {N : ℕ} (z : (Fin N × Fin 3) × Bool) :
    ((truncEquiv N).prodCongr (Equiv.refl Bool)) (CombinatorialMapB.medFlip truncRot
      (((truncEquiv N).prodCongr (Equiv.refl Bool)).symm z)) = medFlip z := by
  obtain ⟨⟨d, t⟩, s⟩ := z
  fin_cases t <;> cases s <;> rfl

/-- The rotation of the medial map of the truncation in the two namings of its darts. -/
theorem truncEquiv_medRot {N : ℕ} (ε ρ : Perm (Fin N)) (z : (Fin N × Fin 3) × Bool) :
    ((truncEquiv N).prodCongr (Equiv.refl Bool)) (CombinatorialMapB.medRot
      (CombinatorialMapB.truncFlip ρ ε) (((truncEquiv N).prodCongr (Equiv.refl Bool)).symm z)) =
      medRot (truncFlip ε ρ ρ.symm) z := by
  obtain ⟨⟨d, t⟩, s⟩ := z
  fin_cases t <;> cases s <;> rfl

/-- **The second cable of a map of genus zero is a planar instance**: it is the cable graph of
the medial map of the truncation of the map, which has genus zero. -/
theorem isPlanarInstance_graph₂ {N : ℕ} (ε ρ : Perm (Fin N)) (h : IsGenusZero ρ ε)
    (cl : Fin N → Fin 5) : IsPlanarInstance (graph₂ ε ρ ρ.symm cl).toSym := by
  set e : (Fin N ⊕ Fin N × Bool) × Bool ≃ Fin (N * 3 * 2) :=
    ((truncEquiv N).prodCongr (Equiv.refl Bool)).trans (cornerEquiv N) with he
  have h₁ : (fun i => cornerEquiv N (medFlip ((cornerEquiv N).symm i))) =
      ⇑(e.permCongr (CombinatorialMapB.medFlip truncRot)) := funext fun i =>
    (congrArg (cornerEquiv N) (truncEquiv_medFlip ((cornerEquiv N).symm i))).symm
  have h₂ : (fun i => cornerEquiv N (medRot (truncFlip ε ρ ρ.symm) ((cornerEquiv N).symm i))) =
      ⇑(e.permCongr (CombinatorialMapB.medRot (CombinatorialMapB.truncFlip ρ ε))) :=
    funext fun i => (congrArg (cornerEquiv N) (truncEquiv_medRot ε ρ ((cornerEquiv N).symm i))).symm
  have hinv : ∀ z : (Fin N ⊕ Fin N × Bool) × Bool,
      CombinatorialMapB.medFlip truncRot (CombinatorialMapB.medFlip truncRot z) = z := by
    rintro ⟨y, _ | _⟩
    · exact Prod.ext (truncRot.apply_symm_apply y) rfl
    · exact Prod.ext (truncRot.symm_apply_apply y) rfl
  have hne : ∀ z : (Fin N ⊕ Fin N × Bool) × Bool, CombinatorialMapB.medFlip truncRot z ≠ z := by
    rintro ⟨y, _ | _⟩ hz
    · exact Bool.noConfusion (congrArg Prod.snd hz)
    · exact Bool.noConfusion (congrArg Prod.snd hz)
  unfold graph₂
  rw [h₁, h₂]
  refine isPlanarInstance_graph _ _ (fun d => ?_) (fun d hd => ?_)
    ((isGenusZero_permCongr_iff e _ _).2 h.truncation.medial) 0 _
  · rw [permCongr_apply, permCongr_apply, symm_apply_apply, hinv, apply_symm_apply]
  · rw [permCongr_apply] at hd
    exact hne _ ((eq_symm_apply _).2 hd)

/-- **The second cable of a code is a planar instance.** -/
theorem isPlanarInstance_ofCode₂ (D : PD) : IsPlanarInstance (ofCode₂ D).toSym :=
  isPlanarInstance_graph₂ (D.dartEquiv.permCongr D.edgePerm) (D.dartEquiv.permCongr D.rotPerm)
    (isGenusZero_permCongr_dartEquiv D) (classFin D)

end Graph.Cable
