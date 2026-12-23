import Canon.Lemmas.FurtherNotions.SingularManifold.Basic

/-!
# The points of pulled back links

The pullback of the links to a stratum is glued from cut-open strata.  Every point of it is one of
the open stratum of some codimension: from a wall inside the link one goes to the point beneath.

## Main results

* `StructuredSingularityDatum.collapse_mem_linkVectors`: there is a point beneath.
* `StratifiedFrames.exists_mem_openLinkPoints`: every point is in an open stratum.
-/

open Bundle HigherBord

namespace CobordismSingularities

variable {n k : ℕ}

/-- A point of a stratum of a link on a wall inside the link lies over a point of the deeper
stratum. -/
theorem StructuredSingularityDatum.collapse_mem_linkVectors (X : StructuredSingularityDatum n k)
    {i : Fin k} {j : Fin ((i : ℕ) + 1)} {x : (X.bundle i.succ).Base} {e : PointVector}
    (h : (x, e) ∈ X.toStructuredShape.linkVectors i j) {i' : Fin (i : ℕ)} (hj : (j : ℕ) ≤ i')
    (h0 : e.1 (radialCoord i i') = 0) :
    (x, ((stratumCoords i ((i' : ℕ) + 1)).indicator e.1, 0)) ∈
      X.toStructuredShape.linkVectors i i'.succ := by
  obtain ⟨⟨⟨e, b, ⟨x', w⟩⟩, y⟩, hz, he⟩ := h
  obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 he
  obtain ⟨⟨x₀, B⟩, hα⟩ := (X.bundle i.succ).exists_frame x'
  obtain rfl : x₀ = x' := hα
  obtain ⟨t, hh, ht⟩ := exists_mem_boxFamily_linkIntervals n i
  let s : ExtSimplex 0 := ExtSimplex.vertex 0
  have hc := (X.mem_frameCylinder_iff i j ⟨x₀, B⟩ (ht s) hh e b (B.repr w) y).2
    ((congrArg (fun v => ((e, (b, (⟨x₀, v⟩ : (X.bundle i.succ).Total))), y) ∈ X.link i j)
      (LinearIsometryEquiv.symm_apply_apply B.repr w)).mpr hz)
  let p : (X.toStructuredShape.truncate i i.isLt.le).Tuple 1
      (fun d => (morphismIndex n i d).len) 0 :=
    ⟨⟨linkIntervals n i, fun j _ => X.toStructuredShape.frameCylinder i ⟨x₀, B⟩ j,
      fun i' j _ => X.toStructuredShape.frameWalls i ⟨x₀, B⟩ i' j⟩,
      (X.isLink i ⟨x₀, B⟩).isTuple (X.isDatumShape.truncate i.isLt.le)⟩
  obtain ⟨zS, ⟨-, -, b', v', -, hl⟩, hS⟩ := p.collapse_mem (0 : Fin 1) hc (i := i') hj h0
  exact X.zero_vector_mem_linkVectors i i'.succ (e := (_, zS.1.2.1))
    ⟨_, hl, Prod.ext rfl (Prod.ext (congrArg Prod.fst hS :) rfl)⟩

variable {X : StructuredSingularityDatum n k} {M : Type} [TopologicalSpace M]

/-- Every point of the pulled back links is one of the open stratum of some codimension: where a
radial coordinate vanishes there is a point beneath. -/
theorem StratifiedFrames.exists_mem_openLinkPoints (S : StratifiedFrames X M) (i : Fin k)
    (a : S.Links i) : ∃ j, ∃ x ∈ S.openLinkPoints i j, a = .mk j x := by
  obtain ⟨⟨j₀, x₀⟩, rfl⟩ := Quot.exists_rep a
  let A : Set (Fin ((i : ℕ) + 1)) := {j | ∃ x : S.linkPoints i j, GluedSpace.mk j₀ x₀ = .mk j x}
  obtain ⟨j, ⟨x, hx⟩, hmax⟩ := A.toFinite.exists_maximalFor id A ⟨j₀, x₀, rfl⟩
  refine ⟨j, x, fun i' hj h0 => ?_, hx⟩
  have hy : ((stratumCoords i ((i' : ℕ) + 1)).indicator x.1.1, x.1.2) ∈ S.linkPoints i i'.succ :=
    X.collapse_mem_linkVectors x.2 hj h0
  exact (Nat.lt_succ_of_le hj).not_ge (Fin.le_def.1 (hmax (j := i'.succ)
    ⟨⟨_, hy⟩, hx.trans (Quot.sound (.mk hj x _ h0 rfl))⟩ (hj.trans (Nat.le_succ _))))

end CobordismSingularities
