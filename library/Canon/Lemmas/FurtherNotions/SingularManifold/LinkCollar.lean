import Canon.Lemmas.FurtherNotions.SingularManifold.WallMap

/-!
# The collars of the links of a singularity datum

Near a label the links are, near the walls inside them, the products of these walls with the radial
half-line, up to a common width: a point and a vector of a link are given by those of the deeper
stratum of the link, those of the link there, a radial coordinate and a radial component.  So a small
radial coordinate can be changed.

## Main results

* `StructuredSingularityDatum.exists_forall_mem_link_iff`: the links near their walls.
* `StructuredSingularityDatum.exists_link_collar`: a small radial coordinate can be changed.
-/

open Bundle HigherBord Set

namespace CobordismSingularities.StructuredSingularityDatum

variable {n k : ℕ} {X : StructuredSingularityDatum n k} {i : Fin k}

/-- With vectors their points are on a wall inside a link. -/
theorem zero_mem_linkWall {i' : Fin (i : ℕ)} {j : Fin ((i' : ℕ) + 1)} {a : (X.bundle i.succ).Base}
    {q q' p : PointVector} (h : (((a, q), q'), p) ∈ X.linkWall i i' j) :
    (((a, (q.1, 0)), (q'.1, 0)), (p.1, 0)) ∈ X.linkWall i i' j := by
  obtain ⟨α, rfl⟩ := (X.bundle i.succ).exists_frame a
  obtain ⟨t, hh, ht⟩ := exists_mem_boxFamily_linkIntervals n i
  have hm : (((((q.1, (t, ExtSimplex.vertex 0)), (q.2, 0)), q'), p) : WallGraph n 0) ∈
      (X.linkTuple i α).walls i' j 0 := ⟨ht _, fun d hd => ⟨hh d hd, rfl⟩, h⟩
  obtain ⟨hq, hqe⟩ := of_mem_walls hm
  have := mem_walls_wallMap hq
  rw [← hqe] at this
  exact this.2.2

variable (X i)

/-- Near a label the links are, near the walls inside them, the products of the walls with the
radial half-line, up to a common width. -/
theorem exists_forall_mem_link_iff (x₀ : (X.bundle i.succ).Base) :
    ∃ (U : Set (X.bundle i.succ).Base) (ε : ℝ), IsOpen U ∧ x₀ ∈ U ∧ 0 < ε ∧
      ∀ (i' : Fin (i : ℕ)) (j : Fin ((i' : ℕ) + 1)) (e : PointVector) (b : ℝ)
        (v : (X.bundle i.succ).Total)
        (z : (X.bundle (j.castLE (Nat.succ_le_succ (i'.castLE i.isLt.le).isLt.le))).Total),
        v.proj ∈ U → e.1 (radialCoord i i') < ε →
        (((e, (b, v)), z) ∈ X.link i (j.castLE (Nat.succ_le_succ i'.isLt.le)) ↔
          ∃ (q q' p : PointVector) (y : (X.bundle (i'.castLE i.isLt.le).succ).Total) (a b' : ℝ),
            ((q, (b, v)), y) ∈ X.link i i'.succ ∧
            ((q', (b', y)), z) ∈ X.link (i'.castLE i.isLt.le) j ∧
            (((v.proj, q), q'), p) ∈ X.linkWall i i' j ∧ 0 ≤ a ∧
            e = (Pi.single (radialCoord i i') a + p.1, Pi.single (radialCoord i i') b' + p.2)) := by
  obtain ⟨U, r, ε, hU, hx, hε, -, H⟩ := (X.isLinkBundle i).2.2.2 x₀
  refine ⟨U, ε, hU, hx, hε, fun i' j e b v z hv he => ?_⟩
  obtain ⟨a, v⟩ := v
  obtain ⟨⟨a', B⟩, hα⟩ := (X.bundle i.succ).exists_frame a
  obtain rfl : a' = a := hα
  obtain ⟨t, hh, ht⟩ := exists_mem_boxFamily_linkIntervals n i
  have hB : B.repr.symm (B.repr v) = v := B.repr.symm_apply_apply v
  have hmem : ∀ {j : Fin ((i : ℕ) + 1)} (e : PointVector)
      (z : (X.bundle (j.castLE (Nat.succ_le_succ i.isLt.le))).Total),
      ((((e.1, (t, ExtSimplex.vertex 0)), (e.2, linkDirection n i b (B.repr v))), z) :
        (X.toStructuredShape.truncate i i.isLt.le).Graph j 0) ∈
          X.toStructuredShape.frameCylinder i ⟨a', B⟩ j ↔
        ((e, (b, (⟨a', v⟩ : (X.bundle i.succ).Total))), z) ∈ X.link i j := by
    intro j e z
    rw [X.mem_frameCylinder_iff i j ⟨a', B⟩ (ht _) hh]
    exact iff_of_eq (congrArg (fun v => ((e, (b, (⟨a', v⟩ : (X.bundle i.succ).Total))), z) ∈
      X.link i j) hB)
  have hcol := (H ⟨a', B⟩ hv).1 i' j
    (((e.1, (t, ExtSimplex.vertex 0)), (e.2, linkDirection n i b (B.repr v))), z) he
  rw [← hmem]
  refine hcol.trans ⟨?_, ?_⟩
  · rintro ⟨⟨⟨⟨q₁, ts⟩, ⟨q₂, τ⟩⟩, y⟩, hS, ⟨⟨q', p'⟩, z'⟩, hE, p, hp, a, b', ha, hb, h1, h2, h3⟩
    obtain rfl : p' = (b', y) := hb
    obtain rfl : z = z' := h3
    obtain rfl : (t, ExtSimplex.vertex 0) = ts := congrArg Prod.snd h1
    obtain rfl : linkDirection n i b (B.repr v) = τ := congrArg Prod.snd h2
    exact ⟨(q₁, q₂), q', p, y, a, b', (hmem _ _).1 hS, hE, hp.2.2, ha,
      Prod.ext (congrArg Prod.fst h1 :) (congrArg Prod.fst h2 :)⟩
  · rintro ⟨q, q', p, y, a, b', hS, hE, hp, ha, rfl⟩
    exact ⟨_, (hmem (j := i'.succ) q y).2 hS, _, hE, p, ⟨ht _, fun d hd => ⟨hh d hd, by
      simp [linkDirection, hd.ne, hd.not_gt]⟩, hp⟩, a, b', ha, rfl, rfl, rfl, rfl⟩

/-- Near a label the collars of the links have a common width: a small radial coordinate can be
changed, and the point is that of the wall moved by it. -/
theorem exists_link_collar (x₀ : (X.bundle i.succ).Base) :
    ∃ (U : Set (X.bundle i.succ).Base) (ε : ℝ), IsOpen U ∧ x₀ ∈ U ∧ 0 < ε ∧
      ∀ (i' : Fin (i : ℕ)) (j : Fin ((i' : ℕ) + 1)) (e u : ℕ → ℝ) (b : ℝ)
        (v : (X.bundle i.succ).Total) (z), v.proj ∈ U →
        (((e, u), (b, v)), z) ∈ X.link i (j.castLE (Nat.succ_le_succ i'.isLt.le)) →
        e (radialCoord i i') < ε →
        (∀ t, 0 ≤ t → t < ε → (((Function.update e (radialCoord i i') t, u), (b, v)), z) ∈
          X.link i (j.castLE (Nat.succ_le_succ i'.isLt.le))) ∧
        ∃ e₀ e' p : ℕ → ℝ, (((v.proj, (e₀, 0)), (e', 0)), (p, 0)) ∈ X.linkWall i i' j ∧
          e = Pi.single (radialCoord i i') (e (radialCoord i i')) + p := by
  obtain ⟨U, ε, hU, hx, hε, H⟩ := X.exists_forall_mem_link_iff i x₀
  refine ⟨U, ε, hU, hx, hε, fun i' j e u b v z hv hz he => ?_⟩
  obtain ⟨q, q', p, y, a, b', h1, h2, hw, ha, h3⟩ := (H i' j (e, u) b v z hv he).1 hz
  obtain ⟨rfl, rfl⟩ := Prod.mk_inj.1 h3
  have hp := (of_mem_linkWall (zero_mem_linkWall hw)).1
  have hu : ∀ t, Function.update (Pi.single (radialCoord i i') a + p.1) (radialCoord i i') t =
      Pi.single (radialCoord i i') t + p.1 := by
    intro t
    funext c
    by_cases hc : c = radialCoord i i'
    · subst hc
      simp [hp]
    · simp [hc]
  refine ⟨fun t ht0 ht => ?_, q.1, q'.1, p.1, zero_mem_linkWall hw, by simp [hp]⟩
  rw [hu]
  exact (H i' j _ b v z hv (by simpa [hp] using ht)).2
    ⟨q, q', p, y, t, b', h1, h2, hw, ht0, rfl⟩

end CobordismSingularities.StructuredSingularityDatum
