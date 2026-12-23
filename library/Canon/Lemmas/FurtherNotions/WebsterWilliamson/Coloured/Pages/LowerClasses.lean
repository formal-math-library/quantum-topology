import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Flags.UnitCharacters
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Pages.Overlaps

/-!
# The map of a negative letter from classes on overlaps

Let two webs differ in the strand of one index. Both arise from open substacks of a web in which all
strands have the colour one. On the overlap of these open substacks, let a class of the first web be
a combination of powers of the class of the index, with coefficients from the second web. Then the
highest coefficient is its image under the map of a negative letter. It suffices to compare the
classes on a closed part of the overlap, if it contains the block diagonal matrices.

## Main results

* `WebsterWilliamson.Web.Move.mul_character`: the index has the same class on both edges.
* `WebsterWilliamson.Web.Move.lower_eq_of_pull_eq`: classes on the overlap.
* `WebsterWilliamson.Web.Move.lower_eq_of_mem_vanishing`: classes on a closed part.
-/

open CategoryTheory FurtherNotions.WebsterWilliamson StatementNotions.WebsterWilliamson
open scoped DirectSum

noncomputable section

universe w

namespace WebsterWilliamson.Web

open QuotientStack

variable {N : ℕ}

/-- If all strands of the source of a map have the colour one, then this remains true after an index
is split off. -/
theorem Hom.IsFlag.webMap {V W : Web N} {f : V.Hom W} (hf : f.IsFlag) (p : W.Pivot) :
    (p.webMap hf.bijective_vertex.1).IsFlag where
  bijective_vertex := hf.bijective_vertex
  bijective_edge := hf.bijective_edge
  vertex_eq a i j h := by
    obtain rfl | ha := eq_or_ne a p.vertex
    · exact (p.pullback f).blocks_vertex_eq_iff.2 ((p.blocks_vertex_eq_iff.1 h).imp_right
        fun h ↦ ⟨h.1, h.2.1, hf.vertex_eq _ _ _ h.2.2⟩)
    · change (p.pullback f).blocks (f.vertex a) i = (p.pullback f).blocks (f.vertex a) j
      rw [(p.pullback f).blocks_of_ne fun h ↦ ha (hf.bijective_vertex.1 h)]
      exact hf.vertex_eq _ _ _ ((p.blocks_of_ne ha) ▸ h)
  injective_edge := hf.injective_edge

namespace Move

variable {V W W' : Web N} (m : W.Move W') {k : Type} [Field k]

section Theory

variable {R : Type} [CommRing R] (T : FlagTheory.{w} k R)

variable (k) in
/-- The character of the index on the right edge. -/
def rightCharacter : Character (m.pivot.cell k) :=
  (m.web.strandCharacter k (m.web.right m.pivot.vertex) m.index m.pivot.eq_of_right).pullback
    (m.pivot.entry k).openPart.inclusion

/-- The classes of the index on both edges agree. -/
theorem mul_character : T.mul (m.character k) = T.mul (m.rightCharacter k) := by
  have hs : (m.pivot.elimination k).IsSmooth := (m.pivot.isAffineBundle_elimination k).isSmooth
  refine LinearMap.ext fun z ↦ ?_
  obtain ⟨z, rfl⟩ := (T.bijective_pull (m.pivot.isAffineBundle_elimination k)).2 z
  have hc (i : Fin N) (h : m.pivot.web.vertex m.pivot.vertex i =
      m.pivot.web.vertex m.pivot.vertex m.index) : i = m.index :=
    (m.pivot.blocks_vertex_eq_iff.1 h).resolve_right fun h ↦ h.2.1 rfl
  have key := LinearMap.congr_fun
    (T.mul_strandCharacter_left (k := k) (W := m.pivot.web) m.pivot.vertex hc) z
  refine (T.pull_mul hs (fun A _ _ t ↦ ?_) z).symm.trans ((congrArg (T.pull hs) key).trans
    (T.pull_mul hs (fun A _ _ t ↦ rfl) z))
  exact Units.ext (congrArg (fun x ↦ (m.web.group A t x).1.1 m.index m.index)
    (m.left_vertex m.center))

variable {D : V.Vertex → Set (Fin N)} {h : V.flags.IsCut D} {g : h.web.Hom W} (hg : g.IsFlag)
  [Fintype V.Vertex] [Finite W.Vertex] [Finite W.Edge]

/-- The inverse image for the open substack of a move is injective. -/
theorem injective_pull_fromOverlap :
    Function.Injective (T.pull (m.isSmooth_fromOverlap (k := k) hg)) := by
  have : Finite m.pivot.web.Vertex := inferInstanceAs (Finite W.Vertex)
  have : Fintype m.pivot.web.Edge := @Fintype.ofFinite W.Edge _
  have hf : (m.toMoveWeb g).IsFlag :=
    ⟨hg.bijective_vertex, hg.bijective_edge, hg.vertex_eq, fun _ ↦ Function.injective_id⟩
  have hs : (m.pivot.elimination k).IsSmooth := (m.pivot.isAffineBundle_elimination k).isSmooth
  have ho : (m.overlapMap g k).IsSmooth := (m.isAffineBundle_overlapMap g).isSmooth
  have hw : ((m.pivot.webMap (f := m.toMoveWeb g) hg.bijective_vertex.1).map k).IsSmooth :=
    (hf.webMap m.pivot).isSmooth
  have h₁ (z : T.H (m.pivot.web.stack k)) : T.pull (m.isSmooth_fromOverlap hg) (T.pull hs z) =
      T.pull ho (T.pull hw z) :=
    (T.pull_pull _ _ z).trans (T.pull_pull_of_eq _ _ _ (m.elimination_comp_fromOverlap hg).symm
      z).symm
  refine (injective_iff_map_eq_zero _).2 fun z hz ↦ ?_
  obtain ⟨z, rfl⟩ := (T.bijective_pull (m.pivot.isAffineBundle_elimination k)).2 z
  have h₂ : T.pull ho (T.pull hw z) = 0 := (h₁ z).symm.trans hz
  have h₃ : T.pull hw z = 0 :=
    (map_eq_zero_iff _ (T.bijective_pull (m.isAffineBundle_overlapMap g)).1).1 h₂
  have h₄ : z = 0 := (map_eq_zero_iff _ (T.injective_pull (hf.webMap m.pivot))).1 h₃
  rw [h₄, map_zero]

variable [Finite W'.Vertex] [Finite W'.Edge]

/-- The map of a negative letter can be computed on the overlap. -/
theorem lower_eq_of_pull_eq {χ : Character (Weil.openSubstack (m.overlap g k))}
    (hχ : ∀ (A : Type) [CommRing A] [Algebra k A] (t : (Weil.openSubstack (m.overlap g k)).Group A),
      (m.rightCharacter k).value A ((m.fromOverlap g k).onGroup A t) = χ.value A t)
    {y : T.H (W.stack k)} {y' : Fin m.rank → T.H (W'.stack k)}
    (hs : (((g.map k).comp (h.elimination k)).comp (m.overlap g k).inclusion).IsSmooth)
    (H : T.pull hs y = ∑ i : Fin m.rank, (T.mul χ ^ (i : ℕ))
      (T.pull (m.isSmooth_toTarget_comp_fromOverlap hg) (y' i))) :
    m.lower T y = y' ⟨m.rank - 1, Nat.sub_lt m.rank_pos one_pos⟩ := by
  suffices key : T.pull (m.isSmooth_toSource k) y =
      T.powerSum (m.isSmooth_toTarget k) (m.character k) m.rank y' by
    rw [lower_apply, key, FlagTheory.coefficient_powerSum]
  refine m.injective_pull_fromOverlap T hg ?_
  rw [T.pull_pull_of_eq _ _ hs (m.toSource_comp_fromOverlap g k), H, FlagTheory.powerSum_apply,
    map_sum, mul_character]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [T.pull_mul_pow _ hχ, T.pull_pull]

end Theory

section Cohomology

variable [Fintype k] {F : Type} [Field F] [Algebra k F] [Algebra.IsAlgebraic k F] [IsAlgClosed F]
  {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  [∀ S : QuotientStack k, HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))]
  (c : ChernClasses.{w} k F ℓ) {b : ℤ} {ε : ℕ} (hε : ε ≤ 1) [Fintype V.Vertex] [Finite W.Vertex]
  [Finite W.Edge] [Finite W'.Vertex] [Finite W'.Edge] {D D' : V.Vertex → Set (Fin N)}
  {h : V.flags.IsCut D} {h' : V.flags.IsCut D'} {g : h.web.Hom W} {g' : h'.web.Hom W'}
  (hg : g.IsFlag) (hc : m.index ∉ D (m.cutPivot g).vertex)
  (hD : ∀ a i, i ∈ D' a ↔ i ∈ D a ∨ a = (m.cutPivot g).vertex ∧ i = m.index)
  (hv : ∀ a, g.vertex (m.vertex a) = g'.vertex a) (he : ∀ x, g.edge (m.edge x) = g'.edge x)

include hg hv he in
/-- **The map of a negative letter from classes on overlaps.** -/
theorem lower_eq_of_mem_vanishing {U : OpenPart (Weil.openSubstack (m.overlap g k))}
    (hU : ∀ (A : Type) [CommRing A] [Algebra k A], ∀ x ∈ U.1 A,
      (m.overlapEquations g k).ideal x = ⊤)
    {χ : Character (Weil.openSubstack (m.overlap g k))}
    (hχ : ∀ (A : Type) [CommRing A] [Algebra k A] (t : (Weil.openSubstack (m.overlap g k)).Group A),
      (m.rightCharacter k).value A ((m.fromOverlap g k).onGroup A t) = χ.value A t)
    (hs : (((g.map k).comp (h.elimination k)).comp (m.overlap g k).inclusion).IsSmooth)
    (hs' : (((g'.map k).comp (h'.elimination k)).comp (m.toNextCell h' g k hc hD)).IsSmooth)
    {y : ⨁ n, Piece F ℓ (W.stack k) b ε n} {y' : Fin m.rank → ⨁ n, Piece F ℓ (W'.stack k) b ε n}
    (H : pullSum F ℓ hs b ε y - ∑ i : Fin m.rank, (c.mulSum χ ^ (i : ℕ))
      (pullSum F ℓ hs' b ε (y' i)) ∈ QuotientStack.vanishing F ℓ b ε U) :
    m.lower (c.flagTheory b hε) y = y' ⟨m.rank - 1, Nat.sub_lt m.rank_pos one_pos⟩ := by
  have H' := (m.isAffineBundle_overlapMap g).eq_zero_of_mem_vanishing (m.isEquivalence_overlapMap g)
    (vanishing_mono (fun A _ _ ↦ hU A) H)
  rw [m.pullSum_toNextCell_eq g' hc hD hg hv he hs'] at H'
  exact m.lower_eq_of_pull_eq (c.flagTheory b hε) hg hχ hs (sub_eq_zero.1 H')

end Cohomology

end Move

end WebsterWilliamson.Web
