import Canon.Lemmas.LinkPoly.CutCableBracket
import Canon.Lemmas.StateCircles.CableSlide

/-!
# The cable of a diagram, cut at four arcs

The copies of four arcs of a diagram `D` are cut in the cable with `N` copies, and each of the four
groups of `2 N` ends is closed up by a pairing.  The value of one group closed up with a projector
weight, the three others straight, is the multi-bracket of `D` with the Chebyshev polynomial `S N`.

* `Diagram.PD.groupDart`: the ends of the copies of the four arcs.
* `Diagram.PD.cableSum`: the state sum of the cable with the four groups closed up.
* `Diagram.PD.multiBracket_eq_sum_weight_mul_cableSum`: one group with a projector weight.
-/

namespace Diagram

namespace PD

open StateCircles TemperleyLiebB LinkPoly

variable (D : PD)

/-- The arcs of the cable of `D` with `N` copies, on the darts of `D` with two positions. -/
noncomputable abbrev gridEdge (N : ℕ) : D.Dart × Fin N × Fin N → D.Dart × Fin N × Fin N :=
  Cable.edge D.edge (D.smooth fun _ => false) (D.smooth fun _ => true) (fun d => !D.isOver d) N

/-- The ends of the copies of the arcs at the darts `e k`, counted from a fixed side of the strand
that leaves at `e k`: `(k, Sum.inl i)` at `e k` and `(k, Sum.inr i)` at the other end. -/
def groupDart (e : ZMod 4 → D.Dart) (N : ℕ) :
    ZMod 4 × (Fin N ⊕ Fin N) → D.Dart × Fin N × Fin N := fun p =>
  Sum.elim (fun i => (e p.1, if D.isOver (e p.1) then i else i.rev, ⟨0, i.pos⟩))
    (fun i => (D.edge (e p.1), if D.isOver (D.edge (e p.1)) then i.rev else i, ⟨0, i.pos⟩)) p.2

/-- The state sum of the cable with the groups of ends closed up by `κs`. -/
noncomputable def cableSum {R : Type*} [CommRing R] (A : Rˣ) (e : ZMod 4 → D.Dart) (N : ℕ)
    (κs : ZMod 4 → Fin N ⊕ Fin N → Fin N ⊕ Fin N) : R :=
  stateSumAt A (rewire (D.gridEdge N) (D.groupDart e N) (glueCuts κs))
    (Cable.pairA (D.smooth fun _ => false) N) (Cable.pairB (D.smooth fun _ => true) N)
    (fun y => ((D.cableEquiv N).symm y).1) (fun _ => 0) Finset.univ

/-- The ends at one of the four arcs are those at which the cable is cut open at that arc, for
an orientation in which the strand leaves at its dart. -/
theorem groupDart_eq_cutDart (o : D.Orientation) {e : ZMod 4 → D.Dart} {k : ZMod 4}
    (hk : o.out (e k) = true) (N : ℕ) :
    (fun p => D.groupDart e N (k, p)) =
      Cable.cutDart D.edge (fun d => !D.isOver d) o.out N (e k) := by
  funext p
  rcases p with i | i <;>
    refine Prod.ext rfl (Prod.ext ?_ rfl) <;>
    simp only [groupDart, Cable.cutDart, Cable.strandDart, Cable.strandIdx, Sum.elim_inl,
      Sum.elim_inr, o.out_edge, hk]
  · cases D.isOver (e k) <;> rfl
  · cases D.isOver (D.edge (e k)) <;> rfl

/-- The ends of the copies of four different arcs are different. -/
theorem groupDart_injective {e : ZMod 4 → D.Dart} (he : Function.Injective e)
    (he' : ∀ k l, D.edge (e k) ≠ e l) (N : ℕ) : Function.Injective (D.groupDart e N) := by
  rintro ⟨k, i | i⟩ ⟨l, j | j⟩ h <;>
    simp only [groupDart, Sum.elim_inl, Sum.elim_inr, Prod.mk.injEq] at h
  · obtain rfl := he h.1
    refine Prod.ext rfl (congrArg Sum.inl ?_)
    have h₂ := h.2.1
    split at h₂
    · exact h₂
    · exact Fin.rev_injective h₂
  · exact absurd h.1.symm (he' l k)
  · exact absurd h.1 (he' k l)
  · have hkl : k = l := he (D.edgePerm.injective h.1)
    subst hkl
    refine Prod.ext rfl (congrArg Sum.inr ?_)
    have h₂ := h.2.1
    split at h₂
    · exact Fin.rev_injective h₂
    · exact h₂

/-- The arcs of the cable join the two sides of each group. -/
theorem gridEdge_groupDart (e : ZMod 4 → D.Dart) (N : ℕ) (k : ZMod 4)
    (p : Fin N ⊕ Fin N) :
    D.gridEdge N (D.groupDart e N (k, p)) = D.groupDart e N (k, p.swap) := by
  obtain ⟨o⟩ := D.nonempty_orientation
  obtain ⟨o, hk⟩ : ∃ o : D.Orientation, o.out (e k) = true := by
    cases h : o.out (e k)
    · exact ⟨⟨fun d => !o.out d, fun d => by simp [o.out_edge],
        fun d => by simp [o.out_opp], o.loopDir⟩, by simp [h]⟩
    · exact ⟨o, h⟩
  rw [congrFun (D.groupDart_eq_cutDart o hk N) p, congrFun (D.groupDart_eq_cutDart o hk N) p.swap]
  exact Cable.edge_cutDart D.isBase N o.out_edge (D.out_smooth_false_smooth_true o) (e k) p

/-- The bracket of a tangle code is natural in the unit. -/
theorem map_kauffmanSumAt {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (A : Rˣ)
    {a b : ℕ} (X : TangleB.RawPD a b) (d : TemperleyLiebB.Diagram a b) :
    φ (X.kauffmanSumAt A d) = X.kauffmanSumAt (Units.map (φ : R →* S) A) d := by
  simp only [TangleB.RawPD.kauffmanSumAt, Finsupp.finsetSum_apply, map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  split_ifs with h
  · classical
    rw [Finsupp.single_apply, Finsupp.single_apply, apply_ite φ, map_zero]
    simp [map_mul, map_pow]
  · simp

open LaurentPolynomial in
/-- **One group with a projector weight.**  For a planar diagram `D` of a knot, the cable closed
up at one of the four arcs by a projector weight and straight at the others is the multi-bracket
of `D` with the Chebyshev polynomial `S N`, in a ring over the Laurent polynomials. -/
theorem multiBracket_eq_sum_weight_mul_cableSum {D : PD} (hD : D.IsPlanar)
    (h1 : D.numComponentsB = 1) {e : ZMod 4 → D.Dart} (he : Function.Injective e)
    (he' : ∀ k l, D.edge (e k) ≠ e l) (N : ℕ) {K : Type*} [CommRing K] (φ : ℤ[T;T⁻¹] →+* K)
    {w : (Fin N ⊕ Fin N → Fin N ⊕ Fin N) → K}
    (hw : IsProjectorWeight (φ StateSum.loopValue) w)
    (hclose : ∀ W : TemperleyLiebB.Diagram N N →₀ K, ∑ κ, w κ * pairSum (φ StateSum.loopValue) κ W =
      TL.eps K (φ StateSum.loopValue) N W *
        (Polynomial.Chebyshev.S K N).eval (φ StateSum.loopValue))
    (k : ZMod 4) :
    φ (multiBracket D fun _ => Polynomial.Chebyshev.S ℤ[T;T⁻¹] (N : ℤ)) =
      ∑ κ, w κ * D.cableSum (Units.map (φ : ℤ[T;T⁻¹] →* K) (isUnit_T (R := ℤ) 1).unit) e N
        (Function.update (fun _ => Sum.swap) k κ) := by
  classical
  obtain ⟨o⟩ := D.nonempty_orientation
  obtain ⟨o, hk⟩ : ∃ o : D.Orientation, o.out (e k) = true := by
    cases h : o.out (e k)
    · exact ⟨⟨fun d => !o.out d, fun d => by simp [o.out_edge],
        fun d => by simp [o.out_opp], o.loopDir⟩, by simp [h]⟩
    · exact ⟨o, h⟩
  have h0 : 0 < D.numCrossings := Nat.pos_of_ne_zero fun h => by
    have := (e k).1.isLt
    omega
  set A := Units.map (φ : ℤ[T;T⁻¹] →* K) (isUnit_T (R := ℤ) 1).unit with hA
  set X := D.cableCutOpen o (e k) N with hX
  have hδ : -(A : K) ^ 2 - ((A⁻¹ : Kˣ) : K) ^ 2 = φ StateSum.loopValue := by
    rw [← neg_unit_T_sq_sub_inv_sq, map_sub, map_neg, map_pow, map_pow]
    rfl
  have heps : TL.eps K (φ StateSum.loopValue) N (X.kauffmanSumAt A) =
      φ (TL.eps ℤ[T;T⁻¹] StateSum.loopValue N (X.kauffmanSumAt (isUnit_T (R := ℤ) 1).unit)) :=
    (map_kauffmanSumAt φ _ X _).symm
  rw [multiBracket_chebyshevS_eq_eps_mul_eval hD h1 o (e k) hk N, map_mul,
    ← Polynomial.eval₂_at_apply, ← Polynomial.eval_map, Polynomial.Chebyshev.map_S]
  refine (congrArg (· * _) heps.symm).trans ((hclose _).symm.trans ?_)
  refine Finset.sum_congr rfl fun κ _ => ?_
  by_cases hκ : w κ = 0
  · rw [hκ, zero_mul, zero_mul]
  have hd := hw.isDiagram κ hκ
  congr 1
  rw [← hδ]
  refine (TangleB.RawPD.pairSum_kauffmanSumAt A X
    (hD.cableCutOpen o (e k) hk N).isDiagram_partner hd.1 hd.2.1).trans ?_
  rw [D.closedSumAt_cutCable o (e k) A
      (D.loops_eq_zero_of_numComponents_eq_one h1 h0) N κ]
  unfold cableSum Cable.cutEdge
  rw [← D.groupDart_eq_cutDart o hk N, ← rewire_rewire_cut _ (D.groupDart_injective he he' N)
    (fun _ => Sum.swap) k Sum.swap κ]
  congr 2
  exact (rewire_eq_self _ (D.groupDart_injective he he' N) fun p => by
    refine (D.gridEdge_groupDart e N p.1 p.2).trans ?_
    simp [glueCuts]).symm

end PD

end Diagram
