/-
The odd Khovanov complex of a diagram in the point model.
-/
import Canon.Khovanov.Odd.SignAssignment
import Canon.Lemmas.Khovanov.Odd.CircleComparison
import Canon.Lemmas.Khovanov.Odd.CircleCube
import Canon.Lemmas.Khovanov.Odd.PointBaseChange
import Canon.Lemmas.Khovanov.Odd.PointHomology

/-!
# The complex of Ozsváth, Rasmussen and Szabó in the point model

In the point model on the arcs of a diagram code, with the arrows recorded by under darts, the
edge map `OddKhovanov.edgeMap` is `KhovanovOdd.pointEdge` up to one sign on every edge.  So the
corrected signs of anticommuting signs anticommute in the point model, and odd Khovanov homology
is the homology of the cube of the arcs with these signs.

* `OddKhovanov.IsEdgeUnit`, `OddKhovanov.exists_isEdgeUnit`: the signs of the edges.
* `OddKhovanov.IsEdgeUnit.orsEmbed_edgeMap`: the edge maps in the point model.
* `OddKhovanov.IsEdgeUnit.nonempty_homologyEquiv`: the homology in the point model.
* `OddKhovanov.IsEdgeUnit.isOddSign`: anticommuting signs in the point model.
-/

noncomputable section

namespace OddKhovanov

open Diagram ExteriorAlgebra KhovanovB KhovanovOdd Function

/-- One arc on every circle of a state. -/
def circleRep (D : PD) (s : D.State) : D.Circle s → D.Edge :=
  Sum.elim (fun d => D.edgeOf d.1) Sum.inr

variable {D : PD}

/-- The circle of the arc at the tail. -/
theorem circleOf_tailMark {k : D.Crossing → ZMod 4} (s : D.State) (c : D.Crossing) :
    D.circleOf s (tailMark D k c) = D.dartCircle s (c, k c) :=
  rfl

variable (R : Type*) [CommRing R]

/-- The exterior algebra on the circles of a state in that on the points. -/
def orsEmbed (s : D.State) : CircleExterior R D s →ₗ[R] ExteriorAlgebra R (D.Edge → R) :=
  circleEmbed R (D.circleOf s) (circleRep D s) ∘ₗ
    (ExteriorAlgebra.map
      (Finsupp.linearEquivFunOnFinite R R (D.Circle s)).toLinearMap).toLinearMap

/-- The chains in the point model. -/
def orsChain : (∀ s, CircleExterior R D s) →ₗ[R] (D.State → ExteriorAlgebra R (D.Edge → R)) :=
  LinearMap.pi fun s => orsEmbed R s ∘ₗ LinearMap.proj s

/-- The sign by which the turned arrow of an edge differs from the pair of darts `k`. -/
def turnSign (k : D.Crossing → ZMod 4) (a : Arrows D) (e : Edge D) : ℤˣ :=
  if D.dartCircle e.target (a.turnedTail e.crossing) =
      D.dartCircle e.target (e.crossing, k e.crossing) then 1 else -1

/-- The signs `κ` relate the images of `1` at the two ends of every edge. -/
def IsEdgeUnit (k : D.Crossing → ZMod 4) (a : Arrows D)
    (κ : Edge D → ℤˣ) : Prop :=
  ∀ e : Edge D,
    (D.circleOf e.source (tailMark D k e.crossing) ≠ D.circleOf e.source (headMark D k e.crossing) →
      ι ℤ (pointDiff ℤ (tailMark D k e.crossing) (headMark D k e.crossing)) *
          pointCollapse ℤ (circleRep D e.source) (D.circleOf e.source) 1 =
        (κ e : ℤ) • pointCollapse ℤ (circleRep D e.target) (D.circleOf e.target) 1) ∧
    (D.circleOf e.source (tailMark D k e.crossing) = D.circleOf e.source (headMark D k e.crossing) →
      ι ℤ (pointDiff ℤ (tailMark D k e.crossing) (headMark D k e.crossing)) *
          pointCollapse ℤ (circleRep D e.target) (D.circleOf e.target) 1 =
        (((-1 : ℤˣ) ^ (Finset.univ.filter fun x =>
              ∀ C, circleRep D e.target C ≠ x).card * turnSign k a e * κ e : ℤˣ) : ℤ) •
          pointCollapse ℤ (circleRep D e.source) (D.circleOf e.source) 1)

/-- Signs on edges as signs of a cube. -/
def cubeSign (ε : Edge D → ℤˣ) : D.State → D.Crossing → ℤˣ := fun s c =>
  if h : s c = false then ε ⟨(s, c), h⟩ else 1

variable {R} {k : D.Crossing → ZMod 4} {a : Arrows D}
  {κ ε : Edge D → ℤˣ}

/-- The representative of a circle lies, in another state, on the circle to which it is
transferred. -/
theorem circleOf_circleRep (s t : D.State) (C : D.Circle s) :
    D.circleOf t (circleRep D s C) = circleTransfer D s t C := by
  rcases C with d | l <;> rfl

/-- The transfer from a state to itself is the identity. -/
theorem circleTransfer_self (s : D.State) (C : D.Circle s) : circleTransfer D s s C = C := by
  rcases C with ⟨d, hd⟩ | l
  · exact congrArg Sum.inl (Subtype.ext ((D.circleRoot_eq_self_iff s d).2 hd))
  · rfl

/-- Two opposite darts at a crossing lie, in every state, on the two strands of any other such
pair. -/
theorem dartCircle_pair (s : D.State) (c : D.Crossing) (i j : ZMod 4) :
    (D.dartCircle s (c, i) = D.dartCircle s (c, j) ∧
        D.dartCircle s (c, i + 2) = D.dartCircle s (c, j + 2)) ∨
      (D.dartCircle s (c, i) = D.dartCircle s (c, j + 2) ∧
        D.dartCircle s (c, i + 2) = D.dartCircle s (c, j)) := by
  rcases D.dartCircle_pair_zero s c i with ⟨e, e'⟩ | ⟨e, e'⟩ <;>
    rcases D.dartCircle_pair_zero s c j with ⟨d, d'⟩ | ⟨d, d'⟩ <;> rw [e, e', d, d'] <;> simp

/-- The representative arc of a circle lies on it. -/
theorem circleOf_circleRep_self (s : D.State) (C : D.Circle s) :
    D.circleOf s (circleRep D s C) = C :=
  (circleOf_circleRep s s C).trans (circleTransfer_self s C)

/-- Two opposite darts at a crossing lie on the circles of its two marked points. -/
theorem dartCircle_marks (s : D.State) (c : D.Crossing) (i : ZMod 4) :
    (D.dartCircle s (c, i) = D.circleOf s (tailMark D k c) ∧
        D.dartCircle s (c, i + 2) = D.circleOf s (headMark D k c)) ∨
      (D.dartCircle s (c, i) = D.circleOf s (headMark D k c) ∧
          D.dartCircle s (c, i + 2) = D.circleOf s (tailMark D k c)) := by
  exact dartCircle_pair s c i (k c)

/-- An edge splits exactly when its two marked points lie on one circle. -/
theorem isSplit_iff (e : Edge D) :
    e.IsSplit ↔
      D.circleOf e.source (tailMark D k e.crossing) =
        D.circleOf e.source (headMark D k e.crossing) :=
  (D.dartCircle_opp_iff_zero e.source e.crossing (k e.crossing)).symm

/-- The turned arrow in terms of the marked points: the same pair for the sign `1`, the opposite
pair for the sign `-1`. -/
theorem turned_cases (a : Arrows D) (e : Edge D) :
    (turnSign k a e = 1 ∧
        D.dartCircle e.target (a.turnedTail e.crossing) =
            D.circleOf e.target (tailMark D k e.crossing) ∧
        D.dartCircle e.target (a.turnedHead e.crossing) =
            D.circleOf e.target (headMark D k e.crossing)) ∨
      (turnSign k a e = -1 ∧
        D.dartCircle e.target (a.turnedTail e.crossing) =
            D.circleOf e.target (headMark D k e.crossing) ∧
        D.dartCircle e.target (a.turnedHead e.crossing) =
            D.circleOf e.target (tailMark D k e.crossing)) := by
  have hh : a.turnedHead e.crossing =
      (e.crossing, (if a e.crossing then 2 else 0) + 1 + 2) := by
    rw [Arrows.turnedHead, Arrows.head, PD.rot]
    cases a e.crossing <;> rfl
  have ht : a.turnedTail e.crossing = (e.crossing, (if a e.crossing then 2 else 0) + 1) := rfl
  unfold turnSign
  by_cases hT : D.dartCircle e.target (a.turnedTail e.crossing) =
      D.dartCircle e.target (e.crossing, k e.crossing)
  · rw [if_pos hT]
    rcases dartCircle_marks e.target e.crossing ((if a e.crossing then 2 else 0) + 1) with
      ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩
    · rw [← ht] at e₁; rw [← hh] at e₂
      exact Or.inl ⟨rfl, e₁, e₂⟩
    · rw [← ht] at e₁; rw [← hh] at e₂
      rw [← circleOf_tailMark] at hT
      exact Or.inl ⟨rfl, hT, e₂.trans (hT.symm.trans e₁)⟩
  · rw [if_neg hT]
    rcases dartCircle_marks e.target e.crossing ((if a e.crossing then 2 else 0) + 1) with
      ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩
    · rw [← ht] at e₁
      exact absurd (e₁.trans (circleOf_tailMark _ _)) hT
    · rw [← ht] at e₁; rw [← hh] at e₂
      exact Or.inr ⟨rfl, e₁, e₂⟩

/-- The units of the edges exist. -/
theorem exists_isEdgeUnit (a : Arrows D) : ∃ κ, IsEdgeUnit k a κ := by
  have key : ∀ e : Edge D, ∃ u : ℤˣ,
      (D.circleOf e.source (tailMark D k e.crossing) ≠
          D.circleOf e.source (headMark D k e.crossing) →
        ι ℤ (pointDiff ℤ (tailMark D k e.crossing) (headMark D k e.crossing)) *
            pointCollapse ℤ (circleRep D e.source) (D.circleOf e.source) 1 =
          (u : ℤ) • pointCollapse ℤ (circleRep D e.target) (D.circleOf e.target) 1) ∧
      (D.circleOf e.source (tailMark D k e.crossing) =
          D.circleOf e.source (headMark D k e.crossing) →
        ι ℤ (pointDiff ℤ (tailMark D k e.crossing) (headMark D k e.crossing)) *
            pointCollapse ℤ (circleRep D e.target) (D.circleOf e.target) 1 =
          (((-1 : ℤˣ) ^ (Finset.univ.filter fun x =>
                ∀ C, circleRep D e.target C ≠ x).card * turnSign k a e * u : ℤˣ) : ℤ) •
            pointCollapse ℤ (circleRep D e.source) (D.circleOf e.source) 1) := by
    intro e
    by_cases he : D.circleOf e.source (tailMark D k e.crossing) =
        D.circleOf e.source (headMark D k e.crossing)
    · obtain ⟨c, hc, -⟩ := exists_merge_unit (R := ℤ) ((isPointCube_marks D k _ _ e.2).split he)
        (circleOf_circleRep_self e.target) (circleOf_circleRep_self e.source)
      refine ⟨(-1 : ℤˣ) ^ (Finset.univ.filter fun x =>
        ∀ C, circleRep D e.target C ≠ x).card * turnSign k a e * c,
        fun n => absurd he n, fun _ => ?_⟩
      rw [← mul_assoc _ _ c, Int.units_mul_self, one_mul]
      exact hc
    · obtain ⟨c, hc, -⟩ := exists_merge_unit (R := ℤ) ((isPointCube_marks D k _ _ e.2).merge he)
        (circleOf_circleRep_self e.source) (circleOf_circleRep_self e.target)
      exact ⟨c, fun _ => hc, fun n => absurd n he⟩
  choose κ hκ using key
  exact ⟨κ, hκ⟩

/-- An equation between images of `1` over `ℤ` holds over every ring. -/
theorem smul_collapse_baseChange {X A B : Type*} [Fintype A] [DecidableEq A] [Fintype B]
    [DecidableEq B] [Fintype X] [DecidableEq X] {r : A → X} {f : X → A} {r' : B → X} {g : X → B}
        {x y : X} {c : ℤ}
    (hc : ι ℤ (pointDiff ℤ x y) * pointCollapse ℤ r f 1 = c • pointCollapse ℤ r' g 1) :
    ι R (pointDiff R x y) * pointCollapse R r f 1 = (c : R) • pointCollapse R r' g 1 := by
  simpa [pointBaseChange_pointCollapse_one, Int.cast_smul_eq_zsmul] using
    congrArg (pointBaseChange X R) hc

/-- The transfer of circles in coordinates. -/
theorem map_transferHom (s t : D.State) (ω : CircleExterior R D s) :
    ExteriorAlgebra.map (Finsupp.linearEquivFunOnFinite R R (D.Circle t)).toLinearMap
        (transferHom R D s t ω) =
      ExteriorAlgebra.map (pushPoints R (circleTransfer D s t))
        (ExteriorAlgebra.map (Finsupp.linearEquivFunOnFinite R R (D.Circle s)).toLinearMap ω) := by
  rw [transferHom, ← AlgHom.comp_apply, ← AlgHom.comp_apply, map_comp_map, map_comp_map]
  congr 2
  refine Finsupp.lhom_ext fun C x => ?_
  simp only [LinearMap.comp_apply, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
    LinearEquiv.coe_coe, Finsupp.linearEquivFunOnFinite_single]
  rw [show (Pi.single C x : D.Circle s → R) = x • Pi.single C 1 by simp [← Pi.single_smul],
    map_smul, pushPoints_single]
  simp [← Pi.single_smul]

/-- **The edge maps in the point model.**  Up to the units of the edges the edge map is the point
edge. -/
theorem IsEdgeUnit.orsEmbed_edgeMap (hκ : IsEdgeUnit k a κ)
    (e : Edge D) (ω : CircleExterior R D e.source) :
    orsEmbed R e.target (edgeMap R a e ω) =
      (κ e : ℤ) • pointEdge R D.circleOf (tailMark D k) (headMark D k) e.source e.crossing
          (orsEmbed R e.source ω) := by
  have hpush : ∀ s t, circleTransfer D s t = D.circleOf t ∘ (circleRep D s) :=
    fun s t => funext fun C => (circleOf_circleRep s t C).symm
  have hκ2 : ((κ e : ℤ) : R) * ((κ e : ℤ) : R) = 1 := by
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
  have hsq : ∀ n : ℕ, (-1 : R) ^ n * (-1) ^ n = 1 := fun n => by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  rw [← Int.cast_smul_eq_zsmul R]
  by_cases he : D.circleOf e.source (tailMark D k e.crossing) =
      D.circleOf e.source (headMark D k e.crossing)
  · have hR := ((isPointCube_marks D k) _ _ e.2).split he
    have hc := circleEmbed_merge (circleOf_circleRep_self e.source)
      (smul_collapse_baseChange (R := R) ((hκ e).2 he))
    rw [edgeMap, if_pos ((isSplit_iff e).2 he), pointEdge_of_eq he]
    simp only [orsEmbed, LinearMap.comp_apply, LinearMap.mulLeft_apply, AlgHom.toLinearMap_apply,
      splitDifference, map_mul, map_sub, circleGen, map_apply_ι, map_transferHom, LinearEquiv.coe_coe,
      Finsupp.linearEquivFunOnFinite_single]
    rw [← map_sub (ι R), hpush]
    set ξ := ExteriorAlgebra.map
      (Finsupp.linearEquivFunOnFinite R R (D.Circle e.source)).toLinearMap ω
    have hround : ExteriorAlgebra.map (pushPoints R (D.circleOf e.source ∘ (circleRep D e.target)))
        (ExteriorAlgebra.map (pushPoints R (D.circleOf e.target ∘ (circleRep D e.source))) ξ) =
        ξ := by
      rw [← AlgHom.comp_apply, map_comp_map]
      conv_rhs => rw [← AlgHom.id_apply (R := R) ξ, ← map_id]
      congr 2
      refine LinearMap.pi_ext' fun C => LinearMap.ext_ring ?_
      simp only [LinearMap.comp_apply, LinearMap.single_apply, pushPoints_single,
          LinearMap.id_apply]
      congr 1
      exact ((hR.2.2 _ _).2 (Or.inl (circleOf_circleRep_self e.target _))).trans
        (circleOf_circleRep_self e.source C)
    rcases turned_cases a e with ⟨ht, e₁, e₂⟩ | ⟨ht, e₁, e₂⟩
    · rw [e₁, e₂, show Pi.single _ (1 : R) - Pi.single _ 1 = pointDiff R _ _ from rfl,
        circleEmbed_split (circleOf_circleRep_self e.target) hc, hround, ht]
      congr 1
      push_cast
      linear_combination ((κ e : ℤ) : R) * hsq _
    · rw [e₁, e₂, show Pi.single _ (1 : R) - Pi.single _ 1 = pointDiff R _ _ from rfl,
        ← neg_pointDiff, map_neg, neg_mul, map_neg,
        circleEmbed_split (circleOf_circleRep_self e.target) hc, hround, ht, ← neg_smul]
      congr 1
      push_cast
      linear_combination ((κ e : ℤ) : R) * hsq _
  · have hc := circleEmbed_merge (circleOf_circleRep_self e.target)
      (smul_collapse_baseChange (R := R) ((hκ e).1 he))
      (ExteriorAlgebra.map (Finsupp.linearEquivFunOnFinite R R (D.Circle e.source)).toLinearMap ω)
    rw [edgeMap, if_neg fun hh => he ((isSplit_iff e).1 hh), pointEdge_of_ne he]
    simp only [orsEmbed, LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_transferHom]
    rw [hc, smul_smul, hκ2, one_smul, hpush]


/-- The circles in the points are injective. -/
theorem orsEmbed_injective (s : D.State) : Injective (orsEmbed R s) :=
  (circleEmbed_injective (circleOf_circleRep_self s)).comp
    ((ExteriorAlgebra.leftInverse_map_iff
      (f := (Finsupp.linearEquivFunOnFinite R R (D.Circle s)).toLinearMap)
      (g := (Finsupp.linearEquivFunOnFinite R R (D.Circle s)).symm.toLinearMap)).2
      (Finsupp.linearEquivFunOnFinite R R (D.Circle s)).symm_apply_apply).injective

/-- The circles in the points fill the point space. -/
theorem range_orsEmbed (s : D.State) :
    LinearMap.range (orsEmbed R s) = pointSpace R (D.circleOf s) := by
  rw [orsEmbed, LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.2 ?_),
    range_circleEmbed (circleOf_circleRep_self s)]
  exact ((ExteriorAlgebra.leftInverse_map_iff
    (f := (Finsupp.linearEquivFunOnFinite R R (D.Circle s)).symm.toLinearMap)
    (g := (Finsupp.linearEquivFunOnFinite R R (D.Circle s)).toLinearMap)).2
    (Finsupp.linearEquivFunOnFinite R R (D.Circle s)).apply_symm_apply).surjective

/-- The grade involution keeps the exterior powers. -/
theorem involute_iterate_mem_exteriorPower {M : Type*} [AddCommGroup M] [Module R M] (n d : ℕ)
    {ω : ExteriorAlgebra R M} (hω : ω ∈ ⋀[R]^d M) :
    (⇑CliffordAlgebra.involute)^[n] ω ∈ ⋀[R]^d M := by
  induction n with
  | zero => exact hω
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have h2 := Submodule.mem_map_of_mem
      (f := (CliffordAlgebra.involute (Q := (0 : QuadraticForm R M))).toLinearMap) ih
    rw [exteriorPower, Submodule.map_pow] at h2
    refine pow_le_pow_left' (M := Submodule R (ExteriorAlgebra R M)) ?_ d h2
    rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
    exact ⟨-v, by rw [map_neg]; exact (CliffordAlgebra.involute_ι _).symm⟩

/-- The circles in the points carry the exterior powers to the quantum pieces. -/
theorem map_circleEmbed_pieces {X A : Type*} [Fintype X] [DecidableEq X] [Fintype A] [DecidableEq A]
    {f : X → A} {r : A → X}
    (hr : ∀ a, f (r a) = a) (n j : ℤ) :
    (⨆ (d : ℕ) (_ : (Fintype.card A : ℤ) - 2 * d + n = j), ⋀[R]^d (A → R)).map
        (circleEmbed R f r) = pointPiece R f n j := by
  rw [← map_pointCollapse_pointPiece hr (fun x => hr (f x)), pointPiece,
    pointSpace_eq_top_of_injective (f := f ∘ r) fun x y hxy => by simpa [hr] using hxy, top_inf_eq]
  simp only [Submodule.map_iSup, Set.mem_ofPred_eq]
  refine iSup_congr fun d => ?_
  refine iSup_congr_Prop ⟨fun h => by omega, fun h => by omega⟩ fun _ => ?_
  apply le_antisymm
  · rintro _ ⟨ξ, hξ, rfl⟩
    exact ⟨_, involute_iterate_mem_exteriorPower _ d hξ, (circleEmbed_eq_pointCollapse f r ξ).symm⟩
  · rintro _ ⟨η, hη, rfl⟩
    refine ⟨_, involute_iterate_mem_exteriorPower
      (Finset.univ.filter fun x => ∀ a, r a ≠ x).card d hη, ?_⟩
    rw [circleEmbed_eq_pointCollapse, CliffordAlgebra.involute_involutive.leftInverse.iterate _ η]

/-- **The chains in the point model.** -/
theorem map_orsChain_chainPiece
    (o : D.Orientation) (i j : ℤ) :
    (chainPiece R D o i j).map (orsChain R) =
      ModCube.chainsOf (fun s => pointPiece R (D.circleOf s) (ModCube.weight s)
        (j - (Finset.univ.filter fun c => D.sign o c = 1).card +
          2 * (Finset.univ.filter fun c => D.sign o c = -1).card))
        (i + (Finset.univ.filter fun c => D.sign o c = -1).card) := by
  set P : ℤ := ((Finset.univ.filter fun c => D.sign o c = 1).card : ℤ) with hP
  set N : ℤ := ((Finset.univ.filter fun c => D.sign o c = -1).card : ℤ) with hN
  have hL : ∀ s (d : ℕ), (⋀[R]^d (D.Circle s →₀ R)).map (ExteriorAlgebra.map
      (Finsupp.linearEquivFunOnFinite R R (D.Circle s)).toLinearMap).toLinearMap =
      ⋀[R]^d (D.Circle s → R) := by
    intro s d
    rw [exteriorPower, Submodule.map_pow, ι_range_map_map, LinearEquiv.range, Submodule.map_top]
  have hcomp : ∀ s,
      (⨆ (d : ℕ) (_ : ModCube.weight s - N = i ∧
          (Fintype.card (D.Circle s) : ℤ) - 2 * d + ModCube.weight s + P - 2 * N = j),
        ⋀[R]^d (D.Circle s →₀ R)).map (orsEmbed R s) =
      if ModCube.weight s = i + N then
        pointPiece R (D.circleOf s) (ModCube.weight s) (j - P + 2 * N) else ⊥ := by
    intro s
    rw [orsEmbed, Submodule.map_comp]
    simp only [Submodule.map_iSup, hL]
    split_ifs with hw
    · rw [← map_circleEmbed_pieces (circleOf_circleRep_self s)]
      simp only [Submodule.map_iSup]
      exact iSup_congr fun d => iSup_congr_Prop ⟨fun h => by omega, fun h => ⟨by omega, by omega⟩⟩
        fun _ => rfl
    · exact eq_bot_iff.2 (iSup₂_le fun d hd => absurd (by omega) hw)
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine Submodule.mem_pi.2 fun s _ => ?_
    rw [← hcomp]
    exact ⟨x s, Submodule.mem_pi.1 hx s trivial, rfl⟩
  · intro hy
    have : ∀ s, y s ∈ (⨆ (d : ℕ) (_ : ModCube.weight s - N = i ∧
          (Fintype.card (D.Circle s) : ℤ) - 2 * d + ModCube.weight s + P - 2 * N = j),
        ⋀[R]^d (D.Circle s →₀ R)).map (orsEmbed R s) := fun s => by
      rw [hcomp]
      exact Submodule.mem_pi.1 hy s trivial
    choose x hx hxy using this
    exact ⟨x, Submodule.mem_pi.2 fun s _ => hx s, funext hxy⟩

/-- An edge of the cube in the point model. -/
theorem IsEdgeUnit.orsChain_edgeHom (hκ : IsEdgeUnit k a κ)
    (e : Edge D) (x : (∀ s, CircleExterior R D s)) :
    orsChain R (edgeHom R a e x) = Pi.single e.target
      ((κ e : ℤ) • pointEdge R D.circleOf (tailMark D k) (headMark D k) e.source e.crossing
          (orsChain R x e.source)) := by
  funext u
  by_cases hu : u = e.target
  · subst hu
    simp [orsChain, edgeHom, hκ.orsEmbed_edgeMap]
  · simp [orsChain, edgeHom, hu]

/-- **Anticommuting signs give odd signs in the point model.** -/
theorem IsEdgeUnit.isOddSign (hκ : IsEdgeUnit k a κ)
    (hε : IsAnticommuting a ε) :
    IsOddSign R D.circleOf (tailMark D k) (headMark D k) (cubeSign (ε * κ)) := by
  refine IsOddSign.baseChange D.circleOf_surjective fun v c c' hne hc hc' ω hω => ?_
  rw [← range_orsEmbed] at hω
  obtain ⟨ξ, rfl⟩ := hω
  -- the sum over the two sides is symmetric in the two crossings
  wlog hlt : c < c' generalizing c c'
  · exact (add_comm _ _).trans
      (this c' c hne.symm hc' hc (lt_of_le_of_ne (not_lt.1 hlt) hne.symm))
  let f : Face D := ⟨v, c, c', hlt, hc, hc'⟩
  have hT : f.edge₄.target = f.edge₂.target := update_comm hne.symm _ _ _
  have key := congrArg (fun z => orsChain ℤ z f.edge₂.target)
    (LinearMap.congr_fun (hε f) (LinearMap.single ℤ (CircleExterior ℤ D) v ξ))
  have hx : orsChain ℤ (LinearMap.single ℤ (CircleExterior ℤ D) v ξ) v =
      orsEmbed ℤ v ξ := by simp [orsChain]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.zero_apply, Face.path,
    Face.path', LinearMap.comp_apply, map_add, map_zsmul, map_zero, Pi.add_apply, Pi.smul_apply,
    Pi.zero_apply, hκ.orsChain_edgeHom] at key
  rw [hT, Pi.single_eq_same, Pi.single_eq_same] at key
  simp only [show f.edge₂.source = f.edge₁.target from rfl,
    show f.edge₄.source = f.edge₃.target from rfl, Pi.single_eq_same,
    show f.edge₁.source = v from rfl, show f.edge₃.source = v from rfl, hx, map_zsmul,
    smul_smul] at key
  have hb : update v c true c' = false := by rw [update_of_ne hne.symm, hc']
  have ha : update v c' true c = false := by rw [update_of_ne hne, hc]
  simp only [cubeSign, hc, hc', hb, ha, dite_true, Pi.mul_apply, Units.val_mul]
  refine Eq.trans ?_ key
  congr 1 <;>
    (congr 1; simp only [f, Face.edge₁, Face.edge₂, Face.edge₃, Face.edge₄, Units.val_mul]; ring)

/-- **Odd Khovanov homology is the homology of the cube in the point model.** -/
theorem IsEdgeUnit.nonempty_homologyEquiv (hκ : IsEdgeUnit k a κ)
    (hε : IsOddSign R D.circleOf (tailMark D k) (headMark D k) (cubeSign (ε * κ)))
    (o : D.Orientation) (i j : ℤ) :
    Nonempty (homology R D o a ε i j ≃ₗ[R]
      (circleCube (isPointCube_marks D k) D.circleOf_surjective hε
        (j - (Finset.univ.filter fun c => D.sign o c = 1).card +
          2 * (Finset.univ.filter fun c => D.sign o c = -1).card)).Homology
        (i + (Finset.univ.filter fun c => D.sign o c = -1).card)) := by
  set C := circleCube (isPointCube_marks D k) D.circleOf_surjective hε
    (j - (Finset.univ.filter fun c => D.sign o c = 1).card +
      2 * (Finset.univ.filter fun c => D.sign o c = -1).card) with hC
  set Φ := orsChain R
  have hinj : Injective Φ := fun x y hxy =>
    funext fun s => orsEmbed_injective s (congrFun hxy s)
  have hd : ∀ x, Φ (differential R a ε x) = C.diff (Φ x) := by
    intro x
    funext v
    rw [ModCube.diff_apply, differential]
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul, Finset.sum_apply,
      Pi.smul_apply, Φ, hκ.orsChain_edgeHom]
    rw [← Finset.sum_filter_of_ne (p := fun e : Edge D => e.target = v) fun e _ hne => by
      by_contra hv
      exact hne (by rw [Pi.single_eq_of_ne (Ne.symm hv), smul_zero])]
    rw [← Finset.sum_filter]
    refine (Finset.sum_bij (fun c _ => (⟨(update v c false, c), by simp⟩ : Edge D))
      (fun c hc => ?_) (fun c₁ _ c₂ _ hcc => ?_) (fun e he => ?_) (fun c hc => ?_)).symm
    · simp [Edge.target, (Finset.mem_filter.1 hc).2.symm]
    · exact congrArg (fun e : Edge D => e.1.2) hcc
    · obtain ⟨⟨s, c⟩, hs⟩ := e
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Edge.target] at he
      subst he
      exact ⟨c, by simp, Subtype.ext (Prod.ext (by simp [hs.symm]) rfl)⟩
    · have hv : update (update v c false) c true = v := by
        rw [update_idem, update_eq_self_iff]
        exact (Finset.mem_filter.1 hc).2.symm
      simp only [Edge.target, Edge.source, Edge.crossing, hv, Pi.single_eq_same,
        Int.cast_smul_eq_zsmul, smul_smul, C, circleCube, cubeSign, update_self, dite_true,
        LinearMap.smul_apply, Pi.mul_apply, Units.val_mul]
  have hP : ∀ i, (chainPiece R D o i j).map Φ =
      C.chains (i + (Finset.univ.filter fun c => D.sign o c = -1).card) := fun i =>
    map_orsChain_chainPiece o i j
  have hZ : (LinearMap.ker (differential R a ε) ⊓ chainPiece R D o i j).map Φ =
      LinearMap.ker C.diff ⊓ C.chains (i + (Finset.univ.filter fun c => D.sign o c = -1).card) := by
    apply le_antisymm
    · rintro _ ⟨x, ⟨hx, hx'⟩, rfl⟩
      exact ⟨by rw [SetLike.mem_coe, LinearMap.mem_ker, ← hd, LinearMap.mem_ker.1 hx, map_zero],
        (hP i).le ⟨x, hx', rfl⟩⟩
    · rintro y ⟨hy, hy'⟩
      obtain ⟨x, hx, rfl⟩ := (hP i).ge hy'
      refine ⟨x, ⟨hinj ?_, hx⟩, rfl⟩
      rw [hd, LinearMap.mem_ker.1 hy, map_zero]
  let φ := (Submodule.equivMapOfInjective Φ hinj
    (LinearMap.ker (differential R a ε) ⊓ chainPiece R D o i j)).trans (LinearEquiv.ofEq _ _ hZ)
  refine ⟨Submodule.Quotient.equiv _ _ φ ?_⟩
  have hB : ((chainPiece R D o (i - 1) j).map (differential R a ε)).map Φ =
      (C.chains (i + (Finset.univ.filter fun c => D.sign o c = -1).card - 1)).map C.diff := by
    rw [← Submodule.map_comp, show Φ ∘ₗ differential R a ε = C.diff ∘ₗ Φ from LinearMap.ext hd,
      Submodule.map_comp, hP, sub_add_eq_add_sub]
  ext y
  simp only [Submodule.mem_comap, Submodule.subtype_apply, ← hB]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x.1, hx, rfl⟩
  · intro hy
    obtain ⟨z, hz, hzy⟩ := hy
    obtain ⟨x, rfl⟩ := φ.surjective y
    exact ⟨x, show x.1 ∈ _ from hinj hzy ▸ hz, rfl⟩

end OddKhovanov
