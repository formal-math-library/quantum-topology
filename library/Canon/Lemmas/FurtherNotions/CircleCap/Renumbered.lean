/-
Chains of surfaces up to the numbering of the boundaries.
-/
import Canon.ChainFactorization.OpenClosedMonoidal

/-!
# Chains up to the numbering of the boundaries

Two chains of surfaces with marked outgoing intervals are the same up to the numbering of the
boundaries if identifications of the boundaries make one of them a multiple of the other one.

## Main definitions

* `FurtherNotions.CircleCap.IsRenumbering`
-/

universe w u

noncomputable section

namespace FurtherNotions.CircleCap

open ChainFactorization ChainFactorization.CellList

variable {K : Type w} [Field K] [CharZero K] {L : Type u} {d : ℤ} {α α' α'' β β' β''
  γ γ' ε ε' : OpenClosedBoundary L}

theorem boundaryChain_comp_surfaceRelabel (f : BoundaryIso β β') (x : SurfaceChains K d α β) :
    boundaryChain K d α β' (glueChain K d α β β' x (surfaceRelabel K d f)) =
      glueChain K d α β β' (boundaryChain K d α β x) (surfaceRelabel K d f) := by
  rw [boundaryChain_glueChain x (surfaceRelabel_mem f), boundaryChain_surfaceRelabel,
    map_zero, zero_add, Int.negOnePow_zero, Units.val_one, Int.cast_one, chains_one_smul]

/-- Renumbering the outgoing boundaries is bijective. -/
theorem comp_surfaceRelabel_symm (f : BoundaryIso β β') (x : SurfaceChains K d α β) :
    glueChain K d α β' β (glueChain K d α β β' x (surfaceRelabel K d f))
      (surfaceRelabel K d f.symm) = x := by
  rw [glueChain_assoc, glueChain_surfaceRelabel, BoundaryIso.self_trans_symm,
    surfaceRelabel_refl, glueChain_id]

/-- The marked intervals of a union. -/
def unionMarks (J : Set (Fin β.numOpen)) (J' : Set (Fin β'.numOpen)) :
    Set (Fin (β.union β').numOpen) :=
  Fin.castAdd _ '' J ∪ Fin.natAdd _ '' J'

theorem image_unionMarks (e : BoundaryIso β β') (f : BoundaryIso γ γ') (J : Set (Fin β.numOpen))
    (I : Set (Fin γ.numOpen)) : (e.union f).intervals '' unionMarks J I =
      unionMarks (e.intervals '' J) (f.intervals '' I) := by
  refine (Set.image_union ..).trans (congrArg₂ (· ∪ ·) ?_ ?_) <;>
    refine (Set.image_image ..).trans (Eq.trans (Set.image_congr fun o _ => ?_)
      (Set.image_image ..).symm)
  · exact BoundaryIso.union_intervals_castAdd e f o
  · exact BoundaryIso.union_intervals_natAdd e f o

/-- The chains `x` and `x'` are the same up to a unit and the numbering of the boundaries, which
carries the intervals in `J` to those in `J'`. -/
def IsRenumbering (J : Set (Fin β.numOpen)) (J' : Set (Fin β'.numOpen)) (x : SurfaceChains K d α β)
    (x' : SurfaceChains K d α' β') : Prop :=
  ∃ (e : BoundaryIso α α') (f : BoundaryIso β β') (s : K), f.intervals '' J = J' ∧ IsUnit s ∧
    glueChain K d α β β' x (surfaceRelabel K d f) =
      s • glueChain K d α α' β' (surfaceRelabel K d e) x'

namespace IsRenumbering

variable {J : Set (Fin β.numOpen)} {J' : Set (Fin β'.numOpen)} {J'' : Set (Fin β''.numOpen)}
  {x : SurfaceChains K d α β} {x' : SurfaceChains K d α' β'} {x'' : SurfaceChains K d α'' β''}

theorem refl (J : Set (Fin β.numOpen)) (x : SurfaceChains K d α β) : IsRenumbering J J x x :=
  ⟨.refl α, .refl β, 1, Set.image_id J, isUnit_one, by
    rw [surfaceRelabel_refl, surfaceRelabel_refl, glueChain_id, surfaceId_comp]
    exact (chains_one_smul x).symm⟩

theorem trans (h : IsRenumbering J J' x x') (h' : IsRenumbering J' J'' x' x'') :
    IsRenumbering J J'' x x'' := by
  obtain ⟨e, f, s, hJ, hs, h⟩ := h
  obtain ⟨e', f', s', hJ', hs', h'⟩ := h'
  refine ⟨e.trans e', f.trans f', s * s', ?_, hs.mul hs', ?_⟩
  · rw [← hJ', ← hJ, Set.image_image]
    rfl
  · rw [← glueChain_surfaceRelabel, ← glueChain_assoc, h, map_smul, LinearMap.smul_apply,
      glueChain_assoc, h', map_smul, ← glueChain_assoc, glueChain_surfaceRelabel]
    exact (mul_smul s s' (_ : SurfaceChains K d α β'')).symm

theorem symm (h : IsRenumbering J J' x x') : IsRenumbering J' J x' x := by
  obtain ⟨e, f, s, hJ, hs, h⟩ := h
  obtain ⟨s', hs'⟩ := hs.exists_right_inv
  refine ⟨e.symm, f.symm, s', ?_, .of_mul_eq_one_right s hs', ?_⟩
  · rw [← hJ]
    exact f.intervals.symm_image_image J
  · have h₁ := congrArg (fun y => glueChain K d _ _ _ (surfaceRelabel K d e.symm)
      (glueChain K d _ _ _ y (surfaceRelabel K d f.symm))) h
    simp only [map_smul, LinearMap.smul_apply, glueChain_assoc x, glueChain_surfaceRelabel,
      BoundaryIso.self_trans_symm, surfaceRelabel_refl, glueChain_id] at h₁
    rw [glueChain_assoc (surfaceRelabel K d e), ← glueChain_assoc (surfaceRelabel K d e.symm),
      glueChain_surfaceRelabel, BoundaryIso.symm_trans_self, surfaceRelabel_refl,
      surfaceId_comp] at h₁
    rw [h₁]
    refine (chains_one_smul _).symm.trans ?_
    rw [← hs', mul_comm]
    exact mul_smul s' s (_ : SurfaceChains K d α' β)

theorem mem {p : ℤ} (h : IsRenumbering J J' x x') (hx' : x' ∈ chainsOfDegree K d α' β' p) :
    x ∈ chainsOfDegree K d α β p := by
  obtain ⟨e, f, s, -, -, h⟩ := h
  have h₁ : glueChain K d α β β' x (surfaceRelabel K d f) ∈ chainsOfDegree K d α β' p := by
    rw [h, ← zero_add p]
    exact Submodule.smul_mem _ s (glueChain_mem (surfaceRelabel_mem e) hx')
  have h₂ := glueChain_mem h₁ (surfaceRelabel_mem f.symm)
  rwa [glueChain_assoc, glueChain_surfaceRelabel, BoundaryIso.self_trans_symm,
    surfaceRelabel_refl, glueChain_id, add_zero] at h₂

theorem boundaryChain_eq_zero (h : IsRenumbering J J' x x') {p : ℤ}
    (hp : x' ∈ chainsOfDegree K d α' β' p) (hx' : boundaryChain K d α' β' x' = 0) :
    boundaryChain K d α β x = 0 := by
  obtain ⟨e, f, s, -, -, h⟩ := h
  have h₀ : boundaryChain K d α β' (glueChain K d α α' β' (surfaceRelabel K d e) x') = 0 := by
    rw [boundaryChain_glueChain _ hp, hx', boundaryChain_surfaceRelabel, map_zero, map_zero,
      LinearMap.zero_apply, zero_add]
    exact smul_zero (M := K) (A := SurfaceChains K d α β') _
  rw [← comp_surfaceRelabel_symm f x, h, boundaryChain_comp_surfaceRelabel, map_smul, h₀,
    LinearMap.map_smul₂, map_zero, LinearMap.zero_apply]
  exact smul_zero (M := K) (A := SurfaceChains K d α β) s

/-- **Unions** of chains that are the same up to the numbering. -/
theorem union {I : Set (Fin γ.numOpen)} {I' : Set (Fin γ'.numOpen)} {y : SurfaceChains K d ε γ}
    {y' : SurfaceChains K d ε' γ'} {p q : ℤ} (h : IsRenumbering J J' x x')
    (h' : IsRenumbering I I' y y') (hx : x ∈ chainsOfDegree K d α β p)
    (hy : y' ∈ chainsOfDegree K d ε' γ' q) : IsRenumbering (unionMarks J I) (unionMarks J' I')
      (unionChains K d α β ε γ x y) (unionChains K d α' β' ε' γ' x' y') := by
  obtain ⟨e, f, s, hJ, hs, h⟩ := h
  obtain ⟨e', f', s', hI, hs', h'⟩ := h'
  refine ⟨e.union e', f.union f', s * s', ?_, hs.mul hs', ?_⟩
  · rw [image_unionMarks, hJ, hI]
  · have h₁ := glueChain_unionChains (surfaceRelabel K d f) y hx (surfaceRelabel_mem f')
    have h₂ := glueChain_unionChains x' (surfaceRelabel K d e') (surfaceRelabel_mem e) hy
    rw [unionChains_surfaceRelabel, mul_zero, Int.negOnePow_zero, Units.val_one, Int.cast_one,
      chains_one_smul] at h₁
    rw [unionChains_surfaceRelabel, zero_mul, Int.negOnePow_zero, Units.val_one, Int.cast_one,
      chains_one_smul] at h₂
    rw [h₁, h₂, h, h', LinearMap.map_smul₂, map_smul]
    exact (mul_smul s s' (_ : SurfaceChains K d (α.union ε) (β'.union γ'))).symm

end IsRenumbering

variable (J : Set (Fin β.numOpen)) (J' : Set (Fin β'.numOpen)) (J'' : Set (Fin β''.numOpen))

theorem isRenumbering_assoc (x : SurfaceChains K d α β) (x' : SurfaceChains K d α' β')
    (x'' : SurfaceChains K d α'' β'') :
    IsRenumbering (unionMarks (unionMarks J J') J'') (unionMarks J (unionMarks J' J''))
      (unionChains K d _ _ _ _ (unionChains K d _ _ _ _ x x') x'')
      (unionChains K d _ _ _ _ x (unionChains K d _ _ _ _ x' x'')) := by
  refine ⟨.assoc α α' α'', .assoc β β' β'', 1, ?_, isUnit_one, ?_⟩
  · refine (Set.image_union ..).trans ((congrArg (· ∪ _) ((congrArg _ (Set.image_union ..)).trans
      (Set.image_union ..))).trans ((Set.union_assoc ..).trans (congrArg₂ (· ∪ ·) ?_
        (Eq.trans (congrArg₂ (· ∪ ·) ?_ ?_) (Set.image_union ..).symm))))
    · exact (congrArg _ (Set.image_image ..)).trans
        ((Set.image_image ..).trans (Set.image_congr fun o _ => rfl))
    · exact (congrArg _ (Set.image_image ..)).trans ((Set.image_image ..).trans
        ((Set.image_congr fun o _ => rfl).trans
          (Set.image_image (β := Fin (β'.union β'').numOpen) (Fin.natAdd _) (Fin.castAdd _)
            _).symm))
    · exact (Set.image_image ..).trans
        ((Set.image_congr fun o _ => Fin.ext (Nat.add_assoc ..)).trans
          (Set.image_image (β := Fin (β'.union β'').numOpen) (Fin.natAdd _) (Fin.natAdd _) _).symm)
  · rw [chains_one_smul]
    exact glueChain_unionChains_assoc x x' x''

variable {J J'} in
theorem isRenumbering_swap {x : SurfaceChains K d α β} {x' : SurfaceChains K d α' β'} {p q : ℤ}
    (hx : x ∈ chainsOfDegree K d α β p) (hx' : x' ∈ chainsOfDegree K d α' β' q) :
    IsRenumbering (unionMarks J J') (unionMarks J' J) (unionChains K d _ _ _ _ x x')
      (unionChains K d _ _ _ _ x' x) := by
  refine ⟨.swap α α', .swap β β', _, ?_, ?_, glueChain_unionChains_swap hx hx'⟩
  · refine (Set.image_union ..).trans ((Set.union_comm _ _).trans (congrArg₂ (· ∪ ·) ?_ ?_)) <;>
      refine (Set.image_image ..).trans (Set.image_congr fun o _ => ?_)
    · exact finAddFlip_apply_natAdd o _
    · exact finAddFlip_apply_castAdd o _
  · exact (Units.isUnit _).map (Int.castRingHom K)

/-- The union with no surface on the left. -/
theorem isRenumbering_empty (I : Set (Fin (OpenClosed.empty K d L).boundary.numOpen))
    (x : SurfaceChains K d α β) : IsRenumbering (unionMarks I J) J
      (unionChains K d _ _ _ _ (surfaceId K d (OpenClosed.empty K d L).boundary) x) x := by
  refine ⟨OpenClosed.unitLeftIso (K := K) (d := d) ⟨α⟩,
    OpenClosed.unitLeftIso (K := K) (d := d) ⟨β⟩, 1, ?_, isUnit_one, ?_⟩
  · have : IsEmpty (Fin (OpenClosed.empty K d L).boundary.numOpen) := Fin.isEmpty
    rw [Set.eq_empty_of_isEmpty I]
    refine (congrArg _ ((congrArg (· ∪ _) (Set.image_empty _)).trans (Set.empty_union _))).trans
      ((Set.image_image ..).trans ((Set.image_congr fun o _ => Fin.ext ?_).trans (Set.image_id J)))
    exact Nat.zero_add _
  · rw [chains_one_smul]
    exact OpenClosed.unionChains_empty (X := ⟨α⟩) (Y := ⟨β⟩) x

end FurtherNotions.CircleCap
