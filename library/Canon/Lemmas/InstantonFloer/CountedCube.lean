import Canon.AlgebraicTopology.InstantonFloer.Cube.SpectralSequence
import Canon.InstantonFloer.CubeComplex
import Canon.Lemmas.InstantonFloer.CubeComplexMap

/-!
# The cube complex of counted maps as a full cube complex

`InstantonFloer.fullCubeDifferential` is defined for every family of groups over `ℤ^N` with maps
between them.  A cube of chain groups with maps for the pairs of its vertices is such a family when
the groups are repeated outside the unit cube.  The filtered complexes
`SingularInstanton.IsCubeComplexOf` that are built from the cube are exactly those that are
isomorphic to the full cube complex of this family.

## Main definitions

* `InstantonFloer.CountedCube.corner w`: the vertex of the unit cube with the coordinate `1` where
  `w` has it.
* `InstantonFloer.CountedCube.maps D m`: the maps of a cube of groups as a family over `ℤ^N`.

## Main results

* `InstantonFloer.CountedCube.isCubeComplexOf_iff`: the two notions agree.
-/

namespace InstantonFloer.CountedCube

open DirectSum SingularInstanton

variable {N : ℕ}

/-- The vertex of the cube `{0, 1}^N` that has the coordinate `1` where `w` has it. -/
def corner (w : Fin N → ℤ) : Fin N → Fin 2 := fun k => if w k = 1 then 1 else 0

/-- The coordinates of the vertex of a point of the unit cube are those of the point. -/
theorem coe_corner {w : Fin N → ℤ} (hw : w ∈ Finset.Icc (0 : Fin N → ℤ) 1) (k : Fin N) :
    ((corner w k : ℕ) : ℤ) = w k := by
  rcases (mem_Icc_zero_one_iff w).1 hw k with h | h <;> simp [corner, h]

/-- The points of the unit cube in `ℤ^N` are the vertices of the cube `{0, 1}^N`. -/
def cornerEquiv : Finset.Icc (0 : Fin N → ℤ) 1 ≃ (Fin N → Fin 2) where
  toFun w := corner w.1
  invFun v := ⟨fun k => ((v k : ℕ) : ℤ), (mem_Icc_zero_one_iff _).2 fun k => by
    have : (v k : ℕ) < 2 := (v k).2
    omega⟩
  left_inv w := Subtype.ext (funext fun k => coe_corner w.2 k)
  right_inv v := funext fun k => by
    have h : ∀ a : Fin 2, (if ((a : ℕ) : ℤ) = 1 then (1 : Fin 2) else 0) = a := by decide
    exact h (v k)

/-- The order of the points of the unit cube is that of the vertices. -/
theorem corner_le_corner_iff (v u : Finset.Icc (0 : Fin N → ℤ) 1) :
    corner u.1 ≤ corner v.1 ↔ ∀ i, u.1 i ≤ v.1 i := by
  refine forall_congr' fun i => ?_
  rw [← coe_corner u.2 i, ← coe_corner v.2 i, Nat.cast_le]
  exact Fin.le_def

/-- Along a pair of vertices `v ≥ u` the exponent of the sign is the sign function. -/
theorem cubeExponent_corner {v u : Finset.Icc (0 : Fin N → ℤ) 1} (h : corner u.1 ≤ corner v.1) :
    (cubeExponent (corner v.1) (corner u.1) : ℤ) = signFunction v.1 u.1 := by
  have hl : ∑ i, |v.1 i - u.1 i| = ((differing (corner v.1) (corner u.1)).card : ℤ) := by
    unfold differing
    rw [Finset.natCast_card_filter]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hk : ∀ a b : Fin 2, b ≤ a →
        |((a : ℕ) : ℤ) - ((b : ℕ) : ℤ)| = if a ≠ b then 1 else 0 := by decide
    rw [← coe_corner v.2 k, ← coe_corner u.2 k]
    exact hk _ _ (h k)
  have hs : ∑ i, v.1 i = ((∑ k, (corner v.1 k : ℕ) : ℕ) : ℤ) := by
    push_cast
    exact Finset.sum_congr rfl fun k _ => (coe_corner v.2 k).symm
  unfold signFunction
  rw [hl, hs, cubeExponent]
  push_cast
  rcases Nat.eq_zero_or_pos (differing (corner v.1) (corner u.1)).card with h0 | h0
  · simp [h0]
  · rw [Nat.cast_sub h0]
    simp

variable {M : (Fin N → Fin 2) → Type} [∀ v, AddCommGroup (M v)]

open Classical in
/-- The maps of a cube of groups as a family over `ℤ^N`: the endomorphism `D v` at every vertex,
`m v u` for the pairs of vertices `v > u`, and zero for the other pairs. -/
noncomputable def maps (D : ∀ v, M v →+ M v) (m : ∀ v u : Fin N → Fin 2, u < v → M v →+ M u)
    (v u : Fin N → ℤ) : M (corner v) →+ M (corner u) :=
  if h : corner u < corner v then m _ _ h
  else if h : corner v = corner u then h ▸ D (corner v) else 0

/-- At a vertex the family is the endomorphism of the vertex. -/
theorem maps_self (D : ∀ v, M v →+ M v) (m : ∀ v u : Fin N → Fin 2, u < v → M v →+ M u)
    (v : Fin N → ℤ) : maps D m v v = D (corner v) := by
  rw [maps, dif_neg (lt_irrefl _), dif_pos rfl]

/-- For a pair of vertices the family is the map of the pair. -/
theorem maps_of_lt (D : ∀ v, M v →+ M v) (m : ∀ v u : Fin N → Fin 2, u < v → M v →+ M u)
    {v u : Fin N → ℤ} (h : corner u < corner v) : maps D m v u = m _ _ h := dif_pos h

variable {D : ∀ v, M v →+ M v} {m : ∀ v u : Fin N → Fin 2, u < v → M v →+ M u}
  {C : Type} [AddCommGroup C] {d : C →ₗ[ℤ] C} {F : ℤ → Submodule ℤ C}

/-- The sum of the groups of the vertices, indexed by the points of the unit cube in `ℤ^N`. -/
def reindex : DirectSum (Fin N → Fin 2) M ≃+
    FullCubeComplexGroup fun w : Fin N → ℤ => M (corner w) :=
  equivCongrLeft cornerEquiv.symm

/-- The component of a reindexed element at a point is its component at the vertex. -/
theorem reindex_apply (x : DirectSum (Fin N → Fin 2) M) (w : Finset.Icc (0 : Fin N → ℤ) 1) :
    reindex x w = x (corner w.1) := equivCongrLeft_apply cornerEquiv.symm x w

/-- An element of the group of one vertex, reindexed. -/
theorem reindex_of (w : Finset.Icc (0 : Fin N → ℤ) 1) (c : M (corner w.1)) :
    reindex (of M (corner w.1) c) =
      of (fun w : Finset.Icc (0 : Fin N → ℤ) 1 => M (corner w.1)) w c := by
  refine DFinsupp.ext fun u => (reindex_apply _ u).trans ?_
  rcases eq_or_ne u w with rfl | h
  · rw [of_eq_same, of_eq_same]
  · have h' : corner u.1 ≠ corner w.1 := fun h' => h (cornerEquiv.injective h')
    rw [of_eq_of_ne _ _ c h', of_eq_of_ne _ _ _ h]

/-- The parts of the full cube differential. -/
theorem fullCubeDifferential_maps (v u : Finset.Icc (0 : Fin N → ℤ) 1) (c : M (corner v.1)) :
    fullCubeDifferential (fun w => M (corner w)) (maps D m)
        (of (fun w : Finset.Icc (0 : Fin N → ℤ) 1 => M (corner w.1)) v c) u =
      if ∀ i, u.1 i ≤ v.1 i then
        (-1 : ℤ) ^ cubeExponent (corner v.1) (corner u.1) • maps D m v.1 u.1 c else 0 := by
  refine (cubeComplexMap_of_apply (fun w => M (corner w)) (signAdjustedCubeMap (maps D m))
    v u c).trans ?_
  by_cases h : ∀ i, u.1 i ≤ v.1 i
  · rw [if_pos h, if_pos h, signAdjustedCubeMap,
      ← cubeExponent_corner ((corner_le_corner_iff v u).2 h), AddMonoidHom.smul_apply]
    congr 1
  · rw [if_neg h, if_neg h]

/-- A filtered group with an endomorphism is the one built from a cube of groups exactly when it is
isomorphic to the full cube complex of the family of these groups and maps, filtered by the sum of
the coordinates. -/
theorem isCubeComplexOf_iff : IsCubeComplexOf D m d F ↔
    ∃ e : C ≃+ FullCubeComplexGroup fun w : Fin N → ℤ => M (corner w),
      (∀ x, e (d x) = fullCubeDifferential (fun w => M (corner w)) (maps D m) (e x)) ∧
        ∀ q x, x ∈ F q ↔ ∀ w : Finset.Icc (0 : Fin N → ℤ) 1, -q < ∑ k, w.1 k → e x w = 0 := by
  have hsum : ∀ w : Finset.Icc (0 : Fin N → ℤ) 1, ∑ k, ((corner w.1 k : ℕ) : ℤ) = ∑ k, w.1 k :=
    fun w => Finset.sum_congr rfl fun k _ => coe_corner w.2 k
  constructor
  · rintro ⟨e, hF, htri, hdiag, hoff⟩
    refine ⟨e.trans reindex, fun x => ?_, fun q x => (hF q x).trans ?_⟩
    · have key : (reindex.toAddMonoidHom.comp (e.toAddMonoidHom.comp
          (d.toAddMonoidHom.comp e.symm.toAddMonoidHom))) =
          (fullCubeDifferential (fun w => M (corner w)) (maps D m)).comp
            reindex.toAddMonoidHom := by
        refine addHom_ext fun v c => ?_
        obtain ⟨v, rfl⟩ := cornerEquiv.surjective v
        refine DFinsupp.ext fun u => (reindex_apply _ u).trans ?_
        have hR : reindex (of M (cornerEquiv v) c) = of (fun w : Finset.Icc (0 : Fin N → ℤ) 1 =>
          M (corner w.1)) v c := reindex_of v c
        refine Eq.trans ?_ (congrArg (fun y => fullCubeDifferential (fun w => M (corner w))
          (maps D m) y u) hR.symm)
        refine Eq.trans ?_ (fullCubeDifferential_maps v u c).symm
        by_cases h : ∀ i, u.1 i ≤ v.1 i
        · rw [if_pos h]
          rcases ((corner_le_corner_iff v u).2 h).eq_or_lt with h | h
          · obtain rfl : u = v := cornerEquiv.injective h
            rw [maps_self]
            refine (hdiag _ c).trans ?_
            simp [cubeExponent, differing]
            rfl
          · rw [maps_of_lt D m h]
            exact hoff _ _ h c
        · rw [if_neg h]
          exact htri _ _ c fun h' => h ((corner_le_corner_iff v u).1 h')
      have := DFunLike.congr_fun key (e x)
      simpa using this
    · constructor
      · intro h w hw
        exact (reindex_apply (e x) w).trans (h _ ((hsum w).symm ▸ hw))
      · intro h v hv
        obtain ⟨v, rfl⟩ := cornerEquiv.surjective v
        exact (reindex_apply (e x) v).symm.trans (h v ((hsum v) ▸ hv))
  · rintro ⟨e, hd, hF⟩
    have hpart : ∀ (v u : Finset.Icc (0 : Fin N → ℤ) 1) (c : M (corner v.1)),
        (e.trans reindex.symm) (d ((e.trans reindex.symm).symm (of M (corner v.1) c)))
          (corner u.1) =
        if ∀ i, u.1 i ≤ v.1 i then
          (-1 : ℤ) ^ cubeExponent (corner v.1) (corner u.1) • maps D m v.1 u.1 c else 0 := by
      intro v u c
      rw [← fullCubeDifferential_maps (D := D) (m := m) v u c, ← reindex_apply]
      simp [hd, reindex_of]
    refine ⟨e.trans reindex.symm, fun q x => (hF q x).trans ?_, fun v u c h => ?_, fun v c => ?_,
      fun v u h c => ?_⟩
    · constructor
      · intro h v hv
        obtain ⟨v, rfl⟩ := cornerEquiv.surjective v
        have := h v ((hsum v) ▸ hv)
        refine Eq.trans ?_ this
        refine (reindex_apply _ v).symm.trans ?_
        simp
      · intro h w hw
        have := h (corner w.1) ((hsum w).symm ▸ hw)
        rw [← reindex_apply] at this
        simpa using this
    · obtain ⟨v, rfl⟩ := cornerEquiv.surjective v
      obtain ⟨u, rfl⟩ := cornerEquiv.surjective u
      exact (hpart v u c).trans (if_neg fun h' => h ((corner_le_corner_iff v u).2 h'))
    · obtain ⟨v, rfl⟩ := cornerEquiv.surjective v
      refine (hpart v v c).trans ?_
      rw [if_pos fun _ => le_rfl, maps_self]
      simp [cubeExponent, differing]
      rfl
    · obtain ⟨v, rfl⟩ := cornerEquiv.surjective v
      obtain ⟨u, rfl⟩ := cornerEquiv.surjective u
      refine (hpart v u c).trans ?_
      rw [if_pos ((corner_le_corner_iff v u).1 h.le), maps_of_lt D m h]
      rfl

end InstantonFloer.CountedCube
