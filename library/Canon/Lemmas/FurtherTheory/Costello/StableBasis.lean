/-
The stable cells are a basis of the combinations of nodal surfaces.
-/
import Canon.Lemmas.FurtherTheory.Costello.StableBasis.Stabilisation

/-!
# The stable cells are a basis

`ChainFactorization.NodalGroup K d α β m` consists of the combinations of nodal surfaces of degree
`m` modulo `CellRelation`, that is modulo changes of orientation and the rules that absorb small
discs.  Absorbing the small discs one after the other leads to a stable surface or to zero, and the
result does not depend on the order.  So this module is `ChainFactorization.CellGroup K d α β m`,
the chains of stable cells modulo changes of orientation alone.

## Main results

* `FurtherTheory.Costello.bijective_ofStable`: the stable cells are a basis.
-/

universe w u

namespace FurtherTheory.Costello

open ChainFactorization ChainFactorization.CellItem List

variable {L : Type u}

/-- A surface is stable if and only if it has no loose place. -/
theorem isStable_iff {α β : OpenClosedBoundary L} {l : CellList α β} (h : l.IsNodal) :
    l.IsStable ↔ ¬ ∃ a t y, IsLoose l a t y := by
  classical
  constructor
  · rintro hs ⟨a, t, y, ht, ⟨w, hw, hwt⟩, he, hy, hm⟩
    have hl := hwt.length_eq
    simp only [length_map, length_cons] at hl
    rcases hs w hw (by omega) y a he (hwt.symm.subset mem_cons_self) with
      h₁ | ⟨h₁, c, q, v, hq, hqy⟩
    · rcases mem_cons.1 (hwt.subset h₁) with rfl | h₂
      · exact ne_of_edge_mem h he rfl
      · exact hy h₂
    · exact hm (length_eq_zero_iff.1 (by omega)) c q v hq hqy
  · intro hn w hw hl a b he hb
    by_contra hc
    rw [not_or] at hc
    have p := perm_cons_erase hb
    have hpl := p.length_eq
    simp only [length_map, length_cons] at hpl
    refine hn ⟨b, (w.map Prod.fst).erase b, a, by omega, ⟨w, hw, p⟩, he,
      fun h => hc.1 (mem_of_mem_erase h), fun e c q v hq hqa => hc.2 ⟨?_, c, q, v, hq, hqa⟩⟩
    rw [e] at hpl
    simpa using hpl

variable (K : Type w) [CommRing K] (d : ℤ) (α β : OpenClosedBoundary L) (m : ℤ)

open Classical in
/-- The chain of a stable surface of degree `m`, and `0` for other lists. -/
noncomputable def stableClass (l : CellList α β) : CellGroup K d α β m :=
  if h : l.IsSurface ∧ l.degree d = m then Submodule.Quotient.mk (Finsupp.single ⟨l, h⟩ 1) else 0

variable {d α β m} {l l' : CellList α β}

/-- A change of orientation acts on the chains of stable surfaces by its sign. -/
theorem stableClass_eq_smul {u : ℤˣ} (h : CellRelation d l (u : ℤ) l')
    (hs : l'.IsNodal → l.IsNodal)
    (hl : (∃ a t y, IsLoose l a t y) ↔ ∃ a t y, IsLoose l' a t y) :
    stableClass K d α β m l = u • stableClass K d α β m l' := by
  have hiff : l.IsSurface ∧ l.degree d = m ↔ l'.IsSurface ∧ l'.degree d = m := by
    have hn : l.IsNodal ↔ l'.IsNodal := ⟨fun h' => h.isNodal h' u.ne_zero, hs⟩
    rw [h.degree_eq u.ne_zero]
    refine and_congr_left' ⟨fun h₁ => (hn.1 h₁.toIsNodal).isSurface ?_,
      fun h₁ => (hn.2 h₁.toIsNodal).isSurface ?_⟩
    · rw [isStable_iff (hn.1 h₁.toIsNodal), ← hl, ← isStable_iff h₁.toIsNodal]
      exact h₁.stable
    · rw [isStable_iff (hn.2 h₁.toIsNodal), hl, ← isStable_iff h₁.toIsNodal]
      exact h₁.stable
  by_cases hc : l.IsSurface ∧ l.degree d = m
  · rw [stableClass, stableClass, dif_pos hc, dif_pos (hiff.1 hc), Units.smul_def,
      ← Int.cast_smul_eq_zsmul K, ← Submodule.Quotient.mk_smul, Submodule.Quotient.eq]
    exact Submodule.subset_span ⟨_, _, _, h, rfl⟩
  · rw [stableClass, stableClass, dif_neg hc, dif_neg (hiff.not.1 hc), smul_zero]

/-- Lists that are alike have loose places together. -/
theorem Alike.exists_isLoose_iff {Q : Type*} [AddCommGroup Q] (h : Alike Q d l l')
    (h' : Alike Q d l' l) : (∃ a t y, IsLoose l a t y) ↔ ∃ a t y, IsLoose l' a t y :=
  ⟨fun ⟨a, t, y, hp⟩ => ⟨a, t, y, h.isLoose _ _ _ hp⟩,
    fun ⟨a, t, y, hp⟩ => ⟨a, t, y, h'.isLoose _ _ _ hp⟩⟩

/-- The chains of stable surfaces change by the signs of changes of orientation. -/
theorem isKoszul_stableClass (n : ℕ) : IsKoszul d n (stableClass K d α β m) where
  exchange pre post x y _ := by
    have h : Alike ℤ d (pre ++ x :: y :: post) (pre ++ y :: x :: post) :=
      .perm ((Perm.swap _ _ _).append_left pre)
    have h' : Alike ℤ d (pre ++ y :: x :: post) (pre ++ x :: y :: post) :=
      .perm ((Perm.swap _ _ _).append_left pre)
    exact stableClass_eq_smul K (.exchange pre post x y) h'.isNodal (h.exists_isLoose_iff h')
  rotate pre post q v _ := by
    have h : Alike ℤ d (pre ++ disc (q :: v) :: post) (pre ++ disc (v ++ [q]) :: post) :=
      .rotate pre post q v
    have h' : Alike ℤ d (pre ++ disc (v ++ [q]) :: post) (pre ++ disc (q :: v) :: post) :=
      .rotate_append pre post v [q]
    exact stableClass_eq_smul K (.rotate pre post q v) h'.isNodal (h.exists_isLoose_iff h')
  reverse pre post a b _ := by
    have h : Alike ℤ d (pre ++ edge a b :: post) (pre ++ edge b a :: post) :=
      .reverse pre post a b
    have h' : Alike ℤ d (pre ++ edge b a :: post) (pre ++ edge a b :: post) :=
      .reverse pre post b a
    exact stableClass_eq_smul K (.reverse pre post a b) h'.isNodal (h.exists_isLoose_iff h')

/-- The chain of a stable surface does not change under renaming. -/
theorem stableClass_rename (l : CellList α β) (σ : Equiv.Perm ℕ) :
    stableClass K d α β m (l.map (mapSlots σ)) = stableClass K d α β m l := by
  have h := stableClass_eq_smul (m := m) (u := 1) K (CellRelation.rename (d := d) l σ)
    (fun h => map_mapSlots_symm σ l ▸ h.map_slots σ.symm)
    ⟨fun ⟨a, t, y, hp⟩ => ⟨_, _, _, hp.rename σ⟩,
      fun ⟨a, t, y, hp⟩ => ⟨_, _, _, map_mapSlots_symm σ l ▸ hp.rename σ.symm⟩⟩
  rw [h, one_smul]

variable (d α β m) in
/-- The chain of stable cells that is left of a combination of nodal surfaces when its small discs
are absorbed. -/
noncomputable def toStable : NodalGroup K d α β m →ₗ[K] CellGroup K d α β m :=
  (cellRelations K d α β m).liftQ
    (Finsupp.linearCombination K fun z : NodalCell d α β m =>
      stabilise d m (stableClass K d α β m) z.1.length z.1) (by
    rw [cellRelations, Submodule.span_le]
    rintro _ ⟨l, c, l', hl, h, rfl⟩
    have e := stabilise_relation (isKoszul_stableClass (m := m) K) (stableClass_rename K)
      hl.1 hl.2 h
    rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, map_smul, freeCell, dif_pos hl,
      Finsupp.linearCombination_single, one_smul, e]
    by_cases hc : c = 0
    · simp [hc]
    · rw [freeCell, dif_pos (nodalClass_step (K := K) hl h hc).1, Finsupp.linearCombination_single,
        one_smul, Int.cast_smul_eq_zsmul, sub_self])

/-- Nothing is absorbed in a stable surface. -/
theorem toStable_nodalClass (l : SurfaceCell d α β m) :
    toStable K d α β m (nodalClass K d m l.1) = Submodule.Quotient.mk (Finsupp.single l 1) := by
  obtain ⟨l, hl, hd⟩ := l
  change Finsupp.linearCombination K (fun z : NodalCell d α β m =>
    stabilise d m (stableClass K d α β m) z.1.length z.1) (freeCell K d α β m l) = _
  rw [freeCell, dif_pos ⟨hl.toIsNodal, hd⟩, Finsupp.linearCombination_single, one_smul,
    stabilise_of_not fun h => (isStable_iff hl.toIsNodal).1 hl.stable h.2, stableClass,
    dif_pos ⟨hl, hd⟩]

/-- The class of a stable cell among the nodal surfaces. -/
theorem ofStable_single (l : SurfaceCell d α β m) :
    ofStable K d α β m (Submodule.Quotient.mk (Finsupp.single l 1)) = nodalClass K d m l.1 :=
  (Finsupp.linearCombination_single K 1 l).trans (one_smul K _)

variable (d α β m) in
/-- **The stable cells are a basis**: a combination of nodal surfaces is, modulo the relations
between cells, a chain of stable cells in exactly one way. -/
theorem bijective_ofStable : Function.Bijective (ofStable K d α β m) := by
  refine Function.bijective_iff_has_inverse.2 ⟨toStable K d α β m, LinearMap.congr_fun
    (f := toStable K d α β m ∘ₗ ofStable K d α β m) (g := LinearMap.id) ?_, LinearMap.congr_fun
    (f := ofStable K d α β m ∘ₗ toStable K d α β m) (g := LinearMap.id)
      (LinearMap.ext_on span_nodalClass_isStable ?_)⟩
  · ext l
    exact (congrArg _ (ofStable_single K l)).trans (toStable_nodalClass K l)
  · rintro _ ⟨l, ⟨⟨hl, hd⟩, hs⟩, rfl⟩
    exact (congrArg _ (toStable_nodalClass K ⟨l, hl.isSurface hs, hd⟩)).trans (ofStable_single K _)

end FurtherTheory.Costello
