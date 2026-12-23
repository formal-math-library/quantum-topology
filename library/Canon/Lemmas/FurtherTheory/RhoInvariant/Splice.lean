/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.RhoInvariant.TorusSeam

/-!
# Splices

The splice of `M` and `N` along open solid tori is made of the complements of the two solid tori,
with equal points of the tori identified, so that a meridian of one solid torus is a meridian of the
other.  Infection of a 3-manifold by a knot is the splice with the zero surgery on the knot along
its new solid torus.  The meridian of that solid torus is the longitude of the knot: this is how the
splice of two knots, which exchanges meridians and longitudes, is of this form.

## Main definitions

* `FurtherTheory.RhoInvariant.Outside`: the complement of an open solid torus.
* `FurtherTheory.RhoInvariant.IsSplice`: splices.

## Main results

* `FurtherTheory.RhoInvariant.IsSplice.exists_collapse`: a neighbourhood of one piece can be
  pushed onto it.
-/

open Set Metric Topology FarTopology.Rho TopologicalFour.InfiniteRank

noncomputable section

namespace FurtherTheory.RhoInvariant

/-- Maps on two closed embedded pieces that agree where the pieces meet come from one map. -/
theorem exists_map_of_cover {Y Z Z' W : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    [TopologicalSpace Z'] [TopologicalSpace W] {f : C(Z, Y)} {g : C(Z', Y)}
    (hf : IsClosedEmbedding f) (hg : IsClosedEmbedding g) (hu : range f ∪ range g = univ)
    (p : C(Z, W)) (q : C(Z', W)) (h : ∀ x y, f x = g y → p x = q y) :
    ∃ r : C(Y, W), (∀ x, r (f x) = p x) ∧ ∀ y, r (g y) = q y := by
  let π : C(Z ⊕ Z', Y) := ⟨Sum.elim f g, f.continuous.sumElim g.continuous⟩
  have hπ : IsQuotientMap π := (hf.isClosedMap.sumElim hg.isClosedMap).isQuotientMap π.continuous
    fun y => (hu.symm.subset (mem_univ y)).elim (fun ⟨x, hx⟩ => ⟨Sum.inl x, hx⟩)
      fun ⟨x, hx⟩ => ⟨Sum.inr x, hx⟩
  let k : C(Z ⊕ Z', W) := ⟨Sum.elim p q, p.continuous.sumElim q.continuous⟩
  have hk : Function.FactorsThrough k π := by
    rintro (x | y) (x' | y') e
    · exact congrArg p (hf.injective e)
    · exact h x y' e
    · exact (h x' y e.symm).symm
    · exact congrArg q (hg.injective e)
  have e := hπ.lift_comp k hk
  exact ⟨hπ.lift k hk, fun x => DFunLike.congr_fun e (Sum.inl x), fun y =>
    DFunLike.congr_fun e (Sum.inr y)⟩

/-- If a path connected space is the union of two closed sets with path connected intersection,
the sets are path connected. -/
theorem isPathConnected_of_union {X : Type*} [TopologicalSpace X] [PathConnectedSpace X]
    {A B : Set X} (hA : IsClosed A) (hB : IsClosed B) (hu : A ∪ B = univ)
    (hi : IsPathConnected (A ∩ B)) : IsPathConnected A := by
  obtain ⟨p, hp, hpc⟩ := hi
  refine ⟨p, hp.1, fun {x} hx => ?_⟩
  let γ := PathConnectedSpace.somePath x p
  obtain ⟨t, ht, hmin⟩ :=
    (hB.preimage γ.continuous).isCompact.exists_isLeast ⟨1, by simpa using hp.2⟩
  have hlt : ∀ s < t, γ s ∈ A := fun s hs =>
    (hu.symm.subset (mem_univ (γ s))).resolve_right fun h => hs.not_ge (hmin h)
  have hγt : γ t ∈ A := by
    rcases eq_or_lt_of_le (unitInterval.nonneg' (t := t)) with h0 | h0
    · rw [← h0, γ.source]
      exact hx
    · have : t ∈ closure (Iio t) := by
        rw [closure_Iio' (a := t) ⟨0, h0⟩]
        exact mem_Iic.2 le_rfl
      exact (hA.preimage γ.continuous).closure_subset_iff.2 (fun s hs => hlt s hs) this
  have h1 : JoinedIn A x (γ t) := ⟨{
      toFun := fun s => γ (s * t)
      continuous_toFun := by fun_prop
      source' := by simp
      target' := by simp }, fun s => by
    rcases eq_or_lt_of_le (unitInterval.mul_le_right (x := s) (y := t)) with h | h
    · show γ (s * t) ∈ A
      rwa [h]
    · exact hlt _ h⟩
  exact (h1.trans ((hpc ⟨hγt, ht⟩).symm.mono inter_subset_left)).symm

/-- The complement of an open solid torus. -/
abbrev Outside {M : Type} (η : Circle × ℂ → M) : Type := ↥(η '' {u | ‖u.2‖ < 1})ᶜ

section Outside

variable {M : Type} [TopologicalSpace M] [T2Space M] {η : C(Circle × ℂ, M)}
  (hη : IsOpenEmbedding η)
include hη

/-- The complement of an open solid torus in a path connected space is path connected. -/
theorem pathConnectedSpace_outside [PathConnectedSpace M] : PathConnectedSpace (Outside η) := by
  refine isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_of_union
    (torusSeam hη).isClosed_A (torusSeam hη).isClosed_B (torusSeam hη).union ?_)
  exact (torusSeam hη).inter_eq ▸ isPathConnected_range (torusSeam hη).mid.continuous

/-- The torus in the complement. -/
def rim : C(Circle × Circle, Outside η) :=
  ⟨fun p => ⟨η (p.1, p.2), fun h => by
    rw [hη.injective.mem_set_image] at h
    exact (lt_irrefl (1 : ℝ)) (p.2.norm_coe ▸ h)⟩, by fun_prop⟩

omit [T2Space M] in
/-- The torus is embedded. -/
theorem isEmbedding_rim : IsEmbedding (rim hη) := by
  refine IsEmbedding.of_comp (rim hη).continuous continuous_subtype_val ?_
  exact hη.isEmbedding.comp (IsEmbedding.id.prodMap IsEmbedding.subtypeVal)

end Outside

/-- The space `L` is the **splice** of `M` and `N` along the solid tori `η` and `ν`: the
complements of the open solid tori are closed pieces of `L` that cover it, and they meet where
equal points of the two tori are identified.  Here a meridian of `η` is a meridian of `ν`.  This is
not the splice of two knots along their own solid tori, which identifies the meridian of each with
the longitude of the other; that one is obtained with `N` the zero surgery on the second knot and
`ν` its new solid torus. -/
structure IsSplice {M N L : Type} [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace L]
    (η : C(Circle × ℂ, M)) (ν : C(Circle × ℂ, N)) (f : C(Outside η, L)) (g : C(Outside ν, L)) :
    Prop where
  /-- The first solid torus is open. -/
  left : IsOpenEmbedding η
  /-- The second solid torus is open. -/
  right : IsOpenEmbedding ν
  /-- The first piece is closed. -/
  isClosedEmbedding_left : IsClosedEmbedding f
  /-- The second piece is closed. -/
  isClosedEmbedding_right : IsClosedEmbedding g
  /-- The pieces cover. -/
  cover : range f ∪ range g = univ
  /-- They meet in the torus. -/
  eq_iff : ∀ x y, f x = g y ↔ ∃ u : Circle × ℂ, ‖u.2‖ = 1 ∧ η u = x ∧ ν u = y

namespace IsSplice

variable {M N L : Type} [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace L]
  {η : C(Circle × ℂ, M)} {ν : C(Circle × ℂ, N)} {f : C(Outside η, L)} {g : C(Outside ν, L)}
  (h : IsSplice η ν f g)
include h

/-- The splice may be read the other way round. -/
theorem symm : IsSplice ν η g f where
  left := h.right
  right := h.left
  isClosedEmbedding_left := h.isClosedEmbedding_right
  isClosedEmbedding_right := h.isClosedEmbedding_left
  cover := (union_comm _ _).trans h.cover
  eq_iff x y := by
    rw [eq_comm, h.eq_iff]
    exact exists_congr fun u => and_congr_right fun _ => and_comm

/-- The two tori agree. -/
theorem comp_rim : f.comp (rim h.left) = g.comp (rim h.right) :=
  ContinuousMap.ext fun p => (h.eq_iff _ _).2 ⟨(p.1, p.2), p.2.norm_coe, rfl, rfl⟩

/-- The pieces meet in the torus. -/
theorem inter_subset : range f ∩ range g ⊆ range (f.comp (rim h.left)) := by
  rintro _ ⟨⟨x, rfl⟩, y, hy⟩
  obtain ⟨u, hu, hx, -⟩ := (h.eq_iff x y).1 hy.symm
  exact ⟨(u.1, ⟨u.2, mem_sphere_zero_iff_norm.2 hu⟩), congrArg f (Subtype.ext hx)⟩

/-- A splice of path connected spaces is path connected. -/
theorem pathConnectedSpace [T2Space M] [T2Space N] [PathConnectedSpace M] [PathConnectedSpace N] :
    PathConnectedSpace L := by
  have := pathConnectedSpace_outside h.left
  have := pathConnectedSpace_outside h.right
  rw [pathConnectedSpace_iff_univ, ← h.cover]
  exact (isPathConnected_range f.continuous).union (isPathConnected_range g.continuous)
    ⟨_, mem_range_self (rim h.left 1), rim h.right 1, (DFunLike.congr_fun h.comp_rim 1).symm⟩

/-- A splice can be pushed onto its first piece near it. -/
theorem exists_collapse [T2Space N] : ∃ c : Collapse (range f) (range g),
    ∀ x ∈ range g, ∀ t, c.H (t, x) ∈ range g := by
  let S := torusSeam h.right
  have hstep : ∀ s : ℝ, 2 ≤ |s| → Seam.stepB s = s := fun s hs => (le_abs.1 hs).elim
    (fun h => Seam.stepB_of_le h) fun h => Seam.stepB_of_nonpos (by linarith)
  let k : C(ℝ × Outside ν, Outside ν) :=
    ⟨fun p => ⟨S.push Seam.stepB Seam.continuous_stepB hstep (p.1, p.2),
      S.push_mem_A _ _ (fun _ => Seam.stepB_nonneg) _ p.2.2⟩, by fun_prop⟩
  have hk : ∀ t (y : Outside ν), (y : N) ∈ S.B → k (t, y) = y := fun t y hy =>
    Subtype.ext (S.push_of_mem_B _ _ (fun _ => Seam.stepB_of_nonpos) t hy)
  have hB : ∀ x y, f x = g y → (y : N) ∈ S.B := fun x y hxy => by
    obtain ⟨u, hu, -, hy⟩ := (h.eq_iff x y).1 hxy
    exact ⟨u, hu.le, hy⟩
  obtain ⟨H, hf, hg⟩ := exists_map_of_cover (Y := ℝ × L)
    (f := (ContinuousMap.id ℝ).prodMap f) (g := (ContinuousMap.id ℝ).prodMap g)
    (IsClosedEmbedding.id.prodMap h.isClosedEmbedding_left)
    (IsClosedEmbedding.id.prodMap h.isClosedEmbedding_right) (by
      refine eq_univ_of_forall fun p => ?_
      exact (h.cover.symm.subset (mem_univ p.2)).imp (fun ⟨x, hx⟩ => ⟨(p.1, x), Prod.ext rfl hx⟩)
        fun ⟨x, hx⟩ => ⟨(p.1, x), Prod.ext rfl hx⟩)
    (f.comp ContinuousMap.snd) (g.comp k) (by
      rintro ⟨t, x⟩ ⟨t', y⟩ e
      have e' : f x = g y := congrArg Prod.snd e
      show f x = g (k (t', y))
      rw [hk _ _ (hB x y e'), e'])
  have hf' : ∀ t x, H (t, f x) = f x := fun t x => hf (t, x)
  have hg' : ∀ t y, H (t, g y) = g (k (t, y)) := fun t y => hg (t, y)
  set U := (g '' {y | (y : N) ∉ S.nhdB})ᶜ with hU
  have hUo : IsOpen U := (h.isClosedEmbedding_right.isClosedMap _
    (S.isOpen_nhdB.isClosed_compl.preimage continuous_subtype_val)).isOpen_compl
  have hfU : range f ⊆ U := by
    rintro _ ⟨x, rfl⟩ ⟨y, hy, e⟩
    exact hy (Or.inl (hB x y e.symm))
  refine ⟨{
    U := U
    subset := hfU
    cover := eq_univ_of_forall fun z => ?_
    H := H
    zero := fun z => ?_
    fixed := ?_
    mapsU := fun z hz => ?_
    mapsB := ?_ }, ?_⟩
  · by_cases hz : z ∈ range f
    · exact Or.inl (hUo.interior_eq.symm.subset (hfU hz))
    · exact Or.inr (interior_maximal
        (fun w hw => (h.cover.symm.subset (mem_univ w)).resolve_left hw)
        h.isClosedEmbedding_left.isClosed_range.isOpen_compl hz)
  · rcases h.cover.symm.subset (mem_univ z) with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · exact hf' 0 x
    · rw [hg']
      exact congrArg g (Subtype.ext (S.push_zero _ _ _))
  · rintro _ ⟨x, rfl⟩ t
    exact hf' t x
  · rcases h.cover.symm.subset (mem_univ z) with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · exact ⟨x, (hf' 1 x).symm⟩
    · have hy : (y : N) ∈ S.nhdB := by_contra fun hy => hz ⟨y, hy, rfl⟩
      have hky : ((k (1, y) : Outside ν) : N) ∈ S.B := S.collapseB.mapsU _ hy
      obtain ⟨q, hq⟩ := S.inter ⟨(k (1, y)).2, hky⟩
      have hq' : k (1, y) = rim h.right q :=
        Subtype.ext (hq.symm.trans (by simp [S, torusSeam, rim]))
      exact ⟨rim h.left q, by rw [hg', hq']; exact DFunLike.congr_fun h.comp_rim q⟩
  · rintro _ ⟨y, rfl⟩
    exact ⟨_, (hg' 1 y).symm⟩
  · rintro _ ⟨y, rfl⟩ t
    exact ⟨_, (hg' t y).symm⟩

end IsSplice

end FurtherTheory.RhoInvariant

end
