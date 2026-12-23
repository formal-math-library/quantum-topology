/-
Simple connectedness from an open cover by two simply connected sets
(the easy half of the Seifert-van Kampen theorem).
-/
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Topology.Subpath
import Mathlib.Topology.UnitInterval

/-!
# Simple connectedness from an open cover

If a space is the union of two open simply connected subsets whose intersection is
path-connected, then the space is simply connected.  This is the part of the
Seifert-van Kampen theorem that needs no amalgamated products.

## Main results

* `Path.Homotopic.of_forall_mem_of_isSimplyConnected`: two paths with the same end points inside
  a simply connected set are homotopic in the ambient space.
* `SimplyConnectedSpace.of_isOpen_union`: the covering criterion.
-/

open Set unitInterval Topology

namespace Path

variable {X : Type*} [TopologicalSpace X]

/-- Two paths with the same end points that both stay inside a simply connected set `s`
are homotopic in the ambient space. -/
theorem Homotopic.of_forall_mem_of_isSimplyConnected {s : Set X} (hs : IsSimplyConnected s)
    {a b : X} (p q : Path a b) (hp : ∀ t, p t ∈ s) (hq : ∀ t, q t ∈ s) : p.Homotopic q := by
  have ha : a ∈ s := by simpa using hp 0
  have hb : b ∈ s := by simpa using hp 1
  let p' : Path (⟨a, ha⟩ : s) ⟨b, hb⟩ :=
    { toFun := fun t => ⟨p t, hp t⟩
      continuous_toFun := by fun_prop
      source' := by simp
      target' := by simp }
  let q' : Path (⟨a, ha⟩ : s) ⟨b, hb⟩ :=
    { toFun := fun t => ⟨q t, hq t⟩
      continuous_toFun := by fun_prop
      source' := by simp
      target' := by simp }
  have : SimplyConnectedSpace s := hs
  have h : p'.Homotopic q' := SimplyConnectedSpace.paths_homotopic p' q'
  have h' := h.map (⟨Subtype.val, continuous_subtype_val⟩ : C(s, X))
  have e1 : p'.map (⟨Subtype.val, continuous_subtype_val⟩ : C(s, X)).continuous = p := by
    ext t; rfl
  have e2 : q'.map (⟨Subtype.val, continuous_subtype_val⟩ : C(s, X)).continuous = q := by
    ext t; rfl
  rwa [e1, e2] at h'

end Path

namespace SimplyConnectedSpace

variable {X : Type*} [TopologicalSpace X]

/-- Auxiliary statement for `SimplyConnectedSpace.of_isOpen_union`: given a family `η` of paths
from a base point `w` to every point, such that every path lying in `U` (or in `V`) from `x`
to `y` is homotopic to `(η x).symm.trans (η y)`, every subpath of a path `γ` starting at time
`0` is homotopic to the corresponding path through `w`. -/
theorem subpath_homotopic_of_cover {U V : Set X} (hU : IsOpen U) (hV : IsOpen V)
    (hUV : U ∪ V = univ) {w : X} (η : ∀ x : X, Path w x)
    (hη : ∀ (x y : X) (p : Path x y), ((∀ t, p t ∈ U) ∨ (∀ t, p t ∈ V)) →
      p.Homotopic ((η x).symm.trans (η y)))
    {a b : X} (γ : Path a b) :
    (γ.subpath 0 1).Homotopic ((η (γ 0)).symm.trans (η (γ 1))) := by
  -- a subdivision of the unit interval adapted to the cover
  let c : Bool → Set I := fun i => if i then γ ⁻¹' U else γ ⁻¹' V
  have hc₁ : ∀ i, IsOpen (c i) := by
    intro i
    cases i
    · exact hV.preimage γ.continuous
    · exact hU.preimage γ.continuous
  have hc₂ : (univ : Set I) ⊆ ⋃ i, c i := by
    intro t _
    have : γ t ∈ U ∪ V := by rw [hUV]; trivial
    rcases this with h | h
    · exact mem_iUnion.2 ⟨true, h⟩
    · exact mem_iUnion.2 ⟨false, h⟩
  obtain ⟨t, ht0, htm, ⟨n, hn⟩, ht⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval hc₁ hc₂
  -- the claim along the subdivision
  have key : ∀ m : ℕ, (γ.subpath 0 (t m)).Homotopic ((η (γ 0)).symm.trans (η (γ (t m)))) := by
    intro m
    induction m with
    | zero =>
      rw [ht0, Path.subpath_self]
      exact (Path.Homotopic.symm_trans (η (γ 0))).symm
    | succ m ih =>
      have hstep : (γ.subpath (t m) (t (m + 1))).Homotopic
          ((η (γ (t m))).symm.trans (η (γ (t (m + 1))))) := by
        apply hη
        obtain ⟨i, hi⟩ := ht m
        have hr : ∀ s, γ.subpath (t m) (t (m + 1)) s ∈ γ '' Icc (t m) (t (m + 1)) := by
          intro s
          have : γ.subpath (t m) (t (m + 1)) s ∈ range (γ.subpath (t m) (t (m + 1))) :=
            mem_range_self s
          rwa [Path.range_subpath_of_le _ _ _ (htm (Nat.le_succ m))] at this
        cases i
        · right
          intro s
          obtain ⟨u, hu, hu'⟩ := hr s
          rw [← hu']
          exact hi hu
        · left
          intro s
          obtain ⟨u, hu, hu'⟩ := hr s
          rw [← hu']
          exact hi hu
      have h1 : ((γ.subpath 0 (t m)).trans (γ.subpath (t m) (t (m + 1)))).Homotopic
          (γ.subpath 0 (t (m + 1))) := ⟨Path.Homotopy.subpathTransSubpath γ 0 (t m) (t (m + 1))⟩
      refine h1.symm.trans ((ih.hcomp hstep).trans ?_)
      rw [← Path.Homotopic.Quotient.eq]
      simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm]
      rw [Path.Homotopic.Quotient.trans_assoc,
        ← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk (η (γ (t m)))),
        Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.refl_trans]
  have := key n
  rwa [hn n le_rfl] at this

/-- **Easy half of the Seifert-van Kampen theorem.**  A space covered by two open simply
connected subsets with path-connected intersection is simply connected. -/
theorem of_isOpen_union {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = univ)
    (hU1 : IsSimplyConnected U) (hV1 : IsSimplyConnected V)
    (hW : IsPathConnected (U ∩ V)) : SimplyConnectedSpace X := by
  obtain ⟨w, hw⟩ := hW.nonempty
  have hUp : IsPathConnected U := hU1.isPathConnected
  have hVp : IsPathConnected V := hV1.isPathConnected
  have hpc : PathConnectedSpace X := by
    rw [pathConnectedSpace_iff_univ, ← hUV]
    exact hUp.union hVp ⟨w, hw⟩
  -- paths from the base point to every point, staying in `U` resp. `V` whenever possible
  have hex : ∀ x : X, ∃ p : Path w x, (x ∈ U → ∀ t, p t ∈ U) ∧ (x ∈ V → ∀ t, p t ∈ V) := by
    intro x
    by_cases hxU : x ∈ U
    · by_cases hxV : x ∈ V
      · have hj : JoinedIn (U ∩ V) w x := hW.joinedIn w hw x ⟨hxU, hxV⟩
        exact ⟨hj.somePath, fun _ t => (hj.somePath_mem t).1, fun _ t => (hj.somePath_mem t).2⟩
      · have hj : JoinedIn U w x := hUp.joinedIn w hw.1 x hxU
        exact ⟨hj.somePath, fun _ t => hj.somePath_mem t, fun h => absurd h hxV⟩
    · have hxV : x ∈ V := by
        have : x ∈ U ∪ V := by rw [hUV]; trivial
        exact this.resolve_left hxU
      have hj : JoinedIn V w x := hVp.joinedIn w hw.2 x hxV
      exact ⟨hj.somePath, fun h => absurd h hxU, fun _ t => hj.somePath_mem t⟩
  choose η hηU hηV using hex
  have hη : ∀ (x y : X) (p : Path x y), ((∀ t, p t ∈ U) ∨ (∀ t, p t ∈ V)) →
      p.Homotopic ((η x).symm.trans (η y)) := by
    intro x y p hp
    rcases hp with h | h
    · have hx : x ∈ U := by simpa using h 0
      have hy : y ∈ U := by simpa using h 1
      refine Path.Homotopic.of_forall_mem_of_isSimplyConnected hU1 _ _ h ?_
      intro t
      have : ((η x).symm.trans (η y)) t ∈ range ((η x).symm.trans (η y)) := mem_range_self t
      rw [Path.trans_range, Path.symm_range] at this
      rcases this with ⟨s, hs⟩ | ⟨s, hs⟩
      · rw [← hs]; exact hηU x hx s
      · rw [← hs]; exact hηU y hy s
    · have hx : x ∈ V := by simpa using h 0
      have hy : y ∈ V := by simpa using h 1
      refine Path.Homotopic.of_forall_mem_of_isSimplyConnected hV1 _ _ h ?_
      intro t
      have : ((η x).symm.trans (η y)) t ∈ range ((η x).symm.trans (η y)) := mem_range_self t
      rw [Path.trans_range, Path.symm_range] at this
      rcases this with ⟨s, hs⟩ | ⟨s, hs⟩
      · rw [← hs]; exact hηV x hx s
      · rw [← hs]; exact hηV y hy s
  -- every path is homotopic to the canonical path through the base point
  have canon : ∀ {a b : X} (γ : Path a b), γ.Homotopic ((η a).symm.trans (η b)) := by
    intro a b γ
    have h := subpath_homotopic_of_cover hU hV hUV η hη γ
    rw [Path.subpath_zero_one] at h
    have gen : ∀ (a' b' : X) (ha : a' = a) (hb : b' = b),
        (γ.cast ha hb).Homotopic ((η a').symm.trans (η b')) →
        γ.Homotopic ((η a).symm.trans (η b)) := by
      intro a' b' ha hb
      subst ha hb
      intro h
      simpa using h
    exact gen _ _ γ.source γ.target h
  rw [simply_connected_iff_paths_homotopic']
  exact ⟨hpc, fun p₁ p₂ => (canon p₁).trans (canon p₂).symm⟩

end SimplyConnectedSpace
