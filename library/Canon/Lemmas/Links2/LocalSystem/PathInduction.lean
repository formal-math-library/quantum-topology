import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic
import Mathlib.Topology.Subpath
import Mathlib.Topology.UnitInterval

/-!
# Induction on homotopy classes of paths along an open cover

Every path is, up to homotopy, a composite of paths each of which lies in one member of a given
open cover.
-/

open Set unitInterval

namespace Published2.LocalSystem

/-- A property of homotopy classes of paths which is stable under composition and holds for the
paths inside the members of an open cover holds for all classes. -/
theorem pathClass_induction {X ι : Type*} [TopologicalSpace X] {V : ι → Set X}
    (hV : ∀ i, IsOpen (V i)) (hcov : ∀ x, ∃ i, x ∈ V i)
    {P : ∀ ⦃x y : X⦄, Path.Homotopic.Quotient x y → Prop}
    (trans : ∀ ⦃x y z : X⦄ (p : Path.Homotopic.Quotient x y) (q : Path.Homotopic.Quotient y z),
      P p → P q → P (p.trans q))
    (small : ∀ i ⦃x y : X⦄ (γ : Path x y), (∀ t, γ t ∈ V i) → P (.mk γ))
    ⦃x y : X⦄ (p : Path.Homotopic.Quotient x y) : P p := by
  obtain ⟨γ⟩ := p
  obtain ⟨t, ht₀, hmono, ⟨n, hn⟩, ht⟩ := exists_monotone_Icc_subset_open_cover_unitInterval
    (fun i => (hV i).preimage γ.continuous) fun s _ => mem_iUnion.2 (hcov (γ s))
  have key : ∀ m, P (.mk (γ.subpath (t 0) (t m))) := by
    intro m
    induction m with
    | zero =>
      rw [Path.subpath_self]
      obtain ⟨i, hi⟩ := hcov (γ (t 0))
      exact small i _ fun _ => hi
    | succ m ih =>
      obtain ⟨i, hi⟩ := ht m
      have h := trans _ _ ih (small i (γ.subpath (t m) (t (m + 1))) fun s => ?_)
      · rwa [← Path.Homotopic.Quotient.mk_trans,
          Path.Homotopic.Quotient.eq.2 ⟨Path.Homotopy.subpathTransSubpath γ _ _ _⟩] at h
      · have : γ.subpath (t m) (t (m + 1)) s ∈ range (γ.subpath (t m) (t (m + 1))) := ⟨s, rfl⟩
        rw [Path.range_subpath_of_le _ _ _ (hmono m.le_succ)] at this
        obtain ⟨r, hr, hrs⟩ := this
        exact hrs ▸ hi hr
  have h := key n
  rw [ht₀, hn n le_rfl, Path.subpath_zero_one] at h
  have hcast : ∀ {a b : X} (ha : a = x) (hb : b = y), P (.mk (γ.cast ha hb)) → P (.mk γ) := by
    rintro _ _ rfl rfl h
    exact h
  exact hcast _ _ h

end Published2.LocalSystem
