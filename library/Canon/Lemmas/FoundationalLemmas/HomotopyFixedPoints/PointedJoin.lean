import Canon.Lemmas.StableHomotopy.LevelZero
import Canon.Topology.MilnorJoin

/-!
# `EG₊` as a naive equivariant spectrum

The universal free space with a disjoint fixed base point, placed in level `0`. For a nontrivial
group its base point is its only fixed point.
-/

universe u

namespace FoundationalLemmas.HomotopyFixedPoints

open GSpectrum

variable {G : Type u} [Group G] [TopologicalSpace G]

/-- `EG` with a disjoint base point. -/
def PointedJoin (G : Type u) [Group G] [TopologicalSpace G] : Type u :=
  MilnorJoin G ⊕ PUnit.{u + 1}

/-- A point of `EG` as a point of `EG₊`. -/
def PointedJoin.ofJoin (a : MilnorJoin G) : PointedJoin G := Sum.inl a

/-- The added base point of `EG₊`. -/
def PointedJoin.basePoint : PointedJoin G := Sum.inr PUnit.unit

/-- The topology of `EG₊`, that of the disjoint union. -/
instance : TopologicalSpace (PointedJoin G) :=
  inferInstanceAs (TopologicalSpace (MilnorJoin G ⊕ PUnit.{u + 1}))

/-- The group acts on `EG₊` by its action on `EG`, the base point being fixed. -/
noncomputable instance : MulAction G (PointedJoin G) where
  smul g := Sum.map (g • ·) id
  one_smul z := by
    change Sum.map (fun a => (1 : G) • a) id z = z
    rcases z with a | a
    · exact congrArg Sum.inl (one_smul G a)
    · rfl
  mul_smul g h z := by
    change Sum.map (fun a => (g * h) • a) id z =
      Sum.map (fun a => g • a) id (Sum.map (fun a => h • a) id z)
    rcases z with a | a
    · exact congrArg Sum.inl (mul_smul g h a)
    · rfl

/-- The action of `G` on `EG₊` is continuous. -/
instance [ContinuousMul G] : ContinuousSMul G (PointedJoin G) where
  continuous_smul := by
    have h : Continuous fun p : (G × MilnorJoin G) ⊕ (G × PUnit.{u + 1}) =>
        Sum.elim (fun q : G × MilnorJoin G => (Sum.inl (q.1 • q.2) : MilnorJoin G ⊕ PUnit.{u + 1}))
          (fun q : G × PUnit.{u + 1} => Sum.inr q.2) p :=
      (continuous_inl.comp continuous_smul).sumElim (continuous_inr.comp continuous_snd)
    refine (h.comp Homeomorph.prodSumDistrib.continuous).congr fun p => ?_
    rcases p with ⟨g, a | a⟩ <;> rfl

/-- The `G`-spectrum with `EG₊` in level `0`. -/
noncomputable def joinSpectrum (G : Type u) [Group G] [TopologicalSpace G] [ContinuousMul G] :
    GSpectrum.{u} G :=
  levelZero G (PointedJoin G) PointedJoin.basePoint fun _ => rfl

/-- For a nontrivial group the base point is the only fixed point of `EG₊`. -/
theorem eq_base_of_fixed_joinSpectrum [ContinuousMul G] [Nontrivial G]
    (x : (joinSpectrum G).space 0) (hx : ∀ g, (joinSpectrum G).act 0 g x = x) :
    x = (joinSpectrum G).base 0 := by
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  rcases x with a | ⟨⟩
  · exact absurd (MilnorJoin.eq_one_of_smul_eq (Sum.inl_injective (hx g))) hg
  · rfl

end FoundationalLemmas.HomotopyFixedPoints
