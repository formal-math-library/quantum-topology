/-
Rings in place of the disks of a tangle in level position.
-/
import Canon.Lemmas.Kirby.DiskValue.NestedCubes

/-!
# Rings in level position

Every framed tangle in level position is drawn as a ribbon diagram in which rings take the place of
the disks.

## Main results

* `Kirby.IsInLevels.eventually_windows`: windows of the disks.
* `Kirby.IsInLevels.exists_isRinged`: rings in place of the disks.
-/

open CategoryTheory MonoidalCategory Set Filter RibbonGraphB TangleB
open Kirby.KirbyTangleCat FurtherNotions FurtherNotions.KirbyPlug FurtherNotions.KirbyPlug.Enlargement
open FurtherNotions.KirbyValue Kirby.DiskValue
open scoped Topology

universe w v u

noncomputable section

namespace Kirby

variable {ι : Type} [Finite ι] {a c : ℕ} {T : FramedTangleB a c} {H x r : ι → ℝ}

/-- Thin boxes about the disks are disjoint windows. -/
theorem IsInLevels.eventually_windows (h : IsInLevels T H x r) {V : Type u} [Category.{v} V]
    (X : V) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (∀ k, ∃ Z, IsWindow ((ribbons T X).map toCube)
      (toCube '' levelDisk (H k) (x k) (r k)) (levelBox (H k) (x k) (r k) ε) Z) ∧
        Pairwise fun k l => Disjoint (levelBox (H k) (x k) (r k) ε '' Icc 0 1)
          (levelBox (H l) (x l) (r l) ε '' Icc 0 1) := by
  have h1 (k l : ι) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), k ≠ l → ε < |H k - H l| / 2 := by
    by_cases hkl : k = l
    · exact .of_forall fun ε h => absurd hkl h
    · have := abs_pos.2 (sub_ne_zero.2 (h.injective.ne hkl))
      filter_upwards [Ioo_mem_nhdsGT (half_pos this)] with ε hε _ using hε.2
  have h2 (k : ι) := eventually_isWindow h.height_eq (h.level_mem k)
    (h.isVerticalAt _ (Or.inr (Or.inr ⟨k, rfl⟩))).1 (h.isVerticalAt _ (Or.inr (Or.inr ⟨k, rfl⟩))).2
    (h.radius_mem k).1 (h.radius_mem k).2.1 (h.radius_mem k).2.2 (h.abs_sub_ne k) X
  filter_upwards [eventually_all.2 h2, eventually_all.2 fun k => eventually_all.2 (h1 k),
    self_mem_nhdsWithin] with ε h3 h4 h5
  refine ⟨h3, fun k l hkl => disjoint_left.2 fun z hz hz' => ?_⟩
  have h6 (k : ι) : 0 < r k + ε := add_pos (h.radius_mem k).1.1 h5
  have h7 := ((mem_image_levelBox (h6 k) h5).1 hz).2.2
  have h8 := ((mem_image_levelBox (h6 l) h5).1 hz').2.2
  rw [abs_sub_comm] at h7
  have h9 := (abs_sub_le (H k) z.2.2 (H l)).trans (add_le_add h7 h8)
  linarith [h4 k l hkl]

attribute [local instance] KirbyValue.rightRigidCategory strandPairing

/-- **Rings in place of the disks** of a tangle in level position. -/
theorem IsInLevels.exists_isRinged (h : IsInLevels T H x r) (E : Enlargement.{w} kirbyRings) :
    ∃ (A B : Boundary E.Obj) (D R : Diagram A B), A.IsCentred ∧ B.IsCentred ∧
      framedPoints D.figure = pushPair toCube '' halfPlanes T ∧
        IsRinged D R (range fun k => toCube '' levelDisk (H k) (x k) (r k)) := by
  obtain ⟨A, B, D, hA, hB, h0, hX, hD, hf⟩ := exists_diagram (X := (⟨strand⟩ : E.Obj)) rfl
    h.width_eq h.height_eq fun z hz => h.isVerticalAt z (hz.imp_right Or.inl)
  obtain ⟨ε, hw, hd⟩ := (h.eventually_windows (⟨strand⟩ : E.Obj)).exists
  choose Z hZ using hw
  rw [← hD] at hZ
  obtain ⟨F, -, hR⟩ := exists_ringed hA hB h0 hX hZ hd
  obtain ⟨R, hR, -⟩ := hR univ
  exact ⟨A, B, D, R, hA, hB, hf, image_univ ▸ hR⟩

end Kirby

end
