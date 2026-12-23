/-
The genus of a component of a disoriented surface between circles without marks.
-/
import Canon.ClarkMorrisonWalker.LocalPicture
import Canon.Lemmas.ClarkMorrisonWalker.EulerBound

/-!
# The genus of a component

When all seams are closed, a component has at most one region more than it has seams, so it is,
seams forgotten, of some genus: its Euler characteristic is two less twice a natural number and
less the number of its boundary circles.

## Main results

* `FurtherTheory.ClarkMorrisonWalker.exists_component_genus`.
-/

noncomputable section

namespace FurtherTheory.ClarkMorrisonWalker

open _root_.ClarkMorrisonWalker Sum DisorientedSurface

variable {S T : DisorientedSmoothing} (Y : DisorientedSurface S T)

/-- The component at a circle of either end. -/
def circleComp : S.Circle ⊕ T.Circle → Y.Component :=
  Sum.elim (fun c => Y.compOf (Y.regionOf (inl c))) fun c => Y.compOf (Y.regionOf (inr (inl c)))

/-- A component has at most one region more than it has seams. -/
theorem card_regions_le (k : Y.Component) :
    Nat.card {r // Y.compOf r = k} ≤ Nat.card {z // Y.seamComp z = k} + 1 := by
  classical
  have := Fintype.ofFinite Y.Region
  have := Fintype.ofFinite Y.Seam
  let f : ({r // Y.compOf r = k} → ZMod 2) →ₗ[ZMod 2] {z // Y.seamComp z = k} → ZMod 2 :=
    LinearMap.pi fun z =>
      sumAt ⟨Y.regionOf (inr (inr (z.1, true))), (Y.compOf_side z.1 true).trans z.2⟩
        ⟨Y.regionOf (inr (inr (z.1, false))), (Y.compOf_side z.1 false).trans z.2⟩
  have h := card_le_finrank_range_add f (fun _ => ()) fun x hx => by
    let F : Y.Region → ZMod 2 := fun r => if h : Y.compOf r = k then x ⟨r, h⟩ else 0
    let G : Y.Component → ZMod 2 := Quot.lift F (by
      rintro _ _ ⟨z, rfl, rfl⟩
      by_cases hz : Y.seamComp z = k
      · simp only [F, dif_pos ((Y.compOf_side z true).trans hz),
          dif_pos ((Y.compOf_side z false).trans hz)]
        exact CharTwo.add_eq_zero.1 (congrFun hx ⟨z, hz⟩)
      · simp only [F, dif_neg fun h => hz ((Y.compOf_side z true).symm.trans h),
          dif_neg fun h => hz ((Y.compOf_side z false).symm.trans h)])
    refine ⟨fun _ => G k, fun a => ?_⟩
    exact (dif_pos a.2).symm.trans (congrArg G a.2)
  have h' := Submodule.finrank_le (LinearMap.range f)
  rw [Module.finrank_pi] at h'
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  simp only [Fintype.card_unit] at h
  omega

/-- **A component between circles without marks has a genus**, seams forgotten. -/
theorem exists_component_genus [IsEmpty (EndMark S T)] (k : Y.Component) :
    ∃ g : ℕ, fiberSum Y.euler Y.compOf k =
      2 - 2 * (g : ℤ) - Nat.card {c // circleComp Y c = k} := by
  classical
  have := Fintype.ofFinite Y.Region
  let V := {r // Y.compOf r = k}
  have hsum : fiberSum Y.euler Y.compOf k = ∑ v : V, Y.euler v.1 := by
    rw [fiberSum, finsum_eq_sum_of_fintype, ← Finset.sum_filter]
    exact Finset.sum_subtype _ (fun r => by simp) _
  have hb : ∑ v : V, Nat.card (Y.BoundaryCurve v.1) =
      Nat.card {c // circleComp Y c = k} + 2 * Nat.card {z // Y.seamComp z = k} := by
    simp only [DisorientedSurface.natCard_boundaryCurve_of_isEmpty]
    rw [← Nat.card_sigma]
    refine (Nat.card_congr (Equiv.sigmaSubtypeFiberEquivSubtype Y.regionOf
      (p := fun p => Y.compOf (Y.regionOf p) = k) fun p => Iff.rfl)).trans ?_
    have e : {p // Y.compOf (Y.regionOf p) = k} ≃
        {c // circleComp Y c = k} ⊕ {z // Y.seamComp z = k} × Bool :=
      { toFun := fun p => match p with
          | ⟨inl c, h⟩ => inl ⟨inl c, h⟩
          | ⟨inr (inl c), h⟩ => inl ⟨inr c, h⟩
          | ⟨inr (inr (z, b)), h⟩ => inr (⟨z, (Y.compOf_side z b).symm.trans h⟩, b)
        invFun := Sum.elim
          (fun c => match c with
            | ⟨inl c, h⟩ => ⟨inl c, h⟩
            | ⟨inr c, h⟩ => ⟨inr (inl c), h⟩)
          fun z => ⟨inr (inr (z.1.1, z.2)), (Y.compOf_side z.1.1 z.2).trans z.1.2⟩
        left_inv := by rintro ⟨c | c | ⟨z, b⟩, h⟩ <;> rfl
        right_inv := by rintro (⟨c | c, h⟩ | ⟨⟨z, h⟩, b⟩) <;> rfl }
    rw [Nat.card_congr e, Nat.card_sum, Nat.card_prod]
    simp [mul_comm]
  obtain ⟨r₀, hr₀⟩ := Quot.exists_rep k
  have hV : 0 < Nat.card V := Nat.card_pos_iff.2 ⟨⟨⟨r₀, hr₀⟩⟩, inferInstance⟩
  have hle := card_regions_le Y k
  choose g hg using Y.exists_genus
  refine ⟨(∑ v : V, g v.1) + (Nat.card {z // Y.seamComp z = k} + 1 - Nat.card V), ?_⟩
  rw [hsum]
  simp only [hg, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Finset.mul_sum, ← Nat.cast_sum, ← Nat.card_eq_fintype_card (α := V)]
  rw [show (∑ v : V, Nat.card (BoundaryCurveOf Y.seamOf Y.regionOf v.1)) = _ from hb]
  have hle' : Nat.card V ≤ Nat.card {z // Y.seamComp z = k} + 1 := hle
  push_cast [Nat.cast_sub hle']
  ring

end FurtherTheory.ClarkMorrisonWalker
