/-
Points of a Kostant slice and their centralisers.
-/
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Slice.RankBound
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Slice.Transversal
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.Interface

/-!
# Points of a Kostant slice

The Kostant slice of a principal `𝔰𝔩₂`-triple `(e, h, f)` consists of the linear forms that agree
with `κ(e, ·)` on the image of `ad f`.  At a point `s` of the slice the form `(x, y) ↦ s ⁅x, y⁆` is
nondegenerate on this image, whose orthogonal space is the centraliser of `s`.

## Main results

* `FurtherTheory.GinzburgKazhdan.mem_kostantSlice_iff_forall`: the equations of the slice.
* `FurtherTheory.GinzburgKazhdan.lie_eq_zero_of_mem_kostantSlice`: the nondegeneracy.
* `FurtherTheory.GinzburgKazhdan.centralizes_of_forall_lie`: the orthogonal space.
-/

open Module LieAlgebra ComplexAlgebraicGroup

namespace FurtherTheory.GinzburgKazhdan

/-- The two nilpotent members of a triple have centralisers of the same dimension. -/
theorem finrank_ker_ad_eq {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
    [FiniteDimensional K L] {h e f : L} (t : IsSl2Triple h e f) :
    finrank K (LinearMap.ker (ad K L f)) = finrank K (LinearMap.ker (ad K L e)) := by
  have key : ∀ {h e f : L}, IsSl2Triple h e f →
      finrank K (LinearMap.ker (ad K L e)) ≤ finrank K (LinearMap.ker (ad K L f)) := by
    intro h e f t
    have htop : LinearMap.ker (ad K L f) ⊔ LinearMap.range (ad K L e) = ⊤ :=
      eq_top_iff.2 fun y _ ↦ by
        obtain ⟨a, x, ha, rfl⟩ := exists_add_lie_lie K t (lie_zero f) y
        rw [add_zero]
        exact Submodule.add_mem_sup ha ⟨⁅f, x⁆, rfl⟩
    have h1 := Submodule.finrank_add_le_finrank_add_finrank (LinearMap.ker (ad K L f))
      (LinearMap.range (ad K L e))
    rw [htop, finrank_top, ← LinearMap.finrank_range_add_finrank_ker (ad K L e)] at h1
    omega
  exact le_antisymm (key t.symm) (key t)

variable {G : ComplexAlgebraicGroup} [IsSemisimple ℂ G.LieAlg] {e h f : G.LieAlg}
  (hehf : IsPrincipalSl2Triple e h f) {s : Module.Dual ℂ G.LieAlg}

/-- The Kostant slice is cut out by the values on the image of `ad f`. -/
theorem mem_kostantSlice_iff_forall : s ∈ kostantSlice hehf ↔
    ∀ u, s ⁅f, u⁆ = killingForm ℂ G.LieAlg e ⁅f, u⁆ := by
  have hκ := IsKilling.killingForm_nondegenerate ℂ G.LieAlg
  rw [GarsideBaxter.MooreTachikawa.mem_kostantSlice_iff hehf]
  constructor
  · rintro ⟨v, hv, rfl⟩ u
    have : killingForm ℂ G.LieAlg v ⁅f, u⁆ = 0 := by
      rw [← LieModule.traceForm_apply_lie_apply, ← lie_skew, hv, neg_zero, map_zero,
        LinearMap.zero_apply]
    rw [map_add, LinearMap.add_apply, this, add_zero]
  · intro hs
    obtain ⟨y, rfl⟩ : ∃ y, killingForm ℂ G.LieAlg y = s :=
      (LinearMap.BilinForm.toDual _ hκ).surjective s
    refine ⟨y - e, ?_, by rw [add_sub_cancel]⟩
    refine hκ.1 _ fun u ↦ ?_
    rw [LieModule.traceForm_apply_lie_apply', map_sub, LinearMap.sub_apply, hs, sub_self, neg_zero]

/-- At a point of the slice the form `s ⁅·, ·⁆` is nondegenerate on the image of `ad f`. -/
theorem lie_eq_zero_of_mem_kostantSlice (hs : s ∈ kostantSlice hehf) {u : G.LieAlg}
    (hu : ∀ w, s ⁅⁅f, u⁆, ⁅f, w⁆⁆ = 0) : ⁅f, u⁆ = 0 := by
  obtain ⟨v, hv, rfl⟩ := (GarsideBaxter.MooreTachikawa.mem_kostantSlice_iff hehf).1 hs
  exact lie_eq_zero_of_forall_killingForm hehf.1 hv hu

/-- An element orthogonal to the image of `ad f` for the form of a point of the slice centralises
this point. -/
theorem centralizes_of_forall_lie (hs : s ∈ kostantSlice hehf) {x : G.LieAlg}
    (hx : ∀ w, s ⁅x, ⁅f, w⁆⁆ = 0) (y : G.LieAlg) : s ⁅x, y⁆ = 0 := by
  have hκ := IsKilling.killingForm_nondegenerate ℂ G.LieAlg
  obtain ⟨p, hp⟩ : ∃ p, killingForm ℂ G.LieAlg p = s :=
    (LinearMap.BilinForm.toDual _ hκ).surjective s
  let A : Submodule ℂ G.LieAlg :=
    { carrier := {x | ∀ w, s ⁅x, ⁅f, w⁆⁆ = 0}
      add_mem' := fun ha hb w ↦ by rw [add_lie, map_add, ha, hb, add_zero]
      zero_mem' := fun w ↦ by rw [zero_lie, map_zero]
      smul_mem' := fun c a ha w ↦ by rw [smul_lie, map_smul, ha, smul_zero] }
  have hC : ∀ z ∈ LinearMap.ker (ad ℂ G.LieAlg p), ∀ y, s ⁅z, y⁆ = 0 := fun z hz y ↦ by
    rw [← hp, ← LieModule.traceForm_apply_lie_apply, show ⁅p, z⁆ = 0 from hz, map_zero,
      LinearMap.zero_apply]
  have hle : LinearMap.ker (ad ℂ G.LieAlg p) ≤ A := fun z hz w ↦ hC z hz _
  have hdisj : A ⊓ LinearMap.range (ad ℂ G.LieAlg f) = ⊥ := by
    refine eq_bot_iff.2 ?_
    rintro _ ⟨ha, u, rfl⟩
    exact lie_eq_zero_of_mem_kostantSlice hehf hs ha
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq A (LinearMap.range (ad ℂ G.LieAlg f))
  have h2 := Submodule.finrank_le (A ⊔ LinearMap.range (ad ℂ G.LieAlg f))
  have h3 := LinearMap.finrank_range_add_finrank_ker (ad ℂ G.LieAlg f)
  have h4 := rank_le_finrank_ker_ad ℂ p
  have h5 : finrank ℂ (LinearMap.ker (ad ℂ G.LieAlg f)) = rank ℂ G.LieAlg :=
    (finrank_ker_ad_eq (L := G.LieAlg) hehf.1).trans hehf.2
  rw [hdisj, finrank_bot] at h1
  have hA : A = LinearMap.ker (ad ℂ G.LieAlg p) :=
    (Submodule.eq_of_le_of_finrank_le hle (by omega)).symm
  exact hC x (hA ▸ hx) y

end FurtherTheory.GinzburgKazhdan
