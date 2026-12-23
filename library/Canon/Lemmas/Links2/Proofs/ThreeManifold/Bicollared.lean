/-
Bicollared and locally bicollared subsets of the proofs and of the library.
-/
import Canon.Lemmas.Links2.Proofs.ThreeManifold.TwoSidedCut
import Canon.Published2.LocallyFlat.Bicollared

/-!
# Bicollared subsets of the proofs and the official bicollars

The proofs parametrise a bicollar by the interval `(-1, 1)`, the official notion by the line; for
the rest the notions are the same, for all subsets of all spaces.

## Main statements

* `Published2.Links.ThreeManifold.isTwoSided_iff_nonempty_bicollar`: `Canon.IsTwoSided S` says that
  the inclusion of `S` has an official bicollar.
* `Published2.Links.ThreeManifold.isTwoSided_iff_isTwoSided`: for closed `S` it says that the
  inclusion of `S` is two-sided in the official sense.
* `Published2.Links.ThreeManifold.isLocallyBicollared_iff`: the two notions of a locally bicollared
  subset agree.
-/

open Set Topology

namespace Published2.Links.ThreeManifold

variable {M : Type*} [TopologicalSpace M]

/-- The line is homeomorphic to `(-1, 1)` by a map that fixes zero. -/
theorem exists_homeomorph_Ioo : ∃ φ : ℝ ≃ₜ Ioo (-1 : ℝ) 1, φ 0 = ⟨0, by simp⟩ :=
  ⟨(orderIsoIooNegOneOne ℝ).toHomeomorph, Subtype.ext (by
    simp [orderIsoIooNegOneOne, Set.codRestrict])⟩

/-- A map has an official bicollar exactly when it is the middle level of an open embedding of its
source times `(-1, 1)`. -/
theorem nonempty_bicollar_iff {F : Type*} [TopologicalSpace F] (f : C(F, M)) :
    Nonempty f.Bicollar ↔
      ∃ c : F × Ioo (-1 : ℝ) 1 → M, IsOpenEmbedding c ∧ ∀ x, c (x, ⟨0, by simp⟩) = f x := by
  obtain ⟨φ, hφ⟩ := exists_homeomorph_Ioo
  constructor
  · rintro ⟨B⟩
    refine ⟨fun p => B.toFun (p.1, φ.symm p.2),
      B.isOpenEmbedding.comp ((Homeomorph.refl F).prodCongr φ.symm).isOpenEmbedding, fun x => ?_⟩
    simp [← hφ, B.zero]
  · rintro ⟨c, hc, hc0⟩
    have hcφ := hc.comp ((Homeomorph.refl F).prodCongr φ).isOpenEmbedding
    exact ⟨⟨⟨_, hcφ.continuous⟩, hcφ, fun x => (congrArg (fun t => c (x, t)) hφ).trans (hc0 x)⟩⟩

/-- A subset of any space is two-sided in the sense of the proofs exactly when its inclusion has an
official bicollar. -/
theorem isTwoSided_iff_nonempty_bicollar {S : Set M} :
    Canon.IsTwoSided S ↔ Nonempty (inclusionMap S).Bicollar :=
  (nonempty_bicollar_iff (inclusionMap S)).symm

/-- A closed subset of any space is two-sided in the sense of the proofs exactly when its inclusion
is two-sided in the official sense. -/
theorem isTwoSided_iff_isTwoSided {S : Set M} (hS : IsClosed S) :
    Canon.IsTwoSided S ↔ (inclusionMap S).IsTwoSided :=
  isTwoSided_iff_nonempty_bicollar.trans
    (and_iff_right hS.isClosedEmbedding_subtypeVal).symm

/-- The points of `S` in an open set, as a subset of `S` and as a subset of the whole space. -/
def preimageHomeomorph (S V : Set M) : (Subtype.val ⁻¹' V : Set S) ≃ₜ (S ∩ V : Set M) where
  toFun u := ⟨u.1.1, u.1.2, u.2⟩
  invFun v := ⟨⟨v.1, v.2.1⟩, v.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- A subset of any space is locally bicollared in the sense of the proofs exactly when it is in
the official sense. -/
theorem isLocallyBicollared_iff {S : Set M} :
    Canon.IsLocallyBicollared S ↔ LocallyFlat.IsLocallyBicollared S := by
  have key (V : Set M) : (∃ c : (Subtype.val ⁻¹' V : Set S) × Ioo (-1 : ℝ) 1 → M,
      IsOpenEmbedding c ∧ ∀ u, c (u, ⟨0, by simp⟩) = u.1) ↔
      Nonempty (inclusionMap (S ∩ V)).Bicollar := by
    rw [nonempty_bicollar_iff]
    let e := preimageHomeomorph S V
    constructor
    · rintro ⟨c, hc, h0⟩
      exact ⟨_, hc.comp (e.symm.prodCongr (.refl _)).isOpenEmbedding, fun x => h0 (e.symm x)⟩
    · rintro ⟨c, hc, h0⟩
      exact ⟨_, hc.comp (e.prodCongr (.refl _)).isOpenEmbedding, fun x => h0 (e x)⟩
  constructor
  · intro h x hx
    obtain ⟨U, hU, hxU, hc⟩ := h ⟨x, hx⟩
    obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.1 hU
    exact ⟨V, hV, hxU, (key V).1 hc⟩
  · intro h x
    obtain ⟨V, hV, hxV, hB⟩ := h x x.2
    exact ⟨_, hV.preimage continuous_subtype_val, hxV, (key V).2 hB⟩

/-- The same for the other copy of the notion of the proofs. -/
theorem portIsLocallyBicollared_iff {S : Set M} :
    Port.IsLocallyBicollared S ↔ LocallyFlat.IsLocallyBicollared S :=
  isLocallyBicollared_iff

end Published2.Links.ThreeManifold
