/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.StableTheory.Proofs.Bordism.CellularSum

/-!
# Maps of low dimension whose top cells cancel

Closed oriented manifolds of dimension one, two and three bound. So a cellular map of such a
manifold whose top cells cancel is bordant to the map of the empty manifold, already in the space of
its cells: the cells are removed one after the other, beginning with those of the highest dimension.

## Main results

* `FurtherTheorems.StableTheory.isBordantMap_emptyMap`: maps which miss the middle of the top cells.
* `FurtherTheorems.StableTheory.CellularMap.isBordantMap_emptyMap`: maps whose top cells cancel.
-/

open scoped Manifold ContDiff
open Set Function BordismB

noncomputable section

namespace FurtherTheorems.StableTheory

variable {X : Type} [TopologicalSpace X] {m : ℕ}

/-- A map of a manifold without points is bordant to the map of the empty manifold. -/
theorem isBordantMap_emptyMap_of_isEmpty {N : ClosedOrientedManifold m} [IsEmpty N.carrier]
    (f : C(N.carrier, X)) : IsBordantMap f (emptyMap X m) := by
  let φ : N.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ (ClosedOrientedManifold.empty m).carrier :=
    { toEquiv := Equiv.equivOfIsEmpty _ _
      contMDiff_toFun := isEmptyElim
      contMDiff_invFun := isEmptyElim }
  convert IsBordantMap.of_diffeo φ isEmptyElim (emptyMap X m) using 1
  exact ContinuousMap.ext isEmptyElim

/-- **A map to a complex which misses the middle of the cells of its own dimension is bordant to the
map of the empty manifold**, in dimension one, two and three. -/
theorem isBordantMap_emptyMap (h₁ : 1 ≤ m) (h₂ : m ≤ 3) (S : Finset (Cell X)) (hS : IsFaceClosed S)
    (hdim : ∀ τ ∈ S, τ.1 ≤ m) (N : ClosedOrientedManifold m) (g : C(N.carrier, realize S))
    (hg : ∀ τ ∈ S, τ.1 = m → ∀ x, (g x : CoordSpace X) ≠ coord τ.2 stdSimplex.barycenter) :
    IsBordantMap g (emptyMap (realize S) m) := by
  classical
  obtain ⟨n, hn⟩ : ∃ n, S.card = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing S N with
  | _ n ih =>
    obtain rfl | hne := S.eq_empty_or_nonempty
    · have : IsEmpty N.carrier := ⟨fun x => by
        obtain ⟨τ, hτ, -⟩ := mem_realize.1 (g x).2
        exact Finset.notMem_empty τ hτ⟩
      exact isBordantMap_emptyMap_of_isEmpty g
    obtain ⟨σ, hσ, hmax⟩ := S.exists_max_image (fun τ => τ.1) hne
    have hT := hS.isTop hσ hmax
    -- a bordant map which misses the barycentre of the cell
    obtain ⟨L, g₁, hg₁, hne, hg₁'⟩ :
        ∃ (L : ClosedOrientedManifold m) (g₁ : C(L.carrier, realize S)), IsBordantMap g g₁ ∧
        (∀ x, (g₁ x : CoordSpace X) ≠ coord σ.2 stdSimplex.barycenter) ∧
        ∀ τ ∈ S, τ.1 = m → ∀ x, (g₁ x : CoordSpace X) ≠ coord τ.2 stdSimplex.barycenter := by
      by_cases hm : σ.1 = m
      · exact ⟨N, g, IsBordantMap.refl g, hg σ hσ hm, hg⟩
      have hσm := hdim σ hσ
      obtain ⟨Φ, hΦ, hΦ0⟩ := hT.exists_isOpenEmbedding
      obtain ⟨L, g₁, h1, h2⟩ := exists_isBordantMap_forall_ne (q := m - σ.1) (m := m) (by omega)
        (by omega) (by omega) N hΦ g
      exact ⟨L, g₁, h1, fun x hx => h2 x (Subtype.ext (hx.trans hΦ0.symm)), fun τ hτ hτm =>
        absurd (hmax τ hτ) (by omega)⟩
    obtain ⟨g₂, hg₂, hr, hb⟩ := hT.exists_homotopic_erase g₁ hne
    let g₃ : C(L.carrier, realize (S.erase σ)) :=
      ⟨fun x => ⟨g₂ x, hr x⟩, (continuous_subtype_val.comp g₂.continuous).subtype_mk _⟩
    have h3 := ih _ (hn ▸ Finset.card_erase_lt_of_mem hσ) (S.erase σ) (hS.erase hT)
      (fun τ hτ => hdim τ (Finset.mem_of_mem_erase hτ)) L g₃ (fun τ hτ hτm x hx => by
        have hτS := Finset.mem_of_mem_erase hτ
        rcases hb x with h | ⟨t, ht, h⟩
        · exact hg₁' τ hτS hτm x ((congrArg Subtype.val h).symm.trans hx)
        · have h1 : coord τ.2 stdSimplex.barycenter = coord σ.2 t := hx.symm.trans h
          obtain ⟨φ, hφ, he⟩ := exists_face_of_coord_ne_zero (h1 ▸ coord_self_ne_zero τ.2 fun i =>
            inv_ne_zero (Nat.cast_ne_zero.2 Fintype.card_ne_zero))
          exact (hS.isTop hτS fun ρ hρ => (hdim ρ hρ).trans hτm.ge).face_ne σ hσ
            (Finset.ne_of_mem_erase hτ).symm φ hφ he) rfl
    let ι : C(realize (S.erase σ), realize S) :=
      ⟨inclusion (biUnion_subset_biUnion_left fun τ hτ => Finset.mem_of_mem_erase hτ),
        continuous_inclusion _⟩
    have h4 := h3.comp_left ι
    rw [show ι.comp (emptyMap (realize (S.erase σ)) m) = emptyMap (realize S) m from
      ContinuousMap.ext isEmptyElim] at h4
    exact (hg₁.trans (IsBordantMap.of_homotopic hg₂)).trans h4

/-- **A cellular map of dimension one, two or three whose top cells cancel is bordant, in the space
of its cells, to the map of the empty manifold.** -/
theorem CellularMap.isBordantMap_emptyMap (h₁ : 1 ≤ m) (h₂ : m ≤ 3) {M : ClosedOrientedManifold m}
    {f : C(M.carrier, X)} (D : CellularMap M f) (h : D.chain = 0) :
    IsBordantMap D.toRealize (emptyMap (realize D.cells) m) := by
  obtain ⟨L, g, hg, hne⟩ := D.exists_isBordantMap_forall_ne h
  exact hg.trans (StableTheory.isBordantMap_emptyMap h₁ h₂ D.cells D.isFaceClosed D.dim_le L g hne)

end FurtherTheorems.StableTheory
