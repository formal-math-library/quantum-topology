/-
Solid pieces and the kinds of vertices of a tree of tori.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.Pieces.Proofs.LatticeUnsplit
import Canon.Lemmas.FurtherProofs.UniversalPairing.Pieces.Proofs.SolidVertex
import Canon.Lemmas.FurtherProofs.UniversalPairing.TorusTree.Proofs.KleinNormal

/-!
# The solid pieces of a tree of tori

The hyperbolic vertices of a tree of tori are unsplit and have no fibre.  Seifert and Klein vertices
have a fibre.  So the solid pieces are the groups of the hyperbolic vertices.

## Main results

* `UniversalPairing.IsTorusTree.isSolidPiece_iff`: solid pieces are hyperbolic vertex groups.
-/

open MulAction Function Hyperbolic Hyperbolic.HalfSpaceModel
open LowDimensionalTopology.SeifertBordered LowDimensionalTopology.Splitting

namespace UniversalPairing

section Fibre

variable {X V : Type*} [Group X] [MulAction X V] {T : SimpleGraph V} {v : V} {t : X}

/-- The group of a hyperbolic vertex is unsplit. -/
theorem IsLatticeVertex.isUnsplit (hv : IsLatticeVertex X T v) : IsUnsplit (stabilizer X v) := by
  obtain ⟨ρ, c, hρ, hΓ, -⟩ := hv
  exact isUnsplit_of_lattice le_rfl hρ hΓ

/-- The group of a hyperbolic vertex has no fibre. -/
theorem IsLatticeVertex.eq_one_of_isFibreOf (hv : IsLatticeVertex X T v)
    (ht : IsFibreOf t (stabilizer X v)) : t = 1 := by
  obtain ⟨ρ, c, hρ, hΓ, -⟩ := hv
  let τ : stabilizer X v := ⟨t, ht.1⟩
  have hτ : Subgroup.zpowers τ = ⊥ := by
    refine eq_bot_of_lattice le_rfl hρ hΓ _ (fun k hk g => ?_) fun k hk l hl => ?_
    · obtain ⟨m, rfl⟩ := hk
      rw [← conj_zpow]
      refine zpow_mem ?_ m
      rcases ht.2 g g.2 with h | h
      · rw [show g * τ * g⁻¹ = τ from Subtype.ext h]
        exact Subgroup.mem_zpowers τ
      · rw [show g * τ * g⁻¹ = τ⁻¹ from Subtype.ext h]
        exact inv_mem (Subgroup.mem_zpowers τ)
    · obtain ⟨m, rfl⟩ := hk
      obtain ⟨n, rfl⟩ := hl
      exact Commute.zpow_zpow_self τ m n
  exact congrArg Subtype.val (Subgroup.zpowers_eq_bot.1 hτ)

/-- The fibre of a Seifert vertex. -/
theorem IsSeifertVertex.isFibreOf (hv : IsSeifertVertex T v t) : IsFibreOf t (stabilizer X v) := by
  obtain ⟨ε, g, r, n, α, β, e, a, hL, -, rfl, -⟩ := hv
  refine ⟨(e.symm fibre).2, fun k hk => ?_⟩
  have h := congrArg (fun x => (e.symm x : X)) (conj_fibre_bordered (e ⟨k, hk⟩))
  simp only [map_mul, map_inv, map_zpow, e.symm_apply_apply] at h
  rcases Int.units_eq_one_or (sign (e ⟨k, hk⟩)) with h1 | h1
  · exact .inl (by simpa [h1] using h)
  · exact .inr (by simpa [h1] using h)

/-- A Klein vertex has a fibre. -/
theorem IsKleinVertex.exists_isFibreOf (hT : IsTorusTree X T) (hv : IsKleinVertex X T v) :
    ∃ t : X, t ≠ 1 ∧ IsFibreOf t (stabilizer X v) := by
  obtain ⟨k, b, hk, hb, hkb, hall, x, hxv, hxb, hxk⟩ := hv
  have hadj : ∀ {g : X} {c : V}, g • v = v → T.Adj v c → T.Adj v (g • c) := fun {g c} hg hc => by
    have h := hT.smul_adj g hc
    rwa [hg] at h
  have hkk : k • k • b = b := (hall _ (hadj hk (hadj hk hb))).resolve_right fun h =>
    hkb (smul_left_cancel k h)
  have hfix : ∀ {g : X}, g • v = v → g • b = b → g • k • b = k • b := fun hg hgb =>
    (hall _ (hadj hg (hadj hk hb))).resolve_left fun h =>
      hkb (smul_left_cancel _ (h.trans hgb.symm))
  have hcomm := hT.isCommutativeTree.commute hb
  -- the edge group contains the conjugate of `x`, and the quotient is inverted
  obtain ⟨y, hy⟩ : ∃ y, k * x * k⁻¹ = y := ⟨_, rfl⟩
  have hyv : y • v = v := by
    rw [← hy, mul_smul, mul_smul, inv_smul_eq_iff.2 hk.symm, hxv, hk]
  have hyb : y • b = b := by
    rw [← hy, mul_smul, mul_smul, inv_smul_eq_iff.2 hkk.symm, hfix hxv hxb, hkk]
  have hyk : k * y * k⁻¹ = x := by
    rw [← hy, ← mul_assoc, ← mul_assoc, (hcomm (k * k) x (by rw [mul_smul, hk, hk])
      (by rw [mul_smul, hkk]) hxv hxb).eq]
    group
  have htv : (x * y⁻¹) • v = v := by rw [mul_smul, inv_smul_eq_iff.2 hyv.symm, hxv]
  have htb : (x * y⁻¹) • b = b := by rw [mul_smul, inv_smul_eq_iff.2 hyb.symm, hxb]
  refine ⟨x * y⁻¹, fun h => hxk ?_, htv, fun g hg => ?_⟩
  · rwa [mul_inv_eq_one, ← hy, eq_mul_inv_iff_mul_eq] at h
  · rcases hall _ (hadj hg hb) with h | h
    · exact .inl (mul_inv_eq_iff_eq_mul.2 (hcomm _ _ hg h htv htb).eq)
    · have h1 := (hcomm (k⁻¹ * g) _ (by rw [mul_smul, hg, inv_smul_eq_iff.2 hk.symm])
        (by rw [mul_smul, h, inv_smul_smul]) htv htb).eq
      right
      calc g * (x * y⁻¹) * g⁻¹ = k * (k⁻¹ * g * (x * y⁻¹)) * g⁻¹ := by group
        _ = k * x * k⁻¹ * (k * y * k⁻¹)⁻¹ := by rw [h1]; group
        _ = (x * y⁻¹)⁻¹ := by rw [hy, hyk]; group

end Fibre

section Solid

variable {X V : Type} [Group X] [MulAction X V] {T : SimpleGraph V} {v : V}

/-- The group of a hyperbolic vertex is a solid piece. -/
theorem IsLatticeVertex.isSolidPiece (hT : IsCommutativeTree X T) (hv : IsLatticeVertex X T v) :
    IsSolidPiece (stabilizer X v) :=
  ⟨hv.isUnsplit.isRigidPiece_stabilizer hT, fun _ => hv.eq_one_of_isFibreOf⟩

variable (hT : IsTorusTree X T)
  (hV : ∀ v, IsLatticeVertex X T v ∨ (∃ t : X, IsSeifertVertex T v t) ∨ IsKleinVertex X T v)
include hT hV

/-- Every vertex group is unsplit or has a fibre. -/
theorem IsTorusTree.isUnsplit_or (v : V) :
    IsUnsplit (stabilizer X v) ∨ ∃ t : X, t ≠ 1 ∧ IsFibreOf t (stabilizer X v) :=
  (hV v).imp (·.isUnsplit) (·.elim (fun ⟨t, h⟩ => ⟨t, h.ne_one, h.isFibreOf⟩)
    (·.exists_isFibreOf hT))

/-- **The solid pieces are the groups of the hyperbolic vertices.** -/
theorem IsTorusTree.isSolidPiece_iff {K : Subgroup X} :
    IsSolidPiece K ↔ ∃ v, IsLatticeVertex X T v ∧ stabilizer X v = K := by
  constructor
  · intro hK
    obtain ⟨v, rfl⟩ := hK.exists_eq_stabilizer hT.isCommutativeTree (hT.isUnsplit_or hV)
    refine ⟨v, (hV v).resolve_right fun h => ?_, rfl⟩
    obtain ⟨t, ht, h⟩ : ∃ t : X, t ≠ 1 ∧ IsFibreOf t (stabilizer X v) :=
      h.elim (fun ⟨t, h⟩ => ⟨t, h.ne_one, h.isFibreOf⟩) (·.exists_isFibreOf hT)
    exact ht (hK.2 t h)
  · rintro ⟨v, hv, rfl⟩
    exact hv.isSolidPiece hT.isCommutativeTree

end Solid

end UniversalPairing
