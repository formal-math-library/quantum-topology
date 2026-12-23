/-
Lemmas only: every sheet of a modelled piece can be placed.
-/
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.Placing.LineStraighten
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.Placing.Normalised
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.Placing.Placed
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.Placing.SmallPath
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.Refinement
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.Step
import Canon.Lemmas.FloerLinks.Detection.Refinement.Exact

/-!
# Sheets can be placed

The lattice is refined three times after the overlap is shrunk, so every suture meets a middle slab.
A path of sheets makes the sheet slab-like where the rim is balanced; carried to the rounding and
extended it is on every small rounding on a path from the given one, and a small turn and a push in
thin tubes round its crossings with the lines of the lattice place it.

## Main results

* `FloerLinks.Lattice.canBePlaced`
-/

noncomputable section

open Set Filter Topology Canon.Sutured Grid.Cubical
open Canon (SphereThree toSphereThree)
open scoped Manifold ContDiff

namespace FloerLinks.Lattice

/-- **Every sheet of a modelled piece can be placed.** -/
theorem canBePlaced : CanBePlaced := by
  intro P φ ε N κ L c₀ e hN hfill hφ _ _ hreg h
  -- a small overlap in the lattice refined three times
  obtain ⟨e₁, h₁⟩ := h.exists_shrink hN (lt_min h.pos (by norm_num : (0 : ℝ) < 1 / 48))
    (min_le_left _ _)
  set c₁ := Detection.scaled 3 c₀
  have hc₁ : coarseCube 3 c₁ = c₀ := (Detection.coarseCube_scaled (by norm_num) c₀).1
  have h3 : (0 : ℕ) < 3 := by norm_num
  have hN' : 0 < N * 3 := Nat.mul_pos hN h3
  have hreg' : (L.refined 3).IsRegular :=
    hreg.refine h3 (Layout.mem_refined h3) fun _ _ _ hs => (Layout.refined_keep h3 hs).1
  have hle : min κ (1 / 48) * ((3 : ℕ) : ℝ) ≤ 1 / 16 := by
    push_cast
    linarith [min_le_right κ (1 / 48 : ℝ)]
  have hm : IsModel (N * 3) (min κ (1 / 48) * (3 : ℕ)) (L.refined 3) c₁ P e₁ :=
    IsModel.refined h3 hreg.acute (hle.trans (by norm_num)) (hc₁.symm ▸ h₁)
  obtain ⟨c, hc, hsmall⟩ :=
    exists_extendedSheet_small hN' hreg' L.hasThirdPlanes_refined hm hle hfill
  -- a slab-like sheet
  obtain ⟨Φ, W, hΦ, hΦ0, hΦne, hW, hsub, hslab⟩ := exists_slabLikeSheet hN' hreg' hm hfill hφ
    (fun y hy hs => h₁.connectedComponentIn_inter_middleSlab hN hreg y hy hs) hc
  have hφ₁ := hΦ.isSheet 1 ⟨zero_le_one, le_rfl⟩
  obtain ⟨e', g, hg, U, hU, hedge, heq⟩ := exists_isCarriedSheet hN' hreg' hφ₁ hm
  set V := (fun z => e₁.symm (toSphereThree z)) ⁻¹' U
  have hV : IsOpen V := hU.preimage (e₁.symm.continuous.comp Canon.continuous_toSphereThree)
  have hgV : ∀ z ∈ V, g z = Φ 1 (e₁.symm (toSphereThree z)) := fun z hz => by
    refine hg.eq_sheet _ z ?_
    rw [heq hz, e₁.apply_symm_apply]
  have hslab' : IsSlabLike (N * 3) g (W ∩ V) := fun z hz h1 => by
    obtain ⟨q, hq, a, ha, hev⟩ := hslab z hz.1 (by
      show unitValue (Φ 1 (e₁.symm (toSphereThree z))) = 1
      rwa [← hgV z hz.2])
    refine ⟨q, hq, a, ha, ?_⟩
    filter_upwards [hev, hV.mem_nhds hz.2] with z' hz' hV'
    rw [hgV z' hV', hz']
  obtain ⟨-, g₂, -, -, -, hext, -, -, -, hstraight, ν, hν, hsm⟩ :=
    hsmall P (Φ 1) e' g (W ∩ V) (IsTwin.refl P) hφ₁ hg (heq.mono hedge) (hW.inter hV)
      (fun y hy => ⟨hsub hy, hedge hy.1⟩) hslab' 0 (by norm_num)
  -- on a small rounding the path from the given sheet comes first
  obtain ⟨g₃, hplaced⟩ := exists_placed_of_extended (φ := φ) hN' hreg' hfill hext
    ⟨ν, hν, fun κ' hκ' => by
      obtain ⟨e'', Ψ, hm', hΨ, hΨ0, hΨne, hval⟩ := hsm κ' hκ'
      obtain ⟨Θ, hΘ, hΘ0, hΘ1, hΘv⟩ := exists_joinedPath hΦ hΨ hΨ0.symm
      refine ⟨e'', Θ, hm', hΘ, hΘ0.trans hΦ0, fun hne u hu x hx => ?_, fun x hx y hy => ?_⟩
      · obtain ⟨v, hv, hv' | hv'⟩ := hΘv u hu <;> rw [hv']
        · exact hΦne hne v hv x hx
        · exact hΨne (hΦne hne 1 ⟨zero_le_one, le_rfl⟩) v hv x hx
      · rw [hval x hx y hy, hΘ1]⟩
    hstraight
  exact ⟨3, c₁, _, e', g₃, h3, hc₁.symm ▸ Relation.ReflTransGen.refl, hplaced⟩

end FloerLinks.Lattice

end
