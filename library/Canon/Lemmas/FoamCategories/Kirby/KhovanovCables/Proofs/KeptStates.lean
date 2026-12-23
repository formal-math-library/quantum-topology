/-
Chain maps of labelled states that keep all crossings and points.
-/
import Canon.Bridge.Proofs.KhRTwo.CircleChains
import Canon.Bridge.Proofs.KhRTwo.Degrees
import Canon.Bridge.Proofs.LevineZemke.NeckCutting
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.IntegralParts

/-!
# Chain maps that keep everything

A chain map of the labelled states of a planar code that keeps the choices at all crossings, the
dots on all arcs and the degree is a scalar.

## Main results

* `Canon.LinkHomology.exists_eq_smul_id`: the scalar.
-/

noncomputable section

namespace Canon.LinkHomology

variable {D : LinkDiagram} {R : Type*} [CommRing R]

open scoped Classical in
/-- **One scalar.**  A chain map of the labelled states of a planar code is a scalar if it keeps
dots and joins only states with the same choices at the crossings and the same degree. -/
theorem exists_eq_smul_id [IsDomain R] [CharZero R] (hD : D.IsPlanar)
    {E : Chains R D →ₗ[R] Chains R D} (hE : ∀ g g', E (Pi.single g 1) g' ≠ 0 →
      (∀ x, x ∈ g.state ↔ x ∈ g'.state) ∧ g'.quantumDegree = g.quantumDegree)
    (hdot : ∀ p, pointDot R D p ∘ₗ E = E ∘ₗ pointDot R D p)
    (hd : khovanovDifferential R D ∘ₗ E = E ∘ₗ khovanovDifferential R D) :
    ∃ c : R, E = c • LinearMap.id := by
  classical
  let n : Finset (Fin D.numCrossings) → R := fun B => E (onesChain R D B) ⟨B, fun _ => .one⟩
  have happ : E = LinearMap.pi fun g => n g.state • LinearMap.proj g := by
    refine linearMap_ext_pointDot (fun p => pointDot R D p) (fun p => (hdot p).symm)
      (fun p => LinearMap.ext fun v => funext fun ⟨B, y⟩ => ?_) fun B => funext fun ⟨B', y⟩ => ?_
    · simp only [LinearMap.comp_apply, LinearMap.pi_apply, LinearMap.smul_apply,
        LinearMap.proj_apply, pointDot_apply]
      split_ifs <;> simp
    · by_cases h : (⟨B', y⟩ : KhovanovGenerator D.toUnorientedDiagram) = ⟨B, fun _ => .one⟩
      · rw [h]
        simp [n, onesChain]
      · have h0 : onesChain R D B ⟨B', y⟩ = 0 := Pi.single_eq_of_ne h _
        rw [LinearMap.pi_apply, LinearMap.smul_apply, LinearMap.proj_apply, h0, smul_zero]
        by_contra hne
        obtain ⟨h₁, h₂⟩ := hE _ _ hne
        obtain rfl : B = B' := Finset.ext h₁
        exact h (by rw [KhRTwo.eq_one_of_bracketDegree_eq (y := y) (by
          simpa [KhovanovGenerator.quantumDegree] using h₂)])
  have hins : ∀ a B, a ∉ B → n (insert a B) = n B := fun a B ha => by
    obtain ⟨y, hy⟩ := KhRTwo.exists_khovanovDifferential_onesChain_ne_zero hD ha
    have hy' : khovanovDifferential R D (onesChain R D B) ⟨insert a B, y⟩ ≠ 0 := by
      have e := khovanovDifferential_castStates (k := R) (onesChain ℤ D B)
      rw [onesChain, castStates_single] at e
      rw [onesChain]
      convert Int.cast_ne_zero (α := R).2 hy
      exact congrFun e _
    have h := congrFun (LinearMap.congr_fun hd (onesChain R D B)) ⟨insert a B, y⟩
    have h' : E (onesChain R D B) = n B • onesChain R D B := by
      rw [happ]
      funext g
      by_cases hg : g = ⟨B, fun _ => .one⟩
      · subst hg
        simp
      · have h0 : onesChain R D B g = 0 := Pi.single_eq_of_ne hg _
        simp [h0]
    rw [LinearMap.comp_apply, LinearMap.comp_apply, h', map_smul, happ] at h
    exact (mul_right_cancel₀ hy' h).symm
  have hn : ∀ B, n B = n ∅ := fun B => by
    induction B using Finset.induction_on with
    | empty => rfl
    | insert a B ha ih => rw [hins a B ha, ih]
  refine ⟨n ∅, LinearMap.ext fun v => funext fun g => ?_⟩
  rw [happ]
  show n g.state * v g = n ∅ * v g
  rw [hn]

end Canon.LinkHomology

end
