/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.FurtherTheorems.NormalTangle.Free

/-!
# The isotopy classes of framed `0`-tangles

Two finite sets of framed points in a cube are isotopic if and only if their points correspond, with
equal orientations of the bases, and on the line in the same order.

## Main results

* `FurtherTheorems.FramedPoints.isIsotopic_iff_exists_equiv`.
-/

namespace FurtherTheorems.FramedPoints

variable {k : ℕ}

/-- An isotopy keeps the orientation of the basis at every point, and on the line the order of the
points. -/
private theorem Isotopy.signs {S T : FramedPoints k} (H : S.Isotopy T) :
    (∀ x, 0 < frameDet (S.framing.frame x) * frameDet (T.framing.frame (H.equiv x))) ∧
      (k = 0 → ∀ x y : S.carrier, x.1 0 < y.1 0 → (H.equiv x).1 0 < (H.equiv y).1 0) := by
  refine ⟨fun x => frameDet_mul_pos (H.framePath x) (H.linearIndependent_framePath x), ?_⟩
  rintro rfl x y h
  have h1 := mul_pos_of_continuous (g := fun t => H.path y t 0 - H.path x t 0) (by fun_prop)
    fun t h0 => h.ne (congrArg (fun z : S.carrier => z.1 0)
      (H.injective_path t (PiLp.ext fun j => by
        rw [Fin.fin_one_eq_zero j]
        exact (sub_eq_zero.1 h0).symm)))
  simp only [Path.source, Path.target] at h1
  exact sub_pos.1 (pos_of_mul_pos_right h1 (sub_nonneg.2 h.le))

/-- Framed points whose signs agree up to their order, on the line also in their order, are
isotopic. -/
private theorem HasSigns.isIsotopic_of_perm {n m : ℕ} {S T : FramedPoints k} {c : Fin n → Bool}
    {d : Fin m → Bool} (hS : S.HasSigns c) (hT : T.HasSigns d) (σ : Fin n ≃ Fin m)
    (hσ : ∀ a, d (σ a) = c a) (hσ' : k = 0 → StrictMono σ) : S.IsIsotopic T := by
  obtain rfl : n = m := by simpa using Fintype.card_congr σ
  obtain ⟨U, hU, hU'⟩ := exists_hasSigns_prod (k := k) c
  obtain ⟨V, hV, hV'⟩ := exists_hasSigns_prod (k := k) d
  refine (hS.isIsotopic hU).trans (.trans (isotopyClass_eq_iff.1 ?_) (hV.isIsotopic hT))
  rw [hU', hV']
  rcases k.eq_zero_or_pos with hk | hk
  · have h : (σ : Fin n → Fin n) = id :=
      ((hσ' hk).range_inj strictMono_id).1 (by simp [σ.surjective.range_eq])
    simp [← hσ, h]
  · let _ : CommMonoid (IsotopyClass k) :=
      { (inferInstance : Monoid (IsotopyClass k)) with mul_comm := IsotopyClass.mul_comm_of_pos hk }
    simp only [List.prod_ofFn]
    exact Fintype.prod_equiv σ _ _ fun a => by rw [hσ]

/-- **The isotopy classes of framed `0`-tangles.**  Two of them are isotopic if and only if their
points correspond, with equal orientations of the bases, and on the line in the same order. -/
theorem isIsotopic_iff_exists_equiv {S T : FramedPoints k} :
    S.IsIsotopic T ↔ ∃ e : S.carrier ≃ T.carrier,
      (∀ x, 0 < frameDet (S.framing.frame x) * frameDet (T.framing.frame (e x))) ∧
        (k = 0 → ∀ x y : S.carrier, x.1 0 < y.1 0 → (e x).1 0 < (e y).1 0) := by
  refine ⟨fun ⟨H⟩ => ⟨H.equiv, H.signs⟩, fun ⟨e, he, he'⟩ => ?_⟩
  obtain ⟨n, c, S', hS, hc⟩ := S.exists_hasSigns
  obtain ⟨m, d, T', hT, hd⟩ := T.exists_hasSigns
  refine hS.trans (.trans ?_ hT.symm)
  obtain ⟨H⟩ := hS.symm
  obtain ⟨H'⟩ := hT
  have ⟨p, f, ⟨e₀, h₀, hf₀⟩, hp, hf⟩ := hc
  have ⟨q, g, ⟨e₁, h₁, hg₁⟩, hq, hg⟩ := hd
  refine hc.isIsotopic_of_perm hd (e₀.trans (H.equiv.trans (e.trans (H'.equiv.trans e₁.symm))))
    (fun a => ?_) ?_
  · have h1 := H.signs.1 (e₀ a)
    have h2 := he (H.equiv (e₀ a))
    have h3 := H'.signs.1 (e (H.equiv (e₀ a)))
    rw [Bool.eq_iff_iff, hf, hg, ← hf₀, ← hg₁]
    simpa using ((pos_iff_pos_of_mul_pos h1).trans ((pos_iff_pos_of_mul_pos h2).trans
      (pos_iff_pos_of_mul_pos h3))).symm
  · rintro rfl a b hab
    rw [← hq.lt_iff_lt, ← h₁, ← h₁]
    simpa using H'.signs.2 rfl _ _ (he' rfl _ _ (H.signs.2 rfl _ _ (by simpa [h₀] using hp hab)))

end FurtherTheorems.FramedPoints
