import Canon.Lemmas.FurtherTheory.PointDefects.StratumStars

/-!
# Balls without two smaller balls

* `FurtherTheory.exists_fill_eq_id`: the cylinder on the boundary of a ball around a point of a
  stratum is filled with such a ball.
* `FurtherTheory.exists_isTwicePunctured`: so the ball contains two smaller ones.
-/

open Finset CategoryTheory MonoidalCategory DefectTQFT DefectTQFT.StratifiedComplex
open FurtherTheory.PointDefects

universe u

namespace FurtherTheory

variable {n : ℕ} {D : DefectTQFT.DefectData.{u} (n + 1)} {S : DefectObj D}
  {B : DefectBordism (DefectObj.empty D) S} {x : Σ i, D.Label i}

/-- The sphere around a point of a stratum of positive dimension meets that stratum: it has a
triangulation with a vertex there. -/
theorem exists_iso_of_isStratumBall (hx : 1 ≤ (x.1 : ℕ)) (hB : IsStratumBall B x) :
    ∃ (L : DefectObj D) (v : ℕ), L.complex.label {v} = some x ∧
      Equivalent S.complex L.complex := by
  obtain ⟨o, R, ⟨e⟩⟩ := exists_joinSphere_of_isStratumBall hB
  obtain ⟨k, hk⟩ : ∃ k, (x.1 : ℕ) + 1 = 1 + (k + 1) := ⟨x.1 - 1, by omega⟩
  exact ⟨⟨_, isModelled_of_iso e.symm⟩, 2 * (k + 1), label_joinSphere_last (o := o) hk, ⟨e⟩⟩

/-- **The cylinder on the boundary of a ball** around a point of a stratum of positive dimension is
filled with such a ball. -/
theorem exists_fill_eq_id (hx : 1 ≤ (x.1 : ℕ)) (hB : IsStratumBall B x) :
    ∃ W : S ⊗ S ⟶ S, fill B.toHom W = 𝟙 S := by
  obtain ⟨L, v, hv, ⟨e⟩⟩ := exists_iso_of_isStratumBall hx hB
  obtain ⟨V, hV⟩ := exists_eq_fill_of_isStratumBall (.cylinder L) (v := 3 * v + 1) hx
    (by
      change Prebordism.prismLabel L.complex {3 * v + 1} = some x
      rw [Prebordism.prismLabel, if_pos (by simp), image_singleton,
        show (3 * v + 1) / 3 = v by omega, hv])
    (fun ⟨w, _, hw⟩ => by
      have : 3 * w = 3 * v + 1 := hw
      omega)
    (fun ⟨w, _, hw⟩ => by
      have : 3 * w + 2 = 3 * v + 1 := hw
      omega) hB
  refine ⟨isoHom e ▷ S ≫ V ≫ isoHom e.symm, ?_⟩
  rw [← comp_fill_comp, ← hV]
  exact (congrArg (isoHom e ≫ ·) (Category.id_comp _)).trans (isoOfIso e).hom_inv_id

/-- **A ball around a point of a stratum** of positive dimension contains two smaller balls of the
same kind. -/
theorem exists_isTwicePunctured (hx : 1 ≤ (x.1 : ℕ)) (hB : IsStratumBall B x) :
    ∃ W, IsTwicePunctured B.toHom W := by
  obtain ⟨W, hW⟩ := exists_fill_eq_id hx hB
  exact ⟨W, by rw [IsTwicePunctured, hW, Category.comp_id]⟩

end FurtherTheory
