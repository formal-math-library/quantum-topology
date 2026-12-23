/-
Charts of complexes on finite sets of points.
-/
import Canon.Lemmas.FurtherTheory.ChartedSphere.Uniqueness

/-!
# Charts on finite sets

A chart of a complex of points only matches the points with their marks and their normal vectors.
So the points of the picture may be moved as long as these are kept.

## Main results

* `DefectTQFT.StratifiedComplex.PictureIso.nonempty_of_equiv`
-/

noncomputable section

universe u

namespace DefectTQFT.StratifiedComplex.PictureIso

variable {L : Fin 4 → Type u} {S : StratifiedComplex L 3} {P Q : Set (Fin 3 → ℝ)}
  {μ μ' : (Fin 3 → ℝ) → Mark L} {ν ν' : (Fin 3 → ℝ) → List (Fin 3 → ℝ)}

/-- A chart on finitely many points gives one on any points with the same marks and normals. -/
theorem nonempty_of_equiv [Finite P] (φ : S.PictureIso P μ ν) (h : P ≃ Q)
    (hμ : ∀ q, μ' (h q).1 = μ q.1) (hν : ∀ q, ν' (h q).1 = ν q.1) :
    Nonempty (S.PictureIso Q μ' ν') := by
  have : Finite Q := .of_equiv _ h
  have : Finite S.Space := .of_equiv _ φ.toHomeomorph.symm.toEquiv
  have := Fintype.ofFinite Q
  have := Fintype.ofFinite S.Space
  classical
  refine ⟨.ofBarycentres
    (φ.toHomeomorph.trans
      { h with
        continuous_toFun := continuous_of_discreteTopology
        continuous_invFun := continuous_of_discreteTopology })
    (fun _ => ⟨Set.univ, Filter.univ_mem,
      Finset.univ.image fun r : Q => AffineMap.const ℝ (ℕ → ℝ) r.1, fun _ _ => ⟨_,
        Finset.mem_image_of_mem _ (Finset.mem_univ _), rfl⟩⟩)
    (fun x => (φ.labelAt_eq x).trans (by rw [← hμ]; rfl))
    fun s k hs p htop hp _ _ x hx => ?_⟩
  obtain ⟨y, hy, hyc⟩ := id htop
  obtain rfl : k = 0 := by
    have h2 := S.card_le hy
    have h3 := y.1.is_le
    omega
  obtain rfl : x = p 0 := Subtype.ext (by simpa using hx)
  have hs' : S.support (p 0).1 = s := Finset.eq_of_subset_of_card_le (hp 0)
    (hs.trans_le (Finset.card_pos.2 (nonempty_of_mem_faces (p 0).2.2.2.1)))
  have hl := φ.labelAt_eq (p 0)
  rw [labelAt, hs', hy, Option.some_inj] at hl
  have h1 := FurtherTheory.ChartedSphere.orient_support φ (p 0) (by rw [← hl]; omega)
  have hd : frameDet s hs (fun a => (p a).1) = 1 := by
    obtain ⟨v, rfl⟩ := Finset.card_eq_one.1 hs
    have h := sum_eq_one S (p 0) (hs' ▸ Finset.filter_subset _ _) (hp 0)
    rw [Finset.sum_singleton] at h
    rwa [frameDet, Matrix.det_fin_one, Matrix.of_apply,
      Finset.mem_singleton.1 (({v} : Finset ℕ).orderEmbOfFin_mem hs 0)]
  rw [hs', ← hμ, ← hν] at h1
  simpa [hd] using h1

end DefectTQFT.StratifiedComplex.PictureIso

end
