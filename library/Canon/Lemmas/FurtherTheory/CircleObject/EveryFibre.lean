import Canon.Lemmas.Bordism.Higher.SlabCuts

/-!
# The fibres over an interval of a bordism are diffeomorphic

Over an open interval of a bordism that is cut along one direction the height is a proper
submersion, so by Ehresmann's theorem its fibres are diffeomorphic.  Here this is said of embedded
copies: a closed manifold that is embedded as the fibre over one height of the first interval is
embedded as the fibre over every other one.

## Main results

* `FurtherTheory.CircleObject.exists_embedding_fibre`: the embedding as the fibre over another
  height.
-/

open CategoryTheory Opposite Simplicial Set Function HigherCat HigherBord
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.CircleObject

/-- **Ehresmann's theorem for a bordism cut along one direction.**  A closed manifold that is
embedded as the fibre over the height `s` of the first interval is embedded as the fibre over every
height `t` of that interval. -/
theorem exists_embedding_fibre {k : ℕ} {K : (Fin (1 + 0) → SimplexCategory)ᵒᵖ}
    (q : (((PBordGamma (1 + k) (1 + 0)).obj (1 : ℕ)).obj K) _⦋0⦌)
    {M : Unoriented.BordismB.ClosedManifold k} {s t : ℝ}
    (hs : s ∈ Ioo ((PBordGamma.intervals q (Fin.addNat 0 0)).a 0 (ExtSimplex.vertex 0))
      ((PBordGamma.intervals q (Fin.addNat 0 0)).b 0 (ExtSimplex.vertex 0)))
    (ht : t ∈ Ioo ((PBordGamma.intervals q (Fin.addNat 0 0)).a 0 (ExtSimplex.vertex 0))
      ((PBordGamma.intervals q (Fin.addNat 0 0)).b 0 (ExtSimplex.vertex 0)))
    {r : ℕ} {J : M.carrier → (Fin r → ℝ) × (Fin (1 + 0) → ℝ)}
    (hJ : ContMDiff (𝓡 k) 𝓘(ℝ, (Fin r → ℝ) × (Fin (1 + 0) → ℝ)) ∞ J) (hi : Injective J)
    (hd : ∀ x, Injective (mfderiv (𝓡 k) 𝓘(ℝ, (Fin r → ℝ) × (Fin (1 + 0) → ℝ)) J x))
    (hr : range (fun x => Total.toInf ((J x).1, (J x).2, ExtSimplex.vertex 0)) =
      PBordGamma.total q 0 ∩ {y | y.2.1 (Fin.addNat 0 0) = s}) :
    ∃ (r' : ℕ) (J' : M.carrier → (Fin r' → ℝ) × (Fin (1 + 0) → ℝ)),
      ContMDiff (𝓡 k) 𝓘(ℝ, (Fin r' → ℝ) × (Fin (1 + 0) → ℝ)) ∞ J' ∧ Injective J' ∧
      (∀ x, Injective (mfderiv (𝓡 k) 𝓘(ℝ, (Fin r' → ℝ) × (Fin (1 + 0) → ℝ)) J' x)) ∧
      range (fun x => Total.toInf ((J' x).1, (J' x).2, ExtSimplex.vertex 0)) =
        PBordGamma.total q 0 ∩ {y | y.2.1 (Fin.addNat 0 0) = t} := by
  obtain ⟨r₀, hr₀⟩ := q.2.1
  obtain ⟨σ, hI, hM⟩ := hr₀ 0
  rw [← show σ.I 0 = PBordGamma.intervals q (Fin.addNat 0 0) from congrFun hI 0] at hs ht
  rw [show PBordGamma.total q 0 = Total.toInf '' σ.M from hM.symm] at hr ⊢
  obtain ⟨Φ, Ψ, f, hΦ, hΨ, hleft, hright, hf, hfs, -, hkeep⟩ := σ.exists_heightFlow 0 hs ht
    (z := max s t + 1) (fun h => absurd h.2 (not_le.2 (lt_add_one _)))
  -- the manifold in the vector space around the family
  let Q : (Fin r₀ → ℝ) × (Fin (1 + 0) → ℝ) → Ambient r₀ (1 + 0) 0 := fun p =>
    (p.1, p.2, (ExtSimplex.vertex 0 : ExtSimplex 0).1)
  let P : Ambient r₀ (1 + 0) 0 →L[ℝ] (Fin r₀ → ℝ) × (Fin (1 + 0) → ℝ) :=
    (ContinuousLinearMap.fst ℝ _ _).prod
      ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))
  have hQs : ContDiff ℝ ∞ Q := by fun_prop
  have hQP : ∀ y ∈ Total.toAmbient '' σ.M, Q (P y) = y := by
    rintro _ ⟨y, -, rfl⟩
    exact Prod.ext rfl (Prod.ext rfl (congrArg Subtype.val (ExtSimplex.eq_vertex_zero y.2.2).symm))
  let ι : M.carrier → Ambient r₀ (1 + 0) 0 := fun w => Q (padProd r r₀ (1 + 0) (J w))
  have hιs : ContMDiff (𝓡 k) 𝓘(ℝ, Ambient r₀ (1 + 0) 0) ∞ ι :=
    hQs.contMDiff.comp ((padProd r r₀ (1 + 0)).contMDiff.comp hJ)
  have hpt : ∀ (w : M.carrier), ∀ y ∈ σ.M,
      Total.toInf ((J w).1, (J w).2, ExtSimplex.vertex 0) = Total.toInf y →
        ι w = y.toAmbient ∧ padProd r₀ r (1 + 0) (P (ι w)) = J w := by
    intro w y hy hyw
    have h : Total.toInf (y.1, y.2.1, (ExtSimplex.vertex 0 : ExtSimplex 0)) =
        Total.toInf ((J w).1, (J w).2, ExtSimplex.vertex 0) := by
      rw [hyw, ← ExtSimplex.eq_vertex_zero y.2.2]
    have h1 : ι w = y.toAmbient := by
      show Q (padProd r r₀ (1 + 0) (J w)) = _
      rw [← eq_padProd_of_toInf_eq (u := J w) (u' := (y.1, y.2.1)) h]
      exact hQP _ ⟨y, hy, rfl⟩
    refine ⟨h1, ?_⟩
    rw [h1]
    exact (eq_padProd_of_toInf_eq (u := (y.1, y.2.1)) (u' := J w) h.symm).symm
  have hmem : ∀ w, ι w ∈ Total.toAmbient '' σ.M ∧ (ι w).2.1 0 = s ∧
      padProd r₀ r (1 + 0) (P (ι w)) = J w := fun w => by
    obtain ⟨⟨y, hy, hyw⟩, hys⟩ := hr.le (mem_range_self w)
    obtain ⟨h1, h2⟩ := hpt w y hy hyw.symm
    exact ⟨h1 ▸ ⟨y, hy, rfl⟩, hys, h2⟩
  -- the manifold moved along the flow
  let J' : M.carrier → (Fin r₀ → ℝ) × (Fin (1 + 0) → ℝ) := fun w => P (Φ (ι w))
  have hJ's : ContMDiff (𝓡 k) 𝓘(ℝ, (Fin r₀ → ℝ) × (Fin (1 + 0) → ℝ)) ∞ J' :=
    P.contMDiff.comp (hΦ.contMDiff.comp hιs)
  have hJ'y : ∀ w, ∀ y ∈ σ.M, Φ (ι w) = y.toAmbient →
      Total.toInf ((J' w).1, (J' w).2, ExtSimplex.vertex 0) = Total.toInf y := fun w y _ hyw => by
    rw [show J' w = (y.1, y.2.1) from congrArg P hyw, ← ExtSimplex.eq_vertex_zero y.2.2]
  let B : (Fin r₀ → ℝ) × (Fin (1 + 0) → ℝ) → (Fin r → ℝ) × (Fin (1 + 0) → ℝ) := fun e =>
    padProd r₀ r (1 + 0) (P (Ψ (Q e)))
  have hB : ContDiff ℝ ∞ B :=
    (padProd r₀ r (1 + 0)).contDiff.comp (P.contDiff.comp (hΨ.comp hQs))
  have hBJ : B ∘ J' = J := funext fun w => by
    show padProd r₀ r (1 + 0) (P (Ψ (Q (P (Φ (ι w)))))) = J w
    rw [hQP _ (hkeep _ (hmem w).1).1, hleft, (hmem w).2.2]
  refine ⟨r₀, J', hJ's, fun a b hab => hi ?_, fun w a b hab => hd w ?_, ?_⟩
  · rw [← hBJ]
    exact congrArg B hab
  · rw [← hBJ, mfderiv_comp w (hB.differentiable (by simp) _).mdifferentiableAt
      (hJ's.mdifferentiableAt (by simp))]
    exact congrArg (mfderiv 𝓘(ℝ, (Fin r₀ → ℝ) × (Fin (1 + 0) → ℝ))
      𝓘(ℝ, (Fin r → ℝ) × (Fin (1 + 0) → ℝ)) B (J' w)) hab
  · ext z
    constructor
    · rintro ⟨w, rfl⟩
      obtain ⟨⟨y, hy, hyw⟩, hh, -⟩ := hkeep _ (hmem w).1
      refine ⟨⟨y, hy, (hJ'y w y hy hyw.symm).symm⟩, ?_⟩
      show (Φ (ι w)).2.1 0 = t
      rw [hh, (hmem w).2.1, hfs]
    · rintro ⟨⟨y, hy, rfl⟩, hyt⟩
      obtain ⟨-, -, z, hz, hzy⟩ := hkeep _ ⟨y, hy, rfl⟩
      have hh := (hkeep _ ⟨z, hz, rfl⟩).2.1
      rw [hzy, hright] at hh
      obtain ⟨w, hw⟩ := hr.ge (show Total.toInf z ∈ _ from ⟨⟨z, hz, rfl⟩,
        show z.toAmbient.2.1 0 = s by rw [hzy]; exact hf.injective (hh.symm.trans (hyt.trans hfs.symm))⟩)
      exact ⟨w, hJ'y w y hy (by rw [(hpt w z hz hw).1, hzy, hright])⟩

end FurtherTheory.CircleObject
