/-
Guards order the domains of discs and bound those of triangles.
-/
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Proofs.SelfClassParity
import Canon.Lemmas.FurtherProofs.FloerNaturality.OneDiagram.Proofs.CornerFamilies
import Canon.Lemmas.FurtherProofs.FloerNaturality.TopMaps.Proofs.SideSetting

/-!
# Domains with guards

Guards against periodic domains, with nothing prescribed at the basepoints, order the domains of
discs by their indices and bound the multiplicities of triangles of index zero.

## Main results

* `FurtherProofs.FloerNaturality.IsSideSetting.hasDomainOrder`: discs of lower and upper circles.
* `FurtherProofs.FloerNaturality.IsProductSetting.hasBoundedTriangles`: triangles.
-/

open Set HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
open FloerTheory (exists_class_disc_sub_target mem_offCurves_of_notMem)

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {N : ℕ} {D : MultiDiagram N} {i j l : Fin N} {m : Fin D.k}

/-- **A guard with nothing prescribed orders the domains of discs.** -/
theorem hasDomainOrder_of_hasDomainGuard {B : AddSubgroup (D.Surface → ℤ)} (m : Fin D.k)
    (hij : i ≠ j) {S : Set (D.Generator i j)} (hS : HasDomainGuard D B ∅ S) :
    HasDomainOrder (D.pair i j hij) S := by
  intro x hx y _ φ φ' f f' μ μ' hμ hμ' hf hf' hle hff q hq
  obtain ⟨ψ, hψ, hg⟩ := exists_class_disc_sub_target (D.isCurveFamily_curve i)
    (D.isCurveFamily_curve j) (D.pair i j hij).crosses x.2 x.2 y.2 hμ' hf' hμ hf
  obtain ⟨n, hn⟩ := FloerTheory.TorsionNonvanishing.even_maslov_self (D := D.pair i j hij) x hψ
  have h0 : ∀ v ∉ ⋃ a, familySet D.curve a, 0 ≤ (f' - f) v := fun v hv => sub_nonneg.2 (hff v
    (mem_offCurves_of_notMem (HasBlockGuard.notMem_range hv i) (HasBlockGuard.notMem_range hv j)))
  have key := hS x hx ψ n _ 0 (zero_mem _) (by rwa [hn, ← two_mul] at hψ) hg
    (fun _ h => absurd h (notMem_empty _)) fun v hv => by
      have := h0 v hv
      simp only [Pi.zero_apply]
      omega
  have hw := key _ (D.w_notMem_familySet m)
  have hw0 := h0 _ (D.w_notMem_familySet m)
  simp only [Pi.zero_apply] at hw
  obtain rfl : n = 0 := by omega
  exact (sub_eq_zero.1 (hS.hasLoopGuard hij x hx ψ _ (by simpa [hn] using hψ) hg
    (fun v hv => absurd hv (notMem_empty v)) h0 q hq)).symm

/-- **Domains of discs of lower and upper circles are ordered** for a flavour with negative
levels. -/
theorem IsSideSetting.hasDomainOrder {f : Flavour} {T T' : Set (Fin N)}
    {S : ∀ a b : Fin N, Set (D.Generator a b)} (H : IsSideSetting D m f T T' S)
    (hf : (-1 : ℤ) ∈ f.levels) (hi : i ∈ T) (hj : j ∈ T') (hij : i ≠ j) :
    HasDomainOrder (D.pair i j hij) (S i j) :=
  hasDomainOrder_of_hasDomainGuard m hij (H.strong hf i hi j hj)

/-- **Triangles of index zero have bounded multiplicities** for a flavour with negative levels. -/
theorem IsProductSetting.hasBoundedTriangles {f₁ f₂ f : Flavour} {S₁ : Set (D.Generator i j)}
    {S₂ : Set (D.Generator j l)} {S₃ : Set (D.Generator i l)} (Δ : MultiAnalyticData D)
    (H : IsProductSetting D m f₁ f₂ f S₁ S₂ S₃) (hf : (-1 : ℤ) ∈ f.levels) :
    HasBoundedTriangles Δ S₁ S₂ S₃ := by
  obtain ⟨hij, hjl, hil⟩ := H.ne
  have := (D.pair i j hij).finite_generator
  have := (D.pair j l hjl).finite_generator
  have := (D.pair i l hil).finite_generator
  choose b hb using fun q : S₁ × S₂ × S₃ =>
    (H.finite hf 0 q.1 q.1.2 q.2.1 q.2.1.2 q.2.2 q.2.2.2).bddAbove
  obtain ⟨B, hB⟩ := (finite_range b).bddAbove
  obtain ⟨M, hM⟩ := exists_bound_of_hasTriangleAntichain Δ H.one m hij hjl hil H.triangles B.toNat
  refine ⟨M, fun x hx y hy v hv ψ hψ h0 => hM x hx y hy v hv ψ hψ ?_ h0⟩
  obtain ⟨n, hn, -⟩ := existsUnique_isTriangleMultiplicity (fun k => D.w_notMem_circle' m i k)
    (fun k => D.w_notMem_circle' m j k) (fun k => D.w_notMem_circle' m l k) ψ
  exact ⟨n, ((hb ⟨⟨x, hx⟩, ⟨y, hy⟩, ⟨v, hv⟩⟩ ⟨ψ, hψ, hn, fun q hq k hk =>
    multiplicity_nonneg_of_marked Δ hij hjl hil h0 hq hk⟩).trans (hB ⟨_, rfl⟩)).trans
      (Int.self_le_toNat B), hn⟩

end FurtherProofs.FloerNaturality
