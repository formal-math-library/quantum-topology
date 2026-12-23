/-
Twisted operators whose values split into two parts.
-/
import Canon.Lemmas.Gauge.TwistedSignature.Transport
import Canon.Lemmas.SpectralFlow.DirectSum

/-!
# Splittings of the values

Constant complementary maps of the values that turn the two ends of a segment of coefficients into
those of two segments make its family of operators their direct sum, so the flows add up.

## Main results

* `Gauge.IsSegmentFlow.eq_add_of_turns`: the flows add up.
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  {W₁ : Type*} [NormedAddCommGroup W₁] [InnerProductSpace ℝ W₁]
  {W₂ : Type*} [NormedAddCommGroup W₂] [InnerProductSpace ℝ W₂]
  {g : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : M => TangentSpace I x)}
  {o : Manifold.Orientation I M}
  {Φ Ψ : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] (W →L[ℝ] W)}
  {Φ₁ Ψ₁ : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] (W₁ →L[ℝ] W₁)}
  {Φ₂ Ψ₂ : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] (W₂ →L[ℝ] W₂)}

/-- **Splitting of the values.** If complementary constant maps turn the ends of a segment into
those of two segments, its flow is the sum of theirs. -/
theorem IsSegmentFlow.eq_add_of_turns (L₁ : W →L[ℝ] W₁) (L₂ : W →L[ℝ] W₂) (P₁ : W₁ →L[ℝ] W)
    (P₂ : W₂ →L[ℝ] W) (h₁₁ : ∀ y, L₁ (P₁ y) = y) (h₁₂ : ∀ z, L₁ (P₂ z) = 0)
    (h₂₁ : ∀ y, L₂ (P₁ y) = 0) (h₂₂ : ∀ z, L₂ (P₂ z) = z)
    (hsum : ∀ w, P₁ (L₁ w) + P₂ (L₂ w) = w)
    (hΦ₁ : Turns (fun _ : M => L₁) Φ Φ₁) (hΨ₁ : Turns (fun _ : M => L₁) Ψ Ψ₁)
    (hΦ₂ : Turns (fun _ : M => L₂) Φ Φ₂) (hΨ₂ : Turns (fun _ : M => L₂) Ψ Ψ₂) {m n₁ n₂ : ℤ}
    (hm : IsSegmentFlow g o Φ Ψ m) (hn₁ : IsSegmentFlow g o Φ₁ Ψ₁ n₁)
    (hn₂ : IsSegmentFlow g o Φ₂ Ψ₂ n₂) : m = n₁ + n₂ := by
  set e : (((x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] W) ×
        ((x : M) → TangentSpace I x [⋀^Fin 3]→L[ℝ] W)) →ₗ[ℝ] _ :=
    ((Gauge.compForm (I := I) (fun _ : M => L₁) 1).prodMap
      (Gauge.compForm (I := I) (fun _ : M => L₁) 3)).prod
      ((Gauge.compForm (I := I) (fun _ : M => L₂) 1).prodMap
        (Gauge.compForm (I := I) (fun _ : M => L₂) 3))
    with he
  have hback : ∀ {k : ℕ} (η : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] W),
      Gauge.compForm (fun _ : M => P₁) k (Gauge.compForm (fun _ : M => L₁) k η) +
        Gauge.compForm (fun _ : M => P₂) k (Gauge.compForm (fun _ : M => L₂) k η) = η := fun η =>
    funext fun x => by ext1 v; exact hsum (η x v)
  have hinj : Function.Injective e := fun p q h => by
    refine Prod.ext ?_ ?_
    · rw [← hback p.1, ← hback q.1]
      exact congrArg₂ (fun a b =>
        Gauge.compForm (fun _ : M => P₁) 1 a + Gauge.compForm (fun _ : M => P₂) 1 b)
        (congrArg (fun z => z.1.1) h) (congrArg (fun z => z.2.1) h)
    · rw [← hback p.2, ← hback q.2]
      exact congrArg₂ (fun a b =>
        Gauge.compForm (fun _ : M => P₁) 3 a + Gauge.compForm (fun _ : M => P₂) 3 b)
        (congrArg (fun z => z.1.2) h) (congrArg (fun z => z.2.2) h)
  have heig : ∀ t μ, SpectralFlow.eigenspace (SpectralFlow.directSum
        (twistedSignature (Φ₁ + t • (Ψ₁ - Φ₁)) g o)
        (twistedSignature (Φ₂ + t • (Ψ₂ - Φ₂)) g o)) μ =
      (SpectralFlow.eigenspace (twistedSignature (Φ + t • (Ψ - Φ)) g o) μ).map e := fun t μ => by
    have t₁ : Turns (fun _ : M => L₁) (Φ + t • (Ψ - Φ)) (Φ₁ + t • (Ψ₁ - Φ₁)) := hΦ₁.segment hΨ₁ t
    have t₂ : Turns (fun _ : M => L₂) (Φ + t • (Ψ - Φ)) (Φ₂ + t • (Ψ₂ - Φ₂)) := hΦ₂.segment hΨ₂ t
    ext ⟨y, z⟩
    rw [SpectralFlow.mem_eigenspace_directSum, Submodule.mem_map]
    constructor
    · rintro ⟨hy, hz⟩
      obtain ⟨hy, ey⟩ := SpectralFlow.mem_eigenspace.mp hy
      obtain ⟨hz, ez⟩ := SpectralFlow.mem_eigenspace.mp hz
      obtain ⟨q, hq⟩ : ∃ q, q = (Gauge.compForm (I := I) (fun _ : M => P₁) 1).prodMap
            (Gauge.compForm (fun _ : M => P₁) 3) y +
          (Gauge.compForm (I := I) (fun _ : M => P₂) 1).prodMap
            (Gauge.compForm (fun _ : M => P₂) 3) z :=
        ⟨_, rfl⟩
      have hqd : q ∈ twistedPairs g o W := hq ▸ add_mem
        (prodMap_compForm_mem_twistedPairs contMDiff_const hy)
        (prodMap_compForm_mem_twistedPairs contMDiff_const hz)
      have hsplit : e q = (y, z) := by
        rw [hq]
        refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;> funext x <;> ext v <;>
          simp [he, Gauge.compForm_apply, h₁₁, h₁₂, h₂₁, h₂₂]
      refine ⟨q, SpectralFlow.mem_eigenspace.mpr ⟨hqd, hinj ?_⟩, hsplit⟩
      rw [map_smul, hsplit]
      refine Prod.ext ?_ ?_
      · refine (twistedSignature_compForm (g := g) (o := o) contMDiff_const t₁
          ⟨q, hqd⟩).symm.trans ?_
        refine Eq.trans (congrArg _ (Subtype.ext ?_)) ey
        exact congrArg Prod.fst hsplit
      · refine (twistedSignature_compForm (g := g) (o := o) contMDiff_const t₂
          ⟨q, hqd⟩).symm.trans ?_
        refine Eq.trans (congrArg _ (Subtype.ext ?_)) ez
        exact congrArg Prod.snd hsplit
    · rintro ⟨q, hq, h⟩
      obtain ⟨hqd, eq⟩ := SpectralFlow.mem_eigenspace.mp hq
      obtain ⟨rfl, rfl⟩ : (e q).1 = y ∧ (e q).2 = z := ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
      exact ⟨SpectralFlow.mem_eigenspace.mpr
        ⟨prodMap_compForm_mem_twistedPairs contMDiff_const hqd,
          (twistedSignature_compForm (g := g) (o := o) contMDiff_const t₁ ⟨q, hqd⟩).trans
            ((congrArg _ eq).trans (map_smul _ μ q))⟩,
        SpectralFlow.mem_eigenspace.mpr
        ⟨prodMap_compForm_mem_twistedPairs contMDiff_const hqd,
          (twistedSignature_compForm (g := g) (o := o) contMDiff_const t₂ ⟨q, hqd⟩).trans
            ((congrArg _ eq).trans (map_smul _ μ q))⟩⟩
  have hd := hn₁.directSum hn₂
  obtain ⟨k, t, a, h0, hk, hgap, rfl⟩ := hm.isPartitionCount
  refine SpectralFlow.IsSpectralFlow.unique (SpectralFlow.IsPartitionCount.isSpectralFlow
    ⟨k, t, a, h0, hk, fun i hi => ⟨(hgap i hi).1, (hgap i hi).2.of_eigenspace_eq_map e hinj
      fun s _ μ _ => heig s μ⟩, ?_⟩) hd
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [SpectralFlow.eigenCount_eq_of_forall_eigenspace e hinj fun μ _ => heig (t (i + 1)) μ,
    SpectralFlow.eigenCount_eq_of_forall_eigenspace e hinj fun μ _ => heig (t i) μ]

end Gauge

end
