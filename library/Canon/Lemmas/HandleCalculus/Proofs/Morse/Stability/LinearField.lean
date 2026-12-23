/-
Fields linear near finitely many critical points.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Stability.AdaptedChart
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Pseudo-gradients linear near finitely many critical points

On a manifold with partitions of unity, compact or not, a function with finitely many critical
points, each with a normal chart, has a field which increases it, is linear near the critical
points, and is a given one on a given set, as soon as such fields exist locally.

## Main results

* `HandleCalculus.exists_linearField_of_finite`: the field;
* `HandleCalculus.exists_isLinearChart_of_finite`: a pseudo-gradient made linear.
-/

noncomputable section

open Set Filter Function Metric Canon
open scoped Manifold ContDiff Topology

namespace HandleCalculus

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [SigmaCompactSpace M] {f : M → ℝ}

/-- A field that increases `f` where local ones exist: linear on given closed sets in normal
charts and equal to a given field on a given set. -/
theorem exists_linearField_of_finite (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f)
    {ι : Type*} [Finite ι] {c : ι → M} {i : ι → ℕ}
    {e : ι → OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}
    (he : ∀ q, IsNormalChart f (c q) (i q) (e q)) (hcrit : ∀ q, IsCriticalPoint (𝓡 n) f (c q))
    (hcov : ∀ p, IsCriticalPoint (𝓡 n) f p → ∃ q, c q = p)
    (hdis : ∀ q q', q ≠ q' → Disjoint (e q).source (e q').source)
    {K : ι → Set M} (hKc : ∀ q, IsClosed (K q)) (hK : ∀ q, K q ⊆ (e q).source)
    (hcK : ∀ q, c q ∈ K q) {L : Set M} (hL : ∀ q, Disjoint (e q).source L)
    (X₀ : M → EuclideanSpace ℝ (Fin n))
    (hloc : ∀ x₀, ¬IsCriticalPoint (𝓡 n) f x₀ → ∃ W ∈ 𝓝 x₀, ∃ V : (x : M) → TangentSpace (𝓡 n) x,
      ContMDiffOn (𝓡 n) (𝓡 n).tangent ∞ (fun x => (⟨x, V x⟩ : TangentBundle (𝓡 n) M)) W ∧
      ∀ y ∈ W, (¬IsCriticalPoint (𝓡 n) f y → 0 < differential (𝓡 n) 𝓘(ℝ, ℝ) f y (V y)) ∧
        (y ∈ L → V y = X₀ y)) :
    ∃ Z, IsPseudoGradient f Z ∧ EqOn Z X₀ L ∧
      ∀ q, ∀ x ∈ K q, differential (𝓡 n) (𝓡 n) (e q) x (Z x) = linField (i q) (e q x) := by
  let t : (x : M) → Set (TangentSpace (𝓡 n) x) := fun x =>
    {v | (¬ IsCriticalPoint (𝓡 n) f x → 0 < differential (𝓡 n) 𝓘(ℝ, ℝ) f x v) ∧
      (x ∈ L → v = X₀ x) ∧
      ∀ q, x ∈ K q → differential (𝓡 n) (𝓡 n) (e q) x v = linField (i q) (e q x)}
  have key : ∀ {F : Type} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
      (L : EuclideanSpace ℝ (Fin n) →L[ℝ] F) (a b : ℝ) (u v : EuclideanSpace ℝ (Fin n)),
      L (a • u + b • v) = a • L u + b • L v := fun L a b u v => by simp
  have ht : ∀ x, Convex ℝ (t x) := fun x u hu v hv a b ha hb hab =>
    ⟨fun hx => lt_of_lt_of_eq (convex_Ioi (0 : ℝ) (hu.1 hx) (hv.1 hx) ha hb hab)
        (key _ a b u v).symm,
      fun hx => (congrArg₂ (fun p q : EuclideanSpace ℝ (Fin n) => a • p + b • q) (hu.2.1 hx)
          (hv.2.1 hx)).trans (Convex.combo_self hab _),
      fun q hq => (key _ a b u v).trans (by
        rw [hu.2.2 q hq, hv.2.2 q hq, ← add_smul, hab, one_smul])⟩
  obtain ⟨s, hs⟩ := exists_contMDiffSection_forall_mem_convex_of_local (𝓡 n) (n := ⊤)
    (TangentSpace (𝓡 n) : M → Type _) t ht fun x₀ => by
    by_cases h₀ : ∃ q, x₀ ∈ K q
    · obtain ⟨q, hq⟩ := h₀
      obtain ⟨V, hV, hVd⟩ := exists_chartField (he q).mem_atlas (contDiff_linField (i q))
      refine ⟨(e q).source, (e q).open_source.mem_nhds (hK q hq), V, hV, fun y hy =>
        ⟨fun hyc => ?_, fun hyL => absurd hyL ((hL q).notMem_of_mem_left hy), fun q' hq' => ?_⟩⟩
      · rw [(hVd y hy).2 f (hf.mdifferentiableAt (by simp))]
        exact (he q).fderiv_pos y hy fun h => hyc (h ▸ hcrit q)
      · obtain rfl : q' = q := by_contra fun hne =>
          (hdis q' q hne).notMem_of_mem_left (hK q' hq') hy
        exact (hVd y hy).1
    · push Not at h₀
      obtain ⟨W, hW, V, hV, hVp⟩ := hloc x₀ fun h => by
        obtain ⟨q, rfl⟩ := hcov x₀ h
        exact h₀ q (hcK q)
      have hKn : ∀ᶠ x in 𝓝 x₀, ∀ q, x ∉ K q :=
        eventually_all.2 fun q => (hKc q).isOpen_compl.mem_nhds (h₀ q)
      exact ⟨_, Filter.inter_mem hW hKn, V, hV.mono inter_subset_left,
        fun y hy => ⟨(hVp y hy.1).1, (hVp y hy.1).2, fun q hq => absurd hq (hy.2 q)⟩⟩
  refine ⟨fun x => s x, ⟨s.contMDiff, fun p hp => ?_, fun x => (hs x).1⟩, fun x => (hs x).2.1,
    fun q x => (hs x).2.2 q⟩
  obtain ⟨q, rfl⟩ := hcov p hp
  have h := (hs (c q)).2.2 q (hcK q)
  rw [(he q).map_center, show linField (i q) (0 : EuclideanSpace ℝ (Fin n)) = 0 by
    ext; simp [linField]] at h
  have h' := MorseDynamics.mfderiv_symm_differential (he q).mem_atlas (he q).mem_source (s (c q))
  rw [h, map_zero] at h'
  exact h'.symm

/-- A pseudo-gradient with finitely many zeros can be made linear near the critical points without
changing it on a given set away from the domains of the charts. -/
theorem exists_isLinearChart_of_finite {X : M → EuclideanSpace ℝ (Fin n)}
    (h : IsPseudoGradient f X) (hf : IsMorseFunction (𝓡 n) f)
    (hfin : {p | IsCriticalPoint (𝓡 n) f p}.Finite)
    {i : {p // IsCriticalPoint (𝓡 n) f p} → ℕ}
    {e : {p // IsCriticalPoint (𝓡 n) f p} → OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}
    (he : ∀ q, IsNormalChart f q.1 (i q) (e q))
    (hdis : ∀ q q', q ≠ q' → Disjoint (e q).source (e q').source)
    {K : {p // IsCriticalPoint (𝓡 n) f p} → Set M} (hKc : ∀ q, IsClosed (K q))
    (hK : ∀ q, K q ⊆ (e q).source) (hqK : ∀ q, q.1 ∈ interior (K q))
    {L : Set M} (hL : ∀ q, Disjoint (e q).source L) :
    ∃ Z, IsPseudoGradient f Z ∧ EqOn Z X L ∧
      ∀ q, IsLinearChart Z q.1 (i q) ((e q).restr (interior (K q))) := by
  have : Finite {p // IsCriticalPoint (𝓡 n) f p} := hfin.to_subtype
  obtain ⟨Z, hZ, hZL, hZK⟩ := exists_linearField_of_finite hf.1 he (fun q => q.2)
    (fun p hp => ⟨⟨p, hp⟩, rfl⟩)
    hdis hKc hK (fun q => interior_subset (hqK q)) hL X fun x₀ _ =>
      ⟨univ, univ_mem, X, h.contMDiff_field.contMDiffOn, fun y _ => ⟨h.pos y, fun _ => rfl⟩⟩
  refine ⟨Z, hZ, hZL, fun q => ⟨restr_mem_maximalAtlas _ (he q).mem_atlas isOpen_interior, ?_,
    (he q).map_center, fun x hx l => ?_⟩⟩
  · rw [(e q).restr_source' _ isOpen_interior]
    exact ⟨(he q).mem_source, hqK q⟩
  · rw [(e q).restr_source' _ isOpen_interior] at hx
    exact congrArg (fun z : EuclideanSpace ℝ (Fin n) => z l) (hZK q x (interior_subset hx.2))

end HandleCalculus

end
