/-
A field increasing a function on a compact set, linear at its non-degenerate critical points.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Stability.AdaptedChart
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Splitting.PseudoGradient

/-!
# Linearised fields on a compact set

A smooth function whose critical points in a compact set are non-degenerate is increased there by
a smooth field which is linear at these points and which is a given field on a closed set, if that
field increases the function on the part of this closed set in the compact set.

## Main results

* `HandleCalculus.exists_field_of_nondegenerate`.
-/

noncomputable section

open Set Filter Canon
open scoped Manifold ContDiff Topology

namespace HandleCalculus

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] {F : M → ℝ}
  {V₀ : M → EuclideanSpace ℝ (Fin n)} {R L : Set M}

/-- The field. -/
theorem exists_field_of_nondegenerate (hF : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ F) (hR : IsCompact R)
    (hL : IsClosed L)
    (hnd : ∀ p ∈ R, IsCriticalPoint (𝓡 n) F p → IsNondegenerateCriticalPoint (𝓡 n) F p)
    (hV₀ : ContMDiff (𝓡 n) (𝓡 n).tangent ∞ fun x => (⟨x, V₀ x⟩ : TangentBundle (𝓡 n) M))
    (hRL : ∀ x ∈ R, x ∈ L → 0 < differential (𝓡 n) 𝓘(ℝ, ℝ) F x (V₀ x)) :
    ∃ Z : M → EuclideanSpace ℝ (Fin n),
      ContMDiff (𝓡 n) (𝓡 n).tangent ∞ (fun x => (⟨x, Z x⟩ : TangentBundle (𝓡 n) M)) ∧
      EqOn Z V₀ L ∧
      (∀ x ∈ R, ¬IsCriticalPoint (𝓡 n) F x → 0 < differential (𝓡 n) 𝓘(ℝ, ℝ) F x (Z x)) ∧
      ∀ p ∈ R, IsCriticalPoint (𝓡 n) F p → Z p = 0 ∧
        ∃ (i : ℕ) (e : OpenPartialHomeomorph M (Coords n)), IsAdaptedChart F p i e ∧
        IsLinearZero Z p i ∧
        ∀ᶠ x in 𝓝[≠] p, 0 < differential (𝓡 n) 𝓘(ℝ, ℝ) F x (Z x) := by
  classical
  set Q : Set M := {p | p ∈ R ∧ IsCriticalPoint (𝓡 n) F p}
  have hQL : ∀ p ∈ Q, p ∉ L := fun p hp hpL => (hRL p hp.1 hpL).ne' <| by
    show mfderiv (𝓡 n) 𝓘(ℝ, ℝ) F p (V₀ p) = 0
    rw [hp.2.2]
    rfl
  have hQf : Q.Finite := by
    obtain ⟨T, hT⟩ := hR.elim_finite_subcover
      (fun x : M => interior {y | y = x ∨ ¬(y ∈ R ∧ IsCriticalPoint (𝓡 n) F y)})
      (fun x => isOpen_interior) fun x hx => mem_iUnion.2 ⟨x, mem_interior_iff_mem_nhds.2 <| by
        by_cases hc : IsCriticalPoint (𝓡 n) F x
        · filter_upwards [eventually_nhdsWithin_iff.1
            ((hnd x hx hc).eventually_not_isCriticalPoint hF)] with y hy
          exact (eq_or_ne y x).imp id fun hne h => hy hne h.2
        · obtain ⟨W, hW, V, -, hV⟩ := exists_local_field_pos hF hc
          filter_upwards [hW] with y hy
          refine Or.inr fun h => (hV y hy).ne' ?_
          show mfderiv (𝓡 n) 𝓘(ℝ, ℝ) F y (V y) = 0
          rw [h.2.2]
          rfl⟩
    refine T.finite_toSet.subset fun p hp => ?_
    obtain ⟨x, hx⟩ := mem_iUnion.1 (hT hp.1)
    obtain ⟨hxT, hpx⟩ := mem_iUnion.1 hx
    have h' : p = x ∨ ¬(p ∈ R ∧ IsCriticalPoint (𝓡 n) F p) :=
      interior_subset (s := {y | y = x ∨ ¬(y ∈ R ∧ IsCriticalPoint (𝓡 n) F y)}) hpx
    rcases h' with rfl | h
    exacts [hxT, absurd hp h]
  have : Finite Q := hQf.to_subtype
  obtain ⟨U, hU, hdisU⟩ := hQf.t2_separation
  choose i e he using fun q : Q =>
    exists_isAdaptedChart_of_nondegenerate hF (hnd _ q.2.1 q.2.2) q.2.2
  set O : Q → Set M := fun q => U q.1 ∩ Lᶜ ∩ (e q).source
  have hO : ∀ q : Q, IsOpen (O q) ∧ (q : M) ∈ O q := fun q =>
    ⟨((hU q.1).2.inter hL.isOpen_compl).inter (e q).open_source,
      ⟨(hU q.1).1, hQL _ q.2⟩, (he q).mem_source⟩
  choose K hK₁ hK₂ hK₃ using fun q : Q =>
    exists_mem_nhds_isClosed_subset ((hO q).1.mem_nhds (hO q).2)
  have hdis : ∀ q q' : Q, ∀ x, x ∈ O q → x ∈ O q' → q = q' := fun q q' x hx hx' =>
    by_contra fun hne => (hdisU q.2 q'.2 fun h => hne (Subtype.ext h)).notMem_of_mem_left
      hx.1.1 hx'.1.1
  let t : (x : M) → Set (TangentSpace (𝓡 n) x) := fun x =>
    {v | (x ∈ R → ¬IsCriticalPoint (𝓡 n) F x → 0 < differential (𝓡 n) 𝓘(ℝ, ℝ) F x v) ∧
      (x ∈ L → v = V₀ x) ∧
      ∀ q, x ∈ K q → differential (𝓡 n) (𝓡 n) (e q) x v = linField (i q) (e q x)}
  have key : ∀ {G : Type} [AddCommGroup G] [Module ℝ G] [TopologicalSpace G]
      (L : EuclideanSpace ℝ (Fin n) →L[ℝ] G) (a b : ℝ) (u v : EuclideanSpace ℝ (Fin n)),
      L (a • u + b • v) = a • L u + b • L v := fun L a b u v => by simp
  have ht : ∀ x, Convex ℝ (t x) := fun x u hu v hv a b ha hb hab =>
    ⟨fun hx hc => lt_of_lt_of_eq (convex_Ioi (0 : ℝ) (hu.1 hx hc) (hv.1 hx hc) ha hb hab)
        (key _ a b u v).symm,
      fun hx => (congrArg₂ (fun p q : EuclideanSpace ℝ (Fin n) => a • p + b • q) (hu.2.1 hx)
          (hv.2.1 hx)).trans (Convex.combo_self hab _),
      fun q hq => (key _ a b u v).trans (by
        rw [hu.2.2 q hq, hv.2.2 q hq, ← add_smul, hab, one_smul])⟩
  obtain ⟨s, hs⟩ := exists_contMDiffSection_forall_mem_convex_of_local (𝓡 n) (n := ⊤)
    (TangentSpace (𝓡 n) : M → Type _) t ht fun x₀ => by
    by_cases h₀ : ∃ q, x₀ ∈ K q
    · obtain ⟨q, hq⟩ := h₀
      obtain ⟨W, hW, hWd⟩ := exists_chartField (he q).mem_atlas (contDiff_linField (i q))
      refine ⟨O q, (hO q).1.mem_nhds (hK₃ q hq), W, hW.mono inter_subset_right, fun y hy =>
        ⟨fun _ hyc => ?_, fun hyL => absurd hyL hy.1.2, fun q' hq' => ?_⟩⟩
      · rw [(hWd y hy.2).2 F (hF.mdifferentiableAt (by simp))]
        exact (he q).fderiv_pos y hy.2 fun h => hyc (h ▸ q.2.2)
      · obtain rfl := hdis q' q y (hK₃ q' hq') hy
        exact (hWd y hy.2).1
    push Not at h₀
    have hKn : ∀ᶠ x in 𝓝 x₀, ∀ q, x ∉ K q :=
      eventually_all.2 fun q => (hK₂ q).isOpen_compl.mem_nhds (h₀ q)
    by_cases hxR : x₀ ∈ R
    · by_cases hxL : x₀ ∈ L
      · have hpos : ∀ᶠ x in 𝓝 x₀, 0 < differential (𝓡 n) 𝓘(ℝ, ℝ) F x (V₀ x) :=
          continuousAt_const.eventually_lt (continuous_differential_apply hV₀ hF).continuousAt
            (hRL x₀ hxR hxL)
        exact ⟨_, inter_mem hpos hKn, V₀, hV₀.contMDiffOn, fun y hy =>
          ⟨fun _ _ => hy.1, fun _ => rfl, fun q hq => absurd hq (hy.2 q)⟩⟩
      · obtain ⟨W, hW, V, hV, hVp⟩ := exists_local_field_pos hF (x₀ := x₀) fun hc =>
          h₀ ⟨x₀, hxR, hc⟩ (mem_of_mem_nhds (hK₁ ⟨x₀, hxR, hc⟩))
        exact ⟨_, inter_mem (inter_mem hW hKn) (hL.isOpen_compl.mem_nhds hxL), V,
          hV.mono fun y hy => hy.1.1, fun y hy =>
          ⟨fun _ _ => hVp y hy.1.1, fun h => absurd h hy.2, fun q hq => absurd hq (hy.1.2 q)⟩⟩
    · exact ⟨_, inter_mem hKn (hR.isClosed.isOpen_compl.mem_nhds hxR), V₀, hV₀.contMDiffOn,
        fun y hy => ⟨fun h => absurd h hy.2, fun _ => rfl, fun q hq => absurd hq (hy.1 q)⟩⟩
  refine ⟨fun x => s x, s.contMDiff, fun x => (hs x).2.1, fun x => (hs x).1, fun p hpR hpc => ?_⟩
  set q : Q := ⟨p, hpR, hpc⟩
  have hqK : p ∈ K q := mem_of_mem_nhds (hK₁ q)
  refine ⟨?_, i q, e q, he q, ⟨(he q).le, (e q).restr (interior (K q)),
    restr_mem_maximalAtlas _ (he q).mem_atlas isOpen_interior, ?_, (he q).map_center,
    fun x hx l => ?_⟩, ?_⟩
  · have h := (hs p).2.2 q hqK
    rw [(he q).map_center, show linField (i q) (0 : EuclideanSpace ℝ (Fin n)) = 0 by
      ext; simp [linField]] at h
    have h' := MorseDynamics.mfderiv_symm_differential (he q).mem_atlas (he q).mem_source (s p)
    rw [h, map_zero] at h'
    exact h'.symm
  · rw [(e q).restr_source' _ isOpen_interior]
    exact ⟨(he q).mem_source, mem_interior_iff_mem_nhds.2 (hK₁ q)⟩
  · rw [(e q).restr_source' _ isOpen_interior] at hx
    exact congrArg (fun z : EuclideanSpace ℝ (Fin n) => z l)
      ((hs x).2.2 q (interior_subset hx.2))
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (hK₁ q), self_mem_nhdsWithin] with x hx hxne
    obtain ⟨W, -, hWd⟩ := exists_chartField (he q).mem_atlas (contDiff_linField (i q))
    have hxs : x ∈ (e q).source := (hK₃ q hx).2
    have hsx : (s x : EuclideanSpace ℝ (Fin n)) = W x := by
      have a := MorseDynamics.mfderiv_symm_differential (he q).mem_atlas hxs (s x)
      have b := MorseDynamics.mfderiv_symm_differential (he q).mem_atlas hxs (W x)
      rw [(hs x).2.2 q hx] at a
      rw [(hWd x hxs).1] at b
      exact a.symm.trans b
    show 0 < differential (𝓡 n) 𝓘(ℝ, ℝ) F x (s x)
    rw [hsx, (hWd x hxs).2 F (hF.mdifferentiableAt (by simp))]
    exact (he q).fderiv_pos x hxs hxne

end HandleCalculus

end
