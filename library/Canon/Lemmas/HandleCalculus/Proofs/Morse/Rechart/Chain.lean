/-
Nodes of one function reduced to pairs of fields linear in common strict charts.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Chain
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Rechart.Isotopy
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Rechart.Shared
import Canon.Lemmas.HandleCalculus.Proofs.Ends.Stability

/-!
# Recharting

A field with a node and an adapted one are pseudo-gradients of one function for which their
linear charts are strict.  An isotopy carries the charts of one to those of the other, and along
it each nearby pair of times shares a field linear in the first charts.  So on a manifold with
standard ends any two nodes of one tame function are joined as soon as two nodes are whose fields
are standard pseudo-gradients of one function linear in common strict charts, and carrying a node
by a flow map is a step.

## Main definitions

* `HandleCalculus.Rechart.HasCommonStrictCharts g V W`.

## Main results

* `HandleCalculus.Rechart.eqvGen_of_commonCharts`: for a step relation between fields with nodes;
* `HandleCalculus.Rechart.areKeptJoined_of_commonCharts`: for the moves of nodes.
-/

noncomputable section

open Set Filter Function Canon
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Rechart

open Cerf

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M]

/-- At each critical point of `g` one chart is strict for both fields. -/
def HasCommonStrictCharts (g : M → ℝ) (V W : M → EuclideanSpace ℝ (Fin 4)) : Prop :=
  ∀ p, IsCriticalPoint (𝓡 4) g p → ∃ i e, IsStrictChart g V p i e ∧ IsStrictChart g W p i e

variable [T2Space M] [SigmaCompactSpace M] {E : Ends 4 M}

/-- A field with a node and an adapted one, both standard pseudo-gradients of one function, are
joined if pairs of fields linear in common strict charts are, and flow maps give steps. -/
theorem eqvGen_of_adapted
    {R : (M → EuclideanSpace ℝ (Fin 4)) × Node M → (M → EuclideanSpace ℝ (Fin 4)) × Node M → Prop}
    (hpush : ∀ g, E.IsMorse g → ∀ V φ N, E.IsGradient g V → IsFieldNode V φ N →
      E.IsStdCut N.cut → ∀ ψ : M ≃ₘ⟮𝓡 4, 𝓡 4⟯ M, IsFlowMap ψ →
        Relation.EqvGen R (V, N) (fieldImage ψ V, N.map ψ))
    (hsweep : ∀ g, E.IsMorse g → ∀ V φ N W ψ N', E.IsGradient g V → IsFieldNode V φ N →
      E.IsStdCut N.cut → E.IsGradient g W → IsFieldNode W ψ N' → E.IsStdCut N'.cut →
      HasCommonStrictCharts g V W → Relation.EqvGen R (V, N) (W, N'))
    {f : M → ℝ} (hf : E.IsMorse f) {X Y : M → EuclideanSpace ℝ (Fin 4)}
    {φ ψ : ℝ → M → M} {N N' : Node M} (hX : E.IsGradient f X) (hN : IsFieldNode X φ N)
    (hNs : E.IsStdCut N.cut) (hY : E.IsGradient f Y)
    (had : ∀ p, IsCriticalPoint (𝓡 4) f p → IsAdaptedAt f Y p)
    (hN' : IsFieldNode Y ψ N') (hNs' : E.IsStdCut N'.cut) :
    Relation.EqvGen R (X, N) (Y, N') := by
  choose k hk using fun q : {p // IsCriticalPoint (𝓡 4) f p} =>
    hN.isLinearZero q.1 (hX.pseudo.eq_zero q.1 q.2)
  choose χ hχ using fun q => (hk q).exists_chart
  obtain ⟨K₀, hK₀, hK₀c⟩ := hf.exists_compact_mem_interior
  obtain ⟨g, hgm, hcg, hXg', hYg', hgf, hs⟩ := exists_strict_perturbation hf.isMorse
    hf.finite_setOf_isCriticalPoint hK₀ hK₀c hX.pseudo (fun q => (hk q).1) hχ hY.pseudo had
  have hgev : ∀ᶠ x in cocompact M, g x = f x := mem_of_superset hK₀.compl_mem_cocompact hgf
  have hg : E.IsMorse g := ⟨hgm, hf.isTame.congr hgev⟩
  have hXg : E.IsGradient g X := ⟨hXg', hX.std⟩
  have hYg : E.IsGradient g Y := ⟨hYg', hY.std⟩
  choose e he using fun q => (hs q).2
  let c : {p // IsCriticalPoint (𝓡 4) g p} → {p // IsCriticalPoint (𝓡 4) f p} :=
    fun q => ⟨q.1, (hcg q.1).1 q.2⟩
  obtain ⟨Φ, hΦ, hΦs, hΦ0, ⟨S, hS, hΦS⟩, hfix, hpos, hend⟩ := exists_isotopy_strict hgm
    hg.finite_setOf_isCriticalPoint
    (i := fun q => k (c q)) (e := fun q => e (c q)) (χ := fun q => χ (c q))
    (fun q => he (c q)) fun q => (hs (c q)).1
  set G : ℝ → M → ℝ := fun t => g ∘ Φ t
  have hG : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 4)) 𝓘(ℝ, ℝ) ∞ (uncurry G) := hgm.1.comp hΦ
  have hGt : E.IsTameFamily G := (Ends.IsTameFamily.const hgm.1 hg.isTame).congr hG hS
    fun t x hx => congrArg g (hΦS t x hx)
  have hcG : ∀ t x, IsCriticalPoint (𝓡 4) (G t) x ↔ IsCriticalPoint (𝓡 4) g x := fun t x => by
    rw [isCriticalPoint_comp_diffeomorph_iff]
    refine ⟨fun h => ?_, fun h => by rwa [show Φ t x = x from hfix t ⟨x, h⟩]⟩
    rwa [show Φ t x = x from (Φ t).injective (hfix t ⟨_, h⟩)] at h
  have hGm : ∀ t, E.IsMorse (G t) := fun t => hGt.isMorse ⟨contMDiff_member hG t,
    fun x hx =>
      (hgm.2 _ ((isCriticalPoint_comp_diffeomorph_iff (Φ t)).1 hx)).comp_isLocalDiffeomorphAt
      ((Φ t).isLocalDiffeomorph x)⟩
  have hst : ∀ t q, IsStrictChart (G t) Y q.1 (k (c q)) (e (c q)) := fun t q =>
    ⟨(he (c q)).toIsLinearChart, (he (c q)).le, hpos t q⟩
  let C : ℝ → (M → EuclideanSpace ℝ (Fin 4)) × Node M → Prop := fun t a =>
    E.IsGradient (G t) a.1 ∧
      (∀ q : {p // IsCriticalPoint (𝓡 4) g p}, ∀ᶠ x in 𝓝 q.1,
        differential (𝓡 4) (𝓡 4) (e (c q)) x (a.1 x) = linField (k (c q)) (e (c q) x)) ∧
      ∃ ρ, IsFieldNode a.1 ρ a.2 ∧ E.IsStdCut a.2.cut
  have hsame : ∀ t a b, C t a → C t b → Relation.EqvGen R a b := by
    rintro t ⟨V, P⟩ ⟨W, Q⟩ ⟨hV, hVl, ρ, hP, hPs⟩ ⟨hW, hWl, ρ', hQ, hQs⟩
    refine hsweep (G t) (hGm t) V ρ P W ρ' Q hV hP hPs hW hQ hQs fun p hp => ?_
    obtain ⟨e', he'⟩ := exists_common_isStrictChart (hst t ⟨p, (hcG t p).1 hp⟩) (hVl _) (hWl _)
    exact ⟨_, e', he'⟩
  have hexist : ∀ t, ∃ a, C t a := fun t => by
    let d : {p // IsCriticalPoint (𝓡 4) (G t) p} → {p // IsCriticalPoint (𝓡 4) g p} :=
      fun q => ⟨q.1, (hcG t q.1).1 q.2⟩
    obtain ⟨Z, hZ, hZl, hlin, hno⟩ := exists_generic_linear (hGm t)
      (i := fun q => k (c (d q))) (e := fun q => e (c (d q))) fun q => hst t (d q)
    obtain ⟨ρ, hρ⟩ := hZ.std.exists_isFlowOf hZ.pseudo.contMDiff_field
    obtain ⟨P, hP, hPs⟩ := hZ.exists_isFieldNode (hGm t) hρ hlin fun x p q a b hp ha hq hb =>
      hno ρ hρ x p q a b hp hq (by omega)
    exact ⟨(Z, P), hZ, fun q => hZl ⟨q.1, (hcG t q.1).2 q.2⟩, ρ, hP, hPs⟩
  have hnear : ∀ t₀ : ℝ, ∀ᶠ t in 𝓝 t₀, AreChainJoined C R t₀ t := fun t₀ => by
    obtain ⟨a₀, ha₀⟩ := hexist t₀
    obtain ⟨K, hK, hKpos⟩ := hGt.exists_pos ha₀.1.std t₀
    have hev := eventually_isPseudoGradient_of_isStrictChart hG ha₀.1.pseudo (fun p hp => by
      obtain ⟨e', he', -⟩ :=
        exists_common_isStrictChart (hst t₀ ⟨p, (hcG t₀ p).1 hp⟩) (ha₀.2.1 _) (ha₀.2.1 _)
      exact ⟨_, e', he'⟩) (.of_forall fun t x => (hcG t x).trans (hcG t₀ x).symm) hK hKpos
    filter_upwards [hev] with t ht a b ha hb
    exact .trans _ _ _ (hsame t₀ a a₀ ha ha₀)
      (hsame t a₀ b ⟨⟨ht, ha₀.1.std⟩, ha₀.2⟩ hb)
  have hjoin : AreChainJoined C R (0 : ℝ) 1 :=
    AreChainJoined.of_path (F := id) isPreconnected_univ (fun t _ => hexist t)
      (fun t _ => hnear t) (mem_univ 0) (mem_univ 1)
  have hY0 : C 0 (Y, N') := by
    refine ⟨?_, fun q => ?_, ψ, hN', hNs'⟩
    · rwa [show G 0 = g from funext fun x => by simp [G, hΦ0]]
    · filter_upwards [(e (c q)).open_source.eventually_mem (he (c q)).mem_source] with x hx
      exact differential_eq_linField (he (c q)).toIsLinearChart hx
  have hflow : IsFlowMap ((Φ 1).symm : M → M) :=
    ⟨fun t => (Φ t).symm, hΦs, hΦ, fun x => by
      conv_lhs => rw [← hΦ0 x]
      exact (Φ 0).symm_apply_apply x, rfl, S, hS, subset_univ S,
      fun t x hx => (Φ t).injective (((Φ t).apply_symm_apply x).trans (hΦS t x hx).symm)⟩
  have hX1 : C 1 (fieldImage (Φ 1).symm X, N.map (Φ 1).symm) := by
    refine ⟨Ends.IsGradient.fieldImage (Φ 1).symm hflow (contMDiff_member hG 1) ?_, hend, _,
      hN.map (Φ 1).symm, hNs.map _ hflow⟩
    rwa [show G 1 ∘ (Φ 1).symm = g from funext fun x => by simp [G]]
  exact .trans _ _ _ (hpush g hg X φ N hXg hN hNs _ hflow) (hjoin _ _ hY0 hX1).symm

/-- **Recharting.**  Any two fields with nodes which are pseudo-gradients of one Morse function
are joined if pairs linear in common strict charts are, and flow maps give steps. -/
theorem eqvGen_of_commonCharts
    {R : (M → EuclideanSpace ℝ (Fin 4)) × Node M → (M → EuclideanSpace ℝ (Fin 4)) × Node M → Prop}
    (hpush : ∀ g, E.IsMorse g → ∀ V φ N, E.IsGradient g V → IsFieldNode V φ N →
      E.IsStdCut N.cut → ∀ ψ : M ≃ₘ⟮𝓡 4, 𝓡 4⟯ M, IsFlowMap ψ →
        Relation.EqvGen R (V, N) (fieldImage ψ V, N.map ψ))
    (hsweep : ∀ g, E.IsMorse g → ∀ V φ N W ψ N', E.IsGradient g V → IsFieldNode V φ N →
      E.IsStdCut N.cut → E.IsGradient g W → IsFieldNode W ψ N' → E.IsStdCut N'.cut →
      HasCommonStrictCharts g V W → Relation.EqvGen R (V, N) (W, N'))
    {f : M → ℝ} (hf : E.IsMorse f) {X Y : M → EuclideanSpace ℝ (Fin 4)}
    {φ ψ : ℝ → M → M} {N N' : Node M} (hX : E.IsGradient f X) (hN : IsFieldNode X φ N)
    (hNs : E.IsStdCut N.cut) (hY : E.IsGradient f Y) (hN' : IsFieldNode Y ψ N')
    (hNs' : E.IsStdCut N'.cut) : Relation.EqvGen R (X, N) (Y, N') :=
  let ⟨_, _, _, hA, had, hP, hPs⟩ := hf.exists_adapted_fieldNode
  .trans _ _ _ (eqvGen_of_adapted hpush hsweep hf hX hN hNs hA had hP hPs)
    (eqvGen_of_adapted hpush hsweep hf hY hN' hNs' hA had hP hPs).symm

/-- Any two nodes of one tame Morse function are joined by moves which are no births if those
of fields linear in common strict charts are. -/
theorem areKeptJoined_of_commonCharts
    (hsweep : ∀ g, E.IsMorse g → ∀ V φ N W ψ (N' : Node M), E.IsGradient g V → IsFieldNode V φ N →
      E.IsStdCut N.cut → E.IsGradient g W → IsFieldNode W ψ N' → E.IsStdCut N'.cut →
      HasCommonStrictCharts g V W → Relation.EqvGen Node.IsKeptMove N N')
    {f : M → ℝ} (hf : E.IsMorse f) : AreChainJoined E.IsNodeOf Node.IsKeptMove f f := by
  rintro N N' ⟨X, φ, hX, hN, hNs⟩ ⟨Y, ψ, hY, hN', hNs'⟩
  let R : (M → EuclideanSpace ℝ (Fin 4)) × Node M → (M → EuclideanSpace ℝ (Fin 4)) × Node M →
      Prop := fun a b => Relation.EqvGen Node.IsKeptMove a.2 b.2
  have h : Relation.EqvGen R (X, N) (Y, N') := by
    refine eqvGen_of_commonCharts (fun g _ V ρ P hV hP _ h hflow => .rel _ _ ?_)
      (fun g hg V ρ P W ρ' Q hV hP hPs hW hQ hQs hc => .rel _ _
        (hsweep g hg V ρ P W ρ' Q hV hP hPs hW hQ hQs hc)) hf hX hN hNs hY hN' hNs'
    exact .rel _ _ ⟨hP.isRegular, (hP.map h).isRegular, .inl ⟨h, Equiv.refl _, hflow,
      (Node.low_map h).symm, (Node.level_map h).symm, fun _ _ => rfl⟩⟩
  have key : ∀ a b, Relation.EqvGen R a b → Relation.EqvGen Node.IsKeptMove a.2 b.2 := by
    intro a b hab
    induction hab with
    | rel a b hab => exact hab
    | refl a => exact .refl _
    | symm a b _ ih => exact .symm _ _ ih
    | trans a b c _ _ ih ih' => exact .trans _ _ _ ih ih'
  exact key _ _ h

end HandleCalculus.Rechart

end
