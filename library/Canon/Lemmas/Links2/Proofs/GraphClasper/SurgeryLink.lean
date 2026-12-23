/-
The framed link of a graph clasper: that of the proofs and the official one.
-/
import Canon.Bridge.Proofs.Clasper.Models
import Canon.Lemmas.Links2.Proofs.GraphClasper.Surgery

/-!
# The framed link of a graph clasper in the two forms

Surgery on a graph clasper is surgery on a framed link near it, which both parts of the library give by tubes:
`Canon.GraphClasper.IsSurgeryLink` for the claspers of the proofs and
`Clasper.GraphClasper.IsSurgeryTube` for the official ones.  The curves are drawn with different
formulas.  This file shows that they are the same framed link up to a motion of the manifold near
the clasper.

## Main results

* `Published2.Links.GraphClasper.exists_diffeomorph_isSurgeryLink`: the framed links agree.
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff

namespace Published2.Links.GraphClasper

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- Diffeomorphisms of the open solid torus which keep the core keep thin solid tori in thin ones.
-/
theorem exists_norm_lt {ι : Type*} [Finite ι]
    {S : ι → (Circle × ℂ) ≃ₘ⟮(𝓡 1).prod 𝓘(ℝ, ℂ), (𝓡 1).prod 𝓘(ℝ, ℂ)⟯ (Circle × ℂ)}
    (hS : ∀ i q, (S i q).2 = 0 ↔ q.2 = 0) {δ : ι → ℝ} (hδ : ∀ i, 0 < δ i) :
    ∃ ε > 0, ∀ i q, ‖q.2‖ < ε → ‖(S i q).2‖ < δ i := by
  have key : ∀ i, ∃ ε > 0, ∀ q, ‖q.2‖ < ε → ‖(S i q).2‖ < δ i := fun i => by
    obtain ⟨u, v, -, hv, hu, hv', huv⟩ := generalized_tube_lemma
      (isCompact_univ (X := Circle)) (isCompact_singleton (x := (0 : ℂ)))
      ((Metric.isOpen_ball (x := (0 : ℂ)) (ε := δ i)).preimage
        (continuous_snd.comp (S i).continuous)) fun q hq => by
        change (S i q).2 ∈ Metric.ball (0 : ℂ) (δ i)
        rw [(hS i q).2 hq.2]
        exact Metric.mem_ball_self (hδ i)
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hv 0 (hv' rfl)
    exact ⟨ε, hε, fun q hq => mem_ball_zero_iff.1 (huv (mk_mem_prod (hu (mem_univ q.1))
      (hball (mem_ball_zero_iff.2 hq))))⟩
  choose ε hε h using key
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨1, one_pos, fun i => hι.elim i⟩
  · obtain ⟨j, hj⟩ := Finite.exists_min ε
    exact ⟨ε j, hε j, fun i q hq => h i q (hq.trans_le (hj i))⟩

/-- Let `ρ` and `ρ'` be tubes about the components of the framed link of a clasper of the proofs,
with real annuli that start in its framing planes.  Then `ρ` is near its cores the image of `ρ'`
under a diffeomorphism which is the identity off the region of the clasper, after symmetries `S i`
of the solid torus that extend over the solid torus with the circles exchanged, so keep the framing.
-/
theorem exists_straightening {o : Canon.ManifoldOrientation (𝓡 3) M} {P : Canon.GraphClasper o}
    {ρ ρ' : Fin P.numEdges × Bool → Circle × ℂ → M} (hl : Canon.IsFramedLinkTubes o ρ)
    (hcore : ∀ i, Canon.coreCircle (ρ i) = P.halfEdgeImage i Canon.Clasper.hairpin)
    (hplane : ∀ i z, ∀ᶠ t : ℝ in 𝓝 0,
      ρ i (z, (t : ℂ)) ∈ P.halfEdgeImage i Canon.Clasper.framingPlane)
    (hl' : Canon.IsFramedLinkTubes o ρ')
    (hcore' : ∀ i, Canon.coreCircle (ρ' i) = P.halfEdgeImage i Canon.Clasper.hairpin)
    (hplane' : ∀ i z, ∀ᶠ t : ℝ in 𝓝 0,
      ρ' i (z, (t : ℂ)) ∈ P.halfEdgeImage i Canon.Clasper.framingPlane) :
    ∃ (Φ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M) (S R : Fin P.numEdges × Bool →
        (Circle × ℂ) ≃ₘ⟮(𝓡 1).prod 𝓘(ℝ, ℂ), (𝓡 1).prod 𝓘(ℝ, ℂ)⟯ (Circle × ℂ)) (ε : ℝ),
      Canon.IsOrientationPreserving o o Φ ∧ (∀ x ∉ P.region, Φ x = x) ∧
      (∀ i q, (S i q).2 = 0 ↔ q.2 = 0) ∧
      (∀ i q, q.2 ≠ 0 → R i (Canon.exchangeCircles q) = Canon.exchangeCircles (S i q)) ∧
      0 < ε ∧ ∀ i q, ‖q.2‖ < ε → Φ (ρ' i (S i q)) = ρ i q := by
  obtain ⟨κ, hκ, hκτ⟩ := P.exists_canonicalLink
  have hc : ∀ {τ : Fin P.numEdges × Bool → Circle × ℂ → M},
      (∀ i, Canon.coreCircle (τ i) = P.halfEdgeImage i Canon.Clasper.hairpin) →
      ∀ i, Canon.coreCircle (τ i) = Canon.coreCircle (κ i) := fun h i =>
    (h i).trans (hκ.2 i).2.1.symm
  have hout : ∀ x ∉ P.region, ∀ i, x ∉ range (κ i) := fun x hx i hi =>
    hx (interior_subset ((hκ.2 i).1 hi))
  obtain ⟨S, R, δ, Φ, -, hS, hR, hSR, hδ, heq, hΦ, hfix⟩ :=
    hκ.1.exists_straightening_family hl (hc hcore) (hκτ hl.tube hcore hplane)
  obtain ⟨S', R', δ', Φ', -, hS', hR', hSR', hδ', heq', hΦ', hfix'⟩ :=
    hκ.1.exists_straightening_family hl' (hc hcore') (hκτ hl'.tube hcore' hplane')
  have hsymm : ∀ i q, ((S i).symm q).2 = 0 ↔ q.2 = 0 := fun i q => by
    rw [← hS i ((S i).symm q), (S i).apply_symm_apply]
  obtain ⟨ε, hε, hεS⟩ := exists_norm_lt hsymm fun i => lt_min (hδ i) (hδ' i)
  have hsymm' : Canon.IsOrientationPreserving o o Φ'.symm := hΦ'.symm_diffeomorph
  refine ⟨Φ'.symm.trans Φ, fun i => (S i).symm.trans (S' i), fun i => (R i).symm.trans (R' i), ε,
    hΦ.comp hsymm' (Φ.mdifferentiable (by simp)) (Φ'.symm.mdifferentiable (by simp)),
    fun x hx => ?_, fun i q => (hS' i _).trans (hsymm i q), fun i q hq => ?_, hε, fun i q hq => ?_⟩
  · have h1 : Φ'.symm x = x := by
      conv_lhs => rw [← hfix' x (hout x hx)]
      exact Φ'.symm_apply_apply x
    exact (congrArg Φ h1).trans (hfix x (hout x hx))
  · change R' i ((R i).symm (Canon.exchangeCircles q)) = Canon.exchangeCircles (S' i ((S i).symm q))
    have h0 : ((S i).symm q).2 ≠ 0 := fun h => hq ((hsymm i q).1 h)
    have h1 : R i ((R i).symm (Canon.exchangeCircles q)) =
        R i (Canon.exchangeCircles ((S i).symm q)) := by
      rw [(R i).apply_symm_apply, hSR i _ h0, (S i).apply_symm_apply]
    rw [← hSR' i _ h0, (R i).injective h1]
  · have h1 := hεS i q hq
    have h2 := heq' i ((S i).symm q) (h1.trans_le (min_le_right _ _))
    have h3 := heq i ((S i).symm q) (h1.trans_le (min_le_left _ _))
    change Φ (Φ'.symm (ρ' i (S' i ((S i).symm q)))) = ρ i q
    rw [comp_apply] at h2 h3
    rw [h2, comp_apply, Φ'.symm_apply_apply]
    refine h3.symm.trans ?_
    rw [(S i).apply_symm_apply]

/-- **The framed links of graph claspers agree.**  Let `κ` be solid tori around the framed link of
an official graph clasper `G`, in the neighbourhood `U` of `G`.  They come from an atlas `h` of `G`,
which gives a clasper of the proofs.  For all tubes `ρ` of the framed link of the latter, an
orientation-preserving diffeomorphism, the identity off a compact subset of `U`, carries `κ` to `ρ`
near the cores, after symmetries `S i` of the solid torus that keep the framing: they extend over
the solid torus with the circles exchanged. -/
theorem exists_diffeomorph_isSurgeryLink {o : Manifold.Orientation (𝓡 3) M} {γ : Set M}
    {G : Clasper.GraphClasper o γ} {U : Set M} {κ : Fin G.numEdges × Bool → ℝ × ℂ → M}
    (hκ : G.IsSurgeryTube U κ) :
    ∃ (ends : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes × Fin 3 ≃
        Fin G.numEdges × Bool) (twist : Fin G.numEdges → Bool)
      (χ : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes → ℝ × ℂ → M)
      (h : Clasper.IsAtlas o γ G.leaf G.diskLeaf G.node G.edge ends twist χ),
      ∀ ρ, (h.toOtherClasper Clasper.ModelBridge.forthModel).IsSurgeryLink ρ →
        ∃ (Φ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M) (S R : Fin G.numEdges × Bool →
            (Circle × ℂ) ≃ₘ⟮(𝓡 1).prod 𝓘(ℝ, ℂ), (𝓡 1).prod 𝓘(ℝ, ℂ)⟯ (Circle × ℂ)) (ε : ℝ),
          Canon.IsOrientationPreserving o.toOther o.toOther Φ ∧
          (∃ K, IsCompact K ∧ K ⊆ U ∧ ∀ x ∉ K, Φ x = x) ∧
          (∀ i q, (S i q).2 = 0 ↔ q.2 = 0) ∧
          (∀ i q, q.2 ≠ 0 → R i (Canon.exchangeCircles q) = Canon.exchangeCircles (S i q)) ∧
          0 < ε ∧ ∀ i q, ‖q.2‖ < ε → Φ (Clasper.tubeCircleForm κ i (S i q)) = ρ i q := by
  obtain ⟨ends, twist, χ, h, hU, hκχ⟩ := hκ
  refine ⟨ends, twist, χ, h, fun ρ hρ => ?_⟩
  obtain ⟨τ, hl, hτ⟩ := exists_isFramedLinkTubes h
  obtain ⟨Φ, hΦ, -, -, ⟨K, hK, hKU, hfix⟩, hc⟩ :=
    h.exists_isCarriedLink_toOtherClasper Clasper.ModelBridge.forthModel hl hτ
  have hl' : Canon.IsFramedLinkTubes o.toOther fun i => Φ ∘ τ i :=
    { tube := fun i => (hl.tube i).comp_of_subset (subset_univ _) Φ.injective.injOn
        (fun p _ => Φ.isLocalDiffeomorph p) fun p _ => hΦ p
      disjoint := fun i j hij => by
        change Disjoint (range (Φ ∘ τ i)) (range (Φ ∘ τ j))
        simp only [range_comp]
        exact (disjoint_image_iff Φ.injective).2 (hl.disjoint hij)
      finite := hl.finite }
  obtain ⟨Ψ, S, R, δ, hΨ, hΨfix, hS, hSR, hδ, heq⟩ := exists_straightening hρ.1
    (fun i => (hρ.2 i).2.1) (fun i z => by
      filter_upwards [Icc_mem_nhds (show (-1 : ℝ) < 0 by norm_num) one_pos] with t ht
      exact (hρ.2 i).2.2 z t ht) hl' hc.core hc.plane
  obtain ⟨ε, hε, hεS⟩ := exists_norm_lt hS fun _ => one_pos
  refine ⟨Φ.trans Ψ, S, R, min δ ε, hΨ.comp hΦ (Ψ.mdifferentiable (by simp))
    (Φ.mdifferentiable (by simp)),
    ⟨_, (h.toOtherClasper Clasper.ModelBridge.forthModel).isCompact_region.union hK,
      hU ▸ union_subset (h.region_toOtherClasper_subset _) hKU, fun x hx => ?_⟩, hS, hSR,
    lt_min hδ hε, fun i q hq => ?_⟩
  · exact (congrArg Ψ (hfix x fun hx' => hx (.inr hx'))).trans (hΨfix x fun hx' => hx (.inl hx'))
  · rw [← heq i q (hq.trans_le (min_le_left _ _))]
    refine congrArg (fun x => Ψ (Φ x)) ?_
    obtain ⟨x, rfl⟩ := ends.surjective i
    have h1 := (hεS (ends x) q (hq.trans_le (min_le_right _ _))).le
    refine (hκχ x _ _ h1).trans ((hτ x (Complex.arg ((S (ends x) q).1 : ℂ)) _ h1).symm.trans ?_)
    rw [Circle.exp_arg]

end Published2.Links.GraphClasper
