import Canon.Bridge.Proofs.CGP.Graph.Isotopy

/-!
# Smooth families of diagrams inside an open set of space

Let a smooth family of closed diagrams stay inside an open set of space that is embedded in a
manifold. In normal form the ends of the family are closed embedded ribbon graphs one step of
isotopy apart.

## Main results

* `Published2.Links.RibbonGraph.exists_isotopyStep_of_support_subset`
-/

open CategoryTheory MonoidalCategory Set Function
open scoped Manifold ContDiff Topology

universe v u v' u'

noncomputable section

namespace Published2.Links.RibbonGraph

open RibbonGraphB RibbonGraphB.Diagram
open Canon (ClosedEmbeddedRibbonGraph TangleEnd)

/-- A smooth map of the plane that fixes the square and takes the plane into any neighbourhood of
the square, for all times of the unit interval at once. -/
theorem exists_squareClamp {W : Set (ℝ × ℝ × ℝ)} (hW : IsOpen W)
    (hsub : Icc (0 : ℝ) 1 ×ˢ unitSquare ⊆ W) :
    ∃ ρ : ℝ × ℝ → ℝ × ℝ, ContDiff ℝ ∞ ρ ∧ EqOn ρ id unitSquare ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ q, (s, ρ q) ∈ W := by
  obtain ⟨δ, hδ, hδW⟩ :=
    (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).exists_cthickening_subset_open hW hsub
  obtain ⟨ρ, hρ, hρid, hρmem⟩ := TangleB.Curve.exists_contDiff_clamp hδ
  refine ⟨fun q => (ρ q.1, ρ q.2), (hρ.comp contDiff_fst).prodMk (hρ.comp contDiff_snd),
    fun q hq => Prod.ext (hρid _ hq.1) (hρid _ hq.2), fun s hs q => hδW ?_⟩
  refine Metric.mem_cthickening_of_dist_le _
    (s, (projIcc (0 : ℝ) 1 zero_le_one (ρ q.1) : ℝ), (projIcc (0 : ℝ) 1 zero_le_one (ρ q.2) : ℝ))
    δ _ ⟨hs, Subtype.prop _, Subtype.prop _⟩ ?_
  have key : ∀ x : ℝ, x ∈ Icc (-δ) (1 + δ) →
      dist x (projIcc (0 : ℝ) 1 zero_le_one x : ℝ) ≤ δ := fun x hx => by
    rw [coe_projIcc, Real.dist_eq, abs_le]
    rcases le_total x 0 with h | h <;> rcases le_total x 1 with h' | h' <;>
      simp only [h, h', min_eq_left, min_eq_right, max_eq_left, max_eq_right, zero_le_one] <;>
      constructor <;> linarith [hx.1, hx.2]
  exact max_le (by simpa using hδ.le) (max_le (key _ (hρmem _)) (key _ (hρmem _)))

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {ψ : ℝ × ℝ × ℝ → M} {U : Set (ℝ × ℝ × ℝ)}
  {κ : Type u'} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v'}

/-- **The ends of a family inside an embedded open set have graphs one step of isotopy apart.** -/
theorem exists_isotopyStep_of_support_subset
    (G : Family (Boundary.empty : Boundary C) Boundary.empty univ)
    (Λ : G.graph.Labelling κ Coupon) (hψ : IsEmbeddingOn I ψ U)
    (hG : ∀ s ∈ Icc (0 : ℝ) 1, (G.diagram s (mem_univ s)).support ⊆ U) :
    ∃ (R₀ : (G.diagram 0 (mem_univ 0)).Realisation) (R₁ : (G.diagram 1 (mem_univ 1)).Realisation),
      ClosedEmbeddedRibbonGraph.IsotopyStep
        (R₀.embedded Λ hψ (hG 0 (left_mem_Icc.2 zero_le_one)) (not_isFree_empty _))
        (R₁.embedded Λ hψ (hG 1 (right_mem_Icc.2 zero_le_one)) (not_isFree_empty _)) := by
  obtain ⟨g, hgs, hg⟩ := G.exists_shearFamily
  obtain ⟨side, hside, hR⟩ := G.exists_sideFamily hgs hg
  choose R hRg hRs using hR
  have hS : ∀ r, ContDiff ℝ ∞ (G.strand r) := fun r =>
    contDiffOn_univ.1 (by simpa using G.strand_contDiffOn r)
  have hP : ∀ c, ContDiff ℝ ∞ (G.plaque c) := fun c =>
    contDiffOn_univ.1 (by simpa using G.plaque_contDiffOn c)
  set σ := Real.smoothTransition with hσdef
  have hσ : ∀ s, σ s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩
  have hσs : ContDiff ℝ ∞ σ := Real.smoothTransition.contDiff
  have hσ0 : σ 0 = 0 := Real.smoothTransition.zero
  have hσ1 : σ 1 = 1 := Real.smoothTransition.one
  -- the bands
  let band : Fin G.graph.ribbons → ℝ × ℝ → TangentBundle I M := fun r p =>
    tangentMap 𝓘(ℝ, ℝ × ℝ × ℝ) I ψ ⟨G.strand r (σ p.1, dirParam (G.graph.dir r) p.2),
      side r (σ p.1, dirParam (G.graph.dir r) p.2)⟩
  have hband : ∀ r (J : Set (ℝ × ℝ)),
      (∀ p ∈ J, G.graph.annular r = true ∨ dirParam (G.graph.dir r) p.2 ∈ Icc (0 : ℝ) 1) →
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I.tangent ∞ (band r) J := fun r J hJ => by
    have hd : ContDiff ℝ ∞ fun p : ℝ × ℝ => (σ p.1, dirParam (G.graph.dir r) p.2) :=
      (hσs.comp contDiff_fst).prodMk ((contDiff_dirParam _).comp contDiff_snd)
    have h3 := ((hS r).comp hd).contMDiff.prodMk ((hside r).comp hd).contMDiff
    rw [chartedSpaceSelf_prod] at h3
    exact (Canon.EmbeddedRibbonGraph.contMDiffOn_tangentMap hψ.isOpen hψ.smooth).comp
      (contMDiff_tangentBundleModelSpaceHomeomorph_symm.comp h3).contMDiffOn fun p hp =>
        hG _ (hσ p.1) ((G.diagram _ _).strand_mem_support_or r (hJ p hp))
  have hbandR : ∀ s r t, (R (σ s)).band I ψ r t = band r (s, t) := fun s r t => by
    show tangentMap _ _ ψ ⟨G.strand r (σ s, dirParam _ t), (R (σ s)).side r (dirParam _ t)⟩ = _
    rw [hRs (σ s)]
    rfl
  -- the coupons
  have hclamp : ∀ c, ∃ ρ : ℝ × ℝ → ℝ × ℝ, ContDiff ℝ ∞ ρ ∧ EqOn ρ id unitSquare ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ q, G.plaque c (s, g c (s, ρ q), (ρ q).2) ∈ U := fun c =>
    exists_squareClamp (W := (fun p : ℝ × ℝ × ℝ => G.plaque c (p.1, g c p, p.2.2)) ⁻¹' U)
      (hψ.isOpen.preimage ((hP c).comp (contDiff_fst.prodMk
        ((hgs c).prodMk (contDiff_snd.comp contDiff_snd)))).continuous) fun p hp =>
      hG p.1 hp.1 (Or.inr (mem_iUnion.2 ⟨c, mem_image_of_mem _
        ((bijOn_shear ((hg p.1).contDiff c) ((hg p.1).side c) ((hg p.1).pos c)).mapsTo hp.2)⟩))
  choose ρ hρ hρid hρU using hclamp
  let sq : Fin G.graph.coupons → ℝ × ℝ × ℝ → M := fun c p =>
    ψ (G.plaque c (σ p.1, g c (σ p.1, ρ c p.2), (ρ c p.2).2))
  have hsq : ∀ c, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ (sq c) := fun c => by
    have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => σ p.1 := hσs.comp contDiff_fst
    have h2 : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => ρ c p.2 := (hρ c).comp contDiff_snd
    exact hψ.smooth.comp_contMDiff ((hP c).comp (h1.prodMk (((hgs c).comp (h1.prodMk h2)).prodMk
      (contDiff_snd.comp h2)))).contMDiff fun p => hρU c _ (hσ p.1) _
  have hsqR : ∀ s c, ∀ q ∈ Icc (0 : ℝ × ℝ) 1,
      (R (σ s)).coupon hψ (hG _ (hσ s)) c q = sq c (s, q) := fun s c q hq => by
    have hq' := (Icc_prod_eq (0 : ℝ × ℝ) 1).subset hq
    rw [(R (σ s)).coupon_eq hψ _ c hq', hRg (σ s)]
    show _ = ψ (G.plaque c (σ s, g c (σ s, ρ c q), (ρ c q).2))
    rw [hρid c hq']
    rfl
  have key : ∀ (s s' : ℝ) (hs : σ s = s') (h' : s' ∈ Icc (0 : ℝ) 1),
      (∀ r t, (R s').band I ψ r t = band r (s, t)) ∧
      ∀ c, ∀ q ∈ Icc (0 : ℝ × ℝ) 1, (R s').coupon hψ (hG _ h') c q = sq c (s, q) := by
    rintro s _ rfl h'
    exact ⟨hbandR s, hsqR s⟩
  obtain ⟨hb0, hq0⟩ := key 0 0 hσ0 (left_mem_Icc.2 zero_le_one)
  obtain ⟨hb1, hq1⟩ := key 1 1 hσ1 (right_mem_Icc.2 zero_le_one)
  refine ⟨R 0, R 1, fun i => band (Realisation.loopIndex (G.diagram 0 (mem_univ 0)) i).1,
    fun i => band (Realisation.edgeIndex (G.diagram 0 (mem_univ 0)) i).1, sq,
    fun i => contMDiffOn_univ.1 (hband _ _ fun _ _ =>
      Or.inl (Realisation.loopIndex (G.diagram 0 (mem_univ 0)) i).2),
    fun i => hband _ _ fun p hp => Or.inr (dirParam_mem_Icc hp.2), hsq, fun s => ?_,
    fun i t => (hb0 _ t).symm, fun i t _ => (hb0 _ t).symm, fun c q hq => (hq0 c q hq).symm, ?_⟩
  · exact ⟨(R (σ s)).embedded Λ hψ (hG _ (hσ s)) (not_isFree_empty _), Equiv.refl _, Equiv.refl _, Equiv.refl _, fun _ => rfl, fun _ => rfl,
      fun _ => rfl, fun i t => hbandR s _ t, fun i t _ => hbandR s _ t, hsqR s⟩
  · exact ⟨Equiv.refl _, Equiv.refl _, Equiv.refl _, fun _ => rfl, fun _ => rfl,
      fun _ => rfl, fun i t => hb1 _ t, fun i t _ => hb1 _ t, hq1⟩

end Published2.Links.RibbonGraph

end
