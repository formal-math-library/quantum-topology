/-
Local triviality of surface bundles over the pair of pants, and what follows from it.
-/
import Canon.Lemmas.FurtherNotions.PantsBundle.Planar
import Canon.Lemmas.BordismPresentation.Signature.Wall.Seam
import Canon.Lemmas.Topology.CompactHomotopyLift
import Canon.Lemmas.Topology.TrivialPullback

/-!
# Locally trivial maps to the pair of pants

Let `p : E → pants` be locally trivial with fibre a surface.  The boundary of `E` lies over the
three circles, the pull-backs of `p` to the plane are trivial, and the classes of degree two
relative to the boundary are coboundaries over the part of the pair of pants on one side of a
vertical line, because this part moves to the circle round the hole there.

## Main results

* `FurtherNotions.PantsBundle.mem_boundary_iff`.
* `FurtherNotions.PantsBundle.exists_isTrivialPullback`.
* `FurtherNotions.PantsBundle.mem_exactClasses`.
-/

open Set Function Module AlgebraicTopology Topology
open Bundle (Trivialization)
open BordismPresentation.SignatureLayer
open scoped Manifold unitInterval

noncomputable section

namespace FurtherNotions.PantsBundle

variable {F : Type} [TopologicalSpace F] {E : Type} [TopologicalSpace E] {p : E → pants}
  (hp : ∀ b, ∃ e : Trivialization F p, b ∈ e.baseSet)

include hp

/-- A locally trivial map is continuous. -/
theorem continuous_of_trivialization : Continuous p := continuous_iff_continuousAt.2 fun x => by
  obtain ⟨e, he⟩ := hp (p x)
  exact e.continuousAt_proj (e.mem_source.2 he)

omit hp in
/-- A trivialisation gives one of the pull-back over the preimage of its base set. -/
theorem isTrivialPullback_of_trivialization (e : Trivialization F p) (f : C(ℝ × ℝ, pants)) :
    IsTrivialPullback p f (f ⁻¹' e.baseSet) (fun x => (e x.1).2)
      (fun q => e.toOpenPartialHomeomorph.symm (f q.1, q.2)) where
  continuousOn_coord := by
    have h : ContinuousOn (fun x : E × (ℝ × ℝ) => e x.1)
        {x | x.2 ∈ f ⁻¹' e.baseSet ∧ p x.1 = f x.2} :=
      ContinuousOn.comp e.toOpenPartialHomeomorph.continuousOn continuous_fst.continuousOn
        fun x hx => e.mem_source.2 (hx.2.symm ▸ hx.1 : p x.1 ∈ e.baseSet)
    exact continuous_snd.comp_continuousOn h
  continuousOn_param := e.toOpenPartialHomeomorph.continuousOn_symm.comp
    ((f.continuous.comp continuous_fst).prodMk continuous_snd).continuousOn
      fun q hq => e.mem_target.2 hq.1
  proj_param b hb v := e.proj_symm_apply' hb
  coord_param b hb v := by
    show (e (e.toOpenPartialHomeomorph.symm (f b, v))).2 = v
    rw [e.apply_symm_apply' hb]
  param_coord x b hb hx := by
    show e.toOpenPartialHomeomorph.symm (f b, (e x).2) = x
    rw [← hx]
    exact e.symm_apply_mk_proj (e.mem_source.2 (hx.symm ▸ hb))

/-- **The pull-backs to the plane are trivial.** -/
theorem exists_isTrivialPullback (f : C(ℝ × ℝ, pants)) :
    ∃ (Φ : E × (ℝ × ℝ) → F) (Ψ : (ℝ × ℝ) × F → E), IsTrivialPullback p f univ Φ Ψ :=
  exists_isTrivialPullback_univ fun b => by
    obtain ⟨e, he⟩ := hp (f b)
    exact ⟨_, (e.open_baseSet.preimage f.continuous).mem_nhds he, _, _,
      isTrivialPullback_of_trivialization e f⟩

/-- The trivialisation of a pull-back to the plane can be taken equal to a given one near a
point. -/
theorem exists_isTrivialPullback_of_mem (e : Trivialization F p) (f : C(ℝ × ℝ, pants))
    {b₀ : ℝ × ℝ} (hb₀ : f b₀ ∈ e.baseSet) :
    ∃ (Φ : E × (ℝ × ℝ) → F) (Ψ : (ℝ × ℝ) × F → E), IsTrivialPullback p f univ Φ Ψ ∧
      ∀ᶠ b in 𝓝 b₀, ∀ x, Φ (x, b) = (e x).2 := by
  obtain ⟨δ, hδ, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    ((e.open_baseSet.preimage f.continuous).mem_nhds hb₀)
  have hK : Metric.closedBall b₀ δ = Icc (b₀.1 - δ) (b₀.1 + δ) ×ˢ Icc (b₀.2 - δ) (b₀.2 + δ) := by
    rw [← Real.closedBall_eq_Icc, ← Real.closedBall_eq_Icc, closedBall_prod_same]
  rw [hK] at hball
  let cl : ℝ → ℝ → ℝ := fun a s => max (a - δ) (min (a + δ) s)
  have hcl : ∀ a s, cl a s ∈ Icc (a - δ) (a + δ) := fun a s =>
    ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  obtain ⟨Φ₂, Ψ₂, h₂⟩ := exists_isTrivialPullback hp f
  obtain ⟨Φ, Ψ, h, hΦ, -⟩ := ((isTrivialPullback_of_trivialization e f).mono hball).exists_glue h₂
    (isClosed_Icc.prod isClosed_Icc) isClosed_univ (r := fun z => (cl b₀.1 z.1, cl b₀.2 z.2))
    (by fun_prop) (fun z _ => ⟨⟨hcl _ _, hcl _ _⟩, mem_univ _⟩)
    (fun z hz => Prod.ext
      (by simp only [cl]; rw [min_eq_right hz.1.1.2, max_eq_right hz.1.1.1])
      (by simp only [cl]; rw [min_eq_right hz.1.2.2, max_eq_right hz.1.2.1]))
  refine ⟨Φ, Ψ, h.mono subset_union_right, ?_⟩
  filter_upwards [Metric.closedBall_mem_nhds b₀ hδ] with b hb x
  exact hΦ x b (hK ▸ hb)

section Boundary

variable [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [ChartedSpace (EuclideanHalfSpace 4) E]

/-- **The boundary lies over the three circles.** -/
theorem mem_boundary_iff (x : E) : x ∈ (𝓡∂ 4).boundary E ↔
    ‖(p x : ℂ)‖ = 3 ∨ ‖(p x : ℂ) + 1‖ = 1 / 2 ∨ ‖(p x : ℂ) - 1‖ = 1 / 2 := by
  have key : ∀ {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
      (Θ : OpenPartialHomeomorph X Y) {x : X}, x ∈ Θ.source →
        x ∈ TopManifold.boundary 4 X → Θ x ∈ TopManifold.boundary 4 Y := by
    rintro X Y _ _ Θ x hx ⟨Φ, hΦ, h0⟩
    refine ⟨Θ.symm.trans Φ, ?_, ?_⟩
    · rw [OpenPartialHomeomorph.trans_source]
      exact ⟨Θ.map_source hx, by rwa [mem_preimage, Θ.left_inv hx]⟩
    · show (Φ (Θ.symm (Θ x))).1 0 = 0
      rwa [Θ.left_inv hx]
  obtain ⟨e, he⟩ := hp (p x)
  have hxe : x ∈ e.source := e.mem_source.2 he
  obtain ⟨U, hz, j, hU, hj, hjz⟩ := exists_isOpenEmbedding_closedBall (p x)
  rw [← TopManifold.boundary_eq_modelBoundary, ← hjz]
  have h1 : x ∈ TopManifold.boundary 4 E ↔ (p x, (e x).2) ∈ TopManifold.boundary 4 (pants × F) := by
    have h2 : (p x, (e x).2) = e.toOpenPartialHomeomorph x :=
      Prod.ext (e.coe_fst hxe).symm rfl
    rw [h2]
    refine ⟨key e.toOpenPartialHomeomorph hxe, fun h => ?_⟩
    have h3 := key e.toOpenPartialHomeomorph.symm (e.toOpenPartialHomeomorph.map_source hxe) h
    rwa [e.toOpenPartialHomeomorph.left_inv hxe] at h3
  have h2 := TopManifold.mem_boundary_iff_of_isOpenEmbedding (n := 4)
    (hU.isOpenEmbedding_subtypeVal.prodMap (IsOpenEmbedding.id (X := F))) (⟨p x, hz⟩, (e x).2)
  have h3 := TopManifold.mem_boundary_iff_of_isOpenEmbedding (n := 4)
    (hj.prodMap (IsOpenEmbedding.id (X := F))) (⟨p x, hz⟩, (e x).2)
  have h4 := TopManifold.mem_boundary_prod_iff (k := 2) (m := 2) (y := j ⟨p x, hz⟩) (x := (e x).2)
    (Manifold3.exists_complexClosedBall_chart _)
    ⟨chartAt (EuclideanSpace ℝ (Fin 2)) (e x).2, mem_chart_source _ _⟩
  rw [TopManifold.boundary_complexClosedBall] at h4
  rw [h1]
  exact h2.trans (h3.symm.trans h4)

/-- **Every class relative to the boundary is a coboundary on one side of a vertical line**, as
that side moves to the part of the boundary over the circle round its hole. -/
theorem mem_exactClasses [CompactSpace E] [T2Space E] {c : ℝ} (hc : c = 1 ∨ c = -1) {W : Set E}
    (hW : ∀ x ∈ W, -(1 / 4) ≤ c * (p x : ℂ).re) {m : ℕ}
    (a : relativeCohomology ℝ E ℝ ((𝓡∂ 4).boundary E) (m + 1)) :
    a ∈ exactClasses ((𝓡∂ 4).boundary E) W m := by
  have hpc := continuous_of_trivialization hp
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ a
  refine mem_exactClasses_iff.2 (exists_isVanishingOn_sub_coboundary fun b hb hdb => ?_)
  let Y : Set E := {x | -(1 / 4) ≤ c * (p x : ℂ).re}
  have hY : IsClosed Y := isClosed_le continuous_const
    (continuous_const.mul (Complex.continuous_re.comp (continuous_subtype_val.comp hpc)))
  have : CompactSpace Y := isCompact_iff_compactSpace.1 hY.isCompact
  obtain ⟨g, hg0, hg1⟩ := exists_deformation hc
  obtain ⟨G, hG0, hG⟩ := HandleCalculus.exists_lift_homotopy_of_compactSpace (Y := Y) (π := p)
    (fun b => by
      obtain ⟨e, he⟩ := hp b
      refine ⟨e.baseSet, e.open_baseSet, he,
        fun q b' => e.toOpenPartialHomeomorph.symm (b', (e q).2),
        ?_, fun q b' _ hb' => e.proj_symm_apply' hb', fun q hq =>
          e.symm_apply_mk_proj (e.mem_source.2 hq)⟩
      refine ContinuousOn.comp e.toOpenPartialHomeomorph.continuousOn_symm
        (continuous_snd.continuousOn.prodMk (continuous_snd.comp_continuousOn
          (ContinuousOn.comp e.toOpenPartialHomeomorph.continuousOn continuous_fst.continuousOn
            fun z hz => e.mem_source.2 hz.1))) fun z hz => e.mem_target.2 hz.2)
    ⟨fun z => g (⟨p z.1, z.1.2⟩, z.2), g.continuous.comp
      (((hpc.comp (continuous_subtype_val.comp continuous_fst)).subtype_mk _).prodMk
        continuous_snd)⟩
    ⟨Subtype.val, continuous_subtype_val⟩ (fun y => (hg0 ⟨p y, y.2⟩).symm)
  obtain ⟨b', rfl⟩ := singularChainsIn_mono (T := Y) (fun x hx => hW x hx) _ hb
  let v : C(Y, E) := (ContinuousMap.id E).restrict Y
  change singularChainBoundary E (m + 1) (singularChainPush (m + 1) v b') = 0 at hdb
  show Finsupp.linearCombination ℤ φ.1 (singularChainPush (m + 1) v b') = 0
  have hdb' : singularChainBoundary Y (m + 1) b' = 0 := by
    refine singularChainPush_injective _ (f := v) Subtype.val_injective ?_
    rw [← singularChainBoundary_singularChainPush, hdb, map_zero]
  let G' : C(unitInterval × Y, E) := ⟨fun z => G (z.2, z.1), by fun_prop⟩
  have h := linearCombination_singularChainPush_eq_of_homotopy_real G' (T := univ)
    (fun _ => mem_univ _) (φ := φ.1)
    (by rw [show singularCoboundary ℝ E ℝ (m + 1) φ.1 = 0 from φ.2.2]; exact isVanishingOn_zero _ _)
    hdb'
  rw [show homotopySlice G' 0 = v from ContinuousMap.ext hG0] at h
  have hφ : IsVanishingOn φ.1 ((𝓡∂ 4).boundary E) := mem_relativeCochains_iff_forall.1 φ.2.1
  rw [← h]
  refine hφ.linearCombination_eq_zero
    (singularChainPush_mem_singularChainsIn_of_forall _ _ (fun y => ?_) b')
  refine (mem_boundary_iff hp _).2 ?_
  have h1 := hg1 ⟨p y, y.2⟩
  rw [← show p (homotopySlice G' 1 y) = g (⟨p y, y.2⟩, 1) from hG (y, 1)] at h1
  rcases hc with rfl | rfl
  · exact Or.inr (Or.inr (by simpa using h1))
  · exact Or.inr (Or.inl (by simpa using h1))

end Boundary

end FurtherNotions.PantsBundle
