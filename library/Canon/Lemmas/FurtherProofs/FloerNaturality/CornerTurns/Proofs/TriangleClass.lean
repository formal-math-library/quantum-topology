/-
A triangle through a torsion corner keeps the structure of its first tuple.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Degeneration.Renumber
import Canon.Lemmas.FloerAnalysis.SpinClass.Proofs.StageClassCarried
import Canon.Lemmas.FloerAnalysis.SpinClass.TriangleGeneratorClass
import Canon.Lemmas.FurtherProofs.FloerNaturality.CornerTurns.LoopMeasures
import Canon.Lemmas.FurtherProofs.FloerNaturality.CornerTurns.TorsionTurns
import Canon.Lemmas.FurtherProofs.FloerNaturality.Proofs.GuardedProduct
import Canon.Lemmas.FurtherProofs.LightFloer.Sutured.CountedSpinc.Phase

/-!
# Triangles through a torsion corner

Let a triangle of three families of circles on a splitting surface have a torsion generator of the
second and third family in its corner, and let these have one span of windings.  Then the turns of
lifts pass from the one family to the other there, so the `Spin^c` structure of the tuple of the
first two families is that of the tuple of the first and the third.

Ozsváth and Szabó, *Holomorphic disks and topological invariants for closed three-manifolds*, §8.

## Main results

* `FurtherProofs.FloerNaturality.isGeneratorSpinClass_of_torsion`
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Metric HeegaardFloer HeegaardFloer.IsGeneratorSpinClass FloerAnalysis
  FloerAnalysis.Isotopy FloerAnalysis.SpinClass

noncomputable section

namespace FurtherProofs.FloerNaturality

section Bands

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}

/-- Disjoint smoothly embedded circles are the cores of positive bands in any open set. -/
theorem exists_isBandFamily [SigmaCompactSpace S] {c : Fin d → Circle → S}
    (hc : ∀ k, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (c k))
    (hd : Pairwise fun k l => Disjoint (range (c k)) (range (c l))) {U : Set S} (hU : IsOpen U)
    (hcU : ∀ k, range (c k) ⊆ U) :
    ∃ G, Sutured.CountedSpinc.IsBandFamily' c G ∧ ∀ k (p : ℝ × ℝ), |p.2| < 1 → G k p ∈ U := by
  have hf := Diag.isCurveFamily_of_isSmoothEmbedding hc hd
  obtain ⟨G, h₁, h₂, h₃, h₄, h₅⟩ := Sutured.CountedSpinc.exists_positive_bands hf
    (fun k => (hc k).contMDiff) (fun k s => by
      rw [RegionIndex.curveVelocity_comp_exp (hf.contMDiff k)]
      exact hf.velocity_ne_zero k _) hU hcU
  exact ⟨G, ⟨h₁, h₂, h₃, h₅⟩, h₄⟩

end Bands

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x} {H₁ H₂ : Set M} {N : ℕ} {T : MultiDiagram N}
  {i j l : Fin N} {ι : T.Surface → M}

/-- **A triangle through a torsion corner keeps the structure.** -/
theorem isGeneratorSpinClass_of_torsion
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) (hH : H₁ ∪ H₂ = univ)
    (hι : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ ι) (hemb : Topology.IsEmbedding ι)
    (hdι : ∀ x, Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) ι x)) (hrange : range ι = H₁ ∩ H₂)
    (hk : T.k = 1) (m : Fin T.k) (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
    (hspan : windingSpan (range (range ∘ T.curve j)) = windingSpan (range (range ∘ T.curve l)))
    {y : T.Generator j l} (hy : y ∈ torsionGenerators T m j l) {p q : Fin T.d → T.Surface}
    (hT : Nonempty (TriangleClass (torus (range ∘ T.curve i)) (torus (range ∘ T.curve j))
      (torus (range ∘ T.curve l)) (SymmetricProductSpace.mk p) y (SymmetricProductSpace.mk q)))
    {s t : Manifold.VectorFieldClass (𝓡 3) M}
    (hp : IsGeneratorSpinClass H₁ H₂ (fun n => ι ∘ T.curve i n) (fun n => ι ∘ T.curve j n)
      (ι (T.w m)) (ι ∘ p) s)
    (hq : IsGeneratorSpinClass H₁ H₂ (fun n => ι ∘ T.curve i n) (fun n => ι ∘ T.curve l n)
      (ι (T.w m)) (ι ∘ q) t) :
    IsGeneratorSpinClass H₁ H₂ (fun n => ι ∘ T.curve i n) (fun n => ι ∘ T.curve l n)
      (ι (T.w m)) (ι ∘ q) s := by
  have hfam := T.isCurveFamily_curve
  have hsm : ∀ n k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => T.curve n k (Circle.exp θ) :=
    fun n k => (T.curve_isSmoothEmbedding n k).contMDiff.comp contMDiff_circleExp
  have hw := T.w_notMem_circle' m
  have hS : _root_.Surface.IsOfType T.Surface T.d 0 0 := by
    have h := T.isOfType
    rwa [show T.genus = T.d by have := T.d_add_one; omega] at h
  -- the numbering of the corner
  obtain ⟨⟨_, ⟨y₀, hy₀, rfl⟩, y₁, hy₁, e₁⟩, rfl⟩ : ∃ y', y' = y := ⟨y, rfl⟩
  obtain ⟨κ, hκ⟩ := (SymmetricProductSpace.mk_eq_mk_iff y₁ y₀).1 e₁
  have hy₂ : ∀ k, y₀ k ∈ range (T.curve l (κ k)) := fun k => hκ ▸ hy₁ (κ k)
  -- bands off a disc about the basepoint
  set z := T.w m
  have hcl : ∀ n, IsClosed (⋃ k, range (T.curve n k)) := fun n => isClosed_iUnion_of_finite
    fun k => (isCompact_range ((hfam n).continuous k)).isClosed
  obtain ⟨r, hr, hrt⟩ := nhds_basis_closedBall.mem_iff.1 (inter_mem
    ((chartAt ℂ z).open_target.mem_nhds (mem_chart_target ℂ z))
    (((chartAt ℂ z).continuousAt_symm (mem_chart_target ℂ z)).preimage_mem_nhds (by
      rw [(chartAt ℂ z).left_inv (mem_chart_source ℂ z)]
      exact ((hcl j).union (hcl l)).isOpen_compl.mem_nhds fun h =>
        h.elim (fun h => (mem_iUnion.1 h).elim (hw j)) fun h => (mem_iUnion.1 h).elim (hw l))))
  set Dz : Set T.Surface := (chartAt ℂ z).symm '' closedBall (chartAt ℂ z z) r
  have hDz : IsClosed Dz := ((isCompact_closedBall _ _).image_of_continuousOn
    ((chartAt ℂ z).continuousOn_symm.mono fun u hu => (hrt hu).1)).isClosed
  have hDo : ∀ u ∈ Dz, u ∉ (⋃ k, range (T.curve j k)) ∪ ⋃ k, range (T.curve l k) := by
    rintro _ ⟨u, hu, rfl⟩
    exact (hrt hu).2
  obtain ⟨Γ, hΓ, hΓU⟩ := exists_isBandFamily (T.curve_isSmoothEmbedding j) (T.curve_disjoint j)
    hDz.isOpen_compl fun k u hu h => hDo u h (Or.inl (mem_iUnion.2 ⟨k, hu⟩))
  obtain ⟨Γ', hΓ', hΓU'⟩ := exists_isBandFamily (T.curve_isSmoothEmbedding l) (T.curve_disjoint l)
    hDz.isOpen_compl fun k u hu h => hDo u h (Or.inr (mem_iUnion.2 ⟨k, hu⟩))
  have hcross := fun {n n'} (h : n ≠ n') => (T.transverse n n' h : CurveFamily.Crosses _ _)
  have hemb' : ∀ n k, Topology.IsEmbedding (T.curve n k) := fun n k =>
    (T.curve_isSmoothEmbedding n k).isEmbedding
  have hcarry := carriesTurns_of_balanced (κ := κ) hι (hfam j) (hfam l) (hcross hjl) (hsm j) (hsm l)
    hΓ hΓ' hy₀ hy₂ hr (fun u hu => (hrt hu).1) (fun k u hu => ⟨hΓU k u hu, hΓU' k u hu⟩)
    (fun k => exists_hasBalancedDomain_first hS T.d_pos (hfam j) (hfam l) (hcross hjl) (hsm j)
      (hsm l) (hw j) (hw l) hy (hemb' j) (hemb' l) hspan _)
    fun k => exists_hasBalancedDomain_second hS T.d_pos (hfam j) (hfam l) (hcross hjl) (hsm j)
      (hsm l) (hw j) (hw l) hy (hemb' j) (hemb' l) hspan _
  -- the second and third family numbered by the corner
  set P : Set T.Surface := ((chartAt ℂ z).symm '' ball (chartAt ℂ z z) r)ᶜ
  have hPc : IsCompact P := ((chartAt ℂ z).symm.isOpen_image_of_subset_source isOpen_ball
    fun u hu => (hrt (ball_subset_closedBall hu)).1).isClosed_compl.isCompact
  have hsubP : ∀ {G : ℝ × ℝ → T.Surface}, (∀ u : ℝ × ℝ, |u.2| < 1 → G u ∈ Dzᶜ) →
      ∀ u : ℝ × ℝ, |u.2| ≤ 1 / 2 → G u ∈ P := fun h u hu h' =>
    h u (hu.trans_lt (by norm_num)) (image_mono ball_subset_closedBall h')
  have hfκ : CurveFamily.IsCurveFamily (T.curve l ∘ κ) :=
    ⟨fun k => (hfam l).injective _, fun k k' h => (hfam l).disjoint (κ.injective.ne h),
      fun k => (hfam l).contMDiff _, fun k => (hfam l).velocity_ne_zero _⟩
  have hgraph : ∀ {c : Fin T.d → Circle → T.Surface} {G : Fin T.d → ℝ × ℝ → T.Surface},
      CurveFamily.IsCurveFamily c → (∀ k, IsBand (G k)) →
      (∀ k u, G k (u, 0) = c k (Circle.exp u)) → GraphCoordinates G (fun _ _ => 0) c :=
    fun hc hG h0 => ⟨hG, hc, fun _ => differentiable_const _, fun _ _ => rfl,
      fun _ _ => by norm_num, fun k u => (h0 k u).symm⟩
  obtain ⟨w, hw', -⟩ := isGeneratorSpinClass_of_range_eq (Equiv.refl _) κ (Equiv.refl _)
    (α' := fun n => ι ∘ T.curve i n) (β' := fun n => ι ∘ (T.curve l ∘ κ) n) (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl) hq
  obtain ⟨q', hq', hs⟩ := exists_isGeneratorSpinClass_of_triangle (q₀ := y₀)
    (y := SymmetricProductSpace.mk q) he hH hι hemb hdι hrange (hfam i) (hfam j) hfκ (hcross hij)
    (fun n n' => hcross hil n (κ n')) (hsm i) (fun n n' =>
      (finite_curves_inter (hfam j) (hfam l) (hcross hjl)).subset (inter_subset_inter
        (subset_iUnion (fun n => range (T.curve j n)) n)
        (subset_iUnion (fun n => range (T.curve l n)) (κ n'))))
    (hgraph (hfam j) hΓ.isBand hΓ.core) (fun _ => rfl)
    (hgraph hfκ (fun k => hΓ'.isBand (κ k)) fun k => hΓ'.core (κ k)) (fun _ => rfl)
    hPc (fun h => h ⟨_, mem_ball_self hr, (chartAt ℂ z).left_inv (mem_chart_source ℂ z)⟩)
    (fun k => hsubP (hΓU k)) (fun k => hsubP (hΓU' (κ k))) hcarry (fun k => ⟨hy₀ k, hy₂ k⟩)
    (fun n n' k u h₁ h₂ h₃ => (eq_empty_iff_forall_notMem.1
      (T.no_triple_point i j l hij hjl hil n n' (κ k))) u ⟨⟨h₁, h₂⟩, h₃⟩) (hw i)
    (by rwa [← comp_assoc, torus_comp_perm]) ⟨w, hw'⟩ rfl hp
  obtain ⟨π, hπ⟩ := (SymmetricProductSpace.mk_eq_mk_iff q' q).1 hq'
  exact isGeneratorSpinClass_of_range_eq (Equiv.refl _) κ.symm π (fun _ => rfl)
    (fun k => by simp) (fun k => by simp [hπ]) hs

end FurtherProofs.FloerNaturality
