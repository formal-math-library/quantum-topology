/-
Diagrams placed at a given side with the basepoint at a given point.
-/
import Canon.Bridge.Proofs.Heegaard.Stable.Isotopy
import Canon.Lemmas.FloerAnalysis.HS.PairData
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.BasedStages
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.SideSystems
import Canon.Lemmas.FloerAnalysis.MOV.Transport
import Canon.Lemmas.Manifold.MovePoints

/-!
# Stages at a side

A side to which flows move the low side of a node of positive genus has two crossing systems on its
frontier, which bound discs on its two sides. An isotopy of the surface moves them off any given
point, and the discs follow. So a diagram is placed at the side with the basepoint at this point.

## Main results

* `FurtherProofs.SideVertex.exists_stage`: the stage.
-/

open Set Function Metric Topology Canon FloerAnalysis FloerAnalysis.MOV
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.SideVertex

variable {M : ClosedOrientedManifold 3} {N : SplittingNode M} {U : Set M.carrier}

/-- Discs follow the isotopy of a surface. -/
theorem exists_disc_of_isotopic {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    {Y : Type*} [TopologicalSpace Y] {e : S → Y} (he : Continuous e) {A : Set Y}
    (hA : ∀ x, e x ∈ A) {c : Circle → S} (hc : Continuous c) {φ : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S}
    (hφ : Manifold.IsSmoothlyIsotopicRefl φ)
    (h : ∃ F : C(closedBall (0 : ℂ) 1, Y), range F ⊆ A ∧
      ∀ (ζ : closedBall (0 : ℂ) 1) (u : Circle), (ζ : ℂ) = u → F ζ = e (c u)) :
    ∃ F : C(closedBall (0 : ℂ) 1, Y), range F ⊆ A ∧
      ∀ (ζ : closedBall (0 : ℂ) 1) (u : Circle), (ζ : ℂ) = u → F ζ = e (φ (c u)) := by
  obtain ⟨Ψ, hΨ, h0, h1⟩ := hφ.exists_family
  have key := exists_disc_of_homotopy (G := fun p : ℝ × Circle => e (Ψ p.1 (c p.2)))
    (he.comp (hΨ.continuous.comp (continuous_fst.prodMk (hc.comp continuous_snd))))
    (fun t _ u => hA _) (by simpa only [h0] using h)
  simpa only [h1] using key

/-- **The two systems of a side**, off a given point of its frontier. -/
theorem exists_systems (hU : IsFlowMovable 3 N.middle.lowSide U) {S : Type} [TopologicalSpace S]
    [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S] [ConnectedSpace S] {e : S → M.carrier}
    (he : IsEmbedding e) (hsm : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ e)
    (himm : ∀ x, Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) e x)) (hr : range e = frontier U)
    (hUo : IsOpen U) (x₀ : S) :
    ∃ a b : Fin N.genus → Circle → S, IsSystem {x₀} a ∧ IsSystem {x₀} b ∧
      HeegaardFloer.CurveFamily.Crosses a b ∧
      (∀ i, ∃ F : C(closedBall (0 : ℂ) 1, M.carrier), range F ⊆ closure U ∧
        ∀ (ζ : closedBall (0 : ℂ) 1) (u : Circle), (ζ : ℂ) = u → F ζ = e (a i u)) ∧
      ∀ i, ∃ F : C(closedBall (0 : ℂ) 1, M.carrier), range F ⊆ Uᶜ ∧
        ∀ (ζ : closedBall (0 : ℂ) 1) (u : Circle), (ζ : ℂ) = u → F ζ = e (b i u) := by
  have := he.t2Space
  obtain ⟨Φ, -, hΦ, hΦc, hΦf⟩ := Bridge.Stable.exists_isIsotopyEnd_of_isFlowMovable hU
  have hback : ∀ {A B : Set M.carrier}, Φ '' A = B → Φ.symm '' B = A := fun h => by
    rw [← h, image_image]
    simp
  -- two systems with discs on the two sides
  obtain ⟨a, b, ha, hb, hab, hda, hdb⟩ := exists_crossingSystems N (e := Φ.symm ∘ e)
    (Φ.symm.toHomeomorph.isEmbedding.comp he) (Φ.symm.contMDiff.comp hsm) (fun x => by
      rw [mfderiv_comp x (Φ.symm.contMDiff.mdifferentiable (by simp) _)
        (hsm.mdifferentiable (by simp) _)]
      refine Injective.comp (g := mfderiv (𝓡 3) (𝓡 3) Φ.symm (e x)) ?_ (himm x)
      rw [← IsLocalDiffeomorphAt.mfderivToContinuousLinearEquiv_coe
        (Φ.symm.isLocalDiffeomorph (e x)) (by simp)]
      exact ((Φ.symm.isLocalDiffeomorph (e x)).mfderivToContinuousLinearEquiv (by simp)).injective)
    (by rw [range_comp, hr, hback hΦf])
  -- a point off them
  have hcl : ∀ {G : Fin N.genus → Circle → S}, IsSystem ∅ G → IsClosed (⋃ i, range (G i)) :=
    fun hG => isClosed_iUnion_of_finite fun i =>
      (isCompact_range (hG.isSmoothEmbedding i).contMDiff.continuous).isClosed
  obtain ⟨y, hya, hyb⟩ := ((dense_compl_iUnion_range
    (Diag.isCurveFamily_of_isSmoothEmbedding ha.isSmoothEmbedding ha.disjoint)).inter_of_isOpen_left
    (dense_compl_iUnion_range
      (Diag.isCurveFamily_of_isSmoothEmbedding hb.isSmoothEmbedding hb.disjoint))
    (hcl ha).isOpen_compl).nonempty
  -- it is moved to the given one
  obtain ⟨φ, hφ, -, -, hφi⟩ := Manifold.exists_diffeomorph_apply_eq_of_isPreconnected
    (I := 𝓘(ℝ, ℂ)) (M := S) isOpen_univ isPreconnected_univ
    (fun _ _ => BoundarylessManifold.isInteriorPoint) (mem_univ y) (mem_univ x₀)
  have hsys : ∀ {G : Fin N.genus → Circle → S}, IsSystem ∅ G → y ∉ ⋃ i, range (G i) →
      IsSystem {x₀} fun i => φ ∘ G i := fun {G} hG hy => by
    have h : IsSystem {y} G := ⟨hG.isSmoothEmbedding, hG.disjoint, fun i =>
      disjoint_singleton_right.2 fun hi => hy (mem_iUnion.2 ⟨i, hi⟩), hG.isPreconnected_compl⟩
    simpa only [image_singleton, hφ] using h.map φ
  have hdisc : ∀ {A B : Set M.carrier} {c : Circle → S}, Φ '' A = B → (∀ x, e x ∈ B) →
      Continuous c →
      (∃ F : C(closedBall (0 : ℂ) 1, M.carrier), range F ⊆ A ∧
        ∀ (ζ : closedBall (0 : ℂ) 1) (u : Circle), (ζ : ℂ) = u → F ζ = (Φ.symm ∘ e) (c u)) →
      ∃ F : C(closedBall (0 : ℂ) 1, M.carrier), range F ⊆ B ∧
        ∀ (ζ : closedBall (0 : ℂ) 1) (u : Circle), (ζ : ℂ) = u → F ζ = e (φ (c u)) := by
    rintro A B c rfl heB hc ⟨F, hF, hFc⟩
    refine exists_disc_of_isotopic he.continuous heB hc hφi
      ⟨⟨Φ ∘ F, Φ.continuous.comp F.continuous⟩, ?_, fun ζ u h => ?_⟩
    · rintro _ ⟨ζ, rfl⟩
      exact mem_image_of_mem Φ (hF (mem_range_self ζ))
    · show Φ (F ζ) = _
      rw [hFc ζ u h, comp_apply, Φ.apply_symm_apply]
  have hfr : ∀ x, e x ∈ frontier U := fun x => hr ▸ mem_range_self x
  refine ⟨fun i => φ ∘ a i, fun i => φ ∘ b i, hsys ha hya, hsys hb hyb,
    crosses_comp φ (fun i => (ha.isSmoothEmbedding i).contMDiff)
      (fun i => (hb.isSmoothEmbedding i).contMDiff) hab, fun i =>
    hdisc hΦc (fun x => frontier_subset_closure (hfr x))
      (ha.isSmoothEmbedding i).contMDiff.continuous (hda i), fun i =>
    hdisc ((image_compl_eq (f := Φ) Φ.bijective).trans (congrArg compl hΦ))
      (fun x => (hUo.frontier_eq ▸ hfr x).2)
      (hb.isSmoothEmbedding i).contMDiff.continuous (hdb i)⟩

/-- **Diagrams at a side.** A side to which flows move the low side of a node of positive genus
carries a diagram with the basepoint at any given point of its frontier. -/
theorem exists_stage (hU : IsFlowMovable 3 N.middle.lowSide U) (hUo : IsOpen U) (hg : 0 < N.genus)
    {w : M.carrier} (hw : w ∈ frontier U) : ∃ A : Stage M, A.side = U ∧ A.IsAtPoint w := by
  obtain ⟨S, _, _, _, _, e, hS, he, hsm, himm, hr, hor⟩ := exists_surface hU
  have := hS.compactSpace
  have := hS.connectedSpace
  obtain ⟨x₀, rfl⟩ := hr.ge hw
  obtain ⟨a, b, ha, hb, hab, hda, hdb⟩ := exists_systems hU he hsm himm hr hUo x₀
  have hoff : ∀ {c : Fin N.genus → Circle → S}, IsSystem {x₀} c → x₀ ∉ ⋃ i, range (c i) :=
    fun h hm => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 hm
      exact disjoint_left.1 (h.disjoint_avoid i) hi rfl
  have hcomp : ∀ {c : Fin N.genus → Circle → S}, IsSystem {x₀} c →
      ∀ p ∉ ⋃ i, range (c i), ∃! j : Fin 1,
        (fun _ => x₀) j ∈ connectedComponentIn (⋃ i, range (c i))ᶜ p := fun h p hp =>
    ⟨0, h.isPreconnected_compl.subset_connectedComponentIn hp subset_rfl (hoff h),
      fun j _ => Subsingleton.elim j 0⟩
  let D : PointedDiagram :=
    { genus := N.genus
      k := 1
      d := N.genus
      d_add_one := rfl
      d_pos := hg
      Surface := S
      isOfType := hS
      lower := a
      upper := b
      w := fun _ => x₀
      lower_isSmoothEmbedding := ha.isSmoothEmbedding
      upper_isSmoothEmbedding := hb.isSmoothEmbedding
      lower_disjoint := ha.disjoint
      upper_disjoint := hb.disjoint
      transverse := hab
      w_injective := fun i j _ => Subsingleton.elim i j
      w_notMem := fun _ hm => hm.elim (hoff ha) (hoff hb)
      lower_component := hcomp ha
      upper_component := hcomp hb }
  refine ⟨⟨D, rfl, U, hUo, e, he, hsm, himm, hr, hor, fun i => ?_, fun i => ?_⟩, rfl, ?_⟩
  · simpa only [sdiff_empty] using hda i
  · simpa only [sdiff_empty] using hdb i
  · show e '' range (fun _ : Fin 1 => x₀) = {e x₀}
    rw [range_const, image_singleton]

end FurtherProofs.SideVertex

end
