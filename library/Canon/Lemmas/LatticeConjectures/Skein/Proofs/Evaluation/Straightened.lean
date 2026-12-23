/-
Straightened figures of space.
-/
import Canon.Bridge.Proofs.CGP.Exists.FromStep
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Evaluation.Figure
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Evaluation.Pullback
import Canon.Bridge.Proofs.CGP.Exists.LoosePath
import Canon.Other.Proofs.Lemmas.Manifold.RibbonGraph.CarriedIsotopy
import Canon.Skein.Module.RibbonCoefficients

/-!
# Straightened figures of space

A closed diagram straightens a figure of space when a motion of space from the identity carries
the figure onto the diagram. Two diagrams that straighten one figure are deformable into each
other, and so are the diagrams that straighten the ends of a loose family.

## Main definitions

* `LatticeConjectures.Skein.IsSpaceMotion`: a motion of space from the identity.
* `LatticeConjectures.Skein.endMap`: the last map of a motion.
* `LatticeConjectures.Skein.IsStraightened`: a diagram straightens a figure.

## Main results

* `LatticeConjectures.Skein.IsStraightened.isDeformableTo`: two diagrams that straighten one
  figure are deformable into each other.
* `LatticeConjectures.Skein.exists_isStraightened_family`: so are those at the ends of a family.
-/

open CategoryTheory MonoidalCategory Set Function RibbonGraphB RibbonGraphB.Exists
open scoped ContDiff Manifold Topology

universe v u

noncomputable section

namespace LatticeConjectures.Skein

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- A smooth family of injective maps of space with positive Jacobian that starts at the
identity. -/
structure IsSpaceMotion (Θ : ℝ × ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ Θ
  injective : ∀ t, Function.Injective fun x => Θ (t, x)
  det_pos : ∀ t x, 0 < det3 (fderiv ℝ (fun x => Θ (t, x)) x (1, 0, 0))
    (fderiv ℝ (fun x => Θ (t, x)) x (0, 1, 0)) (fderiv ℝ (fun x => Θ (t, x)) x (0, 0, 1))
  eq_id : ∀ x, Θ (0, x) = x

/-- The last map of a motion. -/
def endMap (Θ : ℝ × ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (x : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  Θ (1, x)

/-- A closed diagram straightens a figure of space: a motion of space carries the figure onto
the diagram. -/
def IsStraightened (D : Diagram (Boundary.empty : Boundary C) Boundary.empty)
    (F : ManifoldFigure C 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ)) : Prop :=
  ∃ Θ, IsSpaceMotion Θ ∧ D.support ⊆ endMap Θ '' univ ∧
    Figure.image 𝓘(ℝ, ℝ × ℝ × ℝ) (invFunOn (endMap Θ) univ) D.figure = F

variable {Θ : ℝ × ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}

/-- Every map of a motion is smooth. -/
theorem IsSpaceMotion.contDiff_slice (h : IsSpaceMotion Θ) (t : ℝ) :
    ContDiff ℝ ∞ fun x => Θ (t, x) :=
  h.contDiff.comp (contDiff_const.prodMk contDiff_id)

/-- The identity is a chart of space. -/
theorem isSpaceChart_id :
    IsSpaceChart spaceManifoldOrientation (id : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) univ :=
  ⟨isOpen_univ, contMDiffOn_id, injOn_id _, fun p _ => Manifold.Orientation.preservesAt_id _ p⟩

/-- The inverse of the last map of a motion is a chart. -/
theorem IsSpaceMotion.isSpaceChart (h : IsSpaceMotion Θ) :
    IsSpaceChart spaceManifoldOrientation (invFunOn (endMap Θ) univ) (endMap Θ '' univ) :=
  isSpaceChart_id.comp_invFunOn (h.contDiff_slice 1).contDiffOn (h.injective 1).injOn
    fun x _ => h.det_pos 1 x

/-- **A motion that straightens loose data.** -/
theorem exists_motion {S : Shape C} (h : S.IsLoose) :
    ∃ Θ, IsSpaceMotion Θ ∧ (∀ c, IsUpright fun q => endMap Θ (S.plaque c q)) ∧
      range (endMap Θ) ⊆ openCube := by
  obtain ⟨G, hG, hup, -⟩ := exists_uprightMove (κ := fun c p => S.plaque c p.2)
    (fun c => (h.plaque_contDiff c).comp contDiff_snd) (fun c _ _ => h.plaque_immersion c)
    fun _ _ c c' q hq q' hq' => h.plaque_injective c c' q hq q' hq'
  set l := Real.smoothTransition with hl
  have hlm : ∀ t, l t ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩
  have one : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hd : ∀ t x v, fderiv ℝ (fun x => squashSpace (l t) (G (l t) 0 x)) x v =
      fderiv ℝ (squashSpace (l t)) (G (l t) 0 x) (fderiv ℝ (G (l t) 0) x v) := fun t x v => by
    rw [fderiv_fun_comp x ((contDiff_squash _).differentiable (by simp) _)
      (hG.differentiableAt _ 0 x)]
    rfl
  have hsq : ∀ t, Function.Injective (squashSpace (l t)) := fun t x y hxy => by
    simp only [squashSpace, Prod.mk.injEq] at hxy
    exact Prod.ext ((strictMono_squashCoord (hlm t)).injective hxy.1)
      (Prod.ext ((strictMono_squashCoord (hlm t)).injective hxy.2.1)
        ((strictMono_squashCoord (hlm t)).injective hxy.2.2))
  have hl1 : l 1 = 1 := Real.smoothTransition.one
  have hend : endMap (fun p => squashSpace (l p.1) (G (l p.1) 0 p.2)) =
      fun x => squashSpace 1 (G 1 0 x) := by
    funext x
    simp only [endMap, hl1]
  refine ⟨fun p => squashSpace (l p.1) (G (l p.1) 0 p.2), ⟨?_, fun t => (hsq t).comp
    (hG.injective (l t) 0), fun t x => ?_, fun x => ?_⟩, fun c q hq => ?_, ?_⟩
  · exact contDiff_squashSpace (Real.smoothTransition.contDiff.comp contDiff_fst)
      (hG.contDiff.comp ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk
        (contDiff_const.prodMk contDiff_snd)))
  · rw [hd, hd, hd, det3_map]
    exact mul_pos (fderiv_squashSpace (hlm t) _).1 (hG.det3_pos _ 0 x)
  · simp [l, Real.smoothTransition.zero, squashSpace, squashCoord, hG.eq_id]
  · rw [hend, fderiv_fun_comp (f := fun q => G 1 0 (S.plaque c q)) q
      ((contDiff_squash 1).differentiable (by simp) _)
      ((hG.differentiableAt 1 0 _).comp q ((h.plaque_contDiff c).differentiable (by simp) q))]
    exact (fderiv_squashSpace one _).2 _ (hup c 0 (left_mem_Icc.2 zero_le_one) q hq)
  · rw [hend]
    rintro _ ⟨x, rfl⟩
    exact squashSpace_mem_openCube one (.inr rfl)

/-- A motion that carries loose data onto the data of a diagram straightens their figure. -/
theorem IsSpaceMotion.isStraightened (hΘ : IsSpaceMotion Θ) {S : Shape C} (hS : S.IsLoose)
    {D : Diagram (Boundary.empty : Boundary C) Boundary.empty}
    (hD : D.shape = S.move (endMap Θ)) :
    IsStraightened D (Figure.image 𝓘(ℝ, ℝ × ℝ × ℝ) id (shapeFigure S)) := by
  refine ⟨Θ, hΘ, ?_, ?_⟩
  · rw [← shapePoints_shape, hD, shapePoints_move]
    exact image_mono (subset_univ _)
  · rw [← shapeFigure_shape, hD]
    exact image_shapeFigure_move isSpaceChart_id hS (subset_univ _)
      (hΘ.contDiff_slice 1).contDiffOn (hΘ.injective 1).injOn fun x _ => hΘ.det_pos 1 x

/-- A motion is a path of loose data. -/
theorem IsSpaceMotion.loosePath (hΘ : IsSpaceMotion Θ) {Γ : RibbonGraphB} {col : Γ.Colouring C}
    {d : Data Γ} (hd : (d.shape col).IsLoose) :
    LoosePath col d ⟨fun r s => endMap Θ (d.strand r s),
      fun r s => fderiv ℝ (endMap Θ) (d.strand r s) (d.framing r s),
      fun c q => endMap Θ (d.plaque c q)⟩ := by
  refine ⟨fun r p => Θ (p.1, d.strand r p.2),
    fun r p => fderiv ℝ Θ (p.1, d.strand r p.2) (0, d.framing r p.2),
    fun c p => Θ (p.1, d.plaque c p.2),
    fun r => hΘ.contDiff.comp (contDiff_fst.prodMk ((hd.strand_contDiff r).comp contDiff_snd)),
    fun r => ((hΘ.contDiff.fderiv_right (m := ∞) (by simp)).comp
      (contDiff_fst.prodMk ((hd.strand_contDiff r).comp contDiff_snd))).clm_apply
        (contDiff_const.prodMk ((hd.framing_contDiff r).comp contDiff_snd)),
    fun c => hΘ.contDiff.comp (contDiff_fst.prodMk ((hd.plaque_contDiff c).comp contDiff_snd)),
    fun t _ => ?_, ?_, ?_⟩
  · have h := hd.move (hΘ.contDiff_slice t) (hΘ.injective t) (hΘ.det_pos t)
    simp only [Shape.move, fderiv_space_slice hΘ.contDiff] at h
    exact h
  · refine ⟨fun r s _ => hΘ.eq_id _, fun r s _ => ?_, fun c q _ => hΘ.eq_id _⟩
    change fderiv ℝ Θ (0, d.strand r s) (0, d.framing r s) = _
    rw [← fderiv_space_slice hΘ.contDiff,
      show (fun x => Θ (0, x)) = id from funext hΘ.eq_id, fderiv_id]
    rfl
  · exact ⟨fun r s _ => rfl, fun r s _ => (fderiv_space_slice hΘ.contDiff 1 _ _).symm,
      fun c q _ => rfl⟩

/-- The diagrams that straighten the ends of a loose family are deformable into each other. -/
theorem exists_isStraightened_family (F : LooseFamily C) :
    ∃ D₀ D₁ : Diagram (Boundary.empty : Boundary C) Boundary.empty,
      IsStraightened D₀ (Figure.image 𝓘(ℝ, ℝ × ℝ × ℝ) id (shapeFigure (F.shapeAt 0))) ∧
      IsStraightened D₁ (Figure.image 𝓘(ℝ, ℝ × ℝ × ℝ) id (shapeFigure (F.shapeAt 1))) ∧
      D₀.IsDeformableTo D₁ := by
  have h0 := F.isLoose 0 (left_mem_Icc.2 zero_le_one)
  have h1 := F.isLoose 1 (right_mem_Icc.2 zero_le_one)
  obtain ⟨Θ₀, hΘ₀, hup₀, hc₀⟩ := exists_motion h0
  obtain ⟨Θ₁, hΘ₁, hup₁, hc₁⟩ := exists_motion h1
  set D₀ := (h0.move (hΘ₀.contDiff_slice 1) (hΘ₀.injective 1) (hΘ₀.det_pos 1)).toDiagram hup₀
    (fun r s _ => hc₀ (mem_range_self _)) fun c q _ => hc₀ (mem_range_self _) with hD₀
  set D₁ := (h1.move (hΘ₁.contDiff_slice 1) (hΘ₁.injective 1) (hΘ₁.det_pos 1)).toDiagram hup₁
    (fun r s _ => hc₁ (mem_range_self _)) fun c q _ => hc₁ (mem_range_self _) with hD₁
  refine ⟨D₀, D₁, hΘ₀.isStraightened h0 rfl, hΘ₁.isStraightened h1 rfl, ?_⟩
  set e₀ : Data F.graph := sliceData F.strand F.framing F.plaque 0
  set e₁ : Data F.graph := sliceData F.strand F.framing F.plaque 1
  have hmid : LoosePath F.colouring e₀ e₁ :=
    ⟨F.strand, F.framing, F.plaque, F.strand_contDiff, F.framing_contDiff, F.plaque_contDiff,
      F.isLoose, EqDom.refl _, EqDom.refl _⟩
  have hpath : LoosePath D₀.colouring ⟨D₀.strand, D₀.framing, D₀.plaque⟩
      ⟨D₁.strand, D₁.framing, D₁.plaque⟩ :=
    ((hΘ₀.loosePath (d := e₀) h0).symm.trans hmid).trans (hΘ₁.loosePath (d := e₁) h1)
  exact hpath.isDeformableTo (D' := D₁) (Equiv.refl _) (Equiv.refl _) (fun _ => rfl)
    (fun _ => rfl) (fun r s _ => by dsimp only; congr 1; exact (dirParam_dirParam _ _).symm)
    (fun r s _ => by dsimp only; congr 1; exact (dirParam_dirParam _ _).symm)
    fun c => eqOn_refl _ _

section Uniqueness

variable {κ : Type*} {Coupon : List (Canon.TangleEnd κ) → List (Canon.TangleEnd κ) → Type*}
  {D : Diagram (Boundary.empty : Boundary C) Boundary.empty}

/-- The chart of a motion embeds its domain. -/
theorem IsSpaceMotion.isEmbeddingOn (h : IsSpaceMotion Θ) :
    IsEmbeddingOn 𝓘(ℝ, ℝ × ℝ × ℝ) (invFunOn (endMap Θ) univ) (endMap Θ '' univ) :=
  ⟨h.isSpaceChart.isOpen, h.isSpaceChart.contMDiffOn, h.isSpaceChart.injOn,
    fun _ hp => (h.isSpaceChart.bijective_mfderiv hp).injective⟩

/-- A field of vectors along a curve carried by a motion is smooth. -/
theorem IsSpaceMotion.contMDiffOn_movedBand (h : IsSpaceMotion Θ)
    {ψ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {U : Set (ℝ × ℝ × ℝ)} (hU : IsOpen U)
    (hψ : ContDiffOn ℝ ∞ ψ U) {x w : ℝ → ℝ × ℝ × ℝ} (hx : ContDiff ℝ ∞ x)
    (hw : ContDiff ℝ ∞ w) {J : Set ℝ} (hJ : ∀ t ∈ J, x t ∈ U) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ).tangent ∞
      (fun p : ℝ × ℝ => (⟨Θ (p.1, ψ (x p.2)),
        fderiv ℝ (fun y => Θ (p.1, y)) (ψ (x p.2)) (fderiv ℝ ψ (x p.2) (w p.2))⟩ :
          TangentBundle 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ))) (univ ×ˢ J) := by
  have hmaps : MapsTo (fun p : ℝ × ℝ => x p.2) (univ ×ˢ J) U := fun p hp => hJ p.2 hp.2
  have hy : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => ψ (x p.2)) (univ ×ˢ J) :=
    hψ.comp (hx.comp contDiff_snd).contDiffOn hmaps
  have hv : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => fderiv ℝ ψ (x p.2) (w p.2)) (univ ×ˢ J) :=
    ((hψ.fderiv_of_isOpen hU (by simp)).comp (hx.comp contDiff_snd).contDiffOn
      hmaps).clm_apply (hw.comp contDiff_snd).contDiffOn
  have h1 : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => Θ (p.1, ψ (x p.2))) (univ ×ˢ J) :=
    h.contDiff.comp_contDiffOn (contDiff_fst.contDiffOn.prodMk hy)
  have h2 : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ =>
      fderiv ℝ Θ (p.1, ψ (x p.2)) (0, fderiv ℝ ψ (x p.2) (w p.2))) (univ ×ˢ J) :=
    (((h.contDiff.fderiv_right (m := ∞) (by simp))).comp_contDiffOn
      (contDiff_fst.contDiffOn.prodMk hy)).clm_apply (contDiffOn_const.prodMk hv)
  have h3 := h1.contMDiffOn.prodMk h2.contMDiffOn
  rw [chartedSpaceSelf_prod] at h3
  refine (contMDiff_tangentBundleModelSpaceHomeomorph_symm.comp_contMDiffOn h3).congr
    fun p _ => ?_
  simp only [fderiv_space_slice h.contDiff]
  rfl

/-- **The graph of a diagram moved back along a motion is one step of isotopy from the graph of
the diagram.** -/
theorem IsSpaceMotion.isotopyStep (h : IsSpaceMotion Θ) (R : D.Realisation)
    (Λ : D.graph.Labelling κ Coupon) (hU : D.support ⊆ endMap Θ '' univ)
    (hid : IsEmbeddingOn 𝓘(ℝ, ℝ × ℝ × ℝ) (id : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) univ) :
    Canon.ClosedEmbeddedRibbonGraph.IsotopyStep
      (R.embedded Λ h.isEmbeddingOn hU D.not_isFree_empty)
      (R.embedded Λ hid (subset_univ _) D.not_isFree_empty) := by
  set ψ := invFunOn (endMap Θ) univ with hψ
  set U := endMap Θ '' univ
  have hE := h.isEmbeddingOn
  have hψs : ContDiffOn ℝ ∞ ψ U := hE.smooth.contDiffOn
  have hend : ∀ y ∈ U, Θ (1, ψ y) = y := fun y hy => invFunOn_eq hy
  let band : Fin D.graph.ribbons → ℝ × ℝ → TangentBundle 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ) := fun r p =>
    ⟨Θ (p.1, ψ (D.strand r (dirParam (D.graph.dir r) p.2))),
      fderiv ℝ (fun x => Θ (p.1, x)) (ψ (D.strand r (dirParam (D.graph.dir r) p.2)))
        (fderiv ℝ ψ (D.strand r (dirParam (D.graph.dir r) p.2))
          (R.side r (dirParam (D.graph.dir r) p.2)))⟩
  have hband : ∀ r (J : Set ℝ), (∀ t ∈ J, D.strand r (dirParam (D.graph.dir r) t) ∈ U) →
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ).tangent ∞ (band r) (univ ×ˢ J) :=
    fun r J hJ => h.contMDiffOn_movedBand hE.isOpen hψs
      ((D.strand_contDiff r).comp (contDiff_dirParam _))
      ((R.side_contDiff r).comp (contDiff_dirParam _)) hJ
  have hcoupon : ∀ c, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞
      fun p : ℝ × ℝ × ℝ => Θ (p.1, R.coupon hE hU c p.2) := fun c =>
    (h.contDiff.comp (contDiff_fst.prodMk
      ((R.contMDiff_coupon hE hU c).contDiff.comp contDiff_snd))).contMDiff
  -- the stages
  have hstage : ∀ s, IsEmbeddingOn 𝓘(ℝ, ℝ × ℝ × ℝ) (fun y => Θ (s, ψ y)) U := fun s => by
    refine ⟨hE.isOpen, ((h.contDiff_slice s).comp_contDiffOn hψs).contMDiffOn,
      (h.injective s).comp_injOn hE.injOn, fun p hp => ?_⟩
    rw [mfderiv_eq_fderiv, fderiv_fun_comp p ((h.contDiff_slice s).differentiable (by simp) _)
      ((hψs.contDiffAt (hE.isOpen.mem_nhds hp)).differentiableAt (by simp))]
    have h2 := hE.immersed p hp
    rw [mfderiv_eq_fderiv] at h2
    exact (injective_of_det3_pos _ (h.det_pos s _)).comp h2
  have hbandS : ∀ s r t, D.strand r (dirParam (D.graph.dir r) t) ∈ U →
      R.band 𝓘(ℝ, ℝ × ℝ × ℝ) (fun y => Θ (s, ψ y)) r t = band r (s, t) := by
    intro s r t ht
    refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
    change mfderiv _ _ (fun y => Θ (s, ψ y)) _ _ = _
    rw [mfderiv_eq_fderiv, fderiv_fun_comp _ ((h.contDiff_slice s).differentiable (by simp) _)
      ((hψs.contDiffAt (hE.isOpen.mem_nhds ht)).differentiableAt (by simp))]
    rfl
  have hloopU : ∀ i t, D.strand (Diagram.Realisation.loopIndex D i).1
      (dirParam (D.graph.dir (Diagram.Realisation.loopIndex D i).1) t) ∈ U := fun i t =>
    hU (D.strand_mem_support_or _ (Or.inl (Diagram.Realisation.loopIndex D i).2))
  have hedgeU : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, D.strand (Diagram.Realisation.edgeIndex D i).1
      (dirParam (D.graph.dir (Diagram.Realisation.edgeIndex D i).1) t) ∈ U := fun i t ht =>
    hU (D.strand_mem_support_or _ (Or.inr (dirParam_mem_Icc ht)))
  have hband0 : ∀ r t, D.strand r (dirParam (D.graph.dir r) t) ∈ U →
      band r (0, t) = R.band 𝓘(ℝ, ℝ × ℝ × ℝ) ψ r t := fun r t ht => by
    refine Bundle.TotalSpace.ext (h.eq_id _) (heq_of_eq ?_)
    change fderiv ℝ (fun x => Θ (0, x)) _ _ = mfderiv _ _ ψ _ _
    rw [mfderiv_eq_fderiv, show (fun x => Θ (0, x)) = id from funext h.eq_id, fderiv_id]
    rfl
  have hband1 : ∀ r t, D.strand r (dirParam (D.graph.dir r) t) ∈ U →
      R.band 𝓘(ℝ, ℝ × ℝ × ℝ) id r t = band r (1, t) := fun r t ht => by
    refine Bundle.TotalSpace.ext (hend _ ht).symm (heq_of_eq ?_)
    change mfderiv _ _ id _ _ = fderiv ℝ (fun x => Θ (1, x)) _ _
    have e : (fun y => Θ (1, ψ y)) =ᶠ[𝓝 (D.strand r (dirParam (D.graph.dir r) t))] id :=
      Filter.eventually_of_mem (hE.isOpen.mem_nhds ht) hend
    rw [mfderiv_eq_fderiv, ← e.fderiv_eq,
      fderiv_fun_comp _ ((h.contDiff_slice 1).differentiable (by simp) _)
        ((hψs.contDiffAt (hE.isOpen.mem_nhds ht)).differentiableAt (by simp))]
    rfl
  refine ⟨fun i => band (Diagram.Realisation.loopIndex D i).1,
    fun i => band (Diagram.Realisation.edgeIndex D i).1,
    fun c p => Θ (p.1, R.coupon hE hU c p.2),
    fun i => contMDiffOn_univ.1 (by
      have := hband _ univ fun t _ => hloopU i t
      rwa [univ_prod_univ] at this),
    fun i => hband _ _ (hedgeU i), hcoupon, fun s => ?_, fun i t => ?_, fun i t ht => ?_,
    fun c p hp => ?_, ?_⟩
  · exact ⟨R.embedded Λ (hstage s) hU D.not_isFree_empty, Equiv.refl _, Equiv.refl _,
      Equiv.refl _, fun _ => rfl, fun _ => rfl, fun _ => rfl,
      fun i t => hbandS s _ t (hloopU i t), fun i t ht => hbandS s _ t (hedgeU i t ht),
      fun c p hp => by
        have hq := (Icc_prod_eq (0 : ℝ × ℝ) 1).subset hp
        change R.coupon (hstage s) hU c p = Θ (s, R.coupon hE hU c p)
        rw [R.coupon_eq _ _ c hq, R.coupon_eq _ _ c hq]⟩
  · exact hband0 _ t (hloopU i t)
  · exact hband0 _ t (hedgeU i t ht)
  · exact h.eq_id _
  · exact ⟨Equiv.refl _, Equiv.refl _, Equiv.refl _, fun _ => rfl, fun _ => rfl, fun _ => rfl,
      fun i t => hband1 _ t (hloopU i t), fun i t ht => hband1 _ t (hedgeU i t ht),
      fun c p hp => by
        have hq := (Icc_prod_eq (0 : ℝ × ℝ) 1).subset hp
        change R.coupon hid (subset_univ _) c p = Θ (1, R.coupon hE hU c p)
        rw [R.coupon_eq _ _ c hq, R.coupon_eq _ _ c hq]
        exact (hend _ (hU (Or.inr (mem_iUnion.2 ⟨c, mem_image_of_mem _
          ((bijOn_shear (R.isSquareShear.contDiff c) (R.isSquareShear.side c)
            (R.isSquareShear.pos c)).mapsTo hq)⟩)))).symm⟩

end Uniqueness

/-- **Two diagrams that straighten one figure are deformable into each other.** -/
theorem IsStraightened.isDeformableTo
    {D D' : Diagram (Boundary.empty : Boundary C) Boundary.empty}
    {F : ManifoldFigure C 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ)} (hD : IsStraightened D F)
    (hD' : IsStraightened D' F) : D.IsDeformableTo D' := by
  obtain ⟨Θ, hΘ, hU, hF⟩ := hD
  obtain ⟨Θ', hΘ', hU', hF'⟩ := hD'
  obtain ⟨R⟩ := D.exists_realisation
  obtain ⟨R'⟩ := D'.exists_realisation
  have hid := Exists.isEmbeddingOn_linear (ContinuousLinearEquiv.refl ℝ (ℝ × ℝ × ℝ))
  have hc := Diagram.Realisation.isCarriedBy_of_image_eq (D := D') (D' := D)
    (Λ := arrowLabelling D') (Λ' := arrowLabelling D) id (fun _ => rfl) (fun _ => rfl)
    (fun c c' hl ha => ?_) R R' hΘ.isEmbeddingOn hU D.not_isFree_empty
    hΘ.isSpaceChart.preservesAt hΘ'.isEmbeddingOn hU' D'.not_isFree_empty
    hΘ'.isSpaceChart.preservesAt (hF.trans hF'.symm)
  · refine Exists.isDeformableTo_of_isIsotopic R R' (arrowLabelling D) (arrowLabelling D')
      (fun _ _ h => h) (fun c c' h => congrArg (fun l => l.2.2) h)
      (ContinuousLinearEquiv.refl ℝ (ℝ × ℝ × ℝ)) ?_
    exact ((Relation.EqvGen.rel _ _ (hΘ.isotopyStep R (arrowLabelling D) hU hid)).symm.trans _ _ _
      hc.isIsotopic).trans _ _ _
        (Relation.EqvGen.rel _ _ (hΘ'.isotopyStep R' (arrowLabelling D') hU' hid))
  · have hf := hl false
    have ht := hl true
    simp only [Bool.not_false, Bool.not_true] at hf ht
    simp only [arrowLabelling]
    rw [hf, ht, ha]

end LatticeConjectures.Skein
