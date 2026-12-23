/-
The map to the split model of a long neck at the outer tuples.
-/
import Canon.Lemmas.Manifold.LocalDiffeomorphChart
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Stab.NeckGeometry
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Stab.NeckHolomorphic
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Stab.ThetaPath
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Stab.ThetaSets

/-!
# The map at the outer tuples

A tuple of points outside the annulus of the cut-off and a point of the torus near the cross go to
their images in the model.  This is smooth both ways and carries the path of the disjoint union to
a path on the model that is there the product.

## Main results

* `FloerAnalysis.Stab.IsShrunkCoordinate.exists_outerMap`: the map.
-/

open Set Metric Topology Filter SymmetricProductSpace HeegaardFloer
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.Stab

open _root_.FloerAnalysis _root_.FloerAnalysis.Stab
open FurtherProofs.RationalSurgery
open PairBlend

/-- The torus as a piece of its disjoint union with a surface. -/
def sumNew (X : Type*) [TopologicalSpace X] : OpenPartialHomeomorph AngleTorus (X ⊕ AngleTorus) :=
  have : Nonempty AngleTorus := ⟨torusCenter⟩
  (IsOpenEmbedding.inr (X := X) (Y := AngleTorus)).toOpenPartialHomeomorph Sum.inr

/-- It is defined on the whole torus, onto the second summand. -/
theorem sumNew_spec (X : Type*) [TopologicalSpace X] :
    ⇑(sumNew X) = Sum.inr ∧ (sumNew X).source = univ ∧ (sumNew X).target = range Sum.inr :=
  have : Nonempty AngleTorus := ⟨torusCenter⟩
  ⟨rfl, IsOpenEmbedding.toOpenPartialHomeomorph_source _ IsOpenEmbedding.inr,
    IsOpenEmbedding.toOpenPartialHomeomorph_target _ IsOpenEmbedding.inr⟩

/-- It is holomorphic both ways. -/
theorem contMDiffOn_sumNew (X : Type*) [TopologicalSpace X] [ChartedSpace ℂ X] :
    ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω (sumNew X) (sumNew X).source ∧
      ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω (sumNew X).symm (sumNew X).target := by
  refine ⟨(ContMDiff.inr (I := 𝓘(ℂ)) (M := X) (M' := AngleTorus)).contMDiffOn, ?_⟩
  refine ((ContMDiff.sumElim (I := 𝓘(ℂ)) (M := X) (M' := AngleTorus)
    (contMDiff_const (c := torusCenter)) contMDiff_id).contMDiffOn).congr fun z hz => ?_
  rw [(sumNew_spec X).2.2] at hz
  obtain ⟨y, rfl⟩ := hz
  exact (sumNew X).left_inv ((sumNew_spec X).2.1 ▸ mem_univ y)

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
  [Nonempty X] {c c₀ : BoundaryCoordinates X 1} {d : ℕ} {r l : ℝ}

/-- A tuple of the surface and a point of the torus as a tuple of the disjoint union, on the outer
tuples and the points near the cross. -/
theorem exists_sumOuterChart (ht : (c₀.coord 0).target = ball 0 4) (hr : 2 * r < 4) :
    ∃ G : OpenPartialHomeomorph (SymmetricProductSpace X d × AngleTorus)
        (SymmetricProductSpace (X ⊕ AngleTorus) (d + 1)),
      G.source = outerTuples c₀ r ×ˢ crossNbhd 1 ∧ (∀ p, G p = sumTuple p.1 p.2) ∧
      ContMDiffOn ((𝓘(ℝ, Fin d → ℂ)).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin (d + 1) → ℂ) ∞ G G.source ∧
      ContMDiffOn 𝓘(ℝ, Fin (d + 1) → ℂ) ((𝓘(ℝ, Fin d → ℂ)).prod 𝓘(ℝ, ℂ)) ∞ G.symm G.target ∧
      ∀ (J : ℝ → ∀ x : SymmetricProductSpace X d,
          TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x) (s : ℝ),
        (∀ x, Scaling.scaleToI 1 (Scaling.modelMap (J s x)) = J s x) →
        ∀ p ∈ G.source, ∀ (v : Fin d → ℂ) (b : ℂ),
          sumPath J s (G p)
              (mfderiv ((𝓘(ℝ, Fin d → ℂ)).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin (d + 1) → ℂ) G p
                ((v, b) : (Fin d → ℂ) × ℂ)) =
            mfderiv ((𝓘(ℝ, Fin d → ℂ)).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin (d + 1) → ℂ) G p
              ((J s p.1 v, Complex.I * b) : (Fin d → ℂ) × ℂ) := by
  obtain ⟨hs, hs'⟩ := contMDiffOn_sumOld X
  obtain ⟨hn, hn'⟩ := contMDiffOn_sumNew X
  set P := (OpenPartialHomeomorph.refl (SymmetricProductSpace X d)).prod (sumNew X) with hP
  set Z := splitChart (d := d) (sumOld X) (isOpen_range_sumInr X) (disjoint_sumOld X) with hZ
  have hA : IsOpen ((outerTuples (d := d) c₀ r) ×ˢ crossNbhd 1) :=
    (isOpen_outerTuples ht hr).prod (isOpen_crossNbhd 1)
  set G := (P.trans Z).restrOpen _ hA with hG
  have hmem : ∀ p : SymmetricProductSpace X d × AngleTorus, (p.1, Sum.inr p.2) ∈ Z.source :=
    fun p => (mem_splitChart_source _ _ _).2 ⟨fun a _ => mem_sumOld_source a, p.2, rfl⟩
  have hsrc : G.source = outerTuples c₀ r ×ˢ crossNbhd 1 := by
    rw [hG, OpenPartialHomeomorph.restrOpen_source, inter_eq_right]
    exact fun p _ => ⟨⟨mem_univ _, (sumNew_spec X).2.1 ▸ mem_univ _⟩, hmem p⟩
  have hval : ∀ p, G p = sumTuple p.1 p.2 := fun _ => rfl
  have hP1 : ContMDiff ((𝓘(ℝ, Fin d → ℂ)).prod 𝓘(ℝ, ℂ)) ((𝓘(ℝ, Fin d → ℂ)).prod 𝓘(ℝ, ℂ)) ∞
      (fun p : SymmetricProductSpace X d × AngleTorus =>
        ((p.1, Sum.inr p.2) : SymmetricProductSpace X d × (X ⊕ AngleTorus))) :=
    contMDiff_fst.prodMk ((contMDiffOn_univ.1 ((sumNew_spec X).2.1 ▸ contMDiffOn_real hn :)).comp
      contMDiff_snd)
  refine ⟨G, hsrc, hval, ?_, ?_, fun J s hJ p hp v b => ?_⟩
  · exact ((contMDiffOn_splitChart _ _ _ hs hs').comp hP1.contMDiffOn
      (fun p _ => hmem p)).congr fun p _ => hval p
  · have hsub : ∀ y ∈ G.target, y ∈ Z.target ∧ (Z.symm y).2 ∈ (sumNew X).target := fun y hy =>
      ⟨hy.1.1, hy.1.2.2⟩
    have h1 := (contMDiffOn_splitChart_symm (d := d) _ _ _ hs hs').mono fun y hy => (hsub y hy).1
    exact ((contMDiff_fst.comp_contMDiffOn h1).prodMk ((contMDiffOn_real hn').comp
      (contMDiff_snd.comp_contMDiffOn h1) fun y hy => (hsub y hy).2)).congr fun _ _ => rfl
  · have hτ : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (sumNew X) p.2 (Stab.planeDeriv (sumNew X) p.2) :=
      (((contMDiffOn_real hn).mdifferentiableOn (by simp)).mdifferentiableAt
        ((sumNew X).open_source.mem_nhds ((sumNew_spec X).2.1 ▸ mem_univ _))).hasMFDerivAt
    have hPd : HasMFDerivAt ((𝓘(ℝ, Fin d → ℂ)).prod 𝓘(ℝ, ℂ))
        ((𝓘(ℝ, Fin d → ℂ)).prod 𝓘(ℝ, ℂ))
        (fun p : SymmetricProductSpace X d × AngleTorus =>
          ((p.1, sumNew X p.2) : SymmetricProductSpace X d × (X ⊕ AngleTorus))) p
        ((ContinuousLinearMap.fst ℝ (Fin d → ℂ) ℂ).prod
          ((Stab.planeDeriv (sumNew X) p.2).comp (ContinuousLinearMap.snd ℝ (Fin d → ℂ) ℂ))) :=
      (hasMFDerivAt_fst p).prodMk (hτ.comp p (hasMFDerivAt_snd p))
    have hZd := (((contMDiffOn_splitChart (d := d) (sumOld X) (isOpen_range_sumInr X)
      (disjoint_sumOld X) hs hs').mdifferentiableOn (by simp)).mdifferentiableAt
        (Z.open_source.mem_nhds (hmem p))).hasMFDerivAt
    have hD := ContinuousLinearMap.ext_iff.1 (HasMFDerivAt.comp p hZd hPd).mfderiv
    have hI : Stab.planeDeriv (sumNew X) p.2 (Complex.I * b) =
        Complex.I * Stab.planeDeriv (sumNew X) p.2 b :=
      mfderiv_mul_I (sumNew X) hn ((sumNew_spec X).2.1 ▸ mem_univ _) b
    refine Eq.trans (congrArg _ (hD (v, b))) (Eq.trans ?_ (hD (J s p.1 v, Complex.I * b)).symm)
    refine (splitPath_apply (χ := fun _ => (1 : ℝ)) (J := J) (sumOld X) (isOpen_range_sumInr X)
      (disjoint_sumOld X) hs hs' s (hmem p) v (Stab.planeDeriv (sumNew X) p.2 b)).trans ?_
    rw [hJ, ← hI]
    rfl

variable (hc : IsShrunkCoordinate c c₀ l)

include hc

/-- The images in the model of an outer tuple and a point near the cross. -/
theorem IsShrunkCoordinate.exists_modelOuterChart (hlr : 4 * l ≤ r) (hr : 2 * r < 4) :
    ∃ H : OpenPartialHomeomorph (SymmetricProductSpace X d × AngleTorus)
        (SymmetricProductSpace (ModelSurface c) (d + 1)),
      H.source = outerTuples c₀ r ×ˢ crossNbhd 1 ∧
      (∀ p, H p = gluePoint (oldMap c) (p.1, newMap c p.2)) ∧
      ContMDiffOn ((𝓘(ℝ, Fin d → ℂ)).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin (d + 1) → ℂ) ∞ H H.source ∧
      ContMDiffOn 𝓘(ℝ, Fin (d + 1) → ℂ) ((𝓘(ℝ, Fin d → ℂ)).prod 𝓘(ℝ, ℂ)) ∞ H.symm H.target := by
  have hdisc : IsOpen ((c₀.coord 0).symm '' closedBall 0 (2 * r))ᶜ :=
    (isClosed_disc hc.target₀ hr).isOpen_compl
  set f := (oldMap c).restrOpen _ hdisc with hf
  have hfc : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω f f.source ∧ ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω f.symm f.target :=
    ⟨(contMDiffOn_oldMap c).1.mono inter_subset_left, (contMDiffOn_oldMap c).2.mono
      inter_subset_left⟩
  have hns : ∀ e ∈ crossNbhd 1, e ∈ (newMap c).source := fun e he =>
    (mem_newMap_source_crossNbhd hc.target he).1
  have hW : IsOpen (newMap c '' crossNbhd 1) :=
    (newMap c).isOpen_image_of_subset_source (isOpen_crossNbhd 1) hns
  have hdW : Disjoint f.target (newMap c '' crossNbhd 1) := disjoint_left.2 fun z hz ⟨e, he, hez⟩ =>
    (mem_newMap_source_crossNbhd hc.target he).2 (hez ▸ hz.1)
  set P := (OpenPartialHomeomorph.refl (SymmetricProductSpace X d)).prod (newMap c) with hP
  set Z := splitChart (d := d) f hW hdW with hZ
  have hA : IsOpen ((outerTuples (d := d) c₀ r) ×ˢ crossNbhd 1) :=
    (isOpen_outerTuples hc.target₀ hr).prod (isOpen_crossNbhd 1)
  set H := (P.trans Z).restrOpen _ hA with hH
  have hmem : ∀ p ∈ outerTuples (d := d) c₀ r ×ˢ crossNbhd 1, (p.1, newMap c p.2) ∈ Z.source :=
    fun p hp => (mem_splitChart_source _ _ _).2 ⟨fun a ha => ⟨hc.mem_oldMap_source fun h => by
      have := (notMem_disc_iff hc.target₀ hr).1 (hp.1 a ha) h.1
      linarith [h.2, hc.pos], hp.1 a ha⟩, p.2, hp.2, rfl⟩
  have hsrc : H.source = outerTuples c₀ r ×ˢ crossNbhd 1 := by
    rw [hH, OpenPartialHomeomorph.restrOpen_source, inter_eq_right]
    exact fun p hp => ⟨⟨mem_univ _, hns _ hp.2⟩, hmem p hp⟩
  refine ⟨H, hsrc, fun _ => rfl, ?_, ?_⟩
  · have h0 : ContMDiffOn ((𝓘(ℝ, Fin d → ℂ)).prod 𝓘(ℝ, ℂ)) ((𝓘(ℝ, Fin d → ℂ)).prod 𝓘(ℝ, ℂ)) ∞
        (fun p : SymmetricProductSpace X d × AngleTorus => (p.1, newMap c p.2))
        (outerTuples c₀ r ×ˢ crossNbhd 1) :=
      contMDiff_fst.contMDiffOn.prodMk ((contMDiffOn_real (contMDiffOn_newMap c).1).comp
        contMDiff_snd.contMDiffOn fun p hp => hns _ hp.2)
    rw [hsrc]
    exact ((contMDiffOn_splitChart f hW hdW hfc.1 hfc.2).comp h0 hmem).congr fun _ _ => rfl
  · have hsub : ∀ y ∈ H.target, y ∈ Z.target ∧ (Z.symm y).2 ∈ (newMap c).target := fun y hy =>
      ⟨hy.1.1, hy.1.2.2⟩
    have h1 := (contMDiffOn_splitChart_symm (d := d) f hW hdW hfc.1 hfc.2).mono
      fun y hy => (hsub y hy).1
    exact ((contMDiff_fst.comp_contMDiffOn h1).prodMk
      ((contMDiffOn_real (contMDiffOn_newMap c).2).comp
      (contMDiff_snd.comp_contMDiffOn h1) fun y hy => (hsub y hy).2)).congr fun _ _ => rfl

/-- **The map at the outer tuples.** -/
theorem IsShrunkCoordinate.exists_outerMap (hlr : 4 * l ≤ r) (hr : 2 * r < 4) :
    ∃ Θ : OpenPartialHomeomorph (SymmetricProductSpace (X ⊕ AngleTorus) (d + 1))
        (SymmetricProductSpace (ModelSurface c) (d + 1)),
      Θ.source = (fun p : SymmetricProductSpace X d × AngleTorus => sumTuple p.1 p.2) ''
        (outerTuples c₀ r ×ˢ crossNbhd 1) ∧
      Θ.target = (fun p : SymmetricProductSpace X d × AngleTorus =>
        gluePoint (oldMap c) (p.1, newMap c p.2)) '' (outerTuples c₀ r ×ˢ crossNbhd 1) ∧
      (∀ x ∈ outerTuples c₀ r, ∀ e ∈ crossNbhd 1,
        Θ (sumTuple x e) = gluePoint (oldMap c) (x, newMap c e)) ∧
      ContMDiffOn 𝓘(ℝ, Fin (d + 1) → ℂ) 𝓘(ℝ, Fin (d + 1) → ℂ) ∞ Θ Θ.source ∧
      ContMDiffOn 𝓘(ℝ, Fin (d + 1) → ℂ) 𝓘(ℝ, Fin (d + 1) → ℂ) ∞ Θ.symm Θ.target ∧
      ∀ (β : ℂ → ℝ) (O : Set (SymmetricProductSpace X d))
        (J : ℝ → ∀ x : SymmetricProductSpace X d,
          TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)
        (J' : ℝ → ∀ y : SymmetricProductSpace (ModelSurface c) (d + 1),
          TangentSpace 𝓘(ℝ, Fin (d + 1) → ℂ) y →L[ℝ] TangentSpace 𝓘(ℝ, Fin (d + 1) → ℂ) y),
        IsThetaPath c c₀ r l β O J J' →
        (∀ s ∈ Icc (0 : ℝ) 1, ∀ x, Scaling.scaleToI 1 (Scaling.modelMap (J s x)) = J s x) →
        ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ Θ.source, ∀ v : Fin (d + 1) → ℂ,
          mfderiv 𝓘(ℝ, Fin (d + 1) → ℂ) 𝓘(ℝ, Fin (d + 1) → ℂ) Θ y (sumPath J s y v) =
            J' s (Θ y) (mfderiv 𝓘(ℝ, Fin (d + 1) → ℂ) 𝓘(ℝ, Fin (d + 1) → ℂ) Θ y v) := by
  obtain ⟨G, hGs, hGv, hG, hG', hGJ⟩ := exists_sumOuterChart (d := d) (c₀ := c₀) hc.target₀ hr
  obtain ⟨H, hHs, hHv, hH, hH'⟩ := hc.exists_modelOuterChart (d := d) hlr hr
  set Θ := G.symm.trans H with hΘ
  have hsrc : Θ.source = G.target := by
    rw [hΘ, OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source, inter_eq_left]
    exact fun y hy => show G.symm y ∈ H.source from hHs ▸ hGs ▸ G.map_target hy
  have htgt : Θ.target = H.target := by
    rw [hΘ, OpenPartialHomeomorph.trans_target, inter_eq_left]
    exact fun y hy => show H.symm y ∈ G.source from hGs ▸ hHs ▸ H.map_target hy
  have hval : ∀ p ∈ G.source, Θ (G p) = H p := fun p hp => by
    show H (G.symm (G p)) = _
    rw [G.left_inv hp]
  have hsm : ContMDiffOn 𝓘(ℝ, Fin (d + 1) → ℂ) 𝓘(ℝ, Fin (d + 1) → ℂ) ∞ Θ Θ.source := by
    rw [hsrc]
    exact hH.comp hG' fun y hy => show G.symm y ∈ H.source from hHs ▸ hGs ▸ G.map_target hy
  refine ⟨Θ, ?_, ?_, fun x hx e he => ?_, hsm, ?_, fun β O J J' hJ' hJ s hs y hy v => ?_⟩
  · rw [hsrc, ← G.image_source_eq_target, hGs]
    exact image_congr fun p _ => hGv p
  · rw [htgt, ← H.image_source_eq_target, hHs]
    exact image_congr fun p _ => hHv p
  · rw [← hGv (x, e), hval (x, e) (hGs ▸ ⟨hx, he⟩), hHv]
  · rw [htgt]
    exact hG.comp hH' fun y hy => show H.symm y ∈ G.source from hGs ▸ hHs ▸ H.map_target hy
  · rw [hsrc] at hy
    obtain ⟨p, hp, rfl⟩ : ∃ p ∈ G.source, G p = y := ⟨_, G.map_target hy, G.right_inv hy⟩
    have hpH : p ∈ H.source := by rw [hHs, ← hGs]; exact hp
    have hpo : p ∈ outerTuples c₀ r ×ˢ crossNbhd 1 := hGs ▸ hp
    refine Manifold.mfderiv_intertwines_of_comp_eq (a := fun u : (Fin d → ℂ) × ℂ =>
        ((J s p.1 u.1, Complex.I * u.2) : (Fin d → ℂ) × ℂ))
      (b := fun u => sumPath J s (G p) u) (c := fun u => J' s (Θ (G p)) u) (g := H)
      ((hG.mdifferentiableOn (by simp)).mdifferentiableAt (G.open_source.mem_nhds hp))
      ((hsm.mdifferentiableOn (by simp)).mdifferentiableAt
        (Θ.open_source.mem_nhds (hsrc ▸ G.map_source hp)))
      ((Manifold.isLocalDiffeomorphAt_of_symm_contMDiffOn G hG hG'
        hp).mfderivToContinuousLinearEquiv
        (by simp)).surjective ?_ (fun u => (hGJ J s (hJ s hs) p hp u.1 u.2).symm) (fun u => ?_) v
    · filter_upwards [G.open_source.mem_nhds hp] with q hq
      exact hval q hq
    · rw [hval p hp, hHv p, show ⇑H = fun q => gluePoint (oldMap c) (q.1, newMap c q.2) from
        funext hHv]
      exact (hJ'.eq_prod s hs p.1 (fun a ha => (notMem_disc_iff hc.target₀ hr).1 (hpo.1 a ha))
        p.2 hpo.2 u.1 u.2).symm

end FurtherProofs.RationalSurgery.FloerAnalysis.Stab

end
