/-
The map of a long neck on pairs of a tuple of the surface and a point of the torus.
-/
import Canon.Lemmas.FloerTheory.MovingStructure.Torus
import Canon.Lemmas.FurtherProofs.NeckTriangles.SplitMap

/-!
# The map of a long neck on pairs

The map `Θ` of a long neck is defined on tuples of the disjoint union of the surface with the torus.
On pairs of a tuple of the surface and a point of the first symmetric product of the torus it is one
local diffeomorphism, and the structure of the neck is there the product of the structure of the
surface, scaled towards `i` by the cut-off of the point of the torus, with the complex structure.

## Main results

* `FurtherProofs.NeckTriangles.exists_pairChart`: the map on pairs.
* `FurtherProofs.NeckTriangles.exists_pairChart_swap`: the same with the factors exchanged.
-/

open Set Metric Topology Filter SymmetricProductSpace HeegaardFloer

open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.NeckTriangles

open FloerAnalysis FloerAnalysis.Stab FloerTheory.TorusTwist

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [Nonempty X]
  {d : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Fin (d + 1) → ℂ) Y]
  {Θ : OpenPartialHomeomorph (SymmetricProductSpace (X ⊕ AngleTorus) (d + 1)) Y}

/-- **The map on pairs** of a tuple of the surface and a point of the torus, and the structures that
correspond under it. -/
theorem exists_pairChart
    (hΘ : ContMDiffOn 𝓘(ℝ, Fin (d + 1) → ℂ) 𝓘(ℝ, Fin (d + 1) → ℂ) ∞ Θ Θ.source)
    (hΘ' : ContMDiffOn 𝓘(ℝ, Fin (d + 1) → ℂ) 𝓘(ℝ, Fin (d + 1) → ℂ) ∞ Θ.symm Θ.target) :
    ∃ F : OpenPartialHomeomorph (SymmetricProductSpace X d × SymmetricProductSpace AngleTorus 1) Y,
      (∀ q, q ∈ F.source ↔ sumTuple q.1 (pointDiffeo q.2) ∈ Θ.source) ∧
      (∀ q, F q = Θ (sumTuple q.1 (pointDiffeo q.2))) ∧
      ContMDiffOn ((𝓘(ℝ, Fin d → ℂ)).prod 𝓘(ℝ, Fin 1 → ℂ)) 𝓘(ℝ, Fin (d + 1) → ℂ) ∞ F F.source ∧
      ContMDiffOn 𝓘(ℝ, Fin (d + 1) → ℂ) ((𝓘(ℝ, Fin d → ℂ)).prod 𝓘(ℝ, Fin 1 → ℂ)) ∞ F.symm
        F.target ∧
      ∀ (χ : AngleTorus → ℝ)
        (J : ∀ x : SymmetricProductSpace X d,
          TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)
        (J' : ∀ y : Y,
          TangentSpace 𝓘(ℝ, Fin (d + 1) → ℂ) y →L[ℝ] TangentSpace 𝓘(ℝ, Fin (d + 1) → ℂ) y),
        (∀ y ∈ Θ.source, ∀ v : Fin (d + 1) → ℂ,
          mfderiv 𝓘(ℝ, Fin (d + 1) → ℂ) 𝓘(ℝ, Fin (d + 1) → ℂ) Θ y (sumStructure χ J y v) =
            J' (Θ y) (mfderiv 𝓘(ℝ, Fin (d + 1) → ℂ) 𝓘(ℝ, Fin (d + 1) → ℂ) Θ y v)) →
        ∀ q ∈ F.source, ∀ (v : Fin d → ℂ) (τ : Fin 1 → ℂ),
          J' (F q) (mfderiv ((𝓘(ℝ, Fin d → ℂ)).prod 𝓘(ℝ, Fin 1 → ℂ)) 𝓘(ℝ, Fin (d + 1) → ℂ) F q
              ((v, τ) : (Fin d → ℂ) × (Fin 1 → ℂ))) =
            mfderiv ((𝓘(ℝ, Fin d → ℂ)).prod 𝓘(ℝ, Fin 1 → ℂ)) 𝓘(ℝ, Fin (d + 1) → ℂ) F q
              ((Scaling.scaleToI (χ (pointDiffeo q.2)) (Scaling.modelMap (J q.1)) v,
                Complex.I • τ) : (Fin d → ℂ) × (Fin 1 → ℂ)) := by
  obtain ⟨hs, hs'⟩ := contMDiffOn_sumOld X
  obtain ⟨hn, hn'⟩ := contMDiffOn_sumNew X
  set P := (OpenPartialHomeomorph.refl (SymmetricProductSpace X d)).prod
    (pointDiffeo.toHomeomorph.toOpenPartialHomeomorph.trans (sumNew X)) with hP
  set Z := splitChart (d := d) (sumOld X) (isOpen_range_sumInr X) (disjoint_sumOld X) with hZ
  set F := P.trans (Z.trans Θ) with hF
  have hmem : ∀ q : SymmetricProductSpace X d × SymmetricProductSpace AngleTorus 1,
      (q.1, Sum.inr (pointDiffeo q.2)) ∈ Z.source :=
    fun q => (mem_splitChart_source _ _ _).2 ⟨fun a _ => mem_sumOld_source a, _, rfl⟩
  have hsrc : ∀ q, q ∈ F.source ↔ sumTuple q.1 (pointDiffeo q.2) ∈ Θ.source := fun q =>
    ⟨fun h => h.2.2, fun h => ⟨⟨mem_univ _, mem_univ _, (sumNew_spec X).2.1 ▸ mem_univ _⟩,
      hmem q, h⟩⟩
  have hPs : ContMDiff ((𝓘(ℝ, Fin d → ℂ)).prod 𝓘(ℝ, Fin 1 → ℂ)) ((𝓘(ℝ, Fin d → ℂ)).prod 𝓘(ℝ, ℂ)) ∞
      (fun q : SymmetricProductSpace X d × SymmetricProductSpace AngleTorus 1 =>
        ((q.1, Sum.inr (pointDiffeo q.2)) : SymmetricProductSpace X d × (X ⊕ AngleTorus))) :=
    contMDiff_fst.prodMk (((contMDiffOn_univ.1 ((sumNew_spec X).2.1 ▸ contMDiffOn_real hn :)).comp
      pointDiffeo.contMDiff).comp contMDiff_snd)
  refine ⟨F, hsrc, fun _ => rfl, ?_, ?_, fun χ J J' hJ q hq v τ => ?_⟩
  · exact (hΘ.comp ((contMDiffOn_splitChart _ _ _ hs hs').comp hPs.contMDiffOn fun q _ => hmem q)
      fun q hq => (hsrc q).1 hq).congr fun _ _ => rfl
  · have h1 : ContMDiffOn 𝓘(ℝ, Fin (d + 1) → ℂ) ((𝓘(ℝ, Fin d → ℂ)).prod 𝓘(ℝ, ℂ)) ∞
        (fun y => Z.symm (Θ.symm y)) F.target :=
      (contMDiffOn_splitChart_symm (d := d) _ _ _ hs hs').comp (hΘ'.mono fun y hy => hy.1.1)
        fun y hy => hy.1.2
    exact ((contMDiff_fst.comp_contMDiffOn h1).prodMk (pointDiffeo.symm.contMDiff.comp_contMDiffOn
      ((contMDiffOn_real hn').comp (contMDiff_snd.comp_contMDiffOn h1)
        fun y hy => hy.2.2.1))).congr fun _ _ => rfl
  · set G := fun r : SymmetricProductSpace X d × AngleTorus =>
      gluePoint (sumOld X) (r.1, sumNew X r.2) with hG
    have hGd : MDifferentiableAt ((𝓘(ℝ, Fin d → ℂ)).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin (d + 1) → ℂ) G
        (q.1, pointDiffeo q.2) :=
      ((contMDiffOn_splitChart (d := d) (sumOld X) (isOpen_range_sumInr X) (disjoint_sumOld X) hs
        hs').contMDiffAt (Z.open_source.mem_nhds (hmem q))).comp (q.1, pointDiffeo q.2)
        (contMDiff_fst.prodMk ((contMDiffOn_univ.1 ((sumNew_spec X).2.1 ▸ contMDiffOn_real hn :)
          ).comp contMDiff_snd)).contMDiffAt |>.mdifferentiableAt (by simp)
    have hR : HasMFDerivAt ((𝓘(ℝ, Fin d → ℂ)).prod 𝓘(ℝ, Fin 1 → ℂ))
        ((𝓘(ℝ, Fin d → ℂ)).prod 𝓘(ℝ, ℂ))
        (fun r : SymmetricProductSpace X d × SymmetricProductSpace AngleTorus 1 =>
          (r.1, pointDiffeo r.2)) q ((ContinuousLinearMap.fst ℝ (Fin d → ℂ) (Fin 1 → ℂ)).prod
            ((dPoint q.2).comp (ContinuousLinearMap.snd ℝ (Fin d → ℂ) (Fin 1 → ℂ)))) :=
      (hasMFDerivAt_fst q).prodMk (((pointDiffeo.mdifferentiable (by simp) q.2).hasMFDerivAt).comp q
        (hasMFDerivAt_snd q))
    have hΘd := ((hΘ.contMDiffAt (Θ.open_source.mem_nhds ((hsrc q).1 hq))).mdifferentiableAt
      (by simp)).hasMFDerivAt
    have hd := ContinuousLinearMap.ext_iff.1
      (HasMFDerivAt.comp q hΘd (HasMFDerivAt.comp q hGd.hasMFDerivAt hR)).mfderiv
    refine (congrArg (J' (F q)) (hd (v, τ))).trans (Eq.trans ?_ (hd (_, Complex.I • τ)).symm)
    refine (hJ _ ((hsrc q).1 hq) _).symm.trans (congrArg _ ?_)
    refine (splitPath_gluePoint (χ := Sum.elim (fun _ => 0) χ) (J := fun _ => J) (sumOld X)
      (isOpen_range_sumInr X) (disjoint_sumOld X) hs hs' 0 (sumNew X) hn
      ((sumNew_spec X).2.1 ▸ mem_univ _) (hmem q) v (dPoint q.2 τ)).trans ?_
    exact congrArg (fun b => mfderiv ((𝓘(ℝ, Fin d → ℂ)).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin (d + 1) → ℂ) G
      (q.1, pointDiffeo q.2) ((_, b) : (Fin d → ℂ) × ℂ)) (mfderiv_pointDiffeo_smul q.2 τ).symm

/-- **The map on pairs** of a point of the torus and a tuple of the surface. -/
theorem exists_pairChart_swap
    (hΘ : ContMDiffOn 𝓘(ℝ, Fin (d + 1) → ℂ) 𝓘(ℝ, Fin (d + 1) → ℂ) ∞ Θ Θ.source)
    (hΘ' : ContMDiffOn 𝓘(ℝ, Fin (d + 1) → ℂ) 𝓘(ℝ, Fin (d + 1) → ℂ) ∞ Θ.symm Θ.target) :
    ∃ F : OpenPartialHomeomorph (SymmetricProductSpace AngleTorus 1 × SymmetricProductSpace X d) Y,
      (∀ q, q ∈ F.source ↔ sumTuple q.2 (pointDiffeo q.1) ∈ Θ.source) ∧
      (∀ q, F q = Θ (sumTuple q.2 (pointDiffeo q.1))) ∧
      ContMDiffOn ((𝓘(ℝ, Fin 1 → ℂ)).prod 𝓘(ℝ, Fin d → ℂ)) 𝓘(ℝ, Fin (d + 1) → ℂ) ∞ F F.source ∧
      ContMDiffOn 𝓘(ℝ, Fin (d + 1) → ℂ) ((𝓘(ℝ, Fin 1 → ℂ)).prod 𝓘(ℝ, Fin d → ℂ)) ∞ F.symm
        F.target ∧
      ∀ (χ : AngleTorus → ℝ)
        (J : ∀ x : SymmetricProductSpace X d,
          TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)
        (J' : ∀ y : Y,
          TangentSpace 𝓘(ℝ, Fin (d + 1) → ℂ) y →L[ℝ] TangentSpace 𝓘(ℝ, Fin (d + 1) → ℂ) y),
        (∀ y ∈ Θ.source, ∀ v : Fin (d + 1) → ℂ,
          mfderiv 𝓘(ℝ, Fin (d + 1) → ℂ) 𝓘(ℝ, Fin (d + 1) → ℂ) Θ y (sumStructure χ J y v) =
            J' (Θ y) (mfderiv 𝓘(ℝ, Fin (d + 1) → ℂ) 𝓘(ℝ, Fin (d + 1) → ℂ) Θ y v)) →
        ∀ q ∈ F.source, ∀ (τ : Fin 1 → ℂ) (v : Fin d → ℂ),
          J' (F q) (mfderiv ((𝓘(ℝ, Fin 1 → ℂ)).prod 𝓘(ℝ, Fin d → ℂ)) 𝓘(ℝ, Fin (d + 1) → ℂ) F q
              ((τ, v) : (Fin 1 → ℂ) × (Fin d → ℂ))) =
            mfderiv ((𝓘(ℝ, Fin 1 → ℂ)).prod 𝓘(ℝ, Fin d → ℂ)) 𝓘(ℝ, Fin (d + 1) → ℂ) F q
              ((Complex.I • τ,
                Scaling.scaleToI (χ (pointDiffeo q.1)) (Scaling.modelMap (J q.2)) v) :
                  (Fin 1 → ℂ) × (Fin d → ℂ)) := by
  obtain ⟨F, hsrc, hval, hF, hF', hJF⟩ := exists_pairChart hΘ hΘ'
  refine ⟨(Homeomorph.prodComm _ _).toOpenPartialHomeomorph.trans F,
    fun q => ⟨fun h => (hsrc _).1 h.2, fun h => ⟨mem_univ _, (hsrc _).2 h⟩⟩, fun q => hval _,
    hF.comp (contMDiff_snd.prodMk contMDiff_fst).contMDiffOn fun q hq => hq.2,
    (contMDiff_snd.prodMk contMDiff_fst).comp_contMDiffOn (hF'.mono fun y hy => hy.1),
    fun χ J J' hJ q hq τ v => ?_⟩
  have hd := ContinuousLinearMap.ext_iff.1 (HasMFDerivAt.comp q
    ((hF.contMDiffAt (F.open_source.mem_nhds hq.2)).mdifferentiableAt (by simp)).hasMFDerivAt
    ((hasMFDerivAt_snd q).prodMk (hasMFDerivAt_fst q))).mfderiv
  exact (congrArg (J' _) (hd (τ, v))).trans
    ((hJF χ J J' hJ (q.2, q.1) hq.2 v τ).trans (hd (Complex.I • τ, _)).symm)

end FurtherProofs.NeckTriangles

end
