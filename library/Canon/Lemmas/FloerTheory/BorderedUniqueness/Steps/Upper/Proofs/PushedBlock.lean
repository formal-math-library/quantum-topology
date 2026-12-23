/-
Lemmas only: the block of triangles of two pushed families.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.Supply.Proofs.TranslateBlock
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Upper.Pushed
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.Supply.Renumber
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Glue.Steps

/-!
# The block of two pushed families

Two pushed families of an upper step are in the left core waves of one family of bands and in the
right core circles of two nodes.  Numbered with the right circles first they give, with the glued
lower circles, the block of triangles of a small translate.

## Main results

* `FloerTheory.BorderedUniqueness.exists_blockFamily`: a pushed family numbered for a block.
* `FloerTheory.BorderedUniqueness.range_subset_rightCore`: the circles of a node.
* `FloerTheory.BorderedUniqueness.exists_pushedBlock`: the block.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Metric HeegaardFloer FloerAnalysis BorderedFloer BorderedFloer.Gluing
open Manifold3 CurveFamily
open FloerAnalysis.Isotopy (IsBandFamily bandCurve topPoint)
open FarFloer.Based hiding MultiDiagram
open FarFloer.Based.Isotopy (IsDiagramFamily)
open FloerTheory.BorderedUniqueness.Cap FloerTheory.BorderedUniqueness.Glue
open FarFloer.Signs (HasWaveRegion)
open SymmetricProductSpace (points)

noncomputable section

namespace FloerTheory.BorderedUniqueness

variable {W : PointedMatchedCircle 1} {L : AnalyticBorderedDiagram W.reverse}
  {H : AnalyticBorderedDiagram W}

local instance : Nonempty (GluedSurface L H) := ⟨gluedBasepoint L H⟩

/-- The circles of a node are in the right core. -/
theorem range_subset_rightCore {Q : Set (GluedSurface L H)}
    {a : Fin H.genus → Circle → GluedSurface L H} (h : IsRightNode L H Q a) (j : Fin H.genus) :
    range (a j) ⊆ rightCore L H := by
  rintro _ ⟨s, rfl⟩
  obtain ⟨h1, h2⟩ := h.system.mem_target j s
  exact ⟨_, notMem_disc H (fun h' => h2 (subset_closure h')) (ball_subset_ball (by norm_num)),
    (right L H).right_inv h1⟩

/-- A pushed family in the numbering of a block: a curve family with the same circles. -/
theorem exists_blockFamily {GB : Fin L.genus → ℝ × ℝ → GluedSurface L H} {v : ℝ}
    {a : Fin H.genus → Circle → GluedSurface L H}
    (hd : IsDiagramFamily (gluedBased L H) (pushedWith L H GB v a))
    (σ : Equiv.Perm (Fin L.genus)) :
    ∃ e : Fin (gluedBased L H).d ≃ Fin (H.genus + L.genus),
      (∀ k, pushedWith L H GB v a k = Fin.append a (bandCurve GB (v, 0) ∘ σ) (e k)) ∧
      IsCurveFamily (Fin.append a (bandCurve GB (v, 0) ∘ σ)) ∧
      circleSet (Fin.append a (bandCurve GB (v, 0) ∘ σ)) =
        circleSet (pushedWith L H GB v a) := by
  obtain ⟨e₀, he₀⟩ := exists_equiv_pushedWith (L := L) (H := H) (B := GB) (v := v) (c := a)
  set P : Fin (H.genus + L.genus) ≃ Fin (H.genus + L.genus) :=
    finSumFinEquiv.symm.trans (((Equiv.refl _).sumCongr σ).trans finSumFinEquiv)
  have hP : ∀ j, Fin.append a (bandCurve GB (v, 0) ∘ σ) j =
      Fin.append a (bandCurve GB (v, 0)) (P j) := fun j => by
    refine Fin.addCases (fun i => ?_) (fun l => ?_) j <;> simp [P]
  set e := e₀.trans P.symm
  have he : ∀ k, pushedWith L H GB v a k = Fin.append a (bandCurve GB (v, 0) ∘ σ) (e k) :=
    fun k => by rw [he₀, hP]; simp [e]
  have hf : pushedWith L H GB v a ∘ e.symm = Fin.append a (bandCurve GB (v, 0) ∘ σ) :=
    funext fun j => (he _).trans (by rw [e.apply_symm_apply])
  have hc := (gluedBased L H).isCurveFamily_of_isSmoothEmbedding hd.isSmoothEmbedding hd.disjoint
  refine ⟨e, he, hf ▸ ⟨fun l => hc.injective _, hc.disjoint.comp_of_injective e.symm.injective,
    fun l => hc.contMDiff _, fun l s => hc.velocity_ne_zero _ s⟩, ?_⟩
  rw [← hf]
  exact e.symm.surjective.iUnion_comp fun k => range (pushedWith L H GB v a k)

/-- **The block of a small translate** at a left generator, for two pushed families. -/
theorem exists_pushedBlock {GB : Fin L.genus → ℝ × ℝ → GluedSurface L H}
    (hGL : IsLeftBands L H GB) {Qw : Set (GluedSurface L H)}
    {a a' : Fin H.genus → Circle → GluedSurface L H} (h : IsRightNode L H Qw a)
    (h' : IsRightNode L H Qw a') {v v' : ℝ} (hv : |v| < 1 / 2) (hv' : |v'| < 1 / 2)
    (hd : IsDiagramFamily (gluedBased L H) (pushedWith L H GB v a))
    (hd' : IsDiagramFamily (gluedBased L H) (pushedWith L H GB v' a'))
    (hx : CurveFamily.Crosses (gluedBased L H).lower (pushedWith L H GB v a))
    (hx' : CurveFamily.Crosses (gluedBased L H).lower (pushedWith L H GB v' a'))
    (hxx : CurveFamily.Crosses (pushedWith L H GB v a) (pushedWith L H GB v' a'))
    (h3 : circleSet (gluedBased L H).lower ∩ circleSet (pushedWith L H GB v a) ∩
      circleSet (pushedWith L H GB v' a') = ∅)
    (hn : H.genus + L.genus = (gluedBased L H).d) (i : Fin 2) {ε : ℝ}
    (σ : Equiv.Perm (Fin L.genus)) {xs ys : Fin L.genus → GluedSurface L H}
    (hreg : ∀ l, HasWaveRegion GB (leftLower L H i) ε (v, 0) (v', 0) l (σ l) (xs l) (ys l))
    {X : Set (GluedSurface L H)} (hXi : interior X = ∅) :
    ∃ (Ψ : Fin L.genus → C(closedBall (0 : ℂ) 1, GluedSurface L H))
      (Q : Set (GluedSurface L H)), Q.Finite ∧ Q ⊆ leftPart L H ∧
      Disjoint Q (X ∪ (circleSet (lowerCircle L H) ∪ circleSet (pushedWith L H GB v a) ∪
        circleSet (pushedWith L H GB v' a'))) ∧
      ∀ M : Set (GluedSurface L H), M.Finite → Q ⊆ M →
        Disjoint M (circleSet (lowerCircle L H) ∪ circleSet (pushedWith L H GB v a) ∪
          circleSet (pushedWith L H GB v' a')) →
        ∃ Z : Set ℂ, Z.Finite ∧ Z ⊆ ball (0 : ℂ) 1 ∧ ∀ T : Set ℂ, IsOpen T → Z ⊆ T →
          ∃ Vs : Set (SymmetricProductSpace (gluedBased L H).Surface L.genus), IsOpen Vs ∧
            switchSet L H M ⊆ Vs ∧
            ∀ {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
                fun p : GluedSurface L H => TangentSpace 𝓘(ℝ, ℂ) p},
            (∀ (p : GluedSurface L H) (u w : ℂ),
              g.inner p (Complex.I * u) (Complex.I * w) = g.inner p u w) →
            ∀ {V : Set (SymmetricProductSpace (GluedSurface L H) H.genus)}, IsOpen V →
            SymmetricProductSpace.mk ''
              {p : Fin H.genus → GluedSurface L H | ¬ Function.Injective p} ⊆ V →
            ∀ {KR : ℂ → ∀ x : SymmetricProductSpace (GluedSurface L H) H.genus,
              TangentSpace 𝓘(ℝ, Fin H.genus → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin H.genus → ℂ) x},
            (∀ z ∈ puncturedTriangle,
              IsNearlySymmetricPathFor SymmetricProductSpace.mk V g fun _ => KR z) →
            (∀ z ∈ puncturedTriangle, ∀ y : SymmetricProductSpace (GluedSurface L H) H.genus,
              (∃ p ∈ points y, p ∉ rightCore L H) → ∀ u : Fin H.genus → ℂ,
                KR z y u = Complex.I • u) →
            (∀ z ∈ T ∩ puncturedTriangle, ∀ y (u : Fin H.genus → ℂ),
              KR z y u = Complex.I • u) →
            ∀ {χ : SymmetricProductSpace (GluedSurface L H) L.genus → ℝ},
            ContMDiff 𝓘(ℝ, Fin L.genus → ℂ) 𝓘(ℝ, ℝ) ∞ χ → (∀ q, χ q ∈ Icc (0 : ℝ) 1) →
            ∀ {V₁ : Set (SymmetricProductSpace (GluedSurface L H) L.genus)}, IsOpen V₁ →
            SymmetricProductSpace.mk ''
              {p : Fin L.genus → GluedSurface L H | ¬ Function.Injective p} ⊆ V₁ →
            (∀ q ∈ V₁, χ q = 0) → (∀ q, (∃ p ∈ points q, p ∉ leftCore L H) → q ∈ V₁) →
            (∀ q, (∃ p ∈ points q, p ∈ M) → q ∈ V₁) → (∀ q ∉ Vs, χ q = 1) →
            ∃ (k : ℕ) (w : Fin k → GluedSurface L H)
              (A B C : Fin (H.genus + L.genus) → Circle → GluedSurface L H)
              (J : ℂ → ∀ x : SymmetricProductSpace (GluedSurface L H) (H.genus + L.genus),
                TangentSpace 𝓘(ℝ, Fin (H.genus + L.genus) → ℂ) x →L[ℝ]
                  TangentSpace 𝓘(ℝ, Fin (H.genus + L.genus) → ℂ) x),
              range w = Q ∪ neckMarks L H ∧
              (∃ e : Fin (gluedBased L H).d ≃ Fin (H.genus + L.genus),
                ∀ o, range ((gluedBased L H).lower o) = range (A (e o))) ∧
              (∃ e : Fin (gluedBased L H).d ≃ Fin (H.genus + L.genus),
                ∀ o, range (pushedWith L H GB v a o) = range (B (e o))) ∧
              (∃ e : Fin (gluedBased L H).d ≃ Fin (H.genus + L.genus),
                ∀ o, range (pushedWith L H GB v' a' o) = range (C (e o))) ∧
              IsTriangleBlock (inclusion L H) (leftPart L H) (cappedBased L H i).lower a a'
                (cappedBased L H i).w A B C w (leftLower L H i) (bandCurve GB (v, 0) ∘ σ)
                (bandCurve GB (v', 0) ∘ σ) xs (fun l => topPoint GB (v, 0) (v', 0) (σ l)) ys Ψ
                KR J ∧
              (fun z => castStructure hn (J z)) = (fun z => blockMap (S := GluedSurface L H)
                (isOpen_leftPart L H) (isOpen_rightPart L H) (disjoint_leftPart_rightPart L H) χ
                (KR z)) := by
  obtain ⟨eA, heA⟩ := exists_equiv_lower L H i
  obtain ⟨eB, heB, hB, hsetB⟩ := exists_blockFamily hd σ
  obtain ⟨eC, heC, hC, hsetC⟩ := exists_blockFamily hd' σ
  obtain ⟨-, -, -, hsetA⟩ := append_spec L H i
  have hlow : circleSet (gluedBased L H).lower =
      circleSet (Fin.append (cappedBased L H i).lower (leftLower L H i)) := by
    rw [show (gluedBased L H).lower = Fin.append (cappedBased L H i).lower (leftLower L H i) ∘ eA
      from funext heA]
    exact eA.surjective.iUnion_comp fun k =>
      range (Fin.append (cappedBased L H i).lower (leftLower L H i) k)
  have hleft : circleSet (leftLower L H i) ⊆ circleSet (lowerCircle L H) :=
    hsetA ▸ iUnion_subset fun l => subset_iUnion_of_subset (Fin.natAdd H.genus l)
      (by rw [Fin.append_right])
  have hAB : Crosses (Fin.append (cappedBased L H i).lower (leftLower L H i))
      (Fin.append a (bandCurve GB (v, 0) ∘ σ)) := fun k l s t hst => by
    have := hx (eA.symm k) (eB.symm l) s t
    rw [heA, heB, eA.apply_symm_apply, eB.apply_symm_apply] at this
    exact this hst
  have hAC : Crosses (Fin.append (cappedBased L H i).lower (leftLower L H i))
      (Fin.append a' (bandCurve GB (v', 0) ∘ σ)) := fun k l s t hst => by
    have := hx' (eA.symm k) (eC.symm l) s t
    rw [heA, heC, eA.apply_symm_apply, eC.apply_symm_apply] at this
    exact this hst
  have hBC : Crosses (Fin.append a (bandCurve GB (v, 0) ∘ σ))
      (Fin.append a' (bandCurve GB (v', 0) ∘ σ)) := fun k l s t hst => by
    have := hxx (eB.symm k) (eC.symm l) s t
    rw [heB, heC, eB.apply_symm_apply, eC.apply_symm_apply] at this
    exact this hst
  have hband : ∀ (u : ℝ) (b : Fin H.genus → Circle → GluedSurface L H),
      circleSet (bandCurve GB (u, 0)) ⊆ circleSet (pushedWith L H GB u b) := fun u b => by
    rw [circleSet_pushedWith]
    exact subset_union_left
  have h3' : circleSet (leftLower L H i) ∩ circleSet (bandCurve GB (v, 0)) ∩
      circleSet (bandCurve GB (v', 0)) = ∅ :=
    subset_empty_iff.1 (h3 ▸ inter_subset_inter (inter_subset_inter
      ((hlow.trans hsetA).symm ▸ hleft) (hband v a)) (hband v' a'))
  obtain ⟨Ψ, Q, hQ, hQU, hQd, hmain⟩ := exists_isTriangleBlock_translate L H i hGL.bands
    (fun l q hq => not_not.1 (hGL.bands.notMem l q hq)) (v := (v, 0)) (v' := (v', 0))
    (by simpa using hv.trans one_half_lt_one) (by simpa using hv'.trans one_half_lt_one) σ hreg
    (range_subset_rightCore h) (range_subset_rightCore h') hB hC hAB hAC hBC h3' hXi
  rw [hsetB, hsetC] at hQd
  refine ⟨Ψ, Q, hQ, hQU, hQd, fun M hM hQM hMoff => ?_⟩
  obtain ⟨Z, hZ, hZb, hT⟩ := hmain M hM hQM
    (hMoff.mono_right (union_subset_union (union_subset_union hleft (hband v a)) (hband v' a')))
  refine ⟨Z, hZ, hZb, fun T hTo hZT => ?_⟩
  obtain ⟨N, -, hsw, hblock⟩ := hT T hTo hZT
  refine ⟨interior N, isOpen_interior, hsw, ?_⟩
  intro g hg V hVo hV KR hKR hKRK hKRT χ hχ hχI V₁ hV₁o hV₁ hχ0 hV₁C hV₁M hχ1
  obtain ⟨k, w, hw, hblk⟩ := hblock hg hVo hV hKR hKRK hKRT hχ hχI hV₁o hV₁ hχ0 hV₁C hV₁M hχ1
  exact ⟨k, w, _, _, _, _, hw, ⟨eA, fun o => congrArg range (heA o)⟩,
    ⟨eB, fun o => congrArg range (heB o)⟩, ⟨eC, fun o => congrArg range (heC o)⟩, hblk,
    funext fun z => castStructure_castStructure _ _⟩

end FloerTheory.BorderedUniqueness

end
