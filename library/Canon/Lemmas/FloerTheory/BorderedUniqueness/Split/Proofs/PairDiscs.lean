/-
Discs of a split path that avoid the neck for a small switch.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.PairEquations
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.PairIndex
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.PairSplit
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.Proofs.MixedExclusion

/-!
# Discs that avoid the neck for a small switch

A disc of a scaled split path in a class that vanishes at the neck marks is a pair of discs of the
capped left piece and of a capped piece, whose indices add up.  For a small switch and index at
most one, one of them is constant, so the other is a disc of its piece: of the complex structure
on the left, of the right path on the right.

## Main results

* `FloerTheory.BorderedUniqueness.isMaslovIndex_zero_of_forall_eq`: constant discs.
* `FloerTheory.BorderedUniqueness.exists_switch_forall_pair`: the pairs.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric Filter HeegaardFloer FloerAnalysis BorderedFloer BorderedFloer.Gluing
open FarFloer.Based FloerTheory.BorderedUniqueness.Cap
open SymmetricProductSpace (points)

noncomputable section

namespace FloerTheory.BorderedUniqueness

/-- The class of a constant disc has index zero. -/
theorem isMaslovIndex_zero_of_forall_eq {D : BasedDiagram} {x y : D.Generator}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : IsWhitneyDisk (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 u)
    (h : ∀ z, u z = x.1) :
    IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) (Quot.mk _ ⟨u, hu⟩ :
      WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1) 0 := by
  obtain rfl : y = x := Subtype.ext ((hu.2.1 ⟨Complex.I, by simp⟩ rfl).symm.trans (h _))
  rw [← (WhitneyPath.classEquiv y.2 y.2).symm_apply_apply (Quot.mk _ ⟨u, hu⟩),
    CPT.classEquiv_mk_of_forall_eq y.2 hu h]
  exact MaslovSplice.maslovIndex_refl D.isCurveFamily_lower D.isCurveFamily_upper D.crosses y.2

/-- A class with a disc that avoids the basepoints avoids them. -/
theorem isWFree_mk_of_notMem_points {D : BasedDiagram}
    {x y : SymmetricProductSpace D.Surface D.d}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : IsWhitneyDisk (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x y u)
    (h : ∀ m z, D.w m ∉ points (u z)) :
    IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w (Quot.mk _ ⟨u, hu⟩ :
      WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x y) := fun m n => by
  have h0 := Stab.hasClassMultiplicity_zero_of_notMem_points hu (h m)
  exact ⟨fun hn => DiagramClasses.hasClassMultiplicity_unique
    (fun k hk => D.w_notMem m (.inl (mem_iUnion.2 ⟨k, hk⟩)))
    (fun k hk => D.w_notMem m (.inr (mem_iUnion.2 ⟨k, hk⟩))) hn h0, fun e => e ▸ h0⟩

variable {W : PointedMatchedCircle 1} {L : AnalyticBorderedDiagram W.reverse}
  {H : AnalyticBorderedDiagram W}

local instance : Nonempty (GluedSurface L H) := ⟨gluedBasepoint L H⟩

/-- The basepoint is in neither part. -/
theorem gluedBasepoint_notMem_parts (L : AnalyticBorderedDiagram W.reverse)
    (H : AnalyticBorderedDiagram W) :
    gluedBasepoint L H ∉ leftPart L H ∧ gluedBasepoint L H ∉ rightPart L H := by
  have hn := norm_neckAt (θ := 0) (show (0 : ℝ) ≤ 1 / 4 by norm_num)
  constructor
  · rintro ⟨x, hx, he⟩
    refine hx ⟨_, mem_closedBall_zero_iff.2 hn.le, ((left L H).injOn
      (mem_left_of_notMem L H (by norm_num) hx) (neckAt_mem L H ⟨by norm_num, by norm_num⟩)
      he).symm⟩
  · rintro ⟨y, hy, he⟩
    rw [gluedBasepoint, neckAt_eq_right_symm L H ⟨by norm_num, by norm_num⟩] at he
    have hn' : ‖((1 / (16 * (1 / 4)) : ℝ) : ℂ) *
        Complex.exp (((-(0 : ℝ) : ℝ) : ℂ) * Complex.I)‖ = 1 / 4 :=
      (norm_neckAt (by norm_num)).trans (by norm_num)
    refine hy ⟨_, mem_closedBall_zero_iff.2 hn'.le, ((right L H).injOn
      (mem_right_of_notMem L H (by norm_num) hy) (mem_right_of_notMem L H le_rfl fun h => by
        rw [symm_mem_disc_iff H (hn'.trans_lt (by norm_num)) (by norm_num), hn'] at h
        norm_num at h) he).symm⟩

variable {M : Set (GluedSurface L H)}
  {D₁ : (i : Fin 2) → AnalyticData (cappedBased L H i)}
  {J₁ : EndomorphismPath 𝓘(ℝ, Fin H.genus → ℂ)
    (SymmetricProductSpace (gluedBased L H).Surface H.genus)}

/-- **The pairs for a small switch.** -/
theorem exists_switch_forall_pair (hL : IsNiceBordered L) (hLa : L.IsAdmissible)
    (hC : ∀ i, (cappedBased L H i).IsAdmissible) (A : AnalyticData (gluedBased L H))
    (hA : A.marked = M)
    (hJ₁ : IsGoodRight L H D₁ J₁) :
    ∃ V, IsOpen V ∧ switchSet L H M ⊆ V ∧
      (∀ i, ∀ g : (leftBased L H i).Generator, g.1 ∉ closure V) ∧
      ∀ (U : Set (SymmetricProductSpace (gluedBased L H).Surface L.genus))
        (P : EndomorphismPath 𝓘(ℝ, Fin (gluedBased L H).d → ℂ)
          (SymmetricProductSpace (gluedBased L H).Surface (gluedBased L H).d))
        (D : AnalyticData (gluedBased L H)), U ⊆ V → D.IsPath P →
        IsScaledSplit (S := (gluedBased L H).Surface) (leftCore L H) (rightCore L H) J₁ U P →
      ∀ (i : Fin 2) (x y : (gluedBased L H).Generator) (a : (leftBased L H i).Generator)
        (b : (cappedBased L H i).Generator)
        (φ : WhitneyClass (torus (range ∘ (gluedBased L H).lower))
          (torus (range ∘ (gluedBased L H).upper)) x.1 y.1) (μ : ℤ),
        x.1 = Stab.appendTuple (a.1, b.1) →
        (∀ m ∈ neckMarks L H, IsClassMultiplicity (range ∘ (gluedBased L H).lower)
          (range ∘ (gluedBased L H).upper) m φ 0) →
        IsMaslovIndex (range ∘ (gluedBased L H).lower) (range ∘ (gluedBased L H).upper) φ μ →
        μ ≤ 1 →
        ∀ u ∈ moduliSpace 𝓘(ℝ, Fin (gluedBased L H).d → ℂ) P
          (torus (range ∘ (gluedBased L H).lower)) (torus (range ∘ (gluedBased L H).upper))
          x.1 y.1 φ,
        (∃ (a' : (leftBased L H i).Generator)
            (v : C(closedBall (0 : ℂ) 1, SymmetricProductSpace (gluedBased L H).Surface L.genus))
            (ψ : WhitneyClass (torus (range ∘ (leftBased L H i).lower))
              (torus (range ∘ (leftBased L H i).upper)) a.1 a'.1),
            y.1 = Stab.appendTuple (a'.1, b.1) ∧
            v ∈ moduliSpace 𝓘(ℝ, Fin L.genus → ℂ)
              (complexStructurePath (SymmetricProductSpace (gluedBased L H).Surface L.genus))
              (torus (range ∘ (leftBased L H i).lower)) (torus (range ∘ (leftBased L H i).upper))
              a.1 a'.1 ψ ∧
            IsWFree (range ∘ (leftBased L H i).lower) (range ∘ (leftBased L H i).upper)
              (leftBased L H i).w ψ ∧
            IsMaslovIndex (range ∘ (leftBased L H i).lower) (range ∘ (leftBased L H i).upper)
              ψ μ ∧
            (∀ z, ∀ r ∈ points (v z), r ∈ leftPart L H) ∧
            ∀ z, u z = Stab.appendTuple (v z, b.1)) ∨
          ∃ (b' : (cappedBased L H i).Generator)
            (w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace (gluedBased L H).Surface H.genus))
            (ψ : WhitneyClass (torus (range ∘ (cappedBased L H i).lower))
              (torus (range ∘ (cappedBased L H i).upper)) b.1 b'.1),
            y.1 = Stab.appendTuple (a.1, b'.1) ∧
            w ∈ moduliSpace 𝓘(ℝ, Fin H.genus → ℂ) J₁
              (torus (range ∘ (cappedBased L H i).lower))
              (torus (range ∘ (cappedBased L H i).upper)) b.1 b'.1 ψ ∧
            IsWFree (range ∘ (cappedBased L H i).lower) (range ∘ (cappedBased L H i).upper)
              (cappedBased L H i).w ψ ∧
            IsMaslovIndex (range ∘ (cappedBased L H i).lower) (range ∘ (cappedBased L H i).upper)
              ψ μ ∧
            (∀ z, ∀ r ∈ points (w z), r ∈ rightPart L H) ∧
            ∀ z, u z = Stab.appendTuple (a.1, w z) := by
  obtain ⟨V, hV, hMV, hVg, hV'⟩ := exists_switch_forall_eq A hA hL hLa hC hJ₁
  refine ⟨V, hV, hMV, hVg, fun U P D hUV hP hS i x y a b φ μ hx h0 hμ hμ1 u hu => ?_⟩
  obtain ⟨hCU, hKW⟩ := cores_subset_parts L H
  have hd := disjoint_leftPart_rightPart L H
  have hOL : IsOpen (X := (gluedBased L H).Surface) (leftPart L H) := isOpen_leftPart L H
  have hOR : IsOpen (X := (gluedBased L H).Surface) (rightPart L H) := isOpen_rightPart L H
  obtain ⟨χ, hχ, hχI, hχ1, hJout, hprod⟩ := hS.exists_cutoff hOL hOR hd hCU hKW hJ₁.1
  obtain ⟨a', b', v, w, hy, hvW, hwW, huvw, hvp, hwp⟩ := exists_discPair
    (fun s hs t ht => hJout s hs t ht) h0 hu hx
  obtain ⟨hvhol, hwsm, hweq⟩ := (isHolomorphicDisk_appendTuple_iff hOL hOR hd hprod
    huvw hvp hwp).1 hu.2.choose_spec.2
  obtain ⟨hwl, hwr⟩ := gluedBasepoint_notMem_parts L H
  have hvfree : IsWFree (range ∘ (leftBased L H i).lower) (range ∘ (leftBased L H i).upper)
      (leftBased L H i).w (Quot.mk _ ⟨v, hvW⟩ :
        WhitneyClass (torus (range ∘ (leftBased L H i).lower))
          (torus (range ∘ (leftBased L H i).upper)) a.1 a'.1) :=
    isWFree_mk_of_notMem_points hvW fun m z h => hwl (hvp z _ h)
  have hwfree : IsWFree (range ∘ (cappedBased L H i).lower) (range ∘ (cappedBased L H i).upper)
      (cappedBased L H i).w (Quot.mk _ ⟨w, hwW⟩ :
        WhitneyClass (torus (range ∘ (cappedBased L H i).lower))
          (torus (range ∘ (cappedBased L H i).upper)) b.1 b'.1) :=
    isWFree_mk_of_notMem_points hwW fun m z h => hwr (hwp z _ h)
  obtain ⟨μv, hμv, -⟩ := TR.existsUnique_isMaslovIndex (D := leftBased L H i)
    (Quot.mk _ ⟨v, hvW⟩)
  obtain ⟨μw, hμw, -⟩ := TR.existsUnique_isMaslovIndex (D := cappedBased L H i)
    (Quot.mk _ ⟨w, hwW⟩)
  have hsum : μ = μv + μw := by
    obtain ⟨huW, hφ, -⟩ := hu.2
    subst hφ
    obtain ⟨x₁, hx₁⟩ := x
    obtain ⟨y₁, hy₁⟩ := y
    simp only at hx hy
    subst hx hy
    refine (TR.existsUnique_isMaslovIndex (D := gluedBased L H) (x := ⟨_, hx₁⟩) (y := ⟨_, hy₁⟩)
      (Quot.mk _ ⟨u, huW⟩)).unique hμ ?_
    exact isMaslovIndex_appendTuple (isOpen_leftPart L H) (isOpen_rightPart L H) hd
      (leftBased L H i).isCurveFamily_lower (leftBased L H i).isCurveFamily_upper
      (leftBased L H i).crosses (cappedBased L H i).isCurveFamily_lower
      (cappedBased L H i).isCurveFamily_upper (cappedBased L H i).crosses _ _
      (range_append_lower L H i) (range_append_upper L H i) huvw hvp hwp hvW hwW huW hμv hμw
  have hvmod : v ∈ moduliSpace 𝓘(ℝ, Fin L.genus → ℂ)
      (complexStructurePath (SymmetricProductSpace (gluedBased L H).Surface L.genus))
      (torus (range ∘ (leftBased L H i).lower)) (torus (range ∘ (leftBased L H i).upper))
      a.1 a'.1 (Quot.mk _ ⟨v, hvW⟩) :=
    ⟨ComplexStructurePath.isAlmostComplexPath_smul_I, hvW, rfl, hvhol⟩
  have hscaled : IsScaledDisc (D := cappedBased L H i) J₁ (fun z => χ (diskExtension v z)) w :=
    ⟨fun z _ => hχI _, hwsm, hweq⟩
  rcases hV' χ hχ hχI (fun q hq => hχ1 q fun h => hq (hUV h)) i a a' b b' v _ μv hvmod hvfree hμv
      w hwW μw hwfree hμw hscaled (hsum ▸ hμ1) with hva | hwb
  · right
    have ha : a' = a := Subtype.ext ((hvW.2.1 ⟨Complex.I, by simp⟩ rfl).symm.trans (hva _))
    have hv0 : μv = 0 := (TR.existsUnique_isMaslovIndex (D := leftBased L H i)
      (Quot.mk _ ⟨v, hvW⟩)).unique hμv (isMaslovIndex_zero_of_forall_eq hvW hva)
    subst ha
    refine ⟨b', w, Quot.mk _ ⟨w, hwW⟩, hy, ⟨(hJ₁.2 i).1.1, hwW, rfl, hwsm, fun z hz => ?_⟩,
      hwfree, by rwa [hsum, hv0, zero_add], hwp, fun z =>
      (huvw z).trans (congrArg (fun t => Stab.appendTuple (t, w z)) (hva z))⟩
    have hs := MultiplicityPositive.stripCoordinate_mem_Icc hz
    have h1 : χ (diskExtension v z) = 1 := by
      simp only [diskExtension]
      split_ifs <;>
        exact (congrArg χ (hva _)).trans (hχ1 _ fun h => hVg i a' (subset_closure (hUV h)))
    refine (hweq z hz).trans ?_
    exact (congrArg (fun t => Scaling.scaleToI (E := Fin H.genus → ℂ) t
        (Scaling.modelMap (J₁ (stripCoordinate z) (diskExtension w z)))
        (planeDeriv (diskExtension w) z 1)) h1).trans
      (DFunLike.congr_fun (Scaling.scaleToI_one (E := Fin H.genus → ℂ)
        (ContinuousLinearMap.ext fun τ => (hJ₁.2 i).1.1.1 _ hs (diskExtension w z) τ)
        ((D₁ i).toNearlySymmetricData.isUnit_scaling (hJ₁.2 i).1 hs (diskExtension w z)
          (t := 0) (left_mem_Icc.2 zero_le_one)).1) _)
  · left
    have hb : b' = b := Subtype.ext ((hwW.2.1 ⟨Complex.I, by simp⟩ rfl).symm.trans (hwb _))
    have hw0 : μw = 0 := (TR.existsUnique_isMaslovIndex (D := cappedBased L H i)
      (Quot.mk _ ⟨w, hwW⟩)).unique hμw (isMaslovIndex_zero_of_forall_eq hwW hwb)
    subst hb
    exact ⟨a', v, Quot.mk _ ⟨v, hvW⟩, hy, hvmod, hvfree, by rwa [hsum, hw0, add_zero], hvp,
      fun z => (huvw z).trans (congrArg (fun t => Stab.appendTuple (v z, t)) (hwb z))⟩

end FloerTheory.BorderedUniqueness

end
