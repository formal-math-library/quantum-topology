/-
The cocycle of a branched double cover dual to the cone over a curve in one sheet.
-/
import Canon.Lemmas.GordonLitherland.Branched.Frame
import Canon.Lemmas.GordonLitherland.Branched.LinkingCochain
import Canon.Lemmas.GordonLitherland.Branched.CupNormalisationCochains
import Canon.Lemmas.SingularCohomology.SmallCocycle

/-!
# The sheet cocycle

A closed curve `z` off the surface spans a cone in the cut ball, which lifts to each sheet.  The
coboundary of the linking cochain of `z`, carried to one sheet by the projection and extended by
`0` off the lifted cone, agrees on small simplices with a cocycle of the cover.  On the cone class
of a curve of the surface this cocycle takes plus or minus the linking number.

## Main definitions

* `Knot.GordonLitherland.BranchFrame.sheetCone i z`: the cone over `z` in the sheet `i`.
* `Knot.GordonLitherland.BranchFrame.IsSheetCocycle i z e φ`: the properties of the cocycle.

## Main results

* `Knot.GordonLitherland.BranchFrame.exists_isSheetCocycle`.
* `Knot.GordonLitherland.BranchFrame.IsSheetCocycle.linearCombination_lift`: the values on the
  cone classes.
-/

open scoped ContDiff Topology
open Set Metric AlgebraicTopology SingularSimplex CategoryTheory Opposite Simplicial

noncomputable section

namespace Knot.GordonLitherland

/-- The cone over a periodic curve within the unit ball is compact. -/
theorem isCompact_loopCone_inter_closedBall {z : ℝ → E3} (hz : Continuous z)
    (hp : Function.Periodic z (2 * Real.pi)) :
    IsCompact (loopCone z ∩ closedBall (0 : E4) 1) := by
  have h : loopCone z ∩ closedBall (0 : E4) 1 =
      (fun q : ℝ × ℝ => q.1 • (stereoInv (z q.2) : E4)) ''
        (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) (2 * Real.pi)) := by
    ext y
    constructor
    · rintro ⟨⟨ρ, t, hρ, rfl⟩, hy⟩
      rw [mem_closedBall_zero_iff, norm_smul_stereoInv hρ] at hy
      obtain ⟨s, hs, hzs⟩ := hp.exists_mem_Ico₀ Real.two_pi_pos t
      exact ⟨(ρ, s), ⟨⟨hρ, hy⟩, Ico_subset_Icc_self hs⟩, by simp only [hzs]⟩
    · rintro ⟨⟨ρ, t⟩, ⟨hρ, -⟩, rfl⟩
      exact ⟨⟨ρ, t, hρ.1, rfl⟩,
        by rw [mem_closedBall_zero_iff, norm_smul_stereoInv hρ.1]; exact hρ.2⟩
  rw [h]
  exact (isCompact_Icc.prod isCompact_Icc).image (continuous_fst.smul
    (continuous_subtype_val.comp (continuous_stereoInv.comp (hz.comp continuous_snd))))

namespace BranchFrame

variable {M : Type} [TopologicalSpace M] {F C : Set E3} {f : E3 → ℝ} {π : M → E4}
  (D : BranchFrame F C f π)

include D in
/-- The cone over a curve off the surface lies in the cut ball. -/
theorem loopCone_inter_closedBall_subset {z : ℝ → E3} (hzF : ∀ t, z t ∉ F) :
    loopCone z ∩ closedBall (0 : E4) 1 ⊆ cutBall F f := by
  rintro _ ⟨⟨ρ, t, hρ, rfl⟩, hy⟩
  refine ⟨hy, fun hc => ?_⟩
  rcases hρ.eq_or_lt with h | h
  · rw [← h, zero_smul] at hc
    exact D.depth.zero_notMem_cutSet hc
  · exact hzF t ((D.depth.smul_mem_cutSet_iff h).1 hc).1

/-- The cone over `z` in the sheet `i`. -/
def sheetCone (i : Fin 2) (z : ℝ → E3) : Set M := D.s i '' (loopCone z ∩ closedBall 0 1)

/-- The projection as a continuous map. -/
def projMap : C(M, E4) := ⟨π, D.cover.continuous⟩

/-- A point of the cone in the sheet lies in the sheet. -/
theorem sheetCone_subset {i : Fin 2} {z : ℝ → E3} (hzF : ∀ t, z t ∉ F) :
    D.sheetCone i z ⊆ D.sheetSet i := by
  rintro _ ⟨y, hy, rfl⟩
  have hy' := D.loopCone_inter_closedBall_subset hzF hy
  have h := D.sheets.proj i y (Or.inl hy')
  exact ⟨by rw [h]; exact hy', by rw [h]⟩

/-- Off the cone in the sheet, the sheet projects off the cone. -/
theorem notMem_loopCone {i : Fin 2} {z : ℝ → E3} {q : M} (hq : q ∈ D.sheetSet i)
    (hq' : q ∉ D.sheetCone i z) : π q ∉ loopCone z :=
  fun h => hq' ⟨π q, ⟨h, D.cover.mem_closedBall q⟩, hq.2.symm⟩

/-- The cochain `φ` is a cocycle which is the pullback of the coboundary of `e` on the simplices
in the sheet `i` and zero on those off the cone over `z` in it. -/
structure IsSheetCocycle (i : Fin 2) (z : ℝ → E3) (e : singularCochain E4 ℤ 1)
    (φ : singularCochain M ℤ 2) : Prop where
  /-- It is a cocycle. -/
  coboundary_eq_zero : singularCoboundary ℤ M ℤ 2 φ = 0
  /-- It is the pullback on the sheet. -/
  apply_eq : ∀ σ, (∀ t, toMap σ t ∈ D.sheetSet i) →
    φ σ = singularCochainMap ℤ ℤ 2 D.projMap (singularCoboundary ℤ E4 ℤ 1 e) σ
  /-- It vanishes off the cone. -/
  apply_eq_zero : ∀ σ, (∀ t, toMap σ t ∈ (D.sheetCone i z)ᶜ) → φ σ = 0

/-- The sheet and the complement of the cone in it cover, with open members. -/
theorem biUnion_interior_sheet_eq_univ [T2Space M] (i : Fin 2) {z : ℝ → E3} (hz : Continuous z)
    (hp : Function.Periodic z (2 * Real.pi)) (hzF : ∀ t, z t ∉ F) :
    ⋃ V ∈ ({D.sheetSet i, (D.sheetCone i z)ᶜ} : Set (Set M)), interior V = univ := by
  have hK : IsClosed (D.sheetCone i z) :=
    ((isCompact_loopCone_inter_closedBall hz hp).image_of_continuousOn
      ((D.sheets.continuousOn i).mono fun y hy =>
        Or.inl (D.loopCone_inter_closedBall_subset hzF hy))).isClosed
  rw [biUnion_insert, biUnion_singleton, (D.isOpen_sheetSet i).interior_eq,
    hK.isOpen_compl.interior_eq, eq_univ_iff_forall]
  exact fun q => (em (q ∈ D.sheetCone i z)).imp (fun h => D.sheetCone_subset hzF h) id

open scoped Classical in
/-- **The sheet cocycle exists.** -/
theorem exists_isSheetCocycle [T2Space M] (i : Fin 2) {z : ℝ → E3} (hz : Continuous z)
    (hp : Function.Periodic z (2 * Real.pi)) (hzF : ∀ t, z t ∉ F) {e : singularCochain E4 ℤ 1}
    (he : IsVanishingOn (singularCoboundary ℤ E4 ℤ 1 e) (loopCone z)ᶜ) :
    ∃ φ, D.IsSheetCocycle i z e φ := by
  set δe := singularCochainMap ℤ ℤ 2 D.projMap (singularCoboundary ℤ E4 ℤ 1 e) with hδe
  set ψ : singularCochain M ℤ 2 := fun σ => if ∀ t, toMap σ t ∈ D.sheetSet i then δe σ else 0
    with hψ
  have hout : ∀ σ, (∀ t, toMap σ t ∈ (D.sheetCone i z)ᶜ) → ψ σ = 0 := fun σ hσ => by
    simp only [hψ]
    split_ifs with h
    · rw [hδe, singularCochainMap_apply]
      exact he _ fun t => by
        rw [toMap_toSSet_map]
        exact D.notMem_loopCone (h t) (hσ t)
    · rfl
  have hcov := D.biUnion_interior_sheet_eq_univ i hz hp hzF
  have hsmall : IsVanishingOnSmall {D.sheetSet i, (D.sheetCone i z)ᶜ}
      (singularCoboundary ℤ M ℤ 2 ψ) := by
    rintro σ ⟨V, hV, hσ⟩
    rcases hV with rfl | rfl
    · have hδ : singularCoboundary ℤ M ℤ 2 δe σ = 0 := by
        rw [hδe, ← singularCochainMap_singularCoboundary, singularCoboundary_singularCoboundary,
          map_zero, Pi.zero_apply]
      rw [← hδ]
      simp only [singularCoboundary_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      congr 1
      simp only [hψ]
      rw [if_pos]
      intro t
      obtain ⟨t', ht'⟩ := toMap_δ_mem_range σ j t
      rw [← ht']
      exact hσ ⟨t', rfl⟩
    · simp only [singularCoboundary_apply]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [hout, smul_zero]
      intro t
      obtain ⟨t', ht'⟩ := toMap_δ_mem_range σ j t
      rw [← ht']
      exact hσ ⟨t', rfl⟩
  obtain ⟨φ, hφ, hφs, hφS⟩ := exists_cocycle_eq_on_small hcov hsmall
  refine ⟨φ, hφ, fun σ hσ => ?_, hφS _ fun σ hσ _ => hout σ hσ⟩
  rw [hφs σ ⟨_, mem_insert _ _, hσ⟩, hψ]
  exact if_pos hσ

variable {D}

/-- The values on the cone in the other sheet are zero. -/
theorem IsSheetCocycle.linearCombination_push_eq_zero {i j : Fin 2} (hij : j ≠ i) {z : ℝ → E3}
    (hzF : ∀ t, z t ∉ F) {e : singularCochain E4 ℤ 1} {φ : singularCochain M ℤ 2}
    (hφ : D.IsSheetCocycle i z e φ) (c : singularChain (coneDomain F f) 2) :
    Finsupp.linearCombination ℤ φ (singularChainPush 2 (D.sheetMap j) c) = 0 := by
  rw [linearCombination_singularChainPush, Finsupp.linearCombination_apply, Finsupp.sum]
  refine Finset.sum_eq_zero fun σ _ => ?_
  rw [Function.comp_apply, hφ.apply_eq_zero, smul_zero]
  intro t
  rw [toMap_singularSimplexMap]
  rintro ⟨y, hy, he⟩
  set u : coneDomain F f := toMap σ t
  have hy' := D.loopCone_inter_closedBall_subset hzF hy
  have hyu : y = (u : E4) := by
    have h := congrArg π he
    rw [D.sheets.proj i y (Or.inl hy')] at h
    exact h.trans (D.sheets.proj j _ u.2)
  subst hyu
  exact hij (D.sheets.index_eq hy' he).symm

/-- **The values on the cone classes.**  On the lift of a chain bounded by the push of a closed
curve `b` of the surface the cocycle is plus or minus the linking number of `z` and `b`. -/
theorem IsSheetCocycle.linearCombination_lift {i : Fin 2} {z : ℝ → E3} (hz : Continuous z)
    (hp : Function.Periodic z (2 * Real.pi)) (hzF : ∀ t, z t ∉ F)
    {e : singularCochain E4 ℤ 1}
    (he : IsVanishingOn (singularCoboundary ℤ E4 ℤ 1 e) (loopCone z)ᶜ)
    (hev : ∀ x : C(ℝ, E3), ContDiff ℝ 1 x → Function.Periodic x (2 * Real.pi) →
      (∀ u t, z u ≠ x t) → ∀ ρ : ℝ, 0 < ρ →
        Finsupp.linearCombination ℤ e (loopChain ρ x) = curveLinkingNumber z x)
    {φ : singularCochain M ℤ 2} (hφ : D.IsSheetCocycle i z e φ) (a : C(Circle, F)) (b : C(ℝ, E3))
    (hab : ∀ t, (a (Circle.exp t) : E3) = b t) (hb : ContDiff ℝ 1 b)
    {c : singularChain (coneDomain F f) 2}
    (hc : singularChainBoundary _ 2 c = singularChainPush 1 D.pushMap
      (Finsupp.single (ofPath (FundamentalGroup.circleLoop a)) 1)) :
    Finsupp.linearCombination ℤ φ (D.lift c) =
      (if i = 0 then 1 else -1) * curveLinkingNumber z b := by
  set v : C(coneDomain F f, E4) := (ContinuousMap.id E4).restrict (coneDomain F f) with hv
  set γ := FundamentalGroup.circleLoop a with hγ
  have hbF : ∀ t, b t ∈ F := fun t => hab t ▸ (a _).2
  have hbp : Function.Periodic b (2 * Real.pi) := fun t => by
    rw [← hab, ← hab, Circle.exp_add, Circle.exp_two_pi, mul_one]
  -- in the sheet the cocycle is the coboundary of a cochain vanishing on small simplices
  set 𝒰 : Set (Set (coneDomain F f)) :=
    {v ⁻¹' (cutSet F f)ᶜ, v ⁻¹' (loopCone z ∩ closedBall 0 1)ᶜ} with h𝒰
  have hcov : ⋃ V ∈ 𝒰, interior V = univ := by
    rw [h𝒰, biUnion_insert, biUnion_singleton,
      ((D.depth.isCompact_cutSet D.isCompact).isClosed.isOpen_compl.preimage
        v.continuous).interior_eq,
      ((isCompact_loopCone_inter_closedBall hz hp).isClosed.isOpen_compl.preimage
        v.continuous).interior_eq, eq_univ_iff_forall]
    intro u
    by_cases h : (u : E4) ∈ loopCone z ∩ closedBall 0 1
    · exact Or.inl (D.loopCone_inter_closedBall_subset hzF h).2
    · exact Or.inr h
  have hball : ∀ u : coneDomain F f, (u : E4) ∈ closedBall (0 : E4) 1 := fun u =>
    u.2.elim (fun h => h.1) fun h => D.depth.branchSet_subset_closedBall h
  set χ := singularCochainMap ℤ ℤ 2 (D.sheetMap i) φ -
    singularCochainMap ℤ ℤ 2 v (singularCoboundary ℤ E4 ℤ 1 e) with hχ
  have hχd : singularCoboundary ℤ _ ℤ 2 χ = 0 := by
    rw [hχ, map_sub, ← singularCochainMap_singularCoboundary,
      ← singularCochainMap_singularCoboundary, hφ.coboundary_eq_zero,
      singularCoboundary_singularCoboundary, map_zero, map_zero, sub_zero]
  have hχs : IsVanishingOnSmall 𝒰 χ := by
    rintro σ ⟨V, hV, hσ⟩
    rw [hχ, Pi.sub_apply, singularCochainMap_apply, singularCochainMap_apply, sub_eq_zero]
    rcases hV with rfl | rfl
    · have hin : ∀ t, (toMap σ t : E4) ∈ cutBall F f := fun t =>
        ⟨hball _, hσ ⟨t, rfl⟩⟩
      rw [hφ.apply_eq, singularCochainMap_apply]
      · refine congrArg (singularCoboundary ℤ E4 ℤ 1 e) (ext_toMap (X := E4) fun t => ?_)
        rw [toMap_toSSet_map, toMap_toSSet_map, toMap_toSSet_map]
        exact D.sheets.proj i _ (toMap σ t).2
      · intro t
        rw [toMap_toSSet_map]
        have h := D.sheets.proj i _ (toMap σ t).2
        exact ⟨show π (D.s i _) ∈ _ by rw [h]; exact hin t,
          show D.s i _ = D.s i (π (D.s i _)) by rw [h]⟩
    · rw [hφ.apply_eq_zero, he _ fun t => ?_]
      · rw [toMap_toSSet_map]
        exact fun h => hσ ⟨t, rfl⟩ ⟨h, hball _⟩
      · intro t
        rw [toMap_toSSet_map]
        rintro ⟨y, hy, h⟩
        have hy' := D.loopCone_inter_closedBall_subset hzF hy
        have h' := congrArg π h
        rw [D.sheets.proj i y (Or.inl hy'), show π ((D.sheetMap i) (toMap σ t)) = (toMap σ t : E4)
          from D.sheets.proj i _ (toMap σ t).2] at h'
        exact hσ ⟨t, rfl⟩ (show (toMap σ t : E4) ∈ _ from h' ▸ hy)
  obtain ⟨ζ, hζ, hζd⟩ := (exists_small_cochain_operators (R := ℤ) hcov).2.2 1 χ hχs hχd
  have hsi : Finsupp.linearCombination ℤ φ (singularChainPush 2 (D.sheetMap i) c) =
      curveLinkingNumber z b := by
    have h1 : Finsupp.linearCombination ℤ χ c = 0 := by
      rw [← hζd, linearCombination_singularCoboundary_eq, hc, singularChainPush_single,
        Finsupp.linearCombination_single, one_smul]
      refine hζ _ ⟨_, mem_insert_of_mem _ (mem_singleton _), ?_⟩
      rintro _ ⟨t, rfl⟩ h
      change (toMap (singularSimplexMap 1 D.pushMap _) t : E4) ∈ loopCone z ∩ closedBall 0 1 at h
      rw [toMap_singularSimplexMap] at h
      exact D.depth.notMem_branchSet (D.loopCone_inter_closedBall_subset hzF h)
        (mem_image_of_mem (fun x => (1 - f x) • (stereoInv x : E4)) (toMap (ofPath γ) t).2)
    have h2 : Finsupp.linearCombination ℤ (singularCochainMap ℤ ℤ 2 (D.sheetMap i) φ) c =
        Finsupp.linearCombination ℤ (singularCochainMap ℤ ℤ 2 v
          (singularCoboundary ℤ E4 ℤ 1 e)) c := by
      rw [hχ, sub_eq_add_neg] at h1
      rw [← sub_eq_zero, ← h1]
      simp only [Finsupp.linearCombination_apply, Finsupp.sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun σ _ => ?_
      simp only [Pi.add_apply, Pi.neg_apply, smul_eq_mul]
      ring
    -- the loop at the depth and the loop in the sphere
    let H : C(unitInterval × unitInterval, E4) :=
      ⟨fun q => ((1 - (q.1 : ℝ)) * (1 - f (γ q.2 : E3)) + (q.1 : ℝ)) •
          (stereoInv (γ q.2 : E3) : E4), by
        have hcf := D.depth.continuous
        have hγc : Continuous fun q : unitInterval × unitInterval => (γ q.2 : E3) :=
          continuous_subtype_val.comp (γ.continuous.comp continuous_snd)
        exact (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
          (continuous_const.sub (hcf.comp hγc))).add
          (continuous_subtype_val.comp continuous_fst)).smul
          ((continuous_subtype_val.comp continuous_stereoInv).comp hγc)⟩
    have hpos : ∀ q : unitInterval × unitInterval,
        0 < (1 - (q.1 : ℝ)) * (1 - f (γ q.2 : E3)) + (q.1 : ℝ) := fun q => by
      have h1 := (D.depth.mem_Ico (γ q.2).2).2
      rcases q.1.2.1.eq_or_lt with h | h
      · rw [← h]
        linarith
      · nlinarith [mul_nonneg (sub_nonneg.2 q.1.2.2) (sub_nonneg.2 h1.le)]
    have hH : ∀ q, H q ∈ (loopCone z)ᶜ := fun q h => by
      obtain ⟨u, hu⟩ := (smul_stereoInv_mem_loopCone_iff (hpos q)).1 h
      exact hzF u (hu ▸ (γ q.2).2)
    have hγb : ∀ s : unitInterval, (γ s : E3) = b (2 * Real.pi * s) := fun s => hab _
    rw [linearCombination_singularChainPush]
    change Finsupp.linearCombination ℤ (singularCochainMap ℤ ℤ 2 (D.sheetMap i) φ) c = _
    rw [h2]
    change Finsupp.linearCombination ℤ ((singularCoboundary ℤ E4 ℤ 1 e) ∘ singularSimplexMap 2 v) c
      = _
    rw [← linearCombination_singularChainPush, linearCombination_singularCoboundary_eq,
      singularChainBoundary_singularChainPush, hc, singularChainPush_single,
      singularChainPush_single, Finsupp.linearCombination_single, one_smul,
      show singularSimplexMap 1 v (singularSimplexMap 1 D.pushMap (ofPath γ)) =
        ofPath ((γ.map D.pushMap.continuous).map v.continuous) from ext_toMap fun t => by
          rw [toMap_singularSimplexMap, toMap_singularSimplexMap, toMap_ofPath]
          show (D.pushMap (toMap (ofPath γ) t) : E4) = _
          rw [toMap_ofPath]
          rfl,
      ← hev b hb hbp (fun u t h => hzF u (h ▸ hbF t)) 1 one_pos, loopChain_eq_single_ofPath 1 hbp,
      Finsupp.linearCombination_single, one_smul]
    refine apply_ofPath_eq_of_freeHomotopy_of_isVanishingOn he H hH (fun r => ?_) _ _
      (fun s => ?_) (fun s => ?_)
    · simp [H]
    · show (1 - f (γ s : E3)) • (stereoInv (γ s : E3) : E4) = H (0, s)
      simp [H]
    · rw [loopPath_apply]
      show _ = H (1, s)
      simp [H, hγb]
  rw [lift, map_sub]
  fin_cases i
  · rw [hφ.linearCombination_push_eq_zero (j := 1) (by decide) hzF, sub_zero]
    simpa using hsi
  · rw [hφ.linearCombination_push_eq_zero (j := 0) (by decide) hzF, zero_sub]
    simpa using congrArg Neg.neg hsi

end BranchFrame

end Knot.GordonLitherland
