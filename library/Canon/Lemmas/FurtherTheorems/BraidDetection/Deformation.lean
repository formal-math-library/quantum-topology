/-
An isotopy of the cylinder fixing the boundary deforms tangles through tangles.
-/
import Canon.Lemmas.Analysis.Seeley.Rectangle
import Canon.Lemmas.Knot.TangleClosure.FromIsotopy

/-!
# Isotopies relative to the boundary are isotopies of tangles

An isotopy of `D × I` that fixes the boundary moves a tangle through tangles with the same ends.
The arcs are smooth up to their ends, and by Seeley's theorem they extend smoothly beyond them.

## Main results

* `FurtherTheorems.BraidDetection.exists_family_of_isotopicRelBoundary`: the family of tangles.
* `FurtherTheorems.BraidDetection.isotopic_of_isotopicRelBoundary`: the tangles are isotopic.
* `FurtherTheorems.BraidDetection.isotopic_of_carrier_eq`: tangles with the same points are isotopic.
-/

open Set Filter Topology Metric Knot
open scoped ContDiff

noncomputable section

namespace FurtherTheorems.BraidDetection

variable {n c : ℕ} {T T' : BalancedTangle n c}

/-- Tangles with the same points are isotopic. -/
theorem isotopic_of_carrier_eq (h : T.carrier = T'.carrier) : T.Isotopic T' :=
  Relation.EqvGen.rel _ _ ⟨fun _ => T, fun i => (T.arc_contDiff i).comp contDiff_snd,
    fun j => (T.circle_contDiff j).comp contDiff_snd, rfl, h, fun _ _ _ _ _ _ _ _ _ h => h⟩

/-- The points of a tangle lie in the cylinder. -/
theorem carrier_subset_cylinder (T : BalancedTangle n c) : T.carrier ⊆ cylinder := by
  rintro x (hx | hx)
  · obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 hx
    rcases eq_or_lt_of_le ht.1 with rfl | h0
    · exact endDiscs_subset_cylinder (T.arc_zero_mem i)
    rcases eq_or_lt_of_le ht.2 with rfl | h1
    · exact endDiscs_subset_cylinder (T.arc_one_mem i)
    obtain ⟨hz, hh⟩ := T.arc_mem_openCylinder i t ⟨h0, h1⟩
    exact ⟨ball_subset_closedBall hz, Ioo_subset_Icc_self hh⟩
  · obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hx
    obtain ⟨hz, hh⟩ := T.circle_mem_openCylinder j t
    exact ⟨ball_subset_closedBall hz, Ioo_subset_Icc_self hh⟩

/-- **Arcs that are smooth up to their ends extend smoothly beyond them.** -/
theorem exists_extended_motion {γ : ℝ → Fin n → ℝ → ℂ × ℝ} (hγ : IsArcMotion γ) (i : Fin n) :
    ∃ g : ℝ × ℝ → ℂ × ℝ, ContDiff ℝ ∞ g ∧ ∀ u, EqOn (fun t => g (u, t)) (γ u i) (Icc 0 1) := by
  obtain ⟨g, hg, hgγ⟩ := SeeleyExtension.exists_contDiffOn_extension_strip_of_convex
    (S := (univ : Set ℝ)) convex_univ (by simp) isClosed_univ zero_lt_one (hγ.contDiffOn i)
  exact ⟨g, contDiffOn_univ.1 (by rwa [← univ_prod_univ]), fun u t ht => hgγ u (mem_univ u) t ht⟩

/-- **An isotopy fixing the boundary moves a tangle through tangles with the same ends.** -/
theorem exists_family_of_isotopicRelBoundary (h : T.IsotopicRelBoundary T') :
    ∃ F : ℝ → BalancedTangle n c,
      (∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => (F p.1).arc i p.2) ∧
      (∀ j, ContDiff ℝ ∞ fun p : ℝ × ℝ => (F p.1).circle j p.2) ∧
      (F 0).carrier = T.carrier ∧ (F 1).carrier = T'.carrier ∧
      ∀ u i, (F u).arc i 0 = T.arc i 0 ∧ (F u).arc i 1 = T.arc i 1 := by
  obtain ⟨H, hH, hdiff, hid, hbd, hend⟩ := h
  set σ := Real.smoothTransition with hσ
  have hσI : ∀ u, σ u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  have hm := isArcMotion_ambient T hH hdiff hbd
  choose g hg hgm using exists_extended_motion hm
  have hcyl : ∀ j t, T.circle j t ∈ cylinder := fun j t =>
    carrier_subset_cylinder T (Or.inr (mem_iUnion.2 ⟨j, t, rfl⟩))
  have hsub : openCylinder ⊆ cylinder := prod_mono ball_subset_closedBall Ioo_subset_Icc_self
  have hopen : ∀ u, ∀ x ∈ openCylinder, H (x, σ u) ∈ openCylinder := fun u x hx => by
    obtain ⟨-, hhm, G, -, -, hinv⟩ := hdiff _ (hσI u)
    by_contra hno
    have hfix := hbd _ (hσI u) _ ⟨hhm (hsub hx), hno⟩
    have hxy : H (x, σ u) = x :=
      (hinv.1 (hhm (hsub hx))).symm.trans ((congrArg G hfix).trans (hinv.1 (hsub hx)))
    exact hno (hxy.symm ▸ hx)
  have hinj : ∀ u, InjOn (fun x => H (x, σ u)) cylinder := fun u => by
    obtain ⟨-, -, G, -, -, hinv⟩ := hdiff _ (hσI u)
    exact hinv.1.injOn
  have hcirc : ∀ j, ContDiff ℝ ∞ fun p : ℝ × ℝ => H (T.circle j p.2, σ p.1) := fun j => by
    refine contDiffOn_univ.1 (hH.comp (f := fun p : ℝ × ℝ => (T.circle j p.2, σ p.1))
      (((T.circle_contDiff j).comp contDiff_snd).prodMk
        (Real.smoothTransition.contDiff.comp contDiff_fst)).contDiffOn
      fun p _ => ⟨hcyl j p.2, hσI _⟩)
  have hder : ∀ u i, ∀ t ∈ Icc (0 : ℝ) 1, deriv (fun t => g i (u, t)) t =
      derivWithin (fun t => H (T.arc i t, σ u)) (Icc 0 1) t := fun u i t ht => by
    rw [← derivWithin_congr (hgm i u) (hgm i u ht)]
    exact (((hg i).comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
      t).derivWithin (uniqueDiffOn_Icc zero_lt_one t ht) |>.symm
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  set F : ℝ → BalancedTangle n c := fun u =>
    { arc := fun i t => g i (u, t)
      circle := fun j t => H (T.circle j t, σ u)
      arc_contDiff := fun i => (hg i).comp (contDiff_const.prodMk contDiff_id)
      circle_contDiff := fun j => (hcirc j).comp (contDiff_const.prodMk contDiff_id)
      circle_periodic := fun j t => by simp only [T.circle_periodic j t]
      arc_deriv_ne_zero := fun i t ht => by
        rw [hder u i t ht]
        exact hm.derivWithin_ne_zero u i t ht
      circle_deriv_ne_zero := fun j t h => by
        obtain ⟨-, -, G, hG, -, hinv⟩ := hdiff _ (hσI u)
        have hp := hopen u _ (T.circle_mem_openCylinder j t)
        have hG' : DifferentiableAt ℝ G (H (T.circle j t, σ u)) :=
          (hG.differentiableOn (by simp) _ (hsub hp)).differentiableAt
            (mem_of_superset ((isOpen_ball.prod isOpen_Ioo).mem_nhds hp) hsub)
        have hd := hG'.hasFDerivAt.comp_hasDerivAt t (((hcirc j).comp
          (contDiff_const.prodMk contDiff_id)).differentiable (by simp) t).hasDerivAt
        refine T.circle_deriv_ne_zero j t ?_
        rw [show T.circle j = fun t => G (H (T.circle j t, σ u)) from
          funext fun t => (hinv.1 (hcyl j t)).symm]
        exact hd.deriv.trans ((congrArg _ h).trans (map_zero _))
      arc_injective := fun i i' t ht t' ht' he =>
        hm.injective u i i' t ht t' ht' ((hgm i u ht).symm.trans (he.trans (hgm i' u ht')))
      circle_injective := fun j j' t ht t' ht' he =>
        T.circle_injective j j' t ht t' ht' (hinj u (hcyl j t) (hcyl j' t') he)
      arc_ne_circle := fun i j t ht t' he => T.arc_ne_circle i j t ht t'
        (hinj u (carrier_subset_cylinder T (Or.inl (mem_iUnion.2 ⟨i, t, ht, rfl⟩))) (hcyl j t')
          ((hgm i u ht).symm.trans he))
      arc_mem_openCylinder := fun i t ht => by
        rw [show g i (u, t) = _ from hgm i u (Ioo_subset_Icc_self ht)]
        exact hm.mem_openCylinder u i t ht
      circle_mem_openCylinder := fun j t => hopen u _ (T.circle_mem_openCylinder j t)
      arc_zero_mem := fun i => by
        rw [show g i (u, 0) = _ from hgm i u h0]
        exact hm.zero_mem u i
      arc_one_mem := fun i => by
        rw [show g i (u, 1) = _ from hgm i u h1]
        exact hm.one_mem u i
      arc_zero_transverse := fun i => by
        rw [hder u i 0 h0]
        exact hm.zero_transverse u i
      arc_one_transverse := fun i => by
        rw [hder u i 1 h1]
        exact hm.one_transverse u i
      balanced := (congrArg Set.ncard (Set.ext fun p => by
        have hb : (bif p.2 then 1 else 0 : ℝ) ∈ Icc (0 : ℝ) 1 := by cases p.2 <;> simp
        have hp : T.arc p.1 (bif p.2 then 1 else 0) ∈ endDiscs := by
          cases p.2
          exacts [T.arc_zero_mem p.1, T.arc_one_mem p.1]
        show (g p.1 (u, _)).2 = 0 ↔ _
        rw [show g p.1 (u, _) = _ from hgm p.1 u hb]
        show (H (_, σ u)).2 = 0 ↔ _
        rw [hbd _ (hσI u) _ ⟨endDiscs_subset_cylinder hp,
          fun h => notMem_endDiscs_of_mem_openCylinder h hp⟩]
        rfl)).trans T.balanced }
  have harc : ∀ u i, (F u).arc i '' Icc (0 : ℝ) 1 = (fun x => H (x, σ u)) '' (T.arc i '' Icc 0 1) :=
    fun u i => by
    rw [image_image]
    exact image_congr (hgm i u)
  have hcar : ∀ u, (F u).carrier = (fun x => H (x, σ u)) '' T.carrier := fun u => by
    simp only [BalancedTangle.carrier, image_union, image_iUnion, harc, ← range_comp]
    rfl
  have hfix : ∀ u, ∀ x ∈ endDiscs, H (x, σ u) = x := fun u x hx =>
    hbd _ (hσI u) _ ⟨endDiscs_subset_cylinder hx,
      fun h => notMem_endDiscs_of_mem_openCylinder h hx⟩
  refine ⟨F, hg, hcirc, ?_, ?_, fun u i => ⟨(hgm i u h0).trans (hfix u _ (T.arc_zero_mem i)),
    (hgm i u h1).trans (hfix u _ (T.arc_one_mem i))⟩⟩
  · rw [hcar, hσ, Real.smoothTransition.zero]
    exact (image_congr fun x hx => hid x (carrier_subset_cylinder T hx)).trans (image_id _)
  · rw [hcar, hσ, Real.smoothTransition.one, hend]

/-- **Isotopies fixing the boundary are isotopies of tangles.** -/
theorem isotopic_of_isotopicRelBoundary (h : T.IsotopicRelBoundary T') : T.Isotopic T' :=
  let ⟨F, harc, hcircle, h0, h1, hend⟩ := exists_family_of_isotopicRelBoundary h
  have hend' : ∀ u v i, ∀ s ∈ ({0, 1} : Set ℝ), (F u).arc i s = (F v).arc i s := by
    intro u v i s hs
    rcases hs with rfl | rfl
    exacts [(hend u i).1.trans (hend v i).1.symm, (hend u i).2.trans (hend v i).2.symm]
  Relation.EqvGen.rel _ _ ⟨F, harc, hcircle, h0, h1, fun u v i j s hs t ht _ h => by
    rwa [← hend' u v i s hs, ← hend' u v j t ht]⟩

end FurtherTheorems.BraidDetection

end
