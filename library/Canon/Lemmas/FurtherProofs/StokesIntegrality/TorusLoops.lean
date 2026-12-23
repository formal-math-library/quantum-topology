/-
Normal loops along a direction of a torus cusp.
-/
import Canon.Lemmas.Jordan.SimpleLoopPeriod
import Canon.Lemmas.FurtherProofs.StokesIntegrality.LevelCurves
import Canon.Lemmas.Topology.FiniteUnionComponents

/-!
# Loops in a given direction

On a triangulated torus `S¹ × S¹` some simple normal curve runs once along the first factor, in one
of the two senses, and does not wind along the second: a level curve of the second coordinate whose
class does not vanish.
-/

noncomputable section

open TuraevViro TuraevViro.GluedTetrahedra TuraevViro.GluedTetrahedra.CuspLoop Set Topology
open SpineCalculus SpineCalculus.Peripheral
open scoped unitInterval

namespace FurtherProofs.StokesIntegrality

/-- A path in the circle lifts to the real line. -/
theorem exists_lift_unitInterval (f : C(I, Circle)) :
    ∃ F : C(I, ℝ), ∀ s, Circle.exp (F s) = f s := by
  obtain ⟨e₀, he₀⟩ := Circle.exp_surjective (f 0)
  exact ⟨Circle.isCoveringMap_exp.liftPath f e₀ he₀.symm,
    congrFun (Circle.isCoveringMap_exp.liftPath_lifts f e₀ he₀.symm)⟩

universe u

variable {M : Type u} [TopologicalSpace M] {T : GluedTetrahedra M}

/-- **The displacement of the class of a loop** is that along a simple curve of the loop. -/
theorem displacementOn_loopClass (hT : T.IsOrientedIdeal) (ℓ : C(T.truncationSurface, Circle))
    {L : T.CuspLoop} {x : M} {γ : Path x x} (hγ : L.IsSimpleRealization γ) (F : C(I, ℝ))
    (hF : ∀ s hs, Circle.exp (F s) = ℓ ⟨γ s, hs⟩) :
    displacementOn ℓ (fluxClass hT rfl (loopClass L)) = (F 1 - F 0) / (2 * Real.pi) := by
  classical
  have hI := hT.1
  choose G hG using exists_triangle_lift hI ℓ
  obtain ⟨x₀, γ₀, hγ₀⟩ := exists_isRealization L
  have hpath : ∀ i s,
      γ₀ (time i s) = chordSpot L (fun _ => CuspLoop.half) (fun _ => CuspLoop.half) i s := by
    intro i s
    rw [chordSpot_eq]
    exact ((Path.extend_apply γ₀ (time i s).2).symm.trans (hγ₀ i s)).trans
      (congrArg (fun p => T.homeo (Quot.mk _ p))
        (Sigma.subtype_ext rfl (chordPoint_half _ _).symm))
  have hmem : ∀ s, γ₀ s ∈ T.truncationSurface := fun s => by
    rcases s.2.2.lt_or_eq with hs | hs
    · obtain ⟨i, s', -, rfl⟩ := exists_time L hs
      rw [hpath]
      exact surfaceMap_mem _ (hI _ _)
    · obtain rfl : s = 1 := Subtype.ext hs
      rw [γ₀.target, ← γ₀.source]
      obtain ⟨i, s', -, h⟩ := exists_time L (t := 0) (by simp)
      rw [← h, hpath]
      exact surfaceMap_mem _ (hI _ _)
  obtain ⟨F₀, hF₀⟩ := exists_lift_unitInterval
    (ℓ.comp ⟨fun s => ⟨γ₀ s, hmem s⟩, γ₀.continuous.subtype_mk _⟩)
  rw [← lift_sub_eq_of_isSimpleRealization hI ℓ hγ₀ hγ F₀ F (fun s _ => hF₀ s) hF,
    sum_lift_chord hI ℓ G hG _ _ γ₀ hpath F₀ fun s _ => hF₀ s,
    show loopClass L = QuotientAddGroup.mk ⟨loopFlux L, loopFlux_mem_peripheralCycles L⟩ from rfl,
    fluxClass_mk, chainClass_peripheralChain hI]
  simp only [map_sum, map_zsmul, displacementOn_spoke hI ℓ _ _ _ (hG _ _), zsmul_eq_mul]
  have hswap : ∀ g : T.Tet → Fin 4 → Fin 4 → ℝ,
      ∑ t, ∑ a, ∑ b, (loopFlux L t a b : ℝ) * g t a b = ∑ i,
        (g (L.step i).1 ((L.step i).2 0) ((L.step i).2 3) -
          g (L.step i).1 ((L.step i).2 0) ((L.step i).2 2)) := fun g => by
    simp only [← Fintype.sum_prod_type']
    simp only [loopFlux, Int.cast_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp [sub_mul, Finset.sum_sub_distrib, exitSide, entrySide]
  rw [hswap, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hend : ∀ (s : I) (k : Fin 4), (s : ℝ) = (if k = 3 then 1 else 0) → (k = 2 ∨ k = 3) →
      chordDot (L.step i).2 CuspLoop.half CuspLoop.half s =
        midDot ((L.step i).2 0) ((L.step i).2 k) := by
    intro s k hs hk
    refine Subtype.ext (funext fun d => ?_)
    obtain ⟨d, rfl⟩ := (L.step i).2.surjective d
    show chordPoint _ _ _ _ _ = _
    rw [chordPoint_half]
    rcases hk with rfl | rfl <;>
      fin_cases d <;> simp [segmentPoint, midDot, hs]
  rw [hend 0 2 (by simp) (Or.inl rfl), hend 1 3 (by simp) (Or.inr rfl)]
  ring

/-- **A simple normal curve along the first factor** of one of the tori that make up the truncation
surface. -/
theorem exists_loop_along_fst (hT : T.IsTorusCusped) {r : ℕ} {e : Fin r → Circle × Circle → M}
    (he : ∀ i, IsEmbedding (e i)) (hd : Pairwise (Function.onFun Disjoint fun i => range (e i)))
    (hu : ⋃ i, range (e i) = T.truncationSurface) (i : Fin r) :
    ∃ (L : T.CuspLoop) (P : M) (γ : Path P P), L.IsSimpleRealization γ ∧ ∃ a b : C(I, ℝ),
      (∀ s, γ s = e i (Circle.exp (a s), Circle.exp (b s))) ∧ b 1 = b 0 ∧
        (a 1 - a 0 = 2 * Real.pi ∨ a 1 - a 0 = -(2 * Real.pi)) := by
  have := t2Space T
  have hpi := Real.two_pi_pos
  -- the coordinates of the tori
  obtain ⟨ℓ, hℓ⟩ := exists_isTorusCoordinates (S := T.truncationSurface) he hd hu
  have hℓ₁ : ∀ w hw, ℓ (i, false) ⟨e i w, hw⟩ = w.1 := fun w _ => hℓ.apply_self i false w
  have hℓ₂ : ∀ w hw, ℓ (i, true) ⟨e i w, hw⟩ = w.2 := fun w _ => hℓ.apply_self i true w
  have hmem : ∀ w, e i w ∈ T.truncationSurface := hℓ.mem i
  -- a level curve of the second one
  choose G hG using exists_triangle_lift hT.1.1 (ℓ (i, true))
  have hG : IsTriangleLift (ℓ (i, true)) G := hG
  obtain ⟨H, hH, θ, hθ⟩ := hG.exists_fits hT.1.1
  obtain ⟨x, hx⟩ := hG.exists_loopClass_ne_zero hT.1 hH (by
    rintro ⟨F, hF⟩
    let f : C(Circle, ℝ) := F.comp ⟨fun w => ⟨e i (1, w), hmem _⟩,
      ((he i).continuous.comp (by fun_prop)).subtype_mk _⟩
    have hf : ∀ t : ℝ, Circle.exp (f (Circle.exp t)) = ContinuousMap.id Circle (Circle.exp t) :=
      fun t => (hF _).trans (hℓ₂ _ _)
    have h := Circle.lift_add_two_pi (F := fun t : ℝ => f (Circle.exp t)) (by fun_prop) hf 0
    rw [Circle.degree_id, Circle.exp_add, Circle.exp_two_pi, mul_one] at h
    simp at h)
  obtain ⟨P, γ, hinj, hγ⟩ := CornerHeight.exists_levelCurve hT.1 x
  set L := CornerHeight.loop hT.1 x
  have hsimple : L.IsSimpleRealization γ := ⟨hinj, _, _, fun i s =>
    (Path.extend_apply γ (time i s).2).trans ((hγ i s).trans (chordSpot_eq _ _ _ i s))⟩
  have hγS : ∀ s, γ s ∈ T.truncationSurface := fun s => by
    rcases s.2.2.lt_or_eq with hs | hs
    · obtain ⟨i, s', -, rfl⟩ := exists_time L hs
      rw [hγ]
      exact surfaceMap_mem _ (hT.1.1 _ _)
    · obtain rfl : s = 1 := Subtype.ext hs
      rw [γ.target, ← γ.source]
      obtain ⟨i, s', -, h⟩ := exists_time L (t := 0) (by simp)
      rw [← h, hγ]
      exact surfaceMap_mem _ (hT.1.1 _ _)
  -- it lies on this torus, since the heights are constant on the triangles of the other ones
  have hsub := fun A (hA : IsPreconnected A) hAS j hj =>
    hA.subset_of_subset_iUnion_of_pairwise_disjoint (i := j)
      (fun j => (isCompact_range (he j).continuous).isClosed) hd (hu.ge.trans' hAS) hj
  have hγe : ∀ s, γ s ∈ range (e i) := by
    have := isPreconnected_iff_preconnectedSpace.1
      (convex_trianglePoints (x.1.2.1 0)).isPreconnected
    let f : C(trianglePoints (x.1.2.1 0), M) := triangleMap T x.1.1 (x.1.2.1 0)
    have hf : range f ⊆ T.truncationSurface := by
      rintro _ ⟨y, rfl⟩
      exact surfaceMap_mem _ (hT.1.1 _ _)
    have h0 : γ (time 0 0) ∈ range f := ⟨chordDot x.1.2.1 _ _ 0, (hγ 0 0).symm⟩
    obtain ⟨j, hj⟩ := mem_iUnion.1 (hu.ge (hf h0))
    obtain rfl : j = i := by
      by_contra hji
      have h := hsub _ (isPreconnected_range f.continuous) hf j ⟨_, h0, hj⟩
      have hc : ∀ c c', H.val x.1.1 (x.1.2.1 0) c = H.val x.1.1 (x.1.2.1 0) c' := fun c c' => by
        rw [hθ, hθ]
        have h1 := sub_eq_sub_of_lifts (G x.1.1 (x.1.2.1 0)) 0 (fun y => by
          obtain ⟨w, hw⟩ := h (mem_range_self y)
          rw [hG _ _ _ (surfaceMap_mem _ (hT.1.1 _ _))]
          refine (congrArg (ℓ (i, true)) (Subtype.ext hw.symm)).trans
            ((hℓ.apply_of_ne i j true w hji).trans ?_)
          simp) (cornerDot _ c') (cornerDot _ c)
        rw [sub_eq_zero.1 (h1.trans (by simp))]
      rcases CornerHeight.corner_cases x with h' | h'
      · exact absurd (h'.1.trans h'.2.1) (hc _ _).ge.not_gt
      · exact absurd (h'.2.1.trans h'.1) (hc _ _).ge.not_gt
    exact range_subset_iff.1
      (hsub _ (isPreconnected_range γ.continuous) (range_subset_iff.2 hγS) j ⟨_, ⟨_, rfl⟩, hj⟩)
  let γS : C(I, T.truncationSurface) := ⟨fun s => ⟨γ s, hγS s⟩, γ.continuous.subtype_mk _⟩
  obtain ⟨a, ha⟩ := exists_lift_unitInterval ((ℓ (i, false)).comp γS)
  obtain ⟨b, hb⟩ := exists_lift_unitInterval ((ℓ (i, true)).comp γS)
  have hab : ∀ s, γ s = e i (Circle.exp (a s), Circle.exp (b s)) := fun s => by
    obtain ⟨w, hw⟩ := hγe s
    rw [ha, hb, ← hw]
    refine congrArg (e i) (Prod.ext ?_ ?_)
    · exact ((congrArg (ℓ (i, false)) (Subtype.ext hw.symm)).trans (hℓ₁ w (hmem w))).symm
    · exact ((congrArg (ℓ (i, true)) (Subtype.ext hw.symm)).trans (hℓ₂ w (hmem w))).symm
  have hb1 : b 1 = b 0 := CornerHeight.lift_levelCurve_eq hT.1 hG hH x γ hγ b fun s _ => hb s
  refine ⟨L, P, γ, hsimple, a, b, hab, hb1, ?_⟩
  obtain ⟨p, hp⟩ : ∃ p : ℤ, a 1 = a 0 + p * (2 * Real.pi) := Circle.exp_eq_exp.1 (by
    rw [ha, ha]
    exact congrArg (ℓ (i, false)) (Subtype.ext (γ.target.trans γ.source.symm)))
  have hp0 : p ≠ 0 := by
    rintro rfl
    refine hx (displacementVec_fluxClass_injective hT rfl he hu hℓ ?_)
    dsimp only
    rw [map_zero, map_zero]
    funext k
    obtain ⟨j, c⟩ := k
    rw [Pi.zero_apply]
    change displacementOn (ℓ (j, c)) (fluxClass hT.1 rfl (loopClass L)) = 0
    rcases eq_or_ne i j with rfl | hij
    · cases c
      · rw [displacementOn_loopClass hT.1 _ hsimple a fun s _ => ha s, hp]
        simp
      · rw [displacementOn_loopClass hT.1 _ hsimple b fun s _ => hb s, hb1]
        simp
    · rw [displacementOn_loopClass hT.1 _ hsimple 0 fun s hs => ?_]
      · simp
      · obtain ⟨w, hw⟩ := hγe s
        refine Eq.trans ?_ ((hℓ.apply_of_ne j i c w hij).symm.trans
          (congrArg (ℓ (j, c)) (Subtype.ext hw)))
        simp
  -- a simple curve runs once along its direction
  have ha' : Continuous fun s : ℝ => IccExtend zero_le_one a s := a.continuous.Icc_extend'
  have hb' : Continuous fun s : ℝ => IccExtend zero_le_one b s := b.continuous.Icc_extend'
  have h1 := Jordan.eq_one_or_neg_one_of_simple_loop
    (c := fun s => ((IccExtend zero_le_one a s / (2 * Real.pi) : ℝ) : ℂ) +
      ((IccExtend zero_le_one b s / (2 * Real.pi) : ℝ) : ℂ) * Complex.I)
    (by fun_prop) (p := 1) (q := 0) (j := p) (μ := 1) (by simp) one_ne_zero hp0 (by
      have e1 : IccExtend zero_le_one a 1 = a 1 := IccExtend_right zero_le_one a
      have e0 : IccExtend zero_le_one a 0 = a 0 := IccExtend_left zero_le_one a
      have f1 : IccExtend zero_le_one b 1 = b 1 := IccExtend_right zero_le_one b
      have f0 : IccExtend zero_le_one b 0 = b 0 := IccExtend_left zero_le_one b
      rw [e1, e0, f1, f0, hb1, hp, add_div, mul_div_assoc, div_self hpi.ne']
      push_cast
      ring) fun s hs t ht m n h => ?_
  · rcases h1 with rfl | rfl
    · exact Or.inl (by rw [hp]; push_cast; ring)
    · exact Or.inr (by rw [hp]; push_cast; ring)
  · have hs' : s ∈ I := ⟨hs.1, hs.2.le⟩
    have ht' : t ∈ I := ⟨ht.1, ht.2.le⟩
    rw [IccExtend_of_mem zero_le_one a hs', IccExtend_of_mem zero_le_one b hs',
      IccExtend_of_mem zero_le_one a ht', IccExtend_of_mem zero_le_one b ht'] at h
    have hre := congrArg Complex.re h
    have him := congrArg Complex.im h
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re, Complex.ofReal_im,
      Complex.I_im, Complex.intCast_re, Complex.intCast_im, Complex.add_im, Complex.mul_im]
      at hre him
    refine congrArg Subtype.val (@hinj ⟨s, hs'⟩ hs.2 ⟨t, ht'⟩ ht.2 ?_)
    have h1 : a ⟨s, hs'⟩ = a ⟨t, ht'⟩ + m * (2 * Real.pi) := by
      field_simp at hre
      linarith
    have h2 : b ⟨s, hs'⟩ = b ⟨t, ht'⟩ + n * (2 * Real.pi) := by
      field_simp at him
      linarith
    rw [hab, hab, Circle.exp_eq_exp.2 ⟨m, h1⟩, Circle.exp_eq_exp.2 ⟨n, h2⟩]

end FurtherProofs.StokesIntegrality

end
