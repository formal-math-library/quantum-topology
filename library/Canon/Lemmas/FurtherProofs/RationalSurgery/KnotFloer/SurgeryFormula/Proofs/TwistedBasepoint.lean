/-
The far basepoint and the point below the meridian for a twisted system without turns.
-/
import Canon.Lemmas.FloerAnalysis.SURG.Plus.Jumps
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.TwistedLevels

/-!
# The two basepoints without turns

Let the region of the far basepoint in the picture hold the band right of the longitude and below
the meridian.  For a twisted system with `a = 0` the slots of the second curve are left of some
radius near the longitude and its strands move half a turn down to the middle, so they leave that
quadrant free beside this radius and along the height of the point below the meridian.  So the
basepoint and that point lie in one region of the lower circles, the second family and the cores,
and every domain of these has one multiplicity at them.

## Main results

* `KnotFloer.SurgeryFormula.IsTwistedSystem.wPoint_mem_region`: one region.
* `KnotFloer.SurgeryFormula.IsTwistedSystem.isTriangleMultiplicity_wPoint`,
  `isClassMultiplicity_wPoint`: one multiplicity.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Manifold3 Manifold3.TunnelFilling FloerAnalysis FloerAnalysis.Surgery
  FurtherProofs.RationalSurgery.FloerAnalysis.Surgery HeegaardFloer HeegaardFloer.CurveFamily

noncomputable section

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open _root_.KnotFloer.SurgeryFormula
open FurtherProofs.RationalSurgery

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace E3 Y] {L : Knot.Link (𝓡 3) Y 1}
  {t : ℕ} {T : Knot.Tube L} {φT : Fin t → E3 → Y} {S : Type} [TopologicalSpace S]
  [ChartedSpace ℂ S] [RiemannSurface S] {ι : S → Y} {F : WindingFrame S (t + 1)} {a₀ δ₀ : ℝ}
  {σ : ℝ × ℝ → ℝ} {q : ℕ} {n : ℤ} {m a : ℕ} {ε b c η φ : ℝ} {γ δ : Circle → S}
  {e : ℕ} {cs : Fin e → Circle → S} {Q K C : Set S} {circ : S → Fin (t + 1)} {lo hi : S → ℝ}
  {ch : S → OpenPartialHomeomorph (univ : Set S) ℂ} {qf : S → ZMod 4 → S} {z : Finset S} {p : S}
  {R : Set ℝ}

namespace IsTwistedSystem

omit [RiemannSurface S] in
/-- **One region**: without turns the point below the meridian is in the region of the far
basepoint off the lower circles, the second family and the cores. -/
theorem wPoint_mem_region (D : IsTwistedSystem T φT ι F a₀ δ₀ σ q n m a ε b c η φ γ δ)
    (P : IsFarPicture F cs Q K C circ lo hi ch qf z p R) (G : IsFarGap T φT ι F σ (K ∪ C) R η)
    (ha : a = 0) {η₀ : ℝ} (hη₀ : 0 < η₀)
    (hquad : ∀ s ∈ Ioo F.s₀ (F.s₀ + η₀), ∀ x ∈ Ioo (-1 : ℝ) 0, F.band F.μ (s, x) ∈
      connectedComponentIn (univ \ (circleSet F.lower ∪ circleSet cs)) p) :
    F.wPoint ∈ connectedComponentIn
      ((univ \ (circleSet F.lower ∪ circleSet (fractionalFamily F δ))) \ circleSet F.core) p := by
  subst ha
  have hπ := Real.pi_pos
  have hcont : Continuous (F.band F.μ) := (F.isBand F.μ).contMDiff.continuous
  set s' := (b + ε * q + min (F.s₀ + η) (F.s₀ + π)) / 2 with hs'
  have hmin : b + ε * q < min (F.s₀ + η) (F.s₀ + π) := lt_min D.lt_gap D.lt_half
  have h1 : b + ε * q < s' := by rw [hs']; linarith
  have h2 : s' < F.s₀ + η := by linarith [min_le_left (F.s₀ + η) (F.s₀ + π)]
  have h3 : s' < F.s₀ + π := by linarith [min_le_right (F.s₀ + η) (F.s₀ + π)]
  have h0 : F.s₀ < s' := by
    linarith [D.radius_lt, D.neg, mul_nonneg D.width_pos.le (Nat.cast_nonneg (α := ℝ) q)]
  have hlev : ∀ x, F.s₀ ≤ x → x ≤ s' → ∀ i, x ∉ F.level F.μ i := fun x hx hx' i hm => by
    have := G.level i x hm 0
    rw [Int.cast_zero, zero_mul, add_zero, abs_of_nonneg (by linarith)] at this
    linarith
  obtain ⟨r, hr, k, hk⟩ := D.exists_top_radius P G h1 h2 h3
  set r' := r + k * (2 * π) with hr'
  have hr0 : F.s₀ < r' := not_le.1 fun h =>
    (hk F.s₀ (mem_uIcc.2 (Or.inr ⟨h, h0.le⟩))).2.1 0 (by simp)
  have hr2 : r' < F.s₀ + 2 * π := not_le.1 fun h =>
    (hk (F.s₀ + 2 * π) (mem_uIcc.2 (Or.inl ⟨by linarith, h⟩))).2.1 1 (by simp)
  -- in the picture: from the quadrant to the far point of the radius
  set s₁ := F.s₀ + min η₀ (s' - F.s₀) / 2 with hs₁
  have hm0 : 0 < min η₀ (s' - F.s₀) := lt_min hη₀ (by linarith)
  have h4 : s₁ ∈ Ioo F.s₀ (F.s₀ + η₀) :=
    ⟨by linarith, by linarith [min_le_left η₀ (s' - F.s₀)]⟩
  have h5 : s₁ ≤ s' := by linarith [min_le_right η₀ (s' - F.s₀)]
  set U₀ := univ \ (circleSet F.lower ∪ circleSet cs) with hU₀
  have hv := hquad s₁ h4 (-(15 / 16)) ⟨by norm_num, by norm_num⟩
  have hseg₀ : (fun x => F.band F.μ (x, -(15 / 16))) '' uIcc s₁ r' ⊆ U₀ := by
    rintro _ ⟨x, hx, rfl⟩
    have hx1 : |(-(15 / 16) : ℝ)| < 1 := by norm_num
    obtain ⟨hxl, hxr⟩ : min s₁ r' ≤ x ∧ x ≤ max s₁ r' := hx
    have hx0 : F.s₀ < x := (lt_min h4.1 hr0).trans_le hxl
    have hx2 : x < F.s₀ + 2 * π := hxr.trans_lt (max_lt (by linarith) hr2)
    refine ⟨trivial, ?_⟩
    rintro (h | h)
    · obtain ⟨i, hi⟩ := mem_iUnion.1 h
      have hi' := ((F.isRadial F.μ).mem_iff i (x, -(15 / 16)) hx1).1 hi
      rcases le_or_gt x s' with h' | h'
      · exact hlev x hx0.le h' i hi'
      · exact (hk x (mem_uIcc.2 (Or.inl ⟨h'.le, hxr.trans (by
          rcases max_choice s₁ r' with e | e <;> linarith)⟩))).1 i hi'
    · rw [P.picture] at h
      rcases h with h | ⟨u, hu⟩
      · exact F.band_notMem_core hx1 (by norm_num) h
      · obtain ⟨-, l, hl⟩ := F.eq_of_long_eq hx1 hu
        have hl0 : (0 : ℝ) < l := by nlinarith
        have hl1 : (l : ℝ) < 1 := by nlinarith
        have : 0 < l := by exact_mod_cast hl0
        have : l < 1 := by exact_mod_cast hl1
        omega
  have hfar₀ : F.band F.μ (r', -(15 / 16)) ∈ connectedComponentIn U₀ p := by
    rw [connectedComponentIn_eq hv]
    exact (isPreconnected_uIcc.image _ (hcont.comp (by fun_prop)).continuousOn
      ).subset_connectedComponentIn ⟨s₁, left_mem_uIcc, rfl⟩ hseg₀ ⟨r', right_mem_uIcc, rfl⟩
  have hQ : F.band F.μ (r', -(15 / 16)) ∈ Q := by
    rw [hr', (F.isBand F.μ).periodic_int]
    exact (P.radii_far r hr).1
  -- off the families
  set U := (⋃ i, circleSet (families F φ γ δ i))ᶜ with hU
  set V := (univ \ (circleSet F.lower ∪ circleSet (fractionalFamily F δ))) \ circleSet F.core
  have hsub : (U₀ \ ⋃ i ∈ {i : Fin 4 | i ≠ 0}, circleSet (families F φ γ δ i)) ⊆ U := by
    intro x hx hm
    obtain ⟨i, hi⟩ := mem_iUnion.1 hm
    rcases eq_or_ne i 0 with rfl | hne
    exacts [hx.1.2 (Or.inl hi), hx.2 (mem_biUnion hne hi)]
  have hfar : F.band F.μ (r', -(15 / 16)) ∈ connectedComponentIn U p :=
    connectedComponentIn_mono p hsub (P.far.join _ (disjoint_iUnion₂_left.2 fun i hi =>
      (D.disjoint_compact P G hi).mono_right subset_union_left) p P.base_mem _ hQ hfar₀)
  have htop : F.band F.μ (s', -(1 / 2)) ∈ connectedComponentIn U p := by
    have h := D.band_mem_region G (θ := -(1 / 2)) (Or.inl ⟨by norm_num, le_rfl⟩) hr k
      fun x hx => ⟨(hk x hx).1, (hk x hx).2.2⟩
    rw [if_pos (by norm_num)] at h
    rw [connectedComponentIn_eq hfar, ← connectedComponentIn_eq h]
    exact mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨_, h⟩)
  have hUV : U ⊆ V := fun x hx =>
    ⟨⟨trivial, fun h => hx (h.elim (fun h => mem_iUnion.2 ⟨0, h⟩) fun h => mem_iUnion.2 ⟨2, h⟩)⟩,
      fun h => hx (mem_iUnion.2 ⟨3, h⟩)⟩
  -- down beside the slots and left to the radius
  have hoff : ∀ x y, (x = s' ∧ y ∈ Icc (-(1 / 2) : ℝ) (-(1 / 4))) ∨
      (y = -(1 / 4) ∧ x ∈ Icc F.s₀ s') → F.band F.μ (x, y) ∈ V := by
    intro x y hxy
    have hx : F.s₀ ≤ x ∧ x ≤ s' := by
      rcases hxy with ⟨rfl, -⟩ | ⟨-, h⟩
      exacts [⟨h0.le, le_rfl⟩, h]
    have hy : -(1 / 2) ≤ y ∧ y ≤ -(1 / 4) := by
      rcases hxy with ⟨-, h⟩ | ⟨rfl, -⟩
      exacts [h, ⟨by norm_num, le_rfl⟩]
    have hy1 : |y| < 1 := abs_lt.2 ⟨by linarith, by linarith⟩
    refine ⟨⟨trivial, ?_⟩, F.band_notMem_core hy1 (by linarith)⟩
    rintro (h | h)
    · obtain ⟨i, hi⟩ := mem_iUnion.1 h
      exact hlev x hx.1 hx.2 i (((F.isRadial F.μ).mem_iff i (x, y) hy1).1 hi)
    · obtain ⟨j, u, hu⟩ := mem_iUnion.1 h
      rcases eq_or_ne j F.μ with rfl | hj
      · rw [fractionalFamily_self] at hu
        obtain ⟨l, hl⟩ := (D.second.curve.band_mem_middle_iff D.second.strands D.second.frame
          D.second.injective (abs_le.2 ⟨by linarith, by linarith⟩)).1 ⟨u, hu⟩
        rw [twistLevel, turnLevel_of_le (by linarith)] at hl
        have hmono := monotone_twistDescent D.turns_lt
        have e0 : 0 ≤ twistDescent m 0 y :=
          (twistDescent_of_le le_rfl).symm.le.trans (hmono hy.1)
        have em : twistDescent m 0 (-(1 / 4)) = π := by
          rw [twistDescent_middle ⟨le_rfl, by norm_num⟩]
          simp
        have e1 : twistDescent m 0 y ≤ π := em ▸ hmono hy.2
        obtain ⟨g1, g2⟩ := slotLevel_mem D.first.strands.pos D.width_pos l
        rcases le_or_gt (l / (q : ℤ)) 0 with hd | hd
        · have : ((l / q : ℤ) : ℝ) ≤ 0 := by exact_mod_cast hd
          rcases hxy with ⟨rfl, -⟩ | ⟨rfl, -⟩
          · nlinarith [D.neg]
          · rw [em] at hl
            nlinarith [D.neg, D.lt_half, hx.1]
        · have : (1 : ℝ) ≤ (l / q : ℤ) := by exact_mod_cast hd
          nlinarith [D.radius_lt, hx.2]
      · obtain ⟨v, rfl⟩ := Circle.exp_surjective u
        rw [fractionalFamily_exp δ hj] at hu
        exact hj (F.band_disjoint j F.μ _ _ ((translateHeight_spec.2.2 v).trans_lt (by norm_num))
          hy1 hu)
  set Z := (fun y => F.band F.μ (s', y)) '' Icc (-(1 / 2)) (-(1 / 4)) ∪
    (fun x => F.band F.μ (x, -(1 / 4))) '' Icc F.s₀ s'
  have hZc : IsPreconnected Z :=
    (isPreconnected_Icc.image _ (hcont.comp (by fun_prop)).continuousOn).union _
      ⟨-(1 / 4), ⟨by norm_num, le_rfl⟩, rfl⟩ ⟨s', ⟨h0.le, le_rfl⟩, rfl⟩
      (isPreconnected_Icc.image _ (hcont.comp (by fun_prop)).continuousOn)
  have hZV : Z ⊆ V := by
    rintro _ (⟨y, hy, rfl⟩ | ⟨x, hx, rfl⟩)
    exacts [hoff _ _ (Or.inl ⟨rfl, hy⟩), hoff _ _ (Or.inr ⟨rfl, hx⟩)]
  rw [connectedComponentIn_eq (connectedComponentIn_mono p hUV htop)]
  exact hZc.subset_connectedComponentIn (Or.inl ⟨-(1 / 2), ⟨le_rfl, by norm_num⟩, rfl⟩) hZV
    (Or.inr ⟨F.s₀, ⟨le_rfl, h0.le⟩, rfl⟩)

variable [Nonempty S] (D : IsTwistedSystem T φT ι F a₀ δ₀ σ q n m a ε b c η φ γ δ)
  (P : IsFarPicture F cs Q K C circ lo hi ch qf z p R) (G : IsFarGap T φT ι F σ (K ∪ C) R η)
  (ha : a = 0) {η₀ : ℝ} (hη₀ : 0 < η₀)
  (hquad : ∀ s ∈ Ioo F.s₀ (F.s₀ + η₀), ∀ x ∈ Ioo (-1 : ℝ) 0, F.band F.μ (s, x) ∈
    connectedComponentIn (univ \ (circleSet F.lower ∪ circleSet cs)) p)

include D P G ha hη₀ hquad

/-- **One multiplicity** of a class of triangles at the two basepoints. -/
theorem isTriangleMultiplicity_wPoint {x y v : SymmetricProductSpace S (t + 1)}
    (ψ : TriangleClass (torus (range ∘ F.lower)) (torus (range ∘ fractionalFamily F δ))
      (torus (range ∘ F.core)) x y v) (i : ℤ) :
    IsTriangleMultiplicity F.wPoint ψ i ↔ IsTriangleMultiplicity p ψ i := by
  have hw := D.wPoint_mem_region P G ha hη₀ hquad
  have hp := connectedComponentIn_nonempty_iff.1 ⟨_, hw⟩
  have hw' := connectedComponentIn_subset _ _ hw
  obtain ⟨f, hdom, hmult⟩ :=
    Plus.exists_triangleDomain (b := fractionalFamily F δ) F.isCurveFamily_lower
      (D.isCurveFamily 2) F.isCurveFamily_core ψ
  rw [hmult _ (fun h => hw'.1.2 (Or.inl h)) (fun h => hw'.1.2 (Or.inr h)) hw'.2 i,
    hmult _ (fun h => hp.1.2 (Or.inl h)) (fun h => hp.1.2 (Or.inr h)) hp.2 i, hdom.const p hp _ hw]

/-- **One multiplicity** of a class of discs of the second family at the two basepoints. -/
theorem isClassMultiplicity_wPoint {x y : SymmetricProductSpace S (t + 1)}
    (ψ : WhitneyClass (torus (range ∘ F.lower)) (torus (range ∘ fractionalFamily F δ)) x y)
    (i : ℤ) :
    IsClassMultiplicity (range ∘ F.lower) (range ∘ fractionalFamily F δ) F.wPoint ψ i ↔
      IsClassMultiplicity (range ∘ F.lower) (range ∘ fractionalFamily F δ) p ψ i := by
  have hw := D.wPoint_mem_region P G ha hη₀ hquad
  have hp := connectedComponentIn_nonempty_iff.1 ⟨_, hw⟩
  have hw' := connectedComponentIn_subset _ _ hw
  obtain ⟨f, hconst, -, -, hmult⟩ :=
    Plus.exists_discDomain (b := fractionalFamily F δ) F.isCurveFamily_lower
      (D.isCurveFamily 2) ψ
  rw [hmult _ (fun h => hw'.1.2 (Or.inl h)) (fun h => hw'.1.2 (Or.inr h)) i,
    hmult _ (fun h => hp.1.2 (Or.inl h)) (fun h => hp.1.2 (Or.inr h)) i,
    hconst p hp.1.2 _ (connectedComponentIn_mono p (fun _ hu => hu.1.2) hw)]

end IsTwistedSystem

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end
