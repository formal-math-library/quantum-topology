/-
Surgery by gluing an open piece to the product of a manifold with the line.
-/
import Canon.Lemmas.Manifold.OpenGluing
import Canon.Lemmas.FurtherProofs.RationalSurgery.Bordism.OpenSurgery.LevelEnd

/-!
# Surgery by open gluing

Let `N` be a closed oriented manifold, `P` an oriented manifold without boundary of one dimension
more, and `R` an overlap, openly embedded in `ℝ × N` at positive times and in `P`.  The glued
manifold carries a height which is `0` at negative times.  Where it is at most a regular value
`c` and the time is at least `-1` it is a bordism from `N` to the level `c`, so every pair of
maps of the two pieces which agree on the overlap gives a map bordant to the one on `N`, with
values among those at the level `c`.

## Main results

* `BordismB.exists_isBordantMap_openGluing`: the bordism.
-/

open scoped Manifold ContDiff Topology
open Set Function Module

noncomputable section

namespace FurtherProofs.RationalSurgery.BordismB

open _root_.BordismB

/-- The glued space of two σ-compact spaces is σ-compact. -/
theorem sigmaCompactSpace_openGluing {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [SigmaCompactSpace M] [SigmaCompactSpace N] (D : Manifold.OpenGluing M N) :
    SigmaCompactSpace D.Space := by
  refine isSigmaCompact_univ_iff.1 ?_
  rw [← D.surjective_proj.range_eq]
  exact isSigmaCompact_range D.continuous_proj

/-- **Surgery by open gluing.** -/
theorem exists_isBordantMap_openGluing {m : ℕ} (N : ClosedOrientedManifold m)
    [Nonempty N.carrier] {P : Type} [TopologicalSpace P] [T2Space P] [SigmaCompactSpace P]
    [ChartedSpace (EuclideanHalfSpace (m + 1)) P] [IsManifold (𝓡∂ (m + 1)) ∞ P]
    [BoundarylessManifold (𝓡∂ (m + 1)) P] (oP : Manifold.Orientation (𝓡∂ (m + 1)) P)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {R : Type} [TopologicalSpace R] [ChartedSpace H R] [IsManifold I 1 R] [Nonempty R]
    (oR : Manifold.Orientation I R) (a : R → ℝ × N.carrier) (b : R → P)
    (hai : Injective a) (hbi : Injective b)
    (had : ∀ r, IsLocalDiffeomorphAt I (𝓘(ℝ, ℝ).prod (𝓡 m)) ∞ a r)
    (hbd : ∀ r, IsLocalDiffeomorphAt I (𝓡∂ (m + 1)) ∞ b r)
    (hao : ∀ r, oR.PreservesAt (Manifold.lineOrientation.prod N.orientation) a r)
    (hbo : ∀ r, oR.PreservesAt oP b r)
    (hapos : ∀ r, 0 < (a r).1)
    (hsep : ∀ q, q ∉ range a → ∀ y, y ∉ range b → ∃ (A : Set (ℝ × N.carrier)) (B : Set P),
      IsOpen A ∧ IsOpen B ∧ q ∈ A ∧ y ∈ B ∧ ∀ r, a r ∈ A → b r ∉ B)
    (hL : ℝ × N.carrier → ℝ) (hP : P → ℝ)
    (hLs : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 m)) 𝓘(ℝ, ℝ) ∞ hL)
    (hPs : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) ∞ hP)
    (hagree : ∀ r, hL (a r) = hP (b r)) (hL0 : ∀ q : ℝ × N.carrier, q.1 ≤ 0 → hL q = 0)
    {c δ₀ : ℝ} (hδ₀ : 0 < δ₀) (hδc : δ₀ < c)
    (hregL : ∀ q, hL q = c → Surjective (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 m)) 𝓘(ℝ, ℝ) hL q))
    (hregP : ∀ y, hP y = c → Surjective (mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) hP y))
    {T : ℝ} {KP : Set P} (hKP : IsCompact KP)
    (hlate : ∀ q : ℝ × N.carrier, T < q.1 → hL q ≤ c + δ₀ → ∃ r, a r = q ∧ b r ∈ KP)
    (hfar : ∀ y, y ∉ KP → hP y ≤ c + δ₀ → ∃ r, b r = y ∧ (a r).1 ≤ T)
    {Y : Type} [TopologicalSpace Y] (FL : C(ℝ × N.carrier, Y)) (FP : C(P, Y))
    (hF : ∀ r, FL (a r) = FP (b r)) :
    ∃ (L : ClosedOrientedManifold m) (f₁ : C(L.carrier, Y)),
      IsBordantMap (FL.comp ⟨fun x => ((-1 : ℝ), x), Continuous.prodMk continuous_const
        continuous_id⟩) f₁ ∧
      range f₁ ⊆ FL '' {q | hL q = c} ∪ FP '' {y | hP y = c} := by
  -- the line over the half space
  let Line := Manifold.RealProdOverHalfSpace m (ℝ × N.carrier)
  let toLine : (ℝ × N.carrier) ≃ₘ^∞⟮𝓘(ℝ, ℝ).prod (𝓡 m), 𝓡∂ (m + 1)⟯ Line :=
    Manifold.RealProdOverHalfSpace.diffeomorph m (ℝ × N.carrier) ∞
  have : IsManifold (𝓡∂ (m + 1)) 1 P := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold (𝓘(ℝ, ℝ).prod (𝓡 m)) 1 (ℝ × N.carrier) := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold (𝓡∂ (m + 1)) 1 Line := IsManifold.of_le (n := ∞) (by simp)
  have : SigmaCompactSpace Line :=
    inferInstanceAs (SigmaCompactSpace (ℝ × N.carrier))
  let oL : Manifold.Orientation (𝓡∂ (m + 1)) Line :=
    Manifold.RealProdOverHalfSpace.orientation m (Manifold.lineOrientation.prod N.orientation)
  let a' : R → Line := fun r => toLine (a r)
  have ha'i : Injective a' := fun r r' h => hai (toLine.injective h)
  have ha'd : ∀ r, IsLocalDiffeomorphAt I (𝓡∂ (m + 1)) ∞ a' r := fun r =>
    IsLocalDiffeomorphAt.comp (𝓡∂ (m + 1)) Line (had r) (toLine.isLocalDiffeomorph (a r))
  have ha'o : ∀ r, oR.PreservesAt oL a' r := fun r =>
    (Manifold.ModelChange.preservesAt_equiv_comp_iff _ _
      ((had r).mdifferentiableAt (by simp))).2 (hao r)
  -- the gluing map
  let σ : Line → P := b ∘ invFun a'
  have hσa : σ ∘ a' = b := funext fun r => congrArg b (leftInverse_invFun ha'i r)
  have hUo : IsOpen (range a') := IsLocalDiffeomorph.isOpen_range ha'd
  have hσd : ∀ x ∈ range a', IsLocalDiffeomorphAt (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ σ x := by
    rintro _ ⟨r, rfl⟩
    exact Manifold.isLocalDiffeomorphAt_of_comp_right (ha'd r) (by rw [hσa]; exact hbd r)
  obtain ⟨D, hDU, hDV, hDσ, hD⟩ := Manifold.OpenGluing.exists_of_isLocalDiffeomorphAt
    (⟨range a', hUo⟩ : TopologicalSpace.Opens Line) σ (by
      rintro _ ⟨r, rfl⟩ _ ⟨r', rfl⟩ h
      rw [show σ (a' r) = b r from congrFun hσa r,
        show σ (a' r') = b r' from congrFun hσa r'] at h
      rw [hbi h]) hσd
  have hDV' : (D.V : Set P) = range b := by
    rw [hDV]
    ext y
    constructor
    · rintro ⟨_, ⟨r, rfl⟩, rfl⟩
      exact ⟨r, (congrFun hσa r).symm⟩
    · rintro ⟨r, rfl⟩
      exact ⟨a' r, mem_range_self r, congrFun hσa r⟩
  have hDa : ∀ r, a' r ∈ D.U := fun r => by rw [hDU]; exact mem_range_self r
  have hglue : ∀ r, D.inl (a' r) = D.inr (b r) := fun r => by
    rw [← D.inr_σ (hDa r), hDσ, show σ (a' r) = b r from congrFun hσa r]
  have hD1 : D.IsSmooth (𝓡∂ (m + 1)) 1 :=
    ⟨fun x hx => (hD.1 x hx).of_le (by simp), fun y hy => (hD.2 y hy).of_le (by simp)⟩
  have := Manifold.OpenGluing.isManifold hD
  have : IsManifold (𝓡∂ (m + 1)) 1 D.Space := IsManifold.of_le (n := ∞) (by simp)
  have : T2Space D.Space := D.t2Space fun x y hx hy => by
    obtain ⟨A, B, hA, hB, hxA, hyB, hAB⟩ := hsep (toLine.symm x)
      (fun ⟨r, hr⟩ => hx (by
        rw [hDU]
        exact ⟨r, by show toLine (a r) = x; rw [hr, toLine.apply_symm_apply]⟩))
      y (fun h => hy (show y ∈ (D.V : Set P) by rw [hDV']; exact h))
    refine ⟨toLine.symm ⁻¹' A, B, hA.preimage toLine.symm.continuous, hB, hxA, hyB,
      fun x' hx' hx'U => ?_⟩
    rw [hDU] at hx'U
    obtain ⟨r, rfl⟩ := hx'U
    rw [hDσ, show σ (a' r) = b r from congrFun hσa r]
    exact hAB r (by simpa [a'] using hx')
  have : SigmaCompactSpace D.Space := sigmaCompactSpace_openGluing D
  have : BoundarylessManifold (𝓡∂ (m + 1)) D.Space :=
    ModelWithCorners.Boundaryless.of_boundary_eq_empty (by
      rw [Manifold.OpenGluing.boundary_eq hD (by simp),
        ModelWithCorners.Boundaryless.boundary_eq_empty,
        ModelWithCorners.Boundaryless.boundary_eq_empty]
      simp)
  obtain ⟨oS, hoSl, -⟩ := Manifold.OpenGluing.exists_orientation hD1 oL oP (fun x hx => by
    rw [hDU] at hx
    obtain ⟨r, rfl⟩ := hx
    rw [hDσ]
    exact Manifold.Orientation.PreservesAt.of_comp_right (ha'o r) (by rw [hσa]; exact hbo r)
      ((hσd _ (mem_range_self r)).mdifferentiableAt (by simp))
      ((ha'd r).mdifferentiableAt (by simp)))
  -- descending functions
  let desc {Z : Type} (uL : ℝ × N.carrier → Z) (uP : P → Z) : D.Space → Z := fun p =>
    Sum.elim (fun x => uL (toLine.symm x)) (fun y => uP y.1) p.val
  have desc_inl : ∀ {Z : Type} (uL : ℝ × N.carrier → Z) (uP : P → Z) (q : ℝ × N.carrier),
      desc uL uP (D.inl (toLine q)) = uL q := fun uL uP q =>
    congrArg uL (toLine.symm_apply_apply q)
  have desc_inr : ∀ {Z : Type} (uL : ℝ × N.carrier → Z) (uP : P → Z),
      (∀ r, uL (a r) = uP (b r)) → ∀ y, desc uL uP (D.inr y) = uP y := by
    intro Z uL uP hu y
    by_cases hy : y ∈ D.V
    · obtain ⟨r, rfl⟩ : y ∈ range b := hDV' ▸ hy
      rw [← hglue, desc_inl]
      exact hu r
    · rw [D.inr_of_notMem hy]
      rfl
  let h : D.Space → ℝ := desc hL hP
  have hh : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) ∞ h := by
    intro p
    obtain ⟨x | y, rfl⟩ := D.surjective_proj p
    · refine (Manifold.OpenGluing.isLocalDiffeomorphAt_inl hD x).contMDiffAt_comp_iff.1 ?_
      exact (hLs.comp toLine.symm.contMDiff) x
    · refine (Manifold.OpenGluing.isLocalDiffeomorphAt_inr hD y).contMDiffAt_comp_iff.1 ?_
      rw [show h ∘ D.inr = hP from funext (desc_inr hL hP hagree)]
      exact hPs y
  let F : C(D.Space, Y) := ⟨desc FL FP, by
    refine continuous_coinduced_dom.2 (continuous_sum_dom.2 ⟨?_, ?_⟩)
    · exact FL.continuous.comp toLine.symm.continuous
    · rw [show (desc FL FP ∘ D.proj) ∘ Sum.inr = FP from funext (desc_inr FL FP hF)]
      exact FP.continuous⟩
  -- the part of time at least `-1`
  let early : Set D.Space := (fun q => D.inl (toLine q)) '' {q | q.1 < -1}
  have hjl : Topology.IsOpenEmbedding fun q => D.inl (toLine q) :=
    D.isOpenEmbedding_inl.comp toLine.toHomeomorph.isOpenEmbedding
  have hnotP : ∀ (y : P) (q : ℝ × N.carrier), q.1 ≤ 0 → D.inl (toLine q) ≠ D.inr y :=
    fun y q hq e => by
    obtain ⟨hqU, -⟩ := D.inl_eq_inr_iff.1 e
    rw [hDU] at hqU
    obtain ⟨r, hr⟩ := hqU
    have := hapos r
    rw [toLine.injective hr] at this
    exact absurd this (not_lt.2 hq)
  have hclosed : ∀ t : ℝ, t ≤ 0 →
      IsClosed ((fun q => D.inl (toLine q)) '' {q | q.1 ≤ t}) := fun t ht => by
    rw [← isOpen_compl_iff, D.isOpen_iff]
    refine ⟨?_, ?_⟩
    · rw [preimage_compl, show D.inl ⁻¹' ((fun q => D.inl (toLine q)) '' {q | q.1 ≤ t}) =
        toLine.symm ⁻¹' {q | q.1 ≤ t} from Set.ext fun x => ⟨fun ⟨q, hq, e⟩ => by
          show (toLine.symm x).1 ≤ t
          rw [← D.inl_injective e, toLine.symm_apply_apply]
          exact hq, fun hx => ⟨toLine.symm x, hx, by simp⟩⟩]
      exact ((isClosed_le continuous_fst continuous_const).preimage
        toLine.symm.continuous).isOpen_compl
    · rw [show D.inr ⁻¹' ((fun q => D.inl (toLine q)) '' {q | q.1 ≤ t})ᶜ = univ from
        eq_univ_of_forall fun y ⟨q, hq, e⟩ => hnotP y q (le_trans hq ht) e]
      exact isOpen_univ
  have hearly : IsOpen early := hjl.isOpenMap _ (isOpen_lt continuous_fst continuous_const)
  let g : D.Space → ℝ := fun p => c - h p
  have hpos : ∀ p, 0 < h p → p ∉ early := fun p hp ⟨q, hq, e⟩ => by
    rw [← e, show h (D.inl (toLine q)) = hL q from desc_inl _ _ q,
      hL0 q (le_of_lt hq |>.trans (by norm_num))] at hp
    exact lt_irrefl _ hp
  have hsurj : ∀ x, ∃ q, toLine q = x := fun x => ⟨toLine.symm x, toLine.apply_symm_apply x⟩
  -- the compact part
  let KK : Set D.Space :=
    (fun q => D.inl (toLine q)) '' (Icc (-1) T ×ˢ univ) ∪ D.inr '' KP
  have hKK : IsCompact KK := ((isCompact_Icc.prod isCompact_univ).image hjl.continuous).union
    (hKP.image D.continuous_inr)
  have hsub : ∀ p, p ∉ early → h p ≤ c + δ₀ → p ∈ KK := by
    intro p hp hhp
    obtain ⟨x | y, rfl⟩ := D.surjective_proj p
    · obtain ⟨q, rfl⟩ := hsurj x
      rw [show h (D.proj (Sum.inl (toLine q))) = hL q from desc_inl _ _ q] at hhp
      have hq : -1 ≤ q.1 := not_lt.1 fun hlt => hp ⟨q, hlt, rfl⟩
      by_cases hT : q.1 ≤ T
      · exact Or.inl ⟨q, ⟨⟨hq, hT⟩, mem_univ _⟩, rfl⟩
      · obtain ⟨r, rfl, hr⟩ := hlate q (not_le.1 hT) hhp
        exact Or.inr ⟨b r, hr, (hglue r).symm⟩
    · rw [show h (D.proj (Sum.inr y)) = hP y from desc_inr _ _ hagree y] at hhp
      by_cases hy : y ∈ KP
      · exact Or.inr ⟨y, hy, rfl⟩
      · obtain ⟨r, rfl, hr⟩ := hfar y hy hhp
        exact Or.inl ⟨a r, ⟨⟨by linarith [hapos r], hr⟩, mem_univ _⟩, hglue r⟩
  let β : ℝ × N.carrier → D.Space := fun p => D.inl (toLine (-1 + p.1, p.2))
  let shift : (ℝ × N.carrier) ≃ₘ^∞⟮𝓘(ℝ, ℝ).prod (𝓡 m), 𝓘(ℝ, ℝ).prod (𝓡 m)⟯ (ℝ × N.carrier) :=
    (Diffeomorph.mk (Equiv.addLeft (-1 : ℝ)) (contDiff_const.add contDiff_id).contMDiff
      (contDiff_const.add contDiff_id).contMDiff).prodCongr (Diffeomorph.refl _ _ _)
  obtain ⟨L, ι, -, hι0, hιF⟩ := exists_isBordantMap_levelSet oS N β earlyᶜ g one_pos hδ₀
    (hKK.of_isClosed_subset ((hearly.isClosed_compl).inter
        (isClosed_le continuous_const (continuous_const.sub hh.continuous)))
      fun p ⟨hp1, hp2⟩ => hsub p hp1 (by
        have : 0 ≤ c - h p := hp2
        linarith))
    (fun p _ => IsLocalDiffeomorphAt.comp (𝓡∂ (m + 1)) D.Space
      (IsLocalDiffeomorphAt.comp (𝓡∂ (m + 1)) Line (shift.isLocalDiffeomorph p)
        (toLine.isLocalDiffeomorph _)) (Manifold.OpenGluing.isLocalDiffeomorphAt_inl hD _))
    (fun p _ q _ e => shift.injective (toLine.injective (D.inl_injective e)))
    (fun p _ => by
      have h1 : (Manifold.lineOrientation.prod N.orientation).PreservesAt
          (Manifold.lineOrientation.prod N.orientation) shift p := by
        refine Manifold.Orientation.PreservesAt.prodMap ?_
          (Manifold.Orientation.preservesAt_id _ _)
          (show MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => -1 + t) p.1 from
            mdifferentiableAt_iff_differentiableAt.2 (by fun_prop))
          mdifferentiableAt_id
        exact Manifold.Orientation.preservesAt_ofModel_of_hasDerivAt_pos
          ((hasDerivAt_id p.1).const_add (-1)) one_pos _
      have h2 : (Manifold.lineOrientation.prod N.orientation).PreservesAt oL
          (fun u => toLine (shift u)) p :=
        (Manifold.ModelChange.preservesAt_equiv_comp_iff (c := shift)
          (Manifold.contMDiffOn_realProdHalfSpace m 1)
          (Manifold.contMDiffOn_realProdHalfSpace_symm m 1)
          ((shift.mdifferentiable (by simp)) p)).2 h1
      exact Manifold.Orientation.PreservesAt.comp (g := D.inl) (hoSl _) h2
        ((Manifold.OpenGluing.isLocalDiffeomorphAt_inl hD _).mdifferentiableAt (by simp))
        ((toLine.mdifferentiable (by simp) _).comp p ((shift.mdifferentiable (by simp)) p)))
    (fun p _ => ⟨fun h => not_lt.1 fun hlt => h ⟨_, show -1 + p.1 < -1 by linarith, rfl⟩,
      fun hp ⟨q, hq, e⟩ => by
        rw [toLine.injective (D.inl_injective e)] at hq
        have : -1 + p.1 < -1 := hq
        linarith⟩)
    (by
      rw [frontier_compl]
      intro p hp
      have h1 : closure early ⊆ (fun q => D.inl (toLine q)) '' {q | q.1 ≤ -1} :=
        closure_minimal (image_mono fun q hq => le_of_lt (show q.1 < -1 from hq))
          (hclosed (-1) (by norm_num))
      obtain ⟨q, hq, rfl⟩ := h1 hp.1
      rcases lt_or_eq_of_le (show q.1 ≤ -1 from hq) with h2 | h2
      · exact absurd (hearly.interior_eq.symm ▸ ⟨q, h2, rfl⟩) hp.2
      · exact ⟨(0, q.2), rfl, by simp [β, ← h2]⟩)
    (fun p hp => by
      show δ₀ < c - h (D.inl (toLine _))
      rw [show h (D.inl (toLine _)) = hL _ from desc_inl _ _ _,
        hL0 (-1 + p.1, p.2) (by have := (abs_lt.1 hp).2; show -1 + p.1 ≤ 0; linarith)]
      linarith)
    (contMDiff_const.sub hh)
    (hKK.of_isClosed_subset (isClosed_le (continuous_const.sub hh.continuous).abs continuous_const)
      fun p hp => hsub p (hpos p (by
          have := (abs_le.1 (show |c - h p| ≤ δ₀ from hp)).2
          linarith)) (by
          have := (abs_le.1 (show |c - h p| ≤ δ₀ from hp)).1
          linarith))
    (fun p hp => interior_maximal (fun x hx => hpos x hx)
      (isOpen_lt continuous_const hh.continuous) (show 0 < h p by
        have := (abs_le.1 (show |c - h p| ≤ δ₀ from hp)).2
        linarith))
    (fun p hp w => by
      have hp' : h p = c := by
        have : c - h p = 0 := hp
        linarith
      suffices Surjective (mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) h p) by
        obtain ⟨v, hv⟩ := this (-w)
        have h1 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => c - t) (h p)
            (-ContinuousLinearMap.id ℝ ℝ) :=
          ((hasFDerivAt_id (h p)).const_sub c).hasMFDerivAt
        have hd := (h1.comp p (hh.mdifferentiable (by simp) p).hasMFDerivAt).mfderiv
        exact ⟨v, (congrArg (fun L => L v) hd).trans
          ((congrArg Neg.neg hv).trans (neg_neg w))⟩
      obtain ⟨x | y, rfl⟩ := D.surjective_proj p
      · obtain ⟨q, rfl⟩ := hsurj x
        intro u
        obtain ⟨v, hv⟩ := hregL q ((desc_inl hL hP q).symm.trans hp') u
        have he : h ∘ (fun q => D.inl (toLine q)) = hL := funext (desc_inl hL hP)
        rw [← he, mfderiv_comp q (hh.mdifferentiable (by simp) _)
          (show MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 m)) (𝓡∂ (m + 1))
              (fun q => D.inl (toLine q)) q from
            ((Manifold.OpenGluing.contMDiff_inl hD).comp toLine.contMDiff).mdifferentiable
              (by simp) q)] at hv
        exact ⟨_, hv⟩
      · intro u
        obtain ⟨v, hv⟩ := hregP y ((desc_inr hL hP hagree y).symm.trans hp') u
        have he : h ∘ D.inr = hP := funext (desc_inr hL hP hagree)
        rw [← he, mfderiv_comp y (hh.mdifferentiable (by simp) _)
          ((Manifold.OpenGluing.contMDiff_inr hD).mdifferentiable (by simp) y)] at hv
        exact ⟨_, hv⟩)
  refine ⟨L, F.comp ι, hιF F _ fun x => ?_, ?_⟩
  · show desc FL FP (D.inl (toLine (-1 + (0 : ℝ), x))) = FL (-1, x)
    rw [desc_inl, add_zero]
  · rintro _ ⟨l, rfl⟩
    have hl : h (ι l) = c := by
      have : c - h (ι l) = 0 := hι0 l
      linarith
    obtain ⟨x | y, hxy⟩ := D.surjective_proj (ι l)
    · obtain ⟨q, rfl⟩ := hsurj x
      refine Or.inl ⟨q, ?_, ?_⟩
      · rw [← hxy] at hl
        exact (desc_inl hL hP q).symm.trans hl
      · show FL q = desc FL FP (ι l)
        rw [← hxy]
        exact (desc_inl _ _ q).symm
    · refine Or.inr ⟨y, ?_, ?_⟩
      · rw [← hxy] at hl
        exact (desc_inr hL hP hagree y).symm.trans hl
      · show FP y = desc FL FP (ι l)
        rw [← hxy]
        exact (desc_inr _ _ hF y).symm

end FurtherProofs.RationalSurgery.BordismB
