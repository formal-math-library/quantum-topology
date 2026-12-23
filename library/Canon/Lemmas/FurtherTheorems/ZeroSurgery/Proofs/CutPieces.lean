/-
The Euler characteristic of a part of a surface cut along curves.
-/
import Canon.Bridge.Proofs.Sutured.Hierarchy.General.CrossNoSphere
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.CurveEnds
import Canon.Manifold3.ThurstonNorm.Proofs.DoubleSum.Weight

/-!
# The pieces of a cut surface

A surface in a three-manifold is cut along the zeros of a function.  The Euler characteristic of the
part where the function is not negative is compared with the number of ends of the cut on the edge,
by doubling its components along the cut.

## Main results

* `FurtherTheorems.ZeroSurgery.exists_component_of_isCut`
* `FurtherTheorems.ZeroSurgery.exists_hasEulerChar_of_isCut`
-/

noncomputable section

open Set Metric Function Topology Canon Canon.Sutured Manifold3.DoubleSum
open scoped Manifold ContDiff

namespace FurtherTheorems.ZeroSurgery

/-- An embedded disc as a map of the plane. -/
theorem exists_isDiscMap_of_planeDisc {X : Type*} [TopologicalSpace X] {f : planeDisc → X}
    (hf : Continuous f) (hfi : Injective f) :
    ∃ D : ℂ → X, IsDiscMap D ∧ (∀ z ∈ closedBall (0 : ℂ) 1, ∃ p, f p = D z) ∧
      ∀ z ∈ sphere (0 : ℂ) 1, ∃ p : planeDisc, ‖p.1‖ = 1 ∧ f p = D z := by
  classical
  let ι := Complex.orthonormalBasisOneI.repr
  have hι (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) 1) :
      ι z ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    mem_closedBall_zero_iff.2 (by rw [ι.norm_map]; exact mem_closedBall_zero_iff.1 hz)
  let D : ℂ → X := fun z =>
    if h : z ∈ closedBall (0 : ℂ) 1 then f ⟨ι z, hι z h⟩ else f ⟨0, by simp⟩
  have hD (z) (h : z ∈ closedBall (0 : ℂ) 1) : D z = f ⟨ι z, hι z h⟩ := dif_pos h
  refine ⟨D, ⟨?_, fun a ha b hb h => ?_⟩, fun z hz => ⟨_, (hD z hz).symm⟩, fun z hz =>
    ⟨⟨ι z, hι z (sphere_subset_closedBall hz)⟩, ?_, (hD z (sphere_subset_closedBall hz)).symm⟩⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    exact (hf.comp (f := fun z : closedBall (0 : ℂ) 1 => (⟨ι z.1, hι z.1 z.2⟩ : planeDisc))
      (Continuous.subtype_mk (ι.continuous.comp continuous_subtype_val) _)).congr
        fun z => (hD z.1 z.2).symm
  · rw [hD a ha, hD b hb] at h
    exact ι.injective (congrArg Subtype.val (hfi h))
  · exact (ι.norm_map z).trans (mem_sphere_zero_iff_norm.1 hz)

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N]

omit [T2Space N] [SigmaCompactSpace N] in
/-- The cut is a one-manifold with its ends on the edge. -/
theorem oneManifoldBoundary_of_isCut {L O W Z : Set N} {h F H : N → ℝ} (hc : IsCut L O h F H)
    (hW : IsOpen W) (hZ : Z = L ∩ W ∩ {y | H y = 0}) : OneManifoldBoundary fun x : Z => h x := by
  refine oneManifoldBoundary_pairLevel (C := Z) hc.isLevelPart.contMDiff hc.contMDiff
    hc.isLevelPart.isCompactSide.contMDiff (hc.isLevelPart.isOpen.inter hW) (hZ.trans ?_)
    (fun y hy => hc.pair y (hZ.subset hy).1.1 (hZ.subset hy).2)
    fun y hy => hc.triple y (hZ.subset hy).1.1 (hZ.subset hy).2
  rw [hc.isLevelPart.eq]
  ext y
  exact ⟨fun ⟨⟨⟨h1, h2, h3⟩, h4⟩, h5⟩ => ⟨⟨h1, h4⟩, h3, h5, h2⟩,
    fun ⟨⟨h1, h4⟩, h3, h5, h2⟩ => ⟨⟨⟨h1, h2, h3⟩, h4⟩, h5⟩⟩

/-- A component of the non-negative side of a cut surface that meets the cut has an even number
`2 * n` of ends of the cut on the edge, and its Euler characteristic is at most half of `n + 1` if
`n` is not zero.  If there are no ends and the Euler characteristic is positive, a disc of the
surface off the edge has its boundary in the cut. -/
theorem exists_component_of_isCut (hN : IsOrientableManifold 3 N) {L O : Set N} {h F H : N → ℝ}
    (hc : IsCut L O h F H) {x : N} (hx : x ∈ L ∩ {y | 0 ≤ H y})
    (hz : (connectedComponentIn (L ∩ {y | 0 ≤ H y}) x ∩ {y | H y = 0}).Nonempty) :
    ∃ (χ : ℤ) (n : ℕ), HasEulerChar (connectedComponentIn (L ∩ {y | 0 ≤ H y}) x) χ ∧
      {y ∈ connectedComponentIn (L ∩ {y | 0 ≤ H y}) x | H y = 0 ∧ h y = 0}.Finite ∧
      {y ∈ connectedComponentIn (L ∩ {y | 0 ≤ H y}) x | H y = 0 ∧ h y = 0}.ncard = 2 * n ∧
      (n ≠ 0 → 2 * χ ≤ n + 1) ∧
      (n = 0 → 0 < χ → ∃ D : ℂ → N, IsDiscMap D ∧ MapsTo D (closedBall 0 1) (L ∩ {y | 0 < h y}) ∧
        MapsTo D (sphere 0 1) {y | H y = 0}) := by
  obtain ⟨b, κ, hκ, hκr⟩ := hc.exists_band
  obtain ⟨V, hV, hCV⟩ := hc.exists_isOpen_component hN hx
  have hclosed := TwoSidedLift.isClosed_connectedComponentIn_of_isClosed
    hc.isCompact_nonneg.isClosed x
  have hconn := isPreconnected_connectedComponentIn (F := L ∩ {y | 0 ≤ H y}) (x := x)
  have hsub := connectedComponentIn_subset (L ∩ {y | 0 ≤ H y}) x
  set C := connectedComponentIn (L ∩ {y | 0 ≤ H y}) x
  have hCc : IsCompact C := hc.isCompact_nonneg.of_isClosed_subset hclosed hsub
  obtain ⟨hQ, a, c, ha, hcc, hχ, -⟩ := hc.exists_weight_doubled b hκ hκr hN hclosed hV hCV
  obtain ⟨-, -, hQc⟩ := hc.isPreconnected_doubled b hκ hκr hsub hCc hconn hz
  have hzero := hc.doubled_inter_zero b hκ hsub
  set Q := doubled b κ H C
  obtain ⟨z₀, hz₀⟩ := hz
  have hz₀Q : z₀ ∈ Q := (hzero.superset hz₀).1
  -- the cut
  set Z : Set N := C ∩ {y | H y = 0}
  have hZc : IsCompact Z :=
    hCc.inter_right (isClosed_eq hc.contMDiff.continuous continuous_const)
  have hone := oneManifoldBoundary_of_isCut hc hV (Z := Z) (by
    ext y
    exact ⟨fun ⟨h1, h2⟩ => ⟨⟨(hsub h1).1, (hCV.subset h1).2⟩, h2⟩,
      fun ⟨⟨h1, h2⟩, h3⟩ => ⟨hCV.superset ⟨⟨h1, h3.ge⟩, h2⟩, h3⟩⟩)
  have : CompactSpace Z := isCompact_iff_compactSpace.1 hZc
  obtain ⟨hfin, n, hn, hcard⟩ := hone.exists_ncard_eq
  obtain rfl : c = n := hcc.unique hn
  have hends : {y ∈ C | H y = 0 ∧ h y = 0} = Subtype.val '' {y : Z | h y = 0} := by
    ext y
    exact ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨y, h1, h2⟩, h3, rfl⟩, by
      rintro ⟨y, hy, rfl⟩; exact ⟨y.2.1, y.2.2, hy⟩⟩
  -- the double
  have : CompactSpace Q := isCompact_iff_compactSpace.1 hQ.isCompact
  have : ConnectedSpace Q := Subtype.connectedSpace ⟨⟨z₀, hz₀Q⟩, hQc⟩
  obtain ⟨χ, hχ', -, hon, hoff⟩ := exists_hasEulerChar_component_levelPart hN hQ.isCompactSide
    hQ.contMDiff hQ.isOpen hQ.eq hQ.isCompact hQ.regular hQ.transverse ⟨z₀, hz₀Q⟩
  rw [PreconnectedSpace.connectedComponent_eq_univ] at hχ' hon hoff
  obtain rfl := hχ.unique (hχ'.of_homeomorph (Homeomorph.Set.univ Q))
  refine ⟨a, n, ha, hends ▸ hfin.image _, ?_, fun h0 => ?_, fun h0 hpos => ?_⟩
  · rw [hends, ncard_image_of_injective _ Subtype.val_injective, hcard]
  · obtain ⟨y, hy⟩ : {y : Z | h y = 0}.Nonempty := (ncard_pos hfin).1 (by omega)
    have := hon ⟨⟨y, (hzero.superset y.2).1⟩, trivial, hy⟩
    omega
  subst h0
  have hedge : ∀ y ∈ Q, h y ≠ 0 := fun y hy h0 => by
    have := hon ⟨⟨y, hy⟩, trivial, h0⟩
    omega
  obtain ⟨E⟩ : Nonempty (Q ≃ₜ Sphere2) := by
    by_contra hE
    have := hoff (fun y _ => hedge y y.2)
      ⟨fun E => hE ⟨(Homeomorph.Set.univ Q).symm.trans E⟩⟩
    omega
  -- a disc on the sphere off the cut
  obtain ⟨f, hf, hfQ, hfr, hfo⟩ := exists_disc_avoiding_circles E
    (F := range fun z : Z => (Subtype.val '' connectedComponent z : Set N)) (by
      refine (hone.finite_components.image (image (Subtype.val : Z → N))).subset ?_
      rintro _ ⟨z, rfl⟩
      exact ⟨_, ⟨z, rfl⟩, rfl⟩) ⟨_, ⟨z₀, hz₀⟩, rfl⟩ (by
      rintro _ ⟨z, rfl⟩
      rcases hone.arc_or_circle z with ⟨ea, hea⟩ | ⟨⟨ec⟩, -⟩
      · exact absurd ((hea ⟨0, by simp⟩).2 (Or.inl rfl))
          (hedge _ (hzero.superset (ea ⟨0, by simp⟩).1.2).1)
      · refine ⟨fun u => (ec.symm u).1, continuous_subtype_val.comp (continuous_subtype_val.comp
          ec.symm.continuous), fun a b h => ec.symm.injective (Subtype.ext (Subtype.ext h)), ?_⟩
        ext y
        exact ⟨fun ⟨u, hu⟩ => ⟨_, (ec.symm u).2, hu⟩,
          fun ⟨c', hc', hy⟩ => ⟨ec ⟨c', hc'⟩, by simpa using hy⟩⟩) (by
      rintro _ ⟨z, rfl⟩ _ ⟨y, -, rfl⟩
      exact (hzero.superset y.2).1) (by
      rintro _ ⟨z, rfl⟩ _ ⟨z', rfl⟩ hne
      refine disjoint_left.2 ?_
      rintro _ ⟨y, hy, rfl⟩ ⟨y', hy', he⟩
      obtain rfl := Subtype.ext he
      exact hne (by simp only [connectedComponent_eq hy, connectedComponent_eq hy']))
  have hfQ' (p) : f p ∈ Q := hfQ (mem_range_self p)
  have hin (p : planeDisc) (hp : ‖p.1‖ < 1) : F (f p) ≠ 0 := fun h0 => by
    have hpZ : f p ∈ Z := hzero.subset ⟨hfQ' p, h0⟩
    exact disjoint_left.1 (hfo _ ⟨⟨_, hpZ⟩, rfl⟩) ⟨⟨_, hpZ⟩, mem_connectedComponent, rfl⟩
      ⟨p, hp, rfl⟩
  have hrim (p : planeDisc) (hp : ‖p.1‖ = 1) : f p ∈ Z := by
    obtain ⟨z, hz⟩ := hfr
    obtain ⟨y, -, hy⟩ := hz.superset ⟨p, hp, rfl⟩
    exact hy ▸ y.2
  have hFc : Continuous fun p => F (f p) := hc.isLevelPart.contMDiff.continuous.comp hf.continuous
  have hW : IsPreconnected {p : planeDisc | ‖p.1‖ < 1} := by
    refine IsInducing.subtypeVal.isPreconnected_image.1 ?_
    rw [show Subtype.val '' {p : planeDisc | ‖p.1‖ < 1} = ball 0 1 from Set.ext fun x =>
      ⟨by rintro ⟨p, hp, rfl⟩; exact mem_ball_zero_iff.2 hp, fun hx =>
        ⟨⟨x, ball_subset_closedBall hx⟩, mem_ball_zero_iff.1 hx, rfl⟩⟩]
    exact (convex_ball _ _).isPreconnected
  have hsign : (∀ p, 0 ≤ F (f p)) ∨ ∀ p, F (f p) ≤ 0 := by
    by_contra! hcon
    obtain ⟨⟨p, hp⟩, q, hq⟩ := hcon
    have hlt (p : planeDisc) (h0 : F (f p) ≠ 0) : ‖p.1‖ < 1 :=
      (mem_closedBall_zero_iff.1 p.2).lt_of_ne fun h1 => h0 (hzero.superset (hrim p h1)).2
    obtain ⟨z, hz, hz'⟩ := (hW.image _ hFc.continuousOn).ordConnected.out
      (mem_image_of_mem _ (hlt p hp.ne)) (mem_image_of_mem _ (hlt q hq.ne')) ⟨hp.le, hq.le⟩
    exact hin z hz hz'
  have hfoot := (b.contMDiff_foot hc.isLevelPart.contMDiff).continuous
  obtain ⟨D, hD, hDf, hDr⟩ := exists_isDiscMap_of_planeDisc (f := fun p => b.foot (f p))
    (hfoot.comp hf.continuous) fun p q (hpq : b.foot (f p) = b.foot (f q)) => hf.injective (by
      have h1 : F (f p) ^ 2 = F (f q) ^ 2 := by rw [(hfQ' p).2.2.2, (hfQ' q).2.2.2, hpq]
      have h2 : F (f p) = F (f q) := by
        rcases hsign with h | h
        · exact (sq_eq_sq₀ (h p) (h q)).1 h1
        · have := (sq_eq_sq₀ (neg_nonneg.2 (h p)) (neg_nonneg.2 (h q))).1 (by simpa using h1)
          linarith
      rw [← b.flow_foot (f p), ← b.flow_foot (f q), h2, hpq])
  refine ⟨D, hD, fun z hz => ?_, fun z hz => ?_⟩
  · obtain ⟨p, hp⟩ := hDf z hz
    obtain ⟨h1, h2, h3, -⟩ := hfQ' p
    have hpL := (hsub h3).1
    refine hp ▸ ⟨hpL, ((hc.isLevelPart.eq.subset hpL).2.1).lt_of_ne fun h0 => ?_⟩
    exact hedge _ (hfQ' p) ((b.sign_iff _ h1).1.2 h0.symm)
  · obtain ⟨p, hp1, hp⟩ := hDr z hz
    have hpZ := hrim p hp1
    have h1 := (b.mem_band_self (hsub hpZ.1).1).2.2
    show H (D z) = 0
    rw [← hp]
    exact (congrArg H h1).trans hpZ.2

/-- If every component of the non-negative side of a cut surface with positive Euler characteristic
has ends of the cut on the edge, the side has at most half as large an Euler characteristic as there
are such ends. If it is that large, then so is each component, and it has no or two ends. -/
theorem exists_hasEulerChar_of_isCut (hN : IsOrientableManifold 3 N) {L O : Set N} {h F H : N → ℝ}
    (hc : IsCut L O h F H) {D E : Set N} (hD : D = L ∩ {y | 0 ≤ H y})
    (hE : E = {y ∈ L | H y = 0 ∧ h y = 0})
    (hpos : ∀ x ∈ D, ∀ χ, HasEulerChar (connectedComponentIn D x) χ → 0 < χ →
      (connectedComponentIn D x ∩ E).Nonempty) :
    ∃ χ : ℤ, HasEulerChar D χ ∧ 2 * χ ≤ E.ncard ∧ (E.ncard ≤ 2 * χ → ∀ x ∈ D,
      HasEulerChar (connectedComponentIn D x) 0 ∧ Disjoint (connectedComponentIn D x) E ∨
      HasEulerChar (connectedComponentIn D x) 1 ∧ (connectedComponentIn D x ∩ E).ncard = 2) := by
  subst hD hE
  set D := L ∩ {y | 0 ≤ H y}
  set E := {y ∈ L | H y = 0 ∧ h y = 0}
  have hends (x : N) : connectedComponentIn D x ∩ E =
      {y ∈ connectedComponentIn D x | H y = 0 ∧ h y = 0} := by
    ext y
    exact ⟨fun hy => ⟨hy.1, hy.2.2⟩,
      fun hy => ⟨hy.1, (connectedComponentIn_subset _ _ hy.1).1, hy.2⟩⟩
  have key (x : N) (hx : x ∈ D) : ∃ (χ : ℤ) (n : ℕ), HasEulerChar (connectedComponentIn D x) χ ∧
      (connectedComponentIn D x ∩ E).Finite ∧ (connectedComponentIn D x ∩ E).ncard = 2 * n ∧
      χ ≤ n ∧ (n ≤ χ → n ≤ 1) := by
    rcases (connectedComponentIn D x ∩ {y | H y = 0}).eq_empty_or_nonempty with h0 | h0
    · obtain ⟨b, κ, hκ, hκr⟩ := hc.exists_band
      obtain ⟨V, hV, hCV⟩ := hc.exists_isOpen_component hN hx
      obtain ⟨-, a, -, ha, -⟩ := hc.exists_weight_doubled b hκ hκr hN
        (TwoSidedLift.isClosed_connectedComponentIn_of_isClosed hc.isCompact_nonneg.isClosed x)
        hV hCV
      have hem : connectedComponentIn D x ∩ E = ∅ := eq_empty_of_forall_notMem fun y hy =>
        h0.subset ⟨hy.1, hy.2.2.1⟩
      refine ⟨a, 0, ha, by rw [hem]; exact finite_empty, by rw [hem, ncard_empty], ?_, fun _ => ?_⟩
      · by_contra! hlt
        exact (hpos x hx a ha (by exact_mod_cast hlt)).ne_empty hem
      · exact zero_le_one
    · obtain ⟨χ, n, hχ, hfin, hcard, h1, -⟩ := exists_component_of_isCut hN hc hx h0
      rw [← hends] at hfin hcard
      refine ⟨χ, n, hχ, hfin, hcard, ?_, fun hle => ?_⟩
      · rcases eq_or_ne n 0 with rfl | hn
        · by_contra! hlt
          have := (ncard_pos hfin).2 (hpos x hx χ hχ (by exact_mod_cast hlt))
          omega
        · have := h1 hn
          omega
      · by_contra! hlt
        have := h1 (by omega)
        omega
  -- the components
  have : CompactSpace D := isCompact_iff_compactSpace.1 hc.isCompact_nonneg
  have hcomp (x : D) : connectedComponentIn D x = Subtype.val '' connectedComponent x :=
    connectedComponentIn_eq_image x.2
  have hfin : (range (connectedComponent : D → Set D)).Finite := by
    have hopen (x : D) : IsOpen (connectedComponent x) := by
      obtain ⟨V, hV, hCV⟩ := hc.exists_isOpen_component hN x.2
      refine isOpen_induced_iff.2 ⟨V, hV, ?_⟩
      ext y
      refine ⟨fun hy => ?_, fun hy => ?_⟩
      · obtain ⟨z, hz, hzy⟩ := (hcomp x).subset (hCV.superset ⟨y.2, hy⟩)
        exact Subtype.ext hzy ▸ hz
      · exact (hCV.subset ((hcomp x).superset (mem_image_of_mem _ hy))).2
    obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (connectedComponent : D → Set D) hopen
      fun d _ => mem_iUnion.2 ⟨d, mem_connectedComponent⟩
    refine (s.finite_toSet.image connectedComponent).subset ?_
    rintro _ ⟨x, rfl⟩
    obtain ⟨d, hd, hxd⟩ := mem_iUnion₂.1 (hs (mem_univ x))
    exact ⟨d, hd, connectedComponent_eq hxd⟩
  set E' : Set D := Subtype.val ⁻¹' E
  have hE' : E = Subtype.val '' E' := by
    rw [Subtype.image_preimage_coe, eq_comm, inter_eq_right]
    exact fun y hy => ⟨hy.1, hy.2.1.ge⟩
  have hi (x : D) : connectedComponentIn D x ∩ E = Subtype.val '' (E' ∩ connectedComponent x) := by
    rw [image_inter Subtype.val_injective, ← hE', ← hcomp, inter_comm]
  have key' (x : D) : ∃ (χ : ℤ) (n : ℕ), HasEulerChar (connectedComponentIn D x) χ ∧
      HasEulerChar (connectedComponent x) χ ∧ (E' ∩ connectedComponent x).Finite ∧
      (E' ∩ connectedComponent x).ncard = 2 * n ∧ χ ≤ n ∧ (n ≤ χ → n ≤ 1) := by
    obtain ⟨χ, n, h1, h2, h3, h4⟩ := key x x.2
    rw [hi] at h2 h3
    rw [ncard_image_of_injective _ Subtype.val_injective] at h3
    exact ⟨χ, n, h1, h1.of_homeomorph ((Homeomorph.setCongr (hcomp x)).trans
      (IsEmbedding.subtypeVal.homeomorphImage _).symm),
      h2.of_finite_image Subtype.val_injective.injOn, h3, h4⟩
  have hE'f : E'.Finite := by
    refine (hfin.biUnion (t := fun C => E' ∩ C) ?_).subset
      fun x hx => mem_biUnion (mem_range_self x) ⟨hx, mem_connectedComponent⟩
    rintro _ ⟨x, rfl⟩
    obtain ⟨-, -, -, -, h, -⟩ := key' x
    exact h
  have hcard : (E.ncard : ℤ) = ∑ C ∈ hfin.toFinset, ((E' ∩ C).ncard : ℤ) := by
    rw [hE', ncard_image_of_injective _ Subtype.val_injective, ncard_eq_sum_components hfin hE'f,
      Nat.cast_sum]
  have hle : ∀ C ∈ hfin.toFinset, 2 * eulerCharacteristic C ≤ ((E' ∩ C).ncard : ℤ) := fun C hC => by
    obtain ⟨x, rfl⟩ := hfin.mem_toFinset.1 hC
    obtain ⟨χ, n, -, h1, -, h2, h3, -⟩ := key' x
    rw [h1.eulerCharacteristic_eq, h2]
    push_cast
    linarith
  refine ⟨∑ C ∈ hfin.toFinset, eulerCharacteristic C, hasEulerChar_of_components hfin
    (fun C => eulerCharacteristic C) fun x => ?_, ?_, fun hge x hx => ?_⟩
  · obtain ⟨χ, n, -, h1, -⟩ := key' x
    rwa [h1.eulerCharacteristic_eq]
  · rw [hcard, Finset.mul_sum]
    exact Finset.sum_le_sum hle
  · rw [hcard, Finset.mul_sum] at hge
    have heq := (Finset.sum_eq_sum_iff_of_le hle).1 ((Finset.sum_le_sum hle).antisymm hge)
      (connectedComponent ⟨x, hx⟩) (hfin.mem_toFinset.2 (mem_range_self _))
    obtain ⟨χ, n, h0, h1, h2, h3, h4, h5⟩ := key' ⟨x, hx⟩
    rw [h1.eulerCharacteristic_eq, h3] at heq
    obtain rfl : χ = n := by push_cast at heq; linarith
    have hn := h5 le_rfl
    rw [hi ⟨x, hx⟩, ncard_image_of_injective _ Subtype.val_injective, h3]
    interval_cases n
    · refine .inl ⟨h0, disjoint_iff_inter_eq_empty.2 ?_⟩
      rw [hi ⟨x, hx⟩, (ncard_eq_zero h2).1 h3, image_empty]
    · exact .inr ⟨h0, rfl⟩

end FurtherTheorems.ZeroSurgery

end
