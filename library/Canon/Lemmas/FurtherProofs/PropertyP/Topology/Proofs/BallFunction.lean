/-
A function that increases in all copies of a ball with one suture.
-/
import Canon.Lemmas.Manifold.PartialDiffeomorphInjOn
import Canon.Lemmas.FurtherProofs.PropertyP.Edge.Proofs.BallField
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.Proofs.CopyRates
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.Proofs.Exchange
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.Proofs.Rim
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# The function of the copies of a ball

In a ball with one suture a function increases along a field that crosses the edge as the sign
tells.  The copies of such a ball in a side are open and closed in it, so one function does this in
all copies and next to the edge of the whole side.

## Main results

* `FurtherProofs.PropertyP.TurnsOutside.exists_increases`
-/

noncomputable section

open Set Metric Filter Function Topology Canon Canon.Sutured
open scoped Manifold ContDiff

namespace FurtherProofs.PropertyP

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]

/-- A function carried by an embedding of an open set extends from a compact set. -/
theorem exists_comp_eventuallyEq {M : Type} [TopologicalSpace M] [Nonempty M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ N] [T2Space N]
    [CompactSpace N] {j : M → N} (hj : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ j) (hi : Injective j)
    {K : Set M} (hK : IsCompact K) {f : M → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) :
    ∃ g : N → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g ∧ ∀ x ∈ K, g ∘ j =ᶠ[𝓝 x] f := by
  obtain ⟨Φ, hΦs, -, hΦ⟩ := Manifold.exists_partialDiffeomorph_of_injOn
    (U := univ) (fun x _ => hj x) hi.injOn isOpen_univ
  have hmem : ∀ x, x ∈ Φ.source := fun x => hΦs ▸ mem_univ x
  have hleft : ∀ x, Φ.symm (j x) = x := fun x => hΦ ▸ Φ.left_inv (hmem x)
  have htar : ∀ x, j x ∈ Φ.target := fun x => hΦ ▸ Φ.map_source (hmem x)
  have hjc : Continuous j := hj.contMDiff.continuous
  obtain ⟨χ, hχ0, hχ1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (I := 𝓡 3) (n := ⊤)
    Φ.open_target.isClosed_compl (hK.image hjc).isClosed (disjoint_left.2 fun y hy hy' => by
      obtain ⟨x, -, rfl⟩ := hy'
      exact hy (htar x))
  refine ⟨fun y => χ y * f (Φ.symm y), fun y => ?_, fun x hx => ?_⟩
  · by_cases hy : y ∈ Φ.target
    · exact (χ.contMDiff y).mul ((hf _).comp y
        (Φ.symm.contMDiffOn.contMDiffAt (Φ.open_target.mem_nhds hy)))
    · refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [eventually_nhdsSet_iff_forall.1 hχ0 y hy] with z hz
      simp [hz]
  · filter_upwards [hjc.continuousAt.eventually
      (eventually_nhdsSet_iff_forall.1 hχ1 (j x) (mem_image_of_mem j hx))] with y hy
    show χ (j y) * f (Φ.symm (j y)) = f y
    rw [hy, one_mul]
    exact congrArg f (hleft y)

variable {h : N → ℝ} {E : N → ℂ} {P : Piece SphereThree} {W : TopologicalSpace.Opens SphereThree}
  {j : W → N} {a : ℝ}

/-- At the point some vector increases the function `ψ`, at the edge one that crosses it at the rate
`-ψ`, and there `ψ` has the sign `-Im E`. -/
def Increases (h : N → ℝ) (E : N → ℂ) (ψ : N → ℝ) (x : N) : Prop :=
  (∃ v : EuclideanSpace ℝ (Fin 3), 0 < rateAlong (fun _ => v) ψ x ∧
    (h x = 0 → rateAlong (fun _ => v) h x = -ψ x)) ∧
  (h x = 0 → ((E x).im < 0 ↔ 0 < ψ x) ∧ ((E x).im = 0 ↔ ψ x = 0))

/-- The condition only depends on the germ of the function. -/
private theorem Increases.congr {ψ ψ' : N → ℝ} {x : N} (H : Increases h E ψ x)
    (he : ψ' =ᶠ[𝓝 x] ψ) : Increases h E ψ' x := by
  obtain ⟨⟨v, hv, hvh⟩, hs⟩ := H
  rw [← he.self_of_nhds] at hvh hs
  refine ⟨⟨v, ?_, hvh⟩, hs⟩
  rwa [rateAlong, he.mfderiv_eq]

/-- A vector that crosses the edge at a rate with the right sign is enough. -/
private theorem increases_of_vector {ψ : N → ℝ} {x : N} {v : EuclideanSpace ℝ (Fin 3)}
    (hv : 0 < rateAlong (fun _ => v) ψ x)
    (hvh : h x = 0 → ∃ c > 0, rateAlong (fun _ => v) h x = -(c * ψ x))
    (hs : h x = 0 → ((E x).im < 0 ↔ 0 < ψ x) ∧ ((E x).im = 0 ↔ ψ x = 0)) :
    Increases h E ψ x := by
  refine ⟨?_, hs⟩
  by_cases hx : h x = 0
  · obtain ⟨c, hc, hr⟩ := hvh hx
    have h1 : ∀ g : N → ℝ, rateAlong (fun _ => c⁻¹ • v) g x = c⁻¹ * rateAlong (fun _ => v) g x :=
      fun g => by
        let D : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) g x
        exact map_smul D c⁻¹ v
    refine ⟨c⁻¹ • v, by rw [h1]; positivity, fun _ => ?_⟩
    rw [h1, hr]
    field_simp
  · exact ⟨v, hv, fun h0 => absurd h0 hx⟩

/-- **The function of a copy of a ball.** -/
private theorem IsMappedCopy.exists_increases [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N]
    (Hj : IsMappedCopy P W j a h E) (H : TurnsOutside h E) (ht : P.IsTaut)
    (he : Nonempty (P.edge ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    (hs : IsConnected P.sutures) :
    ∃ ψ : N → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ ψ ∧ ∀ y ∈ {y | 0 ≤ h y} ∩ range j,
      Increases h E ψ y := by
  obtain ⟨X, f, -, hf, hX, hXf, hfs⟩ := exists_ballField ht he hs
  have haf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun x => a * f x := contMDiff_const.mul hf
  obtain ⟨ψ, hψ, hψj⟩ := Hj.exists_comp_eq haf
  refine ⟨ψ, hψ, ?_⟩
  rw [← Hj.image_eq]
  rintro _ ⟨p, hp, rfl⟩
  obtain ⟨T, h1, h2, -⟩ := Hj.exists_rates H hp
  have hsmul : ∀ g : SphereThree → ℝ, rateAlong (fun _ => a • X p) g p = a * rateAlong X g p :=
    fun g => by
      let D : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) g p
      exact map_smul D a (X p)
  refine increases_of_vector (v := T (a • X p)) ?_ (fun h0 => ?_) fun h0 => ?_
  · rw [h1 hψ haf hψj, hsmul, rateAlong_mul _ (u := fun _ => a) (v := f) mdifferentiableAt_const
      (hf.mdifferentiableAt (by simp)), rateAlong_const, mul_zero, add_zero, ← mul_assoc, ← sq,
      Hj.sq_eq_one, one_mul]
    exact hXf p hp
  · have hp0 := Hj.mem_edge H.isCompactSide h0
    obtain ⟨q, hq, h2⟩ := h2 h0
    obtain ⟨c, -, hc⟩ := hX.rate_height
    obtain ⟨r, hr, hrs⟩ := exists_pos_mul_iff.2 (hfs p hp0)
    refine ⟨q * c p * r, mul_pos (mul_pos hq (hc p hp0).1) hr, ?_⟩
    rw [h2, hsmul, (hc p hp0).2, hrs, hψj p hp]
    ring
  · have hp0 := Hj.mem_edge H.isCompactSide h0
    have h3 := Hj.sign_iff p hp0
    rw [(hfs p hp0).1, (hfs p hp0).2] at h3
    rw [hψj p hp]
    rcases sq_eq_one_iff.1 Hj.sq_eq_one with rfl | rfl
    · rw [one_mul] at h3 ⊢
      exact ⟨h3.1.symm, h3.2.symm⟩
    · rw [neg_one_mul, neg_lt_zero] at h3
      rw [neg_one_mul, neg_pos, neg_eq_zero]
      refine ⟨?_, h3.2.symm⟩
      rw [← not_le, ← not_le, le_iff_lt_or_eq, le_iff_lt_or_eq, h3.1, eq_comm, ← h3.2,
        eq_comm (a := (0 : ℝ))]

/-- At the edge the tangent of half the angle of the map is such a function. -/
private theorem TurnsOutside.increases (H : TurnsOutside h E) {u : N → ℝ} {x : N} (hx : h x = 0)
    (hu : u =ᶠ[𝓝 x] fun y => halfAngle (E y)) : Increases h E u x := by
  obtain ⟨v, hv, hvh⟩ := H.exists_turn x hx.le
  have hre : 0 < 1 - (E x).re := sub_pos.2 ((H.re_neg x hx.ge).trans_le zero_le_one)
  refine Increases.congr (increases_of_vector (v := v) ?_
    (fun _ => ⟨1 - (E x).re, hre, ?_⟩) fun _ => ?_) hu
  · rw [rateAlong_halfAngle (H.contMDiff x) (Eventually.of_forall H.norm_eq_one)
      fun h1 => by simp [h1] at hre]
    exact div_pos hv hre
  · rw [hvh hx, halfAngle]
    field_simp
  · rw [halfAngle]
    exact ⟨(neg_pos.symm.trans (div_pos_iff_of_pos_right hre).symm), by simp [hre.ne']⟩

/-- The points of the side in copies of a piece. -/
def copies (P : Piece SphereThree) (h : N → ℝ) (E : N → ℂ) : Set N :=
  {y | 0 ≤ h y ∧ ∃ (W : TopologicalSpace.Opens SphereThree) (j : W → N) (a : ℝ),
    IsMappedCopy P W j a h E ∧ y ∈ range j}

/-- A copy that meets the copies of `P` only has points in such copies. -/
theorem IsMappedCopy.mem_copies [T2Space N] {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {P' : Piece M} {W' : TopologicalSpace.Opens M}
    {j' : W' → N} {a' : ℝ} (H : IsMappedCopy P' W' j' a' h E) {x y : N} (hx : x ∈ copies P h E)
    (hxj : x ∈ range j') (hy : 0 ≤ h y) (hyj : y ∈ range j') : y ∈ copies P h E := by
  obtain ⟨hx0, W, j, a, H', hxj'⟩ := hx
  exact ⟨hy, W, j, a, H', H.subset_range H' hx0 hxj hxj' ⟨hy, hyj⟩⟩

/-- The copies of `P` and the rest of the side are closed. -/
theorem HasCopiesOf.isClosed_copies [T2Space N] {S : Set PlacedPiece}
    (hc : HasCopiesOf S h E) (hh : Continuous h) (P : Piece SphereThree) :
    IsClosed (copies P h E) ∧ IsClosed ({y | 0 ≤ h y} \ copies P h E) := by
  have hK : IsClosed {y | 0 ≤ h y} := isClosed_le continuous_const hh
  constructor
  · refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun y hy => ?_)
    by_cases hy0 : 0 ≤ h y
    · obtain ⟨P', -, W', j', a', H, hyj⟩ := hc y hy0
      exact mem_of_superset (H.isOpen_range.mem_nhds hyj) fun z hz hz' =>
        hy (H.mem_copies hz' hz hy0 hyj)
    · exact mem_of_superset (hK.isOpen_compl.mem_nhds hy0) fun z hz hz' => hz hz'.1
  · refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun y hy => ?_)
    by_cases hy0 : 0 ≤ h y
    · obtain ⟨-, W, j, a, H, hyj⟩ := not_not.1 fun h1 => hy ⟨hy0, h1⟩
      exact mem_of_superset (H.isOpen_range.mem_nhds hyj) fun z hz hz' =>
        hz'.2 ⟨hz'.1, W, j, a, H, hz⟩
    · exact mem_of_superset (hK.isOpen_compl.mem_nhds hy0) fun z hz hz' => hz hz'.1

/-- **The function of the copies.** -/
theorem TurnsOutside.exists_increases [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N]
    (H : TurnsOutside h E) (ht : P.IsTaut)
    (he : Nonempty (P.edge ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    (hs : IsConnected P.sutures) {S : Set PlacedPiece} (hc : HasCopiesOf S h E) :
    ∃ ψ : N → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ ψ ∧
      ∀ x, x ∈ copies P h E ∨ h x = 0 → Increases h E ψ x := by
  obtain ⟨u, η, hη, hu, -, hu1⟩ := H.exists_halfAngle
  have hK : IsClosed {y | 0 ≤ h y} := H.isCompactSide.isCompact.isClosed
  obtain ⟨C, -, -, -, hKC, ψ, hψ, h1⟩ := H.isCompactSide.isCompact.induction_on
    (p := fun T => ∃ C : Set N, IsClosed C ∧ IsClosed ({y | 0 ≤ h y} \ C) ∧ C ⊆ {y | 0 ≤ h y} ∧
      T ∩ {y | 0 ≤ h y} ⊆ C ∧ ∃ ψ : N → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ ψ ∧
        ∀ x ∈ C, x ∈ copies P h E ∨ h x = 0 → Increases h E ψ x)
    ⟨∅, isClosed_empty, by simpa using hK, empty_subset _,
      by simp, u, hu, fun _ h => h.elim⟩
    (fun T T' hT ⟨C, h1, h2, h3, h4, h5⟩ => ⟨C, h1, h2, h3,
      (inter_subset_inter_left _ hT).trans h4, h5⟩)
    (fun T T' ⟨C, h1, h2, h3, h4, ψ, hψ, h5⟩ ⟨C', h1', h2', h3', h4', ψ', hψ', h5'⟩ => by
      obtain ⟨χ, hχ0, hχ1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (I := 𝓡 3) (n := ⊤)
        (h1'.inter h2) h1 (disjoint_left.2 fun x hx hx' => hx.2.2 hx')
      refine ⟨C ∪ C', h1.union h1', ?_, union_subset h3 h3', ?_,
        fun x => χ x * ψ x + (1 - χ x) * ψ' x,
        (χ.contMDiff.mul hψ).add ((contMDiff_const.sub χ.contMDiff).mul hψ'), fun x hx hx' => ?_⟩
      · rw [← sdiff_inter_sdiff]
        exact h2.inter h2'
      · rw [union_inter_distrib_right]
        exact union_subset_union h4 h4'
      · by_cases hxC : x ∈ C
        · refine (h5 x hxC hx').congr ?_
          filter_upwards [eventually_nhdsSet_iff_forall.1 hχ1 x hxC] with y hy
          simp [hy]
        · have hxC' := hx.resolve_left hxC
          refine (h5' x hxC' hx').congr ?_
          filter_upwards [eventually_nhdsSet_iff_forall.1 hχ0 x ⟨hxC', h3' hxC', hxC⟩] with y hy
          simp [hy])
    (fun x hx => by
      by_cases hxP : x ∈ copies P h E
      · obtain ⟨-, W, j, a, Hj, hxj⟩ := hxP
        obtain ⟨ψ, hψ, h1⟩ := Hj.exists_increases H ht he hs
        refine ⟨range j, mem_nhdsWithin_of_mem_nhds (Hj.isOpen_range.mem_nhds hxj),
          {y | 0 ≤ h y} ∩ range j, Hj.isClosed, ?_, inter_subset_left, (inter_comm _ _).subset,
          ψ, hψ, fun y hy _ => h1 y hy⟩
        rw [sdiff_self_inter]
        exact hK.inter Hj.isOpen_range.isClosed_compl
      · obtain ⟨P', -, W', j', a', Hj, hxj⟩ := hc x hx
        refine ⟨range j', mem_nhdsWithin_of_mem_nhds (Hj.isOpen_range.mem_nhds hxj),
          {y | 0 ≤ h y} ∩ range j', Hj.isClosed, ?_, inter_subset_left, (inter_comm _ _).subset,
          u, hu, fun y hy hy' => ?_⟩
        · rw [sdiff_self_inter]
          exact hK.inter Hj.isOpen_range.isClosed_compl
        · rcases hy' with hy' | hy'
          · exact absurd (Hj.mem_copies hy' hy.2 hx hxj) hxP
          · exact H.increases hy' (hu1 y (by rw [hy']; exact neg_nonpos.2 hη.le)).2)
  exact ⟨ψ, hψ, fun x hx => h1 x (hKC ⟨hx.elim (fun h => h.1) fun h => h.ge,
    hx.elim (fun h => h.1) fun h => h.ge⟩) hx⟩

end FurtherProofs.PropertyP

end
