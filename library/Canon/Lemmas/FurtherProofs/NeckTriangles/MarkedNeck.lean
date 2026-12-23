/-
The structure of a long neck with marked points in the torus.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.StabPathFormulas
import Canon.Lemmas.FurtherProofs.NeckTriangles.SplitMap

/-!
# The structure of a long neck with marked points

The structure of a long neck on the model depends on a cut-off `κ` of the sum in the torus only
through the value at the sum, and where that value is zero it is the split structure.  So with a
cut-off that vanishes near marked points of the torus it is the complex structure at the tuples
with a point near a marked one, and it is as before where the sum is off the marked points.

## Main results

* `FurtherProofs.NeckTriangles.stabPath_congr`: the structure depends on the cut-off at the sum.
* `FurtherProofs.NeckTriangles.isOuterProduct_stabPath`,
  `FurtherProofs.NeckTriangles.isBlendStructure_stabPath`,
  `FurtherProofs.NeckTriangles.hasHolomorphicSum_stabPath`: what the map from the split model
  needs of it.
* `FurtherProofs.NeckTriangles.stabPath_eq_base_of_mark`: near a marked point it is the split one.
-/

open Set Metric Topology Filter SymmetricProductSpace HeegaardFloer

open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.NeckTriangles

open FloerAnalysis FloerAnalysis.Stab PairBlend

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [Nonempty X]
  {m : ℕ} {c c₀ : BoundaryCoordinates X 1} {r B l : ℝ} {β : ℂ → ℝ}
  {χ₃ : SymmetricProductSpace X m → ℝ} {κ κ' : AngleTorus → ℝ}
  {K₃ : Set (SymmetricProductSpace X m)} {χ : AngleTorus → ℝ}

section Congr

variable {J : ℝ → ∀ x : SymmetricProductSpace X (m + 1),
  TangentSpace 𝓘(ℝ, Fin (m + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (m + 1) → ℂ) x}

/-- The structure of a long neck at a tuple depends on the twist only at the parameters of the
tuple. -/
theorem stabPath_congr_twist {χ₃' : SymmetricProductSpace X m → ℝ}
    {y : SymmetricProductSpace (ModelSurface c) (m + 1 + 1)}
    (hy : y ∈ (neckZoneChart (m := m) c c₀ r).target →
      neckTwist χ₃ κ l β ((neckZoneChart (m := m) c c₀ r).symm y) =
        neckTwist χ₃' κ' l β ((neckZoneChart (m := m) c c₀ r).symm y)) (s : ℝ) :
    stabPath c c₀ r χ χ₃ κ l β J s y = stabPath c c₀ r χ χ₃' κ' l β J s y := by
  have hmap : chartChangeMap (zoneModel m) (neckZoneChart c c₀ r) (zoneField (neckTwist χ₃ κ l β))
      (neckBasePath c χ J) s y = chartChangeMap (zoneModel m) (neckZoneChart c c₀ r)
        (zoneField (neckTwist χ₃' κ' l β)) (neckBasePath c χ J) s y := by
    rw [chartChangeMap, chartChangeMap]
    split_ifs with hyt
    · rw [zoneField, zoneField, hy hyt]
    · rfl
  exact hmap

/-- **The structure of a long neck depends on the cut-off of the sum only at the sum.** -/
theorem stabPath_congr (h : IsNeckZone c c₀ r B l β χ₃ κ K₃)
    {y : SymmetricProductSpace (ModelSurface c) (m + 1 + 1)}
    (hy : κ (torusSum (pinchMap c (neckFunction c₀ β l)) y) =
      κ' (torusSum (pinchMap c (neckFunction c₀ β l)) y)) (s : ℝ) :
    stabPath c c₀ r χ χ₃ κ l β J s y = stabPath c c₀ r χ χ₃ κ' l β J s y := by
  refine stabPath_congr_twist (fun hyt => ?_) s
  have hsum := h.torusSum_zone ((neckZoneChart (m := m) c c₀ r).map_target hyt)
  rw [(neckZoneChart (m := m) c c₀ r).right_inv hyt] at hsum
  rw [neckTwist, neckTwist, ← hsum, hy]

end Congr

/-- A tuple of the core has a point in the annulus of the cut-off. -/
theorem exists_mem_annulus_of_mem_core (h : IsNeckZone c c₀ r B l β χ₃ κ K₃)
    {y : SymmetricProductSpace (ModelSurface c) (m + 1 + 1)}
    (hy : y ∈ neckZoneChart c c₀ r '' zoneCore r K₃) :
    ∃ a ∈ (oldMap c).source, a ∈ (c₀.coord 0).source ∧
      (r ≤ ‖c₀.coord 0 a‖ ∧ ‖c₀.coord 0 a‖ ≤ 2 * r) ∧ oldMap c a ∈ points y := by
  obtain ⟨q, hq, rfl⟩ := hy
  obtain ⟨a, has, ha₀, hval, hpts, -, -⟩ := h.points_zone (h.zoneCore_subset hq)
  exact ⟨a, has, ha₀, hval.symm ▸ hq.2.1, hpts ▸
    Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)⟩

variable {J : ∀ x : SymmetricProductSpace X (m + 1),
    TangentSpace 𝓘(ℝ, Fin (m + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (m + 1) → ℂ) x}
  {V : Set (SymmetricProductSpace X (m + 1))}
  (hV : ∀ x : SymmetricProductSpace X (m + 1),
    (∃ a ∈ points x, a ∈ (c₀.coord 0).source) → x ∈ V)
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
    fun p : ModelSurface c => TangentSpace 𝓘(ℝ, ℂ) p}
  (hJ : IsNearlySymmetricPathFor SymmetricProductSpace.mk (neckNearDiagonal c V) g
    (neckBasePath c χ fun _ => J))
include hV hJ

/-- At the outer tuples the structure is the scaled product. -/
theorem isOuterProduct_stabPath (h : IsNeckZone c c₀ r B l β χ₃ κ K₃) (hr : 2 * r < 4) :
    IsOuterProduct c c₀ r χ J (stabPath c c₀ r χ χ₃ κ l β (fun _ => J) 0) := by
  intro x hx e he v b
  obtain ⟨hf, hf'⟩ := contMDiffOn_oldPiece c
  obtain ⟨hes, hen⟩ := mem_newMap_source_crossNbhd h.shrunk.target he
  have hx' : ∀ a ∈ points x, a ∈ (c₀.coord 0).source → 2 * r < ‖c₀.coord 0 a‖ := fun a ha =>
    (notMem_disc_iff h.shrunk.target₀ hr).1 (hx a ha)
  have hxo : ∀ a ∈ points x, a ∈ (oldPiece c).source := fun a ha => h.mem_oldPiece fun ha₀ => by
    linarith [hx' a ha ha₀, h.four_mul_le, h.cutoff.pos]
  have hxe : (x, newMap c e) ∈ (splitChart (d := m + 1) (oldPiece c) (isOpen_torusBand c)
      (disjoint_oldPiece_torusBand c)).source := (mem_splitChart_source _ _ _).2
    ⟨hxo, e, ⟨hes, notMem_disc torusCoordinates_target (by norm_num) fun hs' =>
      disjoint_left.1 (disjoint_torusCoord_source_crossNbhd (by norm_num)) hs' he⟩, rfl⟩
  have hcore : gluePoint (oldMap c) (x, newMap c e) ∉ neckZoneChart c c₀ r '' zoneCore r K₃ := by
    intro hy
    obtain ⟨a, has, ha₀, ⟨-, har⟩, hay⟩ := exists_mem_annulus_of_mem_core h hy
    rw [points_gluePoint, Multiset.mem_cons, Multiset.mem_map] at hay
    rcases hay with hae | ⟨b, hb, hba⟩
    · exact hen ((show oldMap c a = newMap c e from hae) ▸ (oldMap c).map_source has)
    · obtain rfl := (oldMap c).injOn (oldPiece_source_subset c (hxo b hb)) has hba
      linarith [hx' b hb ha₀]
  refine (h.stabPath_eq_base hV hJ ⟨le_rfl, zero_le_one⟩ hcore _).trans ?_
  refine (splitPath_gluePoint (χ := torusFunction c χ) (J := fun _ => J) (oldPiece c)
    (isOpen_torusBand c) (disjoint_oldPiece_torusBand c) hf hf' 0 (newMap c)
    (contMDiffOn_newMap c).1 hes hxe v b).trans ?_
  rw [torusFunction, if_pos ((newMap c).map_source hes), (newMap c).left_inv hes]
  rfl

/-- **At the inner tuples the structure is the image of `i`** where the cut-off of the sum is as
for a neck without marked points. -/
theorem isBlendStructure_stabPath {κ₀ : AngleTorus → ℝ} (h : IsNeckZone c c₀ r B l β χ₃ κ K₃)
    (h₀ : IsNeckZone c c₀ r B l β χ₃ κ₀ K₃)
    (hκ₀ : ∀ e ∉ (torusCoordinates.coord 0).symm '' ball 0 (11 / 4), κ₀ e = 1)
    {N : Set AngleTorus} (hκ : ∀ e ∉ N, κ e = κ₀ e) {O : Set (SymmetricProductSpace X (m + 1))}
    (hO : ∀ x ∈ O, ∃ (b : X) (x₃ : SymmetricProductSpace X m), points x = b ::ₘ points x₃ ∧
      (b ∈ (c₀.coord 0).source ∧ ‖c₀.coord 0 b‖ < 1) ∧ χ₃ x₃ = 1 ∧ ∀ a ∈ points x₃, a ∈ farSide c₀)
    (hJI : ∀ x : SymmetricProductSpace X (m + 1), (∃ a ∈ points x, a ∈ (c₀.coord 0).source) →
      ∀ v : Fin (m + 1) → ℂ, J x v = Complex.I • v) :
    IsBlendStructure c c₀ r l β O N (stabPath c c₀ r χ χ₃ κ l β (fun _ => J) 0) where
  eq_I_of_two y h2 hann v := h.stabPath_eq_I_of_two hV hJ (fun _ _ => hJI) ⟨le_rfl, zero_le_one⟩
    h2 hann v
  eq_zone q hqO hr1 hr2 hsum v a b hab := by
    obtain ⟨b', x₃, hx, hb, hχ₃, hfar⟩ := hO _ hqO
    have hx₃ : q.1 = x₃ := by
      rw [points_appendPoint, Multiset.cons_eq_cons] at hx
      rcases hx with ⟨-, hx⟩ | ⟨-, cs, -, hx⟩
      · exact SymmetricProductSpace.ext hx
      · exact absurd (hfar _ (hx ▸ Multiset.mem_cons_self _ _)) center_spec.2.2
    subst hx₃
    have hr := h.cutoff.pos
    obtain ⟨hoff, -⟩ := h.shrunk.offLattice_of_torusBlend_mem h.cutoff h.long
      (by linarith : r / 2 ≤ ‖q.2.1‖) hsum.1
    have hq : q ∈ (neckZoneChart (m := m) c c₀ r).source := by
      refine h.mem_source_iff.2 ⟨hfar, ⟨by linarith, by linarith⟩, ?_⟩
      rw [mem_torusDisc_iff (by norm_num), not_le]
      have h1 := mem_offLattice.1 hoff 0 (zero_mem _)
      rw [sub_zero] at h1
      linarith
    have hval : gluePoint (oldMap c) (appendPoint (q.1, (c₀.coord 0).symm q.2.1), newMap c q.2.2) =
        neckZoneChart c c₀ r q := congrFun IsNeckZone.gluePoint_eq_neckZoneChart q
    rw [stabPath_congr h (κ' := κ₀)
      (by rw [hval, h.torusSum_zone hq]; exact hκ _ hsum.2) 0]
    exact h₀.stabPath_zone hκ₀ 0 hχ₃ hfar ⟨hr1, hr2⟩ hsum.1 v hab

/-- **Near the crossing tuples the sum is holomorphic** off the puncture where the cut-off of the
sum is as for a neck without marked points. -/
theorem hasHolomorphicSum_stabPath [CompactSpace X] {t : ℝ} {κ₀ : AngleTorus → ℝ}
    (h : IsNeckZone c c₀ r B (t ^ 20) β χ₃ κ K₃) (h₀ : IsNeckZone c c₀ r B (t ^ 20) β χ₃ κ₀ K₃)
    (hκ₀ : ∀ e ∉ (torusCoordinates.coord 0).symm '' ball 0 (11 / 4), κ₀ e = 1)
    {N : Set AngleTorus} (hκ : ∀ e ∉ N, κ e = κ₀ e) {O : Set (SymmetricProductSpace X (m + 1))}
    (hO : ∀ x ∈ O, ∃ (b : X) (x₃ : SymmetricProductSpace X m), points x = b ::ₘ points x₃ ∧
      χ₃ x₃ = 1 ∧ ∀ a ∈ points x₃, a ∈ farSide c₀)
    (hJI : ∀ x : SymmetricProductSpace X (m + 1), (∃ a ∈ points x, a ∈ (c₀.coord 0).source) →
      ∀ v : Fin (m + 1) → ℂ, J x v = Complex.I • v) :
    HasHolomorphicSum c₀ O ((torusCoordinates.coord 0).symm '' closedBall 0 3 ∪ N) t c β
      (stabPath c c₀ r χ χ₃ κ (t ^ 20) β (fun _ => J) 0) := by
  intro y h2 hyO hsum v
  rw [stabPath_congr h (κ' := κ₀) (hκ _ fun hN => hsum (Or.inr hN)) 0]
  exact h₀.mfderiv_torusSum_stabPath hV (fun _ _ => hJI) hJ hκ₀ hO ⟨le_rfl, zero_le_one⟩ h2 hyO
    (fun h => hsum (Or.inl h)) v

/-- **Near a marked point the structure is the split one**: at a tuple with a point of the torus
about which the cut-off of the sum vanishes. -/
theorem stabPath_eq_base_of_mark (h : IsNeckZone c c₀ r B l β χ₃ κ K₃) {e : AngleTorus}
    (he : e ∈ (newMap c).source)
    (hκ : ∀ w : ℂ, ‖w‖ ≤ l / r → κ (centredProj (centredLift e + w)) = 0)
    {y : SymmetricProductSpace (ModelSurface c) (m + 1 + 1)} (hy : newMap c e ∈ points y)
    (v : Fin (m + 1 + 1) → ℂ) :
    stabPath c c₀ r χ χ₃ κ l β (fun _ => J) 0 y v = neckBasePath c χ (fun _ => J) 0 y v := by
  by_cases hcore : y ∈ neckZoneChart c c₀ r '' zoneCore r K₃
  swap
  · exact h.stabPath_eq_base hV hJ ⟨le_rfl, zero_le_one⟩ hcore v
  obtain ⟨q, hqc, rfl⟩ := hcore
  have hq := h.zoneCore_subset hqc
  have hl := h.shrunk.pos
  have hr := h.cutoff.pos
  obtain ⟨a, has, ha₀, hval, hpts, hnew, hold⟩ := h.points_zone hq
  have hqe : e = q.2.2 := by
    rw [hpts, Multiset.mem_cons, Multiset.mem_cons] at hy
    have hno : ∀ b ∈ (oldMap c).source, newMap c e = oldMap c b → b ∈ (c₀.coord 0).source ∧
        ‖c₀.coord 0 b‖ < 4 * l := fun b hb hbe =>
      h.shrunk.norm_lt_of_mem_newMap_target hb (hbe ▸ (newMap c).map_source he)
    rcases hy with hy | hy | hy
    · refine (newMap c).injOn he ?_ hy
      rw [newMap_source c h.shrunk.target]
      exact fun hd => (h.mem_source_iff.1 hq).2.2
        (image_mono (closedBall_subset_closedBall (by norm_num)) hd)
    · have := (hno a has hy).2
      rw [hval] at this
      linarith [hqc.2.1.1, h.long]
    · obtain ⟨b, hb, hbe⟩ := Multiset.mem_map.1 hy
      obtain ⟨h₁, h₂⟩ := hno b (hold b hb).1 hbe.symm
      linarith [norm_coord_of_mem_farSide ((h.mem_source_iff.1 hq).1 b hb) h₁, h.four_mul_le_one]
  have hsum : κ (torusBlend (l / 4) β q.2).2 = 0 := by
    have hζ : r ≤ ‖q.2.1‖ := hqc.2.1.1
    obtain ⟨hβ0, hβ1⟩ := h.cutoff.mem_Icc q.2.1
    rw [torusBlend_snd, ← hqe]
    refine hκ _ ?_
    rw [norm_mul, norm_div, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hβ0,
      Real.norm_of_nonneg (by positivity)]
    calc β q.2.1 * (l / 4 / ‖q.2.1‖) ≤ 1 * (l / r) := by gcongr; linarith
      _ = l / r := one_mul _
  have h' : IsNeckZone c c₀ r B l β (fun _ : SymmetricProductSpace X m => (0 : ℝ)) κ ∅ :=
    { h with
      contMDiff_others := contMDiff_const
      others_mem_Icc := fun _ => ⟨le_rfl, zero_le_one⟩
      others_eq_zero := fun _ _ => rfl
      isCompact := isCompact_empty
      nodup := fun _ hx => hx.elim
      far := fun _ hx => hx.elim }
  rw [stabPath_congr_twist (χ₃' := fun _ => (0 : ℝ)) (κ' := κ) (fun _ => ?_) 0]
  · refine h'.stabPath_eq_base hV hJ ⟨le_rfl, zero_le_one⟩ ?_ v
    rintro ⟨q', hq', -⟩
    exact hq'.1
  · rw [(neckZoneChart (m := m) c c₀ r).left_inv hq, neckTwist, neckTwist, hsum, mul_zero, mul_zero]

/-- At such a tuple it is the complex structure when the cut-off of the scaling vanishes at the
point of the torus. -/
theorem stabPath_eq_I_of_cutoff (h : IsNeckZone c c₀ r B l β χ₃ κ K₃) {e : AngleTorus}
    (he : e ∉ (torusCoordinates.coord 0).symm '' closedBall 0 3)
    (hκ : ∀ w : ℂ, ‖w‖ ≤ l / r → κ (centredProj (centredLift e + w)) = 0) (hχ : χ e = 0)
    {y : SymmetricProductSpace (ModelSurface c) (m + 1 + 1)} (hy : newMap c e ∈ points y)
    (v : Fin (m + 1 + 1) → ℂ) :
    stabPath c c₀ r χ χ₃ κ l β (fun _ => J) 0 y v = Complex.I • v := by
  have hes : e ∈ (newMap c).source := by
    rw [newMap_source c h.shrunk.target]
    exact fun hd => he (image_mono (closedBall_subset_closedBall (by norm_num)) hd)
  refine (stabPath_eq_base_of_mark hV hJ h hes hκ hy v).trans ?_
  obtain ⟨hf, hf'⟩ := contMDiffOn_oldPiece c
  refine splitPath_apply_of_eq _ _ _ hf hf' (fun hyt => ?_) v
  set Φ := splitChart (d := m + 1) (oldPiece c) (isOpen_torusBand c) (disjoint_oldPiece_torusBand c)
  have hsrc := (mem_splitChart_source _ _ _).1 (Φ.map_target hyt)
  have hpts : points y = (Φ.symm y).2 ::ₘ (points (Φ.symm y).1).map (oldPiece c) := by
    conv_lhs => rw [← Φ.right_inv hyt, splitChart_apply, points_appendPoint, points_map]
  rw [hpts, Multiset.mem_cons] at hy
  have hye : newMap c e = (Φ.symm y).2 := hy.resolve_right fun hm => by
    obtain ⟨b, hb, hbe⟩ := Multiset.mem_map.1 hm
    exact disjoint_left.1 (disjoint_oldPiece_torusBand c)
      (hbe ▸ (oldPiece c).map_source (hsrc.1 b hb)) ⟨e, ⟨hes, he⟩, rfl⟩
  rw [← hye, torusFunction, if_pos ((newMap c).map_source hes), (newMap c).left_inv hes, hχ,
    Scaling.scaleToI_zero]

/-- At such a tuple it is the complex structure unless the tuple is split. -/
theorem stabPath_eq_I_of_notMem_split [CompactSpace X] (h : IsNeckZone c c₀ r B l β χ₃ κ K₃)
    (hJI : ∀ x : SymmetricProductSpace X (m + 1), (∃ a ∈ points x, a ∈ (c₀.coord 0).source) →
      ∀ v : Fin (m + 1) → ℂ, J x v = Complex.I • v) {e : AngleTorus} (he : e ∈ (newMap c).source)
    (hκ : ∀ w : ℂ, ‖w‖ ≤ l / r → κ (centredProj (centredLift e + w)) = 0) {ρ : ℝ}
    (hlρ : 4 * l ≤ ρ) (hρ : ρ ≤ 3) {y : SymmetricProductSpace (ModelSurface c) (m + 1 + 1)}
    (hy : newMap c e ∈ points y)
    (hys : y ∉ (splitChart (d := m + 1) (outerPiece c c₀ ρ) (isOpen_innerSide c c₀ ρ)
      (disjoint_outerPiece_innerSide c c₀ ρ)).target) (v : Fin (m + 1 + 1) → ℂ) :
    stabPath c c₀ r χ χ₃ κ l β (fun _ => J) 0 y v = Complex.I • v := by
  classical
  refine (stabPath_eq_base_of_mark hV hJ h he hκ hy v).trans ?_
  have hin : newMap c e ∈ innerSide c c₀ ρ := Or.inl ((newMap c).map_source he)
  have h1 : 0 < (points y).countP (· ∈ innerSide c c₀ ρ) := Multiset.countP_pos.2 ⟨_, hy, hin⟩
  rcases (show 2 ≤ (points y).countP (· ∈ innerSide c c₀ ρ) ∨
    (points y).countP (· ∈ innerSide c c₀ ρ) = 1 by omega) with h2 | h2
  · exact neckBasePath_eq_I_of_two (J := fun _ => J) (fun _ _ => hJI) h.shrunk
      ⟨le_rfl, zero_le_one⟩ hlρ h2 v
  rw [mem_splitChart_target_iff, and_iff_left h2] at hys
  push Not at hys
  obtain ⟨a, ha, hao⟩ := hys
  have hai : a ∉ innerSide c c₀ ρ := fun h' => hao (Or.inr h')
  obtain ⟨x, hx, rfl⟩ := exists_oldMap_of_notMem_innerSide hai
  have hx₀ : x ∈ (c₀.coord 0).source ∧ ‖c₀.coord 0 x‖ ≤ ρ := by
    by_contra hx₀
    exact hao (Or.inl ((outerPiece c c₀ ρ).map_source
      ((h.shrunk.mem_outerPiece_source hlρ (by linarith)).2 hx₀)))
  refine neckBasePath_eq_I (J := fun _ => J) (fun _ _ => hJI) ⟨le_rfl, zero_le_one⟩ hx hx₀.1 ha
    (oldMap_notMem_torusBand h.shrunk hx fun _ => hlρ.trans (le_of_not_gt fun hlt => ?_)) v
  exact hai ((h.shrunk.oldMap_mem_innerSide_iff hlρ hx).2 ⟨hx₀.1, hlt⟩)

end FurtherProofs.NeckTriangles

end
