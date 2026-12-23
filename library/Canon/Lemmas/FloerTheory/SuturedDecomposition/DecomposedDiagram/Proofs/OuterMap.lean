/-
The cut map away from the ends.
-/
import Canon.Lemmas.FloerTheory.SuturedDecomposition.DecomposedDiagram.Proofs.SegmentMap

/-!
# The cut map away from the ends

Where the function on the pieces is at least `1/2` the middle of the region, at levels up to `1/4`,
is carried by the stretch.  Beyond it, in either direction, the trajectory is stretched up to its
exit: the target height of a point moves from its own height at the level `1/4` to that of the exit
at the edge of the region.

## Main definitions and results

* `FarFloer.Sutured.CutData.targetHeight`, `FarFloer.Sutured.CutData.IsOuterPoint`
* `FarFloer.Sutured.CutData.exists_outerMap`: the map.
-/

open Set Filter Function Manifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace FarFloer.Sutured

open _root_.Sutured _root_.Sutured.BalancedDiagram

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {D : BalancedDiagram γ} {C : SurfaceCut D.Surface}
  {S : DecomposingSurface γ}

/-- The exit in a direction, if there is one. -/
def exitTime (D : BalancedDiagram γ) (S : DecomposingSurface γ) (σ : ℝ) (x : M) : ℝ × M :=
  open Classical in if h : ∃ a : ℝ × M, IsExit D S σ x a.1 a.2 then h.choose else (0, x)

theorem IsExit.exitTime_eq {σ t : ℝ} {x y : M} (h : IsExit D S σ x t y) (hσ : σ = 1 ∨ σ = -1) :
    exitTime D S σ x = (t, y) := by
  have hex : ∃ a : ℝ × M, IsExit D S σ x a.1 a.2 := ⟨(t, y), h⟩
  rw [exitTime, dif_pos hex]
  obtain ⟨h1, h2⟩ := hex.choose_spec.unique hσ h
  exact Prod.ext h1 h2

theorem isExit_exitTime {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {x : M}
    (h : ∃ t y, IsExit D S σ x t y) :
    IsExit D S σ x (exitTime D S σ x).1 (exitTime D S σ x).2 := by
  obtain ⟨t, y, hty⟩ := h
  rw [hty.exitTime_eq hσ]
  exact hty

theorem continuousOn_exitTime (ha : D.IsAdaptedTo C S) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {X : Set M}
    (hX : ∀ x ∈ X, ∃ t y, IsExit D S σ x t y) : ContinuousOn (exitTime D S σ) X := fun x hx => by
  obtain ⟨h1, h2⟩ := tendsto_exit ha hσ (xs := id) (ts := fun z => (exitTime D S σ z).1)
    (ys := fun z => (exitTime D S σ z).2) (l := 𝓝[X] x)
    (eventually_nhdsWithin_of_forall fun z hz => isExit_exitTime hσ (hX z hz))
    nhdsWithin_le_nhds (isExit_exitTime hσ (hX x hx))
  exact h1.prodMk_nhds h2

/-- **The segments up to the exits, in the cut.** -/
theorem exists_exitMap (ha : D.IsAdaptedTo C S) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {X : Set M}
    (hX : ∀ x ∈ X, ∃ t y, IsExit D S σ x t y) {G : M → M} (hG : IsCutStretch S G) :
    ∃ Φ : M × ℝ → M, ContinuousOn Φ (X ×ˢ Icc 0 1) ∧
      ∀ x ∈ X, ∀ u ∈ Icc (0 : ℝ) 1, ∃ r ∈ uIcc 0 (exitTime D S σ x).1, ∃ p,
        CurveReaches D.field x r p ∧
        D.height p = D.height x + (D.height (exitTime D S σ x).2 - D.height x) * u ∧
        Φ (x, u) = S.extendAcross G (-σ) p := by
  classical
  have hE : ∀ a : X, IsExit D S σ a (exitTime D S σ a).1 (exitTime D S σ a).2 := fun a =>
    isExit_exitTime hσ (hX a a.2)
  have hc := continuousOn_exitTime ha hσ hX
  have hrefl : ∀ a : X, CurveReaches D.field (a : M) 0 a := fun a => by
    obtain ⟨c, hc, hc0, -⟩ := (hE a).reaches
    exact ⟨c, hc.mono (uIcc_subset_uIcc_left left_mem_uIcc), hc0, hc0⟩
  set w : M → ℝ := fun y => if y ∈ S.carrier then -σ else 0 with hw
  have hwS : ∀ {y : M} {v : ℝ}, v ≠ 0 → w y = v → y ∈ S.carrier ∧ v = -σ := fun {y v} hv h => by
    by_cases hy : y ∈ S.carrier
    · rw [hw] at h
      simp only [if_pos hy] at h
      exact ⟨hy, h.symm⟩
    · rw [hw] at h
      simp only [if_neg hy] at h
      exact absurd h.symm hv
  have hoff : ∀ (a : X), ∀ r ∈ uIcc 0 (exitTime D S σ a).1, r ≠ (exitTime D S σ a).1 → ∀ p,
      CurveReaches D.field (a : M) r p → p ∉ S.carrier := fun a r hr hne p hp =>
    ((hE a).inside r hr hne p hp).2
  have hend : ∀ (a : X), ∀ r ∈ uIcc 0 (exitTime D S σ a).1, ∀ p, CurveReaches D.field (a : M) r p →
      S.extendAcross G (w (exitTime D S σ a).2) p = S.extendAcross G (-σ) p := by
    intro a r hr p hp
    by_cases hpS : p ∈ S.carrier
    · obtain rfl : r = (exitTime D S σ a).1 := by_contra fun hne => hoff a r hr hne p hp hpS
      have hy : (exitTime D S σ a).2 ∈ S.carrier :=
        (hE a).reaches.eq D.isGradientLike.1 hp ▸ hpS
      rw [hw]
      simp only [if_pos hy]
    · rw [S.extendAcross_of_notMem hpS, S.extendAcross_of_notMem hpS]
  have hfin : ∀ {Ψ : X × ℝ → M}, ContinuousOn Ψ (univ ×ˢ Icc 0 1) →
      ∃ Φ : M × ℝ → M, ContinuousOn Φ (X ×ˢ Icc 0 1) ∧ ∀ (a : X) u, Φ ((a : M), u) = Ψ (a, u) := by
    intro Ψ hΨ
    refine ⟨fun c => if h : c.1 ∈ X then Ψ (⟨c.1, h⟩, c.2) else c.1, ?_, fun a u => dif_pos a.2⟩
    have he : X ×ˢ Icc (0 : ℝ) 1 =
        Prod.map Subtype.val id '' ((univ : Set X) ×ˢ Icc (0 : ℝ) 1) := by
      rw [Set.prodMap_image_prod, image_univ, Subtype.range_coe, image_id]
    rw [he, (Topology.IsInducing.subtypeVal.prodMap Topology.IsInducing.id).continuousOn_image_iff]
    exact hΨ.congr fun c _ => dif_pos c.1.2
  rcases hσ with rfl | rfl
  · obtain ⟨-, -, s, P, hs, hP, hsP⟩ := exists_heightPoint (X := X) (q := fun a => (a : M))
      (σ := fun _ => (0 : ℝ)) (τ := fun a => (exitTime D S 1 a).1) (y₀ := fun a => (a : M))
      (y₁ := fun a => (exitTime D S 1 a).2) continuous_subtype_val continuous_const
      hc.domRestrict.fst (fun a => by linarith [(hE a).mul_pos])
      (fun a => (hE a).field_ne_zero (Or.inl rfl)) hrefl fun a => (hE a).reaches
    obtain ⟨Φ, hΦc, hΦ⟩ := hfin (ha.continuousOn_extendAcross (X := X) (q := fun a => (a : M))
      (σ := fun _ => (0 : ℝ)) (τ := fun a => (exitTime D S 1 a).1) (y₀ := fun a => (a : M))
      (y₁ := fun a => (exitTime D S 1 a).2) (sd := fun a => w (exitTime D S 1 a).2)
      continuous_const hc.domRestrict.fst hrefl (fun a => (hE a).reaches) hs hP
      (fun a u hu => ⟨(hsP a u hu).1, (hsP a u hu).2.1⟩)
      (fun a r hr p hp => hoff a r (by rw [uIcc_of_le (by linarith [(hE a).mul_pos])]
                                       exact Ioo_subset_Icc_self hr) hr.2.ne p hp)
      (fun a _ hy => if_pos hy) (fun a _ hy => absurd hy (hE a).start_mem.2)
      (fun a h => (hwS (by norm_num) h).1)
      (fun a h => by have := (hwS one_ne_zero h).2; norm_num at this)
      (fun a h => absurd h.symm (hE a).time_ne_zero) hG.continuousOn hG.tendsto_pos hG.tendsto_neg)
    refine ⟨Φ, hΦc, fun x hx u hu => ?_⟩
    obtain ⟨h1, h2, h3⟩ := hsP ⟨x, hx⟩ u hu
    have hmem : s (⟨x, hx⟩, u) ∈ uIcc 0 (exitTime D S 1 x).1 := by
      rw [uIcc_of_le (by linarith [(hE ⟨x, hx⟩).mul_pos])]
      exact h1
    exact ⟨_, hmem, _, h2, by rw [h3]; ring, (hΦ ⟨x, hx⟩ u).trans (hend ⟨x, hx⟩ _ hmem _ h2)⟩
  · obtain ⟨-, -, s, P, hs, hP, hsP⟩ := exists_heightPoint (X := X) (q := fun a => (a : M))
      (σ := fun a => (exitTime D S (-1) a).1) (τ := fun _ => (0 : ℝ))
      (y₀ := fun a => (exitTime D S (-1) a).2) (y₁ := fun a => (a : M)) continuous_subtype_val
      hc.domRestrict.fst continuous_const (fun a => by linarith [(hE a).mul_pos])
      (fun a => (hE a).field_ne_zero (Or.inr rfl)) (fun a => (hE a).reaches) hrefl
    have hΨ := ha.continuousOn_extendAcross (X := X) (q := fun a => (a : M))
      (σ := fun a => (exitTime D S (-1) a).1) (τ := fun _ => (0 : ℝ))
      (y₀ := fun a => (exitTime D S (-1) a).2) (y₁ := fun a => (a : M))
      (sd := fun a => w (exitTime D S (-1) a).2) hc.domRestrict.fst continuous_const
      (fun a => (hE a).reaches) hrefl hs hP (fun a u hu => ⟨(hsP a u hu).1, (hsP a u hu).2.1⟩)
      (fun a r hr p hp => hoff a r (by rw [uIcc_of_ge (by linarith [(hE a).mul_pos])]
                                       exact Ioo_subset_Icc_self hr) hr.1.ne' p hp)
      (fun a _ hy => absurd hy (hE a).start_mem.2)
      (fun a _ hy => by rw [hw]; simp only [if_pos hy, neg_neg])
      (fun a h => by have := (hwS (by norm_num) h).2; norm_num at this)
      (fun a h => (hwS one_ne_zero h).1)
      (fun a h => absurd h (hE a).time_ne_zero) hG.continuousOn hG.tendsto_pos hG.tendsto_neg
    obtain ⟨Φ, hΦc, hΦ⟩ := hfin hΨ
    refine ⟨fun c => Φ (c.1, 1 - c.2), hΦc.comp (by fun_prop) fun c hc =>
      ⟨hc.1, ⟨by linarith [hc.2.2], by linarith [hc.2.1]⟩⟩, fun x hx u hu => ?_⟩
    obtain ⟨h1, h2, h3⟩ := hsP ⟨x, hx⟩ (1 - u) ⟨by linarith [hu.2], by linarith [hu.1]⟩
    have hmem : s (⟨x, hx⟩, 1 - u) ∈ uIcc 0 (exitTime D S (-1) x).1 := by
      rw [uIcc_of_ge (by linarith [(hE ⟨x, hx⟩).mul_pos])]
      exact h1
    exact ⟨_, hmem, _, h2, by rw [h3]; ring, (hΦ ⟨x, hx⟩ (1 - u)).trans (hend ⟨x, hx⟩ _ hmem _ h2)⟩

namespace CutData

variable (K : CutData D C S)

/-- The height of the edge of the region above a point. -/
def edgeLevel (x : M) : ℝ := profileHeight K.width K.profile (K.radius x)

/-- How far a point is from the level `1/4` to the edge, in a direction. -/
def outerShare (σ : ℝ) (x : M) : ℝ :=
  max 0 ((σ * K.level x - 1 / 4) / (K.edgeLevel x - 1 / 4))

/-- The height to which a point is moved. -/
def targetHeight (x : M) : ℝ :=
  D.height x + (D.height (exitTime D S 1 x).2 - D.height x) * K.outerShare 1 x +
    (D.height (exitTime D S (-1) x).2 - D.height x) * K.outerShare (-1) x

/-- The point to which a point is moved. -/
def IsOuterPoint (x p : M) : Prop :=
  (|K.level x| ≤ 1 / 4 ∧ p = x) ∨
    ∃ σ, (σ = 1 ∨ σ = -1) ∧ 1 / 4 < σ * K.level x ∧ ∃ r ∈ uIcc 0 (exitTime D S σ x).1,
      CurveReaches D.field x r p ∧ D.height p = K.targetHeight x

/-- The side on which a point is moved. -/
def outerSide (x : M) : ℝ := if 0 < K.level x then -1 else 1

theorem outerSide_eq {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {x : M} (h : 0 < σ * K.level x) :
    K.outerSide x = -σ := by
  rcases hσ with rfl | rfl
  · rw [outerSide, if_pos (by linarith)]
  · rw [outerSide, if_neg (by linarith), neg_neg]

theorem abs_level_le {x : M} (hx : x ∈ K.region) : |K.level x| ≤ K.edgeLevel x :=
  (K.isBandProfile.steepProfile_le_iff (K.radius_mem hx) _).1 hx.2

theorem half_le_edgeLevel {x : M} (hx : x ∈ K.region) (hR : 1 / 4 ≤ K.radius x) :
    1 / 2 ≤ K.edgeLevel x :=
  K.isBandProfile.half_le_profileHeight ⟨hR, (K.radius_mem hx).2⟩

theorem outerShare_eq {σ : ℝ} {x : M} (hx : x ∈ K.region) (hR : 1 / 4 ≤ K.radius x)
    (h : 1 / 4 ≤ σ * K.level x) :
    K.outerShare σ x = (σ * K.level x - 1 / 4) / (K.edgeLevel x - 1 / 4) :=
  max_eq_right (div_nonneg (by linarith) (by linarith [K.half_le_edgeLevel hx hR]))

theorem outerShare_eq_zero {σ : ℝ} {x : M} (hx : x ∈ K.region) (hR : 1 / 4 ≤ K.radius x)
    (h : σ * K.level x ≤ 1 / 4) : K.outerShare σ x = 0 :=
  max_eq_left (div_nonpos_of_nonpos_of_nonneg (by linarith)
    (by linarith [K.half_le_edgeLevel hx hR]))

theorem outerShare_mem {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {x : M} (hx : x ∈ K.region)
    (hR : 1 / 4 ≤ K.radius x) : K.outerShare σ x ∈ Icc (0 : ℝ) 1 := by
  refine ⟨le_max_left _ _, max_le zero_le_one ((div_le_one ?_).2 ?_)⟩
  · linarith [K.half_le_edgeLevel hx hR]
  · have h := abs_le.1 (K.abs_level_le hx)
    rcases hσ with rfl | rfl <;> linarith [h.1, h.2]

theorem continuousOn_edgeLevel : ContinuousOn K.edgeLevel K.region :=
  K.isBandProfile.continuousOn_profileHeight.comp
    (K.isCutModel.continuousOn_piece.mono fun _ hx => hx.1) fun _ hx => K.radius_mem hx

theorem continuousOn_level : ContinuousOn K.level K.region :=
  K.isCutModel.continuousOn_height.mono fun _ hx => K.region_subset_domain hx

theorem continuousOn_outerShare (σ : ℝ) :
    ContinuousOn (K.outerShare σ) (K.region ∩ {x | 1 / 4 ≤ K.radius x}) :=
  continuousOn_const.sup (((continuousOn_const.mul K.continuousOn_level).sub continuousOn_const
    |>.mono inter_subset_left).div ((K.continuousOn_edgeLevel.sub continuousOn_const).mono
      inter_subset_left) fun x hx => by
        linarith [K.half_le_edgeLevel hx.1 hx.2])

theorem exit_of_level {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {x : M} (hx : x ∈ K.region)
    (h : 1 / 4 ≤ σ * K.level x) : ∃ t y, IsExit D S σ x t y :=
  K.exists_exit hσ hx.1 (Or.inr h)

/-- Beyond the middle the target height lies between the height and that of the exit. -/
theorem targetHeight_eq {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {x : M} (hx : x ∈ K.region)
    (hR : 1 / 4 ≤ K.radius x) (h : 1 / 4 ≤ σ * K.level x) :
    K.targetHeight x =
      D.height x + (D.height (exitTime D S σ x).2 - D.height x) * K.outerShare σ x := by
  rcases hσ with rfl | rfl
  · rw [targetHeight, K.outerShare_eq_zero hx hR (σ := -1) (by linarith), mul_zero, add_zero]
  · rw [targetHeight, K.outerShare_eq_zero hx hR (σ := 1) (by linarith), mul_zero, add_zero]

theorem targetHeight_eq_height {x : M} (hx : x ∈ K.region) (hR : 1 / 4 ≤ K.radius x)
    (h : |K.level x| ≤ 1 / 4) : K.targetHeight x = D.height x := by
  have h' := abs_le.1 h
  rw [targetHeight, K.outerShare_eq_zero hx hR (σ := -1) (by linarith [h'.1]),
    K.outerShare_eq_zero hx hR (σ := 1) (by linarith [h'.2])]
  ring

/-- **The cut map away from the ends.** -/
theorem exists_outerMap {G : M → M} (hG : IsCutStretch S G) :
    ∃ Ψ : M → M, ContinuousOn Ψ (K.region ∩ {x | 1 / 2 ≤ K.radius x}) ∧
      ∀ x ∈ K.region ∩ {x | 1 / 2 ≤ K.radius x}, ∃ p, K.IsOuterPoint x p ∧
        Ψ x = S.extendAcross G (K.outerSide x) p := by
  classical
  set A := K.region ∩ {x | 1 / 2 ≤ K.radius x}
  set X : ℝ → Set M := fun σ => A ∩ {x | 1 / 4 ≤ σ * K.level x} with hXdef
  have hAr : ∀ x ∈ A, x ∈ K.region ∧ 1 / 4 ≤ K.radius x := fun x hx =>
    ⟨hx.1, by linarith [show 1 / 2 ≤ K.radius x from hx.2]⟩
  have hmap : ∀ σ, σ = 1 ∨ σ = -1 → ∃ Φ : M → M, ContinuousOn Φ (X σ) ∧ ∀ x ∈ X σ,
      ∃ r ∈ uIcc 0 (exitTime D S σ x).1, ∃ p, CurveReaches D.field x r p ∧
        D.height p = K.targetHeight x ∧ Φ x = S.extendAcross G (-σ) p := by
    intro σ hσ
    obtain ⟨Φ, hΦc, hΦ⟩ := exists_exitMap K.adapted hσ
      (fun x hx => K.exit_of_level hσ (hAr x hx.1).1 hx.2) (X := X σ) hG
    refine ⟨fun x => Φ (x, K.outerShare σ x), hΦc.comp (continuousOn_id.prodMk
      ((K.continuousOn_outerShare σ).mono fun x hx => hAr x hx.1))
      fun x hx => ⟨hx, K.outerShare_mem hσ (hAr x hx.1).1 (hAr x hx.1).2⟩, fun x hx => ?_⟩
    obtain ⟨r, hr, p, hp, hh, he⟩ :=
      hΦ x hx _ (K.outerShare_mem hσ (hAr x hx.1).1 (hAr x hx.1).2)
    exact ⟨r, hr, p, hp, hh.trans (K.targetHeight_eq hσ (hAr x hx.1).1 (hAr x hx.1).2 hx.2).symm,
      he⟩
  obtain ⟨Φp, hpc, hp⟩ := hmap 1 (Or.inl rfl)
  obtain ⟨Φm, hmc, hm⟩ := hmap (-1) (Or.inr rfl)
  let Ψ : M → M := fun x =>
    if 1 / 4 < K.level x then Φp x else if K.level x < -(1 / 4) then Φm x else G x
  have hspec : ∀ x ∈ A, ∃ p, K.IsOuterPoint x p ∧ Ψ x = S.extendAcross G (K.outerSide x) p := by
    intro x hx
    by_cases h1 : 1 / 4 < K.level x
    · obtain ⟨r, hr, p, hp', hh, he⟩ := hp x ⟨hx, by show 1 / 4 ≤ 1 * K.level x; linarith⟩
      refine ⟨p, Or.inr ⟨1, Or.inl rfl, by linarith, r, hr, hp', hh⟩, ?_⟩
      rw [K.outerSide_eq (Or.inl rfl) (by linarith)]
      exact (if_pos h1).trans he
    by_cases h2 : K.level x < -(1 / 4)
    · obtain ⟨r, hr, p, hp', hh, he⟩ := hm x ⟨hx, by show 1 / 4 ≤ -1 * K.level x; linarith⟩
      refine ⟨p, Or.inr ⟨-1, Or.inr rfl, by linarith, r, hr, hp', hh⟩, ?_⟩
      rw [K.outerSide_eq (Or.inr rfl) (by linarith)]
      exact ((if_neg h1).trans (if_pos h2)).trans he
    · refine ⟨x, Or.inl ⟨abs_le.2 ⟨not_lt.1 h2, not_lt.1 h1⟩, rfl⟩, ?_⟩
      rw [S.extendAcross_of_notMem hx.1.1.2]
      exact (if_neg h1).trans (if_neg h2)
  have hagree : ∀ {σ : ℝ}, σ = 1 ∨ σ = -1 → ∀ {Φ : M → M}, (∀ x ∈ X σ,
      ∃ r ∈ uIcc 0 (exitTime D S σ x).1, ∃ p, CurveReaches D.field x r p ∧
        D.height p = K.targetHeight x ∧ Φ x = S.extendAcross G (-σ) p) →
      ∀ x ∈ X σ, σ * K.level x = 1 / 4 → Φ x = G x := by
    intro σ hσ Φ hΦ x hx he
    obtain ⟨r, hr, p, hp', hh, hΦx⟩ := hΦ x hx
    rw [K.targetHeight_eq_height (hAr x hx.1).1 (hAr x hx.1).2
      (by rcases hσ with rfl | rfl <;> rw [abs_le] <;> constructor <;> linarith)] at hh
    obtain ⟨t, y, hE⟩ := K.exit_of_level hσ (hAr x hx.1).1 hx.2
    have hne := hE.field_ne_zero hσ
    obtain ⟨c, hc, hc0, -⟩ := hE.reaches
    have hxx : CurveReaches D.field x 0 x :=
      ⟨c, hc.mono (uIcc_subset_uIcc_left left_mem_uIcc), hc0, hc0⟩
    obtain ⟨-, rfl⟩ := eq_of_reaches_height hne hp' hxx hh
    rw [hΦx, S.extendAcross_of_notMem hx.1.1.1.2]
  refine ⟨Ψ, ?_, hspec⟩
  have hG' : ContinuousOn G A := hG.continuousOn.mono fun x hx => hx.1.1.2
  have hlev : ContinuousOn K.level A := K.continuousOn_level.mono inter_subset_left
  have hAc : IsClosed A := by
    rw [show A = K.region ∩ K.radius ⁻¹' Ici (1 / 2) from rfl]
    exact (K.isCutModel.continuousOn_piece.mono fun x hx => hx.1).preimage_isClosed_of_isClosed
      K.isCompact_region.isClosed isClosed_Ici
  have hclosed : ∀ {s : Set ℝ}, IsClosed s → IsClosed (A ∩ K.level ⁻¹' s) := fun hs =>
    hlev.preimage_isClosed_of_isClosed hAc hs
  have hcover : A = (A ∩ K.level ⁻¹' Icc (-(1 / 4)) (1 / 4)) ∪
      ((A ∩ K.level ⁻¹' Ici (1 / 4)) ∪ (A ∩ K.level ⁻¹' Iic (-(1 / 4)))) := by
    ext x
    constructor
    · intro hx
      by_cases h1 : 1 / 4 ≤ K.level x
      · exact Or.inr (Or.inl ⟨hx, h1⟩)
      by_cases h2 : K.level x ≤ -(1 / 4)
      · exact Or.inr (Or.inr ⟨hx, h2⟩)
      · exact Or.inl ⟨hx, by constructor <;> linarith⟩
    · rintro (h | h | h) <;> exact h.1
  rw [hcover]
  refine ContinuousOn.union_of_isClosed ((hG'.mono inter_subset_left).congr fun x hx => ?_)
    (ContinuousOn.union_of_isClosed ((hpc.mono fun x hx => ⟨hx.1, ?_⟩).congr fun x hx => ?_)
      ((hmc.mono fun x hx => ⟨hx.1, ?_⟩).congr fun x hx => ?_) (hclosed isClosed_Ici)
      (hclosed isClosed_Iic)) (hclosed isClosed_Icc)
    ((hclosed isClosed_Ici).union (hclosed isClosed_Iic))
  · exact (if_neg (by linarith [hx.2.2])).trans (if_neg (by linarith [hx.2.1]))
  · show 1 / 4 ≤ 1 * K.level x
    linarith [show 1 / 4 ≤ K.level x from hx.2]
  · have h' : 1 / 4 ≤ K.level x := hx.2
    rcases h'.eq_or_lt with he | hlt
    · rw [hagree (Or.inl rfl) hp x ⟨hx.1, show 1 / 4 ≤ 1 * K.level x by linarith⟩ (by linarith)]
      exact (if_neg (by linarith)).trans (if_neg (by linarith))
    · exact if_pos hlt
  · show 1 / 4 ≤ -1 * K.level x
    linarith [show K.level x ≤ -(1 / 4) from hx.2]
  · have h' : K.level x ≤ -(1 / 4) := hx.2
    rcases h'.eq_or_lt with he | hlt
    · rw [hagree (Or.inr rfl) hm x ⟨hx.1, show 1 / 4 ≤ -1 * K.level x by linarith⟩ (by linarith)]
      exact (if_neg (by linarith)).trans (if_neg (by linarith))
    · exact (if_neg (by linarith)).trans (if_pos hlt)

end CutData

end FarFloer.Sutured

end
