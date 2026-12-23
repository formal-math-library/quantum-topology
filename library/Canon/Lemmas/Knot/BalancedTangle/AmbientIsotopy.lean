/-
Balanced tangles that are isotopic through tangles are ambient isotopic, and conversely if the
ambient isotopy keeps the order of the ends.
-/
import Canon.Lemmas.FurtherTheory.TangleClosure.SlideUnique
import Canon.Lemmas.Knot.BalancedTangle.CylinderIsotopy
import Canon.Lemmas.FurtherTheorems.BraidDetection.Deformation

/-!
# Isotopy through tangles is ambient isotopy

If two balanced tangles are isotopic through balanced tangles, then a smooth isotopy of the cylinder
`D × I` carries one onto the other. The converse holds for an isotopy of the cylinder that keeps the
order of the ends.

## Main results

* `Knot.BalancedTangle.isotopic_of_isotopy`
* `Knot.BalancedTangle.exists_isotopy_of_isotopic`
-/

open Set Filter Topology Metric Function
open scoped ContDiff

noncomputable section

namespace Knot.BalancedTangle

open FurtherTheory.TangleClosure FloerLinks.GrigsbyNi IsotopyExtension
open FurtherTheorems.BraidDetection

variable {n c : ℕ}

/-! ### From an isotopy of the cylinder to a family of tangles -/

/-- An isotopy of the cylinder moves the arcs of a tangle in a motion. -/
theorem isArcMotion_of_isotopy (T : BalancedTangle n c) {H : (ℂ × ℝ) × ℝ → ℂ × ℝ}
    (hH : ContDiffOn ℝ ∞ H (cylinder ×ˢ Icc (0 : ℝ) 1))
    (hdiff : ∀ u ∈ Icc (0 : ℝ) 1, IsCylinderDiffeomorphism fun x => H (x, u))
    (hid : ∀ x ∈ cylinder, H (x, 0) = x) :
    IsArcMotion fun u i t => H (T.arc i t, Real.smoothTransition u) := by
  have hσ : ∀ u, Real.smoothTransition u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  have hmem : ∀ i, MapsTo (T.arc i) (Icc 0 1) cylinder := fun i t ht =>
    carrier_subset_cylinder T (Or.inl (mem_iUnion_of_mem i (mem_image_of_mem _ ht)))
  have hd : ∀ u i, ∀ t ∈ Icc (0 : ℝ) 1, ∃ D : (ℂ × ℝ) ≃L[ℝ] ℂ × ℝ,
      HasFDerivWithinAt (fun x => H (x, Real.smoothTransition u)) (D : ℂ × ℝ →L[ℝ] ℂ × ℝ)
        cylinder (T.arc i t) ∧
      derivWithin (fun t => H (T.arc i t, Real.smoothTransition u)) (Icc 0 1) t =
        D (deriv (T.arc i) t) := fun u i t ht => by
    obtain ⟨D, hD⟩ := (hdiff _ (hσ u)).exists_hasFDerivWithinAt (hmem i ht)
    exact ⟨D, hD, (hD.comp_hasDerivWithinAt t ((T.arc_contDiff i).differentiable (by simp)
      t).hasDerivAt.hasDerivWithinAt (hmem i)).derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)⟩
  have hend : ∀ u, ∀ x ∈ endDiscs, H (x, Real.smoothTransition u) ∈ endDiscs := fun u x hx =>
    (mem_endDiscs_of_isotopy hH.continuousOn hdiff hid hx (hσ u)).1
  have htrans : ∀ u i, ∀ t ∈ Icc (0 : ℝ) 1, T.arc i t ∈ endDiscs → (deriv (T.arc i) t).2 ≠ 0 →
      (derivWithin (fun t => H (T.arc i t, Real.smoothTransition u)) (Icc 0 1) t).2 ≠ 0 := by
    intro u i t ht hx hne
    obtain ⟨D, hD, he⟩ := hd u i t ht
    rw [he]
    exact (hdiff _ (hσ u)).snd_ne_zero hx (hend u _ hx).2 hD hne
  refine ⟨fun i => ?_, fun u i t ht => ?_, fun u i i' t ht t' ht' he => ?_, fun u i t ht => ?_,
    fun u i => hend u _ (T.arc_zero_mem i), fun u i => hend u _ (T.arc_one_mem i),
    fun u i => htrans u i 0 (left_mem_Icc.2 zero_le_one) (T.arc_zero_mem i)
      (T.arc_zero_transverse i),
    fun u i => htrans u i 1 (right_mem_Icc.2 zero_le_one) (T.arc_one_mem i)
      (T.arc_one_transverse i)⟩
  · exact hH.comp (f := fun p : ℝ × ℝ => (T.arc i p.2, Real.smoothTransition p.1))
      (((T.arc_contDiff i).comp contDiff_snd).prodMk
        (Real.smoothTransition.contDiff.comp contDiff_fst)).contDiffOn
      fun p hp => ⟨hmem i hp.2, hσ _⟩
  · obtain ⟨D, -, he⟩ := hd u i t ht
    show derivWithin (fun t => H (T.arc i t, Real.smoothTransition u)) (Icc 0 1) t ≠ 0
    rw [he]
    exact (map_ne_zero_iff D D.injective).2 (T.arc_deriv_ne_zero i t ht)
  · obtain ⟨g, -, hl, -⟩ := (hdiff _ (hσ u)).exists_inverse
    exact T.arc_injective i i' t ht t' ht' (hl.injOn (hmem i ht) (hmem i' ht') he)
  · exact (hdiff _ (hσ u)).mem_openCylinder (T.arc_mem_openCylinder i t ht)

/-- Tangles that an isotopy of the cylinder carries to one another are isotopic. -/
theorem isotopic_of_isotopy {T T' : BalancedTangle n c} {H : (ℂ × ℝ) × ℝ → ℂ × ℝ}
    (hH : ContDiffOn ℝ ∞ H (cylinder ×ˢ Icc (0 : ℝ) 1))
    (hdiff : ∀ u ∈ Icc (0 : ℝ) 1, IsCylinderDiffeomorphism fun x => H (x, u))
    (hid : ∀ x ∈ cylinder, H (x, 0) = x) (hord : ∀ F : ℝ → BalancedTangle n c,
      (∀ u i, EqOn ((F u).arc i) (fun t => H (T.arc i t, Real.smoothTransition u)) (Icc 0 1)) →
        KeepsEndOrder F)
    (hend : (fun x => H (x, 1)) '' T.carrier = T'.carrier) :
    T.Isotopic T' := by
  set σ := Real.smoothTransition with hσ
  have hσI : ∀ u, σ u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  have hm := isArcMotion_of_isotopy T hH hdiff hid
  choose g hg hgm using exists_extended_motion hm
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have harcm : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, T.arc i t ∈ cylinder := fun i t ht =>
    carrier_subset_cylinder T (Or.inl (mem_iUnion_of_mem i (mem_image_of_mem _ ht)))
  have hcyl : ∀ j t, T.circle j t ∈ cylinder := fun j t =>
    carrier_subset_cylinder T (Or.inr (mem_iUnion_of_mem j (mem_range_self t)))
  have hinj : ∀ u, InjOn (fun x => H (x, σ u)) cylinder := fun u =>
    let ⟨_, _, hl, _⟩ := (hdiff _ (hσI u)).exists_inverse
    hl.injOn
  have hcirc : ∀ j, ContDiff ℝ ∞ fun p : ℝ × ℝ => H (T.circle j p.2, σ p.1) := fun j =>
    contDiffOn_univ.1 (hH.comp (f := fun p : ℝ × ℝ => (T.circle j p.2, σ p.1))
      (((T.circle_contDiff j).comp contDiff_snd).prodMk
        (Real.smoothTransition.contDiff.comp contDiff_fst)).contDiffOn
      fun p _ => ⟨hcyl j p.2, hσI _⟩)
  have hder : ∀ u i, ∀ t ∈ Icc (0 : ℝ) 1, deriv (fun t => g i (u, t)) t =
      derivWithin (fun t => H (T.arc i t, σ u)) (Icc 0 1) t := fun u i t ht => by
    rw [← derivWithin_congr (hgm i u) (hgm i u ht)]
    exact (((hg i).comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
      t).derivWithin (uniqueDiffOn_Icc zero_lt_one t ht) |>.symm
  let F : ℝ → BalancedTangle n c := fun u =>
    { arc := fun i t => g i (u, t)
      circle := fun j t => H (T.circle j t, σ u)
      arc_contDiff := fun i => (hg i).comp (contDiff_const.prodMk contDiff_id)
      circle_contDiff := fun j => (hcirc j).comp (contDiff_const.prodMk contDiff_id)
      circle_periodic := fun j t => by simp only [T.circle_periodic j t]
      arc_deriv_ne_zero := fun i t ht => by
        rw [hder u i t ht]
        exact hm.derivWithin_ne_zero u i t ht
      circle_deriv_ne_zero := fun j t => by
        obtain ⟨D, hD⟩ := (hdiff _ (hσI u)).exists_hasFDerivWithinAt (hcyl j t)
        have hd := (hD.comp_hasDerivWithinAt t (s := univ) ((T.circle_contDiff j).differentiable
          (by simp) t).hasDerivAt.hasDerivWithinAt fun s _ => hcyl j s).hasDerivAt univ_mem
        exact hd.deriv ▸ (map_ne_zero_iff D D.injective).2 (T.circle_deriv_ne_zero j t)
      arc_injective := fun i i' t ht t' ht' he =>
        hm.injective u i i' t ht t' ht' ((hgm i u ht).symm.trans (he.trans (hgm i' u ht')))
      circle_injective := fun j j' t ht t' ht' he =>
        T.circle_injective j j' t ht t' ht' (hinj u (hcyl j t) (hcyl j' t') he)
      arc_ne_circle := fun i j t ht t' he => T.arc_ne_circle i j t ht t'
        (hinj u (harcm i t ht) (hcyl j t') ((hgm i u ht).symm.trans he))
      arc_mem_openCylinder := fun i t ht => by
        rw [show g i (u, t) = _ from hgm i u (Ioo_subset_Icc_self ht)]
        exact hm.mem_openCylinder u i t ht
      circle_mem_openCylinder := fun j t =>
        (hdiff _ (hσI u)).mem_openCylinder (T.circle_mem_openCylinder j t)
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
        show (g p.1 (u, _)).2 = 0 ↔ (endPoint T p).2 = 0
        rw [show g p.1 (u, _) = _ from hgm p.1 u hb]
        exact Eq.congr_left (mem_endDiscs_of_isotopy hH.continuousOn hdiff hid (endPoint_mem T p)
          (hσI u)).2)).trans T.balanced }
  have hcar : ∀ u, (F u).carrier = (fun x => H (x, σ u)) '' T.carrier := fun u => by
    have harc : ∀ i, (F u).arc i '' Icc (0 : ℝ) 1 =
        (fun x => H (x, σ u)) '' (T.arc i '' Icc 0 1) := fun i => by
      rw [image_image]
      exact image_congr (hgm i u)
    simp only [carrier, image_union, image_iUnion, harc, ← range_comp]
    rfl
  refine Relation.EqvGen.rel _ _ ⟨F, hg, hcirc, ?_, ?_, hord F fun u i => hgm i u⟩
  · rw [hcar, hσ, Real.smoothTransition.zero]
    exact (image_congr fun x hx => hid x (carrier_subset_cylinder T hx)).trans (image_id _)
  · rw [hcar, hσ, Real.smoothTransition.one, hend]

/-! ### From a family of tangles to an isotopy of the cylinder -/

/-- Diffeomorphisms of the cylinder compose. -/
theorem IsCylinderDiffeomorphism.comp {h k : ℂ × ℝ → ℂ × ℝ} (hk : IsCylinderDiffeomorphism k)
    (hh : IsCylinderDiffeomorphism h) : IsCylinderDiffeomorphism fun x => k (h x) := by
  obtain ⟨hks, hkm, k', hks', hkm', hkl, hkr⟩ := hk
  obtain ⟨hhs, hhm, h', hhs', hhm', hhl, hhr⟩ := hh
  exact ⟨hks.comp hhs hhm, hkm.comp hhm, fun x => h' (k' x), hhs'.comp hks' hkm', hhm'.comp hkm',
    fun x hx => (congrArg h' (hkl (hhm hx))).trans (hhl hx),
    fun x hx => (congrArg k (hhr (hkm' hx))).trans (hkr hx)⟩

/-- A diffeomorphism of the space that keeps the cylinder is a diffeomorphism of the cylinder. -/
theorem isCylinderDiffeomorphism_of_inverse {h g : ℂ × ℝ → ℂ × ℝ} (hh : ContDiff ℝ ∞ h)
    (hg : ContDiff ℝ ∞ g) (hl : LeftInverse g h) (hr : RightInverse g h)
    (hm : ∀ x, h x ∈ cylinder ↔ x ∈ cylinder) : IsCylinderDiffeomorphism h :=
  ⟨hh.contDiffOn, fun x hx => (hm x).2 hx, g, hg.contDiffOn,
    fun x hx => (hm _).1 ((hr x).symm ▸ hx), fun x _ => hl x, fun x _ => hr x⟩

/-- A smooth isotopy of the cylinder carries `T` onto `T'`. -/
def IsAmbientIsotopic (T T' : BalancedTangle n c) : Prop :=
  ∃ H : (ℂ × ℝ) × ℝ → ℂ × ℝ,
    ContDiffOn ℝ ∞ H (cylinder ×ˢ Icc (0 : ℝ) 1) ∧
    (∀ u ∈ Icc (0 : ℝ) 1, IsCylinderDiffeomorphism fun x => H (x, u)) ∧
    (∀ x ∈ cylinder, H (x, 0) = x) ∧ (fun x => H (x, 1)) '' T.carrier = T'.carrier

/-- Ambient isotopies run backwards. -/
theorem IsAmbientIsotopic.symm {T T' : BalancedTangle n c} (h : IsAmbientIsotopic T T') :
    IsAmbientIsotopic T' T := by
  obtain ⟨H, hH, hdiff, hid, hend⟩ := h
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  obtain ⟨g, hg, hl, hr⟩ := (hdiff 1 h1).exists_inverse
  have hI : ∀ u ∈ Icc (0 : ℝ) 1, 1 - u ∈ Icc (0 : ℝ) 1 := fun u hu =>
    ⟨by linarith [hu.2], by linarith [hu.1]⟩
  refine ⟨fun q => H (g q.1, 1 - q.2), ?_, fun u hu => (hdiff _ (hI u hu)).comp hg, fun x hx => ?_,
    ?_⟩
  · exact hH.comp ((hg.1.comp contDiffOn_fst fun q hq => hq.1).prodMk
      (contDiffOn_const.sub contDiffOn_snd)) fun q hq => ⟨hg.2.1 hq.1, hI _ hq.2⟩
  · simp only [sub_zero]
    exact hr hx
  · rw [← hend, image_image]
    refine (image_congr fun x hx => ?_).trans (image_id _)
    have hx := carrier_subset_cylinder T hx
    simp only [sub_self]
    exact (congrArg (fun y => H (y, 0)) (hl hx)).trans (hid x hx)

/-- Ambient isotopies run one after the other. -/
theorem IsAmbientIsotopic.trans {T T' T'' : BalancedTangle n c} (h : IsAmbientIsotopic T T')
    (h' : IsAmbientIsotopic T' T'') : IsAmbientIsotopic T T'' := by
  obtain ⟨H, hH, hdiff, hid, hend⟩ := h
  obtain ⟨K, hK, hdiff', hid', hend'⟩ := h'
  refine ⟨fun q => K (H q, q.2), hK.comp (hH.prodMk contDiffOn_snd) fun q hq =>
    ⟨(hdiff _ hq.2).2.1 hq.1, hq.2⟩, fun u hu => (hdiff' u hu).comp (hdiff u hu), fun x hx => ?_,
    ?_⟩
  · show K (H (x, 0), 0) = x
    rw [hid x hx, hid' x hx]
  · rw [← hend', ← hend, image_image]

/-- **A smooth family of tangles extends to an isotopy of the cylinder.** -/
theorem IsDeformation.isAmbientIsotopic {T T' : BalancedTangle n c} (h : T.IsDeformation T') :
    IsAmbientIsotopic T T' := by
  obtain ⟨F, harc, hcirc, h0, h1⟩ := h
  set σ := Real.smoothTransition
  have hcurve : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => curve (F p.1) i p.2 := fun i => by
    rcases i with i | j
    exacts [harc i, hcirc j]
  -- the ends keep their heights
  have hec : ∀ p, ContDiff ℝ ∞ fun u => endPoint (F u) p := fun p =>
    (harc p.1).comp (contDiff_id.prodMk contDiff_const)
  have hheight : ∀ u p, (endPoint (F u) p).2 = (endPoint (F 0) p).2 := fun u p =>
    isPreconnected_univ.constant_of_mapsTo (T := {0, 1}) (toFinite _).isDiscrete
      (continuous_snd.comp (hec p).continuous).continuousOn
      (fun u _ => (endPoint_mem (F u) p).2) (mem_univ u) (mem_univ 0)
  -- the motions of the ends
  have hplane : ∀ k : ℝ, ∃ g χ : ℝ → ℂ → ℂ, ContDiff ℝ ∞ (fun p : ℝ × ℂ => g p.1 p.2) ∧
      ContDiff ℝ ∞ (fun p : ℝ × ℂ => χ p.1 p.2) ∧ (∀ u z, χ u (g u z) = z) ∧
      (∀ u z, g u (χ u z) = z) ∧ (∀ z, g 0 z = z) ∧
      (∀ u z, 1 ≤ ‖z‖ → g u z = z ∧ χ u z = z) ∧
      (∀ u z, ‖z‖ < 1 → ‖g u z‖ < 1 ∧ ‖χ u z‖ < 1) ∧
      ∀ u (p : {p // (endPoint (F 0) p).2 = k}), g u (endPoint (F 0) p).1 =
        (endPoint (F (σ u)) p).1 := fun k =>
    exists_plane_isotopy (fun (p : {p // (endPoint (F 0) p).2 = k}) u => (endPoint (F u) p).1)
      (fun p => contDiff_fst.comp (hec p))
      (fun p u _ => mem_ball_zero_iff.1 (endPoint_mem (F u) p).1)
      fun p q u _ he => Subtype.ext (endPoint_injective (F u) (Prod.ext he
        (((hheight u p).trans p.2).trans ((hheight u q).trans q.2).symm)))
  obtain ⟨g₀, χ₀, hg₀, hχ₀, hχg₀, hgχ₀, hg₀0, hfix₀, hball₀, htrack₀⟩ := hplane 0
  obtain ⟨g₁, χ₁, hg₁, hχ₁, hχg₁, hgχ₁, hg₁0, hfix₁, hball₁, htrack₁⟩ := hplane 1
  have hχ₀0 : ∀ z, χ₀ 0 z = z := fun z => by conv_lhs => rw [← hg₀0 z, hχg₀]
  have hχ₁0 : ∀ z, χ₁ 0 z = z := fun z => by conv_lhs => rw [← hg₁0 z, hχg₁]
  set K : ℝ → ℂ × ℝ → ℂ × ℝ := levelMap g₀ g₁
  set L : ℝ → ℂ × ℝ → ℂ × ℝ := levelInv χ₀ χ₁
  have hKs : ContDiff ℝ ∞ fun p : ℝ × ℂ × ℝ => K p.1 p.2 := (contDiff_levelMap hg₀ hg₁).1
  have hLs : ContDiff ℝ ∞ fun p : ℝ × ℂ × ℝ => L p.1 p.2 := (contDiff_levelMap hχ₀ hχ₁).2
  have hKu : ∀ u, ContDiff ℝ ∞ (K u) := fun u => hKs.comp (contDiff_const.prodMk contDiff_id)
  have hLu : ∀ u, ContDiff ℝ ∞ (L u) := fun u => hLs.comp (contDiff_const.prodMk contDiff_id)
  have hKL : ∀ u, LeftInverse (K u) (L u) := fun u x => by
    simp [K, L, levelMap, levelInv, hgχ₀, hgχ₁]
  have hLK : ∀ u, LeftInverse (L u) (K u) := fun u x => by
    simp [K, L, levelMap, levelInv, hχg₀, hχg₁]
  have hKmem : ∀ u x, K u x ∈ cylinder ↔ x ∈ cylinder := fun u x => (levelMap_mem
    (fun u z => ⟨fun h => (hfix₀ u z h).1, fun h => (hball₀ u z h).1⟩)
    (fun u z => ⟨fun h => (hfix₁ u z h).1, fun h => (hball₁ u z h).1⟩) u x).1.1
  have hrest : ∀ s p, L s (endPoint (F (σ s)) p) = endPoint (F 0) p := fun s p => by
    rcases (endPoint_mem (F 0) p).2 with hp | hp
    · refine Prod.ext ?_ (hheight _ p)
      simp only [L, levelInv, (hheight _ p).trans hp, Real.smoothTransition.zero, mul_zero,
        sub_zero, mul_one, hχ₁0, ← htrack₀ s ⟨p, hp⟩, hχg₀]
    · refine Prod.ext ?_ (hheight _ p)
      simp only [L, levelInv, (hheight _ p).trans hp, Real.smoothTransition.one, mul_zero,
        sub_self, mul_one, hχ₀0, ← htrack₁ s ⟨p, hp⟩, hχg₁]
  have hLball : ∀ s x, ‖(L s x).1‖ < 1 ↔ ‖x.1‖ < 1 := fun s x => by
    rcases lt_or_ge ‖x.1‖ 1 with h | h
    · exact iff_of_true (hball₁ _ _ (hball₀ _ _ h).2).2 h
    · simp only [L, levelInv]
      rw [(hfix₀ _ _ h).2, (hfix₁ _ _ h).2]
  obtain ⟨H, hH, hH1⟩ := exists_isotopy_of_levelled (fun s => F (σ s)) (Λ := L) (Λ' := K)
    (fun i => (hcurve i).comp ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk
      contDiff_snd)) hLs hKu hKL (fun s x => rfl) hLball
    (fun i t ht s s' => by
      obtain ⟨b, rfl⟩ : ∃ b : Bool, t = bif b then 1 else 0 := by
        rcases ht with rfl | rfl
        exacts [⟨false, rfl⟩, ⟨true, rfl⟩]
      exact (hrest s (i, b)).trans (hrest s' (i, b)).symm)
  have hL0 : ∀ x, L 0 x = x := fun x => by simp [L, levelInv, hχ₀0, hχ₁0]
  have hK0 : ∀ x, K 0 x = x := fun x => by simp [K, levelMap, hg₀0, hg₁0]
  have hHd : ∀ u, IsCylinderDiffeomorphism (H u) := fun u => by
    obtain ⟨⟨G, hG, hl, hr⟩, -, hB, hC⟩ := hH.2.2 u
    exact isCylinderDiffeomorphism_of_inverse (contDiff_stage hH u) hG hl hr fun x =>
      ⟨fun hx => by_contra fun hc => hC hc hx, fun hx => hB hx⟩
  refine ⟨fun q => K q.2 (H q.2 q.1), (hKs.comp (contDiff_snd.prodMk
    (hH.1.comp (contDiff_snd.prodMk contDiff_fst)))).contDiffOn, fun u _ =>
      (isCylinderDiffeomorphism_of_inverse (hKu u) (hLu u) (hLK u) (hKL u) (hKmem u)).comp (hHd u),
    fun x _ => ?_, ?_⟩
  · show K 0 (H 0 x) = x
    rw [hH.2.1, hK0]
  · rw [← h0, ← h1.1, carrier_eq_iUnion_curve, carrier_eq_iUnion_curve, image_iUnion]
    refine iUnion_congr fun i => ?_
    rw [image_image]
    refine image_congr fun t ht => ?_
    have h := hH1 i t ht
    simp only [hL0, σ, Real.smoothTransition.zero, Real.smoothTransition.one] at h
    show K 1 (H 1 (curve (F 0) i t)) = curve (F 1) i t
    rw [h, hKL]

/-- **Isotopy through tangles is ambient isotopy**: if two balanced tangles are isotopic, then
a smooth isotopy of `D × I`, which begins at the identity, carries one onto the other. -/
theorem exists_isotopy_of_isotopic {T T' : BalancedTangle n c} (h : T.Isotopic T') :
    ∃ H : (ℂ × ℝ) × ℝ → ℂ × ℝ,
      ContDiffOn ℝ ∞ H (cylinder ×ˢ Icc (0 : ℝ) 1) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, IsCylinderDiffeomorphism fun x => H (x, u)) ∧
      (∀ x ∈ cylinder, H (x, 0) = x) ∧ (fun x => H (x, 1)) '' T.carrier = T'.carrier := by
  show IsAmbientIsotopic T T'
  induction h with
  | rel _ _ h => exact h.isAmbientIsotopic
  | refl T => exact ⟨Prod.fst, contDiffOn_fst, fun u _ => isCylinderDiffeomorphism_of_inverse
      contDiff_id contDiff_id (fun _ => rfl) (fun _ => rfl) fun _ => Iff.rfl, fun _ _ => rfl,
      image_id _⟩
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

end Knot.BalancedTangle
