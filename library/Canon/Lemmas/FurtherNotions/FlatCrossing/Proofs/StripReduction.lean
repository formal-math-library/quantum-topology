/-
Rows of many flat strips are reduced.
-/
import Canon.Bridge.Proofs.Export.Skein.ThreadingKilled
import Canon.Bridge.Proofs.Skein.Union
import Canon.Lemmas.FurtherNotions.FlatCrossing.Flat
import Canon.Lemmas.FurtherNotions.FlatCrossing.Proofs.NarrowRing
import Canon.Lemmas.FurtherNotions.FlatCrossing.Proofs.StripChart

/-!
# Rows of many strips

Let `A ^ 4` have the order `p`, and let a submodule of a skein module contain the threadings of
`S_{p-1}`.  Threaded along a loop round `p - 1` flat strips, this polynomial multiplies the class of
the link by a number different from zero, up to links with two vertical strands less at some level.
These are isotopic to flat links with two strips less.  So the flat links with at most `p - 2`
strips in each tube suffice.

## Main results

* `FurtherNotions.FlatCrossing.mk_mem_sup_span_isFlat`: two strips less in one tube.
* `FurtherNotions.FlatCrossing.mk_mem_sup_span_isFlat_of_le`: at most `p - 2` strips in all the tubes.
-/

noncomputable section

open Set Function Module Skein Filter
open Canon.Skein (modelBox)
open Canon.Skein.BoxAlgebra (IsPlanarOver coreSet flatPt offBox)
open Canon.Skein.Encircling (rowLines)
open Canon.Skein.LineKink (Space framed)
open scoped Manifold ContDiff Topology

namespace FurtherNotions.FlatCrossing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {ι : Type*} {e : ι → ℂ × ℝ → M}

/-- Where the cores are vertical near a level of the tubes, they cross it transversally, in as many
points as there are lines. -/
theorem isTransverse_of_cores {D : Set ℂ} (hD : IsOpen D) {B c : ℝ} (hc : c ∈ Ioo (-B) B)
    (he : IsTubes I (D ×ˢ Ioo (-B) B) e) {n : ℕ} {b : Fin n → ℝ × ℝ → M} (hb : IsBandFamily I b)
    {P : ι → Set ℂ} (hP : ∀ j, (P j).Finite) (hPD : ∀ j, P j ⊆ D)
    (h : ∀ᶠ z in 𝓝 c, ∀ j, ∀ v ∈ D, e j (v, z) ∈ coreSet b ↔ v ∈ P j) :
    IsTransverse D e c b ∧ ∀ j, (crossings D e c b j).ncard = (P j).ncard := by
  refine ⟨fun i v hv j τ g g' h1 h2 h3 h4 h5 => ?_, fun j => ?_⟩
  · have hg : Tendsto g (𝓝 τ) (𝓝 (v, c)) := h2 ▸ h4.continuousAt
    have h6 : ∀ᶠ τ' in 𝓝 τ, (g τ').1 = v := by
      have h7 : ∀ᶠ u in 𝓝 v, u ∈ P i → u = v := by
        filter_upwards [((hP i).subset sdiff_subset).isClosed.isOpen_compl.mem_nhds
          (show v ∈ (P i \ {v})ᶜ from fun h => h.2 rfl)] with u hu huP
        by_contra hne
        exact hu ⟨huP, hne⟩
      filter_upwards [h3, hg.fst_nhds.eventually h7, hg.fst_nhds.eventually (hD.mem_nhds hv),
        hg.snd_nhds.eventually h] with τ' h8 h9 h10 h11
      exact h9 ((h11 i _ h10).1 ⟨j, τ', h8⟩)
    have h7 : g' = 0 := by
      refine Prod.ext ?_ h5
      have h8 : HasDerivAt (fun τ' => (g τ').1) g'.1 τ := h4.fst
      exact h8.unique ((hasDerivAt_const τ v).congr_of_eventuallyEq h6)
    have h8 : HasMFDerivAt 𝓘(ℝ) I (fun τ' => b j (τ', 0)) τ _ :=
      (((hb.1 j).mdifferentiable (by simp) (τ, 0)).hasMFDerivAt.comp τ
        ((hasDerivAt_id τ).prodMk (hasDerivAt_const τ (0 : ℝ))).hasFDerivAt.hasMFDerivAt :)
    have h9 : HasMFDerivAt 𝓘(ℝ) I (fun τ' => b j (τ', 0)) τ _ :=
      HasMFDerivAt.congr_of_eventuallyEq
        ((((he.isLocalDiffeomorphAt i (g τ) (h2 ▸ ⟨hv, hc⟩)).mdifferentiableAt
          (by simp)).hasMFDerivAt.comp τ h4.hasFDerivAt.hasMFDerivAt :)) h3
    have h10 : mfderiv 𝓘(ℝ, ℝ × ℝ) I (b j) (τ, 0) ((1, 0) : ℝ × ℝ) = 0 := by
      have h11 : mfderiv 𝓘(ℝ, ℝ × ℝ) I (b j) (τ, 0) ((1 : ℝ) • ((1, 0) : ℝ × ℝ)) =
          mfderiv 𝓘(ℝ, ℂ × ℝ) I (e i) (g τ) ((1 : ℝ) • g') :=
        DFunLike.congr_fun (hasMFDerivAt_unique h8 h9) (1 : ℝ)
      rw [one_smul, h7, smul_zero] at h11
      exact h11.trans (map_zero _)
    exact one_ne_zero (congrArg Prod.fst (hb.2.2.1 j τ 0 (by simp) (h10.trans (map_zero _).symm)))
  · refine ncard_congr (fun p hp => hp.2.choose) (fun p hp => ?_) (fun p q hp hq hpq => ?_)
      fun v hv => ?_
    · obtain ⟨h1, h2⟩ := hp.2.choose_spec
      exact (h.self_of_nhds j _ h1).1 ⟨p.1, p.2, h2⟩
    · have h1 := hp.2.choose_spec.2.trans ((congrArg (fun v => e j (v, c)) hpq).trans
        hq.2.choose_spec.2.symm)
      obtain ⟨h2, -, k, hk⟩ := hb.2.2.2.1 _ _ _ _ _ _ (by simp) (by simp) h1
      have h3 : k = 0 := by
        have h4 : -1 < (k : ℝ) := by linarith [hp.1.2, hq.1.1]
        have h5 : (k : ℝ) < 1 := by linarith [hp.1.1, hq.1.2]
        have h4' : (-1 : ℤ) < k := by exact_mod_cast h4
        have h5' : k < 1 := by exact_mod_cast h5
        omega
      exact Prod.ext h2 (by simp [hk, h3])
    · obtain ⟨l, s, hs⟩ := (h.self_of_nhds j v (hPD j hv)).2 hv
      have h1 : b l (Int.fract s, 0) = e j (v, c) := by
        have h2 : Periodic (fun s => b l (s, 0)) 1 := fun s => hb.2.1 l s 0
        have h3 := h2.sub_int_mul_eq ⌊s⌋ (x := s)
        rw [mul_one] at h3
        exact h3.trans hs
      have h2 : ∃ v ∈ D, b l (Int.fract s, 0) = e j (v, c) := ⟨v, hPD j hv, h1⟩
      refine ⟨(l, Int.fract s), ⟨⟨Int.fract_nonneg s, Int.fract_lt_one s⟩, h2⟩, ?_⟩
      exact congrArg Prod.fst (he.eq_of_eq j j _ ⟨h2.choose_spec.1, hc⟩ _ ⟨hPD j hv, hc⟩
        (h2.choose_spec.2.symm.trans h1)).2

variable [IsManifold I ∞ M]

/-- **The level where a link is narrow.**  Near the height of that level the narrow link consists of
vertical lines in all the tubes, with fewer lines in the tube of the row. -/
theorem exists_level {B a : ℝ} (he : IsTubes I (annulus ×ˢ Ioo (-B) B) e) (haB : a < B) {i : ι}
    {f g h : ℝ → ℝ} (hO : ∀ p, boxPoint f g h p ∈ annulus ×ˢ Ioo (-a) a)
    (hinj : Injective (e i ∘ boxPoint f g h)) (hg : IsOpenMap g) (h0 : h 0 = 0) {s k : ℕ}
    {x : Fin s → ℝ} (hx : Injective x) (hx1 : ∀ j, |x j| < 1) {L L' : Canon.FramedLink I M}
    {P : ι → Set ℂ} (hP : ∀ j, (P j).Finite) (hPD : ∀ j, P j ⊆ annulus)
    (hL : ∀ j, ∀ v ∈ annulus, ∀ z ∈ Icc (-a) a, e j (v, z) ∈ L.image ↔ v ∈ P j)
    (hplan : IsPlanarOver (e i ∘ boxPoint f g h) L (rowLines x))
    (hL' : IsNarrow (e i ∘ boxPoint f g h) (offBox (e i ∘ boxPoint f g h) L) k L') :
    ∃ c ∈ Ioo (-a) a, ∃ P' : ι → Set ℂ, (∀ j, (P' j).Finite) ∧ (∀ j, P' j ⊆ annulus) ∧
      (P' i).ncard + s = (P i).ncard + k ∧ (∀ j ≠ i, P' j = P j) ∧
      ∀ᶠ z in 𝓝 c, ∀ j, ∀ v ∈ annulus, e j (v, z) ∈ L'.image ↔ v ∈ P' j := by
  classical
  set φ := e i ∘ boxPoint f g h
  obtain ⟨hout, c, w, y, hw, hcw, hy, hy1, hnarrow⟩ := hL'
  -- the points of the plane over the row
  let F : ℝ → ℂ := fun u => Complex.equivRealProdCLM.symm (f u, 0)
  let pt : ℝ → ℝ → Space := fun u z => !₂[u, z, 0]
  have hpt : ∀ u z, boxPoint f g h (pt u z) = (F u, g z) := fun u z => by simp [boxPoint, F, pt, h0]
  have hF : Injective F := fun u u' huu => by
    have h1 : φ (pt u 0) = φ (pt u' 0) := by simp only [φ, comp_apply, hpt, huu]
    simpa [pt] using congrArg (fun p : Space => p 0) (hinj h1)
  have hga : ∀ t, g t ∈ Icc (-a) a := fun t => Ioo_subset_Icc_self (hO (pt 0 t)).2
  have hFD : ∀ u, F u ∈ annulus := fun u => by
    have := (hO (pt u 0)).1
    rwa [hpt] at this
  have htube : ∀ {v z}, v ∈ annulus → z ∈ Icc (-a) a → (v, z) ∈ annulus ×ˢ Ioo (-B) B :=
    fun hv hz => ⟨hv, Icc_subset_Ioo (neg_lt_neg haB) haB hz⟩
  have hptO : ∀ p, boxPoint f g h p ∈ annulus ×ˢ Ioo (-B) B := fun p =>
    htube (hO p).1 (Ioo_subset_Icc_self (hO p).2)
  -- the links over the box and outside it
  have hrow : ∀ p, φ p ∈ L.image ↔ p 2 = 0 ∧ ∃ j, p 0 = x j := fun p => by
    constructor
    · rintro ⟨z, hz, hzp⟩
      obtain ⟨q, hq, rfl⟩ := hplan.subset ⟨hz, hzp ▸ mem_range_self p⟩
      obtain ⟨u, ⟨j, hj⟩, rfl⟩ := Canon.Skein.BoxAlgebra.mem_planarLift_iff.1 hq
      obtain rfl : flatPt u = p := hinj hzp
      exact ⟨rfl, j, hj⟩
    · rintro ⟨hp, j, hj⟩
      have hp' : flatPt (p 0, p 1) = p := by
        ext l
        fin_cases l <;> simp [flatPt, Canon.Skein.Encircling.graphPt, hp]
      exact ⟨_, (hplan.superset ⟨_, Canon.Skein.BoxAlgebra.mem_planarLift_iff.2
        ⟨(p 0, p 1), ⟨j, hj⟩, rfl⟩, rfl⟩).1, congrArg φ hp'⟩
  have hsame : ∀ q ∉ φ '' modelBox, q ∈ L'.image ↔ q ∈ L.image := fun q hq =>
    ⟨fun ⟨z, hz, hzq⟩ => ⟨z, (hout.subset ⟨hz, hzq ▸ hq⟩).1, hzq⟩,
      fun ⟨z, hz, hzq⟩ => ⟨z, (hout.superset ⟨hz, hzq ▸ hq⟩).1, hzq⟩⟩
  have hin : ∀ {u z}, |u| < 1 → |z| < 1 → e i (F u, g z) ∈ φ '' modelBox := fun {u z} hu hz =>
    ⟨pt u z, fun l => by
      fin_cases l
      exacts [by simpa [pt], by simpa [pt], by simp [pt]], by simp only [φ, comp_apply, hpt]⟩
  have hnew : ∀ u, |u - c| < w → ∀ v ∈ annulus,
      e i (v, g u) ∈ L'.image ↔ v ∈ P i \ range (F ∘ x) ∪ range (F ∘ y) := fun u hu v hv => by
    have hu1 : |u| < 1 := by
      have := abs_sub_abs_le_abs_sub u c
      linarith
    by_cases hb : e i (v, g u) ∈ φ '' modelBox
    · obtain ⟨p, hp, hpe⟩ := hb
      have h1 : boxPoint f g h p = (v, g u) :=
        (he.eq_of_eq i i _ (hptO p) _ (htube hv (hga u)) hpe).2
      have h2 : ∀ j : ℝ, p 0 = j → p 2 = 0 → v = F j := fun j hj hp2 =>
        (congrArg Prod.fst h1).symm.trans (by simp [boxPoint, F, hj, hp2, h0])
      have hpu : p 1 = u := by
        have h3 : φ !₂[p 0, u, p 2] = φ p :=
          congrArg (e i) (Prod.ext rfl (congrArg Prod.snd h1).symm)
        exact (congrArg (fun q : Space => q 1) (hinj h3)).symm
      rw [← hpe, hnarrow p hp (hpu ▸ hu)]
      constructor
      · rintro ⟨hp2, j, hj⟩
        exact Or.inr ⟨j, (h2 _ hj hp2).symm⟩
      · rintro (⟨hvP, hvx⟩ | ⟨j, rfl⟩)
        · obtain ⟨hp2, j, hj⟩ := (hrow p).1 (hpe ▸ (hL i v hv _ (hga u)).2 hvP)
          exact absurd ⟨j, (h2 _ hj hp2).symm⟩ hvx
        · obtain rfl : pt (y j) u = p := hinj (congrArg (e i) ((hpt _ _).trans h1.symm))
          exact ⟨rfl, j, rfl⟩
    · rw [hsame _ hb, hL i v hv _ (hga u)]
      constructor
      · exact fun hvP => Or.inl ⟨hvP, fun ⟨j, hj⟩ => hb (hj ▸ hin (hx1 j) hu1)⟩
      · exact fun hv' => hv'.elim And.left fun ⟨j, hj⟩ => absurd (hj ▸ hin (hy1 j) hu1) hb
  have hxP : range (F ∘ x) ⊆ P i := by
    rintro _ ⟨j, rfl⟩
    refine (hL i _ (hFD _) (g 0) (hga 0)).1 ?_
    rw [← hpt]
    exact (hrow _).2 ⟨rfl, j, rfl⟩
  have hdis : Disjoint (P i \ range (F ∘ x)) (range (F ∘ y)) := disjoint_left.2 fun v hv hvy => by
    obtain ⟨j, rfl⟩ := hvy
    have h1 := (hL i _ (hFD _) (g 0) (hga 0)).2 hv.1
    rw [← hpt] at h1
    obtain ⟨-, l, hl⟩ := (hrow _).1 h1
    exact hv.2 ⟨l, congrArg F hl.symm⟩
  refine ⟨g c, (hO (pt 0 c)).2, update P i (P i \ range (F ∘ x) ∪ range (F ∘ y)), fun j => ?_,
    fun j => ?_, ?_, fun j hj => update_of_ne hj _ _, ?_⟩
  · rcases eq_or_ne j i with rfl | hj
    · rw [update_self]
      exact ((hP j).subset sdiff_subset).union (finite_range _)
    · rw [update_of_ne hj]
      exact hP j
  · rcases eq_or_ne j i with rfl | hj
    · rw [update_self]
      exact union_subset (sdiff_subset.trans (hPD j)) (range_subset_iff.2 fun l => hFD _)
    · rw [update_of_ne hj]
      exact hPD j
  · rw [update_self, ncard_union_eq hdis ((hP i).subset sdiff_subset) (finite_range _)]
    have hr : ∀ {n} {u : Fin n → ℝ}, Injective u → (range (F ∘ u)).ncard = n := fun hu => by
      rw [← image_univ, ncard_image_of_injective _ (hF.comp hu), ncard_univ, Nat.card_fin]
    have h1 := ncard_sdiff_add_ncard_of_subset hxP (hP i)
    rw [hr hx] at h1
    rw [hr hy]
    omega
  · filter_upwards [hg.image_mem_nhds (Metric.ball_mem_nhds c hw)]
    rintro _ ⟨u, hu, rfl⟩ j v hv
    rcases eq_or_ne j i with rfl | hj
    · rw [update_self]
      exact hnew u hu v hv
    · rw [update_of_ne hj, ← hL j v hv _ (hga u)]
      refine hsame _ ?_
      rintro ⟨p, -, hp⟩
      exact hj (he.eq_of_eq i j _ (hptO p) _ (htube hv (hga u)) hp).1.symm

variable [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [Finite ι] {B a m r : ℝ} {V : Set M}
  (ha : 0 < a) (haB : a < B) (he : IsTubes I (annulus ×ˢ Ioo (-B) B) e) (hr : 0 < r)
  (hm : 0 < m - r) (hm1 : m + r < 1) (hV : IsOpen V)
  (heV : ∀ i, ∀ q ∈ annulus ×ˢ Ioo (-B) B, e i q ∈ V)
  (hVQ : ∀ K ⊆ V, IsCompact K → ∃ Q ⊆ annulus, IsCompact Q ∧
    ∀ i, ∀ v ∈ annulus, ∀ z ∈ Ioo (-B) B, e i (v, z) ∈ K → v ∈ Q)
include ha haB he hr hm hm1 hV heV hVQ

/-- A link that is vertical near a level of the tubes is isotopic to a flat one with as many
strips. -/
theorem exists_isFlat_of_lines
    {L : Canon.FramedLink I M} (hLV : L.image ⊆ V) {c : ℝ} (hc : c ∈ Ioo (-B) B) {P : ι → Set ℂ}
    (hP : ∀ j, (P j).Finite) (hPD : ∀ j, P j ⊆ annulus)
    (h : ∀ᶠ z in 𝓝 c, ∀ j, ∀ v ∈ annulus, e j (v, z) ∈ L.image ↔ v ∈ P j) :
    ∃ J : FramedLink I M, OtherBridge.linkClass L = Quotient.mk (FramedLink.isotopySetoid I M) J ∧
      (J : Set M) ⊆ V ∧ IsFlat annulus e a m r (fun j => (P j).ncard) J := by
  obtain ⟨b, hb⟩ := OtherBridge.exists_isGermOf (L := L)
    fun _ _ => BoundarylessManifold.isInteriorPoint
  obtain ⟨ε, hε, hthin⟩ := OtherBridge.exists_pos_forall_isBandFamily hb.1
  obtain ⟨δ, hδ, hδU⟩ := OtherBridge.exists_pos_forall_bandSet_thinBand_subset
    (fun i => (hb.1.1 i).continuous) hb.1.2.1 hV
    (fun i s => hLV (by rw [hb.core]; exact L.proj_band_mem_image i s))
  have hw : 0 < min ε δ := lt_min hε hδ
  have hfam := hthin _ hw (min_le_left _ _)
  let U : FramedLink I M := ⟨bandSet (thinBand (min ε δ) b), _, _, hfam, rfl⟩
  have hUV : (U : Set M) ⊆ V := hδU _ hw (min_le_right _ _)
  have hcore : coreSet (thinBand (min ε δ) b) = L.image := by
    ext x
    rw [Canon.FramedLink.mem_image]
    simp only [coreSet, thinBand_apply, mul_zero, hb.core, mem_ofPred_eq]
    rfl
  obtain ⟨htr, hcard⟩ := isTransverse_of_cores isOpen_annulus hc he hfam hP hPD (hcore ▸ h)
  obtain ⟨Q, hQD, hQ, hUQ⟩ := hVQ _ hUV U.isCompact_coe
  obtain ⟨C, J, -, hC, hJ, hflat⟩ := exists_isFlat_of_isTransverse ha haB hc he hr hm hm1 hfam
    (L := U) rfl htr hQ hQD hUQ
  rw [funext hcard] at hflat
  refine ⟨J, ?_, ?_, hflat⟩
  · rw [OtherBridge.linkClass_eq_germClass hb, OtherBridge.germClass_eq hb.1 hw hfam U rfl]
    exact Quotient.sound (hJ.2 ∅ U J (by simp) (by simp) (by simp))
  · refine hJ.1.trans (union_subset hUV (iUnion_subset fun i => ?_))
    rintro _ ⟨q, hq, rfl⟩
    exact heV i q (hC hq)

/-- **Narrow links.**  A link that is narrow near a level of the strips of a tube is isotopic to a
flat one with fewer strips in this tube. -/
theorem exists_isFlat_of_isNarrow {i : ι} {f g h : ℝ → ℝ}
    (hO : ∀ p, boxPoint f g h p ∈ annulus ×ˢ Ioo (-a) a) (hinj : Injective (e i ∘ boxPoint f g h))
    (hg : IsOpenMap g) (h0 : h 0 = 0) {s k : ℕ} {x : Fin s → ℝ} (hx : Injective x)
    (hx1 : ∀ j, |x j| < 1) {N : ι → ℕ} {L L' : Canon.FramedLink I M} (hLV : L.image ⊆ V)
    (hL : ∀ j, ∀ v ∈ annulus, ∀ z ∈ Icc (-a) a,
      e j (v, z) ∈ L.image ↔ v ∈ range fun k => ((m + r * cableCentre (N j) k : ℝ) : ℂ))
    (hplan : IsPlanarOver (e i ∘ boxPoint f g h) L (rowLines x))
    (hL' : IsNarrow (e i ∘ boxPoint f g h) (offBox (e i ∘ boxPoint f g h) L) k L') :
    ∃ (J' : FramedLink I M) (N' : ι → ℕ),
      OtherBridge.linkClass L' = Quotient.mk (FramedLink.isotopySetoid I M) J' ∧
      (J' : Set M) ⊆ V ∧ IsFlat annulus e a m r N' J' ∧ N' i + s = N i + k ∧
      ∀ j ≠ i, N' j = N j := by
  -- the lines of the flat link
  set P : ι → Set ℂ := fun j => range fun k => ((m + r * cableCentre (N j) k : ℝ) : ℂ)
  have hN : ∀ j, (P j).ncard = N j := fun j => by
    simp only [P]
    rw [← image_univ, ncard_image_of_injective _ fun k l hkl =>
      (strictMono_cableCentre _).injective (mul_left_cancel₀ hr.ne'
        (add_left_cancel (Complex.ofReal_injective hkl))), ncard_univ, Nat.card_fin]
  have hann : ∀ j, P j ⊆ annulus := by
    rintro j _ ⟨k, rfl⟩
    have h1 := cableCentre_mem_Ioo k
    have h2 : 0 < m + r * cableCentre (N j) k := by nlinarith [h1.1]
    rw [annulus, mem_ofPred_eq, Complex.norm_real, Real.norm_of_nonneg h2.le]
    exact ⟨h2, by nlinarith [h1.2]⟩
  obtain ⟨c, hc, P', hP', hPD', hcard, hother, hlines⟩ := exists_level he haB hO hinj hg h0 hx hx1
    (fun j => finite_range _) hann hL hplan hL'
  have hLV' : L'.image ⊆ V := by
    rintro y ⟨z, hz, rfl⟩
    by_cases hb : z.proj ∈ (e i ∘ boxPoint f g h) '' modelBox
    · obtain ⟨q, -, hq⟩ := hb
      rw [← hq]
      exact heV i _ ⟨(hO q).1, by linarith [(hO q).2.1], (hO q).2.2.trans haB⟩
    · exact hLV ⟨z, (hL'.1.subset ⟨hz, hb⟩).1, rfl⟩
  obtain ⟨J', hJ', hJV', hflat⟩ := exists_isFlat_of_lines ha haB he hr hm hm1 hV heV hVQ hLV'
    ⟨by linarith [hc.1], hc.2.trans haB⟩ hP' hPD' hlines
  exact ⟨J', _, hJ', hJV', hflat, hN i ▸ hcard, fun j hj => by rw [hother j hj]; exact hN j⟩

variable [SecondCountableTopology M] (o : Manifold.Orientation I M) (hE : finrank ℝ E = 3)
  {K : Type*} [Field K] {A : Kˣ} {p : ℕ} (hp : 2 ≤ p) (hA : orderOf (A ^ 4) = p)
  (hpK : (p : K) ≠ 0) {R : Submodule K (SkeinModule o K A)}
  (hR : ∀ (n : ℕ) (b : Fin n → ℝ × ℝ → M), IsBandFamily I b → ∀ (Q : Fin n → Polynomial K)
    (i : Fin n), Q i = Polynomial.Chebyshev.S K ((p : ℤ) - 1) → threadFamily o A Q b ∈ R)
  {N : ι → ℕ} {J : FramedLink I M} (hJ : IsFlat annulus e a m r N J) (hJV : (J : Set M) ⊆ V)
include hE hp hA hpK hR hJ hJV

/-- **Reduction of a row of strips.**  Let a submodule of the skein module contain the threadings of
`S_{p-1}`.  A link with `p - 1` or more flat strips in one of the tubes is, modulo the submodule, a
combination of links with two strips less in this tube and as many as before in the others. -/
theorem mk_mem_sup_span_isFlat {i : ι} (hi : p ≤ N i + 1) :
    SkeinModule.mk o K A J ∈ R ⊔ Submodule.span K (SkeinModule.mk o K A ''
      {J' | (J' : Set M) ⊆ V ∧ ∃ N', IsFlat annulus e a m r N' J' ∧ N' i + 2 = N i ∧
        ∀ j ≠ i, N' j = N j}) := by
  have hq : ∀ {x}, R.mkQ x = 0 ↔ x ∈ R := by simp
  rcases hp.eq_or_lt with rfl | hp3
  · obtain ⟨n, b, hb, hset, hstrip⟩ := hJ.exists_bands
    obtain ⟨j, -⟩ := hstrip i ⟨0, by omega⟩
    exact Submodule.mem_sup_left (hq.1 (Export.map_mk_eq_zero_of_two o A R.mkQ
      (fun n b hb Q i hQ => hq.2 (hR n b hb Q i hQ)) hb j hset))
  obtain ⟨k, rfl⟩ : ∃ k, p = k + 3 := ⟨p - 3, by omega⟩
  obtain ⟨f, g, h, x, L, hO, hg, h0, hφ, hx, hxs, hplan, hQ, hL⟩ :=
    exists_rowChart o hE ha haB he hr hm hm1 hJ i (s := k + 2) (by omega) (by omega)
  obtain ⟨G, j, Q, hQ', hmem⟩ := exists_threadEach_sub_smul_mem (A := A) hx hxs hφ
    (hplan.holdsInBox hφ.1.injective) (Polynomial.Chebyshev.S K (((k + 3 : ℕ) : ℤ) - 1))
  have hkill := hq.1 (Export.map_threadEach_eq_zero o hE A R.mkQ _
    (fun n b hb Q i hQ => hq.2 (hR n b hb Q i hQ)) G j Q hQ')
  set φ := e i ∘ boxPoint f g h
  set S := R ⊔ Submodule.span K (SkeinModule.mk o K A ''
    {J' | (J' : Set M) ⊆ V ∧ ∃ N', IsFlat annulus e a m r N' J' ∧ N' i + 2 = N i ∧
      ∀ j ≠ i, N' j = N j})
  have hnar : Submodule.span K (Canon.SkeinModule.mk o.toOther K A ''
      {L' | IsNarrow φ (offBox φ L) k L'}) ≤
        S.comap (OtherBridge.skeinModuleEquiv o hE K A).toLinearMap := by
    rw [Submodule.span_le]
    rintro _ ⟨L', hL', rfl⟩
    obtain ⟨J', N', hJ', hJV', hflat, hi', hj'⟩ := exists_isFlat_of_isNarrow ha haB he hr hm hm1 hV
      heV hVQ hO hφ.1.injective hg h0 hx.injective (fun j => (hxs j).trans (by norm_num))
      (fun y ⟨z, hz, hzy⟩ => hJV (hzy ▸ hQ.proj_mem hz)) hL hplan hL'
    exact Submodule.mem_sup_right (Submodule.subset_span ⟨J', ⟨hJV', N', hflat, by omega, hj'⟩,
      (OtherBridge.skeinModuleEquiv_mk o hE K A L' J' hJ').symm⟩)
  have h1 := hnar hmem
  rw [Submodule.mem_comap, map_sub, map_smul, LinearEquiv.coe_coe] at h1
  have h2 := S.sub_mem (Submodule.mem_sup_left hkill) h1
  rw [sub_sub_cancel, OtherBridge.skeinModuleEquiv_mk o hE K A L J
    (linkClass_eq_of_isFramedBands hQ)] at h2
  exact (S.smul_mem_iff (Canon.Skein.BoxAlgebra.eval_loopEigen_ne_zero hp hA hpK)).1 h2

/-- **Few strips.**  Modulo a submodule that contains the threadings of `S_{p-1}`, a flat link is a
combination of flat links with at most `p - 2` strips in each tube, of the same parity. -/
theorem mk_mem_sup_span_isFlat_of_le :
    SkeinModule.mk o K A J ∈ R ⊔ Submodule.span K (SkeinModule.mk o K A ''
      {J' | (J' : Set M) ⊆ V ∧ ∃ N', IsFlat annulus e a m r N' J' ∧
        ∀ j, N' j + 2 ≤ p ∧ N' j % 2 = N j % 2}) := by
  cases nonempty_fintype ι
  induction hn : ∑ j, N j using Nat.strong_induction_on generalizing N J with
  | _ n ih =>
    by_cases h : ∀ j, N j + 2 ≤ p
    · exact Submodule.mem_sup_right (Submodule.subset_span
        ⟨J, ⟨hJV, N, hJ, fun j => ⟨h j, rfl⟩⟩, rfl⟩)
    obtain ⟨i, hi⟩ := not_forall.1 h
    refine SetLike.le_def.1 (sup_le le_sup_left (Submodule.span_le.2 ?_)) (mk_mem_sup_span_isFlat
      ha haB he hr hm hm1 hV heV hVQ o hE hp hA hpK hR hJ hJV (i := i) (by omega))
    rintro _ ⟨J', ⟨hJ'V, N', hJ', hi', hj'⟩, rfl⟩
    have hpar : ∀ j, N' j % 2 = N j % 2 := fun j => by
      rcases eq_or_ne j i with rfl | hj
      · omega
      · rw [hj' j hj]
    have hlt : ∑ j, N' j < ∑ j, N j := Finset.sum_lt_sum (fun j _ => by
      rcases eq_or_ne j i with rfl | hj
      · omega
      · rw [hj' j hj]) ⟨i, Finset.mem_univ i, by omega⟩
    simpa only [hpar, SetLike.mem_coe] using ih _ (hn ▸ hlt) hJ' hJ'V rfl

end FurtherNotions.FlatCrossing
