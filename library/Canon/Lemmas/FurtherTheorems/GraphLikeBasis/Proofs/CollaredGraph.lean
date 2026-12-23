/-
Banded graphs whose ends run along the collar of a planar handlebody.
-/
import Canon.Lemmas.Manifold.LevelBicollar.Flows
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.FlatCollars
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.ForkDisc
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.ContractionPoints

/-!
# Banded graphs whose ends run along the collar

In a planar handlebody, edges of the graph from one vertex to univalent ones can be replaced by thin
strips of the collar over their banded points, and the disc of the vertex by any other disc which
meets the graph in the right way.

* `FurtherTheorems.GraphLikeBasis.collarStrip`: a strip of the collar.
* `FurtherTheorems.GraphLikeBasis.IsFlatPresentation.eventually_exists_graph`: the new graph.
* `FurtherTheorems.GraphLikeBasis.IsFlatPresentation.exists_collaredGraph`: the new graph for the two
  edges of a fork.
-/

open scoped Manifold ContDiff Topology
open BordismB WRT Set Function Filter Metric Skein

noncomputable section

namespace FurtherTheorems.GraphLikeBasis

variable {F : Type*} {S E : ExtendedSurface} {P : BandedPoints S} {H : ExtendedBordismB E S}
  {κ : H.toBordismB.carrier → F × ℝ} {ρ : F → ℝ}

/-- The strip of the collar over the banded point `i` down to the depth `δ`, seen in the surface. -/
def collarStrip (H : ExtendedBordismB E S) (κ : H.toBordismB.carrier → F × ℝ) (P : BandedPoints S)
    (δ : ℝ) (i : Fin P.count) (q : ℝ × ℝ) : F :=
  (κ (productEnd H.toBordismB.outCollar (P.interval i) δ q)).1

theorem collarStrip_zero (δ : ℝ) (i : Fin P.count) (t : ℝ) : collarStrip H κ P δ i (0, t) =
    (κ (H.toBordismB.outCollar (Manifold.halfLineMk 0, P.interval i t))).1 := by
  rw [collarStrip, productEnd_zero]

/-- The strips of the collar are inside the surface away from the rim. -/
theorem collarStrip_pos (hint : ∀ y, (𝓡∂ (2 + 1)).IsInteriorPoint y ↔ (κ y).2 ^ 2 < ρ (κ y).1)
    {δ : ℝ} (hδ : 0 < δ) {i : Fin P.count} {q : ℝ × ℝ} (hq : q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)
    (hlevel : (κ (productEnd H.toBordismB.outCollar (P.interval i) δ q)).2 = 0) (h0 : q.1 ≠ 0) :
    0 < ρ (collarStrip H κ P δ i q) := by
  have h1 := (hint _).1 ((ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).2 (mt
    (H.toBordismB.isCollarMap_outCollar.productEnd_mem_boundary_iff (P.interval i) hδ hq).1 h0))
  rwa [hlevel, zero_pow two_ne_zero] at h1

namespace IsFlatPresentation

variable [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] {nV nE : ℕ} {G : StripGraph F nV nE} {o : Manifold.Orientation (𝓡 2) F}
  {point : Fin nV → ℕ} (hκ : IsFlatPresentation G o point P H κ)

include hκ

section Strip

variable {δ : ℝ} (hδ : 0 < δ) (hlevel : ∀ i, ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
  (κ (productEnd H.toBordismB.outCollar (P.interval i) δ q)).2 = 0)

include hδ hlevel

/-- The strips of the collar are smooth and immersed. -/
theorem collarStrip_smooth (i : Fin P.count) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ (collarStrip H κ P δ i) (Icc 0 1 ×ˢ Icc (-1) 1) ∧
      ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡 2)
        (collarStrip H κ P δ i) (Icc 0 1 ×ˢ Icc (-1) 1) q) :=
  have hc := H.toBordismB.isCollarMap_outCollar
  immersed_shadow hκ.contMDiff (fun y => (hκ.bijective_mfderiv y).1)
    (hc.contMDiffOn_productEnd (P.contMDiffOn_interval i) hδ.le)
    (fun _ hq => hc.injective_mfderivWithin_productEnd (P.contMDiffOn_interval i)
      (P.mfderivWithin_interval_ne_zero i) hδ hq) (hlevel i)

/-- The strips of the collar are embedded and disjoint. -/
theorem collarStrip_injective {i j : Fin P.count} {q q' : ℝ × ℝ}
    (hq : q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) (hq' : q' ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)
    (h : collarStrip H κ P δ i q = collarStrip H κ P δ j q') : i = j ∧ q = q' := by
  have hc := H.toBordismB.isCollarMap_outCollar
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (hc.injective (hκ.injective
    (Prod.ext h ((hlevel i q hq).trans (hlevel j q' hq').symm))))
  have h3 := congrArg Manifold.halfLineCoord h1
  rw [halfLineCoord_productHeight hδ.le hq.1.1, halfLineCoord_productHeight hδ.le hq'.1.1] at h3
  obtain ⟨h4, h5⟩ := P.interval_injective i j _ hq.2 _ hq'.2 h2
  exact ⟨h4, Prod.ext (mul_left_cancel₀ hδ.ne' h3) h5⟩

end Strip

/-- A thin strip of the collar lies in each open set which contains its end on the rim. -/
theorem eventually_collarStrip_mem {O : Set F} (hO : IsOpen O) {i : Fin P.count}
    (h0 : ∀ t ∈ Icc (-1 : ℝ) 1,
      (κ (H.toBordismB.outCollar (Manifold.halfLineMk 0, P.interval i t))).1 ∈ O) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, collarStrip H κ P δ i q ∈ O := by
  have hc := H.toBordismB.isCollarMap_outCollar
  have h1 : ContinuousOn (collarStrip H κ P 1 i) (Icc 0 1 ×ˢ Icc (-1) 1) :=
    (continuous_fst.comp hκ.contMDiff.continuous).comp_continuousOn
      (hc.contMDiffOn_productEnd (P.contMDiffOn_interval i) zero_le_one).continuousOn
  obtain ⟨ε, hε, h2⟩ := exists_pos_forall_rect_mem (g := fun _ => collarStrip H κ P 1 i) (O := O)
    (K₀ := {0} ×ˢ Icc (-1 : ℝ) 1) (h1.comp continuousOn_snd fun q hq => hq.2) hO
    (isCompact_singleton.prod isCompact_Icc) (prod_mono_left (by simp)) fun u _ q hq => by
      obtain ⟨s, t⟩ := q
      obtain ⟨rfl : s = 0, ht⟩ := hq
      show collarStrip H κ P 1 i (0, t) ∈ O
      rw [collarStrip_zero]
      exact h0 t ht
  filter_upwards [Ioo_mem_nhdsGT (lt_min hε one_pos)] with δ ⟨hδ, hδ'⟩ q hq
  have h3 : δ * q.1 ≤ δ := mul_le_of_le_one_right hδ.le hq.1.2
  have h4 : 0 ≤ δ * q.1 := mul_nonneg hδ.le hq.1.1
  have h5 := h2 0 ⟨le_rfl, zero_le_one⟩ (δ * q.1, q.2)
    ⟨⟨h4, h3.trans (hδ'.trans_le (min_le_right _ _)).le⟩, hq.2⟩ (0, q.2) ⟨rfl, hq.2⟩ (by
      rw [Prod.dist_eq, dist_self, Real.dist_eq, sub_zero, abs_of_nonneg h4]
      exact max_lt (h3.trans_lt (hδ'.trans_le (min_le_left _ _))) hε)
  simpa [collarStrip, productEnd] using h5

/-- A banded point with its middle on an end of the graph is this end. -/
theorem exists_sign {h : Fin nE × Bool} (hh : h ∈ G.pointEnds) {i : Fin P.count}
    (hi : κ (H.toBordismB.outCollar (Manifold.halfLineMk 0, P.interval i 0)) =
      (G.strip h.1 (if h.2 then 1 else 0, 0), 0)) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∀ t ∈ Icc (-1 : ℝ) 1,
      κ (H.toBordismB.outCollar (Manifold.halfLineMk 0, P.interval i t)) =
        (G.strip h.1 (if h.2 then 1 else 0, ε * t), 0) := by
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  obtain ⟨i', -, ε, hε, h1⟩ := hκ.exists_interval_eq hh
  obtain rfl : i = i' := (P.interval_injective _ _ 0 h0 0 h0 (congrArg Prod.snd
    (H.toBordismB.isCollarMap_outCollar.injective (hκ.injective
      (hi.trans (by rw [h1 0 h0, mul_zero])))))).1
  exact ⟨ε, hε, h1⟩

/-- The ends of the graph lie on the rim. -/
theorem apply_end_eq_zero (hr : range κ = {q | q.2 ^ 2 ≤ ρ q.1})
    (hint : ∀ y, (𝓡∂ (2 + 1)).IsInteriorPoint y ↔ (κ y).2 ^ 2 < ρ (κ y).1) {h : Fin nE × Bool}
    (hh : h ∈ G.pointEnds) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    ρ (G.strip h.1 (if h.2 then 1 else 0, t)) = 0 := by
  obtain ⟨i, -, ε, hε, hi⟩ := hκ.exists_interval_eq hh
  have h2 := hi _ (sign_mul_mem hε ht)
  rw [← mul_assoc, show ε * ε = 1 by rcases hε with rfl | rfl <;> norm_num, one_mul] at h2
  have h3 := eq_zero_of_mem_boundary hr hint
    ((H.toBordismB.isCollarMap_outCollar.mem_boundary_iff
      (Manifold.halfLineMk 0, P.interval i (ε * t))).2
        (Manifold.halfLineCoord_mk_of_nonneg le_rfl)) (congrArg Prod.snd h2)
  rwa [h2] at h3

/-- **There are disjoint discs at the univalent vertices which meet the surface in the ends of the
graph only.** -/
theorem exists_outerDiscs [T2Space F] (hr : range κ = {q | q.2 ^ 2 ≤ ρ q.1})
    (hint : ∀ y, (𝓡∂ (2 + 1)).IsInteriorPoint y ↔ (κ y).2 ^ 2 < ρ (κ y).1) :
    ∃ D : Fin nV → Set F, (∀ v w, v ≠ w → Disjoint (D v) (D w)) ∧ ∀ h ∈ G.pointEnds,
      Nonempty (D (G.ends h.1 h.2) ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) ∧
      (∀ x ∈ D (G.ends h.1 h.2), ρ x ≤ 0) ∧
      D (G.ends h.1 h.2) ∩ {x | 0 ≤ ρ x} = stripEnd G h := by
  obtain ⟨ρ', hρ', hr', hc, h0⟩ := hκ.range_eq
  have hint' := isInteriorPoint_iff_sq_lt hκ.contMDiff hκ.injective hκ.bijective_mfderiv hρ' hr' h0
  have hz : ∀ x, 0 ≤ ρ x ↔ 0 ≤ ρ' x := fun x => by
    have h1 := Set.ext_iff.1 (hr.symm.trans hr') (x, 0)
    simpa using h1
  have hpos : ∀ x, 0 < ρ x → 0 < ρ' x := fun x hx => by
    obtain ⟨y, hy⟩ : (x, (0 : ℝ)) ∈ range κ := hr.superset (by simpa using hx.le)
    have h1 := (hint' y).1 ((hint y).2 (by simpa [hy] using hx))
    simpa [hy] using h1
  have : SigmaCompactSpace F := ⟨⟨fun n => {x | -(n : ℝ) ≤ ρ' x}, fun n => hc _,
    eq_univ_of_forall fun x => mem_iUnion.2 ((exists_nat_ge (-ρ' x)).imp fun n hn => neg_le.1 hn)⟩⟩
  obtain ⟨δ, Θ, -, hδ, -, hΘ, -, hΘ0, -, hΘadd, -, hρΘ, -, -⟩ := Manifold.exists_level_flows
    (I := 𝓡 2) (c := 0) (δ₀ := 1) (by simp) (fun _ => BoundarylessManifold.isInteriorPoint) o hρ'
    one_pos ((hc (0 - 1)).of_isClosed_subset (isClosed_Icc.preimage hρ'.continuous)
      fun x hx => hx.1) fun x hx => h0 x hx.le
  have hend : ∀ h ∈ G.pointEnds, ∀ t ∈ Icc (-1 : ℝ) 1,
      ρ' (G.strip h.1 (if h.2 then 1 else 0, t)) = 0 := fun h hh t ht =>
    hκ.apply_end_eq_zero hr' hint' hh ht
  let φ : Fin nE × Bool → ℝ × ℝ → F := fun h q =>
    Θ (-(δ / 2 * q.1)) (G.strip h.1 (if h.2 then 1 else 0, q.2))
  have hφρ : ∀ h ∈ G.pointEnds, ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
      ρ' (φ h q) = -(δ / 2 * q.1) := fun h hh q hq => by
    have h1 : |-(δ / 2 * q.1)| < δ := by
      rw [abs_neg, abs_of_nonneg (mul_nonneg (half_pos hδ).le hq.1.1)]
      nlinarith [hq.1.1, hq.1.2]
    have h2 := hend h hh _ hq.2
    refine (hρΘ _ _ (by simpa [h2] using hδ) (by simpa [h2] using h1)).trans ?_
    rw [h2, zero_add]
  have hφi : ∀ h ∈ G.pointEnds, ∀ h' ∈ G.pointEnds, ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
      ∀ q' ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, φ h q = φ h' q' → h = h' ∧ q = q' := by
    intro h hh h' hh' q hq q' hq' he
    have h1 : q.1 = q'.1 := by
      have h2 := (hφρ h hh q hq).symm.trans ((congrArg ρ' he).trans (hφρ h' hh' q' hq'))
      exact mul_left_cancel₀ (half_pos hδ).ne' (neg_inj.1 h2)
    have h2 : ∀ h q, Θ (δ / 2 * q.1) (φ h q) = G.strip h.1 (if h.2 then 1 else 0, q.2) :=
      fun h q => by rw [← hΘadd, add_neg_cancel, hΘ0]
    exact (eq_of_strip_end_eq G hq.2 hq'.2
      ((h2 h q).symm.trans ((congrArg _ he).trans (h1 ▸ h2 h' q')))).imp_right (Prod.ext h1)
  let D : Fin nV → Set F := fun v => {x | ∃ h ∈ G.pointEnds, G.ends h.1 h.2 = v ∧
    ∃ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, φ h q = x}
  refine ⟨D, fun v w hvw => ?_, fun h hh => ?_⟩
  · rw [Set.disjoint_left]
    rintro _ ⟨h, hh, rfl, q, hq, rfl⟩ ⟨h', hh', rfl, q', hq', he⟩
    exact hvw (by rw [(hφi h' hh' h hh q' hq' q hq he).1])
  have hD : D (G.ends h.1 h.2) = φ h '' (Icc 0 1 ×ˢ Icc (-1) 1) := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨h', -, he, q, hq, rfl⟩
      obtain rfl := eq_of_card_eq_one (Finset.mem_filter.1 hh).2 he
      exact ⟨q, hq, rfl⟩
    · rintro _ ⟨q, hq, rfl⟩
      exact ⟨h, hh, rfl, q, hq, rfl⟩
  rw [hD]
  have hφc : ContinuousOn (φ h) (Icc 0 1 ×ˢ Icc (-1) 1) := by
    have h1 : ContinuousOn (fun q : ℝ × ℝ => (-(δ / 2 * q.1),
        G.strip h.1 (if h.2 then 1 else 0, q.2))) (Icc 0 1 ×ˢ Icc (-1) 1) :=
      (by fun_prop : Continuous fun q : ℝ × ℝ => -(δ / 2 * q.1)).continuousOn.prodMk
        ((G.contMDiffOn_strip h.1).continuousOn.comp (by fun_prop) fun q hq =>
          ⟨by split_ifs <;> simp, hq.2⟩)
    exact hΘ.continuous.comp_continuousOn h1
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨e, -⟩ := exists_homeomorph_rectangle_closedBall (zero_lt_one' ℝ)
      (show (-1 : ℝ) < 1 by norm_num)
    have : CompactSpace (Icc 0 1 ×ˢ Icc (-1) 1 : Set (ℝ × ℝ)) :=
      isCompact_iff_compactSpace.1 (isCompact_Icc.prod isCompact_Icc)
    exact ⟨((Continuous.homeoOfEquivCompactToT2 (f := Equiv.Set.imageOfInjOn (φ h) _
      fun q hq q' hq' he => (hφi h hh h hh q hq q' hq' he).2)
        (hφc.domRestrict.subtype_mk _)).symm.trans e).trans Complex.closedBallHomeomorphEuclidean⟩
  · rintro _ ⟨q, hq, rfl⟩
    by_contra h1
    have h2 := hpos _ (not_le.1 h1)
    rw [hφρ h hh q hq] at h2
    nlinarith [hq.1.1]
  · refine Subset.antisymm ?_ ?_
    · rintro _ ⟨⟨q, hq, rfl⟩, h1⟩
      have h2 := (hz _).1 h1
      rw [hφρ h hh q hq] at h2
      have h3 : q.1 = 0 := by nlinarith [hq.1.1]
      exact ⟨q.2, hq.2, by simp [φ, h3, hΘ0]⟩
    · rintro _ ⟨t, ht, rfl⟩
      exact ⟨⟨(0, t), ⟨by simp, ht⟩, by simp [φ, hΘ0]⟩, (hz _).2 (hend h hh t ht).ge⟩

/-- **Edges along the collar.**  The edges `e` in `N` run from the vertex `w` to univalent vertices,
which are the banded points `j e`.  If the strips of these edges are replaced by thin strips of the
collar, and the disc of `w` by a closed disc `B` inside the surface which meets the new strips and
the rest of the graph as the disc of a vertex does, then the handlebody is that of the new graph. -/
theorem eventually_exists_graph [T2Space F] {w : Fin nV} {N : Set (Fin nE)} {b : Fin nE → Bool}
    {j : Fin nE → Fin P.count} (hr : range κ = {q | q.2 ^ 2 ≤ ρ q.1})
    (hint : ∀ y, (𝓡∂ (2 + 1)).IsInteriorPoint y ↔ (κ y).2 ^ 2 < ρ (κ y).1)
    (hw : (G.halfEdges w).card ≠ 1) (hb : ∀ e ∈ N, G.ends e (b e) = w)
    (hu : ∀ e ∈ N, (G.halfEdges (G.ends e !b e)).card = 1)
    (hj : ∀ e ∈ N, κ (H.toBordismB.outCollar (Manifold.halfLineMk 0, P.interval (j e) 0)) =
      (G.strip e (if !b e then 1 else 0, 0), 0)) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ B : Set F,
      Nonempty (B ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) → (∀ x ∈ B, 0 < ρ x) →
      (∀ e ∈ N, B ∩ collarStrip H κ P δ (j e) '' (Icc 0 1 ×ˢ Icc (-1) 1) =
        (fun s => collarStrip H κ P δ (j e) (1, s)) '' Icc (-1) 1) →
      (∀ e ∉ N, B ∩ edgeStrip G e = {x | ∃ c, G.ends e c = w ∧ ∃ s ∈ Icc (-1 : ℝ) 1,
        G.strip e (if c then 1 else 0, s) = x}) →
      (∀ v, (G.halfEdges v).card ≠ 1 → v ≠ w → Disjoint B (G.disc v)) →
      ∃ G' : StripGraph F nV nE, G'.ends = G.ends ∧ (∀ e ∉ N, G'.strip e = G.strip e) ∧
        (∀ e ∈ N, G'.strip e = collarStrip H κ P δ (j e) ∘ turnStrip (!b e)) ∧ G'.disc w = B ∧
        (∀ v, (G.halfEdges v).card ≠ 1 → v ≠ w → G'.disc v = G.disc v) ∧
        IsFlatPresentation G' o point P H κ := by
  classical
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  have hmem : ∀ (b : Bool), ∀ t ∈ Icc (-1 : ℝ) 1,
      ((if b then 1 else 0, t) : ℝ × ℝ) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 :=
    fun b t ht => ⟨by cases b <;> simp, ht⟩
  -- the ends
  have hh : ∀ e ∈ N, (e, !b e) ∈ G.pointEnds := fun e he =>
    Finset.mem_filter.2 ⟨Finset.mem_univ _, hu e he⟩
  have hne : ∀ e ∈ N, G.ends e (!b e) ≠ w := fun e he h => hw (h ▸ hu e he)
  have hends : ∀ e ∈ N, ∀ c v, G.ends e c = v → v ≠ w → c = !b e := fun e he c v hc hv => by
    rcases Bool.eq_or_eq_not c (b e) with rfl | h
    exacts [(hv (hc.symm.trans (hb e he))).elim, h]
  have hend : ∀ e ∈ N, ∀ δ, (fun t => collarStrip H κ P δ (j e) (0, t)) '' Icc (-1) 1 =
      stripEnd G (e, !b e) := fun e he δ => by
    obtain ⟨ε, hε, h1⟩ := hκ.exists_sign (hh e he) (hj e he)
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨t, ht, rfl⟩
      exact ⟨ε * t, sign_mul_mem hε ht, by simp only [collarStrip_zero, h1 t ht]⟩
    · rintro _ ⟨t, ht, rfl⟩
      refine ⟨ε * t, sign_mul_mem hε ht, ?_⟩
      simp only [collarStrip_zero, h1 _ (sign_mul_mem hε ht)]
      rw [← mul_assoc, show ε * ε = 1 by rcases hε with rfl | rfl <;> norm_num, one_mul]
  -- the collar strips are away from the rest of the graph
  let K : Set F := (⋃ e ∈ Nᶜ, edgeStrip G e) ∪
    ⋃ v ∈ {v | (G.halfEdges v).card ≠ 1 ∧ v ≠ w}, G.disc v
  have hK : IsClosed K :=
    (Nᶜ.toFinite.isClosed_biUnion fun e _ => (isCompact_strip G e).isClosed).union
      ((toFinite _).isClosed_biUnion fun v _ => (isCompact_disc G v).isClosed)
  have hKe : ∀ e ∈ N, Disjoint (stripEnd G (e, !b e)) K := by
    intro e he
    refine disjoint_union_right.2 ⟨disjoint_iUnion₂_right.2 fun e' he' => ?_,
      disjoint_iUnion₂_right.2 fun v hv => ?_⟩
    · refine (disjoint_strip_strip G (e := e) (e' := e') fun h => he' (h ▸ he)).mono_left ?_
      rintro _ ⟨t, ht, rfl⟩
      exact ⟨_, hmem _ t ht, rfl⟩
    · rw [Set.disjoint_left]
      rintro _ ⟨t, ht, rfl⟩ h1
      refine disjoint_left.1 (G.disjoint_disc _ _ fun h => hv.1 ?_)
        (G.strip_end_mem_disc e (!b e) ht) h1
      exact h ▸ hu e he
  have hfar : ∀ e, ∀ᶠ δ in 𝓝[>] (0 : ℝ), e ∈ N → ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
      collarStrip H κ P δ (j e) q ∉ K := fun e => by
    by_cases he : e ∈ N
    · filter_upwards [hκ.eventually_collarStrip_mem hK.isOpen_compl (i := j e) fun t ht h =>
        disjoint_left.1 (hKe e he) ((hend e he 0).subset ⟨t, ht, collarStrip_zero 0 (j e) t⟩) h]
        with δ hδ _ using hδ
    · exact Eventually.of_forall fun δ h => (he h).elim
  obtain ⟨δ₁, hδ₁, hl⟩ := hκ.level
  filter_upwards [eventually_all.2 hfar, Ioo_mem_nhdsGT hδ₁]
    with δ hfar ⟨hδ, hδ'⟩ B hB hBρ hBN hBe hBv
  have hlevel : ∀ i, ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
      (κ (productEnd H.toBordismB.outCollar (P.interval i) δ q)).2 = 0 := fun i q hq =>
    hl i _ ⟨mul_nonneg hδ.le hq.1.1, (mul_le_of_le_one_right hδ.le hq.1.2).trans_lt hδ'⟩ _ hq.2
  -- the surface
  have hsurf : ∀ x ∈ G.pointSurface, 0 ≤ ρ x := fun x hx => by
    obtain ⟨y, hy, -⟩ := hκ.inside x hx
    have h1 := hr.subset (mem_range_self y)
    rw [mem_ofPred_eq, hy] at h1
    simpa using h1
  obtain ⟨D, hDD, hD⟩ := hκ.exists_outerDiscs hr hint
  have hone : ∀ v, (G.halfEdges v).card = 1 → ∃ h ∈ G.pointEnds, G.ends h.1 h.2 = v := by
    intro v hv
    obtain ⟨h, hh⟩ := Finset.card_pos.1 (hv.symm ▸ one_pos)
    have h1 : G.ends h.1 h.2 = v := (Finset.mem_filter.1 hh).2
    exact ⟨h, Finset.mem_filter.2 ⟨Finset.mem_univ _, h1 ▸ hv⟩, h1⟩
  let strip' : Fin nE → ℝ × ℝ → F := fun e =>
    if e ∈ N then collarStrip H κ P δ (j e) ∘ turnStrip (!b e) else G.strip e
  let disc' : Fin nV → Set F := fun v =>
    if v = w then B else if (G.halfEdges v).card = 1 then D v else G.disc v
  have hs1 : ∀ e ∈ N, strip' e = collarStrip H κ P δ (j e) ∘ turnStrip (!b e) :=
    fun e he => if_pos he
  have hs2 : ∀ e ∉ N, strip' e = G.strip e := fun e he => if_neg he
  have hd1 : disc' w = B := if_pos rfl
  have hd2 : ∀ v, (G.halfEdges v).card = 1 → disc' v = D v := fun v hv =>
    (if_neg fun h : v = w => hw (h ▸ hv)).trans (if_pos hv)
  have hd3 : ∀ v, (G.halfEdges v).card ≠ 1 → v ≠ w → disc' v = G.disc v := fun v hv hvw =>
    (if_neg hvw).trans (if_neg hv)
  have himg : ∀ e ∈ N, strip' e '' (Icc 0 1 ×ˢ Icc (-1) 1) =
      collarStrip H κ P δ (j e) '' (Icc 0 1 ×ˢ Icc (-1) 1) := fun e he => by
    rw [hs1 e he]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨q, hq, rfl⟩
      exact ⟨_, turnStrip_mem _ hq, rfl⟩
    · rintro _ ⟨q, hq, rfl⟩
      exact ⟨_, turnStrip_mem (!b e) hq, by rw [comp_apply, turnStrip_turnStrip]⟩
  have hse : ∀ e ∈ N, ∀ c s, strip' e (if c then 1 else 0, s) =
      collarStrip H κ P δ (j e) (if c = b e then 1 else 0, s) := fun e he c s => by
    rw [hs1 e he, comp_apply, turnStrip_end]
    cases c <;> cases b e <;> rfl
  have hjN : ∀ e ∈ N, ∀ e' ∈ N, j e = j e' → e = e' := fun e he e' he' h => by
    have h1 := hj e he
    rw [h, hj e' he'] at h1
    exact (G.strip_injective _ _ _ (hmem _ 0 h0) _ (hmem _ 0 h0) (congrArg Prod.fst h1)).1.symm
  have hinj : ∀ e e', ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
      ∀ q' ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, strip' e q = strip' e' q' → e = e' ∧ q = q' := by
    have key : ∀ e ∈ N, ∀ e' ∉ N, ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
        ∀ q' ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, strip' e q ≠ strip' e' q' := by
      intro e he e' he' q hq q' hq' h
      rw [hs1 e he, hs2 e' he'] at h
      have h1 : G.strip e' q' ∈ K := Or.inl (mem_iUnion₂.2 ⟨e', he', q', hq', rfl⟩)
      exact hfar e he _ (turnStrip_mem _ hq) (h ▸ h1)
    intro e e' q hq q' hq' h
    by_cases he : e ∈ N <;> by_cases he' : e' ∈ N
    · rw [hs1 e he, hs1 e' he'] at h
      obtain ⟨h1, h2⟩ := hκ.collarStrip_injective hδ hlevel (turnStrip_mem _ hq)
        (turnStrip_mem _ hq') h
      obtain rfl := hjN e he e' he' h1
      exact ⟨rfl, by rw [← turnStrip_turnStrip (!b e) q, h2, turnStrip_turnStrip]⟩
    · exact (key e he e' he' q hq q' hq' h).elim
    · exact (key e' he' e he q' hq' q hq h.symm).elim
    · rw [hs2 e he, hs2 e' he'] at h
      exact G.strip_injective e e' q hq q' hq' h
  -- strips and discs
  have hDo : ∀ v v', (G.halfEdges v).card = 1 → (G.halfEdges v').card ≠ 1 →
      Disjoint (D v) (G.disc v') := fun v v' hv hv' => by
    obtain ⟨h, hh, rfl⟩ := hone v hv
    rw [Set.disjoint_left]
    intro x hx hx'
    obtain ⟨t, ht, rfl⟩ := (hD h hh).2.2.subset
      ⟨hx, hsurf x (Or.inl (mem_iUnion₂.2 ⟨v', hv', hx'⟩))⟩
    exact disjoint_left.1 (G.disjoint_disc _ _ fun h1 : G.ends h.1 h.2 = v' => hv' (h1 ▸ hv))
      (G.strip_end_mem_disc h.1 h.2 ht) hx'
  have hdisj : ∀ v v', v ≠ v' → Disjoint (disc' v) (disc' v') := by
    have key : ∀ v, v ≠ w → Disjoint (disc' v) (disc' w) := fun v hv => by
      rw [hd1]
      by_cases h1 : (G.halfEdges v).card = 1
      · rw [hd2 v h1]
        obtain ⟨h, hh, rfl⟩ := hone v h1
        exact disjoint_left.2 fun x hx hx' => ((hD h hh).2.1 x hx).not_gt (hBρ x hx')
      · rw [hd3 v h1 hv]
        exact (hBv v h1 hv).symm
    intro v v' hvv
    by_cases hv : v = w
    · subst hv
      exact (key v' hvv.symm).symm
    by_cases hv' : v' = w
    · subst hv'
      exact key v hv
    by_cases h1 : (G.halfEdges v).card = 1 <;> by_cases h2 : (G.halfEdges v').card = 1
    · rw [hd2 v h1, hd2 v' h2]
      exact hDD v v' hvv
    · rw [hd2 v h1, hd3 v' h2 hv']
      exact hDo v v' h1 h2
    · rw [hd3 v h1 hv, hd2 v' h2]
      exact (hDo v' v h2 h1).symm
    · rw [hd3 v h1 hv, hd3 v' h2 hv']
      exact G.disjoint_disc v v' hvv
  have hsd : ∀ e v, strip' e '' (Icc 0 1 ×ˢ Icc (-1) 1) ∩ disc' v =
      {x | ∃ b, G.ends e b = v ∧ ∃ s ∈ Icc (-1 : ℝ) 1, strip' e (if b then 1 else 0, s) = x} := by
    intro e v
    by_cases he : e ∈ N
    · rw [himg e he]
      simp only [hse e he]
      by_cases hv : v = w
      · subst hv
        rw [hd1, inter_comm, hBN e he]
        refine Subset.antisymm ?_ ?_
        · rintro _ ⟨s, hs, rfl⟩
          exact ⟨b e, hb e he, s, hs, by simp⟩
        · rintro _ ⟨c, hc, s, hs, rfl⟩
          rcases Bool.eq_or_eq_not c (b e) with rfl | rfl
          exacts [⟨s, hs, by simp⟩, (hne e he hc).elim]
      by_cases h1 : (G.halfEdges v).card = 1
      · rw [hd2 v h1]
        refine Subset.antisymm ?_ ?_
        · rintro _ ⟨⟨q, hq, rfl⟩, hx⟩
          obtain ⟨h, hh', rfl⟩ := hone v h1
          have h2 : q.1 = 0 := by
            by_contra h2
            exact ((hD h hh').2.1 _ hx).not_gt (collarStrip_pos hint hδ hq (hlevel _ q hq) h2)
          have h3 : collarStrip H κ P δ (j e) (0, q.2) = collarStrip H κ P δ (j e) q := by
            rw [← h2]
          have h4 := ((hD _ (hh e he)).2.2.superset ((hend e he δ).subset ⟨q.2, hq.2, h3⟩)).1
          exact ⟨!b e, by_contra fun h5 => disjoint_left.1 (hDD _ _ h5) h4 hx, q.2, hq.2,
            by simpa using h3⟩
        · rintro _ ⟨c, hc, s, hs, rfl⟩
          obtain rfl := hends e he c v hc hv
          subst hc
          have h2 := (hend e he δ).subset ⟨s, hs, rfl⟩
          simp only [Bool.not_eq_eq_eq_not, Bool.eq_not_self, if_false]
          exact ⟨⟨_, ⟨by simp, hs⟩, rfl⟩, ((hD _ (hh e he)).2.2.superset h2).1⟩
      · rw [hd3 v h1 hv]
        refine Subset.antisymm ?_ ?_
        · rintro _ ⟨⟨q, hq, rfl⟩, hx⟩
          exact (hfar e he q hq (Or.inr (mem_iUnion₂.2 ⟨v, ⟨h1, hv⟩, hx⟩))).elim
        · rintro _ ⟨c, hc, -⟩
          obtain rfl := hends e he c v hc hv
          exact (h1 (hc ▸ hu e he)).elim
    · rw [hs2 e he]
      by_cases hv : v = w
      · subst hv
        rw [hd1, inter_comm]
        exact hBe e he
      by_cases h1 : (G.halfEdges v).card = 1
      · rw [hd2 v h1, ← G.strip_inter_disc]
        obtain ⟨h, hh', rfl⟩ := hone v h1
        refine Subset.antisymm ?_ ?_
        · rintro x ⟨hx, hx'⟩
          obtain ⟨t, ht, rfl⟩ := (hD h hh').2.2.subset
            ⟨hx', hsurf x (Or.inr (mem_iUnion.2 ⟨e, hx⟩))⟩
          exact ⟨hx, G.strip_end_mem_disc h.1 h.2 ht⟩
        · rw [G.strip_inter_disc]
          rintro _ ⟨c, hc, s, hs, rfl⟩
          obtain rfl := eq_of_card_eq_one (h := h) (h' := (e, c)) h1 hc
          exact ⟨⟨_, hmem _ s hs, rfl⟩, ((hD _ hh').2.2.superset ⟨s, hs, rfl⟩).1⟩
      · rw [hd3 v h1 hv]
        exact G.strip_inter_disc e v
  have hend' : ∀ e ∈ N, ∀ t ∈ Icc (-1 : ℝ) 1,
      κ (H.toBordismB.outCollar (Manifold.halfLineMk 0, P.interval (j e) t)) =
        (strip' e (if !b e then 1 else 0, t), 0) := fun e he t ht => by
    have h1 := hlevel (j e) (0, t) ⟨by simp, ht⟩
    rw [productEnd_zero] at h1
    exact Prod.ext (by rw [hse e he, if_neg (by simp), collarStrip_zero]) h1
  -- the graph
  have hsm : ∀ e, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ (strip' e) (Icc 0 1 ×ˢ Icc (-1) 1) ∧
      ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡 2)
        (strip' e) (Icc 0 1 ×ˢ Icc (-1) 1) q) := fun e => by
    by_cases he : e ∈ N
    · rw [hs1 e he]
      exact turnStrip_smooth (hκ.collarStrip_smooth hδ hlevel _) _
    · rw [hs2 e he]
      exact ⟨G.contMDiffOn_strip e, G.mfderivWithin_strip_injective e⟩
  let G' : StripGraph F nV nE :=
    { ends := G.ends
      disc := disc'
      strip := strip'
      valence_le := G.valence_le
      disc_homeomorph := fun v => by
        by_cases hv : v = w
        · subst hv
          rwa [hd1]
        by_cases h1 : (G.halfEdges v).card = 1
        · rw [hd2 v h1]
          obtain ⟨h, hh, rfl⟩ := hone v h1
          exact (hD h hh).1
        · rw [hd3 v h1 hv]
          exact G.disc_homeomorph v
      disjoint_disc := hdisj
      contMDiffOn_strip := fun e => (hsm e).1
      mfderivWithin_strip_injective := fun e => (hsm e).2
      strip_injective := hinj
      strip_inter_disc := hsd }
  refine ⟨G', rfl, hs2, hs1, hd1, hd3, hκ.contMDiff, hκ.injective, hκ.preserves, hκ.range_eq,
    fun x hx => ?_, fun i => ?_, fun h hh' => ?_, hκ.level, hκ.directed⟩
  · have hx' : x ∈ B ∨ (∃ e ∈ N, x ∈ collarStrip H κ P δ (j e) '' (Icc 0 1 ×ˢ Icc (-1) 1)) ∨
        x ∈ G.pointSurface := by
      rcases hx with hx | hx
      · obtain ⟨v, hv, hx⟩ := mem_iUnion₂.1 hx
        by_cases hv' : v = w
        · exact Or.inl (hd1 ▸ hv' ▸ hx)
        · exact Or.inr (Or.inr (Or.inl (mem_iUnion₂.2 ⟨v, hv, hd3 v hv hv' ▸ hx⟩)))
      · obtain ⟨e, hx⟩ := mem_iUnion.1 hx
        by_cases he : e ∈ N
        · exact Or.inr (Or.inl ⟨e, he, himg e he ▸ hx⟩)
        · exact Or.inr (Or.inr (Or.inr (mem_iUnion.2 ⟨e, hs2 e he ▸ hx⟩)))
    rcases hx' with hx | ⟨e, he, q, hq, rfl⟩ | hx
    · obtain ⟨y, hy⟩ : (x, (0 : ℝ)) ∈ range κ := hr.superset (by simpa using (hBρ x hx).le)
      have h1 := (hint y).2 (by simpa [hy] using hBρ x hx)
      exact ⟨y, hy, fun h2 =>
        ((ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1 h1 h2).elim⟩
    · refine ⟨_, Prod.ext rfl (hlevel (j e) q hq), fun h1 => ⟨j e, q.2, hq.2, ?_⟩⟩
      have h2 := (H.toBordismB.isCollarMap_outCollar.productEnd_mem_boundary_iff
        (P.interval (j e)) hδ hq).1 h1
      rw [← productEnd_zero H.toBordismB.outCollar (P.interval (j e)) δ, ← h2]
    · exact hκ.inside x hx
  · obtain ⟨h, hh', hc, ε, hε, h1⟩ := hκ.ends i
    refine ⟨h, hh', hc, ?_⟩
    by_cases he : h.1 ∈ N
    · have h2 := hends h.1 he h.2 _ rfl fun h2 => hw (h2 ▸ (Finset.mem_filter.1 hh').2)
      obtain rfl : i = j h.1 := (P.interval_injective _ _ 0 h0 0 h0 (congrArg Prod.snd
        (H.toBordismB.isCollarMap_outCollar.injective (hκ.injective
          ((h1 0 h0).trans (by rw [hj h.1 he, mul_zero, ← h2])))))).1
      exact ⟨1, Or.inl rfl, fun t ht => by rw [one_mul, h2]; exact hend' _ he t ht⟩
    · exact ⟨ε, hε, by rwa [show G'.strip h.1 = G.strip h.1 from hs2 _ he]⟩
  · by_cases he : h.1 ∈ N
    · rw [hends h.1 he h.2 _ rfl fun h2 => hw (h2 ▸ (Finset.mem_filter.1 hh').2)]
      exact ⟨j h.1, hend' _ he 0 h0⟩
    · rw [show G'.strip h.1 = G.strip h.1 from hs2 _ he]
      exact hκ.points h hh'

end IsFlatPresentation

variable [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] {nV nE : ℕ}

/-- The banded graph `G'` is `G` with the first two edges of the fork `h₁`, `h₂`, `h₃` along the
collar: their strips are those of the collar over the banded points `i₁` and `i₂`, down to the depth
`δ`, and the disc of their vertex is `B`.  The discs of the univalent vertices may be others. -/
structure IsCollaredGraph (G : StripGraph F nV nE) (h₁ h₂ h₃ : Fin nE × Bool)
    (H : ExtendedBordismB E S) (κ : H.toBordismB.carrier → F × ℝ) (P : BandedPoints S) (δ : ℝ)
    (i₁ i₂ : Fin P.count) (B : Set F) (G' : StripGraph F nV nE) : Prop where
  /-- The edges have the same ends. -/
  ends : G'.ends = G.ends
  /-- The other strips are the same. -/
  strip : ∀ e, e ≠ h₁.1 → e ≠ h₂.1 → G'.strip e = G.strip e
  /-- The first strip runs along the collar. -/
  left : G'.strip h₁.1 = collarStrip H κ P δ i₁ ∘ turnStrip (!h₁.2)
  /-- The second strip runs along the collar. -/
  right : G'.strip h₂.1 = collarStrip H κ P δ i₂ ∘ turnStrip (!h₂.2)
  /-- The disc of the vertex is `B`. -/
  vertex : G'.disc (G.ends h₃.1 h₃.2) = B
  /-- The other discs are the same, up to univalent vertices. -/
  disc : ∀ v, (G.halfEdges v).card ≠ 1 → v ≠ G.ends h₃.1 h₃.2 → G'.disc v = G.disc v

/-- **The edges of a fork can be put along the collar.** -/
theorem IsFlatPresentation.exists_collaredGraph [IsManifold (𝓡 2) ∞ F] [T2Space F]
    {G : StripGraph F nV nE} {o : Manifold.Orientation (𝓡 2) F} {point : Fin nV → ℕ}
    {h₁ h₂ h₃ : Fin nE × Bool} {i₁ i₂ : Fin P.count} (hκ : IsFlatPresentation G o point P H κ)
    (hf : IsFork G h₁ h₂ h₃) (hr : range κ = {q | q.2 ^ 2 ≤ ρ q.1})
    (hint : ∀ y, (𝓡∂ (2 + 1)).IsInteriorPoint y ↔ (κ y).2 ^ 2 < ρ (κ y).1)
    (hi₁ : κ (H.toBordismB.outCollar (Manifold.halfLineMk 0, P.interval i₁ 0)) =
      (G.strip h₁.1 (if !h₁.2 then 1 else 0, 0), 0))
    (hi₂ : κ (H.toBordismB.outCollar (Manifold.halfLineMk 0, P.interval i₂ 0)) =
      (G.strip h₂.1 (if !h₂.2 then 1 else 0, 0), 0)) :
    ∃ δ₀ > 0, ∀ δ, 0 < δ → δ < δ₀ → ∀ B : Set F,
      Nonempty (B ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) → (∀ x ∈ B, 0 < ρ x) →
      (∀ i, i = i₁ ∨ i = i₂ → B ∩ collarStrip H κ P δ i '' (Icc 0 1 ×ˢ Icc (-1) 1) =
        (fun s => collarStrip H κ P δ i (1, s)) '' Icc (-1) 1) →
      B ∩ edgeStrip G h₃.1 = stripEnd G h₃ →
      (∀ e, e ≠ h₁.1 → e ≠ h₂.1 → e ≠ h₃.1 → Disjoint B (edgeStrip G e)) →
      (∀ v, (G.halfEdges v).card ≠ 1 → v ≠ G.ends h₃.1 h₃.2 → Disjoint B (G.disc v)) →
      ∃ G', IsCollaredGraph G h₁ h₂ h₃ H κ P δ i₁ i₂ B G' ∧
        IsFlatPresentation G' o point P H κ := by
  have hne := hf.fst_ne.1
  have hcard : (G.halfEdges (G.ends h₃.1 h₃.2)).card ≠ 1 := by rw [hf.card]; norm_num
  have key : ∀ {p : Fin nE → Prop}, p h₁.1 → p h₂.1 → ∀ e ∈ ({h₁.1, h₂.1} : Set (Fin nE)), p e := by
    rintro p hp hp' e (rfl | rfl)
    exacts [hp, hp']
  obtain ⟨δ₀, hδ₀, h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (hκ.eventually_exists_graph hr hint
    (N := {h₁.1, h₂.1}) (b := fun e => if e = h₁.1 then h₁.2 else h₂.2)
    (j := fun e => if e = h₁.1 then i₁ else i₂) hcard
    (key (by simpa using hf.ends_left) (by simpa [hne.symm] using hf.ends_right))
    (key (by simpa using hf.left) (by simpa [hne.symm] using hf.right))
    (key (by simpa using hi₁) (by simpa [hne.symm] using hi₂)))
  refine ⟨δ₀, hδ₀, fun δ hδ hδ' B hB hBρ hBi hB₃ hBe hBv => ?_⟩
  have hBs : ∀ e ∉ ({h₁.1, h₂.1} : Set (Fin nE)), B ∩ edgeStrip G e = {x | ∃ c,
      G.ends e c = G.ends h₃.1 h₃.2 ∧ ∃ s ∈ Icc (-1 : ℝ) 1,
        G.strip e (if c then 1 else 0, s) = x} := fun e he => by
    simp only [mem_insert_iff, mem_singleton_iff, not_or] at he
    by_cases h3 : e = h₃.1
    · subst h3
      rw [hB₃]
      refine Subset.antisymm (fun x hx => ⟨h₃.2, rfl, hx⟩) ?_
      rintro x ⟨c, hc, hx⟩
      rcases Bool.eq_or_eq_not c h₃.2 with rfl | rfl
      exacts [hx, (hf.ends_ne_ends hc.symm).elim]
    · rw [(hBe e he.1 he.2 h3).inter_eq]
      refine (eq_empty_of_forall_notMem ?_).symm
      rintro x ⟨c, hc, -⟩
      exact (hf.ends_ne_of_ne he.1 he.2 h3 c).1 hc
  obtain ⟨G', h1, h2, h3, h4, h5, h6⟩ := h ⟨hδ, hδ'⟩ B hB hBρ
    (key (by simpa using hBi i₁ (Or.inl rfl)) (by simpa [hne.symm] using hBi i₂ (Or.inr rfl)))
    hBs hBv
  exact ⟨G', ⟨h1, fun e he he' => h2 e (by simp [he, he']), by simpa using h3 h₁.1 (by simp),
    by simpa [hne.symm] using h3 h₂.1 (by simp), h4, h5⟩, h6⟩

end FurtherTheorems.GraphLikeBasis
