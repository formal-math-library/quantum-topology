/-
Null claspers by the loops in their leaves.
-/
import Canon.Lemmas.Checks.Clasper.NullHomologousLeaves
import Canon.Lemmas.Clasper.DiskLeafRetract
import Canon.Lemmas.FurtherTheory.NullMove.ChartLoop
import Canon.Lemmas.Skein.LoopClassMap

/-!
# Loops in the leaves of a null clasper

The leaves of a clasper are annuli, so every loop in a leaf runs along a circle round its hole.  A
clasper is thus null for a knot when all loops in its leaves are null-homologous in the complement
of the knot, and this does not depend on an atlas.

## Main results

* `FurtherNotions.NullFission.loopClass_eq_zero_of_mem_leaf`: loops in one leaf.
* `FurtherNotions.NullFission.isNullClasper_iff_forall_mem_leaf`
-/

open scoped Manifold ContDiff
open Set Clasper StatementNotions.NullType

noncomputable section

namespace FurtherNotions.NullFission

/-- The point of the standard annulus on the way from `ζ` to the point of norm `r` in its
direction. -/
theorem mem_stdAnnulus_slide {ζ : ℂ} (hζ : ((0 : ℝ), ζ) ∈ stdAnnulus) {r s : ℝ}
    (hr : r ∈ Icc (1 / 2 : ℝ) 2) (hs : s ∈ Icc (0 : ℝ) 1) :
    ((0 : ℝ), ((1 - s + s * (r / ‖ζ‖) : ℝ) : ℂ) * ζ) ∈ stdAnnulus := by
  obtain ⟨⟨-, h1, h2⟩, h3⟩ := hζ
  have h3' : 1 / 2 ≤ ‖ζ‖ := h3
  have h0 : 0 < ‖ζ‖ := by linarith
  have hn : ‖((1 - s + s * (r / ‖ζ‖) : ℝ) : ℂ) * ζ‖ = (1 - s) * ‖ζ‖ + s * r := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by
      have := div_nonneg (by linarith [hr.1] : (0 : ℝ) ≤ r) h0.le
      nlinarith [hs.1, hs.2])]
    field_simp
  refine ⟨⟨rfl, ?_, fun k => ?_⟩, ?_⟩
  · show ‖_‖ ≤ _
    rw [hn]
    nlinarith [hs.1, hs.2, hr.2, (show ‖ζ‖ ≤ 29 / 10 from h1)]
  · have hk := h2 k
    have hk' : ((starRingEnd ℂ) (slotDir k) * ζ).re ≤ ‖ζ‖ := (Complex.re_le_norm _).trans (by
      rw [norm_mul, RCLike.norm_conj, norm_slotDir, one_mul])
    show ((starRingEnd ℂ) (slotDir k) * (((1 - s + s * (r / ‖ζ‖) : ℝ) : ℂ) * ζ)).re ≤ 2
    rw [mul_left_comm, Complex.re_ofReal_mul]
    have e : (1 - s + s * (r / ‖ζ‖)) * ((starRingEnd ℂ) (slotDir k) * ζ).re =
        (1 - s) * ((starRingEnd ℂ) (slotDir k) * ζ).re +
          s * r * (((starRingEnd ℂ) (slotDir k) * ζ).re / ‖ζ‖) := by ring
    have hd : ((starRingEnd ℂ) (slotDir k) * ζ).re / ‖ζ‖ ≤ 1 := (div_le_one h0).2 hk'
    rw [e]
    have h5 : s * r * (((starRingEnd ℂ) (slotDir k) * ζ).re / ‖ζ‖) ≤ s * r * 1 :=
      mul_le_mul_of_nonneg_left hd (mul_nonneg hs.1 (by linarith [hr.1]))
    nlinarith [hs.1, hs.2, hr.2, (show ((starRingEnd ℂ) (slotDir k) * ζ).re ≤ 2 from hk)]
  · show _ ≤ ‖_‖
    rw [hn]
    nlinarith [hs.1, hs.2, hr.1]

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {γ : Set M} {nl nd nn ne : ℕ}
  {leaf : Fin nl → Set M} {diskLeaf : Fin nd → Set M} {node : Fin nn → Set M}
  {edge : Fin ne → Set M} {ends : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool}
  {twist : Fin ne → Bool} {χ : Fin nl ⊕ Fin nd ⊕ Fin nn → ℝ × ℂ → M}

/-- The circles round the hole of the standard annulus lie in it. -/
theorem mem_stdAnnulus_of_norm {w : ℂ} (h : ‖w‖ ∈ Icc (1 / 2 : ℝ) 2) :
    ((0 : ℝ), w) ∈ stdAnnulus := by
  refine ⟨⟨rfl, h.2.trans (by norm_num), fun k => ?_⟩, h.1⟩
  refine (Complex.re_le_norm _).trans ?_
  rw [norm_mul, RCLike.norm_conj, norm_slotDir, one_mul]
  exact h.2

omit [T2Space M] in
/-- A circle round the hole of a leaf as a loop in a subspace around the leaf. -/
theorem exists_leafLoop (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ) (l : Fin nl)
    {X : TopologicalSpace.Opens M} (hX : leaf l ⊆ X) {r : ℝ} (hr : r ∈ Icc (1 / 2 : ℝ) 2) :
    ∃ c : C(Circle, X), ∀ z : Circle, (c z : M) = χ (.inl l) (0, (r : ℂ) * z) := by
  have hm : ∀ z : Circle, ((0 : ℝ), (r : ℂ) * z) ∈ stdAnnulus := fun z =>
    mem_stdAnnulus_of_norm (by
      rwa [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (by linarith [hr.1])])
  exact ⟨⟨fun z => ⟨_, hX (h.2.2.1 l ▸ mem_image_of_mem _ (hm z))⟩,
    (((h.1 (.inl l)).continuousOn.mono (stdPiece_subset_chartDomain (.inl l))).comp_continuous
      (by fun_prop) hm).subtype_mk _⟩, fun z => rfl⟩

/-- **Loops in a leaf** have class zero in a subspace around it if a circle round its hole has. -/
theorem loopClass_eq_zero_of_mem_leaf (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ)
    (l : Fin nl) {X : TopologicalSpace.Opens M} (hX : leaf l ⊆ X) {r : ℝ}
    (hr : r ∈ Icc (1 / 2 : ℝ) 2) {c : C(Circle, X)}
    (hc : ∀ z : Circle, (c z : M) = χ (.inl l) (0, (r : ℂ) * z)) (h0 : loopClass ℤ c = 0)
    {g : C(Circle, X)} (hg : ∀ z, (g z : M) ∈ leaf l) : loopClass ℤ g = 0 := by
  have hcont : ContinuousOn (χ (.inl l)) stdAnnulus :=
    (h.1 (.inl l)).continuousOn.mono (stdPiece_subset_chartDomain (.inl l))
  have : CompactSpace stdAnnulus := isCompact_iff_compactSpace.1 isCompact_stdAnnulus
  have he : Topology.IsClosedEmbedding (stdAnnulus.domRestrict (χ (.inl l))) :=
    hcont.domRestrict.isClosedEmbedding (h.injOn_stdPiece (.inl l)).injective
  have hlift : ∀ z, ∃ a : stdAnnulus, χ (.inl l) a = g z := fun z => by
    obtain ⟨a, ha, e⟩ := (h.2.2.1 l ▸ hg z : (g z : M) ∈ χ (.inl l) '' stdAnnulus)
    exact ⟨⟨a, ha⟩, e⟩
  choose a ha using hlift
  have hac : Continuous a := he.isInducing.continuous_iff.2
    ((continuous_subtype_val.comp g.continuous).congr fun z => (ha z).symm)
  -- the loop in the plane of the leaf
  obtain ⟨w, hwc, hw⟩ : ∃ w : Circle → ℂ, Continuous w ∧ ∀ z, ((0 : ℝ), w z) = a z :=
    ⟨fun z => (a z : ℝ × ℂ).2, by fun_prop, fun z => Prod.ext (a z).2.1.1.symm rfl⟩
  have hwA : ∀ z, ((0 : ℝ), w z) ∈ stdAnnulus := fun z => hw z ▸ (a z).2
  have hn : ∀ z, ‖w z‖ ≠ 0 := fun z => ((by norm_num : (0 : ℝ) < 1 / 2).trans_le (hwA z).2).ne'
  let u : C(Circle, Circle) := ⟨fun z => ⟨w z / (‖w z‖ : ℂ), mem_sphere_zero_iff_norm.2 (by
    rw [norm_div, Complex.norm_real, norm_norm, div_self (hn z)])⟩,
    (hwc.div (by fun_prop) fun z => Complex.ofReal_ne_zero.2 (hn z)).subtype_mk _⟩
  let k : unitInterval × Circle → ℂ := fun p =>
    ((1 - (p.1 : ℝ) + (p.1 : ℝ) * (r / ‖w p.2‖) : ℝ) : ℂ) * w p.2
  have hk : ∀ p, ((0 : ℝ), k p) ∈ stdAnnulus := fun p => mem_stdAnnulus_slide (hwA p.2) hr p.1.2
  have hkc : Continuous k := by
    have : Continuous fun p : unitInterval × Circle => r / ‖w p.2‖ :=
      continuous_const.div (by fun_prop) fun p => hn p.2
    fun_prop
  have hkX : ∀ p, χ (.inl l) (0, k p) ∈ X := fun p => hX (by
    rw [h.2.2.1 l]
    exact mem_image_of_mem _ (hk p))
  have H : g.Homotopic (c.comp u) := ⟨{
    toFun := fun p => ⟨χ (.inl l) (0, k p), hkX p⟩
    continuous_toFun := (hcont.comp_continuous (by fun_prop) hk).subtype_mk _
    map_zero_left := fun z => Subtype.ext ((congrArg (χ (.inl l)) (by simp [k, hw])).trans (ha z))
    map_one_left := fun z => Subtype.ext (Eq.trans (congrArg (χ (.inl l)) (by
      rw [show (u z : ℂ) = w z / (‖w z‖ : ℂ) from rfl]
      simp [k, div_mul_eq_mul_div, mul_div_assoc])) (hc (u z)).symm) }⟩
  exact (loopClass_eq_of_homotopic H).trans (loopClass_comp_eq_zero h0 u)

/-- **Null claspers by loops in the leaves**: an allowable clasper with a node is null for `K`
exactly when every loop in each of its leaves is null-homologous in the complement of `K`. -/
theorem isNullClasper_iff_forall_mem_leaf {K : Knot.Link (𝓡 3) M 1}
    [PathConnectedSpace K.complement] {G : GraphClasper o K.carrier} :
    G.IsNullClasper K ↔ G.IsAllowable ∧ 0 < G.numNodes ∧
      ∀ (l : Fin G.numLeaves) (g : C(Circle, K.complement)), (∀ z, (g z : M) ∈ G.leaf l) →
        loopClass ℤ g = 0 := by
  rw [Checks.isNullClasper_iff_loopClass_eq_zero]
  refine and_congr_right' (and_congr_right' ⟨fun h l g hg => ?_, fun h ends twist χ hχ l g hg =>
    h l g fun z => ?_⟩)
  · obtain ⟨ends, twist, χ, hχ⟩ := G.exists_atlas'
    have hK : G.leaf l ⊆ K.complement := fun y hy => by
      refine (Knot.Link.mem_complement K y).2 fun i t e => ?_
      obtain ⟨p, hp, rfl⟩ := (hχ.2.2.1 l ▸ hy : y ∈ χ (.inl l) '' stdAnnulus)
      exact hχ.2.2.2.2.2.2.2.1 l p ⟨stdDisc_subset_diskLeafDomain hp.1,
        (by norm_num : (2 / 5 : ℝ) < 1 / 2).trans_le hp.2⟩ (mem_iUnion.2 ⟨i, t, e⟩)
    have hr : (3 / 4 : ℝ) ∈ Icc (1 / 2 : ℝ) 2 := by norm_num
    obtain ⟨c, hc⟩ := exists_leafLoop hχ l hK hr
    refine loopClass_eq_zero_of_mem_leaf hχ l hK hr hc (h ends twist χ hχ l c fun t => ?_) hg
    rw [hc, leafCircle, Circle.coe_exp]
    norm_num
  · rw [hχ.2.2.1 l, ← Circle.exp_arg z, hg]
    exact mem_image_of_mem _ (FurtherTheory.NullMove.core_mem_stdAnnulus _)

end FurtherNotions.NullFission

end
