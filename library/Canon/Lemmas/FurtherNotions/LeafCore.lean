/-
The oriented cores of the leaves of a graph clasper in space, in two atlases of star charts.
-/
import Canon.Lemmas.FurtherTheory.ClasperOrientation.Atlases
import Canon.Lemmas.Knot.LoopLinking

/-!
# The oriented cores of the leaves of a graph clasper

The star chart of a leaf orients its core.  In another atlas of the same surface the core has the
same linking integral with every closed curve off the leaf, or the opposite one if the chart is
turned over.  For a Y-graph without twists all charts are turned over or none is, and the slots of
the node are reflected in the first case and rotated in the second.

## Main definitions and results

* `FurtherNotions.leafCore χ l`: the core of the leaf `l`, oriented by its star chart.
* `FurtherNotions.linkingIntegral_leafCore`: the linking integral of a core in a second atlas.
* `FurtherNotions.exists_slot_order`: the slots and the cores of a Y-graph in two atlases.
-/

open Set Function Metric
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions

open Clasper

variable {nl nd nn ne : ℕ} {o : Manifold.Orientation (𝓡 3) (EuclideanSpace ℝ (Fin 3))}
  {γ γ' : Set (EuclideanSpace ℝ (Fin 3))} {leaf : Fin nl → Set (EuclideanSpace ℝ (Fin 3))}
  {diskLeaf : Fin nd → Set (EuclideanSpace ℝ (Fin 3))}
  {node : Fin nn → Set (EuclideanSpace ℝ (Fin 3))} {edge : Fin ne → Set (EuclideanSpace ℝ (Fin 3))}
  {ends ends' : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool} {twist twist' : Fin ne → Bool}
  {χ χ' : Fin nl ⊕ Fin nd ⊕ Fin nn → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}

/-- The core of a leaf, oriented by its star chart. -/
def leafCore (χ : Fin nl ⊕ Fin nd ⊕ Fin nn → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)) (l : Fin nl)
    (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  χ (Sum.inl l) (0, Complex.exp (t * Complex.I))

/-- The points `(0, z)` with `z` on the unit circle lie in the standard annulus. -/
theorem mk_zero_mem_stdAnnulus {z : ℂ} (hz : ‖z‖ = 1) : ((0 : ℝ), z) ∈ stdAnnulus :=
  (mem_stdPiece_iff (Sum.inl 0 : Fin 1 ⊕ Fin 0 ⊕ Fin 0) (0, z)).2
    ⟨rfl, interior_subset (mem_interior_piecePlane_of_norm_eq_one hz _)⟩

/-- The oriented core of a leaf of a clasper with an atlas is a smooth curve. -/
theorem contDiff_leafCore (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ)
    (l : Fin nl) : ContDiff ℝ ∞ (leafCore χ l) := by
  rw [← contMDiff_iff_contDiff]
  refine (h.1 (Sum.inl l)).comp_contMDiff (f := fun t : ℝ => ((0 : ℝ), Complex.exp (t * Complex.I)))
    ?_ fun t => stdPiece_subset_chartDomain (Sum.inl l)
      (mk_zero_mem_stdAnnulus (Complex.norm_exp_ofReal_mul_I t))
  exact (contDiff_const.prodMk
    ((Complex.ofRealCLM.contDiff.mul contDiff_const).cexp)).contMDiff

/-- The oriented core of a leaf is a closed curve, of period `2π`. -/
theorem periodic_leafCore (χ : Fin nl ⊕ Fin nd ⊕ Fin nn → ℝ × ℂ → EuclideanSpace ℝ (Fin 3))
    (l : Fin nl) : Periodic (leafCore χ l) (2 * Real.pi) := fun t => by
  simp [leafCore, add_mul, Complex.exp_add]

/-- The oriented core of a leaf runs in the leaf. -/
theorem leafCore_mem (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ)
    (l : Fin nl) (t : ℝ) : leafCore χ l t ∈ leaf l := by
  rw [h.2.2.1 l]
  exact mem_image_of_mem _ (mk_zero_mem_stdAnnulus (Complex.norm_exp_ofReal_mul_I t))

/-- The core of a leaf does not meet the other leaves. -/
theorem leafCore_notMem_leaf (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ)
    {l l' : Fin nl} (hl : l' ≠ l) (t : ℝ) : leafCore χ l t ∉ leaf l' := fun hm => by
  have hp := mk_zero_mem_coreDomain (c := (Sum.inl l : Fin nl ⊕ Fin nd ⊕ Fin nn)) (interior_subset
    (mem_interior_piecePlane_of_norm_eq_one (Complex.norm_exp_ofReal_mul_I t) _))
  exact hl (Sum.inl_injective ((h.chart_mem_piece_iff hp (Sum.inl l')).1 hm).1)

/-- The core of a leaf does not meet the bands. -/
theorem leafCore_notMem_edge (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ)
    (l : Fin nl) (e : Fin ne) (t : ℝ) : leafCore χ l t ∉ edge e := fun hm => by
  obtain ⟨x, -, -, z, hz, hp⟩ := (h.chart_mem_edge_iff (stdPiece_subset_chartDomain (Sum.inl l)
    (mk_zero_mem_stdAnnulus (Complex.norm_exp_ofReal_mul_I t))) e).1 hm
  have hn := congrArg (fun p : ℝ × ℂ => ‖p.2‖) hp
  simp only [Complex.norm_exp_ofReal_mul_I, slotRot, norm_mul, norm_slotDir, one_mul,
    bandShift] at hn
  have h1 := Complex.re_le_norm (z + 13 / 5)
  rw [← hn] at h1
  have h2 : (z + 13 / 5).re = z.re + 13 / 5 := by norm_num [Complex.add_re]
  linarith [(abs_le.1 hz.1).1]

/-- The core of a leaf as a map of the circle to the complement of a curve off the leaf. -/
theorem exists_leafLoop (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ)
    {l : Fin nl} {K : ℝ → EuclideanSpace ℝ (Fin 3)} (hne : ∀ u, K u ∉ leaf l) :
    ∃ ℓ : C(Circle, ↥(range K)ᶜ), ∀ z : Circle, (ℓ z).1 = χ (Sum.inl l) (0, (z : ℂ)) := by
  have hmem : ∀ z : Circle, ((0 : ℝ), (z : ℂ)) ∈ stdAnnulus := fun z =>
    mk_zero_mem_stdAnnulus (Circle.norm_coe z)
  have hoff : ∀ z : Circle, χ (Sum.inl l) (0, (z : ℂ)) ∈ (range K)ᶜ := fun z => by
    rintro ⟨u, hu⟩
    exact hne u (by rw [hu, h.2.2.1 l]; exact mem_image_of_mem _ (hmem z))
  exact ⟨⟨fun z => ⟨_, hoff z⟩, ((h.1 (Sum.inl l)).continuousOn.comp_continuous
    (f := fun z : Circle => ((0 : ℝ), (z : ℂ))) (by fun_prop)
    fun z => stdPiece_subset_chartDomain (Sum.inl l) (hmem z)).subtype_mk hoff⟩, fun _ => rfl⟩

/-- The cores of a leaf in two aligned atlases have the same linking integral with every closed
curve off the leaf. -/
theorem linkingIntegral_leafCore_of_aligned
    (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ)
    (h' : IsAtlas o γ' leaf diskLeaf node edge ends' twist' χ') {l : Fin nl}
    (hal : Aligned χ χ' (Sum.inl l)) {K : ℝ → EuclideanSpace ℝ (Fin 3)} (hK : ContDiff ℝ 1 K)
    (hp : Periodic K (2 * Real.pi)) (hne : ∀ u, K u ∉ leaf l) :
    Knot.linkingIntegral K (leafCore χ l) = Knot.linkingIntegral K (leafCore χ' l) := by
  classical
  obtain ⟨a, ha⟩ := exists_leafLoop h hne
  obtain ⟨b, hb⟩ := exists_leafLoop h' hne
  let j : EuclideanSpace ℝ (Fin 3) → ↥(range K)ᶜ := fun x =>
    if hx : x ∈ (range K)ᶜ then ⟨x, hx⟩ else a 1
  have hj : ∀ x (hx : x ∈ (range K)ᶜ), j x = ⟨x, hx⟩ := fun x hx => dif_pos hx
  have hmem : ∀ z : ℂ, z ∈ discPlane \ ball 0 (1 / 2) → ((0 : ℝ), z) ∈ stdAnnulus := fun z hz =>
    (mem_stdPiece_iff (Sum.inl l : Fin nl ⊕ Fin nd ⊕ Fin nn) (0, z)).2 ⟨rfl, hz⟩
  have hoff : ∀ z : ℂ, z ∈ discPlane \ ball 0 (1 / 2) →
      χ (Sum.inl l) (0, z) ∈ (range K)ᶜ := fun z hz => by
    rintro ⟨u, hu⟩
    exact hne u (by rw [hu, h.2.2.1 l]; exact mem_image_of_mem _ (hmem z hz))
  have hab : a.Homotopic b := by
    refine FurtherTheory.homotopic_core_of_aligned hal (j := j) ?_ (fun z => ?_) fun z => ?_
    · rw [continuousOn_iff_continuous_domRestrict]
      have e : (discPlane \ ball 0 (1 / 2)).domRestrict (fun z => j (χ (Sum.inl l) (0, z))) =
          fun z => ⟨χ (Sum.inl l) (0, z.1), hoff z.1 z.2⟩ := funext fun z => hj _ (hoff z.1 z.2)
      rw [e]
      refine Continuous.subtype_mk ((h.1 (Sum.inl l)).continuousOn.comp_continuous
        (f := fun z : ↥(discPlane \ ball 0 (1 / 2)) => ((0 : ℝ), (z : ℂ))) (by fun_prop)
        fun z => stdPiece_subset_chartDomain (Sum.inl l) (hmem z.1 z.2)) _
    · have := (a z).2
      rw [← ha z, hj _ this]
    · have := (b z).2
      rw [← hb z, hj _ this]
  have hne1 : ∀ u t, K u ≠ leafCore χ l t := fun u t e => hne u (e ▸ leafCore_mem h l t)
  have hne2 : ∀ u t, K u ≠ leafCore χ' l t := fun u t e => hne u (e ▸ leafCore_mem h' l t)
  rw [← Knot.loopLinking_mul_eq_linkingIntegral hK hp ((contDiff_leafCore h l).of_le (by simp))
      hne1 a fun s => by rw [ha, leafCore, Circle.coe_exp],
    ← Knot.loopLinking_mul_eq_linkingIntegral hK hp ((contDiff_leafCore h' l).of_le (by simp))
      hne2 b fun s => by rw [hb, leafCore, Circle.coe_exp],
    Knot.loopLinking_eq_of_homotopic hK hp hab]

/-- The cores of a leaf in two atlases, of which the second is aligned after turning some charts
over, have the same linking integral with a closed curve off the leaf, up to a sign which tells
whether the chart of the leaf is turned over. -/
theorem linkingIntegral_leafCore
    (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ)
    (h' : IsAtlas o γ' leaf diskLeaf node edge ends' twist' χ') {l : Fin nl}
    {T : Fin nl ⊕ Fin nd ⊕ Fin nn → Bool} {r : Fin nn → Fin 3}
    (hal : Aligned χ (fun c => (χ' c ∘ turn (T c)) ∘ slotRot (rotateAt r c)) (Sum.inl l))
    {K : ℝ → EuclideanSpace ℝ (Fin 3)} (hK : ContDiff ℝ 1 K)
    (hp : Periodic K (2 * Real.pi)) (hne : ∀ u, K u ∉ leaf l) :
    Knot.linkingIntegral K (leafCore χ' l) =
      (if T (Sum.inl l) then -1 else 1) * Knot.linkingIntegral K (leafCore χ l) := by
  rw [linkingIntegral_leafCore_of_aligned h ((h'.turn T).rotate r) hal hK hp hne]
  have e : leafCore (fun c => (χ' c ∘ turn (T c)) ∘ slotRot (rotateAt r c)) l =
      fun t => leafCore χ' l (if T (Sum.inl l) then -t else t) := funext fun t => by
    simp only [leafCore, comp_apply, show rotateAt r (Sum.inl l) = 0 from rfl, slotRot_zero]
    cases T (Sum.inl l)
    · rfl
    · simp [turn, turnOver, ← Complex.exp_conj]
  rw [e]
  cases T (Sum.inl l)
  · simp
  · simp [Knot.linkingIntegral_comp_neg_right K (periodic_leafCore χ' l)]

/-- **The order of the leaves of a Y-graph.**  Two atlases of one Y-graph without twists differ by
a rotation of the slots of the node, or else by a reflection of the slots which reverses the cores
of all leaves. -/
theorem exists_slot_order
    {G : GraphClasper o (∅ : Set (EuclideanSpace ℝ (Fin 3)))} (hG : 0 < G.numNodes)
    {ends ends' : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes × Fin 3 ≃
      Fin G.numEdges × Bool}
    {χ χ' : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes → ℝ × ℂ →
      EuclideanSpace ℝ (Fin 3)}
    (h : IsAtlas o ∅ G.leaf G.diskLeaf G.node G.edge ends (fun _ => false) χ)
    (h' : IsAtlas o ∅ G.leaf G.diskLeaf G.node G.edge ends' (fun _ => false) χ')
    {leafAt leafAt' : Fin 3 → Fin G.numLeaves} (hb' : Bijective leafAt')
    (hl : ∀ i n, (ends (Sum.inl (leafAt i))).1 = (ends (Sum.inr (Sum.inr (n, i)))).1)
    (hl' : ∀ i n, (ends' (Sum.inl (leafAt' i))).1 = (ends' (Sum.inr (Sum.inr (n, i)))).1) :
    ∃ (b : Bool) (r : Fin 3), (∀ i, leafAt' (if b then -(r + i) else r + i) = leafAt i) ∧
      ∀ (l : Fin G.numLeaves) (K : ℝ → EuclideanSpace ℝ (Fin 3)), ContDiff ℝ 1 K →
        Periodic K (2 * Real.pi) → (∀ u, K u ∉ G.leaf l) →
          Knot.linkingIntegral K (leafCore χ' l) =
            (if b then -1 else 1) * Knot.linkingIntegral K (leafCore χ l) := by
  obtain ⟨T, r, hal, he, htw⟩ := FurtherTheory.exists_aligned_turn h h'
  let u : Fin G.numNodes := ⟨0, hG⟩
  have hT : ∀ i, T (Sum.inl (leafAt' i)) = T (Sum.inr (Sum.inr u)) := fun i => by
    have := turnTwist_eq ends' (fun _ => false) T (x := Sum.inl (leafAt' i))
      (y := Sum.inr (Sum.inr (u, i))) (by simp) (hl' i u)
    rw [congrFun htw] at this
    simpa [endConstituent] using this.symm
  refine ⟨T (Sum.inr (Sum.inr u)), r u, fun i => ?_, fun l K hK hp hne => ?_⟩
  · set k : Fin 3 := if T (Sum.inr (Sum.inr u)) then -(r u + i) else r u + i with hk
    have h1 : (ends' (Sum.inr (Sum.inr (u, k)))).1 = (ends (Sum.inr (Sum.inr (u, i)))).1 :=
      he (Sum.inr (Sum.inr (u, i)))
    have h2 : (ends' (Sum.inl (leafAt i))).1 = (ends (Sum.inl (leafAt i))).1 :=
      he (Sum.inl (leafAt i))
    have h3 : (ends' (Sum.inl (leafAt i))).1 = (ends' (Sum.inr (Sum.inr (u, k)))).1 := by
      rw [h1, h2, hl i u]
    have hne : ∀ l, (ends' (Sum.inl l)).1 = (ends' (Sum.inr (Sum.inr (u, k)))).1 →
        (ends' (Sum.inl l)).2 = !(ends' (Sum.inr (Sum.inr (u, k)))).2 := fun l hl =>
      Bool.eq_not_of_ne fun e => by simpa using ends'.injective (Prod.ext hl e)
    have := ends'.injective (Prod.ext ((hl' k u).trans h3.symm)
      ((hne _ (hl' k u)).trans (hne _ h3).symm))
    simpa using this
  · obtain ⟨i, rfl⟩ := hb'.2 l
    rw [linkingIntegral_leafCore h h' (hal _) hK hp hne, hT]

end FurtherNotions
