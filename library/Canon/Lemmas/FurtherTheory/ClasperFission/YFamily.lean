/-
Disjoint Y-graphs from maps of annuli and discs.
-/
import Canon.Lemmas.Clasper.RootedSlab.NodeChart
import Canon.Lemmas.FurtherTheory.ClasperFusion.DiagramClasper
import Canon.Lemmas.FurtherTheory.ClasperFusion.FusedCharts
import Canon.Lemmas.FurtherTheory.ClasperFusion.SurfaceStars
import Canon.Manifold3.FiniteType

/-!
# Families of Y-graphs

Maps of annuli with a band and of discs, three annuli for each disc, whose bands end at the slots of
the discs, are those of a family of disjoint Y-graphs.

## Main definitions and results

* `FurtherTheory.ClasperFission.IsYSurface`: the maps fit together.
* `FurtherTheory.ClasperFission.IsYSurface.exists_family`: the Y-graphs.
-/

open Set Filter Topology Clasper FurtherTheory.HomologyCylinders FurtherTheory.ClasperFusion
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.ClasperFission

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {V : Type*}

/-- The maps `L` of annuli with a band and `N` of discs are embeddings with disjoint images, except
that the band of the annulus `x = (v, i)` ends at the slot `i` of the disc `v`, after a half twist
if `twist x` is true. -/
structure IsYSurface (o : Manifold.Orientation (𝓡 3) M) (twist : V × Fin 3 → Bool)
    (L : V × Fin 3 → ℝ × ℂ → M) (N : V → ℝ × ℂ → M) : Prop where
  leaf_pos : ∀ x, ∀ p ∈ stdAnnulus ∪ stdBand, ∀ᶠ q in 𝓝 p, PosAt o (L x) q
  node_pos : ∀ v, ∀ p ∈ nodeDomain, PosAt o (N v) p
  band : ∀ x, ∀ p ∈ stdOverlap, 63 / 20 ≤ p.2.re →
    L x p = N x.1 (slotRot x.2 (stdFlip (twist x) p))
  leaf_eq : ∀ x y, ∀ p ∈ stdAnnulus ∪ stdBand, ∀ q ∈ stdAnnulus ∪ stdBand,
    L x p = L y q → x = y ∧ p = q
  node_eq : ∀ v w, ∀ p ∈ stdDisc, ∀ q ∈ stdDisc, N v p = N w q → v = w ∧ p = q
  leaf_node : ∀ x v, ∀ p ∈ stdAnnulus ∪ stdBand, ∀ q ∈ stdDisc, L x p = N v q →
    v = x.1 ∧ p ∈ stdBand ∧ p.2.re = 16 / 5 ∧ q = slotRot x.2 (stdFlip (twist x) p)

/-- The edges of a Y-graph. -/
def yEnds : Fin 3 ⊕ Fin 1 × Fin 3 ≃ Fin 3 × Bool where
  toFun := Sum.elim (fun i => (i, false)) fun z => (z.2, true)
  invFun z := if z.2 then .inr (0, z.1) else .inl z.1
  left_inv x := by
    rcases x with i | ⟨u, i⟩
    · rfl
    · exact congrArg (fun u => Sum.inr (u, i)) (Subsingleton.elim 0 u)
  right_inv z := by
    rcases z with ⟨i, b⟩
    cases b <;> rfl

/-- The charts of one Y-graph. -/
def yChart (L : V × Fin 3 → ℝ × ℂ → M) (N : V → ℝ × ℂ → M) (v : V) : Fin 3 ⊕ Fin 1 → ℝ × ℂ → M :=
  Sum.elim (fun i => L (v, i)) fun _ => spliceNode (N v) fun k => L (v, k) ∘ stdFlip false

variable {o : Manifold.Orientation (𝓡 3) M} {L : V × Fin 3 → ℝ × ℂ → M} {N : V → ℝ × ℂ → M}

theorem stdFlip_cond_mem (b : Bool) {q : ℝ × ℂ} (hq : q ∈ stdBand) :
    (if b then stdFlip false q else q) ∈ stdBand := by
  cases b
  · exact hq
  · exact stdFlip_mem_stdBand false hq

/-- The bands of a Y-graph, seen from their two ends. -/
theorem IsYSurface.yChart_place (h : IsYSurface o (fun _ => false) L N) (v : V)
    (x : Fin 3 ⊕ Fin 1 × Fin 3) {q : ℝ × ℂ} (hq : q ∈ stdOverlap) :
    yChart L N v (placeStar x) (slotRot (placeSlot x) q) =
      L (v, (yEnds x).1) (if (yEnds x).2 then stdFlip false q else q) := by
  rcases x with i | ⟨u, i⟩
  · exact congrArg (L (v, i)) (slotRot_zero q)
  · refine spliceNode_slotRot (N := N v) (β := fun k => L (v, k) ∘ stdFlip false) (k := i)
      (fun hq' => ?_) hq
    show L (v, i) (stdFlip false q) = _
    rw [h.band _ _ (stdOverlap_stdFlip_mem false hq) (by rw [stdFlip_re]; linarith),
      stdFlip_stdFlip]

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
theorem yChart_of_le (v : V) (u : Fin 1) {p : ℝ × ℂ} (hp : ∀ k, (slotRotInv k p).2.re ≤ 81 / 40) :
    yChart L N v (.inr u) p = N v p :=
  spliceNode_of_le (N := N v) (β := fun k => L (v, k) ∘ stdFlip false) hp

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
theorem yChart_disc (v : V) (u : Fin 1) : EqOn (yChart L N v (.inr u)) (N v) stdDisc := fun p hp =>
  yChart_of_le v u fun k => (hp.2.2 k : (slotRotInv k p).2.re ≤ 2).trans (by norm_num)

/-- **The charts of a Y-graph fit together.** -/
theorem IsYSurface.isSurfaceAtlas (h : IsYSurface o (fun _ => false) L N) (v : V) :
    IsSurfaceAtlas o yEnds (yChart L N v) := by
  have hsub := stdBand_subset_stdOverlap
  have hpl : ∀ x, ∀ q ∈ stdBand, yChart L N v (placeStar x) (slotRot (placeSlot x) q) =
      L (v, (yEnds x).1) (if (yEnds x).2 then stdFlip false q else q) := fun x q hq =>
    h.yChart_place v x (hsub hq)
  refine .of_pieces ?_ (fun x y hne hxy q hq => ?_) ?_ (fun x p hp q hq e => ?_)
    (fun x y p hp q hq e => ?_) fun c x p hp q hq e => ?_
  · rintro (i | u) p (hp | hp)
    · exact h.leaf_pos (v, i) p (.inl hp)
    · obtain ⟨x, hx, q, hq, rfl⟩ := mem_iUnion₂.1 hp
      rcases x with l' | y
      · show ∀ᶠ q in 𝓝 (slotRot 0 q), _
        rw [slotRot_zero]
        exact h.leaf_pos (v, i) q (.inr hq)
      · exact absurd hx (by simp [placeStar])
    · have hk : ∀ᶠ q in 𝓝 p, ∀ k, (slotRotInv k q).2.re < 81 / 40 := by
        rw [eventually_all]
        intro k
        have h1 : (slotRotInv k p).2.re ≤ 2 := hp.2.2 k
        exact ((Complex.continuous_re.comp continuous_snd).continuousAt.comp
          (smoothPosAt_slotRotInv k p).continuousAt).eventually_lt_const
          (show ((Complex.re ∘ Prod.snd) ∘ slotRotInv k) p < 81 / 40 by
            simp only [Function.comp_apply]
            linarith)
      filter_upwards [hk.eventually_nhds,
        isOpen_nodeDomain.mem_nhds (stdDisc_subset_nodeDomain hp)] with q h1 h2
      exact (h.node_pos v q h2).congr
        (h1.mono fun z hz => (yChart_of_le v u fun k => (hz k).le).symm)
    · obtain ⟨x, hx, q, hq, rfl⟩ := mem_iUnion₂.1 hp
      rcases x with l' | y
      · exact absurd hx (by simp [placeStar])
      · have ht : Tendsto (slotRotInv y.2) (𝓝 (slotRot y.2 q)) (𝓝 q) := by
          have := (smoothPosAt_slotRotInv y.2 (slotRot y.2 q)).continuousAt.tendsto
          rwa [slotRotInv_slotRot] at this
        filter_upwards [ht.eventually ((smoothPosAt_stdFlip q).continuousAt.eventually
            (h.leaf_pos (v, y.2) _ (.inr (stdFlip_mem_stdBand false hq)))),
          (ht.eventually (isOpen_stdOverlap.mem_nhds (hsub hq))).eventually_nhds] with z h1 h2
        refine ((h1.comp (smoothPosAt_stdFlip _)).comp (smoothPosAt_slotRotInv y.2 z)).congr
          (h2.mono fun w hw => ?_)
        exact ((congrArg (yChart L N v (.inr u)) (slotRot_slotRotInv y.2 w)).symm.trans
          (h.yChart_place v (.inr (u, y.2)) hw)).symm
  · -- the bands agree
    have he : (yEnds x).2 ≠ (yEnds y).2 := fun he => hne (yEnds.injective (Prod.ext hxy he))
    filter_upwards [isOpen_stdOverlap.mem_nhds (hsub hq)] with p hp
    rw [h.yChart_place v x hp, h.yChart_place v y (stdOverlap_stdFlip_mem false hp), hxy]
    revert he
    cases (yEnds x).2 <;> cases (yEnds y).2 <;> simp [stdFlip_stdFlip]
  · -- the pieces are disjoint and embedded
    have hmix : ∀ i u, ∀ p ∈ stdAnnulus, ∀ q ∈ stdDisc, L (v, i) p ≠ yChart L N v (.inr u) q := by
      intro i u p hp q hq e
      rw [yChart_disc v u hq] at e
      have h1 := (h.leaf_node _ _ p (.inl hp) q hq e).2.2.1
      have h2 : (slotRotInv 0 p).2.re ≤ 2 := hp.1.2.2 0
      rw [← slotRot_zero p, slotRotInv_slotRot] at h2
      linarith
    rintro (i | u) (j | w) p q hp hq e
    · obtain ⟨e1, e2⟩ := h.leaf_eq _ _ p (.inl hp) q (.inl hq) e
      exact ⟨congrArg (fun x : V × Fin 3 => Sum.inl x.2) e1, e2⟩
    · exact absurd e (hmix i w p hp q hq)
    · exact absurd e.symm (hmix j u q hq p hp)
    · rw [yChart_disc v u hp, yChart_disc v w hq] at e
      exact ⟨congrArg _ (Subsingleton.elim u w), (h.node_eq _ _ p hp q hq e).2⟩
  · -- the bands are embedded
    simp only [hpl x p hp, hpl x q hq] at e
    have e1 := (h.leaf_eq _ _ _ (.inr (stdFlip_cond_mem _ hp)) _ (.inr (stdFlip_cond_mem _ hq)) e).2
    revert e1
    cases (yEnds x).2
    · exact id
    · intro e1
      rw [← stdFlip_stdFlip false p, ← stdFlip_stdFlip false q]
      exact congrArg _ e1
  · -- the bands are disjoint
    rw [hpl x p hp, hpl y q hq] at e
    exact congrArg (fun x : V × Fin 3 => x.2)
      (h.leaf_eq _ _ _ (.inr (stdFlip_cond_mem _ hp)) _ (.inr (stdFlip_cond_mem _ hq)) e).1
  · -- a band meets the pieces at its ends only
    rw [hpl x q hq] at e
    have hq' := stdFlip_cond_mem (yEnds x).2 hq
    generalize (if (yEnds x).2 then stdFlip false q else q) = q' at e hq'
    rcases c with i | u
    · obtain ⟨e1, rfl⟩ := h.leaf_eq _ _ p (.inl hp) _ (.inr hq') e
      exact ⟨.inl i, congrArg (fun x : V × Fin 3 => x.2) e1, rfl, p, hq', (slotRot_zero p).symm⟩
    · rw [yChart_disc v u hp] at e
      obtain ⟨-, -, -, e1⟩ := h.leaf_node _ _ _ (.inr hq') p hp e.symm
      exact ⟨.inr (u, (yEnds x).1), rfl, rfl, _, stdFlip_mem_stdBand false hq', e1⟩

/-- The surface of a Y-graph. -/
theorem IsYSurface.iUnion_yChart (h : IsYSurface o (fun _ => false) L N) (v : V) :
    ⋃ c, yChart L N v c '' closedStar c =
      N v '' stdDisc ∪ ⋃ i, L (v, i) '' (stdAnnulus ∪ stdBand) := by
  refine subset_antisymm (iUnion_subset ?_) (union_subset ?_ (iUnion_subset fun i => ?_))
  · rintro c _ ⟨p, hp | hp, rfl⟩
    · rcases c with i | u
      · exact .inr (mem_iUnion.2 ⟨i, p, .inl hp, rfl⟩)
      · exact .inl ⟨p, hp, (yChart_disc v u hp).symm⟩
    · obtain ⟨x, rfl, q, hq, rfl⟩ := mem_iUnion₂.1 hp
      rw [h.yChart_place v x (stdBand_subset_stdOverlap hq)]
      exact .inr (mem_iUnion.2 ⟨(yEnds x).1, _, .inr (stdFlip_cond_mem _ hq), rfl⟩)
  · rintro _ ⟨p, hp, rfl⟩
    exact mem_iUnion.2 ⟨.inr 0, p, .inl hp, yChart_disc v 0 hp⟩
  · rintro _ ⟨p, hp | hp, rfl⟩
    · exact mem_iUnion.2 ⟨.inl i, p, .inl hp, rfl⟩
    · exact mem_iUnion.2 ⟨.inl i, p, .inr (mem_iUnion₂.2 ⟨.inl i, rfl, p, hp, slotRot_zero p⟩), rfl⟩

variable {twist : V × Fin 3 → Bool}

theorem turn_mem_stdBand (b : Bool) {p : ℝ × ℂ} (hp : p ∈ stdBand) : turn b p ∈ stdBand :=
  turn_image_stdBand b ▸ mem_image_of_mem _ hp

theorem turn_mem_stdAnnulus (b : Bool) {p : ℝ × ℂ} (hp : p ∈ stdAnnulus) : turn b p ∈ stdAnnulus :=
  turn_image_stdAnnulus b ▸ mem_image_of_mem _ hp

theorem turn_re (b : Bool) (p : ℝ × ℂ) : (turn b p).2.re = p.2.re := by
  cases b
  · rfl
  · exact Complex.conj_re _

theorem stdFlip_turn (b : Bool) (p : ℝ × ℂ) : stdFlip b (turn b p) = stdFlip false p := by
  rw [stdFlip_eq_turn, turn_turn]

/-- Annuli with half-twisted bands are turned over, so that no band has a half twist. -/
theorem IsYSurface.turn (h : IsYSurface o twist L N) :
    IsYSurface o (fun _ => false) (fun x => L x ∘ Clasper.turn (twist x)) N := by
  have hm : ∀ b, ∀ p ∈ stdAnnulus ∪ stdBand, Clasper.turn b p ∈ stdAnnulus ∪ stdBand := fun b p =>
    Or.imp (turn_mem_stdAnnulus b) (turn_mem_stdBand b)
  refine ⟨fun x p hp => ?_, h.node_pos, fun x p hp hre => ?_, fun x y p hp q hq e => ?_, h.node_eq,
    fun x v p hp q hq e => ?_⟩
  · have hc := (TreeSurgery.smoothPosAt_turn (twist x) p).continuousAt
    filter_upwards [hc.eventually (h.leaf_pos x _ (hm _ p hp))] with q hq
      using hq.comp (TreeSurgery.smoothPosAt_turn _ q)
  · refine (h.band x _ (turn_mem_stdOverlap _ hp) (by rwa [turn_re])).trans ?_
    rw [stdFlip_turn]
  · obtain ⟨rfl, e'⟩ := h.leaf_eq x y _ (hm _ p hp) _ (hm _ q hq) e
    exact ⟨rfl, turn_injective _ e'⟩
  · obtain ⟨h1, h2, h3, h4⟩ := h.leaf_node x v _ (hm _ p hp) q hq e
    refine ⟨h1, ?_, by rwa [turn_re] at h3, by rwa [stdFlip_turn] at h4⟩
    rw [← turn_turn (twist x) p]
    exact turn_mem_stdBand _ h2

/-- Charts that miss the set `γ` form an atlas for it. -/
theorem isAtlas_of_disjoint {γ U : Set M} {nl nn ne : ℕ} {leaf : Fin nl → Set M}
    {diskLeaf : Fin 0 → Set M} {node : Fin nn → Set M} {edge : Fin ne → Set M}
    {ends : Fin nl ⊕ Fin 0 ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool} {twist : Fin ne → Bool}
    {χ : Fin nl ⊕ Fin 0 ⊕ Fin nn → ℝ × ℂ → M}
    (h : IsAtlas o ∅ leaf diskLeaf node edge ends twist χ) (hU : ∀ c, χ c '' chartDomain c ⊆ U)
    (hγ : Disjoint U γ) : IsAtlas o γ leaf diskLeaf node edge ends twist χ :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
    fun l p hp => disjoint_left.1 hγ (hU (.inl l) ⟨p, hp, rfl⟩),
    fun v p hp => disjoint_left.1 hγ (hU (.inr (.inr v)) ⟨p, hp, rfl⟩), fun d => d.elim0⟩

/-- **Disjoint Y-graphs from maps of annuli and discs.**  Their charts lie in a neighbourhood `U` of
the surfaces that misses `γ`. -/
theorem IsYSurface.exists_family [T2Space M] (h : IsYSurface o twist L N) {γ U : Set M}
    (hU : IsOpen U) (hγ : Disjoint U γ)
    (hLN : ∀ v, N v '' stdDisc ∪ ⋃ i, L (v, i) '' (stdAnnulus ∪ stdBand) ⊆ U) :
    ∃ (S : V → GraphClasper o γ)
      (ends : ∀ v, Fin (S v).numLeaves ⊕ Fin (S v).numDiskLeaves ⊕ Fin (S v).numNodes × Fin 3 ≃
        Fin (S v).numEdges × Bool) (twist' : ∀ v, Fin (S v).numEdges → Bool)
      (χ : ∀ v, Fin (S v).numLeaves ⊕ Fin (S v).numDiskLeaves ⊕ Fin (S v).numNodes → ℝ × ℂ → M)
      (leafAt : ∀ v, Fin 3 → Fin (S v).numLeaves),
      (∀ v, (S v).IsYGraph) ∧ Pairwise (fun v w => Disjoint (S v).carrier (S w).carrier) ∧
      (∀ v, IsAtlas o γ (S v).leaf (S v).diskLeaf (S v).node (S v).edge (ends v) (twist' v)
        (χ v)) ∧
      (∀ v i u, (ends v (.inl (leafAt v i))).1 = (ends v (.inr (.inr (u, i)))).1) ∧
      (∀ v i, twist' v (ends v (.inl (leafAt v i))).1 = twist (v, i)) ∧
      (∀ v i, EqOn (χ v (.inl (leafAt v i))) (L (v, i)) stdAnnulus) ∧
      (∀ v u, EqOn (χ v (.inr (.inr u))) (N v) stdDisc) ∧
      ∀ v, (S v).carrier = N v '' stdDisc ∪ ⋃ i, L (v, i) '' (stdAnnulus ∪ stdBand) := by
  choose ξ hξ hξψ using fun v => (h.turn.isSurfaceAtlas v).exists_isStarAtlas
  have hcar : ∀ v, (hξ v).clasper.carrier =
      N v '' stdDisc ∪ ⋃ i, L (v, i) '' (stdAnnulus ∪ stdBand) := fun v => by
    rw [(hξ v).carrier_clasper]
    refine ((iUnion_congr fun c => (hξψ v c).image_eq).trans (h.turn.iUnion_yChart v)).trans ?_
    simp only [image_comp, image_union, turn_image_stdAnnulus, turn_image_stdBand]
  -- the leaves are turned back
  let m (v : V) : Fin 3 ⊕ Fin 0 ⊕ Fin 1 → Bool := Sum.elim (fun i => twist (v, i)) fun _ => false
  have hA := fun v => (hξ v).isAtlas (Equiv.refl _) (Equiv.refl _) (Equiv.refl _)
  choose χ hχ hχU hχξ using fun v => ((hA v).turn (m v)).exists_isAtlas_subset_eqOn hU
    ((hcar v).trans_subset (hLN v))
  have hχγ := fun v => isAtlas_of_disjoint (hχ v) (fun c => (hχU v c).trans inter_subset_left) hγ
  refine ⟨fun v => ⟨_, _, _, _, _, _, _, _, _, _, _, hχγ v⟩, fun v => (turnPlace (m v)).trans
      ((numberedPlace (Equiv.refl _) (Equiv.refl _)).trans
        (yEnds.trans ((Equiv.refl _).prodCongr (Equiv.refl _)))), fun v => turnTwist _ _ (m v),
    χ, fun _ => id, fun v => ⟨rfl, rfl, rfl, ?_⟩, fun v w hvw => ?_, hχγ,
    fun v i u => rfl, fun v i => ?_, fun v i p hp => ?_, fun v u p hp => ?_, hcar⟩
  · refine ⟨?_, (hA v).isPreconnected_carrier (.inr (.inr 0)) fun c => ?_⟩
    · exact ⟨_, .inl (.inr (mem_iUnion.2 ⟨(0 : Fin 1), _, zero_one_mem_stdDisc, rfl⟩))⟩
    · rcases c with i | d | u
      · exact .single ⟨.inr (.inr (0, i)), .inl i, rfl, rfl, rfl⟩
      · exact d.elim0
      · rw [Subsingleton.elim u 0]
  · refine disjoint_left.2 fun y hy hy' => ?_
    have hy : y ∈ (hξ v).clasper.carrier := hy
    have hy' : y ∈ (hξ w).clasper.carrier := hy'
    rw [hcar] at hy hy'
    have hmix : ∀ {v w}, v ≠ w → ∀ i, ∀ p ∈ stdAnnulus ∪ stdBand, ∀ q ∈ stdDisc,
        L (v, i) p ≠ N w q := fun hvw i p hp q hq e => hvw (h.leaf_node _ _ p hp q hq e).1.symm
    rcases hy with ⟨p, hp, rfl⟩ | hy <;> rcases hy' with ⟨q, hq, e⟩ | hy'
    · exact hvw (h.node_eq _ _ q hq p hp e).1.symm
    · obtain ⟨i, q, hq, e⟩ := mem_iUnion.1 hy'
      exact hmix hvw.symm i q hq p hp e
    · obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 hy
      exact hmix hvw i p hp q hq e.symm
    · obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 hy
      obtain ⟨j, q, hq, e⟩ := mem_iUnion.1 hy'
      exact hvw (congrArg Prod.fst (h.leaf_eq _ _ q hq p hp e).1).symm
  · have := turnTwist_eq ((numberedPlace (Equiv.refl _) (Equiv.refl _)).trans
      (yEnds.trans ((Equiv.refl _).prodCongr (Equiv.refl _)))) (fun _ => false) (m v)
      (x := .inl i) (y := .inr (.inr (0, i))) Sum.inl_ne_inr rfl
    exact this.trans (by simp [m, endConstituent])
  · exact (hχξ v (.inl i) (.inl hp)).trans ((hξψ v (.inl i)
      (.inl (turn_mem_stdAnnulus (twist (v, i)) hp))).trans (congrArg (L (v, i)) (turn_turn _ p)))
  · exact (hχξ v (.inr (.inr u)) (.inl hp)).trans ((hξψ v (.inr u) (.inl hp)).trans
      (yChart_disc v u hp))

end FurtherTheory.ClasperFission

end
