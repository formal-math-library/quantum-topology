import Canon.Bordism.Higher.ColouredBoundary
import Canon.Lemmas.Bordism.Higher.IntSimplex

/-!
# Bordisms cut at moving intervals

The intervals of a bordism may move, as long as they stay over heights at which the bordism may be
cut: the same manifold with moving intervals is a family of bordisms.

## Main results

* `FurtherNotions.exists_strSimplex_restrict`, `FurtherNotions.exists_stableBdryTuple_restrict`: a family
  of bordisms cut at other intervals.
* `FurtherNotions.exists_edge_movingIntervals`: the edge of bordisms given by moving intervals.
-/

open Bundle Set CategoryTheory Opposite Simplicial HigherBord

noncomputable section

namespace FurtherNotions

variable {r n d l m : ℕ} {k k' : Fin d → ℕ} {X : Type} [TopologicalSpace X] {F : Type}
  [NormedAddCommGroup F] [NormedSpace ℝ F] {E : X → Type} [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)]
  [FiberBundle F E] [VectorBundle ℝ F E]

/-- Every height in one of the intervals `I'` lies in one of the intervals `I`. -/
def LiesOver (I' : ∀ i, IntSimplex (k' i) l) (I : ∀ i, IntSimplex (k i) l) : Prop :=
  ∀ i j s h, (I' i).a j s ≤ h → h ≤ (I' i).b j s → ∃ j', (I i).a j' s ≤ h ∧ h ≤ (I i).b j' s

/-- The box spanned by intervals over others lies in the box of these. -/
theorem LiesOver.boxFamily_subset {I' : ∀ i, IntSimplex (k' i) l} {I : ∀ i, IntSimplex (k i) l}
    (h : LiesOver I' I) : boxFamily I' ⊆ boxFamily I := by
  intro q hq i
  obtain ⟨j, hj, -⟩ := h i 0 q.2 _ le_rfl ((I' i).lt 0 q.2).le
  obtain ⟨j', -, hj'⟩ := h i (Fin.last _) q.2 _ ((I' i).lt _ q.2).le le_rfl
  exact ⟨(((I i).a_mono 0 j (Fin.zero_le _) q.2).trans hj).trans_lt (hq i).1,
    (hq i).2.trans_le (hj'.trans ((I i).b_mono j' _ (Fin.le_last _) q.2))⟩

/-- A family of structured bordisms cut at other intervals. -/
theorem exists_strSimplex_restrict (σ : StrSimplex F E r n d k l) (I' : ∀ i, IntSimplex (k' i) l)
    (h : LiesOver I' σ.I) :
    ∃ τ : StrSimplex F E r n d k' l, τ.I = I' ∧
      τ.graphInf = σ.graphInf ∩ {z | z.1.1.2 ∈ boxFamily I'} := by
  have hbox := h.boxFamily_subset
  obtain ⟨W, hWo, hW⟩ := exists_isOpen_ambient_box r I'
  let τ : PBordSimplex r n d k' l :=
    { I := I'
      M := σ.M ∩ Prod.snd ⁻¹' boxFamily I'
      subset_box := fun _ hx => hx.2
      isBounded := σ.simplicial_isBounded _
      isClosed := fun x hx hb => ⟨σ.isClosed x (closure_mono inter_subset_left hx) (hbox hb), hb⟩
      proper := fun K hK hKc => by
        have e : σ.M ∩ Prod.snd ⁻¹' boxFamily I' ∩ Prod.snd ⁻¹' K = σ.M ∩ Prod.snd ⁻¹' K :=
          Set.ext fun x => ⟨fun hx => ⟨hx.1.1, hx.2⟩, fun hx => ⟨⟨hx.1, hK hx.2⟩, hx.2⟩⟩
        rw [e]
        exact σ.proper K (hK.trans hbox) hKc
      submersion := fun x hx => σ.simplicial_submersion I' x hx.1 hx.2
      cut_submersive := fun i j x hx h1 h2 => by
        obtain ⟨j', h1', h2'⟩ := h i j x.2.2 _ h1 h2
        rw [Total.image_inter_box σ.M I' hW]
        exact (σ.cut_submersive i j' x hx.1 h1' h2').inter_open hWo ((hW x).2 hx.2) }
  have hv : ∀ {x : Total r d l}, x.2 ∈ boxFamily I' →
      verticalSpace (σ.M ∩ Prod.snd ⁻¹' boxFamily I') x = verticalSpace σ.M x :=
    fun hx => verticalSpace_inter_box σ.M I' hx
  refine ⟨StrSimplex.ofContinuous τ (fun x => σ.base ⟨x.1, x.2.1⟩)
    (σ.continuous_base.comp (continuous_subtype_val.subtype_mk _))
    (fun x => (LinearEquiv.ofEq _ _ (hv x.2.2)).trans (σ.triv ⟨x.1, x.2.1⟩)) ?_, rfl, ?_⟩
  · exact σ.continuous_triv.comp (g := σ.total)
      (f := fun p : verticalBundle τ.M =>
        (⟨p.1, p.2.1.1, hv p.2.1.2 ▸ p.2.2⟩ : verticalBundle σ.M))
      (continuous_subtype_val.subtype_mk _)
  · ext z
    constructor
    · rintro ⟨q, rfl⟩
      exact ⟨⟨⟨q.1, q.2.1.1, hv q.2.1.2 ▸ q.2.2⟩, rfl⟩, q.2.1.2⟩
    · rintro ⟨⟨q, rfl⟩, hq⟩
      exact ⟨⟨q.1, ⟨q.2.1, hq⟩, (hv hq).symm ▸ q.2.2⟩, rfl⟩

/-- A family of bordisms with coloured boundary cut at other intervals. -/
theorem exists_stableBdryTuple_restrict (p : StableBdryTuple F E n d m k l)
    (I' : ∀ i, IntSimplex (k' i) l) (h : LiesOver I' p.1.1) :
    ∃ p' : StableBdryTuple F E n d m k' l,
      p'.1 = (I', fun β => p.1.2 β ∩ {z | z.1.1.2 ∈ boxFamily I'}) := by
  obtain ⟨⟨⟨I, G⟩, ⟨r, hG⟩, hdisj⟩, rfl : I = p.1.1, htr, hp⟩ := p.2
  refine ⟨⟨(I', fun β => p.1.2 β ∩ {z | z.1.1.2 ∈ boxFamily I'}),
    ⟨(I', fun β => G β ∩ {z | z.1.1.2 ∈ boxFamily I'}), ⟨r, fun β => ?_⟩, fun β β' hβ =>
      (hdisj hβ).mono (image_mono inter_subset_left) (image_mono inter_subset_left)⟩, rfl,
    fun β => ⟨fun z hz hz0 => ?_, fun i j z hz hz0 h1 h2 => ?_⟩, fun β => ?_⟩, rfl⟩
  · obtain ⟨σ, hσ, hσG⟩ := hG β
    obtain ⟨τ, hτ, hτG⟩ := exists_strSimplex_restrict σ I' (hσ ▸ h)
    exact ⟨τ, hτ, hτG.trans (congrArg (· ∩ _) hσG)⟩
  · obtain ⟨z', hz', hpt, hne⟩ := (htr β).1 z hz.1 hz0
    exact ⟨z', ⟨hz', (congrArg (fun y : TotalInf d l => y.2 ∈ boxFamily I') hpt).mpr hz.2⟩, hpt,
      hne⟩
  · obtain ⟨j', h1', h2'⟩ := h i j _ _ h1 h2
    obtain ⟨z', hz', hpt, hne, hb⟩ := (htr β).2 i j' z hz.1 hz0 h1' h2'
    exact ⟨z', ⟨hz', (congrArg (fun y : TotalInf d l => y.2 ∈ boxFamily I') hpt).mpr hz.2⟩, hpt,
      hne, hb⟩
  · exact (congrArg (· ∩ _) (hp β)).trans (inter_right_comm _ _ _)

section Edge

variable {K : Fin d → SimplexCategory}
  (p : (((PBordStrBdryGamma F E n d).obj (1 : ℕ)).obj (op K)) _⦋0⦌)
  (J : ∀ i, IntSimplex (K i).len 0)

/-- Intervals that move from `J` to those of the bordism `p`. -/
def movingIntervals (i : Fin d) : IntSimplex (K i).len 1 :=
  IntSimplex.conv ![0, 1] ((J i).spatial fun _ => 0) ((p.1.1 i).spatial fun _ => 0)

/-- A constant family of intervals, restricted to a point. -/
theorem spatial_spatial_zero {k : ℕ} (I : IntSimplex k 0) (f : Fin 1 → Fin 2) :
    (I.spatial fun _ : Fin 2 => 0).spatial f = I :=
  (IntSimplex.spatial_comp f _ I).symm.trans
    ((congrArg I.spatial (funext fun _ => Subsingleton.elim (α := Fin 1) _ _)).trans I.spatial_id)

/-- The intervals move from `J` to those of `p`. -/
theorem movingIntervals_spatial (i : Fin d) :
    ((movingIntervals p J i).spatial fun _ : Fin 1 => 0) = J i ∧
      ((movingIntervals p J i).spatial fun _ : Fin 1 => 1) = p.1.1 i := by
  refine ⟨(IntSimplex.conv_spatial _ _ _ _).trans ?_, (IntSimplex.conv_spatial _ _ _ _).trans ?_⟩
  · rw [spatial_spatial_zero, spatial_spatial_zero]
    exact IntSimplex.conv_eq_left (fun _ => rfl) _ _
  · rw [spatial_spatial_zero, spatial_spatial_zero]
    exact IntSimplex.conv_eq_right (fun _ => rfl) _ _

/-- **A bordism whose intervals move** is an edge in the space of bordisms, as long as they lie over
heights at which the bordism may be cut. -/
theorem exists_edge_movingIntervals
    (h : LiesOver (movingIntervals p J) fun i => (p.1.1 i).spatial fun _ => 0) :
    ∃ (p₀ : (((PBordStrBdryGamma F E n d).obj (1 : ℕ)).obj (op K)) _⦋0⦌) (e : SSet.Edge p₀ p),
      p₀.1 = (J, fun β => p.1.2 β ∩ {z | z.1.1.2 ∈ boxFamily J}) ∧
        e.edge.1 = (movingIntervals p J, fun β => GraphInf.map (fun _ => 0) ⁻¹' p.1.2 β ∩
          {z | z.1.1.2 ∈ boxFamily (movingIntervals p J)}) := by
  obtain ⟨ε, hε⟩ := exists_stableBdryTuple_restrict
    (StableBdryTuple.spatial (fun _ : Fin 2 => 0) p) (movingIntervals p J) h
  have hf : ∀ (f : Fin 1 → Fin 2) {J' : ∀ i, IntSimplex (K i).len 0},
      (∀ i, (movingIntervals p J i).spatial f = J' i) →
        (ε.spatial f).1 = (J', fun β => p.1.2 β ∩ {z | z.1.1.2 ∈ boxFamily J'}) := by
    intro f J' hJ
    obtain rfl : (fun i => (movingIntervals p J i).spatial f) = J' := funext hJ
    refine Prod.ext (funext fun i => congrArg (fun q => (q.1 i).spatial f) hε) (funext fun β => ?_)
    refine (congrArg (fun q => GraphInf.map f ⁻¹' q.2 β) hε).trans (Set.ext fun z => ?_)
    have hz : GraphInf.map (fun _ : Fin 2 => (0 : Fin 1)) (GraphInf.map f z) = z := by
      rw [← GraphInf.map_comp, show (fun _ : Fin 2 => (0 : Fin 1)) ∘ f = id from
        funext fun _ => Subsingleton.elim (α := Fin 1) _ _, GraphInf.map_id]
    exact and_congr (congrArg (· ∈ p.1.2 β) hz).to_iff Iff.rfl
  refine ⟨ε.spatial fun _ => 0, ⟨ε, ?_, ?_⟩, hf _ fun i => (movingIntervals_spatial p J i).1, hε⟩
  · refine congrArg (StableBdryTuple.spatial · ε) (funext fun i => ?_)
    obtain rfl : i = 0 := Fin.eq_zero i
    rfl
  · refine Subtype.ext ((congrArg (fun f => (StableBdryTuple.spatial f ε).1)
      (a₂ := fun _ : Fin 1 => 1) (funext fun i => ?_)).trans
        ((hf _ fun i => (movingIntervals_spatial p J i).2).trans
          (Prod.ext rfl (funext fun β => inter_eq_left.2 (p.subset_box β)))))
    obtain rfl : i = 0 := Fin.eq_zero i
    rfl

/-- The intervals of `p` may move away from earlier ones that they meet. -/
theorem liesOver_movingIntervals (ψ : ∀ i, Fin ((K i).len + 1) →o Fin ((K i).len + 1))
    (hψ : ∀ i j, ψ i j ≤ j) (h : ∀ i j, (p.1.1 i).a j (ExtSimplex.vertex 0) ≤
      (p.1.1 i).b (ψ i j) (ExtSimplex.vertex 0)) :
    LiesOver (movingIntervals p fun i => (p.1.1 i).reindex (ψ i))
      fun i => (p.1.1 i).spatial fun _ => 0 := by
  intro i j s t h1 h2
  have hs : ExtSimplex.map (fun _ : Fin 2 => (0 : Fin 1)) s = ExtSimplex.vertex 0 :=
    Subsingleton.elim _ _
  have hw0 := Real.smoothTransition.nonneg (ExtSimplex.affine ![0, 1] s)
  have hw1 := Real.smoothTransition.le_one (ExtSimplex.affine ![0, 1] s)
  have ha := (p.1.1 i).a_mono _ _ (hψ i j) (ExtSimplex.vertex 0)
  have hb := (p.1.1 i).b_mono _ _ (hψ i j) (ExtSimplex.vertex 0)
  simp only [movingIntervals, IntSimplex.conv, IntSimplex.spatial_a, IntSimplex.spatial_b,
    IntSimplex.reindex_a, IntSimplex.reindex_b, hs] at h1 h2 ⊢
  rcases le_or_gt t ((p.1.1 i).b (ψ i j) (ExtSimplex.vertex 0)) with ht | ht
  · exact ⟨ψ i j, by nlinarith, ht⟩
  · exact ⟨j, (h i j).trans ht.le, by nlinarith⟩

end Edge

end FurtherNotions
