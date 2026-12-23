/-
Finitely many classes of lifts of one bundle, glued from the parts of a cover.
-/
import Canon.Lemmas.GaugeAnalysis.Marking.Comparison

/-!
# Finitely many classes of lifts

When the lifts of a bundle fall in finitely many classes over each set of a finite open cover and
the overlaps of a refinement are covered by finitely many connected sets, the lifts fall in
finitely many classes over the whole: two lifts with the same classes on the parts and the same
signs on the connected sets are compatible.  On a compact Hausdorff space such refinements are
found near each point.

## Main results

* `GaugeAnalysis.Marking.FinitelyManyClasses`: finitely many lifts up to comparisons.
* `GaugeAnalysis.Marking.finitelyManyClasses_glue`: gluing.
* `GaugeAnalysis.Marking.finitelyManyClasses_of_local`: the condition near each point.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter InstantonWeb

noncomputable section

namespace GaugeAnalysis.Marking

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {A : BifoldAtlas n I M (∅ : Set M)}

/-- Over the set `T` the lifts of the bundle `P` over `R` are up to comparisons finitely many. -/
def FinitelyManyClasses (P : BifoldBundle A) (R T : Set M) : Prop :=
  ∃ s : Set (SpinLift P R), s.Finite ∧ ∀ L : SpinLift P R, ∃ L₀ ∈ s, ∃ u, IsComparison L L₀ T u

variable {P : BifoldBundle A} {R T : Set M}

/-- Where any two lifts have a comparison there is at most one class. -/
theorem finitelyManyClasses_of_subsingleton
    (h : ∀ L L' : SpinLift P R, ∃ u, IsComparison L L' T u) : FinitelyManyClasses P R T := by
  rcases isEmpty_or_nonempty (SpinLift P R) with he | ⟨⟨L₀⟩⟩
  · exact ⟨∅, finite_empty, fun L => (he.false L).elim⟩
  · exact ⟨{L₀}, finite_singleton _, fun L => ⟨L₀, rfl, h L L₀⟩⟩

/-- The classes stay finitely many on a smaller set. -/
theorem FinitelyManyClasses.mono (h : FinitelyManyClasses P R T) {T' : Set M} (hT : T' ⊆ T) :
    FinitelyManyClasses P R T' := by
  obtain ⟨s, hs, h⟩ := h
  refine ⟨s, hs, fun L => ?_⟩
  obtain ⟨L₀, hL₀, u, hu⟩ := h L
  exact ⟨L₀, hL₀, u, hu.mono hT⟩

/-- A continuous sign is constant on a connected set. -/
theorem sign_eq_of_isPreconnected {X : Type*} [TopologicalSpace X] {C : Set X}
    (hC : IsPreconnected C) {ε : X → ℝ} (hε : ContinuousOn ε C)
    (hε' : ∀ x ∈ C, ε x = 1 ∨ ε x = -1) {x y : X} (hx : x ∈ C) (hy : y ∈ C) : ε x = ε y := by
  rcases hε' x hx with e | e <;> rcases hε' y hy with e' | e' <;> rw [e, e'] <;> exfalso
  · obtain ⟨z, hz, h0⟩ := hC.intermediate_value hy hx hε
      (show (0 : ℝ) ∈ Icc (ε y) (ε x) by rw [e, e']; norm_num)
    rcases hε' z hz with k | k <;> rw [k] at h0 <;> norm_num at h0
  · obtain ⟨z, hz, h0⟩ := hC.intermediate_value hx hy hε
      (show (0 : ℝ) ∈ Icc (ε x) (ε y) by rw [e, e']; norm_num)
    rcases hε' z hz with k | k <;> rw [k] at h0 <;> norm_num at h0

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M]

/-- **Gluing of classes.**  If over each set of a finite family the lifts are finitely many up to
comparisons, and the points common to two sets of an open refinement lie in finitely many
connected subsets of the two sets that contain them, then over the union the lifts are finitely
many up to comparisons. -/
theorem finitelyManyClasses_glue {ι κ η : Type*} [Finite ι] [Finite η] (hT : T ⊆ R)
    {O : ι → Set M} (hfin : ∀ a, FinitelyManyClasses P R (T ∩ O a)) {V : κ → Set M} (a : κ → ι)
    (hVo : ∀ i, IsOpen (V i)) (hVO : ∀ i, T ∩ V i ⊆ O (a i)) (hcov : T ⊆ ⋃ i, V i)
    {C : η → Set M} (hC : ∀ k, IsPreconnected (C k))
    (hCV : ∀ i j, a i ≠ a j → ∀ z ∈ T ∩ V i ∩ V j,
      ∃ k, z ∈ C k ∧ C k ⊆ T ∩ O (a i) ∩ O (a j)) :
    FinitelyManyClasses P R T := by
  classical
  choose s hs hsel using hfin
  choose f hf u hu using fun L a => hsel a L
  let Φ : SpinLift P R → (∀ b, s b) := fun L b => ⟨f L b, hf L b⟩
  choose g hg using fun d : range Φ => d.2
  let base : SpinLift P R → SpinLift P R := fun L => g ⟨Φ L, mem_range_self L⟩
  have hbase : ∀ L, Φ (base L) = Φ L := fun L => hg _
  have hexc : ∀ L b, ∃ c, IsComparison L (base L) (T ∩ O b) c := fun L b => by
    have e : f (base L) b = f L b := congrArg Subtype.val (congrFun (hbase L) b)
    obtain ⟨v, hv, -⟩ := (hu L b).exists_comp
      (e ▸ hu (base L) b : IsComparison (base L) (f L b) _ _).symm fun z hz => hT hz.1
    exact ⟨v, hv⟩
  choose c hc using hexc
  choose ε hεc hε' hε using fun L (b b' : ι) =>
    ((hc L b).mono (inter_subset_left : (T ∩ O b) ∩ (T ∩ O b') ⊆ _)).exists_relSign
      ((hc L b').mono inter_subset_right) (fun z hz => hT hz.1.1) (fun z hz => hT hz.1.1)
  let bit : SpinLift P R → ι → ι → η → Bool := fun L b b' k =>
    if h : (C k).Nonempty then decide (ε L b b' h.choose = 1) else true
  let Ψ : SpinLift P R → (∀ b, s b) × (ι → ι → η → Bool) := fun L => (Φ L, bit L)
  have : ∀ b, Finite (s b) := fun b => (hs b).to_subtype
  have hrange : (range Ψ).Finite := toFinite _
  choose pick hpick using fun d : range Ψ => d.2
  refine ⟨range pick, @finite_range _ _ pick hrange.to_subtype, fun L =>
    ⟨_, mem_range_self ⟨Ψ L, mem_range_self L⟩, ?_⟩⟩
  set L₁ := pick ⟨Ψ L, mem_range_self L⟩
  have hΨ : Ψ L₁ = Ψ L := hpick _
  have hΦ : Φ L₁ = Φ L := congrArg Prod.fst hΨ
  have hbit : bit L₁ = bit L := congrArg Prod.snd hΨ
  have hb₁ : base L₁ = base L := by
    simp only [base]
    have e : (⟨Φ L₁, mem_range_self L₁⟩ : range Φ) = ⟨Φ L, mem_range_self L⟩ := Subtype.ext hΦ
    rw [e]
  choose w hw hwf using fun b => (hc L b).exists_comp
    (hb₁ ▸ hc L₁ b : IsComparison L₁ (base L) _ _).symm fun z hz => hT hz.1
  refine exists_isComparison_glue (O := V) hVo hcov (v := fun i => w (a i))
    (fun i => (hw (a i)).mono fun z hz => ⟨hz.1, hVO i hz⟩)
    fun i j p hp o ho x hx z hz e hm => ?_
  by_cases hij : a i = a j
  · rw [hij]
  obtain ⟨k, hk, hkC⟩ := hCV i j hij _ ⟨⟨hm.1.1, hm.1.2⟩, hm.2⟩
  obtain ⟨q, hq, y, hy, ey⟩ := (base L).exists_piece _ (hT hm.1.1)
  have hmi : A.chart p.1 x ∈ (T ∩ O (a i)) ∩ (T ∩ O (a j)) :=
    ⟨⟨hm.1.1, (hkC hk).1.2⟩, hm.1.1, (hkC hk).2⟩
  have hne : (C k).Nonempty := ⟨_, hk⟩
  have hsub : C k ⊆ (T ∩ O (a i)) ∩ (T ∩ O (a j)) := fun z hz =>
    ⟨(hkC hz).1, (hkC hz).1.1, (hkC hz).2⟩
  have hsame : ε L (a i) (a j) (A.chart p.1 x) = ε L₁ (a i) (a j) (A.chart p.1 x) := by
    rw [sign_eq_of_isPreconnected (hC k) ((hεc L _ _).mono hsub)
        (fun z hz => hε' L _ _ z (hsub hz)) hk hne.choose_spec,
      sign_eq_of_isPreconnected (hC k) ((hεc L₁ _ _).mono hsub)
        (fun z hz => hε' L₁ _ _ z (hsub hz)) hk hne.choose_spec]
    have hb := congrFun (congrFun (congrFun hbit (a i)) (a j)) k
    simp only [bit, dif_pos hne, decide_eq_decide] at hb
    rcases hε' L₁ (a i) (a j) _ (hsub hne.choose_spec) with e1 | e1 <;>
      rcases hε' L (a i) (a j) _ (hsub hne.choose_spec) with e2 | e2 <;>
      rw [e1, e2] at hb ⊢ <;> norm_num at hb
  have e₁ := hε L₁ (a i) (a j) o ho q (hb₁.symm ▸ hq) z hz y hy (e.symm.trans ey.symm) (e ▸ hmi)
  have e₂ := hε L (a i) (a j) p hp q hq x hx y hy ey.symm hmi
  rw [hwf (a i) p hp q hq o ho x hx y hy z hz ey.symm e hmi.1,
    hwf (a j) p hp q hq o ho x hx y hy z hz ey.symm e hmi.2, e₁, e₂, ← e, ← hsame,
    Quaternion.star_smul, smul_mul_smul_comm]
  rcases hε' L (a i) (a j) _ hmi with k' | k' <;> rw [k'] <;> norm_num

/-- **Finitely many classes on a compact space.**  On a compact Hausdorff space the lifts over `R`
are finitely many up to comparisons if this holds over `R` near each point and each point has
arbitrarily small neighbourhoods whose parts in `R` are connected. -/
theorem finitelyManyClasses_of_local [CompactSpace M] [T2Space M]
    (hloc : ∀ m, ∃ N : Set M, IsOpen N ∧ m ∈ N ∧ FinitelyManyClasses P R (R ∩ N))
    (hsmall : ∀ m, ∀ N ∈ 𝓝 m, ∃ V ⊆ N, IsOpen V ∧ m ∈ V ∧ IsPreconnected (R ∩ V)) :
    FinitelyManyClasses P R R := by
  classical
  choose N hNo hmN hN using hloc
  choose K hK hKN hKc using fun m => local_compact_nhds ((hNo m).mem_nhds (hmN m))
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun m => interior (K m))
    (fun _ => isOpen_interior) fun m _ => mem_iUnion.2 ⟨m, mem_interior_iff_mem_nhds.2 (hK m)⟩
  choose a ha using fun m : M => mem_iUnion₂.1 (ht (mem_univ m))
  have hW : ∀ m, (interior (K (a m)) ∩
      (⋂ b ∈ t, if m ∈ K b then N b else (K b)ᶜ)) ∈ 𝓝 m := fun m => by
    refine inter_mem (isOpen_interior.mem_nhds (ha m).2)
      ((biInter_finset_mem t).2 fun b _ => ?_)
    split_ifs with h
    · exact (hNo b).mem_nhds (hKN b h)
    · exact (hKc b).isClosed.isOpen_compl.mem_nhds h
  choose V hVW hVo hmV hVC using fun m => hsmall m _ (hW m)
  obtain ⟨J, hJ⟩ := isCompact_univ.elim_finite_subcover V hVo fun m _ =>
    mem_iUnion.2 ⟨m, hmV m⟩
  refine finitelyManyClasses_glue (κ := J) (η := J) (O := fun b : t => N b) subset_rfl
    (fun b => hN b) (V := fun i : J => V i) (fun i => ⟨a i, (ha i).1⟩) (fun i => hVo i)
    (fun i z hz => hKN _ (interior_subset ((hVW i hz.2).1))) (fun z _ => ?_)
    (C := fun i : J => R ∩ V i) (fun i => hVC i) fun i j _ z hz => ?_
  · obtain ⟨m, hm, hzm⟩ := mem_iUnion₂.1 (hJ (mem_univ z))
    exact mem_iUnion.2 ⟨⟨m, hm⟩, hzm⟩
  · refine ⟨j, ⟨hz.1.1, hz.2⟩, fun y hy => ⟨⟨hy.1, ?_⟩, hKN _ (interior_subset (hVW j hy.2).1)⟩⟩
    have hzi : z ∈ K (a i) := interior_subset (hVW i hz.1.2).1
    have key : ∀ y ∈ V j, y ∈ if (j : M) ∈ K (a i) then N (a i) else (K (a i))ᶜ :=
      fun y hy => mem_iInter₂.1 (hVW j hy).2 _ (ha i).1
    have hj : (j : M) ∈ K (a i) := by
      by_contra h
      have k := key z hz.2
      rw [if_neg h] at k
      exact k hzi
    have k := key y hy.2
    rwa [if_pos hj] at k

end GaugeAnalysis.Marking
