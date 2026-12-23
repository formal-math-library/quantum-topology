/-
Systems of meridian discs in the side of a function, and the side cut along them.
-/
import Canon.Bridge.Proofs.Waldhausen.DiscSystem
import Canon.Lemmas.Covering.EquivariantChart
import Canon.Lemmas.Links2.Proofs.DiscSlabs.Model
import Canon.Lemmas.Manifold.RegularLevelTopology
import Canon.Published2.DiscSlabs

/-!
# Meridian discs of the side of a function

The proof of Waldhausen's theorem cuts the side `0 ≤ h` of a function on a 3-manifold along finitely
many discs. Its disc systems are given by smooth charts about the discs, and the cut takes rounded
slabs away, so that the rest has a smooth edge. The official slab systems are product neighbourhoods
of disjoint properly embedded discs, and the cut takes the open slabs away.

## Main definitions

* `Published2.Links.DiscSlabs.slabMap D`: the slabs of a disc system as maps into the side.

## Main results

* `Published2.Links.DiscSlabs.exists_discSystem_iff`: disc systems are the slab systems in smooth
  charts that flatten the side.
* `Published2.Links.DiscSlabs.exists_homeomorph_side`: the two cuts are the same up to a
  homeomorphism of the ambient manifold.
-/

open Set Metric Filter Function Topology Canon.Chartwise WaldhausenSphere
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.DiscSlabs

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {h : N → ℝ}

/-- A point of the unit slab, scaled to the thickness `τ`. -/
private theorem scaled_mem {τ : ℝ} (hτ : 0 < τ) (p : closedBall (0 : ℂ) 1 × Icc (-1 : ℝ) 1) :
    ((p.1 : ℂ), τ * p.2) ∈ slab τ := by
  obtain ⟨h1, h2⟩ := p.2.2
  exact ⟨closedBall_subset_closedBall (by linarith) p.1.2, by nlinarith, by nlinarith⟩

/-- The slabs of a disc system, as maps into the side `0 ≤ h`. -/
def slabMap (D : DiscSystem h) (i : Fin D.card) (p : closedBall (0 : ℂ) 1 × Icc (-1 : ℝ) 1) :
    {x // 0 ≤ h x} :=
  ⟨D.chart i (p.1, D.height i * p.2), ((D.isMeridianChart i).nonneg_iff
    (D.slab_subset i (scaled_mem (D.height_pos i) p))).2 (mem_closedBall_zero_iff.1 p.1.2)⟩

/-- In a meridian chart the boundary points of the side are the points of the cylinder. -/
theorem mem_boundary_iff {e : OpenPartialHomeomorph (ℂ × ℝ) N} (he : IsMeridianChart h e)
    {p : ℂ × ℝ} (hp : p ∈ e.source) (h0 : 0 ≤ h (e p)) :
    (⟨e p, h0⟩ : {x // 0 ≤ h x}) ∈ TopManifold.boundary 3 {x // 0 ≤ h x} ↔ ‖p.1‖ = 1 := by
  let g : closedBall (0 : ℂ) 1 × ℝ → ℂ × ℝ := fun q => (q.1, q.2)
  have hg : IsEmbedding g := IsEmbedding.subtypeVal.prodMap IsEmbedding.id
  let U : Set (closedBall (0 : ℂ) 1 × ℝ) := g ⁻¹' e.source
  have hU : IsOpen U := e.open_source.preimage hg.continuous
  let j : U → {x // 0 ≤ h x} := fun q =>
    ⟨e (g q), (he.nonneg_iff q.2).2 (mem_closedBall_zero_iff.1 q.1.1.2)⟩
  have hval : IsEmbedding (Subtype.val ∘ j) := by
    have h1 : IsEmbedding fun q : U => (⟨g q, q.2⟩ : e.source) :=
      IsEmbedding.of_comp (by fun_prop) continuous_subtype_val (hg.comp IsEmbedding.subtypeVal)
    exact e.isOpenEmbedding_restrict.isEmbedding.comp h1
  have hj : IsOpenEmbedding j := by
    refine ⟨IsEmbedding.of_comp (hval.continuous.subtype_mk _) continuous_subtype_val hval, ?_⟩
    have hr : range j = Subtype.val ⁻¹' e.target := by
      ext x
      constructor
      · rintro ⟨q, rfl⟩
        exact e.map_source q.2
      · intro hx
        have h1 := e.map_target hx
        have h2 : 0 ≤ h (e (e.symm x)) := by rw [e.right_inv hx]; exact x.2
        exact ⟨⟨(⟨(e.symm x).1, mem_closedBall_zero_iff.2 ((he.nonneg_iff h1).1 h2)⟩,
          (e.symm x).2), h1⟩, Subtype.ext (e.right_inv hx)⟩
    rw [hr]
    exact e.open_target.preimage continuous_subtype_val
  have h1 := (he.nonneg_iff hp).1 h0
  let z : closedBall (0 : ℂ) 1 := ⟨p.1, mem_closedBall_zero_iff.2 h1⟩
  rw [show (⟨e p, h0⟩ : {x // 0 ≤ h x}) = j ⟨(z, p.2), hp⟩ from rfl,
    TopManifold.mem_boundary_iff_of_isOpenEmbedding hj,
    ← TopManifold.mem_boundary_iff_of_isOpenEmbedding hU.isOpenEmbedding_subtypeVal,
    TopManifold.mem_boundary_prod_iff (k := 2) (m := 1) (Manifold3.exists_complexClosedBall_chart z)
      ⟨((EuclideanSpace.equiv (Fin 1) ℝ).toHomeomorph.trans
        (Homeomorph.funUnique (Fin 1) ℝ)).symm.toOpenPartialHomeomorph, mem_univ _⟩,
    TopManifold.boundary_complexClosedBall]
  rfl

/-- A meridian chart scaled along the second coordinate. -/
private def rescale (e : OpenPartialHomeomorph (ℂ × ℝ) N) {c : ℝ} (hc : c ≠ 0) :
    OpenPartialHomeomorph (ℂ × ℝ) N :=
  ((Homeomorph.refl ℂ).prodCongr (Homeomorph.mulLeft₀ c hc)).transOpenPartialHomeomorph e

private theorem isMeridianChart_rescale {e : OpenPartialHomeomorph (ℂ × ℝ) N}
    (he : IsMeridianChart h e) {c : ℝ} (hc : c ≠ 0) : IsMeridianChart h (rescale e hc) where
  contMDiffOn := he.contMDiffOn.comp (t := e.source) (s := (rescale e hc).source)
    (ContDiff.contMDiff (contDiff_fst.prodMk (contDiff_const.mul contDiff_snd))).contMDiffOn
    fun _ hp => hp
  contMDiffOn_symm := (ContDiff.contMDiff (f := fun p : ℂ × ℝ => (p.1, c⁻¹ * p.2))
    (contDiff_fst.prodMk (contDiff_const.mul contDiff_snd))).comp_contMDiffOn he.contMDiffOn_symm
  disc_subset p hp := he.disc_subset ⟨hp.1, by
    show c * p.2 = 0
    rw [show p.2 = 0 from hp.2, mul_zero]⟩
  pos_iff _ hp := he.pos_iff _ hp
  eq_zero_iff _ hp := he.eq_zero_iff _ hp

/-- **A disc system is a slab system**: its slabs are product neighbourhoods of disjoint properly
embedded discs of the 3-manifold `0 ≤ h`. -/
theorem isSlabSystem_slabMap [T2Space N] (D : DiscSystem h) :
    Published2.DiscSlabs.IsSlabSystem (slabMap D) where
  finite := inferInstance
  isEmbedding i := by
    refine (Continuous.isClosedEmbedding (Continuous.subtype_mk ?_ _) fun p q hpq => ?_).isEmbedding
    · exact (D.chart i).continuousOn.comp_continuous (by fun_prop)
        fun p => D.slab_subset i (scaled_mem (D.height_pos i) p)
    · have h1 := (D.chart_eq (scaled_mem (D.height_pos i) p) (scaled_mem (D.height_pos i) q)
        (congrArg Subtype.val hpq)).2
      have h2 := congrArg Prod.snd h1
      exact Prod.ext (Subtype.ext (congrArg Prod.fst h1))
        (Subtype.ext (mul_left_cancel₀ (D.height_pos i).ne' h2))
  disjoint i j hij := by
    refine disjoint_left.2 ?_
    rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
    exact hij (D.chart_eq (scaled_mem (D.height_pos i) p) (scaled_mem (D.height_pos j) q)
      (congrArg Subtype.val hq).symm).1
  preimage_boundary i := by
    ext p
    exact mem_boundary_iff (D.isMeridianChart i)
      (D.slab_subset i (scaled_mem (D.height_pos i) p)) _

/-- A compact set scaled by little stays in an open set about it. -/
private theorem exists_smul_mem {K U : Set (ℂ × ℝ)} (hK : IsCompact K) (hU : IsOpen U)
    (hKU : K ⊆ U) : ∃ s > (0 : ℝ), ∀ q ∈ K, (1 + s) • q ∈ U := by
  have h1 := hK.eventually_forall_of_forall_eventually (x₀ := (0 : ℝ))
    (P := fun s q => (1 + s) • q ∈ U) fun q hq => by
      refine ContinuousAt.eventually_mem (f := fun z : ℝ × (ℂ × ℝ) => (1 + z.1) • z.2)
        (by fun_prop) (hU.mem_nhds ?_)
      simpa using hKU hq
  obtain ⟨s, hs, hs0⟩ := ((h1.filter_mono (nhdsWithin_le_nhds (s := Ioi 0))).and
    self_mem_nhdsWithin).exists
  exact ⟨s, hs0, hs⟩

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] in
/-- Finitely many disjoint compact sets have disjoint open neighbourhoods. -/
private theorem exists_open_disjoint [T2Space N] {ι : Type*} [Finite ι] {K : ι → Set N}
    (hK : ∀ i, IsCompact (K i)) (hd : Pairwise (Disjoint on K)) :
    ∃ W : ι → Set N, (∀ i, IsOpen (W i) ∧ K i ⊆ W i) ∧ Pairwise (Disjoint on W) := by
  obtain ⟨W, hW, hWd⟩ := Pairwise.exists_mem_filter_of_disjoint (l := fun i => 𝓝ˢ (K i))
    fun i j hij => separatedNhds_iff_disjoint.1
      (SeparatedNhds.of_isCompact_isCompact (hK i) (hK j) (hd hij))
  exact ⟨fun i => interior (W i), fun i => ⟨isOpen_interior, subset_interior_iff_mem_nhdsSet.2 (hW i)⟩,
    fun i j hij => (hWd hij).mono interior_subset interior_subset⟩

/-- **Disc systems are the slab systems in smooth charts.** Maps `k i` from `D² × [-1, 1]` to the
side `0 ≤ h` are, up to their numbering, the slabs of a disc system of the proof exactly when they
form an official slab system and each of them extends to a smooth chart of the ambient manifold in
which the side is the solid cylinder. -/
theorem exists_discSystem_iff [T2Space N] {ι : Type*}
    (k : ι → closedBall (0 : ℂ) 1 × Icc (-1 : ℝ) 1 → {x // 0 ≤ h x}) :
    (∃ (D : DiscSystem h) (σ : ι ≃ Fin D.card), ∀ i, k i = slabMap D (σ i)) ↔
      Published2.DiscSlabs.IsSlabSystem k ∧ ∀ i, ∃ e : OpenPartialHomeomorph (ℂ × ℝ) N,
        IsMeridianChart h e ∧ ∀ p, ((p.1 : ℂ), (p.2 : ℝ)) ∈ e.source ∧ e (p.1, p.2) = k i p := by
  constructor
  · rintro ⟨D, σ, hk⟩
    have hD := isSlabSystem_slabMap D
    refine ⟨⟨Finite.of_equiv _ σ.symm, fun i => hk i ▸ hD.isEmbedding _, fun i j hij => ?_,
      fun i => hk i ▸ hD.preimage_boundary _⟩, fun i => ⟨rescale (D.chart (σ i))
        (D.height_pos (σ i)).ne', isMeridianChart_rescale (D.isMeridianChart _) _, fun p =>
          ⟨D.slab_subset _ (scaled_mem (D.height_pos _) p), by rw [hk]; rfl⟩⟩⟩
    show Disjoint (range (k i)) (range (k j))
    rw [hk, hk]
    exact hD.disjoint (σ.injective.ne hij)
  · rintro ⟨hk, he⟩
    choose e he hke using he
    have := hk.finite
    obtain ⟨W, hW, hWd⟩ := exists_open_disjoint (K := fun i => range fun p => (k i p : N))
      (fun i => isCompact_range (continuous_subtype_val.comp (hk.isEmbedding i).continuous))
      fun i j hij => disjoint_left.2 (by
        rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
        exact disjoint_left.1 (hk.disjoint hij) ⟨p, rfl⟩ ⟨q, Subtype.ext hq⟩)
    have hτ : ∀ i, ∃ τ > (0 : ℝ), ∀ p ∈ closedBall (0 : ℂ) 1 ×ˢ Icc (-1 : ℝ) 1,
        (1 + τ) • p ∈ (e i).source ∩ e i ⁻¹' W i := fun i =>
      exists_smul_mem ((isCompact_closedBall _ _).prod isCompact_Icc)
        ((e i).isOpen_inter_preimage (hW i).1) fun p hp =>
          have h1 := hke i (⟨p.1, hp.1⟩, ⟨p.2, hp.2⟩)
          ⟨h1.1, (hW i).2 ⟨_, h1.2.symm⟩⟩
    choose τ hτ hτW using hτ
    have hslab : ∀ i, ∀ p ∈ slab (τ i), (p.1, (τ i)⁻¹ * p.2) ∈ (e i).source ∩ e i ⁻¹' W i := by
      intro i p hp
      have h1 := hτ i
      have h2 : |(τ i)⁻¹ * p.2| ≤ 1 := by
        rw [abs_mul, abs_of_pos (inv_pos.2 h1), inv_mul_le_one₀ h1]
        exact abs_le.2 hp.2
      have h3 := hτW i ((1 + τ i)⁻¹ • (p.1, (τ i)⁻¹ * p.2)) ⟨?_, ?_⟩
      · rwa [smul_inv_smul₀ (by linarith)] at h3
      · rw [mem_closedBall_zero_iff]
        show ‖(1 + τ i)⁻¹ • p.1‖ ≤ 1
        rw [norm_smul, norm_inv, Real.norm_of_nonneg (by linarith), inv_mul_le_one₀ (by linarith)]
        exact mem_closedBall_zero_iff.1 hp.1
      · refine abs_le.1 ?_
        show |(1 + τ i)⁻¹ * ((τ i)⁻¹ * p.2)| ≤ 1
        rw [abs_mul, abs_inv, abs_of_pos (by linarith), inv_mul_le_one₀ (by linarith)]
        linarith
    let σ := Finite.equivFin ι
    refine ⟨⟨Nat.card ι, fun i => rescale (e (σ.symm i)) (inv_ne_zero (hτ (σ.symm i)).ne'),
      fun i => τ (σ.symm i), fun i => hτ _, fun i => isMeridianChart_rescale (he _) _,
      fun i p hp => (hslab _ p hp).1, fun i j hij => ?_⟩, σ, fun i => funext fun p => Subtype.ext ?_⟩
    · refine (hWd (σ.symm.injective.ne hij)).mono ?_ ?_
      · rintro _ ⟨p, hp, rfl⟩
        exact (hslab _ p hp).2
      · rintro _ ⟨p, hp, rfl⟩
        exact (hslab _ p hp).2
    · have h1 : (τ i)⁻¹ * (τ i * (p.2 : ℝ)) = p.2 := inv_mul_cancel_left₀ (hτ i).ne' _
      show (k i p : N) = e (σ.symm (σ i)) (p.1, (τ (σ.symm (σ i)))⁻¹ * (τ (σ.symm (σ i)) * p.2))
      rw [σ.symm_apply_apply, h1, (hke i p).2]

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] in
/-- A homeomorphism with compact support in the domain of a chart acts through the chart. -/
private theorem exists_homeomorph_chart [T2Space N] (e : OpenPartialHomeomorph (ℂ × ℝ) N)
    {C : Set (ℂ × ℝ)} (hC : IsCompact C) (hCe : C ⊆ e.source) (Ψ : ℂ × ℝ ≃ₜ ℂ × ℝ)
    (hΨ : ∀ p ∉ C, Ψ p = p) :
    ∃ Φ : N ≃ₜ N, (∀ p ∈ e.source, Φ (e p) = e (Ψ p)) ∧ ∀ x ∉ e '' C, Φ x = x := by
  have hs : ∀ p, p ∈ e.source ↔ Ψ p ∈ e.source := fun p => by
    by_cases hp : p ∈ C
    · refine iff_of_true (hCe hp) (hCe ?_)
      by_contra hne
      exact hne (by rwa [Ψ.injective (hΨ _ hne)])
    · rw [hΨ p hp]
  have hC' : IsCompact (Subtype.val ⁻¹' C : Set e.source) :=
    IsEmbedding.subtypeVal.isInducing.isCompact_preimage' hC (by rwa [Subtype.range_val])
  let Φ := Homeomorph.chartExtendHomeomorph e.open_target e.toHomeomorphSourceTarget.symm hC'
    (Ψ.subtype hs) fun x hx => Subtype.ext (hΨ x hx)
  have h1 : ∀ p ∈ e.source, Φ (e p) = e (Ψ p) := fun p hp => by
    have h2 := Homeomorph.chartExtend_coe e.toHomeomorphSourceTarget.symm (Ψ.subtype hs)
      ⟨e p, e.map_source hp⟩
    refine h2.trans ?_
    show e (Ψ (e.symm (e p))) = e (Ψ p)
    rw [e.left_inv hp]
  refine ⟨Φ, h1, fun x hx => ?_⟩
  by_cases hxe : x ∈ e.target
  · have h2 := h1 _ (e.map_target hxe)
    rw [hΨ _ fun h3 => hx ⟨_, h3, e.right_inv hxe⟩, e.right_inv hxe] at h2
    exact h2
  · exact Homeomorph.chartExtend_of_notMem _ _ hxe

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] in
/-- Finitely many homeomorphisms with disjoint supports act together. -/
private theorem exists_homeomorph_of_disjoint {ι : Type*} [Finite ι] {Q : ι → Set N}
    (hd : Pairwise (Disjoint on Q)) (Φ : ι → N ≃ₜ N) (hΦ : ∀ i, ∀ x ∉ Q i, Φ i x = x) :
    ∃ Ψ : N ≃ₜ N, (∀ i, ∀ x ∈ Q i, Ψ x = Φ i x) ∧ ∀ x, (∀ i, x ∉ Q i) → Ψ x = x := by
  classical
  have := Fintype.ofFinite ι
  have key : ∀ s : Finset ι, ∃ Ψ : N ≃ₜ N, (∀ i ∈ s, ∀ x ∈ Q i, Ψ x = Φ i x) ∧
      ∀ x, (∀ i ∈ s, x ∉ Q i) → Ψ x = x := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨Homeomorph.refl N, by simp, fun _ _ => rfl⟩
    | insert a s ha ih =>
      obtain ⟨Ψ, h1, h2⟩ := ih
      refine ⟨Ψ.trans (Φ a), fun i hi x hx => ?_, fun x hx => ?_⟩
      · show Φ a (Ψ x) = Φ i x
        rcases Finset.mem_insert.1 hi with rfl | hi
        · rw [h2 x fun j hj hxj => ?_]
          exact disjoint_left.1 (hd fun hij : i = j => ha (hij ▸ hj)) hx hxj
        · rw [h1 i hi x hx]
          refine hΦ a _ (disjoint_left.1 (hd fun hij : i = a => ha (hij ▸ hi)) ?_)
          by_contra hne
          exact hne (by rwa [(Φ i).injective (hΦ i _ hne)])
      · show Φ a (Ψ x) = x
        rw [h2 x fun i hi => hx i (Finset.mem_insert_of_mem hi),
          hΦ a x (hx a (Finset.mem_insert_self a s))]
  obtain ⟨Ψ, h1, h2⟩ := key Finset.univ
  exact ⟨Ψ, fun i => h1 i (Finset.mem_univ i), fun x hx => h2 x fun i _ => hx i⟩

/-- **The two ways to cut along a disc system agree** up to a homeomorphism of the ambient manifold.
It keeps the side `0 ≤ h`, moves only points in the charts about the discs, and takes the side cut
along the system, in the sense of the proof, to the official manifold `0 ≤ h` cut along the same
discs. -/
theorem exists_homeomorph_side [T2Space N] (D : DiscSystem h) :
    ∃ Φ : N ≃ₜ N, (∀ x, 0 ≤ h (Φ x) ↔ 0 ≤ h x) ∧
      (∀ x, (∀ i, x ∉ (D.chart i).target) → Φ x = x) ∧
      Φ '' D.side = Subtype.val '' Published2.DiscSlabs.cut (slabMap D) := by
  obtain ⟨W, hW, hWd⟩ := exists_open_disjoint (K := fun i => D.chart i '' slab (D.height i))
    (fun i => (isCompact_slab _).image_of_continuousOn
      ((D.chart i).continuousOn.mono (D.slab_subset i))) D.pairwise_disjoint
  have hs : ∀ i, ∃ s > (0 : ℝ), ∀ p ∈ slab (D.height i),
      (1 + s) • p ∈ (D.chart i).source ∩ D.chart i ⁻¹' W i := fun i =>
    exists_smul_mem (isCompact_slab _) ((D.chart i).isOpen_inter_preimage (hW i).1) fun p hp =>
      ⟨D.slab_subset i hp, (hW i).2 (mem_image_of_mem _ hp)⟩
  choose s hs0 hsW using hs
  let T : Fin D.card → ℝ := fun i => (1 + s i) * D.height i
  have hT : ∀ i, D.height i < T i := fun i => by
    have h1 := D.height_pos i
    have h2 := hs0 i
    show D.height i < (1 + s i) * D.height i
    nlinarith
  let C : Fin D.card → Set (ℂ × ℝ) := fun i => closedBall (0 : ℂ) 1 ×ˢ Icc (-T i) (T i)
  have hCW : ∀ i, C i ⊆ (D.chart i).source ∩ D.chart i ⁻¹' W i := by
    intro i p hp
    have h1 : 0 < 1 + s i := by linarith [hs0 i]
    have h2 := hsW i ((1 + s i)⁻¹ • p) ⟨?_, abs_le.1 ?_⟩
    · rwa [smul_inv_smul₀ h1.ne'] at h2
    · rw [mem_closedBall_zero_iff]
      show ‖(1 + s i)⁻¹ • p.1‖ ≤ 1 + D.height i
      rw [norm_smul, norm_inv, Real.norm_of_nonneg h1.le, inv_mul_le_iff₀ h1]
      nlinarith [mem_closedBall_zero_iff.1 hp.1, hs0 i, D.height_pos i]
    · show |(1 + s i)⁻¹ * p.2| ≤ D.height i
      rw [abs_mul, abs_inv, abs_of_pos h1, inv_mul_le_iff₀ h1]
      exact abs_le.2 hp.2
  have hslabC : ∀ i, ∀ p ∈ slab (D.height i), ‖p.1‖ ≤ 1 → p ∈ C i := fun i p hp h1 =>
    ⟨mem_closedBall_zero_iff.2 h1, Icc_subset_Icc (neg_le_neg (hT i).le) (hT i).le hp.2⟩
  choose Ψ hΨ1 hΨC hΨ using fun i => exists_homeomorph_handleModel (D.height_pos i) (hT i)
  choose Φ hΦ hΦC using fun i => exists_homeomorph_chart (D.chart i)
    ((isCompact_closedBall (0 : ℂ) 1).prod (isCompact_Icc (a := -T i) (b := T i)))
    (fun p hp => (hCW i hp).1) (Ψ i) (hΨC i)
  obtain ⟨F, hF, hF0⟩ := exists_homeomorph_of_disjoint (Q := fun i => D.chart i '' C i)
    (fun i j hij => (hWd hij).mono (image_subset_iff.2 fun p hp => (hCW i hp).2)
      (image_subset_iff.2 fun p hp => (hCW j hp).2)) Φ hΦC
  have hFΨ : ∀ i, ∀ p ∈ C i, F (D.chart i p) = D.chart i (Ψ i p) ∧ Ψ i p ∈ C i := fun i p hp => by
    refine ⟨(hF i _ (mem_image_of_mem _ hp)).trans (hΦ i p (hCW i hp).1), ?_⟩
    by_contra hne
    exact hne (by rwa [(Ψ i).injective (hΨC i _ hne)])
  -- a point of a slab that is near another slab lies in it
  have hone : ∀ i, ∀ p ∈ C i, ∀ j, ∀ q ∈ slab (D.height j), D.chart j q = D.chart i p →
      i = j ∧ q = p := fun i p hp j q hq hpq => by
    obtain rfl : i = j := by_contra fun hij => disjoint_left.1 (hWd hij) (hCW i hp).2
      (hpq ▸ (hW j).2 (mem_image_of_mem _ hq))
    exact ⟨rfl, (D.chart i).injOn (D.slab_subset i hq) (hCW i hp).1 hpq⟩
  have hpos : ∀ x, 0 ≤ h (F x) ↔ 0 ≤ h x := fun x => by
    by_cases hx : ∀ i, x ∉ D.chart i '' C i
    · rw [hF0 x hx]
    · push Not at hx
      obtain ⟨i, p, hp, rfl⟩ := hx
      obtain ⟨h1, h2⟩ := hFΨ i p hp
      rw [h1, (D.isMeridianChart i).nonneg_iff (hCW i h2).1,
        (D.isMeridianChart i).nonneg_iff (hCW i hp).1, hΨ1]
  have hcut : ∀ y : {x // 0 ≤ h x}, y ∈ Published2.DiscSlabs.cut (slabMap D) ↔
      ∀ i, ∀ q : ℂ × ℝ, ‖q.1‖ ≤ 1 → |q.2| < D.height i → D.chart i q ≠ y := by
    intro y
    simp only [Published2.DiscSlabs.cut, mem_compl_iff, mem_iUnion, not_exists]
    refine forall_congr' fun i => ⟨fun h1 q hq hq' h2 => h1 ?_, ?_⟩
    · have h3 : |(D.height i)⁻¹ * q.2| < 1 := by
        rwa [abs_mul, abs_of_pos (inv_pos.2 (D.height_pos i)), inv_mul_lt_one₀ (D.height_pos i)]
      refine ⟨(⟨q.1, mem_closedBall_zero_iff.2 hq⟩, ⟨_, abs_le.1 h3.le⟩), h3, Subtype.ext ?_⟩
      show D.chart i (q.1, D.height i * ((D.height i)⁻¹ * q.2)) = y
      rw [mul_inv_cancel_left₀ (D.height_pos i).ne']
      exact h2
    · rintro h1 ⟨p, hp, rfl⟩
      refine h1 (p.1, D.height i * p.2) (mem_closedBall_zero_iff.1 p.1.2) ?_ rfl
      rw [abs_mul, abs_of_pos (D.height_pos i)]
      exact mul_lt_of_lt_one_right (D.height_pos i) hp
  have hside : ∀ x, x ∈ D.side ↔ ∃ hx : 0 ≤ h (F x),
      (⟨F x, hx⟩ : {x // 0 ≤ h x}) ∈ Published2.DiscSlabs.cut (slabMap D) := by
    intro x
    rw [DiscSystem.side, D.mem_union_iUnion_iff]
    by_cases hx : ∀ i, x ∉ D.chart i '' C i
    · -- away from the slabs nothing moves
      rw [hF0 x hx]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨i, p, hp, h1, rfl⟩)
        · refine ⟨h1, (hcut _).2 fun i q hq hq' h3 => h2 ?_⟩
          rw [show x = D.chart i q from h3.symm]
          exact D.mem_slabs ⟨mem_closedBall_zero_iff.2 (by linarith [D.height_pos i]),
            abs_le.1 hq'.le⟩
        · have h2 := h1.trans (handleModel_le _ _)
          exact absurd (mem_image_of_mem _ (hslabC i p hp (by nlinarith [norm_nonneg p.1]))) (hx i)
      · rintro ⟨h1, -⟩
        refine Or.inl ⟨h1, fun h2 => ?_⟩
        obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 h2
        exact hx i (mem_image_of_mem _ (hslabC i p hp
          (((D.isMeridianChart i).nonneg_iff (D.slab_subset i hp)).1 h1)))
    · push Not at hx
      obtain ⟨i, p, hp, rfl⟩ := hx
      obtain ⟨h1, h2⟩ := hFΨ i p hp
      have hp1 := mem_closedBall_zero_iff.1 hp.1
      have h3 : 0 ≤ h (D.chart i p) := ((D.isMeridianChart i).nonneg_iff (hCW i hp).1).2 hp1
      have h4 : (∃ hx : 0 ≤ h (F (D.chart i p)), (⟨F (D.chart i p), hx⟩ : {x // 0 ≤ h x}) ∈
          Published2.DiscSlabs.cut (slabMap D)) ↔ D.height i ≤ |(Ψ i p).2| := by
        refine ⟨fun ⟨h4, h5⟩ => not_lt.1 fun h6 => (hcut _).1 h5 i (Ψ i p) ?_ h6 h1.symm,
          fun h4 => ⟨(hpos _).2 h3, (hcut _).2 fun j q hq hq' h5 => ?_⟩⟩
        · rw [hΨ1]
          exact hp1
        · obtain ⟨rfl, rfl⟩ := hone i _ h2 j q ⟨mem_closedBall_zero_iff.2
            (by linarith [D.height_pos j]), abs_le.1 hq'.le⟩ (h5.trans h1)
          exact hq'.not_ge h4
      rw [h4, hΨ i p hp1]
      constructor
      · rintro (⟨-, h5⟩ | ⟨j, q, hq, h5, h6⟩)
        · rw [handleModel_of_le (D.height_pos i) (le_of_lt (not_le.1 fun h6 => h5 (D.mem_slabs
            ⟨mem_closedBall_zero_iff.2 (by linarith [D.height_pos i]), abs_le.1 h6⟩)))]
          nlinarith [norm_nonneg p.1]
        · obtain ⟨rfl, rfl⟩ := hone i p hp j q hq h6
          exact h5
      · intro h5
        by_cases h6 : D.chart i p ∈ D.slabs
        · obtain ⟨j, q, hq, h7⟩ := mem_iUnion.1 h6
          obtain ⟨rfl, rfl⟩ := hone i p hp j q hq h7
          exact Or.inr ⟨i, q, hq, h5, rfl⟩
        · exact Or.inl ⟨h3, h6⟩
  refine ⟨F, hpos, fun x hx => hF0 x ?_, ?_⟩
  · rintro i ⟨p, hp, rfl⟩
    exact hx i ((D.chart i).map_source (hCW i hp).1)
  · ext y
    obtain ⟨x, rfl⟩ := F.surjective y
    rw [F.injective.mem_set_image, hside]
    refine ⟨fun ⟨hx, h1⟩ => ⟨_, h1, rfl⟩, ?_⟩
    rintro ⟨⟨y, hy⟩, h1, rfl⟩
    exact ⟨hy, h1⟩

end Published2.Links.DiscSlabs
