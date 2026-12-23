/-
Ends of open subsets of three-manifolds, and homeomorphisms of punctured spheres that match them.
-/
import Canon.Bridge.Proofs.KneserMilnor.Balls
import Canon.Bridge.Proofs.KneserMilnor.DiscTheorem
import Canon.Bridge.Proofs.KneserMilnor.Uniqueness.BallChart
import Canon.Bridge.Proofs.KneserMilnor.Uniqueness.Capping

/-!
# Ends and punctured spheres

An open subset `T` of a three-manifold has the collars `c j` as its ends when their positive halves
are disjoint subsets of `T`, their middle spheres are outside `T`, and the rest of `T` is compact.
Two trivial pieces with the same number of ends are homeomorphic by a map which takes collar to
collar, up to the antipodal map; this is the disc theorem for several balls of the three-sphere.

* `UniversalPairing.SphereGluing.Agree`,
  `UniversalPairing.SphereGluing.exists_homeomorph_of_agree`: partial homeomorphisms glue.
* `UniversalPairing.SphereGluing.exists_isMove_closedBalls`: the disc theorem for several balls.
* `UniversalPairing.SphereGluing.HasEnds` and its results `exists_charts`, `exists_match`, `sdiff`:
  ends, the balls which fill them, the homeomorphism of trivial pieces with the same number of ends,
  and the ends which arise when spheres are removed.
-/

open Set Metric Filter Function Topology KneserMilnor TopManifold

noncomputable section

namespace UniversalPairing.SphereGluing

/-- Three-space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The unit sphere of space. -/
private abbrev S2 := ↥(sphere (0 : E3) 1)

/-- The three-sphere. -/
private abbrev S3 := ↥(sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)

section Glue

variable {ι X X' : Type*} [TopologicalSpace X] [TopologicalSpace X']

/-- Two partial homeomorphisms agree when they are parts of one bijection. -/
def Agree (φ ψ : OpenPartialHomeomorph X X') : Prop :=
  EqOn φ ψ (φ.source ∩ ψ.source) ∧ φ.target ∩ ψ.target ⊆ φ '' (φ.source ∩ ψ.source)

theorem Agree.refl (φ : OpenPartialHomeomorph X X') : Agree φ φ :=
  ⟨fun _ _ => rfl, by rw [inter_self, inter_self, φ.image_source_eq_target]⟩

theorem Agree.symm {φ ψ : OpenPartialHomeomorph X X'} (h : Agree φ ψ) : Agree ψ φ :=
  ⟨inter_comm φ.source ψ.source ▸ h.1.symm, fun y hy => by
    obtain ⟨x, hx, rfl⟩ := h.2 hy.symm
    exact ⟨x, hx.symm, (h.1 hx).symm⟩⟩

/-- Partial homeomorphisms whose sources are disjoint, and whose targets are disjoint, agree. -/
theorem Agree.of_disjoint {φ ψ : OpenPartialHomeomorph X X'} (hs : Disjoint φ.source ψ.source)
    (ht : Disjoint φ.target ψ.target) : Agree φ ψ :=
  ⟨fun _ hx => (disjoint_left.1 hs hx.1 hx.2).elim, fun _ hy =>
    (disjoint_left.1 ht hy.1 hy.2).elim⟩

/-- Partial homeomorphisms which agree and whose sources and targets cover are parts of a
homeomorphism. -/
theorem exists_homeomorph_of_agree (φ : ι → OpenPartialHomeomorph X X')
    (hs : ∀ x, ∃ i, x ∈ (φ i).source) (ht : ∀ y, ∃ i, y ∈ (φ i).target)
    (h : ∀ i j, Agree (φ i) (φ j)) :
    ∃ Φ : X ≃ₜ X', ∀ i, EqOn Φ (φ i) (φ i).source := by
  choose a ha using hs
  choose b hb using ht
  let F : X → X' := fun x => φ (a x) x
  let G : X' → X := fun y => (φ (b y)).symm y
  have hF : ∀ i, EqOn F (φ i) (φ i).source := fun i x hx => (h _ _).1 ⟨ha x, hx⟩
  have hG : ∀ i, EqOn G (φ i).symm (φ i).target := fun i y hy => by
    obtain ⟨x, hx, hxy⟩ := (h (b y) i).2 ⟨hb y, hy⟩
    exact ((congrArg (φ (b y)).symm hxy.symm).trans ((φ (b y)).left_inv hx.1)).trans
      ((congrArg (φ i).symm (hxy.symm.trans ((h (b y) i).1 hx))).trans
        ((φ i).left_inv hx.2)).symm
  refine ⟨⟨⟨F, G, fun x => ?_, fun y => ?_⟩, ?_, ?_⟩, hF⟩
  · rw [hG _ ((φ (a x)).map_source (ha x)), (φ (a x)).left_inv (ha x)]
  · rw [hF _ ((φ (b y)).map_target (hb y)), (φ (b y)).right_inv (hb y)]
  · exact continuous_iff_continuousAt.2 fun x => ((φ (a x)).continuousAt (ha x)).congr
      (eventually_of_mem ((φ (a x)).open_source.mem_nhds (ha x)) fun z hz => (hF _ hz).symm)
  · exact continuous_iff_continuousAt.2 fun y => ((φ (b y)).symm.continuousAt (hb y)).congr
      (eventually_of_mem ((φ (b y)).open_target.mem_nhds (hb y)) fun z hz => (hG _ hz).symm)

end Glue

section Balls

variable {X : Type*} [TopologicalSpace X] [T2Space X] {U : Set X}

/-- Of two closed balls with coordinates inside a connected open set the first is carried to the
second by a move inside the set, up to the antipodal map. -/
theorem exists_isMove_closedBall (hU : IsOpen U) (hUc : IsPreconnected U)
    (hchart : ∀ x ∈ U, ∃ e : E3 → X, IsOpenEmbedding e ∧ x ∈ range e) {i k : E3 → X}
    (hi : IsOpenEmbedding i) (hk : IsOpenEmbedding k) (hiU : i '' closedBall 0 1 ⊆ U)
    (hkU : k '' closedBall 0 1 ⊆ U) :
    ∃ g : X ≃ₜ X, IsMove U g ∧ ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      ∀ z ∈ closedBall (0 : E3) 1, g (i z) = k (σ • z) := by
  obtain ⟨κ, hκ, hκU, -⟩ := exists_isOpenEmbedding_centred hU hchart
    (hiU (mem_image_of_mem i (mem_closedBall_self zero_le_one)))
  obtain ⟨g, hg, σ, hσ, hgi⟩ := exists_isMove_ball hU hUc hchart hi hiU hκ hκU
  obtain ⟨g', hg', σ', hσ', hgk⟩ := exists_isMove_ball hU hUc hchart hk hkU hκ hκU
  have hmul : σ' * σ = 1 ∨ σ' * σ = -1 := by
    rcases hσ with rfl | rfl <;> rcases hσ' with rfl | rfl <;> norm_num
  refine ⟨g.trans g'.symm, hg.trans hg'.symm, σ' * σ, hmul, fun z hz => ?_⟩
  rw [Homeomorph.trans_apply, hgi z hz, g'.symm_apply_eq, hgk]
  · rw [smul_smul, ← mul_assoc]
    rcases hσ' with rfl | rfl <;> norm_num
  · rcases hmul with h | h <;> rw [h] <;> simpa using hz

/-- Finitely many disjoint closed balls with coordinates in a connected open set are carried to
any others, up to antipodal maps. -/
theorem exists_isMove_closedBalls (hU : IsOpen U) (hUc : IsPreconnected U)
    (hchart : ∀ x ∈ U, ∃ e : E3 → X, IsOpenEmbedding e ∧ x ∈ range e) {ι : Type*} [Finite ι]
    {i k : ι → E3 → X} (hi : ∀ j, IsOpenEmbedding (i j)) (hk : ∀ j, IsOpenEmbedding (k j))
    (hiU : ∀ j, i j '' closedBall 0 1 ⊆ U) (hkU : ∀ j, k j '' closedBall 0 1 ⊆ U)
    (hid : Pairwise fun j l => Disjoint (i j '' closedBall 0 1) (i l '' closedBall 0 1))
    (hkd : Pairwise fun j l => Disjoint (k j '' closedBall 0 1) (k l '' closedBall 0 1)) :
    ∃ g : X ≃ₜ X, IsMove U g ∧ ∀ j, ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      ∀ z ∈ closedBall (0 : E3) 1, g (i j z) = k j (σ • z) := by
  classical
  have := Fintype.ofFinite ι
  have hcpt : ∀ j, IsCompact (k j '' closedBall 0 1) := fun j =>
    (isCompact_closedBall 0 1).image (hk j).continuous
  suffices h : ∀ s : Finset ι, IsPreconnected (U \ ⋃ j ∈ s, k j '' closedBall 0 1) ∧
      ∃ g : X ≃ₜ X, IsMove U g ∧ ∀ j ∈ s, ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
        ∀ z ∈ closedBall (0 : E3) 1, g (i j z) = k j (σ • z) by
    obtain ⟨-, g, hg, hgs⟩ := h Finset.univ
    exact ⟨g, hg, fun j => hgs j (Finset.mem_univ j)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨by simpa using hUc, Homeomorph.refl X, .refl, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨hC, g, hg, hgs⟩ := ih
    set C := U \ ⋃ j ∈ s, k j '' closedBall 0 1 with hCdef
    have hCo : IsOpen C := hU.sdiff (s.finite_toSet.isCompact_biUnion fun j _ => hcpt j).isClosed
    have hne : ∀ j ∈ s, j ≠ a := fun j hj h => ha (h ▸ hj)
    have hkC : k a '' closedBall 0 1 ⊆ C := subset_sdiff.2 ⟨hkU a,
      disjoint_iUnion₂_right.2 fun j hj => hkd (hne j hj).symm⟩
    have hgC : (g ∘ i a) '' closedBall 0 1 ⊆ C := by
      rintro _ ⟨z, hz, rfl⟩
      refine ⟨hg.apply_mem (hiU a (mem_image_of_mem _ hz)), fun h => ?_⟩
      obtain ⟨j, hj, w, hw, hwz⟩ := mem_iUnion₂.1 h
      obtain ⟨σ, hσ, hσj⟩ := hgs j hj
      have hσw : σ • w ∈ closedBall (0 : E3) 1 := by rcases hσ with rfl | rfl <;> simpa using hw
      have h1 := hσj _ hσw
      rw [smul_smul, show σ * σ = 1 by rcases hσ with rfl | rfl <;> norm_num, one_smul, hwz] at h1
      exact disjoint_left.1 (hid (hne j hj)) (mem_image_of_mem _ hσw)
        (g.injective h1 ▸ mem_image_of_mem _ hz)
    obtain ⟨G, hG, σ, hσ, hGk⟩ := exists_isMove_closedBall hCo hC (fun x hx => hchart x hx.1)
      (g.isOpenEmbedding.comp (hi a)) (hk a) hgC hkC
    have hins : U \ ⋃ j ∈ insert a s, k j '' closedBall 0 1 = C \ k a '' closedBall 0 1 := by
      rw [Finset.set_biUnion_insert, union_comm, ← sdiff_sdiff]
    refine ⟨?_, g.trans G, hg.trans (hG.mono sdiff_subset), fun j hj => ?_⟩
    · obtain ⟨c, hc, hcC⟩ := (isCompact_closedBall (0 : E3) 1).exists_cthickening_subset_open
        (hCo.preimage (hk a).continuous) (image_subset_iff.1 hkC)
      rw [cthickening_closedBall hc.le zero_le_one] at hcC
      rw [hins]
      exact isPreconnected_diff_image_closedBall (hk a) hC one_pos (lt_add_of_pos_left 1 hc)
        (image_subset_iff.2 hcC)
    · rcases Finset.mem_insert.1 hj with rfl | hj
      · exact ⟨σ, hσ, hGk⟩
      · obtain ⟨τ, hτ, hτj⟩ := hgs j hj
        refine ⟨τ, hτ, fun z hz => ?_⟩
        rw [Homeomorph.trans_apply, hτj z hz]
        refine hG.apply_of_notMem fun h => h.2 (mem_biUnion (x := j) hj
          (mem_image_of_mem _ ?_))
        rcases hτ with rfl | rfl <;> simpa using hz

end Balls

section Sphere

private theorem isTopologicalManifold_S3 : IsTopologicalManifold 3 S3 :=
  .of_chartedSpace_euclideanSpace

private theorem isOpenEmbedding_symm_of_target {p : S3} {A : OpenPartialHomeomorph S3 E3}
    (hs : A.source = {p}ᶜ) (ht : A.target = univ) :
    IsOpenEmbedding A.symm ∧ range A.symm = {p}ᶜ := by
  refine ⟨A.symm.isOpenEmbedding (by simpa using ht), ?_⟩
  rw [← image_univ, ← ht, ← hs]
  exact A.toPartialEquiv.symm.image_source_eq_target

/-- Of two closed balls with coordinates in the three-sphere the first is carried to the second,
with its coordinates, by a homeomorphism. -/
theorem exists_homeomorph_closedBall {i k : E3 → S3} (hi : IsOpenEmbedding i)
    (hk : IsOpenEmbedding k) :
    ∃ g : S3 ≃ₜ S3, ∀ z ∈ closedBall (0 : E3) 1, g (i z) = k z := by
  obtain ⟨Θ, hΘs, hΘt, hΘ⟩ := exists_sphere_homeomorph_inversion hi
  obtain ⟨Ξ, hΞs, hΞt, hΞ⟩ := exists_sphere_homeomorph_inversion hk
  obtain ⟨hΘo, hΘr⟩ := isOpenEmbedding_symm_of_target hΘs hΘt
  obtain ⟨hΞo, hΞr⟩ := isOpenEmbedding_symm_of_target hΞs hΞt
  obtain ⟨g, hg⟩ := exists_homeomorph_extending_punctures isTopologicalManifold_S3
    isTopologicalManifold_S3 hΘo (by rw [hΘr, compl_compl]; exact finite_singleton _) hΞo
    (by rw [hΞr, compl_compl]; exact finite_singleton _)
  refine ⟨g, fun z hz => ?_⟩
  rcases eq_or_ne z 0 with rfl | hz0
  · by_contra hne
    obtain ⟨w, hw⟩ : g (i 0) ∈ range Ξ.symm := hΞr.symm ▸ hne
    have h1 : Θ.symm w ∈ ({i 0}ᶜ : Set S3) := hΘr ▸ mem_range_self w
    exact h1 (g.injective ((hg w).trans hw))
  · have hz1 := mem_closedBall_zero_iff.1 hz
    rw [← Θ.left_inv (x := i z) (by rw [hΘs]; exact fun h => hz0 (hi.injective h)), hΘ z hz0 hz1,
      hg, ← hΞ z hz0 hz1, Ξ.left_inv (by rw [hΞs]; exact fun h => hz0 (hk.injective h))]

end Sphere

section Ends

variable {X X' E : Type*} [TopologicalSpace X] [TopologicalSpace X']

/-- The ends of the open set `T` are the positive halves of the collars `c j`. -/
structure HasEnds (T : Set X) (c : E → S2 × ℝ → X) : Prop where
  /-- The set is open. -/
  isOpen : IsOpen T
  /-- The collars are open embeddings. -/
  isOpenEmbedding : ∀ j, IsOpenEmbedding (c j)
  /-- The positive halves lie in the set. -/
  mem : ∀ j u t, 0 < t → c j (u, t) ∈ T
  /-- The middle spheres lie outside it. -/
  notMem : ∀ j u, c j (u, 0) ∉ T
  /-- Different halves are disjoint. -/
  disjoint : Pairwise fun j k => Disjoint (c j '' univ ×ˢ Ioi 0) (c k '' univ ×ˢ Ioi 0)
  /-- There are no further ends. -/
  isCompact : IsCompact (T \ ⋃ j, c j '' univ ×ˢ Ioo 0 1)

/-- A punctured open set as a partial homeomorphism. -/
theorem exists_openPartialHomeomorph [Nonempty X] {T : Set X} {f : X → X'} (hT : IsOpen T)
    (hf : IsPuncturing T f) :
    ∃ φ : OpenPartialHomeomorph X X', φ.source = T ∧ φ.target = f '' T ∧ ∀ x, φ x = f x :=
  ⟨.ofContinuousOpenRestrict (hf.injOn.bijOn_image.toPartialEquiv f T (f '' T)) hf.continuousOn
    hf.1.isOpenMap hT, rfl, rfl, fun _ => rfl⟩

private theorem exists_eq_smul {z : E3} (hz : z ≠ 0) : ∃ u : S2, ‖z‖ • (u : E3) = z :=
  ⟨⟨‖z‖⁻¹ • z, by simp [norm_smul, norm_ne_zero_iff.2 hz]⟩,
    smul_inv_smul₀ (norm_ne_zero_iff.2 hz) z⟩

variable {T : Set X} {c : E → S2 × ℝ → X} [T2Space X]

/-- In a compact manifold less finitely many points the ends are balls round the missing points. -/
theorem HasEnds.exists_charts [Finite E] (h : HasEnds T c) {Y : Type*} [TopologicalSpace Y]
    [CompactSpace Y] (hY : IsTopologicalManifold 3 Y) {f : X → Y} (hf : IsPuncturing T f) :
    ∃ i : E → E3 → Y, (∀ j, IsOpenEmbedding (i j)) ∧
      (∀ j (u : S2) t, 0 < t → i j (t • (u : E3)) = f (c j (u, t))) ∧
      (Pairwise fun j k => Disjoint (range (i j)) (range (i k))) ∧
      (f '' T)ᶜ = range fun j => i j 0 := by
  have := hY.t2Space
  have key : ∀ j, ∃ p ∈ (f '' T)ᶜ, ∃ i : E3 → Y, IsOpenEmbedding i ∧ i 0 = p ∧
      ∀ (u : S2) (t : ℝ), 0 < t → i (t • (u : E3)) = f (c j (u, t)) := by
    intro j
    have hc := h.isOpenEmbedding j
    refine exists_endChart hY (ψ := fun q => f (c j q)) ?_ hf.2 (disjoint_left.2 ?_) fun y hy => ?_
    · refine hf.1.comp (f := fun q : ↥((univ : Set S2) ×ˢ Ioi (0 : ℝ)) =>
        (⟨c j q, h.mem j _ _ q.2.2⟩ : T)) ?_
      exact IsOpenEmbedding.of_comp _ h.isOpen.isOpenEmbedding_subtypeVal
        (hc.comp (isOpen_univ.prod isOpen_Ioi).isOpenEmbedding_subtypeVal)
    · rintro _ ⟨q, hq, rfl⟩ hn
      exact hn ⟨_, h.mem j q.1 q.2 hq.2, rfl⟩
    · by_cases hyT : y ∈ f '' T
      swap
      · exact .inr hyT
      obtain ⟨x, hx, rfl⟩ := hyT
      refine .inl ?_
      by_contra hn
      set K := c j '' univ ×ˢ Icc 0 1
      have hK : IsClosed K :=
        ((isCompact_univ.prod isCompact_Icc).image hc.continuous).isClosed
      have hxK : x ∉ K := by
        rintro ⟨⟨u, t⟩, ⟨-, ht⟩, rfl⟩
        exact hn ⟨(u, t), ⟨trivial, ht.1.lt_of_ne fun h0 => h.notMem j u (h0 ▸ hx), ht.2⟩, rfl⟩
      obtain ⟨_, ⟨a, ha, rfl⟩, ⟨⟨u, t⟩, ⟨-, ht⟩, hb⟩⟩ := mem_closure_iff.1 hy _
        (hf.isOpen_image sdiff_subset (h.isOpen.sdiff hK)) (mem_image_of_mem f ⟨hx, hxK⟩)
      exact ha.2 ⟨(u, t), ⟨trivial, ht.1.le, ht.2⟩, hf.injOn (h.mem j u t ht.1) ha.1 hb⟩
  choose p hp i hi hip hic using key
  have hip' : ∀ j, i j 0 ∈ (f '' T)ᶜ := fun j => (hip j).symm ▸ hp j
  have hdense : Dense (f '' T) := compl_compl (f '' T) ▸ dense_compl_finite hY hf.2
  -- off the centre the values are in the image
  have hval : ∀ j z, i j z ∈ f '' T → ∃ (u : S2) (t : ℝ), 0 < t ∧ t • (u : E3) = z := by
    intro j z hz
    have hz0 : z ≠ 0 := fun h0 => hip' j (h0 ▸ hz)
    obtain ⟨u, hu⟩ := exists_eq_smul hz0
    exact ⟨u, ‖z‖, norm_pos_iff.2 hz0, hu⟩
  refine ⟨i, hi, hic, fun j k hjk => ?_, ?_⟩
  · by_contra hn
    obtain ⟨y, hyj, hyk⟩ := not_disjoint_iff.1 hn
    obtain ⟨y', ⟨⟨z, hz⟩, ⟨w, hw⟩⟩, hy'⟩ := hdense.inter_open_nonempty _
      ((hi j).isOpen_range.inter (hi k).isOpen_range) ⟨y, hyj, hyk⟩
    obtain ⟨u, t, ht, rfl⟩ := hval j z (hz ▸ hy')
    obtain ⟨v, s, hs, rfl⟩ := hval k w (hw ▸ hy')
    rw [hic j u t ht] at hz
    rw [hic k v s hs] at hw
    refine disjoint_left.1 (h.disjoint hjk) ⟨(u, t), ⟨trivial, ht⟩, rfl⟩
      ⟨(v, s), ⟨trivial, hs⟩, ?_⟩
    exact hf.injOn (h.mem k v s hs) (h.mem j u t ht) (hw.trans hz.symm)
  · refine subset_antisymm (fun y hy => ?_) (range_subset_iff.2 hip')
    set K := T \ ⋃ j, c j '' univ ×ˢ Ioo 0 1
    have hW : IsClosed (f '' K ∪ ⋃ j, i j '' closedBall 0 1) :=
      (h.isCompact.image_of_continuousOn (hf.continuousOn.mono sdiff_subset)).isClosed.union
        (isClosed_iUnion_of_finite fun j =>
          ((isCompact_closedBall 0 1).image (hi j).continuous).isClosed)
    have hsub : f '' T ⊆ f '' K ∪ ⋃ j, i j '' closedBall 0 1 := by
      rintro _ ⟨x, hx, rfl⟩
      by_cases hxK : x ∈ ⋃ j, c j '' univ ×ˢ Ioo 0 1
      · obtain ⟨j, ⟨u, t⟩, ⟨-, ht⟩, rfl⟩ := mem_iUnion.1 hxK
        refine .inr (mem_iUnion.2 ⟨j, t • (u : E3), ?_, hic j u t ht.1⟩)
        rw [mem_closedBall_zero_iff, norm_smul, mem_sphere_zero_iff_norm.1 u.2, mul_one,
          Real.norm_of_nonneg ht.1.le]
        exact ht.2.le
      · exact .inl ⟨x, ⟨hx, hxK⟩, rfl⟩
    rcases hW.closure_subset_iff.2 hsub (hdense y) with ⟨x, hx, rfl⟩ | h1
    · exact absurd ⟨x, hx.1, rfl⟩ hy
    · obtain ⟨j, z, -, rfl⟩ := mem_iUnion.1 h1
      refine ⟨j, ?_⟩
      by_contra hne
      obtain ⟨u, hu⟩ := exists_eq_smul (z := z) fun h0 => hne (by rw [h0])
      have hz : 0 < ‖z‖ := norm_pos_iff.2 fun h0 => hne (by rw [h0])
      refine hy ⟨c j (u, ‖z‖), h.mem j u _ hz, ?_⟩
      rw [← hic j u _ hz, hu]

/-- **Holed spheres with equally many ends are homeomorphic**, so that the ends correspond up to
the antipodal map, which does not occur at one end chosen beforehand. -/
theorem HasEnds.exists_match [T2Space X'] [Finite E] (h : HasEnds T c) (hT : IsTrivialPiece T)
    {T' : Set X'} {c' : E → S2 × ℝ → X'} (h' : HasEnds T' c') (hT' : IsTrivialPiece T') (j₀ : E) :
    ∃ β : OpenPartialHomeomorph X X', β.source = T ∧ β.target = T' ∧
      ∀ j, ∃ s : S2 → S2, (s = id ∨ j ≠ j₀ ∧ s = fun u => -u) ∧
        ∀ u, ∀ t ∈ Ioc (0 : ℝ) 1, β (c j (u, t)) = c' j (s u, t) := by
  classical
  obtain ⟨u₀⟩ : Nonempty S2 := (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
  have : Nonempty X := ⟨c j₀ (u₀, 0)⟩
  have : Nonempty X' := ⟨c' j₀ (u₀, 0)⟩
  obtain ⟨f, hf⟩ := hT
  obtain ⟨f', hf'⟩ := hT'
  obtain ⟨i, hi, hic, hid, hiZ⟩ := h.exists_charts isTopologicalManifold_S3 hf
  obtain ⟨i', hi', hic', hid', hiZ'⟩ := h'.exists_charts isTopologicalManifold_S3 hf'
  obtain ⟨φ, hφs, hφt, hφ⟩ := exists_openPartialHomeomorph h.isOpen hf
  obtain ⟨φ', hφs', hφt', hφ'⟩ := exists_openPartialHomeomorph h'.isOpen hf'
  -- the first ball, then the others off it
  obtain ⟨g₀, hg₀⟩ := exists_homeomorph_closedBall (hi j₀) (hi' j₀)
  set U : Set S3 := (i' j₀ '' closedBall 0 1)ᶜ
  have hUo : IsOpen U :=
    ((isCompact_closedBall 0 1).image (hi' j₀).continuous).isClosed.isOpen_compl
  have hcon : PreconnectedSpace S3 := Subtype.preconnectedSpace
    (isPreconnected_sphere (Module.one_lt_rank_of_one_lt_finrank (by simp)) 0 1)
  have hUc : IsPreconnected U := by
    rw [show U = univ \ i' j₀ '' closedBall 0 1 from compl_eq_univ_sdiff _]
    exact isPreconnected_diff_image_closedBall (hi' j₀) isPreconnected_univ one_pos one_lt_two
      (subset_univ _)
  obtain ⟨Ξ, hΞs, hΞt, -⟩ := exists_sphere_homeomorph_inversion (hi' j₀)
  obtain ⟨hΞo, hΞr⟩ := isOpenEmbedding_symm_of_target hΞs hΞt
  have hball : ∀ {Y : Type _} {a b : E3 → Y}, Disjoint (range a) (range b) →
      Disjoint (a '' closedBall 0 1) (b '' closedBall 0 1) := fun hd =>
    hd.mono (image_subset_range _ _) (image_subset_range _ _)
  obtain ⟨g₁, hg₁, hg₁i⟩ := exists_isMove_closedBalls hUo hUc
    (fun x hx => ⟨Ξ.symm, hΞo, hΞr.symm ▸ fun h0 =>
      hx ⟨0, mem_closedBall_self zero_le_one, h0.symm⟩⟩)
    (ι := {j // j ≠ j₀}) (i := fun j => g₀ ∘ i j) (k := fun j => i' j)
    (fun j => g₀.isOpenEmbedding.comp (hi j)) (fun j => hi' j) (by
      rintro ⟨j, hj⟩ _ ⟨z, hz, rfl⟩ ⟨w, hw, hwz⟩
      rw [← hg₀ w hw] at hwz
      exact disjoint_left.1 (hid (Ne.symm hj)) ⟨w, g₀.injective hwz⟩ ⟨z, rfl⟩) (by
      rintro ⟨j, hj⟩ _ ⟨z, hz, rfl⟩ ⟨w, hw, hwz⟩
      exact disjoint_left.1 (hid' (Ne.symm hj)) ⟨w, hwz⟩ ⟨z, rfl⟩) (fun j k hjk => by
      refine hball ?_
      rw [range_comp, range_comp]
      exact disjoint_image_of_injective g₀.injective (hid fun h => hjk (Subtype.ext h)))
    fun j k hjk => hball (hid' fun h => hjk (Subtype.ext h))
  set g := g₀.trans g₁ with hg
  have hgi : ∀ j, ∃ s : S2 → S2, (s = id ∨ j ≠ j₀ ∧ s = fun u => -u) ∧
      ∀ (u : S2), ∀ t ∈ Icc (0 : ℝ) 1, g (i j (t • (u : E3))) = i' j (t • (s u : E3)) := by
    intro j
    have hmem : ∀ u : S2, ∀ t ∈ Icc (0 : ℝ) 1, t • (u : E3) ∈ closedBall (0 : E3) 1 :=
      fun u t ht => by
        rw [mem_closedBall_zero_iff, norm_smul, mem_sphere_zero_iff_norm.1 u.2, mul_one,
          Real.norm_of_nonneg ht.1]
        exact ht.2
    by_cases hj : j = j₀
    · subst hj
      refine ⟨id, .inl rfl, fun u t ht => ?_⟩
      rw [hg, Homeomorph.trans_apply, hg₀ _ (hmem u t ht)]
      exact hg₁.apply_of_notMem fun hn => hn (mem_image_of_mem _ (hmem u t ht))
    · obtain ⟨σ, rfl | rfl, hσi⟩ := hg₁i ⟨j, hj⟩
      · exact ⟨id, .inl rfl, fun u t ht => by simpa [hg] using hσi _ (hmem u t ht)⟩
      · exact ⟨_, .inr ⟨hj, rfl⟩, fun u t ht => by simpa [hg] using hσi _ (hmem u t ht)⟩
  have hg0 : ∀ j, g (i j 0) = i' j 0 := fun j => by
    obtain ⟨s, -, hs⟩ := hgi j
    simpa using hs u₀ 0 (by simp)
  have hgT : ∀ y, g y ∈ f' '' T' ↔ y ∈ f '' T := by
    intro y
    rw [← not_iff_not, ← mem_compl_iff, ← mem_compl_iff, hiZ, hiZ']
    exact ⟨fun ⟨j, hj⟩ => ⟨j, g.injective ((hg0 j).trans hj)⟩,
      fun ⟨j, hj⟩ => ⟨j, (hg0 j).symm.trans (congrArg g hj)⟩⟩
  refine ⟨φ.trans (g.toOpenPartialHomeomorph.trans φ'.symm), ?_, ?_, fun j => ?_⟩
  · ext x
    simp only [OpenPartialHomeomorph.trans_source, Homeomorph.toOpenPartialHomeomorph_source,
      OpenPartialHomeomorph.symm_source, univ_inter, mem_inter_iff, mem_preimage, hφs, hφt', hφ,
      Homeomorph.toOpenPartialHomeomorph_apply, hgT, and_iff_left_iff_imp]
    exact mem_image_of_mem f
  · ext x
    simp only [OpenPartialHomeomorph.trans_target, Homeomorph.toOpenPartialHomeomorph_target,
      OpenPartialHomeomorph.symm_target, mem_inter_iff, mem_preimage, hφs', hφt,
      OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.symm_symm,
      OpenPartialHomeomorph.coe_trans, comp_apply, hφ', and_iff_left_iff_imp,
      preimage_univ, inter_univ]
    intro hx
    have := (hgT (g.symm (f' x))).1 (by simpa using mem_image_of_mem f' hx)
    exact this
  · obtain ⟨s, hs, hsi⟩ := hgi j
    refine ⟨s, hs, fun u t ht => ?_⟩
    simp only [OpenPartialHomeomorph.coe_trans, comp_apply, hφ,
      Homeomorph.toOpenPartialHomeomorph_apply]
    rw [← hic j u t ht.1, hsi u t ⟨ht.1.le, ht.2⟩, hic' j (s u) t ht.1, ← hφ']
    exact φ'.left_inv (by rw [hφs']; exact h'.mem j _ t ht.1)

end Ends

section Sides

variable {X E ι : Type*} [TopologicalSpace X]

/-- A collar seen from one of its two sides. -/
def side (d : S2 × ℝ → X) (b : Bool) (q : S2 × ℝ) : X :=
  d (q.1, bif b then q.2 else -q.2)

private theorem isOpenEmbedding_side {d : S2 × ℝ → X} (hd : IsOpenEmbedding d) (b : Bool) :
    IsOpenEmbedding (side d b) := by
  cases b
  · exact hd.comp ((Homeomorph.refl S2).prodCongr (Homeomorph.neg ℝ)).isOpenEmbedding
  · exact hd

omit [TopologicalSpace X] in
private theorem range_side (d : S2 × ℝ → X) (b : Bool) : range (side d b) ⊆ range d := by
  rintro _ ⟨q, rfl⟩
  exact mem_range_self _

omit [TopologicalSpace X] in
/-- The middle part of a collar is made of the middle sphere and its sides. -/
theorem image_Ioo_eq_sides (d : S2 × ℝ → X) : d '' univ ×ˢ Ioo (-1) 1 =
    (range fun u => d (u, 0)) ∪ ⋃ b, side d b '' univ ×ˢ Ioo 0 1 := by
  ext x
  constructor
  · rintro ⟨⟨u, t⟩, ⟨-, ht⟩, rfl⟩
    rcases lt_trichotomy t 0 with h | rfl | h
    · exact .inr (mem_iUnion.2 ⟨false, (u, -t), ⟨trivial, neg_pos.2 h, neg_lt.1 ht.1⟩, by
        simp [side]⟩)
    · exact .inl ⟨u, rfl⟩
    · exact .inr (mem_iUnion.2 ⟨true, (u, t), ⟨trivial, h, ht.2⟩, rfl⟩)
  · rintro (⟨u, rfl⟩ | h)
    · exact ⟨(u, 0), ⟨trivial, by norm_num⟩, rfl⟩
    · obtain ⟨b, ⟨u, t⟩, ⟨-, ht⟩, rfl⟩ := mem_iUnion.1 h
      refine ⟨(u, _), ⟨trivial, ?_⟩, rfl⟩
      cases b
      · exact ⟨neg_lt_neg ht.2, (neg_neg_of_pos ht.1).trans one_pos⟩
      · exact ⟨neg_one_lt_zero.trans ht.1, ht.2⟩

variable [T2Space X] {T : Set X} {c : E → S2 × ℝ → X}

/-- When spheres with disjoint collars are removed, the two sides of each become ends. -/
theorem HasEnds.sdiff (h : HasEnds T c) [Finite ι] {d : ι → S2 × ℝ → X}
    (hd : ∀ l, IsOpenEmbedding (d l)) (hdT : ∀ l, range (d l) ⊆ T)
    (hdc : ∀ l j, Disjoint (range (d l)) (c j '' univ ×ˢ Ioi 0))
    (hdd : Pairwise fun l m => Disjoint (range (d l)) (range (d m))) :
    HasEnds (T \ ⋃ l, range fun u => d l (u, 0))
      (Sum.elim c fun p : ι × Bool => side (d p.1) p.2) where
  isOpen := h.isOpen.sdiff <| isClosed_iUnion_of_finite fun l =>
    (isCompact_range ((hd l).continuous.comp (by fun_prop))).isClosed
  isOpenEmbedding := by
    rintro (j | ⟨l, b⟩)
    exacts [h.isOpenEmbedding j, isOpenEmbedding_side (hd l) b]
  mem := by
    rintro (j | ⟨l, b⟩) u t ht
    · refine ⟨h.mem j u t ht, fun hn => ?_⟩
      obtain ⟨l, v, hv⟩ := mem_iUnion.1 hn
      exact disjoint_left.1 (hdc l j) ⟨(v, 0), hv⟩ ⟨(u, t), ⟨trivial, ht⟩, rfl⟩
    · refine ⟨hdT l (range_side _ b ⟨_, rfl⟩), fun hn => ?_⟩
      obtain ⟨m, v, hv⟩ := mem_iUnion.1 hn
      obtain rfl | hne := eq_or_ne m l
      · have := congrArg Prod.snd ((hd m).injective hv)
        cases b
        · exact ht.ne' (neg_eq_zero.1 this.symm)
        · exact ht.ne this
      · exact disjoint_left.1 (hdd hne) ⟨(v, 0), hv⟩ (range_side _ b ⟨_, rfl⟩)
  notMem := by
    rintro (j | ⟨l, b⟩) u hn
    · exact h.notMem j u hn.1
    · exact hn.2 (mem_iUnion.2 ⟨l, u, by cases b <;> simp [side]⟩)
  disjoint := by
    have hside : ∀ l b, side (d l) b '' univ ×ˢ Ioi 0 ⊆ range (d l) := fun l b =>
      (image_subset_range _ _).trans (range_side _ b)
    rintro (j | ⟨l, b⟩) (k | ⟨m, b'⟩) hne
    · exact h.disjoint fun h => hne (h ▸ rfl)
    · exact ((hdc m j).mono_left (hside m b')).symm
    · exact (hdc l k).mono_left (hside l b)
    · obtain rfl | hlm := eq_or_ne l m
      · refine disjoint_left.2 ?_
        rintro _ ⟨⟨u, t⟩, ⟨-, ht⟩, rfl⟩ ⟨⟨v, s⟩, ⟨-, hs⟩, hvs⟩
        have h1 := congrArg Prod.snd ((hd l).injective hvs)
        have ht' : 0 < t := ht
        have hs' : 0 < s := hs
        cases b <;> cases b' <;> simp at h1 hne <;> linarith
      · exact (hdd hlm).mono (hside l b) (hside m b')
  isCompact := by
    have := h.isCompact.diff (isOpen_iUnion fun l =>
      (hd l).isOpenMap _ (isOpen_univ.prod isOpen_Ioo) : IsOpen (⋃ l, d l '' univ ×ˢ Ioo (-1) 1))
    convert this using 1
    simp only [image_Ioo_eq_sides, iUnion_union_distrib, iUnion_sum, Sum.elim_inl, Sum.elim_inr,
      iUnion_prod', sdiff_sdiff]
    congr 1
    ext x
    simp only [mem_union]
    tauto

end Sides

end UniversalPairing.SphereGluing
