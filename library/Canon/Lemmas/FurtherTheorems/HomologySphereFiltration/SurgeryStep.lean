/-
Clasper surgery on a closed 3-manifold as clasper surgery on the punctured manifold.
-/
import Canon.Lemmas.Clasper.FramedDehnExists
import Canon.Lemmas.Clasper.FramedSurgeryReindex
import Canon.Lemmas.Clasper.StackedTrees
import Canon.Lemmas.Clasper.SurgeryFamilyIndependence
import Canon.Lemmas.Clasper.SurgeryIndependence
import Canon.Lemmas.FiniteTypeFoundations.Topology.DisjointSurgeries
import Canon.Lemmas.FiniteTypeFoundations.Topology.Filling.WindowSurgery
import Canon.Lemmas.FiniteTypeFoundations.Topology.RegluingRestrict
import Canon.Lemmas.FurtherTheorems.HomologySphereFiltration.Puncture
import Canon.Lemmas.FurtherTheorems.HomologySphereFiltration.SmoothRegluing

/-!
# Surgery on a punctured manifold

A graph clasper with a node in a closed oriented 3-manifold misses some ball.  Surgery along it
turns the manifold without this ball into the result without the image of the ball.

## Main results

* `FurtherTheorems.HomologySphereFiltration.exists_notMem_carrier`: a point off the clasper.
* `FurtherTheorems.HomologySphereFiltration.exists_isYkSurgery_puncture`: the surgery.
-/

open Set Topology TopManifold TopologicalSpace Module Metric Clasper
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheorems.HomologySphereFiltration

open FiniteTypeFoundations

section Off

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M} {γ : Set M}

/-- A point above the centre of a node is not on the clasper. -/
theorem exists_notMem_carrier (G : GraphClasper o γ) (hn : 0 < G.numNodes) :
    ∃ x, x ∉ G.carrier := by
  obtain ⟨ends, twist, χ, -, -, hleaf, hdisk, hnode, hedge, hinj, -⟩ := G.exists_atlas'
  let v : Fin G.numNodes := ⟨0, hn⟩
  let p : ℝ × ℂ := (1 / 2, 0)
  have hp : p ∈ chartDomain (nl := G.numLeaves) (nd := G.numDiskLeaves) (Sum.inr (Sum.inr v)) :=
    Or.inl ⟨by norm_num [p, abs_lt], by norm_num [p]⟩
  have key : ∀ c', ∀ p' ∈ chartDomain c', p'.1 = 0 → χ c' p' ≠ χ (Sum.inr (Sum.inr v)) p := by
    intro c' p' hp' h0 e
    rcases (hinj _ _ _ _ hp' hp).1 e with ⟨-, rfl⟩ | ⟨x, y, -, -, -, -, q, hq, -, hpq⟩
    · norm_num [p] at h0
    · have h2 : (stdFlip (twist (ends x).1) q).2 = 0 :=
        (mul_eq_zero.1 (congrArg Prod.snd hpq).symm).resolve_left (slotDir_ne_zero _)
      have hre := congrArg Complex.re h2
      have := hq.2.2.1
      unfold stdFlip at hre
      split at hre <;> simp at hre <;> linarith
  refine ⟨χ (Sum.inr (Sum.inr v)) p, ?_⟩
  rintro (((h | h) | h) | h) <;> obtain ⟨j, hj⟩ := mem_iUnion.1 h
  · rw [hleaf j] at hj
    obtain ⟨p', hp', e⟩ := hj
    exact key (Sum.inl j) p' (stdPiece_subset_chartDomain (Sum.inl j) hp') hp'.1.1 e
  · rw [hdisk j] at hj
    obtain ⟨p', hp', e⟩ := hj
    exact key (Sum.inr (Sum.inl j)) p' (stdPiece_subset_chartDomain (Sum.inr (Sum.inl j)) hp')
      hp'.1 e
  · rw [hnode j] at hj
    obtain ⟨p', hp', e⟩ := hj
    exact key (Sum.inr (Sum.inr j)) p' (stdPiece_subset_chartDomain (Sum.inr (Sum.inr j)) hp')
      hp'.1 e
  · have hx := hedge (ends.symm (j, false))
    rw [ends.apply_symm_apply] at hx
    rw [hx] at hj
    obtain ⟨p', hp', e⟩ := hj
    refine key _ p' (slotRot_image_stdBand_subset_chartDomain _ hp') ?_ e
    obtain ⟨q, hq, rfl⟩ := hp'
    exact hq.1

end Off

variable {N : Type} [TopologicalSpace N] [T2Space N] [ChartedSpace Space N]
  [IsManifold (𝓡 3) ∞ N] {oN : Manifold.Orientation (𝓡 3) N} {N' : Type} [TopologicalSpace N']
  [ChartedSpace Space N'] [IsManifold (𝓡 3) ∞ N'] {oN' : Manifold.Orientation (𝓡 3) N'}

/-- Surgery along solid tori is presented by a map and new solid tori. -/
theorem exists_isFramedSurgery_of_isTubeSurgery {ι : Type} {κ : ι → ℝ × ℂ → N}
    (h : IsTubeSurgery oN κ oN') :
    ∃ (f : N → N') (ν : ι → ℝ × ℂ → N'), IsFramedSurgery oN κ oN' f ν := by
  obtain ⟨c, e, L, T, hT, hD⟩ := h
  obtain ⟨f, ν, h⟩ := exists_isFramedSurgery_of_isOrientedDehnSurgery hD
  have hTκ : (fun x => T (e.symm x)) = κ := funext fun x => by rw [hT, e.apply_symm_apply]
  exact ⟨f, _, hTκ ▸ h.reindex e.symm⟩

/-- Smooth surgery is topological surgery, off every set which misses the solid tori. -/
theorem exists_regluing_of_isFramedSurgery {ι : Type} {κ : ι → ℝ × ℂ → N} {f : N → N'}
    {ν : ι → ℝ × ℂ → N'} (h : IsFramedSurgery oN κ oN' f ν) {L : Set N}
    (hL : ∀ x, ∀ q ∈ (univ : Set ℝ) ×ˢ ball (0 : ℂ) 1, κ x q ∉ L)
    [Nonempty ↥Lᶜ] [Nonempty ↥(f '' L)ᶜ] :
    ∃ (κ₀ : ι → ℝ × ℂ → ↥Lᶜ) (ψ₀ : ↥Lᶜ → ↥(f '' L)ᶜ) (σ₀ : ι → ℝ × ℂ → ↥(f '' L)ᶜ),
      IsOpenSolidTori κ₀ ∧ IsTopologicalRegluing κ₀ ψ₀ σ₀ ∧
      (∀ x, ∀ q ∈ (univ : Set ℝ) ×ˢ ball (0 : ℂ) 1, (κ₀ x q : N) = κ x q) ∧
      GraphClasper.tubeCores κ₀ = Subtype.val ⁻¹' GraphClasper.tubeCores κ ∧
      ∀ p : ↥Lᶜ, (p : N) ∉ GraphClasper.tubeCores κ → (ψ₀ p : N') = f p := by
  exact (isTopologicalRegluing_of_isFramedSurgery h).exists_restrict
    (isOpenSolidTori_comp_of_isFramedTubes h.1 (Homeomorph.refl N).isOpenEmbedding) hL

variable [SecondCountableTopology N] [CompactSpace N] [ConnectedSpace N] [T2Space N']
  [SecondCountableTopology N'] [CompactSpace N'] [ConnectedSpace N']

/-- **Surgery along a clasper, off a ball.**  If a closed manifold is the result of surgery along a
connected allowable clasper of another one, some punctured manifolds of the two are related by a
surgery of the degree of the clasper. -/
theorem exists_isYkSurgery_puncture {G : GraphClasper oN (∅ : Set N)} (hc : IsConnected G.carrier)
    (ha : G.IsAllowable) (h : G.IsSurgeryResult oN') :
    ∃ (i : Space → N) (i' : Space → N') (hi : IsReversedBall oN i) (hi' : IsReversedBall oN' i'),
      hi.puncture.IsYkSurgery G.numNodes hi'.puncture := by
  -- a ball off the clasper, and a smaller one in it
  obtain ⟨x, hx⟩ := exists_notMem_carrier G ((GraphClasper.isAllowable_iff_of_connected hc).1 ha).2
  obtain ⟨j, hj, hjG⟩ := exists_isReversedBall oN G.isCompact_carrier.isClosed.isOpen_compl ⟨x, hx⟩
  have hB : IsClosed (j '' closedBall 0 1) :=
    ((isCompact_closedBall _ _).image hj.contMDiff.continuous).isClosed
  obtain ⟨i, hi, hij⟩ := exists_isReversedBall oN (hj.isOpenEmbedding.isOpenMap _
    (isOpen_ball (x := (0 : Space)) (ε := 1))) ⟨j 0, 0, mem_ball_self one_pos, rfl⟩
  -- solid tori off the ball
  obtain ⟨U₀, κ₀, hκ₀, -⟩ := G.exists_isSurgeryTube_tube
  obtain ⟨V, κ₁, hκ₁, hV⟩ := hκ₀.exists_isSurgeryTube_subset hB.isOpen_compl
    fun y hy ⟨v, _, e⟩ => hjG ⟨v, rfl⟩ (e ▸ hy)
  obtain ⟨κ, hκ, -, hT⟩ := h.exists_isTubeSurgery hκ₁
  obtain ⟨f, ν, hf⟩ := exists_isFramedSurgery_of_isTubeSurgery hT
  have hiV : ∀ v, i v ∉ V := fun v hv => by
    obtain ⟨w, hw, e⟩ := hij ⟨v, rfl⟩
    exact (hV hv).1 ⟨w, ball_subset_closedBall hw, e⟩
  have hκV : ∀ x, ∀ q ∈ (univ : Set ℝ) ×ˢ ball (0 : ℂ) 1, κ x q ∈ V := fun x q hq =>
    hκ.apply_mem x q.1 (mem_ball_zero_iff.1 hq.2).le
  have hoff : ∀ v, i v ∈ (GraphClasper.tubeCores κ)ᶜ := fun v hv => by
    obtain ⟨x, t, e⟩ := mem_iUnion.1 hv
    exact hiV v (e ▸ hκV x _ ⟨trivial, mem_ball_self one_pos⟩)
  have hopen : IsOpen (GraphClasper.tubeCores κ)ᶜ :=
    hf.1.isCompact_tubeCores.isClosed.isOpen_compl
  have hi' : IsReversedBall oN' (f ∘ i) :=
    ⟨hf.2.1.comp_contMDiff hi.contMDiff hoff,
      fun v w e => hi.injective (hf.2.2.1 (hoff v) (hoff w) e), fun v =>
        (hf.2.2.2.1 _ (hoff v)).neg.comp (hi.reverses v)
          ((hf.2.1.contMDiffAt (hopen.mem_nhds (hoff v))).mdifferentiableAt (by simp))
          (hi.contMDiff.mdifferentiableAt (by simp))⟩
  refine ⟨i, f ∘ i, hi, hi', ?_⟩
  -- the piece outside the cube
  let U : Opens N := ⟨(i '' standardCube)ᶜ, hi.isClosed_image_standardCube.isOpen_compl⟩
  have hVU : V ⊆ U := fun y hy ⟨v, _, e⟩ => hiV v (e ▸ hy)
  have hUC : ∀ w ∈ U, w ∈ (i '' openCube)ᶜ := fun w hw ⟨p, hp, e⟩ =>
    hw ⟨p, (mem_openCube_iff.1 hp).1, e⟩
  have : Nonempty U := hc.nonempty.elim fun w hw => ⟨⟨w, hVU (hκ.carrier_subset_tube hw)⟩⟩
  let P : hi.puncture.InteriorPiece :=
    { space := { carrier := U, orientation := oN.restrictOpens U }
      map := fun w => (⟨w, hUC w w.2⟩ : ↥(i '' openCube)ᶜ)
      isOrientedPiece := hi.isOrientedPiece_puncture U (fun _ hw => hw) fun _ => rfl }
  have hc' : IsConnected (G.restrictOpens U (hκ.exists_isAtlas_of_subset hVU)).carrier := by
    rw [GraphClasper.carrier_restrictOpens]
    exact hc.preimage_of_isOpenMap Subtype.val_injective U.isOpen.isOpenMap_subtype_val
      fun y hy => ⟨⟨y, hVU (hκ.carrier_subset_tube hy)⟩, rfl⟩
  refine ⟨P, _, hc', (GraphClasper.isAllowable_iff_of_connected hc').2
    ((GraphClasper.isAllowable_iff_of_connected hc).1 ha), rfl, _, _, hκ.restrictOpens hVU, ?_⟩
  -- the surgery off the open cube
  have : Nonempty ↥(i '' openCube)ᶜ := hi.nonempty_outside.to_subtype
  have himg : f '' (i '' openCube) = (f ∘ i) '' openCube := (image_comp _ _ _).symm
  have : Nonempty ↥(f '' (i '' openCube))ᶜ := himg ▸ hi'.nonempty_outside.to_subtype
  have key := exists_regluing_of_isFramedSurgery hf (L := i '' openCube)
    fun x q hq ⟨p, _, e⟩ => hiV p (e ▸ hκV x q hq)
  rw [himg] at key
  obtain ⟨κ₀, ψ₀, σ₀, h1, h2, h3, h4, h5⟩ := key
  have hrel : IsSurgeryRelBoundary κ₀ hi.puncture.param hi'.puncture.param :=
    ⟨h1, fun p hp => hoff p (by rw [h4] at hp; exact hp), ψ₀, σ₀, h2,
      fun p => Subtype.ext (h5 _ (hoff p))⟩
  refine hrel.congr fun x q hq => Subtype.ext ?_
  show (opensLift U (κ x) q : N) = κ₀ x q
  rw [h3 x q hq, coe_opensLift (hVU (hκV x q hq))]

end FurtherTheorems.HomologySphereFiltration

end
