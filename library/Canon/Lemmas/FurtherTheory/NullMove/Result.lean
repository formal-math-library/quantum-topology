/-
The result of simultaneous surgery on claspers exists and is unique.
-/
import Canon.Lemmas.Clasper.FramedSurgeryResult
import Canon.Lemmas.Clasper.StackedTrees
import Canon.Lemmas.FurtherTheory.NullMove.Comparison
import Canon.Lemmas.FurtherTheory.NullMove.Existence
import Canon.Lemmas.FurtherTheory.NullMove.Transfer
import Canon.Lemmas.SkeinStructure.LoopExpansion.NullType.ClasperSystems
import Canon.Lemmas.StatementNotions.NullType.TwistedFar

/-!
# The result of simultaneous surgery on claspers

Let `K` be a knot in an oriented 3-manifold and `G i` claspers in its complement.  Simultaneous
surgery on the claspers with `i ∈ I` has one result, up to orientation-preserving diffeomorphism of
the manifold and isotopy of the knot.  In a closed oriented 3-manifold it has a result if the
claspers are disjoint.

## Main results

* `FurtherTheory.NullMove.isNullSurgeryResult_iff`: the results form one class.
* `FurtherTheory.NullMove.exists_isNullSurgeryResult`: existence.
-/

open scoped Manifold ContDiff Topology
open Set Clasper
open SkeinStructure.NullType (isFramedTubes_sigma exists_disjoint_opens)

namespace FurtherTheory.NullMove

variable {M N N' : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] [TopologicalSpace N']
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N'] [IsManifold (𝓡 3) ∞ N'] {m : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {oN : Manifold.Orientation (𝓡 3) N}
  {oN' : Manifold.Orientation (𝓡 3) N'} {K : Knot.Link (𝓡 3) M 1}
  {G : Fin m → GraphClasper o K.carrier} {I : Finset (Fin m)}

omit [IsManifold (𝓡 3) ∞ N] in
/-- A diffeomorphism carries isotopic links to isotopic links. -/
theorem isotopicB_mapDiffeo [T2Space N'] {n : ℕ} {L L' : Knot.Link (𝓡 3) N n}
    (h : L.IsotopicB L') (g : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N') :
    (L.mapDiffeo g).IsotopicB (L'.mapDiffeo g) := by
  obtain ⟨F, hF, h0, h1⟩ := h
  exact ⟨fun u => (F u).mapDiffeo g, fun i => g.contMDiff.comp (hF i),
    congrArg (fun L => L.mapDiffeo g) h0, congrArg (fun L => L.mapDiffeo g) h1⟩

/-- A surgery along disjoint systems of solid tori of claspers off the knot is one along given
systems inside their neighbourhoods, and the map is the same on the knot. -/
theorem exists_isFramedSurgery_inside {U : Fin m → Set M}
    {κ : (i : Fin m) → Fin (G i).numEdges × Bool → ℝ × ℂ → M} {f : M → N}
    {ν : (Σ i : I, Fin (G i).numEdges × Bool) → ℝ × ℂ → N}
    (hκ : ∀ i ∈ I, (G i).IsSurgeryTube (U i) (κ i) ∧ ∀ t, K 0 t ∉ U i)
    (hU : (I : Set (Fin m)).PairwiseDisjoint U)
    (hS : IsFramedSurgery o (fun x : Σ i : I, Fin (G i).numEdges × Bool => κ x.1 x.2) oN f ν)
    {V : I → Set M} {μ : (i : I) → Fin (G i).numEdges × Bool → ℝ × ℂ → M}
    (hμ : ∀ i : I, (G i).IsSurgeryTube (V i) (μ i)) (hV : ∀ i : I, V i ⊆ U i)
    (hμF : IsFramedTubes o fun x : Σ i : I, Fin (G i).numEdges × Bool => μ x.1 x.2) :
    ∃ (f' : M → N) (ν' : (Σ i : I, Fin (G i).numEdges × Bool) → ℝ × ℂ → N),
      IsFramedSurgery o (fun x : Σ i : I, Fin (G i).numEdges × Bool => μ x.1 x.2) oN f' ν' ∧
        ∀ t, f' (K 0 t) = f (K 0 t) := by
  have hd : Pairwise fun i j : I => Disjoint (U i) (U j) := fun i j hij =>
    hU i.2 j.2 (fun e => hij (Subtype.ext e))
  choose Φ e s hΦ hval using fun i : I => (hκ i i.2).1.exists_push (hμ i)
  obtain ⟨Ψ, hΨ, hΨU, hΨid⟩ := Manifold.exists_isPush_pieces (S := fun i : I => U i)
    (fun i => (hΦ i).mono (union_subset subset_rfl (hV i))) hd
  refine ⟨_, _, isFramedSurgery_transfer hS Ψ hΨ.preserves
    (Equiv.sigmaCongrRight fun i => (e i).symm) (fun x => s x.1 ((e x.1).symm x.2)) hμF ?_,
    fun t => ?_⟩
  · rintro ⟨i, z⟩ t w hw
    show μ i z (t, w) = Ψ (κ i ((e i).symm z) (turn (s i ((e i).symm z)) (t, w)))
    have hw' : ‖(turn (s i ((e i).symm z)) (t, w)).2‖ ≤ 1 := by
      rw [norm_turn_snd]; exact hw.le
    rw [hΨU i _ ((hκ i i.2).1.apply_mem _ _ hw'), hval i _ _ _ hw', Prod.mk.eta, turn_turn,
      Equiv.apply_symm_apply]
  · have hfix : Ψ (K 0 t) = K 0 t := hΨid _ fun i => (hκ i i.2).2 t
    have : Ψ.symm (K 0 t) = K 0 t := by
      conv_lhs => rw [← hfix]
      exact Ψ.symm_apply_apply _
    exact congrArg f this

/-- **The result of simultaneous surgery is unique**: two results are related by an
orientation-preserving diffeomorphism of the manifolds which carries one knot to the other up to
isotopy. -/
theorem exists_diffeomorph_of_isNullSurgeryResult [T2Space N'] {K₁ : Knot.Link (𝓡 3) N 1}
    {K₂ : Knot.Link (𝓡 3) N' 1} (h₁ : IsNullSurgeryResult K G I oN K₁)
    (h₂ : IsNullSurgeryResult K G I oN' K₂) :
    ∃ g : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N', oN.Preserves oN' g ∧ (K₁.mapDiffeo g).IsotopicB K₂ := by
  obtain ⟨U, κ, f, ν, L₁, hκ, hU, hS, hL₁, hi₁⟩ := h₁
  obtain ⟨U', κ', f', ν', L₂, hκ', hU', hS', hL₂, hi₂⟩ := h₂
  choose V μ hμ hV using fun i : I => (hκ i i.2).1.exists_isSurgeryTube_subset (O := U' i)
    (hκ' i i.2).1.isOpen (hκ' i i.2).1.carrier_subset_tube
  have hμF : IsFramedTubes o fun x : Σ i : I, Fin (G i).numEdges × Bool => μ x.1 x.2 :=
    isFramedTubes_sigma (fun i => (hμ i).isFramedTubes) (fun i z t w hw => (hμ i).apply_mem z t hw)
      fun i j hij => (hU i.2 j.2 fun e => hij (Subtype.ext e)).mono
        ((hV i).trans inter_subset_right) ((hV j).trans inter_subset_right)
  obtain ⟨f₁, ν₁, hS₁, hf₁⟩ := exists_isFramedSurgery_inside hκ hU hS hμ
    (fun i => (hV i).trans inter_subset_right) hμF
  obtain ⟨f₂, ν₂, hS₂, hf₂⟩ := exists_isFramedSurgery_inside hκ' hU' hS' hμ
    (fun i => (hV i).trans inter_subset_left) hμF
  obtain ⟨g, hg, hgf⟩ := exists_diffeomorph_of_isFramedSurgery hS₁ hS₂
  have hK : ∀ t, K 0 t ∉ GraphClasper.tubeCores
      fun x : Σ i : I, Fin (G i).numEdges × Bool => μ x.1 x.2 := fun t ht => by
    obtain ⟨x, s, hx⟩ := mem_iUnion.1 ht
    exact (hκ x.1 x.1.2).2 t (hx ▸ (hV x.1 ((hμ x.1).apply_mem x.2 s (by simp))).2)
  have hL : L₁.mapDiffeo g = L₂ := Knot.Link.ext fun i t => by
    obtain rfl := Subsingleton.elim i 0
    show g (L₁ 0 t) = L₂ 0 t
    rw [hL₁, hL₂, ← hf₁, ← hf₂, hgf _ (hK t)]
  exact ⟨g, hg, (isotopicB_mapDiffeo hi₁.symm g).trans (hL ▸ hi₂)⟩

/-- The result of a surgery may be replaced by its image under a diffeomorphism. -/
theorem isFramedSurgery_comp_diffeomorph {ι : Type*} {κ : ι → ℝ × ℂ → M} {f : M → N}
    {ν : ι → ℝ × ℂ → N} [T2Space N] (h : IsFramedSurgery o κ oN f ν) (g : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N')
    (hg : oN.Preserves oN' g) : IsFramedSurgery o κ oN' (g ∘ f) fun x => g ∘ ν x := by
  have hC : IsClosed (GraphClasper.tubeCores κ) := h.1.isCompact_tubeCores.isClosed
  have hball : IsOpen ((univ : Set ℝ) ×ˢ Metric.ball (0 : ℂ) 1) :=
    isOpen_univ.prod Metric.isOpen_ball
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  refine ⟨h0, g.contMDiff.comp_contMDiffOn h1, g.injective.comp_injOn h2, fun p hp => ?_,
    fun x => g.contMDiff.comp_contMDiffOn (h4 x), fun x q hq => ?_, fun x x' q hq q' hq' =>
    g.injective.eq_iff.trans (h6 x x' q hq q' hq'), fun x s hs => ?_, ?_,
    fun x t φ r hr => congrArg g (h9 x t φ r hr)⟩
  · exact Manifold.Orientation.PreservesAt.comp (hg _) (h3 p hp)
      (g.contMDiff.mdifferentiableAt (by simp))
      ((h1.contMDiffAt (hC.isOpen_compl.mem_nhds hp)).mdifferentiableAt (by simp))
  · exact Manifold.Orientation.PreservesAt.comp (hg _) (h5 x q hq)
      (g.contMDiff.mdifferentiableAt (by simp))
      (((h4 x).contMDiffAt (hball.mem_nhds hq)).mdifferentiableAt (by simp))
  · rw [image_comp] at hs
    exact h7 x s (g.injective.mem_set_image.1 hs)
  · have : ∀ x, (g ∘ ν x) '' ((univ : Set ℝ) ×ˢ Metric.ball (0 : ℂ) 1) =
        g '' (ν x '' ((univ : Set ℝ) ×ˢ Metric.ball (0 : ℂ) 1)) := fun x => image_comp g (ν x) _
    simp_rw [this]
    rw [image_comp, ← image_iUnion, ← image_union, h8, image_univ]
    exact g.surjective.range_eq

/-- **The results of simultaneous surgery form one class** of pairs of an oriented 3-manifold and a
knot, up to orientation-preserving diffeomorphism and isotopy of the knot. -/
theorem isNullSurgeryResult_iff [T2Space N'] {K₁ : Knot.Link (𝓡 3) N 1} {K₂ : Knot.Link (𝓡 3) N' 1}
    (h : IsNullSurgeryResult K G I oN K₁) :
    IsNullSurgeryResult K G I oN' K₂ ↔
      ∃ g : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N', oN.Preserves oN' g ∧ (K₁.mapDiffeo g).IsotopicB K₂ := by
  refine ⟨exists_diffeomorph_of_isNullSurgeryResult h, ?_⟩
  rintro ⟨g, hg, hi⟩
  obtain ⟨U, κ, f, ν, L, hκ, hU, hS, hL, hi'⟩ := h
  have : T2Space N := hS.t2Space
  exact ⟨U, κ, _, _, L.mapDiffeo g, hκ, hU, isFramedSurgery_comp_diffeomorph hS g hg,
    fun t => congrArg g (hL t), (isotopicB_mapDiffeo hi' g).trans hi⟩

/-- Disjoint claspers off a knot have solid tori in disjoint neighbourhoods off the knot. -/
theorem exists_systems (hd : (I : Set (Fin m)).PairwiseDisjoint fun i => (G i).carrier)
    (hK : ∀ i ∈ I, Disjoint (G i).carrier K.carrier) :
    ∃ (U : I → Set M) (κ : (i : I) → Fin (G i).numEdges × Bool → ℝ × ℂ → M),
      (∀ i : I, (G i).IsSurgeryTube (U i) (κ i)) ∧ (Pairwise fun i j => Disjoint (U i) (U j)) ∧
        ∀ i t, K 0 t ∉ U i := by
  obtain ⟨O, hO, hOd⟩ := exists_disjoint_opens (C := fun i : I => (G i).carrier)
    (fun i => (G i).isCompact_carrier) (fun i j hij => hd i.2 j.2 fun e => hij (Subtype.ext e))
    K.isClosed_carrier.isOpen_compl fun i => (hK i i.2).subset_compl_right
  choose U₀ κ₀ h₀ _ using fun i : I => (G i).exists_isSurgeryTube_tube
  choose U κ hκ hU using fun i : I =>
    (h₀ i).exists_isSurgeryTube_subset (hO i).1 (hO i).2.1
  exact ⟨U, κ, hκ, fun i j hij => (hOd hij).mono ((hU i).trans inter_subset_left)
    ((hU j).trans inter_subset_left),
    fun i t ht => (hO i).2.2 ((hU i) ht).1 (mem_iUnion.2 ⟨0, t, rfl⟩)⟩

omit [T2Space M] in
/-- A surgery along solid tori of the claspers in disjoint neighbourhoods off the knot carries the
knot to a result of the simultaneous surgery. -/
theorem isNullSurgeryResult_of_isFramedSurgery {U : I → Set M}
    {κ : (i : I) → Fin (G i).numEdges × Bool → ℝ × ℂ → M} {f : M → N}
    {ν : (Σ i : I, Fin (G i).numEdges × Bool) → ℝ × ℂ → N}
    (hκ : ∀ i : I, (G i).IsSurgeryTube (U i) (κ i))
    (hU : Pairwise fun i j => Disjoint (U i) (U j)) (hK : ∀ i t, K 0 t ∉ U i)
    (hS : IsFramedSurgery o (fun x : Σ i : I, Fin (G i).numEdges × Bool => κ x.1 x.2) oN f ν)
    {K₁ : Knot.Link (𝓡 3) N 1} (hK₁ : ∀ t, K₁ 0 t = f (K 0 t)) :
    IsNullSurgeryResult K G I oN K₁ := by
  classical
  refine ⟨fun i => if h : i ∈ I then U ⟨i, h⟩ else ∅,
    fun i => if h : i ∈ I then κ ⟨i, h⟩ else fun _ _ => K 0 0, f, ν, K₁, fun i hi => ?_,
    fun i hi j hj hij => ?_, ?_, hK₁, Knot.Link.IsotopicB.refl _⟩
  · simp only [dif_pos hi]
    exact ⟨hκ ⟨i, hi⟩, hK ⟨i, hi⟩⟩
  · show Disjoint (dite _ _ _) (dite _ _ _)
    rw [dif_pos (Finset.mem_coe.1 hi), dif_pos (Finset.mem_coe.1 hj)]
    exact hU fun e => hij (congrArg Subtype.val e)
  · refine Eq.mpr (congrArg (IsFramedSurgery o · oN f ν) ?_) hS
    funext x
    exact congrFun (dif_pos x.1.2) x.2

/-- **Simultaneous surgery exists**: on disjoint claspers which miss the knot, in a closed oriented
3-manifold, it turns the pair into a knot of a closed oriented 3-manifold. -/
theorem exists_isNullSurgeryResult (Y : BordismB.ClosedOrientedManifold 3)
    {K : Knot.Link (𝓡 3) Y.carrier 1} (G : Fin m → GraphClasper Y.orientation K.carrier)
    (I : Finset (Fin m)) (hd : (I : Set (Fin m)).PairwiseDisjoint fun i => (G i).carrier)
    (hK : ∀ i ∈ I, Disjoint (G i).carrier K.carrier) :
    ∃ (N : BordismB.ClosedOrientedManifold 3) (K' : Knot.Link (𝓡 3) N.carrier 1),
      IsNullSurgeryResult K G I N.orientation K' := by
  obtain ⟨U, κ, hκ, hU, hKU⟩ := exists_systems hd hK
  obtain ⟨N, f, ν, hf⟩ := exists_isFramedSurgery Y hκ hU
  obtain ⟨K', hK'⟩ := StatementNotions.NullType.exists_link_of_isFramedSurgery hf K
    fun i t ht => by
      obtain rfl := Subsingleton.elim i 0
      obtain ⟨x, s, hx⟩ := mem_iUnion.1 ht
      exact hKU x.1 t (hx ▸ (hκ x.1).apply_mem x.2 s (by simp))
  exact ⟨N, K', isNullSurgeryResult_of_isFramedSurgery hκ hU hKU hf (hK' 0)⟩

end FurtherTheory.NullMove
