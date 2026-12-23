/-
Standard stabilising diagrams are diffeomorphic to the stabilising diagram of genus three.
-/
import Canon.Gauge.AsymptoticExpansion.Proofs.Semiclassical.StateSpace.SystemModel
import Canon.Lemmas.HandleCalculus.DiagramModels.StabilisingMove
import Canon.Lemmas.HandleCalculus.DiagramModels.StabilisingSurface
import Canon.Lemmas.HandleCalculus.Proofs.ParallelCurves.Carry
import Canon.Trisection.Proofs.Move.Slide

/-!
# The standard stabilising diagram is unique

In a block of a standard stabilising diagram the crossing curve meets the first of the parallel
curves once, so a diffeomorphism of the surfaces carries the three pairs of one diagram to those of
another.  The second parallel curve of a block is then carried to that of the other diagram by a
diffeomorphism which keeps the first two curves of the block and moves no other block.

## Main results

* `HandleCalculus.StabilisingFigure.isDiffeomorphic_of_isStandardStabilising`: any two standard
  stabilising diagrams are diffeomorphic.
* `HandleCalculus.StabilisingFigure.isStandardStabilising_iff_isDiffeomorphic`: they are the
  diagrams diffeomorphic to `HandleCalculus.DiagramModels.stabilisingDiagram`.
* `HandleCalculus.StabilisingFigure.isStandardStabilising_iff_exists_diffeomorph`: the same with
  the curves on the standard surface written out.
-/

open Set Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.StabilisingFigure

open Canon

section Surface

variable {F F' : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [TopologicalSpace F'] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F']

/-- The annulus `A` goes from the curve `l` to the curve `r`, and `k` crosses it in one arc. -/
structure IsCrossedAnnulus (A : Circle × ℝ → F) (k l r : Set F) : Prop where
  isLocalDiffeomorphOn :
    IsLocalDiffeomorphOn ((𝓡 1).prod 𝓘(ℝ)) (𝓡 2) ∞ A (univ ×ˢ Icc (0 : ℝ) 1)
  injOn : InjOn A (univ ×ˢ Icc (0 : ℝ) 1)
  lower : range (fun u => A (u, 0)) = l
  upper : range (fun u => A (u, 1)) = r
  inter : A '' (univ ×ˢ Icc (0 : ℝ) 1) ∩ k = A '' ({1} ×ˢ Icc (0 : ℝ) 1)

/-- A diffeomorphism carries crossed annuli along. -/
theorem IsCrossedAnnulus.map {A : Circle × ℝ → F} {k l r : Set F} (h : IsCrossedAnnulus A k l r)
    (φ : F ≃ₘ⟮𝓡 2, 𝓡 2⟯ F') : IsCrossedAnnulus (φ ∘ A) (φ '' k) (φ '' l) (φ '' r) where
  isLocalDiffeomorphOn p := (h.isLocalDiffeomorphOn p).comp _ _ (φ.isLocalDiffeomorph _)
  injOn := φ.injective.comp_injOn h.injOn
  lower := by rw [← h.lower, ← range_comp]; rfl
  upper := by rw [← h.upper, ← range_comp]; rfl
  inter := by
    rw [image_comp, image_comp, ← h.inter]
    exact (image_inter φ.injective).symm

/-- The circles of a crossed annulus are closed. -/
theorem IsCrossedAnnulus.isClosed_circle [T2Space F] {A : Circle × ℝ → F} {k l r : Set F}
    (h : IsCrossedAnnulus A k l r) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    IsClosed (range fun u => A (u, t)) := by
  refine (isCompact_range (continuous_iff_continuousAt.2 fun u => ?_)).isClosed
  exact ContinuousAt.comp (f := fun u : Circle => (u, t))
    (h.isLocalDiffeomorphOn ⟨(u, t), mem_univ u, ht⟩).contMDiffAt.continuousAt (by fun_prop)

/-- The curves `k b`, `l b` and `r b` form disjoint blocks with the annuli `A b`. -/
structure AreBlocks {ι : Type*} (A : ι → Circle × ℝ → F) (k l r : ι → Set F) : Prop where
  annulus : ∀ b, IsCrossedAnnulus (A b) (k b) (l b) (r b)
  disjoint : ∀ b b', b ≠ b' → Disjoint (k b) (k b' ∪ l b' ∪ r b')
  disjoint_annulus : ∀ b b', b ≠ b' →
    Disjoint (A b '' (univ ×ˢ Icc (0 : ℝ) 1)) (k b' ∪ l b' ∪ r b')

/-- A diffeomorphism carries blocks along. -/
theorem AreBlocks.map {ι : Type*} {A : ι → Circle × ℝ → F} {k l r : ι → Set F}
    (h : AreBlocks A k l r) (φ : F ≃ₘ⟮𝓡 2, 𝓡 2⟯ F') :
    AreBlocks (fun b => φ ∘ A b) (fun b => φ '' k b) (fun b => φ '' l b) fun b => φ '' r b where
  annulus b := (h.annulus b).map φ
  disjoint b b' hb := by
    rw [← image_union, ← image_union]
    exact disjoint_image_of_injective φ.injective (h.disjoint b b' hb)
  disjoint_annulus b b' hb := by
    rw [← image_union, ← image_union, image_comp]
    exact disjoint_image_of_injective φ.injective (h.disjoint_annulus b b' hb)

/-- Blocks with the same curves `k b` and `l b` are carried to one another by a diffeomorphism
which keeps these. -/
theorem AreBlocks.exists_diffeomorph [T2Space F] [IsManifold (𝓡 2) ∞ F] [ConnectedSpace F]
    (o : Manifold.Orientation (𝓡 2) F) {ι : Type*} [Finite ι] {A A' : ι → Circle × ℝ → F}
    {k : ι → SimpleClosedCurve (𝓡 2) F} {l r r' : ι → Set F}
    (h : AreBlocks A (fun b => (k b).range) l r) (h' : AreBlocks A' (fun b => (k b).range) l r')
    (s : Finset ι) :
    ∃ ψ : F ≃ₘ⟮𝓡 2, 𝓡 2⟯ F, o.Preserves o ψ ∧ (∀ b, ψ '' (k b).range = (k b).range) ∧
      (∀ b, ψ '' l b = l b) ∧ ∀ b ∈ s, ψ '' r b = r' b := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨Diffeomorph.refl _ F ∞, o.preserves_diffeomorph_refl, fun b => image_id _,
      fun b => image_id _, by simp⟩
  | @insert a s has ih =>
    obtain ⟨ψ, hψ, hk, hl, hr⟩ := ih
    have hb : AreBlocks (fun b => ψ ∘ A b) (fun b => (k b).range) l fun b => ψ '' r b := by
      simpa only [hk, hl] using h.map ψ
    -- what is to be kept
    set Z : Set F := (⋃ b ∈ {b | b ≠ a}, (k b).range ∪ l b) ∪ ⋃ b ∈ s, r' b
    have hZ : IsClosed Z := ((toFinite _).isClosed_biUnion fun b _ =>
      (k b).isCompact_range.isClosed.union
        ((h.annulus b).lower ▸ (h.annulus b).isClosed_circle (by simp))).union
        (s.finite_toSet.isClosed_biUnion fun b _ =>
          (h'.annulus b).upper ▸ (h'.annulus b).isClosed_circle (by simp))
    have hoff : ∀ S : Set F, (∀ b, a ≠ b → Disjoint S ((k b).range ∪ l b)) →
        (∀ b ∈ s, Disjoint S (r' b)) → S ⊆ Zᶜ := fun S h₁ h₂ =>
      subset_compl_iff_disjoint_right.2 (disjoint_union_right.2
        ⟨disjoint_iUnion₂_right.2 fun b hb => h₁ b (Ne.symm hb), disjoint_iUnion₂_right.2 h₂⟩)
    have hne : ∀ b ∈ s, a ≠ b := fun b hb e => has (e ▸ hb)
    obtain ⟨g, hg, hgZ, hgk, hgl, hgr⟩ := exists_diffeomorph_parallel o
      (hb.annulus a).isLocalDiffeomorphOn (hb.annulus a).injOn
      (h'.annulus a).isLocalDiffeomorphOn (h'.annulus a).injOn (hb.annulus a).inter
      (h'.annulus a).inter ((h'.annulus a).lower.trans (hb.annulus a).lower.symm) hZ.isOpen_compl
      (hoff _ (fun b hab => (hb.disjoint_annulus a b hab).mono_right subset_union_left)
        fun b hbs => hr b hbs ▸
          (hb.disjoint_annulus a b (hne b hbs)).mono_right subset_union_right)
      (hoff _ (fun b hab => (h'.disjoint_annulus a b hab).mono_right subset_union_left)
        fun b hbs => (h'.disjoint_annulus a b (hne b hbs)).mono_right subset_union_right)
      (hoff _ (fun b hab => (h'.disjoint a b hab).mono_right subset_union_left)
        fun b hbs => (h'.disjoint a b (hne b hbs)).mono_right subset_union_right)
    rw [(hb.annulus a).lower] at hgl
    rw [(hb.annulus a).upper, (h'.annulus a).upper] at hgr
    have hkept : ∀ S ⊆ Z, g '' S = S := fun S hS =>
      (image_congr fun p hp => hgZ (not_not.2 (hS hp))).trans (image_id' _)
    have hmem : ∀ b, b ≠ a → (k b).range ∪ l b ⊆ Z := fun b hba =>
      subset_union_of_subset_left (subset_biUnion_of_mem (u := fun b => (k b).range ∪ l b)
        (show b ∈ {b | b ≠ a} from hba)) _
    refine ⟨ψ.trans g, hψ.diffeomorph_trans hg, fun b => ?_, fun b => ?_, fun b hb => ?_⟩
    · rw [Diffeomorph.coe_trans, image_comp, hk]
      rcases eq_or_ne b a with rfl | hba
      · exact hgk
      · exact hkept _ (subset_union_left.trans (hmem b hba))
    · rw [Diffeomorph.coe_trans, image_comp, hl]
      rcases eq_or_ne b a with rfl | hba
      · exact hgl
      · exact hkept _ (subset_union_right.trans (hmem b hba))
    · rw [Diffeomorph.coe_trans, image_comp]
      rcases Finset.mem_insert.1 hb with rfl | hb
      · exact hgr
      · rw [hr b hb]
        exact hkept _ (subset_union_of_subset_right (subset_biUnion_of_mem
          (u := fun b => r' b) (show b ∈ (s : Set _) from hb)) _)

end Surface

section Diagram

variable {T T' : Trisection.Diagram}

/-- A cut system of as many curves as the genus of the surface of a diagram is maximal. -/
theorem exists_cutVertex {n : ℕ} (hn : T.genus = n)
    {c : Fin n → SimpleClosedCurve (𝓡 2) T.surface.carrier} (hc : IsCutSystem c) :
    ∃ x : CutVertex n T.surface.carrier, x.curve = c := by
  subst hn
  have := compactSpace_diagramSurface T
  let S : ClosedOrientedManifold 2 :=
    { carrier := T.surface.carrier, orientation := T.surface.orientation.toOther }
  have : ConnectedSpace S.carrier := DiagramModels.connectedSpace_surface T
  obtain ⟨e⟩ := nonempty_homeomorph_diagramSurface T
  obtain ⟨f⟩ := Manifold3.nonempty_homeomorph_frontier_handlebody_standard T.genus
  obtain ⟨d⟩ := Surface.nonempty_homeomorph_closedModel_standard T.genus
  have hχ : HasEulerChar S.carrier (2 - 2 * (T.genus : ℤ)) :=
    (StandardSurface.hasEulerChar_surface T.genus).of_homeomorph ((e.trans f).trans d.symm).symm
  exact ⟨⟨c, hc, fun γ hγ => hc.not_isPreconnected_compl_sdiff (S := S) hχ γ hγ⟩, rfl⟩

/-- The blocks of a standard stabilising diagram: the curves `k b` of the colours `b`, the curves
of the colours `b + 1`, which form a maximal cut system, and the curves `r b` of the colours
`b + 2`. -/
theorem exists_areBlocks (h : Trisection.IsStandardStabilising T) :
    ∃ (A : Fin 3 → Circle × ℝ → T.surface.carrier)
      (k : Fin 3 → SimpleClosedCurve (𝓡 2) T.surface.carrier)
      (y : CutVertex 3 T.surface.carrier) (r : Fin 3 → Set T.surface.carrier),
      AreBlocks A (fun b => (k b).range) (fun b => (y.curve b).range) r ∧
        (∀ b, (k b).MeetsOnce (y.curve b)) ∧
        ∀ c, T.system c = (k c).range ∪ (y.curve (c + 2)).range ∪ r (c + 1) := by
  obtain ⟨hg, e, hdis, hA⟩ := h
  choose A hloc hinj hlow hup hcross hoff using hA
  have : ConnectedSpace T.surface.carrier := DiagramModels.connectedSpace_surface T
  let k : Fin 3 → SimpleClosedCurve (𝓡 2) T.surface.carrier := fun b => diagramCurve T ⟨b, e b b⟩
  let l : Fin 3 → SimpleClosedCurve (𝓡 2) T.surface.carrier :=
    fun b => diagramCurve T ⟨b + 1, e (b + 1) b⟩
  let r : Fin 3 → Set T.surface.carrier := fun b => range (T.curve (b + 2) (e (b + 2) b))
  have hk : ∀ b, (k b).range = range (T.curve b (e b b)) := fun b => range_diagramCurve T _
  have hl : ∀ b, (l b).range = range (T.curve (b + 1) (e (b + 1) b)) :=
    fun b => range_diagramCurve T _
  have hB : AreBlocks A (fun b => (k b).range) (fun b => (l b).range) r :=
    { annulus := fun b => ⟨hloc b, hinj b, (hlow b).trans (hl b).symm, hup b, by
        rw [hk]; exact hcross b⟩
      disjoint := fun b b' hb => by
        rw [hk, hk, hl]
        exact disjoint_union_right.2 ⟨disjoint_union_right.2 ⟨hdis b b' _ _ hb, hdis b b' _ _ hb⟩,
          hdis b b' _ _ hb⟩
      disjoint_annulus := fun b b' hb => by
        rw [hk, hl]
        exact disjoint_union_right.2 ⟨disjoint_union_right.2 ⟨hoff b b' _ hb.symm,
          hoff b b' _ hb.symm⟩, hoff b b' _ hb.symm⟩ }
  have hne : ∀ b : Fin 3, b ≠ b + 1 := by decide
  have hmeet : ∀ b, (k b).MeetsOnce (l b) := fun b => by
    refine ⟨(isLooseSystem_diagramCurve T).transverse _ _ (hne b),
      ncard_eq_one.2 ⟨A b (1, 0), Subset.antisymm ?_ ?_⟩⟩
    · rintro z ⟨hzk, hzl⟩
      obtain ⟨u, rfl⟩ := (hB.annulus b).lower.superset hzl
      have hu : (u, (0 : ℝ)) ∈ (univ : Set Circle) ×ˢ Icc (0 : ℝ) 1 := ⟨mem_univ _, by simp⟩
      obtain ⟨⟨v, t⟩, ⟨hv, ht⟩, hvt⟩ := (hB.annulus b).inter.subset ⟨⟨_, hu, rfl⟩, hzk⟩
      obtain rfl : v = 1 := hv
      exact congrArg (fun q : Circle × ℝ => A b (q.1, 0)) (hinj b hu ⟨mem_univ _, ht⟩ hvt.symm)
    · rintro _ rfl
      exact ⟨((hB.annulus b).inter.superset ⟨(1, 0), by simp, rfl⟩).2,
        (hB.annulus b).lower.subset ⟨1, rfl⟩⟩
  have hcut : IsCutSystem l := isCutSystem_of_meetsOnce T.surface.orientation.toOther (y := k)
    (fun i j hij => by
      show Disjoint (l i).range (l j).range
      rw [hl, hl]
      exact hdis i j _ _ hij)
    (fun i => (hmeet i).symm) fun i j hij => by
      rw [hl, hk]
      exact hdis i j _ _ hij
  obtain ⟨y, hy⟩ := exists_cutVertex hg hcut
  refine ⟨A, k, y, r, hy ▸ hB, hy ▸ hmeet, fun c => ?_⟩
  have hc : ∀ b c', c' = c → range (T.curve c' (e c' b)) = range (T.curve c (e c b)) := by
    rintro b _ rfl
    rfl
  rw [hk, hy, hl, hc (c + 2) (c + 2 + 1) (by fin_cases c <;> rfl),
    show r (c + 1) = range (T.curve c (e c (c + 1))) from hc (c + 1) (c + 1 + 2)
      (by fin_cases c <;> rfl), Trisection.Diagram.system, ← (e c).surjective.iUnion_comp]
  ext z
  simp only [mem_iUnion, mem_union, Fin.exists_fin_succ]
  fin_cases c <;> simp <;> tauto

/-- **Any two standard stabilising diagrams are diffeomorphic**, with the orientations. -/
theorem isDiffeomorphic_of_isStandardStabilising (h : Trisection.IsStandardStabilising T)
    (h' : Trisection.IsStandardStabilising T') : Trisection.IsDiffeomorphic T T' := by
  obtain ⟨A, k, y, r, hb, hm, hs⟩ := exists_areBlocks h
  obtain ⟨A', k', y', r', hb', hm', hs'⟩ := exists_areBlocks h'
  have := compactSpace_diagramSurface T
  have := compactSpace_diagramSurface T'
  let S : ClosedOrientedManifold 2 :=
    { carrier := T.surface.carrier, orientation := T.surface.orientation.toOther }
  let S' : ClosedOrientedManifold 2 :=
    { carrier := T'.surface.carrier, orientation := T'.surface.orientation.toOther }
  have : ConnectedSpace S.carrier := DiagramModels.connectedSpace_surface T
  have : ConnectedSpace S'.carrier := DiagramModels.connectedSpace_surface T'
  have : ConnectedSpace T'.surface.carrier := DiagramModels.connectedSpace_surface T'
  have hl : ∀ {F : Type} {X K L R : Set F}, Disjoint X (K ∪ L ∪ R) → Disjoint X L := fun h =>
    h.mono_right (subset_union_right.trans subset_union_left)
  have hk : ∀ {F : Type} {X K L R : Set F}, Disjoint X (K ∪ L ∪ R) → Disjoint X K := fun h =>
    h.mono_right (subset_union_left.trans subset_union_left)
  obtain ⟨φ, hφ, hφl, hφk⟩ := ConjectureProofs.Semiclassical.exists_diffeomorph_dualSystems
    (S := S) (S' := S') y y' (x := k) (x' := k') hm (fun i j hij => hl (hb.disjoint i j hij))
    (fun i j hij => hk (hb.disjoint i j hij)) hm' (fun i j hij => hl (hb'.disjoint i j hij))
    fun i j hij => hk (hb'.disjoint i j hij)
  have hB := hb.map φ
  simp only [hφl, hφk] at hB
  obtain ⟨ψ, hψ, hψk, hψl, hψr⟩ := hB.exists_diffeomorph T'.surface.orientation hb' Finset.univ
  refine ⟨φ.trans ψ, ((T.surface.orientation.preserves_toOther_iff _ _).1 hφ).diffeomorph_trans hψ,
    fun c => ?_⟩
  rw [hs, hs', Diffeomorph.coe_trans, image_comp, image_union, image_union, image_union,
    image_union, hφk, hφl, hψk, hψl, hψr _ (Finset.mem_univ _)]

/-- A diagram diffeomorphic to a standard stabilising one is one. -/
theorem isStandardStabilising_of_isDiffeomorphic (h : Trisection.IsDiffeomorphic T T')
    (h' : Trisection.IsStandardStabilising T') : Trisection.IsStandardStabilising T := by
  obtain ⟨φ, -, hφ⟩ := h
  obtain ⟨hg, e, hdis, hA⟩ := h'
  have hcl : ∀ {F : Type} [TopologicalSpace F] [T2Space F] {f : Circle → F}, Continuous f →
      IsClosed (range f) ∧ IsConnected (range f) := fun hf =>
    ⟨(isCompact_range hf).isClosed, isConnected_range hf⟩
  choose σ hσ using fun c => exists_equiv_eq_of_iUnion_eq
    (A := fun i => range (T'.curve c i)) (B := fun i => φ '' range (T.curve c i))
    (fun i => hcl (T'.isSmoothEmbedding c i).contMDiff.continuous)
    (fun i => by
      rw [← range_comp]
      exact hcl (φ.continuous.comp (T.isSmoothEmbedding c i).contMDiff.continuous))
    (T'.disjoint c) (fun i j hij => disjoint_image_of_injective φ.injective (T.disjoint c hij))
    (by rw [← image_iUnion]; exact (hφ c).symm)
  have hr : ∀ c i, range (T.curve c (σ c i)) = φ.symm '' range (T'.curve c i) := fun c i => by
    rw [← hσ c i, ← image_comp, ← Diffeomorph.coe_trans, φ.self_trans_symm, Diffeomorph.coe_refl,
      image_id]
  refine ⟨(Fin.equiv_iff_eq.1 ⟨σ 0⟩).symm.trans hg, fun c => (e c).trans (σ c),
    fun b b' c c' hb => ?_, fun b => ?_⟩
  · rw [Equiv.trans_apply, Equiv.trans_apply, hr, hr]
    exact disjoint_image_of_injective φ.symm.injective (hdis b b' c c' hb)
  · obtain ⟨A, hloc, hinj, hlow, hup, hcross, hoff⟩ := hA b
    refine ⟨φ.symm ∘ A, fun p => (hloc p).comp _ _ (φ.symm.isLocalDiffeomorph _),
      φ.symm.injective.comp_injOn hinj, ?_, ?_, ?_, fun b' c hb => ?_⟩
    · rw [Equiv.trans_apply, hr, ← hlow, ← range_comp]
      rfl
    · rw [Equiv.trans_apply, hr, ← hup, ← range_comp]
      rfl
    · rw [Equiv.trans_apply, hr, image_comp, image_comp, ← hcross]
      exact (image_inter φ.symm.injective).symm
    · rw [Equiv.trans_apply, hr, image_comp]
      exact disjoint_image_of_injective φ.symm.injective (hoff b' c hb)

/-- **The standard stabilising diagrams are those diffeomorphic to the stabilising diagram** on
the standard surface of genus three. -/
theorem isStandardStabilising_iff_isDiffeomorphic (T : Trisection.Diagram) :
    Trisection.IsStandardStabilising T ↔
      Trisection.IsDiffeomorphic T DiagramModels.stabilisingDiagram :=
  ⟨fun h => isDiffeomorphic_of_isStandardStabilising h
    DiagramModels.isStandardStabilising_stabilisingDiagram,
    fun h => isStandardStabilising_of_isDiffeomorphic h
      DiagramModels.isStandardStabilising_stabilisingDiagram⟩

/-- The curves of one colour of the stabilising diagram: the boundary circle of one hole, and at
each of the two others one of the two vertical circles that cross to the outer boundary. -/
theorem system_stabilisingDiagram (c : Fin 3) :
    DiagramModels.stabilisingDiagram.system c =
      ({p | (p.1 0 - Surface.holeCentre 3 c) ^ 2 + p.1 1 ^ 2 = Surface.holeRadius 3 ^ 2} ∪
        {p | p.1 0 = Surface.holeCentre 3 (c + 2) - Surface.holeRadius 3 / √2 ∧ 0 ≤ p.1 1} ∪
        {p | p.1 0 = Surface.holeCentre 3 (c + 1) + Surface.holeRadius 3 / √2 ∧ 0 ≤ p.1 1} :
        Set (Surface.standard 3)) := by
  have hc : (⋃ b, range (DiagramModels.stabilisingCurve c b) : Set (Surface.standard 3)) =
      range (Surface.holeLoop 3 c) ∪ range (DiagramModels.chordLoop (c + 2) (-1)) ∪
        range (DiagramModels.chordLoop (c + 1) 1) := by
    ext z
    simp only [mem_iUnion, mem_union, Fin.exists_fin_succ, DiagramModels.stabilisingCurve]
    fin_cases c <;> simp <;> tauto
  have h₁ : DiagramModels.chordOffset (-1) = -(Surface.holeRadius 3 / √2) := by
    rw [DiagramModels.chordOffset]
    norm_num
    ring
  have h₂ : DiagramModels.chordOffset 1 = Surface.holeRadius 3 / √2 := by
    rw [DiagramModels.chordOffset]
    norm_num
  refine hc.trans (congrArg₂ (· ∪ ·) (congrArg₂ (· ∪ ·)
    ((DiagramModels.range_holeLoop c).trans (ext fun p => ?_))
    ((DiagramModels.range_chordLoop (c + 2) (-1)).trans (ext fun p => ?_)))
    ((DiagramModels.range_chordLoop (c + 1) 1).trans (ext fun p => ?_)))
  · exact sub_eq_zero
  · rw [h₁]
    rfl
  · rw [h₂]
    rfl

/-- **The standard stabilising diagrams are those of the figure**: some diffeomorphism onto the
standard surface of genus three, the double of a disc with three holes, preserves orientation and
takes the curves of the colour `c` to the boundary circle of the hole `c` and to one vertical
circle at each of the holes `c + 1` and `c + 2`, so that every hole has its boundary circle in one
colour and two parallel circles crossing it in the other two. -/
theorem isStandardStabilising_iff_exists_diffeomorph (T : Trisection.Diagram) :
    Trisection.IsStandardStabilising T ↔
      ∃ φ : T.surface.carrier ≃ₘ⟮𝓡 2, 𝓡 2⟯ Surface.standard 3,
        T.surface.orientation.Preserves (Surface.standardOrientation 3) φ ∧ ∀ c : Fin 3,
          φ '' T.system c =
            {p | (p.1 0 - Surface.holeCentre 3 c) ^ 2 + p.1 1 ^ 2 = Surface.holeRadius 3 ^ 2} ∪
            {p | p.1 0 = Surface.holeCentre 3 (c + 2) - Surface.holeRadius 3 / √2 ∧ 0 ≤ p.1 1} ∪
            {p | p.1 0 = Surface.holeCentre 3 (c + 1) + Surface.holeRadius 3 / √2 ∧
              0 ≤ p.1 1} := by
  rw [isStandardStabilising_iff_isDiffeomorphic]
  exact exists_congr fun φ => and_congr_right' (forall_congr' fun c => by
    rw [system_stabilisingDiagram]
    rfl)

end Diagram

end HandleCalculus.StabilisingFigure
