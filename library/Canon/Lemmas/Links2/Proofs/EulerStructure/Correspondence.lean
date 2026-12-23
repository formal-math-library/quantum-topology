/-
Corresponding Euler structures of a triangulated manifold: the notion of the proofs and the
official one.
-/
import Canon.Bridge.Proofs.CGP.Torsion.Correspondence.Spider
import Canon.Lemmas.EulerStructure.DifferenceClass.ArcChain
import Canon.Lemmas.Links2.Proofs.EulerStructure.Basic
import Canon.Lemmas.Links2.Proofs.EulerStructure.SingularField
import Canon.Lemmas.Links2.Proofs.Manifold.HomologousFields
import Canon.Lemmas.Links2.Proofs.Triangulation.Smooth
import Canon.Models.InvarianceOfDomain.Final
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.FieldHomotopy
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.StiefelFieldIndices

/-!
# Corresponding Euler structures

A combinatorial and a smooth Euler structure of a triangulated closed manifold correspond when a
spider of the first lies in a ball and the second has a vector field that is, outside the ball, the
singular field of the triangulation.  `Canon.SmoothTriangulation.Corresponds` says this up to a
homotopy outside the ball, and for cells centred at the barycentres; the official
`SmoothEulerStructure.IsCanonical` asks for an Euler chain in the ball and for a field that is
nowhere opposite to the singular field outside it.  The two relations are the same.

## Main results

* `Published2.Links.Correspondence.corresponds_iff`: the two relations agree.
-/

noncomputable section

open Set Metric Topology AlgebraicTopology
open scoped Manifold unitInterval

namespace Published2.Links.Correspondence

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) 1 M]

/-- A continuous injective map between manifolds of one dimension is open. -/
private theorem isOpenMap_of_injective {X Y : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) Y] {f : X → Y} (hf : Continuous f)
    (hi : Function.Injective f) : IsOpenMap f := by
  first
    | have h := openMapManifold n
    | have h := Canon.openMapManifold n
    | have h := InvarianceOfDomain.openMapManifold n
    | have h := Canon.InvarianceOfDomain.openMapManifold n
  apply h <;> assumption

section VectorBundle

variable {B F Z : Type} {E : B → Type} [TopologicalSpace B] [TopologicalSpace Z]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [∀ b, AddCommMonoid (E b)] [∀ b, Module ℝ (E b)]
  [TopologicalSpace (Bundle.TotalSpace F E)] [∀ b, TopologicalSpace (E b)] [FiberBundle F E]
  [VectorBundle ℝ F E]

/-- A combination of continuous sections along a map, with continuous coefficients, is
continuous. -/
private theorem continuous_section_combination {b : Z → B} {X Y : ∀ z, E (b z)} {c d : Z → ℝ}
    (hX : Continuous fun z : Z => (⟨b z, X z⟩ : Bundle.TotalSpace F E))
    (hY : Continuous fun z : Z => (⟨b z, Y z⟩ : Bundle.TotalSpace F E))
    (hc : Continuous c) (hd : Continuous d) :
    Continuous fun z : Z => (⟨b z, c z • X z + d z • Y z⟩ : Bundle.TotalSpace F E) := by
  refine continuous_iff_continuousAt.2 fun z => ?_
  have hX' := (FiberBundle.continuousAt_totalSpace F
    fun y : Z => (⟨b y, X y⟩ : Bundle.TotalSpace F E)).1 (continuous_iff_continuousAt.1 hX z)
  have hY' := (FiberBundle.continuousAt_totalSpace F
    fun y : Z => (⟨b y, Y y⟩ : Bundle.TotalSpace F E)).1 (continuous_iff_continuousAt.1 hY z)
  have hb : ContinuousAt b z := hX'.1
  have h1 : ContinuousAt (fun y : Z => (trivializationAt F E (b z) ⟨b y, X y⟩).2) z := hX'.2
  have h2 : ContinuousAt (fun y : Z => (trivializationAt F E (b z) ⟨b y, Y y⟩).2) z := hY'.2
  have h3 : ContinuousAt (fun y : Z => c y • (trivializationAt F E (b z) ⟨b y, X y⟩).2 +
      d y • (trivializationAt F E (b z) ⟨b y, Y y⟩).2) z :=
    (hc.continuousAt.smul h1).add (hd.continuousAt.smul h2)
  have hp : b z ∈ (trivializationAt F E (b z)).baseSet :=
    FiberBundle.mem_baseSet_trivializationAt' (b z)
  refine (FiberBundle.continuousAt_totalSpace F
    fun y : Z => (⟨b y, c y • X y + d y • Y y⟩ : Bundle.TotalSpace F E)).2 ⟨hb, h3.congr ?_⟩
  filter_upwards [hb.preimage_mem_nhds
    ((trivializationAt F E (b z)).open_baseSet.mem_nhds hp)] with y hy
  have hy' : b y ∈ (trivializationAt F E (b z)).baseSet := hy
  have hl : IsLinearMap ℝ fun v : E (b y) => (trivializationAt F E (b z) ⟨b y, v⟩).2 :=
    (trivializationAt F E (b z)).linear ℝ hy'
  have ha : (trivializationAt F E (b z) ⟨b y, c y • X y + d y • Y y⟩).2 =
      (trivializationAt F E (b z) ⟨b y, c y • X y⟩).2 +
        (trivializationAt F E (b z) ⟨b y, d y • Y y⟩).2 := hl.map_add (c y • X y) (d y • Y y)
  have hs : (trivializationAt F E (b z) ⟨b y, c y • X y⟩).2 =
      c y • (trivializationAt F E (b z) ⟨b y, X y⟩).2 := hl.map_smul (c y) (X y)
  have ht : (trivializationAt F E (b z) ⟨b y, d y • Y y⟩).2 =
      d y • (trivializationAt F E (b z) ⟨b y, Y y⟩).2 := hl.map_smul (d y) (Y y)
  rw [hs, ht] at ha
  exact ha.symm

/-- A continuous section along a map is nonzero on an open set. -/
private theorem isOpen_section_ne_zero {b : Z → B} {X : ∀ z, E (b z)}
    (hX : Continuous fun z : Z => (⟨b z, X z⟩ : Bundle.TotalSpace F E)) :
    IsOpen {z : Z | X z ≠ 0} := by
  refine isOpen_iff_mem_nhds.2 fun z hz => ?_
  have hz' : X z ≠ 0 := hz
  have hX' := (FiberBundle.continuousAt_totalSpace F
    fun y : Z => (⟨b y, X y⟩ : Bundle.TotalSpace F E)).1 (continuous_iff_continuousAt.1 hX z)
  have hb : ContinuousAt b z := hX'.1
  have h1 : ContinuousAt (fun y : Z => (trivializationAt F E (b z) ⟨b y, X y⟩).2) z := hX'.2
  have hp : b z ∈ (trivializationAt F E (b z)).baseSet :=
    FiberBundle.mem_baseSet_trivializationAt' (b z)
  have h2 : (trivializationAt F E (b z) ⟨b z, X z⟩).2 ≠ 0 := fun h' => by
    have h3 : X z = 0 :=
      ((trivializationAt F E (b z)).linearEquivAt ℝ (b z) hp).map_eq_zero_iff.1 h'
    exact hz' h3
  filter_upwards [h1.eventually_ne h2, hb.preimage_mem_nhds
    ((trivializationAt F E (b z)).open_baseSet.mem_nhds hp)] with y hy hyb
  have hy' : b y ∈ (trivializationAt F E (b z)).baseSet := hyb
  have hl : IsLinearMap ℝ fun v : E (b y) => (trivializationAt F E (b z) ⟨b y, v⟩).2 :=
    (trivializationAt F E (b z)).linear ℝ hy'
  exact fun h0 : X y = 0 => hy ((congrArg
    (fun v : E (b y) => (trivializationAt F E (b z) ⟨b y, v⟩).2) h0).trans hl.map_zero)

end VectorBundle

/-- A field that is nowhere opposite to a continuous field outside an open ball is homotopic to it
outside every large closed ball. -/
private theorem exists_areHomotopicOn [CompactSpace M] {φ : EuclideanSpace ℝ (Fin n) → M}
    (hφ : IsOpenEmbedding φ) {X Y : ∀ x : M, TangentSpace (𝓡 n) x}
    {w : Canon.NonsingularVectorField n M} (hY : ∀ p ∈ (range φ)ᶜ, Y p = X p)
    (hw : ∀ p ∉ range φ, ¬SameRay ℝ (w p) (-Y p))
    (hX : Continuous fun p : M => (⟨p, X p⟩ : TangentBundle (𝓡 n) M)) :
    ∃ r : ℝ, ∀ s, r ≤ s → Canon.AreHomotopicOn (φ '' closedBall 0 s)ᶜ X w := by
  let G : I → ∀ p : M, TangentSpace (𝓡 n) p := fun t p => (1 - (t : ℝ)) • X p + (t : ℝ) • w p
  have hG : Continuous fun q : I × M => (⟨q.2, G q.1 q.2⟩ : TangentBundle (𝓡 n) M) := by
    have h1 : Continuous ((fun p : M => (⟨p, X p⟩ : TangentBundle (𝓡 n) M)) ∘
        (Prod.snd : I × M → M)) := hX.comp continuous_snd
    have h2 : Continuous ((fun p : M => (⟨p, w p⟩ : TangentBundle (𝓡 n) M)) ∘
        (Prod.snd : I × M → M)) := w.continuous_toFun.comp continuous_snd
    have hc : Continuous fun q : I × M => (q.1 : ℝ) :=
      continuous_subtype_val.comp continuous_fst
    exact continuous_section_combination (F := EuclideanSpace ℝ (Fin n))
      (E := (TangentSpace (𝓡 n) : M → Type)) (b := (Prod.snd : I × M → M))
      (X := fun q : I × M => X q.2) (Y := fun q : I × M => w q.2)
      (c := fun q : I × M => 1 - (q.1 : ℝ)) (d := fun q : I × M => (q.1 : ℝ))
      h1 h2 (continuous_const.sub hc) hc
  have hO : IsOpen {q : I × M | G q.1 q.2 ≠ 0} :=
    isOpen_section_ne_zero (F := EuclideanSpace ℝ (Fin n))
      (E := (TangentSpace (𝓡 n) : M → Type)) (b := (Prod.snd : I × M → M))
      (X := fun q : I × M => G q.1 q.2) hG
  have hK : IsCompact (Prod.snd '' {q : I × M | G q.1 q.2 ≠ 0}ᶜ) :=
    hO.isClosed_compl.isCompact.image continuous_snd
  have hKφ : Prod.snd '' {q : I × M | G q.1 q.2 ≠ 0}ᶜ ⊆ range φ := by
    rintro _ ⟨⟨t, p⟩, h, rfl⟩
    by_contra hp
    have h : (1 - (t : ℝ)) • X p + (t : ℝ) • w p = 0 := not_not.1 h
    have h' : (t : ℝ) • w p = (1 - (t : ℝ)) • -X p := by
      rw [smul_neg]
      exact eq_neg_of_add_eq_zero_right h
    refine hw p hp ?_
    rw [hY p hp]
    rcases t.2.1.eq_or_lt with h0 | h0
    · rw [← h0] at h'
      exact .inr (.inl (by simpa using h'.symm))
    rcases t.2.2.eq_or_lt with h1 | h1
    · rw [h1] at h'
      exact .inl (by simpa using h')
    exact .inr (.inr ⟨t, 1 - t, h0, sub_pos.2 h1, h'⟩)
  obtain ⟨r, hr⟩ :=
    ((hφ.isInducing.isCompact_preimage_iff hKφ).2 hK).isBounded.subset_closedBall 0
  refine ⟨r, fun s hs => ⟨fun t p => G t p,
    hG.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)),
    fun t p h => p.2 ?_, fun p => ?_, fun p => ?_⟩⟩
  · have hp : (p : M) ∈ Prod.snd '' {q : I × M | G q.1 q.2 ≠ 0}ᶜ :=
      ⟨(t, (p : M)), not_not.2 h, rfl⟩
    obtain ⟨v, hv⟩ := hKφ hp
    exact ⟨v, closedBall_subset_closedBall hs (hr (mem_preimage.2 (mem_of_eq_of_mem hv hp))), hv⟩
  · show (1 - ((0 : I) : ℝ)) • X p + ((0 : I) : ℝ) • w p = X p
    simp
  · show (1 - ((1 : I) : ℝ)) • X p + ((1 : I) : ℝ) • w p = w p
    simp

/-- A field that is homotopic to a nonsingular field outside a ball agrees outside a larger ball
with a nonsingular field in the same homotopy class. -/
private theorem exists_nonsingularVectorField [T2Space M] {f : EuclideanSpace ℝ (Fin n) → M}
    (hf : IsOpenEmbedding f) {X : ∀ x : M, TangentSpace (𝓡 n) x}
    {u : Canon.NonsingularVectorField n M}
    (h : Canon.AreHomotopicOn (f '' closedBall 0 1)ᶜ X u) :
    ∃ w : Canon.NonsingularVectorField n M, Canon.AreHomotopicOn univ w u ∧
      ∀ p ∉ f '' ball 0 2, w p = X p := by
  classical
  have := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) M
  set K := f '' closedBall (0 : EuclideanSpace ℝ (Fin n)) 1
  obtain ⟨H, hH, hne, h0, h1⟩ := h
  have hK : IsOpen Kᶜ := ((isCompact_closedBall _ _).image hf.continuous).isClosed.isOpen_compl
  have h3 : IsOpen (f '' ball (0 : EuclideanSpace ℝ (Fin n)) (3 / 2)) :=
    hf.isOpenMap _ isOpen_ball
  obtain ⟨χ, hχ0, hχ1, hχ⟩ := exists_continuous_zero_one_of_isCompact'
    ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) (3 / 2)).image hf.continuous)
    (hf.isOpenMap _ (isOpen_ball (x := (0 : EuclideanSpace ℝ (Fin n))) (ε := 2))).isClosed_compl
    (disjoint_compl_right_iff_subset.2 (image_mono (closedBall_subset_ball (by norm_num))))
  let c : M → I := fun p => ⟨χ p, hχ p⟩
  have hc : Continuous c := χ.continuous.subtype_mk _
  let G : I → ∀ p : M, TangentSpace (𝓡 n) p := fun s p =>
    if hp : p ∈ Kᶜ then H (s ⊔ c p) ⟨p, hp⟩ else u p
  have hGH : ∀ s p (hp : p ∈ Kᶜ), G s p = H (s ⊔ c p) ⟨p, hp⟩ := fun s p hp => dif_pos hp
  have hGu : ∀ {s p}, s ⊔ c p = 1 → G s p = u p := fun {s p} hsp => by
    by_cases hp : p ∈ Kᶜ
    · rw [hGH s p hp, hsp]
      exact h1 ⟨p, hp⟩
    · exact dif_neg hp
  have hG : Continuous fun p : I × M => (⟨p.2, G p.1 p.2⟩ : TangentBundle (𝓡 n) M) := by
    refine continuous_iff_continuousAt.2 fun ⟨s, p⟩ => ?_
    by_cases hp : p ∈ Kᶜ
    · refine (continuousOn_iff_continuous_domRestrict.2 ((hH.comp
        (f := fun q : (Prod.snd ⁻¹' Kᶜ : Set (I × M)) => (q.1.1 ⊔ c q.1.2, (⟨q.1.2, q.2⟩ : ↥Kᶜ)))
        ?_).congr fun q => ?_)).continuousAt ((hK.preimage continuous_snd).mem_nhds hp)
      · exact ((continuous_fst.comp continuous_subtype_val).sup (hc.comp
          (continuous_snd.comp continuous_subtype_val))).prodMk
            ((continuous_snd.comp continuous_subtype_val).subtype_mk _)
      · exact congrArg (Bundle.TotalSpace.mk q.1.2) (hGH _ _ q.2).symm
    · refine (u.continuous_toFun.comp continuous_snd).continuousAt.congr ?_
      filter_upwards [(h3.preimage continuous_snd).mem_nhds
        (image_mono (closedBall_subset_ball (by norm_num)) (not_not.1 hp))] with q hq
      refine congrArg (Bundle.TotalSpace.mk q.2) (hGu (sup_eq_right.2 ?_ |>.trans ?_)).symm
      all_goals rw [show c q.2 = 1 from Subtype.ext (hχ1 (image_mono ball_subset_closedBall hq))]
      exact q.1.2.2
  have hG0 : ∀ s p, G s p ≠ 0 := fun s p => by
    by_cases hp : p ∈ Kᶜ
    · exact hGH s p hp ▸ hne _ _
    · exact fun h => u.ne_zero p ((dif_neg hp).symm.trans h)
  refine ⟨⟨G 0, hG.comp (continuous_const.prodMk continuous_id), hG0 0⟩,
    ⟨fun s p => G s p, hG.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)),
      fun s p => hG0 s p, fun p => rfl, fun p => hGu (sup_eq_left.2 (c p).2.2)⟩, fun p hp => ?_⟩
  have hpK : p ∈ Kᶜ := fun h => hp (image_mono (closedBall_subset_ball (by norm_num)) h)
  refine (hGH 0 p hpK).trans ?_
  rw [show (0 : I) ⊔ c p = 0 from Subtype.ext ((max_eq_right (c p).2.1).trans (hχ0 hp))]
  exact h0 ⟨p, hpK⟩

/-- The signed sum of paths in the classes of the arcs of a spider differs from the official Euler
chain of the spider by a boundary. -/
private theorem sub_signedCellSum_mem_range {X : Type} [TopologicalSpace X]
    [CWComplex (univ : Set X)] [RelCWComplex.Finite (univ : Set X)] {x : X}
    {s : Canon.EulerSpider X x}
    {γ : ∀ a : Σ k, Canon.Cell X k, Path x (Canon.cellCenter a.1 a.2)}
    (hγ : ∀ a, Path.Homotopic.Quotient.mk (γ a) = s.arc a) :
    (EulerStructure.eulerChainEquiv X s.toEulerChain).chain - CWComplex.signedCellSum
        (fun a => simplexChain (Canon.Hurewicz.pathSimplex (γ a))) ∈
      LinearMap.range ((singularChainComplexB ℤ X).d 2 1).hom := by
  have h : (EulerStructure.eulerChainEquiv X s.toEulerChain).chain = CWComplex.signedCellSum
      (fun a => simplexChain (Canon.Hurewicz.pathSimplex (s.arc a).out)) :=
    (EulerStructure.chainEquiv_finsum 1 _).trans
      (congrArg _ (funext fun a => EulerStructure.chainEquiv_chain _))
  rw [h, ← CWComplex.signedCellSum_sub]
  refine CWComplex.signedCellSum_mem_range_d _ fun a => ?_
  obtain ⟨w, hw⟩ := exists_d_eq_sub_of_homotopic
    (show (s.arc a).out.Homotopic (γ a) from Quotient.exact ((s.arc a).out_eq.trans (hγ a).symm))
  refine ⟨w, hw.trans ?_⟩
  congr 2 <;> exact ContinuousMap.ext fun t => SingularSimplex.toMap_ofPath _ t

/-- The centre of a cell of a barycentric cell structure is officially the barycentre of the simplex
of the cell. -/
private theorem isBarycentre_cellCenter [Nonempty M] [CWComplex (univ : Set M)] [T2Space M]
    {T : Canon.SmoothTriangulation n M} (hT : T.IsBarycentricCellStructure)
    {a : Σ k, RelCWComplex.cell (univ : Set M) k}
    {t : Finset (Fin T.numVertices)} (ht : t ∈ T.complex.faces)
    (hat : CWComplex.closedCell a.1 a.2 = T.simplex t) :
    (Triangulation.equiv T.toTriangulation).IsBarycentre t (Canon.cellCenter a.1 a.2) := by
  obtain ⟨cell, hcell⟩ := hT.exists_cellEquiv
  obtain rfl : (cell a).1 = t := TriangulationB.eq_of_simplex_eq
    (T := Triangulation.equiv T.toTriangulation) (cell a).2 ht (by
      rw [Triangulation.simplex_equiv, Triangulation.simplex_equiv, ← hat,
        ← RelCWComplex.closure_openCell_eq_closedCell, (hcell a).2.1,
        SmoothTriangulation.closure_openSimplexImage _ (cell a).2])
  exact ⟨⟨_, T.simplexBarycentre_mem_realization ht⟩, fun i => rfl,
    (T.extend_apply _).symm.trans (hcell a).2.2.symm⟩

/-- **Corresponding Euler structures.**  Let a connected Hausdorff manifold have a smooth
triangulation and a finite CW structure.  A combinatorial Euler structure `e` and a vector field `u`
without zeros correspond in the sense of the proofs exactly when the CW structure is that of the
triangulation, with the cells centred at the barycentres, and `e` and the class of `u` correspond
officially. -/
theorem corresponds_iff [T2Space M] [ConnectedSpace M] [CWComplex (univ : Set M)]
    [RelCWComplex.Finite (univ : Set M)] (T : Canon.SmoothTriangulation n M)
    {e : Canon.EulerStructure M} {u : Canon.NonsingularVectorField n M} :
    T.Corresponds e u ↔ T.IsBarycentricCellStructure ∧
      SmoothEulerStructure.IsCanonical (𝓡 n) (Triangulation.equiv T.toTriangulation)
        (EulerStructure.eulerStructureEquiv M e)
        (SmoothEulerStructure.mk u (Manifold.isRelativeVectorField u)) := by
  constructor
  · rintro ⟨hT, f, x₀, s, hf, -, rfl, harc, hfield⟩
    choose γ hγ hγf using harc
    obtain ⟨h₁, h₂⟩ := (SmoothTriangulation.isCellStructure_iff T).1 hT.1
    obtain ⟨w, hwu, hw⟩ := exists_nonsingularVectorField hf hfield
    have hK := sub_signedCellSum_mem_range hγ
    let ξ₀ := EulerStructure.eulerChainEquiv M s.toEulerChain
    let ξ : CWComplex.EulerChain M :=
      { chain := CWComplex.signedCellSum fun a => simplexChain (Canon.Hurewicz.pathSimplex (γ a))
        point := ξ₀.point
        point_mem := ξ₀.point_mem
        d_chain := by
          obtain ⟨z, hz⟩ := hK
          rw [← ξ₀.d_chain]
          refine (eq_of_sub_eq_zero ?_).symm
          rw [← map_sub, ← hz, ← LinearMap.comp_apply, ← ModuleCat.hom_comp,
            HomologicalComplex.d_comp_d]
          rfl }
    let g : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 → M :=
      fun v => f ((2 : ℝ) • (v : EuclideanSpace ℝ (Fin n)))
    have hg : IsEmbedding g := hf.isEmbedding.comp
      ((Homeomorph.smulOfNeZero (2 : ℝ) two_ne_zero).isEmbedding.comp .subtypeVal)
    have hgr : range g = f '' closedBall 0 2 := by
      rw [show g = f ∘ (fun v => (2 : ℝ) • v) ∘ Subtype.val from rfl, range_comp, range_comp,
        Subtype.range_coe, image_smul, _root_.smul_closedBall _ _ zero_le_one, smul_zero,
        Real.norm_two, mul_one]
    have h2 : f '' ball 0 2 = interior (range g) := by
      rw [hgr]
      refine Subset.antisymm (interior_maximal (image_mono ball_subset_closedBall)
        (hf.isOpenMap _ isOpen_ball)) fun p hp => ?_
      obtain ⟨v, -, rfl⟩ := interior_subset hp
      refine ⟨v, ?_, rfl⟩
      rw [← interior_closedBall _ two_ne_zero]
      exact interior_maximal (fun y hy => hf.injective.mem_set_image.1 (interior_subset hy))
        (isOpen_interior.preimage hf.continuous) hp
    refine ⟨hT, (SmoothTriangulation.equiv T).2, h₁, h₂, ξ, Quot.sound
        (CWComplex.EulerChain.isQuotient_zero_of_sub_mem_range rfl (by
          rw [← neg_sub]
          exact neg_mem hK)), fun c t ht hct => isBarycentre_cellCenter hT ht hct,
      f '' ball 0 2, fun x => ⟨g, hg, by
        rw [PreconnectedSpace.connectedComponent_eq_univ, inter_univ, h2]⟩, ?_, w, w, ?_⟩
    · exact ⟨CWComplex.signedCellSum fun a => simplexChain
          ⟨fun t => ⟨_, image_mono (closedBall_subset_ball one_lt_two) (hγf a _)⟩,
            (map_continuous (Canon.Hurewicz.pathSimplex (γ a))).subtype_mk _⟩,
        (CWComplex.map_signedCellSum ((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom _)).f 1).hom.toAddMonoidHom _).trans
            (congrArg _ (funext fun a => map_simplexChain _ _))⟩
    · exact ⟨Manifold.isRelativeVectorField w,
        Quotient.sound ((Manifold.isHomologous_iff w u).1 ⟨f 0, hwu.mono (subset_univ _)⟩),
        (SingularField.isCanonicalFieldOn_iff T).2 hw,
        fun x _ h => w.ne_zero x (eq_zero_of_sameRay_self_neg h)⟩
  · rintro ⟨hT, -, h₁, h₂, ξ, hξ, hbary, U, hball, hζ, w, w', hw, hwu, hfield, hray⟩
    obtain ⟨φ, hφ, rfl⟩ : ∃ φ : EuclideanSpace ℝ (Fin n) → M, IsOpenEmbedding φ ∧
        range φ = U := by
      obtain ⟨g, hg, hgU⟩ := hball (Classical.arbitrary M)
      rw [PreconnectedSpace.connectedComponent_eq_univ, inter_univ] at hgU
      have hφ : IsEmbedding (g ∘ inclusion ball_subset_closedBall ∘ Homeomorph.unitBall) :=
        hg.comp ((IsEmbedding.inclusion ball_subset_closedBall).comp
          Homeomorph.unitBall.isEmbedding)
      have ho : IsOpen (range (g ∘ inclusion ball_subset_closedBall ∘ Homeomorph.unitBall)) :=
        (isOpenMap_of_injective (n := n) hφ.continuous hφ.injective).isOpen_range
      let O : TopologicalSpace.Opens M := ⟨interior (range g), isOpen_interior⟩
      let k : O → EuclideanSpace ℝ (Fin n) := fun p =>
        (hg.toHomeomorph.symm ⟨p.1, interior_subset p.2⟩).1
      have hk : Continuous k := continuous_subtype_val.comp
        (hg.toHomeomorph.symm.continuous.comp (continuous_subtype_val.subtype_mk _))
      have hki : Function.Injective k := fun p q h => Subtype.ext
        (congrArg Subtype.val (hg.toHomeomorph.symm.injective (Subtype.ext h)) :)
      have hW : IsOpen (range k) := (isOpenMap_of_injective (n := n) hk hki).isOpen_range
      refine ⟨_, ⟨hφ, ho⟩, hgU ▸ Subset.antisymm
        (interior_maximal (range_comp_subset_range _ _) ho) fun p hp => ?_⟩
      obtain ⟨y, rfl⟩ := interior_subset hp
      have hy : (y : EuclideanSpace ℝ (Fin n)) ∈ ball 0 1 := by
        rw [← interior_closedBall _ one_ne_zero]
        exact interior_maximal (range_subset_iff.2 fun p => Subtype.prop _) hW
          ⟨⟨g y, hp⟩, congrArg Subtype.val (hg.toHomeomorph.symm_apply_apply y)⟩
      obtain ⟨v, hv⟩ := Homeomorph.unitBall.surjective ⟨(y : EuclideanSpace ℝ (Fin n)), hy⟩
      exact ⟨v, congrArg (fun z => g (inclusion ball_subset_closedBall z)) hv⟩
    have hU : ContractibleSpace ↥(range φ) :=
      hφ.isEmbedding.toHomeomorph.symm.contractibleSpace
    have h0 : φ 0 ∈ range φ := mem_range_self 0
    obtain ⟨γ, hγ, hγξ⟩ := ξ.exists_spider_in h0 hζ
    have hcen : ∀ a : Σ k, Canon.Cell M k, Canon.cellCenter a.1 a.2 = ξ.point a := fun a => by
      obtain ⟨t, ht, -, hat⟩ := h₁ a.1 a.2
      obtain ⟨y, hy, hya⟩ := hbary a t ht hat
      obtain ⟨z, hz, hza⟩ := isBarycentre_cellCenter hT ht hat
      rw [← hya, ← hza]
      exact congrArg _ (Subtype.ext (funext fun i => (hz i).trans (hy i).symm))
    let s : Canon.EulerSpider M (φ 0) :=
      { arc := fun a => Path.Homotopic.Quotient.mk ((γ a).cast rfl (hcen a))
        sum_neg_one_pow := by
          have h := ξ.signedCellSum_one
          simp only [CWComplex.signedCellSum_eq_finsum, smul_eq_mul, mul_one] at h
          exact h }
    have hM : CompactSpace M := by
      have := RelCWComplex.finite_cells_of_finite (C := (univ : Set M))
      have hc : IsCompact (⋃ a : Σ k, RelCWComplex.cell (univ : Set M) k,
          RelCWComplex.closedCell a.1 a.2) :=
        isCompact_iUnion fun a => RelCWComplex.isCompact_closedCell
      have hc' : (⋃ a : Σ k, RelCWComplex.cell (univ : Set M) k,
          RelCWComplex.closedCell a.1 a.2) = univ := (iUnion_sigma _).trans CWComplex.union
      rw [hc'] at hc
      exact ⟨hc⟩
    let v : Canon.NonsingularVectorField n M := ⟨w, hw.1, hw.2.1⟩
    obtain ⟨r₀, hr₀⟩ := exists_areHomotopicOn (w := v) hφ
      ((SingularField.isCanonicalFieldOn_iff T).1 hfield) hray (by
        first
          | exact T.continuous_singularField
          | exact T.continuous_stiefelField
          | fun_prop)
    obtain ⟨r, hr, hrr, hrγ⟩ : ∃ r : ℝ, 0 < r ∧ r₀ ≤ r ∧
        ∀ a t, γ a t ∈ φ '' closedBall 0 r := by
      have := RelCWComplex.finite_cells_of_finite (C := (univ : Set M))
      have hc : IsCompact (φ ⁻¹' ⋃ a, range (γ a)) :=
        (hφ.isInducing.isCompact_preimage_iff
          (iUnion_subset fun a => range_subset_iff.2 (hγ a))).2
            (isCompact_iUnion fun a => isCompact_range (γ a).continuous)
      obtain ⟨r, hr⟩ := hc.isBounded.subset_closedBall 0
      refine ⟨max r (max r₀ 1), lt_max_of_lt_right (lt_max_of_lt_right one_pos),
        (le_max_left _ _).trans (le_max_right _ _), fun a t => ?_⟩
      obtain ⟨v, hv⟩ := hγ a t
      exact ⟨v, closedBall_subset_closedBall (le_max_left _ _)
        (hr (mem_iUnion.2 ⟨a, t, hv.symm⟩)), hv⟩
    have hψ : (φ ∘ fun v => r • v) '' closedBall 0 1 = φ '' closedBall 0 r := by
      rw [image_comp, image_smul, _root_.smul_closedBall _ _ zero_le_one, smul_zero,
        Real.norm_of_nonneg hr.le, mul_one]
    have h0r : φ 0 ∈ φ '' closedBall 0 r := ⟨0, mem_closedBall_self hr.le, rfl⟩
    refine ⟨hT, φ ∘ fun v => r • v, φ 0, s,
      hφ.comp (Homeomorph.smulOfNeZero r hr.ne').isOpenEmbedding, hψ ▸ h0r, ?_,
      fun a => ⟨_, rfl, fun t => hψ ▸ hrγ a t⟩, ?_⟩
    · refine (EulerStructure.eulerStructureEquiv M).injective (Eq.trans (Quot.sound
        (CWComplex.EulerChain.isQuotient_zero_of_sub_mem_range (funext hcen) ?_)) hξ)
      exact sub_sub_sub_cancel_right _ ξ.chain _ ▸
        sub_mem (sub_signedCellSum_mem_range (s := s) fun a => rfl) hγξ
    · rw [hψ]
      obtain ⟨p, hp⟩ := (Manifold.isHomologous_iff v u).2 (Quotient.exact hwu)
      exact (hr₀ r hrr).trans ((Manifold.areHomotopicOn_compl_singleton hp (φ 0)).mono
        (compl_subset_compl.2 (singleton_subset_iff.2 h0r)))

end Published2.Links.Correspondence
