import Canon.Bridge.Proofs.Kuperberg.NodeOfCircles
import Canon.Lemmas.FloerAnalysis.CLS.ConnectedSubfamily
import Canon.Lemmas.Links3.Proofs.Heegaard.DiscSystem
import Canon.Other.Proofs.Lemmas.Floer.Heegaard.DiscSystem
import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.BasedComponent
import Canon.Other.Proofs.Lemmas.QuantumInvariant.KuperbergBW.DiagramSystems

/-!
# Families of circles that bound discs

Disjoint smooth circles of a Heegaard surface, each of which bounds a disc in one of the two
handlebodies, are the rims of a disc system of this handlebody, provided that they leave no more
pieces of the surface than their number allows.  As many as the genus that do not disconnect the
surface form a maximal cut system, and the others are added one by one.
-/

noncomputable section

open Set Function Metric Topology Canon Canon.Floer.Heegaard
open scoped Manifold ContDiff

namespace Published3.Links.HeegaardDiscs

/-- A disc system may be renumbered. -/
theorem boundsDiscSystem_comp {M : Type*} [TopologicalSpace M] {U F : Set M} {m n : ℕ}
    {c : Fin m → Set M} (h : BoundsDiscSystem U F c) (σ : Fin n ≃ Fin m) :
    BoundsDiscSystem U F fun i => c (σ i) := by
  obtain ⟨e, he, hd, hball⟩ := h
  refine ⟨fun i => e (σ i), fun i => he (σ i), fun i j hij => hd (σ.injective.ne hij), ?_⟩
  rwa [σ.surjective.iUnion_comp fun i => e i '' {w | |(w.2 : ℝ)| < 1}]

/-- **Maximal cut systems.**  A maximal cut system of a Heegaard surface whose circles bound discs,
embedded or not, in one side bounds a disc system there. -/
theorem boundsDiscSystem_of_cutVertex {M : Type} [TopologicalSpace M] [T2Space M] {g : ℕ}
    {S : ClosedOrientedManifold 2} (a : CutVertex g S.carrier) {ι : S.carrier → M}
    (hι : IsEmbedding ι) {U V : Set M} (h : Canon.IsHeegaardSplitting g U V)
    (hr : range ι = U ∩ V)
    (ha : ∀ i, ∃ (α : Circle → M) (D : C(closedBall (0 : ℂ) 1, U)), IsEmbedding α ∧
      ι '' (a.curve i).range = range α ∧
      ∀ (z : closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u → (D z : M) = α u) :
    BoundsDiscSystem U (U ∩ V) fun i => ι '' (a.curve i).range := by
  obtain ⟨H, m, B, e, E, hE, hEi, hEU, hEF, hEa⟩ := a.exists_map_lowSide h.isHandlebody_left
    h.inter_eq_boundary_left hι hr fun i => by
      obtain ⟨α, D, hα, hαr, hD⟩ := ha i
      obtain ⟨f, hf, hfi, hfα⟩ := exists_nullhomotopic_of_disc hα hD
      exact ⟨f, hf, hfi, (hαr.trans (congrArg range (funext hfα)).symm).subset⟩
  have hK := (isClosed_closure (s := m.lowSide)).isCompact
  rw [← Bridge.sideBelow_zero] at hE hEi hEU hK
  have := isCompact_iff_compactSpace.1 hK
  have hmid := m.sideBelow_inter_reverse 0
  rw [neg_zero] at hmid
  have hd := (m.boundsDiscSystem_sideBelow e).image (f := E)
    (hE.domRestrict.isClosedEmbedding hEi.injective).isEmbedding
  rw [hEU, inter_eq_left.2 inter_subset_left, hmid, hEF] at hd
  simpa only [← B.range_core, hEa] using hd

/-- Euclidean space is a product with a line, whose parameter is the negative first coordinate. -/
private theorem exists_homeomorph_cons (n : ℕ) :
    ∃ ψ : EuclideanSpace ℝ (Fin n) × ℝ ≃ₜ EuclideanSpace ℝ (Fin (n + 1)),
      ∀ z, (ψ.symm z).2 = -z 0 := by
  let R : (Fin n → ℝ) × ℝ ≃ₜ (Fin (n + 1) → ℝ) :=
    { toFun := fun p => Fin.cons (-p.2) p.1
      invFun := fun z => (fun i => z i.succ, -z 0)
      left_inv := fun p => Prod.ext (funext fun _ => rfl) (by first | exact neg_neg p.2 | simp)
      right_inv := fun z => funext fun i => by
        cases i using Fin.cases with
        | zero => first | exact neg_neg (z 0) | simp
        | succ j => rfl
      continuous_toFun := continuous_pi fun i => by
        cases i using Fin.cases with
        | zero => exact continuous_snd.neg
        | succ j => exact (continuous_apply j).comp continuous_fst
      continuous_invFun :=
        (continuous_pi fun i => continuous_apply i.succ).prodMk (continuous_apply 0).neg }
  exact ⟨((EuclideanSpace.equiv (Fin n) ℝ).toHomeomorph.prodCongr (Homeomorph.refl ℝ)).trans
    (R.trans (EuclideanSpace.equiv (Fin (n + 1)) ℝ).toHomeomorph.symm), fun _ => rfl⟩

/-- A side of a collared surface is a manifold with boundary, if it is one off the surface. -/
private theorem isManifold_of_collar {X S : Type*} {M : Type} [TopologicalSpace X]
    [CompactSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X] [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [TopologicalSpace M] [T2Space M]
    {c : S × ℝ → X} (hc : IsOpenEmbedding c) {K : Set X} (hK : ∀ p, c p ∈ K ↔ p.2 ≤ 0)
    {U : Set M} (f : K ≃ₜ U)
    (hU : ∀ x : U, (∃ e : OpenPartialHomeomorph U (EuclideanHalfSpace 3), x ∈ e.source) ∨
      ∃ q, (f.symm x : X) = c (q, 0)) :
    Canon.IsTopologicalManifoldWithBoundary 3 U := by
  have : SecondCountableTopology X :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) X
  refine ⟨inferInstance, f.symm.secondCountableTopology, fun x => ?_⟩
  obtain hx | ⟨q, hq⟩ := hU x
  · exact hx
  obtain ⟨ψ, hψ⟩ : ∃ ψ : EuclideanSpace ℝ (Fin 2) × ℝ ≃ₜ EuclideanSpace ℝ (Fin 3),
      ∀ z, (ψ.symm z).2 = -z 0 := exists_homeomorph_cons 2
  have : Nonempty (S × ℝ) := ⟨(q, 0)⟩
  let j := hc.toOpenPartialHomeomorph c
  let D : OpenPartialHomeomorph (S × ℝ) (EuclideanSpace ℝ (Fin 3)) :=
    ((chartAt (EuclideanSpace ℝ (Fin 2)) q).prod
      (OpenPartialHomeomorph.refl ℝ)).transHomeomorph ψ
  have hjs : (q, (0 : ℝ)) ∈ j.source := by first | exact mem_univ _ | simp [j]
  have hs : c (q, 0) ∈ (j.symm.trans D).source := by
    rw [OpenPartialHomeomorph.trans_source]
    refine ⟨j.map_source hjs, ?_⟩
    have hj0 : j.symm (c (q, 0)) = (q, 0) := j.left_inv hjs
    rw [mem_preimage, hj0]
    exact ⟨mem_chart_source _ q, trivial⟩
  let Θ : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin 3)) := j.symm.trans D
  have hΘ : ∀ z : EuclideanSpace ℝ (Fin 3), Θ.symm z ∈ K ↔ 0 ≤ z 0 := fun z => by
    have e : (ψ.symm z).2 ≤ 0 ↔ 0 ≤ z 0 := by rw [hψ, neg_nonpos]
    exact (hK (D.symm z)).trans e
  have hI : ∀ y : EuclideanHalfSpace 3, Θ.symm ((𝓡∂ 3) y) ∈ K := fun y => (hΘ _).2 y.2
  have hr : ∀ k : K, (k : X) ∈ Θ.source → (𝓡∂ 3) ((𝓡∂ 3).symm (Θ k)) = Θ k := fun k hk => by
    have h0 : 0 ≤ (Θ k) 0 := (hΘ (Θ k)).1 (by rw [Θ.left_inv hk]; exact k.2)
    exact (𝓡∂ 3).right_inv ⟨⟨Θ k, h0⟩, rfl⟩
  let A : OpenPartialHomeomorph K (EuclideanHalfSpace 3) :=
    { toFun := fun k => (𝓡∂ 3).symm (Θ k)
      invFun := fun y => ⟨Θ.symm ((𝓡∂ 3) y), hI y⟩
      source := {k | (k : X) ∈ Θ.source}
      target := {y | (𝓡∂ 3) y ∈ Θ.target}
      map_source' := fun k hk => by
        show (𝓡∂ 3) ((𝓡∂ 3).symm (Θ k)) ∈ Θ.target
        rw [hr k hk]
        exact Θ.map_source hk
      map_target' := fun y hy => by
        have hy' : (𝓡∂ 3) y ∈ Θ.target := hy
        exact Θ.map_target hy'
      left_inv' := fun k hk => Subtype.ext (by
        show Θ.symm ((𝓡∂ 3) ((𝓡∂ 3).symm (Θ k))) = (k : X)
        rw [hr k hk]
        exact Θ.left_inv hk)
      right_inv' := fun y hy => by
        have hy' : (𝓡∂ 3) y ∈ Θ.target := hy
        show (𝓡∂ 3).symm (Θ (Θ.symm ((𝓡∂ 3) y))) = y
        rw [Θ.right_inv hy']
        exact (𝓡∂ 3).left_inv y
      open_source := Θ.open_source.preimage continuous_subtype_val
      open_target := Θ.open_target.preimage (𝓡∂ 3).continuous
      continuousOn_toFun := (𝓡∂ 3).continuous_symm.comp_continuousOn
        (Θ.continuousOn.comp continuous_subtype_val.continuousOn fun _ h => h)
      continuousOn_invFun := IsInducing.subtypeVal.continuousOn_iff.2
        (Θ.continuousOn_symm.comp (𝓡∂ 3).continuous.continuousOn fun _ h => h) }
  have hA : (f.symm x : X) ∈ Θ.source := by
    rw [hq]
    exact hs
  refine ⟨f.symm.toOpenPartialHomeomorph.trans A, ?_⟩
  rw [OpenPartialHomeomorph.trans_source]
  exact ⟨trivial, hA⟩

/-- A side in which the circles of a maximal cut system bound discs is a compact manifold. -/
private theorem isManifold_of_cutVertex {M : Type} [TopologicalSpace M] [T2Space M] {g : ℕ}
    {S : ClosedOrientedManifold 2} (a : CutVertex g S.carrier) {ι : S.carrier → M}
    (hι : IsEmbedding ι) {U V : Set M} (h : Canon.IsHeegaardSplitting g U V)
    (hr : range ι = U ∩ V)
    (ha : ∀ i, ∃ (α : Circle → M) (D : C(closedBall (0 : ℂ) 1, U)), IsEmbedding α ∧
      ι '' (a.curve i).range = range α ∧
      ∀ (z : closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u → (D z : M) = α u) :
    Canon.IsTopologicalManifoldWithBoundary 3 U ∧ IsCompact U := by
  obtain ⟨_, m, _, _, E, hE, hEi, hEU, hEF, _⟩ := a.exists_map_lowSide h.isHandlebody_left
    h.inter_eq_boundary_left hι hr fun i => by
      obtain ⟨α, D, hα, hαr, hD⟩ := ha i
      obtain ⟨f, hf, hfi, hfα⟩ := exists_nullhomotopic_of_disc hα hD
      exact ⟨f, hf, hfi, (hαr.trans (congrArg range (funext hfα)).symm).subset⟩
  have hK := (isClosed_closure (s := m.lowSide)).isCompact
  have := isCompact_iff_compactSpace.1 hK
  have hf := (hE.domRestrict.isClosedEmbedding hEi.injective).isEmbedding
  let f : closure m.lowSide ≃ₜ U := hf.toHomeomorph.trans
    (Homeomorph.setCongr ((image_eq_range E _).symm.trans hEU))
  refine ⟨isManifold_of_collar
    (m.isLocalDiffeomorph.isLocalHomeomorph.isOpenEmbedding_of_injective m.injective)
    (fun p => Bridge.collar_mem_closure_lowSide_iff m p.1 p.2) f fun x => ?_, ?_⟩
  · by_cases hx : (x : M) ∈ V
    · right
      have hxF : (x : M) ∈ U ∩ V := ⟨x.2, hx⟩
      obtain ⟨_, ⟨⟨q, r⟩, ⟨-, hr0⟩, rfl⟩, hq⟩ := hEF.ge hxF
      obtain rfl : r = 0 := hr0
      have hqK := (Bridge.collar_mem_closure_lowSide_iff m q 0).2 le_rfl
      have hxq : x = f ⟨m.collar (q, 0), hqK⟩ := Subtype.ext hq.symm
      exact ⟨q, congrArg Subtype.val ((congrArg f.symm hxq).trans (f.symm_apply_apply _))⟩
    · left
      refine exists_halfSpace_chart_of_mem_manifoldInterior
        (Classical.byContradiction fun hb => hx ?_)
      have hxF : (x : M) ∈ U ∩ V := h.inter_eq_boundary_left.subset ⟨x, hb, rfl⟩
      exact hxF.2
  · rw [← hEU]
    exact hK.image_of_continuousOn hE

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {g : ℕ} {S : ClosedOrientedManifold 2} [ConnectedSpace S.carrier] {ι : S.carrier → M}
  {U V : Set M} {n : ℕ} {c : Fin n → Circle → S.carrier}

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
/-- As many disjoint smooth circles as the genus, with connected complement, bound a disc system
as soon as each of them bounds a disc. -/
theorem boundsDiscSystem_of_isPreconnected [T2Space M] (hg : IsSurfaceOfType g 0 S.carrier)
    (hι : IsEmbedding ι) (h : Canon.IsHeegaardSplitting g U V) (hr : range ι = U ∩ V)
    {c : Fin g → Circle → S.carrier}
    (hc : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ (c i))
    (hd : Pairwise fun i j => Disjoint (range (c i)) (range (c j)))
    (hconn : IsConnected (⋃ i, range (c i))ᶜ)
    (hD : ∀ i, ∃ (α : Circle → M) (D : C(closedBall (0 : ℂ) 1, U)), IsEmbedding α ∧
      ι '' range (c i) = range α ∧
      ∀ (z : closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u → (D z : M) = α u) :
    BoundsDiscSystem U (U ∩ V) fun i => ι '' range (c i) := by
  have hcut : IsCutSystem fun i => SimpleClosedCurve.ofCircle (c i) (hc i) := by
    simpa only [IsCutSystem, SimpleClosedCurve.range_ofCircle] using And.intro hd hconn
  let a : CutVertex g S.carrier := ⟨_, hcut, hcut.maximal_of_isSurfaceOfType hg⟩
  have har : ∀ i, (a.curve i).range = range (c i) := fun i =>
    SimpleClosedCurve.range_ofCircle (hc i)
  have := boundsDiscSystem_of_cutVertex a hι h hr fun i => (har i).symm ▸ hD i
  simpa only [har] using this

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
/-- A side in which as many circles as the genus, with connected complement, bound discs is a
compact manifold. -/
private theorem isManifold_of_isPreconnected [T2Space M] (hg : IsSurfaceOfType g 0 S.carrier)
    (hι : IsEmbedding ι) (h : Canon.IsHeegaardSplitting g U V) (hr : range ι = U ∩ V)
    {c : Fin g → Circle → S.carrier}
    (hc : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ (c i))
    (hd : Pairwise fun i j => Disjoint (range (c i)) (range (c j)))
    (hconn : IsConnected (⋃ i, range (c i))ᶜ)
    (hD : ∀ i, ∃ (α : Circle → M) (D : C(closedBall (0 : ℂ) 1, U)), IsEmbedding α ∧
      ι '' range (c i) = range α ∧
      ∀ (z : closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u → (D z : M) = α u) :
    Canon.IsTopologicalManifoldWithBoundary 3 U ∧ IsCompact U := by
  have hcut : IsCutSystem fun i => SimpleClosedCurve.ofCircle (c i) (hc i) := by
    simpa only [IsCutSystem, SimpleClosedCurve.range_ofCircle] using And.intro hd hconn
  let a : CutVertex g S.carrier := ⟨_, hcut, hcut.maximal_of_isSurfaceOfType hg⟩
  have har : ∀ i, (a.curve i).range = range (c i) := fun i =>
    SimpleClosedCurve.range_ofCircle (hc i)
  exact isManifold_of_cutVertex a hι h hr fun i => (har i).symm ▸ hD i

/-- **Families of circles that bound discs.**  Disjoint smooth circles of a Heegaard surface, as
many as the genus and the number of some points that meet all components of the complement leave,
bound a disc system as soon as each of them bounds a disc. -/
theorem boundsDiscSystem_of_circles [T2Space M] (hg : IsSurfaceOfType g 0 S.carrier)
    (hι : IsEmbedding ι) (h : Canon.IsHeegaardSplitting g U V) (hr : range ι = U ∩ V)
    (hc : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ (c i))
    (hd : Pairwise fun i j => Disjoint (range (c i)) (range (c j))) {k : ℕ}
    (hn : g + k ≤ n + 1) (w : Fin k → S.carrier)
    (hw : ∀ x ∉ ⋃ i, range (c i), ∃ i, w i ∈ connectedComponentIn (⋃ i, range (c i))ᶜ x)
    (hD : ∀ i, ∃ (α : Circle → M) (D : C(closedBall (0 : ℂ) 1, U)), IsEmbedding α ∧
      ι '' range (c i) = range α ∧
      ∀ (z : closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u → (D z : M) = α u) :
    BoundsDiscSystem U (U ∩ V) fun i => ι '' range (c i) := by
  classical
  have hcl : ∀ i, IsClosed (range (c i)) := fun i =>
    (isCompact_range (hc i).isEmbedding.continuous).isClosed
  have hint : ∀ i, Dense (range (c i))ᶜ := fun i =>
    interior_eq_empty_iff_dense_compl.1 (CurveSystem.interior_range_eq_empty (hc i).isEmbedding)
  have : LocallyConnectedSpace S.carrier :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) _
  obtain ⟨T, hT, hTc⟩ := FloerAnalysis.exists_subfamily_isPreconnected_compl hcl hint hd
    (W := Finset.univ.image w) (m := g)
    (fun x hx => by
      obtain ⟨i, hi⟩ := hw x hx
      exact ⟨w i, Finset.mem_image_of_mem w (Finset.mem_univ i), hi⟩)
    (by
      have := Finset.card_image_le (s := Finset.univ) (f := w)
      simp only [Finset.card_univ, Fintype.card_fin] at this ⊢
      omega)
  have hTr : (⋃ i, range (c (T.orderEmbOfFin hT i))) = ⋃ i ∈ T, range (c i) := by
    rw [← Finset.set_biUnion_coe, ← T.range_orderEmbOfFin hT, biUnion_range]
  have hbase := boundsDiscSystem_of_isPreconnected hg hι h hr
    (c := fun i => c (T.orderEmbOfFin hT i)) (fun i => hc _)
    (fun i j hij => hd ((T.orderEmbOfFin hT).injective.ne hij))
    (by
      rw [hTr]
      exact ⟨(FloerAnalysis.dense_biUnion_compl hcl hint T).nonempty, hTc⟩) fun i => hD _
  have hside := isManifold_of_isPreconnected hg hι h hr
    (c := fun i => c (T.orderEmbOfFin hT i)) (fun i => hc _)
    (fun i j hij => hd ((T.orderEmbOfFin hT).injective.ne hij))
    (by
      rw [hTr]
      exact ⟨(FloerAnalysis.dense_biUnion_compl hcl hint T).nonempty, hTc⟩) fun i => hD _
  have key : ∀ T' : Finset (Fin n), ∃ (m : ℕ) (σ : Fin m → Fin n), Injective σ ∧
      ↑T' ⊆ range σ ∧ BoundsDiscSystem U (U ∩ V) fun i => ι '' range (c (σ i)) := by
    intro T'
    induction T' using Finset.induction with
    | empty => exact ⟨g, _, (T.orderEmbOfFin hT).injective, by simp, hbase⟩
    | insert j T' _ ih =>
      obtain ⟨m, σ, hσ, hT', hB⟩ := ih
      by_cases hj : j ∈ range σ
      · exact ⟨m, σ, hσ, by simpa [insert_subset_iff] using ⟨hj, hT'⟩, hB⟩
      · refine ⟨m + 1, Fin.cons j σ, Fin.cons_injective_iff.2 ⟨hj, hσ⟩, ?_, ?_⟩
        · rw [Fin.range_cons, Finset.coe_insert]
          exact insert_subset_insert hT'
        · have := boundsDiscSystem_cons S.orientation hι hr hside.1 hside.2
            h.inter_eq_boundary_left hB (fun i => hcl _) (hc j)
            fun i => hd fun e => hj ⟨i, e.symm⟩
          convert this using 3 with i
          cases i using Fin.cases <;> rfl
  obtain ⟨m, σ, hσ, hu, hB⟩ := key Finset.univ
  let e := Equiv.ofBijective σ ⟨hσ, range_eq_univ.1 (univ_subset_iff.1 (by simpa using hu))⟩
  simpa only [show ∀ i, σ (e.symm i) = i from e.apply_symm_apply] using
    boundsDiscSystem_comp hB e.symm

end Published3.Links.HeegaardDiscs
