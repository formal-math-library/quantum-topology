/-
The graph-like basis of a sphere with two or three coloured points.
-/
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.FlatUnique
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.StraightEnds
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.VectorsExist
import Canon.Lemmas.TemperleyLieb.JonesWenzl
import Canon.WRT.IntegralLattice

/-!
# The graph-like basis of a sphere with two or three points

Over a disc with two or three coloured points a flat tangle without closed bands has the vector zero
or joins different points, and then it has the vector of the graph.  So a lattice that is spanned by
the vector of such a tangle has the graph-like vector as its basis.

## Main results

* `FurtherTheorems.GraphLikeBasis.IsFlatPresentation.mk_eq_mk_of_joinsApart`: tangles which join
  different points have the same vector.
* `FurtherTheorems.GraphLikeBasis.IsFlatPresentation.exists_basis_of_flat`: the basis.
-/

open scoped Manifold ContDiff
open BordismB Function Manifold Metric Set Skein TemperleyLiebB WRT WRT.PointStateSpace

noncomputable section

namespace FurtherTheorems.GraphLikeBasis

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] [T2Space F] {nV nE : ℕ} {G : StripGraph F nV nE}
  {o : Manifold.Orientation (𝓡 2) F} {point : Fin nV → ℕ} {S E : ExtendedSurface}
  [IsEmpty E.surface.carrier] {P : BandedPoints S} {H : ExtendedBordismB E S}
  {κ : H.toBordismB.carrier → F × ℝ} {p : ℕ} {A : ℂˣ} {ρ : F → ℝ}
  {T T' K K' : Set H.toBordismB.carrier}

omit [IsEmpty E.surface.carrier] in
/-- The centres of the strands are on the intervals of the points. -/
theorem iUnion_strandCentres_inter :
    ⋃ i : Fin P.count, strandCentres P H ∩ pointArc P H i = strandCentres P H := by
  rw [← inter_iUnion, inter_eq_left.2 strandCentres_subset]

/-- The centre lines of a tangle meet the boundary in the centres of the strands. -/
theorem inter_boundary_eq (hT : P.IsTangle H.toBordismB.outCollar T)
    (hK : Directed.IsRelFramingOf (𝓡∂ (2 + 1)) univ
      (fun j t => H.toBordismB.outCollar (halfLineMk 0, P.cable j t)) T K) :
    K ∩ (𝓡∂ (2 + 1)).boundary H.toBordismB.carrier = strandCentres P H := by
  obtain ⟨-, n, m, b, a, hp, hTp, hKp⟩ := hK
  rw [← bandLines_zero] at hKp
  subst hKp
  ext x
  refine ⟨fun h => (mem_boundary_iff_mem_strandCentres hT hp hTp h.1).1 h.2, fun h => ?_⟩
  obtain ⟨j, hj⟩ := exists_mem_line hp h
  have hx : x ∈ bandLines b a {0} := Or.inr (mem_iUnion.2 ⟨j, hj⟩)
  exact ⟨hx, (mem_boundary_iff_mem_strandCentres hT hp hTp hx).2 h⟩

variable (hu : HasUniqueValues p A) (hκ : IsFlatPresentation G o point P H κ)
  (hρ : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ ρ) (hr : range κ = {q | q.2 ^ 2 ≤ ρ q.1})
  (h0 : ∀ x, ρ x ≤ 0 → mfderiv (𝓡 2) 𝓘(ℝ, ℝ) ρ x ≠ 0)
  {φ : {x | 0 ≤ ρ x} ≃ₜ closedBall (0 : ℂ) 1}
  (hφ : ∀ x : {x | 0 ≤ ρ x}, ρ x = 0 → ‖(φ x : ℂ)‖ = 1)
  (hT : P.IsTangle H.toBordismB.outCollar T)
  (hK : Directed.IsRelFramingOf (𝓡∂ (2 + 1)) univ
    (fun j t => H.toBordismB.outCollar (halfLineMk 0, P.cable j t)) T K)
  (hflat : κ '' T ⊆ univ ×ˢ {0})
include hu hκ hρ hr h0 hφ hT hK hflat

/-- **Flat tangles with a vector other than zero** and without closed bands join different
points. -/
theorem IsFlatPresentation.joinsApart_of_mk_ne_zero (h2 : 2 ≤ P.count)
    (hc : ∀ x ∈ K, (connectedComponentIn K x ∩
      (𝓡∂ (2 + 1)).boundary H.toBordismB.carrier).Nonempty)
    (hne : PointStateSpace.mk p A ⟨⟨E, inferInstance⟩, H, T, hT⟩ ≠ 0) :
    JoinsApart K fun i : Fin P.count => strandCentres P H ∩ pointArc P H i := by
  have hV := inter_boundary_eq hT hK
  have hpair : JoinsPairs K (strandCentres P H) := by
    obtain ⟨-, n, m, b, a, hp, hTp, hKp⟩ := id hK
    rw [← bandLines_zero] at hKp
    subst hKp
    exact joinsPairs_bandLines hT hp hTp hc
  intro x hx
  obtain ⟨y, hy, z, hz, hyz, hxyz⟩ := hpair x hx
  obtain ⟨i, hyi⟩ := mem_iUnion.1 (strandCentres_subset hy)
  obtain ⟨j, hzj⟩ := mem_iUnion.1 (strandCentres_subset hz)
  refine ⟨i, j, ?_, y, ⟨hy, hyi⟩, z, ⟨hz, hzj⟩, by rw [iUnion_strandCentres_inter, hxyz]⟩
  rintro rfl
  obtain ⟨k, rfl⟩ := (strandCentres_inter_pointArc i).subset ⟨hy, hyi⟩
  obtain ⟨l, rfl⟩ := (strandCentres_inter_pointArc i).subset ⟨hz, hzj⟩
  have : Nontrivial (Fin P.count) := Fin.nontrivial_iff_two_le.2 h2
  obtain ⟨i', hi'⟩ := _root_.exists_ne i
  refine hne (hκ.mk_eq_zero_of_joined hu hρ hr h0 hφ hT hK hflat hc hi'.symm (k := k) (l := l)
    (fun h => hyz (by rw [h])) ?_)
  rw [← connectedComponentIn_eq (hxyz.superset (Or.inl rfl)).1]
  exact (hxyz.superset (Or.inr rfl)).1

/-- **Tangles which join different points** of at most three have the same vector. -/
theorem IsFlatPresentation.mk_eq_mk_of_joinsApart (h3 : P.count ≤ 3)
    (h : JoinsApart K fun i : Fin P.count => strandCentres P H ∩ pointArc P H i)
    (hT' : P.IsTangle H.toBordismB.outCollar T')
    (hK' : Directed.IsRelFramingOf (𝓡∂ (2 + 1)) univ
      (fun j t => H.toBordismB.outCollar (halfLineMk 0, P.cable j t)) T' K')
    (hflat' : κ '' T' ⊆ univ ×ˢ {0})
    (h' : JoinsApart K' fun i : Fin P.count => strandCentres P H ∩ pointArc P H i) :
    PointStateSpace.mk p A ⟨⟨E, inferInstance⟩, H, T, hT⟩ =
      PointStateSpace.mk p A ⟨⟨E, inferInstance⟩, H, T', hT'⟩ := by
  obtain ⟨f, hf, hfi, hf1, hfb⟩ := hκ.exists_flatCoordinate hρ hr h0 hφ
  have hV := inter_boundary_eq hT hK
  have hV' := inter_boundary_eq hT' hK'
  have hbd : ∀ {T K : Set H.toBordismB.carrier} (_ : P.IsTangle H.toBordismB.outCollar T)
      (_ : Directed.IsRelFramingOf (𝓡∂ (2 + 1)) univ
        (fun j t => H.toBordismB.outCollar (halfLineMk 0, P.cable j t)) T K) (x),
      connectedComponentIn K x ∩ (𝓡∂ (2 + 1)).boundary H.toBordismB.carrier =
        connectedComponentIn K x ∩ strandCentres P H := fun hT hK x => by
    rw [← inter_boundary_eq hT hK, ← inter_assoc, inter_eq_left.2 (connectedComponentIn_subset _ _)]
  have hne : ∀ {K : Set H.toBordismB.carrier},
      JoinsApart K (fun i : Fin P.count => strandCentres P H ∩ pointArc P H i) →
      ∀ x ∈ K, (connectedComponentIn K x ∩ strandCentres P H).Nonempty := fun {K} h x hx => by
    obtain ⟨i, j, -, y, -, z, -, hyz⟩ := h x hx
    rw [iUnion_strandCentres_inter] at hyz
    exact hyz ▸ insert_nonempty _ _
  have hsub : ∀ {T K : Set H.toBordismB.carrier}, Directed.IsRelFramingOf (𝓡∂ (2 + 1)) univ
      (fun j t => H.toBordismB.outCollar (halfLineMk 0, P.cable j t)) T K → K ⊆ T := by
    rintro T K ⟨-, n, m, b, a, hp, rfl, rfl⟩
    exact relCoreSet_subset b a
  refine hκ.mk_eq_mk_of_disc hu hr ⟨φ⟩ hT hT' hK hK' hflat hflat'
    (fun x hx => hbd hT hK x ▸ hne h x hx) (fun x hx => hbd hT' hK' x ▸ hne h' x hx) fun x hx => ?_
  rw [hbd hT hK, hbd hT' hK']
  by_cases hxV : x ∈ strandCentres P H
  · have key := JoinsApart.inter_eq (f := f) (B := {y | (κ y).2 = 0}) (A := pointArc P H)
      (S := fun i => strandCentres P H ∩ pointArc P H i) (x := x) (by simpa using h3)
      hf.continuousOn hfi (fun y _ => hf1 y)
      (fun i => isCompact_Icc.image_of_continuousOn (continuousOn_pointArc i))
      (fun i => isPreconnected_Icc.image _ (continuousOn_pointArc i))
      (fun i y hy => hκ.pointArc_level hy)
      (fun i y hy => hfb y (pointArc_subset_boundary i hy) (hκ.pointArc_level hy)) disjoint_pointArc
      (fun i => inter_subset_right) (fun i => (finite_range _).inter_of_left _)
      (isCompact_of_isRelFramingOf hK) (isCompact_of_isRelFramingOf hK') ?_ ?_
      (fun i y hy => (hV.superset hy.1).1) (fun i y hy => (hV'.superset hy.1).1) h h'
      (by rwa [iUnion_strandCentres_inter])
    · rwa [iUnion_strandCentres_inter] at key
    · exact fun y hy => (hflat (mem_image_of_mem κ (hsub hK hy))).2
    · exact fun y hy => (hflat' (mem_image_of_mem κ (hsub hK' hy))).2
  · have h1 : x ∉ K := fun h => hxV (hV.subset ⟨h, hx⟩)
    have h2 : x ∉ K' := fun h => hxV (hV'.subset ⟨h, hx⟩)
    rw [connectedComponentIn_eq_empty h1, connectedComponentIn_eq_empty h2]

omit hρ hr h0 hφ hT hK hflat in
/-- If every edge ends in a point, the graph-like vector is that of straight strands. -/
theorem IsFlatPresentation.isFlatVector_id {loop : Fin 0 → Fin nE} (hG : IsGraphLikeTree G loop)
    (he : ∀ e, ∃ b, (e, b) ∈ G.pointEnds) {σ : Fin nE → ℕ}
    (hσ : σ ∈ lollipopColourings G loop p point) {v : PointStateSpace p A P}
    (hv : IsFlatGraphVector G loop H κ σ v) :
    IsFlatVector G loop H κ (halfStickColouring G loop σ) (fun _ => Diagram.id _)
      (∅ : Finset (Σ i, Fin (loopExponent G loop σ i))) v := by
  obtain ⟨ψ⟩ : Nonempty (F ≃ₜ interior (Manifold3.discWithHoles 0)) := by
    rcases hG with h | ⟨-, h, -⟩
    exacts [h.1, h]
  obtain ⟨w, hw, rfl⟩ := hv
  have hw0 : ∀ D s, D ≠ (fun _ => Diagram.id _) → w D s = 0 := fun D s hD => by
    obtain ⟨e, he'⟩ := ne_iff.1 hD
    obtain ⟨b, hb⟩ := he e
    exact (hw D s).unique hu hκ ψ (fun i => i.elim0)
      (fun _ hh => halfStickColouring_eq_point hG hσ hh)
      (hκ.isFlatVector_zero hb (halfStickColouring_eq_point hG hσ hb) he' (hw D s))
  convert hw (fun _ => Diagram.id _) ∅
  rw [graphLikeSum, Fintype.sum_eq_single (fun _ => Diagram.id _) fun D hD =>
    Finset.sum_eq_zero fun s _ => by rw [hw0 D s hD, smul_zero], Fintype.sum_subsingleton _ ∅,
    Finset.prod_eq_one fun e _ => eps_jonesWenzl _ _]
  simp [relLollipopFactor]

omit hT hK hflat in
/-- **The graph-like basis of a sphere with two or three points**, if its lattice is spanned by a
flat tangle without closed bands. -/
theorem IsFlatPresentation.exists_basis_of_flat {loop : Fin 0 → Fin nE}
    (hG : IsGraphLikeTree G loop) (h2 : 2 ≤ P.count) (h3 : P.count ≤ 3)
    (hlat : Nonempty (lollipopColourings G loop p point) →
      ∃ (T K : Set H.toBordismB.carrier) (hT : P.IsTangle H.toBordismB.outCollar T),
        Directed.IsRelFramingOf (𝓡∂ (2 + 1)) univ
          (fun j t => H.toBordismB.outCollar (halfLineMk 0, P.cable j t)) T K ∧
        κ '' T ⊆ univ ×ˢ {0} ∧
        (∀ x ∈ K, (connectedComponentIn K x ∩
          (𝓡∂ (2 + 1)).boundary H.toBordismB.carrier).Nonempty) ∧
        PointStateSpace.mk p A ⟨⟨E, inferInstance⟩, H, T, hT⟩ ≠ 0 ∧
        connectedLattice p A P = Submodule.span (integralRing p A)
          {PointStateSpace.mk p A ⟨⟨E, inferInstance⟩, H, T, hT⟩})
    (hbot : IsEmpty (lollipopColourings G loop p point) → connectedLattice p A P = ⊥) :
    ∃ b : Module.Basis (lollipopColourings G loop p point) (integralRing p A)
        (connectedLattice p A P),
      ∀ (σ : lollipopColourings G loop p point) (v : PointStateSpace p A P),
        IsFlatGraphVector G loop H κ σ v ↔ v = b σ := by
  rcases isEmpty_or_nonempty (lollipopColourings G loop p point) with hE | hE
  · have : Subsingleton (connectedLattice p A P) := by
      rw [hbot hE]
      infer_instance
    exact ⟨Module.Basis.empty _, fun σ => isEmptyElim σ⟩
  obtain ⟨e, he⟩ := hκ.exists_equiv_pointEnds
  have hcard : G.pointEnds.card = P.count := by
    rw [← Fintype.card_coe, ← Fintype.card_congr e, Fintype.card_fin]
  have hend : ∀ e, ∃ b, (e, b) ∈ G.pointEnds := fun e => by
    simp only [StripGraph.pointEnds, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases exists_hub hG (hcard ▸ h2) (hcard ▸ h3) with ⟨-, -, hv⟩ | ⟨v, hv, hb⟩
    · exact ⟨true, hv _⟩
    · by_cases h : G.ends e false = v
      exacts [⟨true, (hv _).2 ((hb _ _).2 h)⟩, ⟨false, (hv _).2 h⟩]
  have : Subsingleton (lollipopColourings G loop p point) := by
    refine ⟨fun σ τ => Subtype.ext (funext fun e => ?_)⟩
    obtain ⟨b, hb⟩ := hend e
    have hm : (e, b) ∈ G.halfEdges (G.ends e b) := Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩
    rw [σ.2.2.1 _ (Finset.mem_filter.1 hb).2 _ hm, τ.2.2.1 _ (Finset.mem_filter.1 hb).2 _ hm]
  obtain ⟨T, K, hT, hK, hflat, hc, hne, hspan⟩ := hlat hE
  have key : ∀ (σ : lollipopColourings G loop p point) (v : PointStateSpace p A P),
      IsFlatGraphVector G loop H κ σ v →
        v = PointStateSpace.mk p A ⟨⟨E, inferInstance⟩, H, T, hT⟩ := by
    intro σ v hv
    obtain ⟨C, Z, l, T', K', hT', hC, -, -, hK', hC', hflat', rfl⟩ :=
      hκ.isFlatVector_id hu hG hend σ.2 hv
    simp only [Finset.notMem_empty, iUnion_of_empty, union_empty] at hC'
    simp only [Finset.coe_empty, image_empty, insert_empty_eq] at hflat'
    exact hκ.mk_eq_mk_of_joinsApart hu hρ hr h0 hφ hT' hK'.directed hflat' h3
      (hκ.joinsApart_of_id hG h2 h3 (fun _ hh => halfStickColouring_eq_point hG σ.2 hh) hC
        (fun _ => rfl) hC') hT hK hflat
      (hκ.joinsApart_of_mk_ne_zero hu hρ hr h0 hφ hT hK hflat h2 hc hne)
  have := uniqueOfSubsingleton hE.some
  have hli : LinearIndependent (integralRing p A) fun _ : lollipopColourings G loop p point =>
      PointStateSpace.mk p A ⟨⟨E, inferInstance⟩, H, T, hT⟩ :=
    (linearIndependent_unique_iff.2 hne : LinearIndependent ℂ _).restrict_scalars fun r s h =>
      Subtype.ext (by simpa [Subring.smul_def] using h)
  refine ⟨(Module.Basis.span hli).map (LinearEquiv.ofEq _ _ (by rw [range_const, hspan])),
    fun σ v => ?_⟩
  rw [Module.Basis.map_apply, LinearEquiv.coe_ofEq_apply, Module.Basis.span_apply]
  refine ⟨key σ v, ?_⟩
  rintro rfl
  obtain ⟨v, hv⟩ := exists_isFlatGraphVector hG hκ σ.2 (p := p) A
  rwa [← key σ v hv]

end FurtherTheorems.GraphLikeBasis
