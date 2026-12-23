/-
The Euler characteristics of the coloured parts of lasagna surfaces.
-/
import Canon.Lemmas.FloerLinks.CabledHomology.ColouringTheory
import Canon.Lemmas.Lasagna.Decomposition.Euler
import Canon.Lemmas.OpenClosedTFT.Euler.Gluing

/-!
# Euler characteristics of coloured parts

A colouring of a surface cuts it into clopen parts.  When one lasagna diagram is inserted into
another, the Euler characteristic of the part of each colour is the sum of those of its pieces in
the two diagrams, as both have collars along the circles of the common link.

## Main results

* `Lasagna.Diagram.exists_collar`: the surface of a diagram has collars along its links.
* `Lasagna.IsInsertion.eulerCharacteristic_clopen`: the additivity.
* `Lasagna.IsInsertion.exists_colouring`: colourings of the union.
-/

open scoped Manifold ContDiff Topology
open Metric Set Function AlgebraicTopology

noncomputable section

namespace Lasagna

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

variable {ι : Type} {L : ι → SphereLink} {T : SphereLink}

/-- **The surface of a diagram has collars along its links**, the outer one and the inner ones. -/
theorem Diagram.exists_collar [Finite ι] (D : Diagram L T) (o : Option ι) {F : Type}
    [TopologicalSpace F] (e : F ≃ₜ (o.elim T L : SphereLink).carrier) :
    ∃ c : EuclideanHalfSpace 1 × F → D.surface.carrier, Topology.IsOpenEmbedding c ∧
      ∀ y, (c (Manifold.halfLineMk 0, y) : E4) = (o.elim Ball.standard D.ball).sphereMap (e y) := by
  obtain ⟨S, _, _, _, _, _, oS, i, ν, hi, hinj, -, -, -, -, hcar, hbdy, -⟩ :=
    D.surface.exists_parametrization'
  let φ : ∀ o : Option ι, Ball (Manifold.Orientation.euclidean 4) := fun o =>
    o.elim Ball.standard D.ball
  let K : Option ι → SphereLink := fun o => o.elim T L
  have hcomp : ∀ o, CompactSpace (K o).carrier := fun o => by
    obtain ⟨n, ⟨e⟩⟩ := (K o).exists_homeomorph_carrier
    exact e.compactSpace
  have hc : ∀ o, Continuous (φ o).sphereMap := fun o =>
    FloerLinks.ColouringTheory.continuous_sphereMap _
  have hB : D.surface.boundary = ⋃ o, (φ o).sphereMap '' (K o).carrier := by
    rw [D.boundary_eq', iUnion_option]
    rfl
  have hdis : Pairwise fun o o' => Disjoint ((φ o).sphereMap '' (K o).carrier)
      ((φ o').sphereMap '' (K o').carrier) := by
    have hnone : ∀ i, Disjoint (Ball.standard.sphereMap '' T.carrier)
        ((D.ball i).sphereMap '' (L i).carrier) := fun i => by
      refine disjoint_left.2 ?_
      rintro _ ⟨p, -, rfl⟩ ⟨q, -, hq⟩
      have h := D.image_subset' i ⟨q, sphere_subset_closedBall q.2, rfl⟩
      rw [show (D.ball i).toFun q = (p : E4) from hq, mem_ball, mem_sphere.1 p.2] at h
      exact lt_irrefl _ h
    have himg : ∀ i, (D.ball i).sphereMap '' (L i).carrier ⊆ (D.ball i).image := by
      rintro i _ ⟨p, -, rfl⟩
      exact ⟨p, sphere_subset_closedBall p.2, rfl⟩
    rintro (_ | i) (_ | j) h
    · exact absurd rfl h
    · exact hnone j
    · exact (hnone i).symm
    · exact (D.disjoint' fun h' => h (congrArg some h')).mono (himg i) (himg j)
  have : CompactSpace F := by
    have := hcomp o
    exact e.symm.compactSpace
  obtain ⟨U, -, hU, -, hUi, -⟩ := (φ o).exists_open'
  obtain ⟨c, hc', hcy⟩ := Manifold.exists_collar_of_isClosed_image oS hi.continuous hinj
    (a := fun y : F => (φ o).sphereMap (e y))
    ((hc o).comp (continuous_subtype_val.comp e.continuous))
    (fun y z h => e.injective (Subtype.ext (Subtype.ext (hUi (hU (sphere_subset_closedBall
      (e y).1.2)) (hU (sphere_subset_closedBall (e z).1.2)) h))))
    (by
      rw [← hbdy, hB]
      rintro _ ⟨y, rfl⟩
      exact mem_iUnion.2 ⟨o, _, (e y).2, rfl⟩)
    (by
      have hr : range (fun y : F => (φ o).sphereMap (e y)) = (φ o).sphereMap '' (K o).carrier := by
        ext p
        constructor
        · rintro ⟨y, rfl⟩
          exact ⟨_, (e y).2, rfl⟩
        · rintro ⟨q, hq, rfl⟩
          exact ⟨e.symm ⟨q, hq⟩, by simp⟩
      rw [← hbdy, hB, hr, show (⋃ o, (φ o).sphereMap '' (K o).carrier) \
          (φ o).sphereMap '' (K o).carrier = ⋃ o' : {o' // o' ≠ o},
            (φ o').sphereMap '' (K o').carrier from ?_]
      · exact isClosed_iUnion_of_finite fun o' =>
          ((isCompact_iff_compactSpace.2 (hcomp o')).image (hc o')).isClosed
      · ext p
        simp only [mem_sdiff, mem_iUnion, Subtype.exists, exists_prop]
        exact ⟨fun ⟨⟨o', h'⟩, h⟩ => ⟨o', fun e' => h (e' ▸ h'), h'⟩,
          fun ⟨o', hne, h'⟩ => ⟨⟨o', h'⟩, disjoint_left.1 (hdis hne) h'⟩⟩)
  let E : S ≃ₜ D.surface.carrier :=
    ((hi.continuous.isClosedEmbedding hinj).isEmbedding.toHomeomorph).trans
      (Homeomorph.setCongr hcar.symm)
  exact ⟨E ∘ c, E.isOpenEmbedding.comp hc', fun y => hcy y⟩

/-- Clopen sets of finitely many circles have Euler characteristic `0`. -/
theorem eulerCharacteristic_clopen_circles {n : ℕ} {S : Set (Circle × Fin n)} (hS : IsClopen S) :
    eulerCharacteristic S = 0 := by
  have hmem : ∀ z i, (z, i) ∈ S ↔ ((1 : Circle), i) ∈ S := fun z i => by
    have h : IsPreconnected (range fun w : Circle => (w, i)) :=
      isPreconnected_range (by fun_prop)
    exact ⟨fun hz => h.subset_isClopen hS ⟨_, ⟨z, rfl⟩, hz⟩ ⟨1, rfl⟩,
      fun hz => h.subset_isClopen hS ⟨_, ⟨1, rfl⟩, hz⟩ ⟨z, rfl⟩⟩
  let J := {i : Fin n // ((1 : Circle), i) ∈ S}
  let e : S ≃ₜ Circle × J :=
    { toFun := fun x => (x.1.1, ⟨x.1.2, (hmem _ _).1 x.2⟩)
      invFun := fun y => ⟨(y.1, y.2.1), (hmem _ _).2 y.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_fst.comp continuous_subtype_val).prodMk
        ((continuous_snd.comp continuous_subtype_val).subtype_mk _)
      continuous_invFun := (continuous_fst.prodMk
        (continuous_subtype_val.comp continuous_snd)).subtype_mk _ }
  obtain ⟨m, ⟨g⟩⟩ := Finite.exists_equiv_fin J
  have hfin := (((isHomologyFinite_of_contractibleSpace (X := PUnit.{1})).fin_prod m).1
    ).of_homeomorph ((Homeomorph.prodPUnit (Fin m)).trans g.symm.toHomeomorphOfDiscrete)
  exact (eulerCharacteristic_eq_of_homeomorph e).trans
    (Manifold.eulerCharacteristic_circle_prod_eq_zero hfin).2

/-- **Clopen parts of a radial surface** have Euler characteristic `0`. -/
theorem Diagram.IsRadial.eulerCharacteristic_clopen {K : SphereLink}
    {D : Diagram (fun _ : Unit => K) K} (hD : D.IsRadial) {Z : Set D.surface.carrier}
    (hZ : IsClopen Z) : eulerCharacteristic Z = 0 := by
  obtain ⟨r, hr0, hr1, -, hc, -⟩ := hD
  obtain ⟨n, ⟨e⟩⟩ := K.exists_homeomorph_carrier
  let J := Icc r 1
  have : ContractibleSpace J := (convex_Icc r 1).contractibleSpace (nonempty_Icc.2 hr1.le)
  have : CompactSpace J := isCompact_iff_compactSpace.1 isCompact_Icc
  let g : (Circle × Fin n) × J → D.surface.carrier := fun q =>
    ⟨(q.2 : ℝ) • (e q.1).1.1, hc.symm.subset ⟨_, (e q.1).2, _, q.2.2, rfl⟩⟩
  have hg : Continuous g := ((continuous_subtype_val.comp continuous_snd).smul
    (continuous_subtype_val.comp (continuous_subtype_val.comp
      (e.continuous.comp continuous_fst)))).subtype_mk _
  have hn : ∀ q, ‖(g q : E4)‖ = q.2 := fun q => by
    simp [g, norm_smul, abs_of_pos (hr0.trans_le q.2.2.1)]
  have hgi : Injective g := fun a b h => by
    have h2 : a.2 = b.2 := Subtype.ext (by rw [← hn a, h, hn b])
    refine Prod.ext (e.injective (Subtype.ext (Subtype.ext ?_))) h2
    refine smul_right_injective E4 (hr0.trans_le b.2.2.1).ne' ?_
    have h' : (a.2 : ℝ) • (e a.1).1.1 = (b.2 : ℝ) • (e b.1).1.1 := congrArg Subtype.val h
    rwa [h2] at h'
  have hgs : Surjective g := fun x => by
    obtain ⟨p, hp, t, ht, hx⟩ := hc.subset x.2
    exact ⟨(e.symm ⟨p, hp⟩, ⟨t, ht⟩), Subtype.ext (by simp [g, hx])⟩
  let G : (Circle × Fin n) × J ≃ₜ D.surface.carrier :=
    (hg.isClosedEmbedding hgi).isEmbedding.toHomeomorph.trans
      ((Homeomorph.setCongr hgs.range_eq).trans (Homeomorph.Set.univ _))
  let t₁ : J := ⟨1, hr1.le, le_rfl⟩
  let S : Set (Circle × Fin n) := {q | g (q, t₁) ∈ Z}
  have hmem : ∀ q t, g (q, t) ∈ Z ↔ q ∈ S := fun q t => by
    have h : IsPreconnected (range fun t : J => g (q, t)) :=
      isPreconnected_range (hg.comp (Continuous.prodMk_right q))
    exact ⟨fun hz => h.subset_isClopen hZ ⟨_, ⟨t, rfl⟩, hz⟩ ⟨t₁, rfl⟩,
      fun hz => h.subset_isClopen hZ ⟨_, ⟨t₁, rfl⟩, hz⟩ ⟨t, rfl⟩⟩
  let E : S × J ≃ₜ Z := ((Homeomorph.refl S).prodCongr (Homeomorph.Set.univ J).symm).trans
    ((Homeomorph.Set.prod S univ).symm.trans
      (G.subtype fun q => (and_iff_left (mem_univ q.2)).trans (hmem q.1 q.2).symm))
  rw [← eulerCharacteristic_eq_of_homeomorph E, eulerCharacteristic_eq_of_homotopyEquiv
    (((ContinuousMap.HomotopyEquiv.refl S).prodCongr (ContractibleSpace.hequiv_unit J).some).trans
      (Homeomorph.prodPUnit S).toHomotopyEquiv)]
  exact eulerCharacteristic_clopen_circles (hZ.preimage (hg.comp (Continuous.prodMk_left t₁)))

section Insertion

variable {ι₁ ι₂ : Type} [Finite ι₁] [Finite ι₂] {L₁ : ι₁ → SphereLink} {L₂ : ι₂ → SphereLink}
  {K : SphereLink} {D₁ : Diagram L₁ K} {D₂ : Diagram (fun i : Option ι₂ => i.elim K L₂) T}
  {D : Diagram (Sum.elim L₁ L₂) T}

/-- The surface of the inserted diagram in the union. -/
def IsInsertion.inner (h : IsInsertion D₁ D₂.ball D₂.surface D.ball D.surface) :
    C(D₁.surface.carrier, D.surface.carrier) where
  toFun x := ⟨(D₂.ball none).toFun x, h.2.2.1.symm.subset (Or.inr ⟨x, x.2, rfl⟩)⟩
  continuous_toFun := by
    obtain ⟨U, -, hU, hc, -⟩ := (D₂.ball none).exists_open'
    exact ((hc.continuousOn.mono hU).comp_continuous continuous_subtype_val
      fun x => D₁.carrier_subset' x.2).subtype_mk _

/-- The surface of the outer diagram in the union. -/
def IsInsertion.outer (h : IsInsertion D₁ D₂.ball D₂.surface D.ball D.surface) :
    C(D₂.surface.carrier, D.surface.carrier) where
  toFun x := ⟨x, h.2.2.1.symm.subset (Or.inl x.2)⟩
  continuous_toFun := continuous_subtype_val.subtype_mk _

/-- **Additivity on parts.**  The Euler characteristic of a clopen part of the surface of an
insertion is the sum of those of its pieces in the two diagrams. -/
theorem IsInsertion.eulerCharacteristic_clopen
    (h : IsInsertion D₁ D₂.ball D₂.surface D.ball D.surface) {Z : Set D.surface.carrier}
    (hZ : IsClopen Z) :
    eulerCharacteristic Z =
      eulerCharacteristic (h.outer ⁻¹' Z) + eulerCharacteristic (h.inner ⁻¹' Z) := by
  obtain ⟨n, ⟨e⟩⟩ := K.exists_homeomorph_carrier
  obtain ⟨c₁, hc₁, h₁⟩ := D₁.exists_collar none e
  obtain ⟨c₂, hc₂, h₂⟩ := D₂.exists_collar (some none) e
  replace h₁ : ∀ y, (c₁ (Manifold.halfLineMk 0, y) : E4) = (e y).1 := h₁
  replace h₂ : ∀ y, (c₂ (Manifold.halfLineMk 0, y) : E4) = (D₂.ball none).sphereMap (e y) := h₂
  obtain ⟨U, -, hU, -, hUi, -⟩ := (D₂.ball none).exists_open'
  have hmem : ∀ x : D₁.surface.carrier, (x : E4) ∈ U := fun x => hU (D₁.carrier_subset' x.2)
  obtain ⟨S₁, _, _, _, _, _, -, i₁, -, hi₁, hinj₁, -, -, -, -, hcar₁, -⟩ :=
    D₁.surface.exists_parametrization'
  obtain ⟨S₂, _, _, _, _, _, -, i₂, -, hi₂, hinj₂, -, -, -, -, hcar₂, -⟩ :=
    D₂.surface.exists_parametrization'
  let e₁ : S₁ ≃ₜ D₁.surface.carrier :=
    (hi₁.continuous.isClosedEmbedding hinj₁).isEmbedding.toHomeomorph.trans
      (Homeomorph.setCongr hcar₁.symm)
  let e₂ : S₂ ≃ₜ D₂.surface.carrier :=
    (hi₂.continuous.isClosedEmbedding hinj₂).isEmbedding.toHomeomorph.trans
      (Homeomorph.setCongr hcar₂.symm)
  let _ : ChartedSpace (EuclideanHalfSpace 2) D₁.surface.carrier := e₁.chartedSpace
  let _ : ChartedSpace (EuclideanHalfSpace 2) D₂.surface.carrier := e₂.chartedSpace
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 0)) (Fin n) := ChartedSpace.ofDiscreteTopology
  have := e₁.compactSpace
  have := e₂.compactSpace
  have key := eulerCharacteristic_clopen_add_of_collars (𝓡∂ 2) (𝓡∂ 2) ((𝓡 1).prod (𝓡 0)) hc₂ hc₁
    h.outer.continuous h.inner.continuous
    (fun x y he => Subtype.ext (congrArg (fun z : D.surface.carrier => (z : E4)) he))
    (fun x y he => Subtype.ext (hUi (hmem x) (hmem y) (congrArg Subtype.val he)))
    (eq_univ_of_forall fun z => by
      rcases h.2.2.1.subset z.2 with hz | ⟨x, hx, hxz⟩
      · exact Or.inl ⟨⟨z, hz⟩, rfl⟩
      · exact Or.inr ⟨⟨x, hx⟩, Subtype.ext hxz⟩)
    (fun x y => ⟨fun hxy => ?_, ?_⟩) hZ
  · have h0 : eulerCharacteristic {y | h.outer (c₂ (Manifold.halfLineMk 0, y)) ∈ Z} = 0 :=
      eulerCharacteristic_clopen_circles (hZ.preimage (h.outer.continuous.comp
        (hc₂.continuous.comp (Continuous.prodMk_right _))))
    rwa [h0, add_zero] at key
  · have hxy' : (x : E4) = (D₂.ball none).toFun y := congrArg Subtype.val hxy
    obtain ⟨p, hp, hpx⟩ := (D₂.inter_image' none).subset
      ⟨x.2, y, D₁.carrier_subset' y.2, hxy'.symm⟩
    refine ⟨e.symm ⟨p, hp⟩, Subtype.ext ?_, Subtype.ext ?_⟩
    · rw [h₂, e.apply_symm_apply]
      exact hpx.symm
    · rw [h₁, e.apply_symm_apply]
      exact hUi (hmem y) (hU (sphere_subset_closedBall p.2)) (hxy'.symm.trans hpx.symm)
  · rintro ⟨q, rfl, rfl⟩
    refine Subtype.ext ((h₂ q).trans ?_)
    exact congrArg (D₂.ball none).toFun (h₁ q).symm

/-- **Colourings of an insertion**: colourings of the two diagrams with the same colours on the
common link come from one of the union. -/
theorem IsInsertion.exists_colouring {C : Type}
    (h : IsInsertion D₁ D₂.ball D₂.surface D.ball D.surface)
    (f₁ : LocallyConstant D₁.surface.carrier C) (f₂ : LocallyConstant D₂.surface.carrier C)
    (he : FloerLinks.ColouringTheory.out D₁ f₁ =
      FloerLinks.ColouringTheory.inp D₂ none f₂) :
    ∃ f : LocallyConstant D.surface.carrier C, f.comap h.inner = f₁ ∧ f.comap h.outer = f₂ := by
  classical
  obtain ⟨U, -, hU, -, hUi, -⟩ := (D₂.ball none).exists_open'
  have hmem : ∀ x : D₁.surface.carrier, (x : E4) ∈ U := fun x => hU (D₁.carrier_subset' x.2)
  have := (FloerLinks.ColouringTheory.compactSpace_carrier D₁.surface).1
  have := (FloerLinks.ColouringTheory.compactSpace_carrier D₂.surface).1
  have h₁ : Topology.IsClosedEmbedding h.inner := h.inner.continuous.isClosedEmbedding
    fun x y e => Subtype.ext (hUi (hmem x) (hmem y) (congrArg Subtype.val e))
  have h₂ : Topology.IsClosedEmbedding h.outer := h.outer.continuous.isClosedEmbedding
    fun x y e => Subtype.ext (congrArg (fun z : D.surface.carrier => (z : E4)) e)
  have hcov : ∀ z, (∃ x, h.inner x = z) ∨ ∃ y, h.outer y = z := fun z => by
    rcases h.2.2.1.subset z.2 with hz | ⟨x, hx, hxz⟩
    · exact Or.inr ⟨⟨z, hz⟩, rfl⟩
    · exact Or.inl ⟨⟨x, hx⟩, Subtype.ext hxz⟩
  have hmeet : ∀ x y, h.inner x = h.outer y → f₁ x = f₂ y := fun x y e => by
    have e' : (D₂.ball none).toFun x = y := congrArg Subtype.val e
    obtain ⟨p, hp, hpy⟩ := (D₂.inter_image' none).subset ⟨y.2, x, D₁.carrier_subset' x.2, e'⟩
    have hx : (x : E4) = p :=
      hUi (hmem x) (hU (sphere_subset_closedBall p.2)) (e'.trans hpy.symm)
    refine (congrArg f₁ (Subtype.ext hx)).trans
      ((congrArg (fun k : LocallyConstant K.carrier C => k ⟨p, hp⟩) he).trans ?_)
    exact congrArg f₂ (Subtype.ext hpy)
  let g : D.surface.carrier → C := fun z =>
    if hz : ∃ x, h.inner x = z then f₁ hz.choose else f₂ ((hcov z).resolve_left hz).choose
  have g₁ : ∀ x, g (h.inner x) = f₁ x := fun x => by
    have hz : ∃ x', h.inner x' = h.inner x := ⟨x, rfl⟩
    exact (dif_pos hz).trans (congrArg f₁ (h₁.injective hz.choose_spec))
  have g₂ : ∀ y, g (h.outer y) = f₂ y := fun y => by
    by_cases hz : ∃ x, h.inner x = h.outer y
    · exact (dif_pos hz).trans (hmeet _ _ hz.choose_spec)
    · exact (dif_neg hz).trans (congrArg f₂ (h₂.injective
        ((hcov (h.outer y)).resolve_left hz).choose_spec))
  have hg : IsLocallyConstant g := by
    intro s
    have e : g ⁻¹' s = (h.inner '' (f₁ ⁻¹' sᶜ) ∪ h.outer '' (f₂ ⁻¹' sᶜ))ᶜ := by
      ext z
      simp only [mem_preimage, mem_compl_iff, mem_union, mem_image, not_or, not_exists, not_and]
      constructor
      · exact fun hz => ⟨fun x hx e => hx (g₁ x ▸ e ▸ hz), fun y hy e => hy (g₂ y ▸ e ▸ hz)⟩
      · rintro ⟨a, b⟩
        by_contra hz
        rcases hcov z with ⟨x, rfl⟩ | ⟨y, rfl⟩
        · exact a x (g₁ x ▸ hz) rfl
        · exact b y (g₂ y ▸ hz) rfl
    rw [e]
    exact ((h₁.isClosedMap _ (f₁.isLocallyConstant s).isClosed_compl).union
      (h₂.isClosedMap _ (f₂.isLocallyConstant s).isClosed_compl)).isOpen_compl
  exact ⟨⟨g, hg⟩, LocallyConstant.ext g₁, LocallyConstant.ext g₂⟩

end Insertion

end Lasagna

end
