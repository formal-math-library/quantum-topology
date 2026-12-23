import Canon.Bridge.Proofs.CGP.State.Translation
import Canon.Bridge.Proofs.CGP.State.ClassPullback
import Canon.Lemmas.AlgebraicTopology.PullbackOn
import Canon.Lemmas.CGP.MappingCylinderRays
import Canon.Lemmas.Links.CGP.MappingCylinderExists

/-!
# The two mapping cylinders of a diffeomorphism of decorated surfaces

Two relations say that a decorated cobordism is the mapping cylinder of a diffeomorphism `f`. One
reads the cylinder over the incoming surface and asks that `f` carry the decorations, the other
reads the cylinder over the outgoing surface and leaves the decorations to the ribbons. They single
out the same diffeomorphism class, and the same `f` have a mapping cylinder. The comparison is for
translated surfaces; up to the order of its marked points every decorated surface is one, by
`SharedLemmasB.DecoratedSurface.toOther_ofOther`.

## Main results

* `Published.Links.MappingCylinder.isMappingCylinder_iff`: the comparison.
* `Published.Links.MappingCylinder.carriesDecorations`,
  `Published.Links.MappingCylinder.exists_isMappingCylinder`: which diffeomorphisms have one.
-/

noncomputable section

open AlgebraicTopology BordismB Set
open scoped Manifold ContDiff

namespace Published.Links.MappingCylinder

variable {r : ℕ} [r.AtLeastTwo]

private abbrev E2 : Type := EuclideanSpace ℝ (Fin 2)

/-- In a cobordism without coupons whose graph lies over the marked points of the outgoing
surface, for a projection onto it which restricts to `f` on the incoming one, each marked point of
the incoming surface is joined by an arc to one of the outgoing surface with its sign and colour. -/
theorem exists_point_of_projection {S T : Canon.DecoratedSurface r}
    (W : Canon.DecoratedCobordism S T) (hc : W.graph.numCoupons = 0)
    {f : S.surface.carrier → T.surface.carrier} (hf : Function.Injective f)
    {π : W.Carrier → T.surface.carrier} (hπ : Continuous π)
    (hin : ∀ x, π (W.bordism.inFace x) = f x) (hout : ∀ y, π (W.bordism.outFace y) = y)
    (himg : ∀ x ∈ W.graph.image, π x ∈ T.points) (p : Fin S.numPoints) :
    ∃ q, (T.point q).proj = f (S.point p).proj ∧ T.sign q = S.sign p ∧
      T.colour q = S.colour p := by
  obtain ⟨⟨i, b⟩, hib⟩ := W.graph.endpoint.surjective (Sum.inr (W.endEquiv.symm (Sum.inl p)))
  have hb : ∀ c : Fin 2, ((c : ℕ) : ℝ) ∈ Icc (0 : ℝ) 1 := fun c => by fin_cases c <;> simp
  -- the arc stays over one marked point
  have hcont : ContinuousOn (fun t => π (W.graph.edge i t).proj) (Icc 0 1) := fun t ht =>
    hπ.continuousAt.comp_continuousWithinAt
      (W.graph.mdifferentiableWithinAt_curve (Sum.inr i) ht).continuousWithinAt
  have hconst : ∀ c c' : Fin 2, π (W.graph.edge i ((c : ℕ) : ℝ)).proj =
      π (W.graph.edge i ((c' : ℕ) : ℝ)).proj := fun c c' =>
    isPreconnected_Icc.constant_of_mapsTo (T := T.points) (finite_range _).isDiscrete hcont
      (fun t ht => himg _ (Or.inl (mem_iUnion.2 ⟨Sum.inr i, t, ht, rfl⟩))) (hb c) (hb c')
  have h := W.isMarkedEnd i b _ hib
  rw [Equiv.apply_symm_apply] at h
  obtain ⟨⟨hcol, hproj, -⟩, hsign⟩ := h
  -- its other end
  rcases he : W.graph.endpoint (i, 1 - b) with ⟨c, -⟩ | e
  · exact (Fin.cast hc c).elim0
  have h' := W.isMarkedEnd i (1 - b) e he
  rcases hq : W.endEquiv e with p' | q
  · rw [hq] at h'
    obtain ⟨⟨-, hproj', -⟩, -⟩ := h'
    have h1 := hconst b (1 - b)
    rw [hproj, hproj', hin, hin] at h1
    obtain rfl : p = p' := S.injective_point (hf h1)
    have h2 := W.graph.endpoint.injective (he.trans
      ((congrArg Sum.inr (W.endEquiv.eq_symm_apply.2 hq)).trans hib.symm))
    have h3 : ∀ c : Fin 2, 1 - c ≠ c := by decide
    exact absurd (congrArg Prod.snd h2) (h3 b)
  · rw [hq] at h'
    obtain ⟨⟨hcol', hproj', -⟩, hsign'⟩ := h'
    have h1 := hconst b (1 - b)
    rw [hproj, hproj', hin, hout] at h1
    refine ⟨q, h1.symm, hsign'.symm.trans (Eq.trans ?_ hsign), hcol'.symm.trans hcol⟩
    fin_cases b <;> rfl

/-- A cobordism with a product structure that carries its graph onto the vertical one, of weight
zero and with the class of the incoming surface pulled back along the projection, is diffeomorphic
to a mapping cylinder. -/
theorem exists_isMappingCylinder_of_product {S T : Canon.DecoratedSurface r}
    (W : Canon.DecoratedCobordism S T) (hw : W.weight = 0)
    {f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier}
    (hf : Canon.IsOrientationPreserving S.surface.orientation T.surface.orientation f)
    (hd : Canon.DecoratedCobordism.CarriesDecorations f)
    {Ψ : W.Carrier ≃ₘ^∞⟮Canon.collarModel 2, Canon.collarModel 2⟯ S.Tube}
    (ho : Canon.IsOrientationPreserving W.bordism.orientation S.surface.cylinderOrientation Ψ)
    (hin : ∀ x, Ψ (W.bordism.inFace x) = (x, 0))
    (hout : ∀ y, Ψ (W.bordism.outFace y) = (f.symm y, 1))
    (hG : Canon.EmbeddedRibbonGraph.IsCarriedBy Ψ W.graph S.verticalGraph)
    {π : C(W.Complement, S.Punctured)} {hπ : MapsTo π (Subtype.val ⁻¹' W.basePoints) S.baseSet}
    (hπv : ∀ p, (π p : S.surface.carrier) = (Ψ p.1).1)
    (hω : W.omega = Canon.RelativeCohomologyOne.map π hπ S.omega) :
    ∃ N : Canon.DecoratedCobordism S T, W.IsDiffeomorphic N ∧ N.IsMappingCylinder f hf := by
  let B := Canon.Bordism.cylinder f hf
  let φ : W.Carrier ≃ₘ^∞⟮Canon.collarModel 2, Canon.collarModel 2⟯ B.carrier := Ψ
  have hin₀ : ∀ x, B.inFace x = (x, 0) := fun x => Canon.Manifold.cylinderCollarBot_zero x
  have hout₀ : ∀ y, B.outFace y = (f.symm y, 1) := fun y =>
    Canon.Manifold.cylinderCollarTop_zero (f.symm y)
  have hin' : ∀ x, φ (W.bordism.inFace x) = B.inFace x := fun x => (hin x).trans (hin₀ x).symm
  have hout' : ∀ y, φ (W.bordism.outFace y) = B.outFace y := fun y => (hout y).trans (hout₀ y).symm
  let q : C(↥S.verticalGraph.imageᶜ, S.Punctured) := S.tubeProjection
  have hq : MapsTo q (Subtype.val ⁻¹' (B.inFace '' range S.basePoint ∪
      B.outFace '' range T.basePoint)) S.baseSet := by
    rintro p (⟨x, hx, e⟩ | ⟨y, hy, e⟩) <;> show (p.1 : S.Tube).1 ∈ range S.basePoint
    · rw [← e]
      exact (congrArg Prod.fst (hin₀ x)).symm ▸ hx
    · rw [← e]
      obtain ⟨z, hz, rfl⟩ := hd.2.2.1.superset hy
      exact ((congrArg Prod.fst (hout₀ (f z))).trans (f.symm_apply_apply z)).symm ▸ hz
  refine ⟨W.transport (B := B) (G := S.verticalGraph) (φ := φ) ho hin' hout' hG,
    W.isDiffeomorphic_transport ho hin' hout' hG, hd, Diffeomorph.refl _ _ _,
    ⟨hw, rfl, rfl, Canon.isOrientationPreserving_id _, fun _ => rfl, fun _ => rfl, ?_, ?_⟩,
    q, hq, fun _ => rfl, ?_⟩
  · ext p
    exact ⟨fun ⟨q, hq, e⟩ => e ▸ S.mem_image_verticalGraph.1 hq,
      fun hp => ⟨p, S.mem_image_verticalGraph.2 hp, rfl⟩⟩
  · rintro (e | i) t - p hp
    · exact Fin.elim0 e
    obtain rfl : i = p := S.injective_point hp
    refine ⟨1, one_pos, ?_⟩
    rw [one_smul, Canon.differential, show ⇑(Diffeomorph.refl (Canon.collarModel 2)
      B.carrier ∞) = id from rfl, mfderiv_id]
    rfl
  · show Canon.RelativeCohomologyOne.map _ _ W.omega = _
    rw [hω, Canon.RelativeCohomologyOne.map_map]
    exact Canon.RelativeCohomologyOne.map_congr (g := q) (ContinuousMap.ext fun p => Subtype.ext
      ((hπv _).trans (congrArg Prod.fst (φ.apply_symm_apply p.1)))) _ _ _

variable {S S' : CGP.DecoratedSurface r}

/-- A diffeomorphism which carries the decorations pulls the class back to the class. -/
theorem isPullbackOn_of_carriesDecorations
    {f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S'.surface.carrier}
    (hd : Canon.DecoratedCobordism.CarriesDecorations (S := S.toOther) (T := S'.toOther) f) :
    relativeCohomology.IsPullbackOn ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 f
      S.cohomologyClass S'.cohomologyClass := by
  rw [relativeCohomology.isPullbackOn_iff_equivOther]
  have himg : ⇑f '' (CGP.MarkedPoint.pt '' S.marks) = CGP.MarkedPoint.pt '' S'.marks := by
    rw [← S.points_toOther, ← S'.points_toOther]
    exact hd.1
  let ι : C(↥(CGP.MarkedPoint.pt '' S.marks)ᶜ, ↥(CGP.MarkedPoint.pt '' S'.marks)ᶜ) :=
    ⟨fun x => ⟨f x.1, fun h => x.2 (f.injective.mem_set_image.1 (himg.superset h))⟩,
      (f.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hι : MapsTo ι (Subtype.val ⁻¹' range S.base) (Subtype.val ⁻¹' range S'.base) :=
    fun x hx => hd.2.2.1.subset (mem_image_of_mem _ hx)
  let k : C(↥(CGP.MarkedPoint.pt '' S.marks)ᶜ, S'.toOther.Punctured) :=
    ⟨fun x => ⟨f x.1, fun h => (ι x).2 (S'.range_mark_pt.subset h)⟩,
      (f.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hk : MapsTo k (Subtype.val ⁻¹' range S.base) S'.toOther.baseSet :=
    fun x hx => hι hx
  let g : C(S'.toOther.Punctured, S.toOther.Punctured) :=
    ⟨fun y => ⟨f.symm y.1, fun h => y.2 (hd.1.subset ⟨_, h, f.apply_symm_apply y.1⟩)⟩,
      (f.symm.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hg : MapsTo g S'.toOther.baseSet S.toOther.baseSet := by
    intro y hy
    obtain ⟨x, hx, e⟩ := hd.2.2.1.superset hy
    show f.symm y.1 ∈ range S.toOther.basePoint
    rw [← e, Diffeomorph.symm_apply_apply]
    exact hx
  refine ⟨ι, hι, fun _ => rfl, ?_⟩
  have e := congrArg (Canon.RelativeCohomologyOne.map k hk) (hd.2.2.2 g hg fun _ => rfl)
  rw [map_neg, map_neg, map_neg] at e
  replace e := (AddEquiv.neg (Canon.RelativeCohomologyOne ↥(CGP.MarkedPoint.pt '' S.marks)ᶜ
    (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) (Subtype.val ⁻¹' range S.base))).injective e
  rw [Canon.RelativeCohomologyOne.map_map,
    Canon.RelativeCohomologyOne.map_map, Canon.RelativeCohomologyOne.map_map] at e
  refine (Canon.RelativeCohomologyOne.map_congr (ContinuousMap.ext fun x => Subtype.ext rfl) _ _
    _).trans (e.symm.trans ?_)
  refine (Canon.RelativeCohomologyOne.map_congr (g := ContinuousMap.id _)
    (ContinuousMap.ext fun x => Subtype.ext (f.symm_apply_apply x.1)) _
    (mapsTo_id _) _).trans (Canon.RelativeCohomologyOne.map_id _)

variable [NeZero r]

/-- A diffeomorphism with a mapping cylinder carries the decorations. -/
theorem carriesDecorations {X : CGP.DecoratedCobordism S S'}
    {f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S'.surface.carrier} (h : X.IsMappingCylinder f) :
    Canon.DecoratedCobordism.CarriesDecorations (S := S.toOther) (T := S'.toOther) f := by
  have hpb := h.isPullbackOn
  have himg := h.image_pt_marks
  have hpts : ⇑f '' S.toOther.points = S'.toOther.points := by
    rw [S.points_toOther, S'.points_toOther]
    exact himg
  have hbase : ⇑f '' range S.base = range S'.base := by
    have hsub : ∀ i, f (S.base i) ∈ range S'.base := fun i => by
      obtain ⟨ι, hι, hιv, -⟩ := hpb
      have h1 : (ι ⟨S.base i, S.base_notMem i⟩ : S'.surface.carrier) ∈ range S'.base :=
        hι (mem_range_self i)
      rwa [hιv] at h1
    refine Subset.antisymm (by rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩; exact hsub i) ?_
    rintro _ ⟨j, rfl⟩
    obtain ⟨i, hi, -⟩ := S.existsUnique_base (f.symm (S'.base j))
    obtain ⟨k, hk⟩ := hsub i
    have h1 : S'.base k ∈ connectedComponent (S'.base j) := by
      rw [hk]
      have h2 := f.continuous.mapsTo_connectedComponent (f.symm (S'.base j)) hi
      rwa [f.apply_symm_apply] at h2
    obtain ⟨l, -, hl⟩ := S'.existsUnique_base (S'.base j)
    refine ⟨S.base i, ⟨i, rfl⟩, hk.symm.trans (congrArg S'.base ?_)⟩
    exact (hl k h1).trans (hl j mem_connectedComponent).symm
  refine ⟨hpts, fun p => ?_, hbase, fun k hk hkv => ?_⟩
  · obtain ⟨ψ, hψ, hfig, -⟩ := id h
    have hfig₂ : X.graph.figure.2 = ∅ := by rw [hfig]; rfl
    obtain ⟨q, hq, hs, hcol⟩ := exists_point_of_projection X.toOther
      (X.isPlainReading_toOther.coupons hfig₂) f.injective
      (π := fun x => f (CGP.cylinderToOther f ψ x).1)
      (f.continuous.comp (continuous_fst.comp (CGP.cylinderToOther f ψ).continuous))
      (fun x => congrArg (fun z => f z.1) (CGP.cylinderToOther_inFace hψ x))
      (fun y => (congrArg (fun z => f z.1) (CGP.cylinderToOther_outFace hψ y)).trans
        (f.apply_symm_apply y))
      (fun x hx => by
        obtain ⟨z, hz, rfl⟩ := X.isPlainReading_toOther.image.subset hx
        refine S'.points_toOther.superset ?_
        rw [CGP.cylinderToOther_apply]
        exact (f.apply_symm_apply (ψ z).2).symm ▸
          (CGP.DecoratedCobordism.mem_support_iff_of_isCylinderMap hψ hfig himg z).1 hz) p
    refine ⟨q, hq, hs, hcol, ?_⟩
    obtain ⟨α, hα, hv⟩ := h.exists_mfderiv_vec_eq_smul (S.mark_mem p) (S'.mark_mem q) hq.symm
    refine ⟨α⁻¹, inv_pos.2 hα, ?_⟩
    let L : E2 →L[ℝ] E2 := mfderiv (𝓡 2) (𝓡 2) f (S.mark p).pt
    have key : ∀ (s : Bool) (v v' : E2), L v = α • v' →
        (if s then v' else -v') = α⁻¹ • L (if s then v else -v) := by
      intro s v v' h
      have h' : v' = α⁻¹ • L v := by rw [h, inv_smul_smul₀ hα.ne']
      cases s
      · simp [← h']
      · simpa using h'
    have hs' : (S'.mark q).positive = (S.mark p).positive := Bool.not_inj hs
    refine Eq.trans ?_ (key (S.mark p).positive _ _ hv)
    rw [← hs']
    rfl
  · refine relativeCohomology.map_neg_equivOther_of_isPullbackOn ?_ S'.markCompl
      S'.mapsTo_markCompl S.markCompl S.mapsTo_markCompl k hk fun y => hkv y
    exact hpb.symm f.symm.continuous f.apply_symm_apply
      (fun y hy hy' => hy (himg.subset ⟨_, hy', f.apply_symm_apply y⟩)) fun y hy => by
        obtain ⟨x, hx, hxy⟩ := hbase.superset hy
        show f.symm y.1 ∈ range S.base
        rwa [← hxy, f.symm_apply_apply]

omit [r.AtLeastTwo] [NeZero r] in
/-- The degree of a marked point is that of its image, once the classes correspond. -/
theorem degree_eq {f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S'.surface.carrier}
    (hf : S.surface.orientation.Preserves S'.surface.orientation f)
    (hclass : relativeCohomology.IsPullbackOn ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 f
      S.cohomologyClass S'.cohomologyClass)
    (himg : ⇑f '' (CGP.MarkedPoint.pt '' S.marks) = CGP.MarkedPoint.pt '' S'.marks)
    {p : CGP.MarkedPoint r S.surface} (hp : p ∈ S.marks) {q : CGP.MarkedPoint r S'.surface}
    (hq : q ∈ S'.marks) (hpq : q.pt = f p.pt) (hs : q.positive = p.positive) :
    q.degree = p.degree := by
  obtain ⟨y, γ, ⟨e, he, hes, heo, he0, heP, heγ⟩, hγ⟩ := S.exists_loop p hp
  obtain ⟨y', γ', hγ', hval⟩ := S'.exists_loop q hq
  obtain ⟨ι, hι, hιv, hc⟩ := hclass
  have h1 : relativeCohomology.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) _
      (γ.map ι.continuous) S'.cohomologyClass = _ :=
    (relativeCohomology.evalLoop_map ι hι γ S'.cohomologyClass).symm.trans
      ((congrArg _ hc).trans hγ)
  have h2 := CGP.evalLoop_eq_of_positive_loops (γ := γ.map ι.continuous) (γ' := γ')
    ⟨f ∘ e, f.toHomeomorph.isOpenEmbedding.comp he, f.contMDiff.comp hes,
      Manifold.Orientation.Preserves.comp hf heo (f.mdifferentiable (by simp))
        (hes.mdifferentiable (by simp)), (congrArg f he0).trans hpq.symm, by
        rw [image_comp, ← himg, ← image_inter (show Function.Injective ⇑f from f.injective), heP,
          image_singleton, hpq],
      fun t => (hιv (γ t)).trans (congrArg f (heγ t))⟩ hγ' _ S'.cohomologyClass
  rw [h1, hval, hs] at h2
  split_ifs at h2
  · exact (neg_injective h2).symm
  · exact h2.symm

/-- An orientation-preserving diffeomorphism which carries the decorations has a mapping
cylinder. -/
theorem exists_isMappingCylinder {f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S'.surface.carrier}
    (hf : Canon.IsOrientationPreserving S.toOther.surface.orientation
      S'.toOther.surface.orientation f)
    (hd : Canon.DecoratedCobordism.CarriesDecorations (S := S.toOther) (T := S'.toOther) f) :
    ∃ X : CGP.DecoratedCobordism S S', X.IsMappingCylinder f := by
  have hf' : S.surface.orientation.Preserves S'.surface.orientation f :=
    (Manifold.Orientation.preserves_toOther_iff _ _ _).1 hf
  have himg : ⇑f '' (CGP.MarkedPoint.pt '' S.marks) = CGP.MarkedPoint.pt '' S'.marks := by
    rw [← S.points_toOther, ← S'.points_toOther]
    exact hd.1
  have hclass : relativeCohomology.IsPullbackOn ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 f
      S.cohomologyClass S'.cohomologyClass := isPullbackOn_of_carriesDecorations hd
  refine exists_isMappingCylinder_of_rays f hf'
    (fun i => hd.2.2.1.subset (mem_image_of_mem f ⟨i, rfl⟩)) (fun p hp => ?_) (fun q hq => ?_)
    hclass
  · obtain ⟨i, rfl⟩ := S.exists_mark_eq hp
    obtain ⟨k, hk, hsign, hcol, a, ha, hvec⟩ := hd.2.1 i
    have hs : (S'.mark k).positive = (S.mark i).positive := Bool.not_inj hsign
    refine ⟨S'.mark k, S'.mark_mem k, hk, hs, ?_, ?_, a⁻¹, inv_pos.2 ha, ?_⟩
    · rw [← CGP.Bridge.ofOtherObj_toOtherObj (S'.mark k).colour,
        ← CGP.Bridge.ofOtherObj_toOtherObj (S.mark i).colour]
      exact congrArg _ hcol
    · exact degree_eq hf' hclass himg (S.mark_mem i) (S'.mark_mem k) hk hs
    · let L : E2 →L[ℝ] E2 := mfderiv (𝓡 2) (𝓡 2) f (S.mark i).pt
      have key : ∀ (s : Bool) (v v' : E2),
          (if s then v' else -v') = a • L (if s then v else -v) → L v = a⁻¹ • v' := by
        intro s v v' h
        have h' : v' = a • L v := by
          cases s
          · simpa using h
          · simpa using h
        rw [h', inv_smul_smul₀ ha.ne']
      refine key (S.mark i).positive _ _ (Eq.trans ?_ hvec)
      rw [← hs]
      rfl
  · obtain ⟨_, ⟨p, hp, rfl⟩, hpq⟩ := himg.superset ⟨q, hq, rfl⟩
    exact ⟨p, hp, hpq⟩

/-- The image of a mapping cylinder is diffeomorphic to a mapping cylinder. -/
theorem exists_isDiffeomorphic_isMappingCylinder {X : CGP.DecoratedCobordism S S'}
    {f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S'.surface.carrier} (h : X.IsMappingCylinder f) :
    ∃ (N : Canon.DecoratedCobordism S.toOther S'.toOther)
      (hf : Canon.IsOrientationPreserving S.toOther.surface.orientation
        S'.toOther.surface.orientation f),
      X.toOther.IsDiffeomorphic N ∧ N.IsMappingCylinder f hf := by
  have hd := carriesDecorations h
  have hpb := h.isPullbackOn
  obtain ⟨ψ, hψ, hfig, hω, hw⟩ := id h
  have hf : Canon.IsOrientationPreserving S.toOther.surface.orientation
      S'.toOther.surface.orientation f :=
    (Manifold.Orientation.preserves_toOther_iff _ _ _).2 hψ.preserves
  obtain ⟨Ψ, he, ho, hin, hout, himg, hG⟩ :=
    X.isPlainReading_toOther.exists_productStructure hψ hfig hd
  obtain ⟨j, hj, hjv, hωX⟩ := X.isPlainReading_toOther.exists_complementMap
  let π : C(X.toOther.Complement, S.toOther.Punctured) :=
    ⟨fun p => ⟨(Ψ p.1).1, fun h => p.2 (Ψ.injective.mem_set_image.1 (himg.superset h))⟩,
      (continuous_fst.comp (Ψ.continuous.comp continuous_subtype_val)).subtype_mk _⟩
  have hπ : MapsTo π (Subtype.val ⁻¹' X.toOther.basePoints) S.toOther.baseSet := by
    rintro p (⟨x, hx, e⟩ | ⟨y, hy, e⟩) <;> show (Ψ p.1).1 ∈ range S.base
    · rw [← e, hin]
      exact hx
    · rw [← e, hout]
      obtain ⟨z, hz, rfl⟩ := hd.2.2.1.superset hy
      rw [f.symm_apply_apply]
      exact hz
  have hback : relativeCohomology.IsPullbackOn ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1
      (f.symm ∘ fun x => (ψ x).2) X.cohomologyClass S.cohomologyClass :=
    hω.trans (hpb.symm f.symm.continuous f.apply_symm_apply
      (fun y hy hy' => hy (h.image_pt_marks.subset ⟨_, hy', f.apply_symm_apply y⟩))
      fun y hy => by
        obtain ⟨x, hx, hxy⟩ := hd.2.2.1.superset hy
        show f.symm y.1 ∈ range S.base
        rw [← hxy, f.symm_apply_apply]
        exact hx)
  obtain ⟨N, hN⟩ := exists_isMappingCylinder_of_product X.toOther hw hf hd ho hin hout hG
    (π := π) (hπ := hπ) (fun _ => rfl) (hωX.trans
      (relativeCohomology.map_neg_equivOther_of_isPullbackOn hback j hj S.markCompl
        S.mapsTo_markCompl π hπ fun y => by
          show (Ψ y.1).1 = _
          rw [← hjv y, he]
          rfl).symm)
  exact ⟨N, hf, hN⟩

/-- **The two notions of mapping cylinder agree**, up to diffeomorphism. The relation
`Canon.DecoratedCobordism.IsMappingCylinder` compares a decorated cobordism with the product of the
incoming surface with the interval, left through `f⁻¹`, and asks for the decorations to be carried;
`CGP.DecoratedCobordism.IsMappingCylinder` compares it with the product of the interval with the
outgoing surface, entered through `f`, and the decorations are then carried of themselves. A
cobordism between the images of two decorated surfaces is diffeomorphic to a mapping cylinder of `f`
in the first sense exactly when it is diffeomorphic to the image of one in the second. -/
theorem isMappingCylinder_iff (f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S'.surface.carrier)
    (W : Canon.DecoratedCobordism S.toOther S'.toOther) :
    (∃ (N : Canon.DecoratedCobordism S.toOther S'.toOther)
      (hf : Canon.IsOrientationPreserving S.toOther.surface.orientation
        S'.toOther.surface.orientation f), W.IsDiffeomorphic N ∧
        Canon.DecoratedCobordism.IsMappingCylinder f hf N) ↔
    ∃ X : CGP.DecoratedCobordism S S', W.IsDiffeomorphic X.toOther ∧
      CGP.DecoratedCobordism.IsMappingCylinder f X := by
  constructor
  · rintro ⟨N, hf, hWN, hN⟩
    obtain ⟨X, hX⟩ := exists_isMappingCylinder hf hN.1
    obtain ⟨ψ, hψ, hfig, hω, hw⟩ := id hX
    exact ⟨X, hWN.trans (X.isPlainReading_toOther.isDiffeomorphic hψ hfig hN.1 hω hw hN).symm, hX⟩
  · rintro ⟨X, hWX, hX⟩
    obtain ⟨N, hf, hXN, hN⟩ := exists_isDiffeomorphic_isMappingCylinder hX
    exact ⟨N, hf, hWX.trans hXN, hN⟩

end Published.Links.MappingCylinder
