/-
Diffeomorphic coloured triples read diffeomorphic ribbon graphs with a class.
-/
import Canon.Lemmas.Links3.Proofs.CGP.TripleReading
import Canon.Bridge.Proofs.CGP.State.ValueModification.ExtendedValue
import Canon.Lemmas.CGP.Modification.HalfSpaceSphere

/-!
# Diffeomorphisms of coloured triples and of the ribbon graphs that they read

A coloured triple of the proofs reads a ribbon graph of the same manifold with a class of the
complement (`CGP.IsTripleReading`).  Two coloured triples are diffeomorphic exactly when they read
ribbon graphs with a class that are diffeomorphic in the official sense
(`CGP.IsTripleDiffeomorphism`).

## Main results

* `Published3.Links.isTripleDiffeomorphism_trans`
* `Published3.Links.isDiffeomorphic_of_isTripleDiffeomorphism`
* `Published3.Links.exists_isTripleReading_of_isDiffeomorphic`
* `Published3.Links.isDiffeomorphic_iff_isTripleDiffeomorphism`
* `Published3.Links.isDiffeomorphic_trans`
-/

open CategoryTheory MonoidalCategory Set AlgebraicTopology QuantumGroup UnrolledSl2
open scoped Manifold ContDiff
open RibbonSkein.OtherBridge (chartOfDrawing)
open RibbonGraphB (unitSquare)
open Canon (ColouredTriple EmbeddedRibbonGraph)

noncomputable section

namespace Published3.Links

section Composition

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M' : Type u} [TopologicalSpace M'] [ChartedSpace H' M']
  [IsManifold I' ∞ M'] {o' : Manifold.Orientation I' M'}
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] {H'' : Type*} [TopologicalSpace H'']
  {I'' : ModelWithCorners ℝ E'' H''} {M'' : Type u} [TopologicalSpace M''] [ChartedSpace H'' M'']
  [IsManifold I'' ∞ M''] {o'' : Manifold.Orientation I'' M''}
  {C : Type*} [Category C] [MonoidalCategory C] [RightRigidCategory C] {G : Type*} [AddCommGroup G]

/-- Diffeomorphisms of ribbon graphs with a class compose. -/
theorem isTripleDiffeomorphism_trans {f : M ≃ₘ^∞⟮I, I'⟯ M'} {g : M' ≃ₘ^∞⟮I', I''⟯ M''}
    {T : RibbonGraphB.InManifold C o} {w : singularCohomologyB ℤ ↥(T.support)ᶜ G 1}
    {T' : RibbonGraphB.InManifold C o'} {w' : singularCohomologyB ℤ ↥(T'.support)ᶜ G 1}
    {T'' : RibbonGraphB.InManifold C o''} {w'' : singularCohomologyB ℤ ↥(T''.support)ᶜ G 1}
    (hf : CGP.IsTripleDiffeomorphism f T w T' w')
    (hg : CGP.IsTripleDiffeomorphism g T' w' T'' w'') :
    CGP.IsTripleDiffeomorphism (f.trans g) T w T'' w'' := by
  obtain ⟨ho, hC, hm, hw⟩ := hf
  obtain ⟨ho', hC', hm', hw'⟩ := hg
  refine ⟨Manifold.Orientation.Preserves.diffeomorph_trans ho ho',
    hC.trans f.contMDiff g.contMDiff hC', hm'.comp hm, ?_⟩
  rw [← hw, ← hw', ← LinearMap.comp_apply, ← singularCohomologyB.map_comp]
  rfl

end Composition

attribute [local instance] CGP.Bridge.weightRibbon

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {r : ℕ} [NeZero r] [r.AtLeastTwo]

section Drawing

variable {M N : Type} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]
  [TopologicalSpace N] [ChartedSpace E3 N] [IsManifold (𝓡 3) ∞ N]
  {o : Manifold.Orientation (𝓡 3) M} {o' : Manifold.Orientation (𝓡 3) N}

/-- A diffeomorphism carries the normal form of a drawing to that of the drawing followed by the
diffeomorphism. -/
theorem isCarriedBy_mapDiffeomorph (P : RibbonGraphB.InManifold.Drawing (WeightModuleB r) o)
    (R : P.diagram.Realisation) (f : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ N) (hf : o.Preserves o' f) :
    EmbeddedRibbonGraph.IsCarriedBy f
      (R.embedded (CGP.weightLabelling P.diagram.colouring) P.isEmbeddingOn P.support_subset_nhd
        P.diagram.not_isFree_empty).1
      (R.embedded (CGP.weightLabelling P.diagram.colouring) (P.mapDiffeomorph f hf).isEmbeddingOn
        P.support_subset_nhd P.diagram.not_isFree_empty).1 := by
  have hband : ∀ ρ t, P.diagram.strand ρ (RibbonGraphB.dirParam (P.diagram.graph.dir ρ) t) ∈
      P.nhd → tangentMap (𝓡 3) (𝓡 3) f (R.band (𝓡 3) P.chart ρ t) =
        R.band (𝓡 3) (P.mapDiffeomorph f hf).chart ρ t := fun ρ t hp =>
    Bundle.TotalSpace.ext rfl (heq_of_eq (DFunLike.congr_fun (mfderiv_comp (I'' := 𝓡 3) _
      (f.mdifferentiable (by simp) _) ((chartOfDrawing P).mdifferentiableAt_chart hp)) _).symm)
  refine .of_tangentMap_eq (Equiv.refl _) (Equiv.refl _) (Equiv.refl _) (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl) (fun i t => hband _ t ?_) (fun i t ht => hband _ t ?_)
    fun c p hp => ?_
  · exact P.support_subset_nhd (P.diagram.strand_mem_support_or _
      (Or.inl (RibbonGraphB.Diagram.Realisation.loopIndex P.diagram i).2))
  · exact P.support_subset_nhd (P.diagram.strand_mem_support_or _
      (Or.inr (RibbonGraphB.dirParam_mem_Icc ht)))
  · have hp' : p ∈ unitSquare := (Icc_prod_eq (0 : ℝ × ℝ) 1).subset hp
    refine (congrArg f (R.coupon_eq P.isEmbeddingOn P.support_subset_nhd c hp')).trans ?_
    exact (R.coupon_eq (P.mapDiffeomorph f hf).isEmbeddingOn P.support_subset_nhd c hp').symm

end Drawing

variable {X Z : ColouredTriple r}
  {T : RibbonGraphB.InManifold (WeightModuleB r)
    (Manifold.Orientation.ofOther X.manifold.orientation)}
  {w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1}
  {T' : RibbonGraphB.InManifold (WeightModuleB r)
    (Manifold.Orientation.ofOther Z.manifold.orientation)}
  {w' : singularCohomologyB ℤ ↥(T'.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1}
  {f : X.manifold.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ Z.manifold.carrier}

/-- **Coloured triples that read diffeomorphic ribbon graphs with a class are diffeomorphic.** -/
theorem isDiffeomorphic_of_isTripleDiffeomorphism (hX : CGP.IsTripleReading X T w)
    (hZ : CGP.IsTripleReading Z T' w') (hf : CGP.IsTripleDiffeomorphism f T w T' w') :
    X.IsDiffeomorphic Z := by
  have hi : X.graph.image = T.support := hX.image_eq
  have hi' : Z.graph.image = T'.support := hZ.image_eq
  obtain ⟨P, R, rfl, hc, hω⟩ := hX
  obtain ⟨P', R', rfl, hc', hω'⟩ := hZ
  obtain ⟨hp, hC, hm, -⟩ := id hf
  have hfig : RibbonGraphB.Figure.image (𝓡 3) (P.mapDiffeomorph f hp).chart
      (P.mapDiffeomorph f hp).diagram.figure =
      RibbonGraphB.Figure.image (𝓡 3) P'.chart P'.diagram.figure := by
    rw [← P'.figure_graph, P.image_mapDiffeomorph f hp]
    exact (Prod.ext (RibbonGraphB.InManifold.carries_iff.1 hC).1
      (RibbonGraphB.InManifold.carries_iff.1 hC).2).symm
  have hE := RibbonGraphB.Diagram.Realisation.isCarriedBy_of_image_eq
    (D' := P.diagram) (D := P'.diagram) (Λ' := CGP.weightLabelling P.diagram.colouring)
    (Λ := CGP.weightLabelling P'.diagram.colouring) CGP.Bridge.toOtherObj (fun _ => rfl)
    (fun _ => rfl) (fun c c' he ha => (CGP.Bridge.transfer r).labelling_lab_eq _ _ he ha) R R'
    (P.mapDiffeomorph f hp).isEmbeddingOn P.support_subset_nhd P.diagram.not_isFree_empty
    (P.mapDiffeomorph f hp).preservesAt_chart P'.isEmbeddingOn
    P'.support_subset_nhd P'.diagram.not_isFree_empty P'.preservesAt_chart hfig
  have hinj : ∀ y : Z.manifold.carrier,
      Function.Injective (Canon.differential (𝓡 3) (𝓡 3) id y) := fun y => by
    rw [Canon.differential, mfderiv_id]
    exact fun _ _ h => h
  have h₁ := hc.trans contMDiff_id f.contMDiff
    (fun y => ((f.isLocalDiffeomorph y).bijective_mfderiv (by simp)).1)
    (isCarriedBy_mapDiffeomorph P R f hp)
  have h₂ := h₁.trans f.contMDiff contMDiff_id hinj hE
  have hcar := h₂.trans f.contMDiff contMDiff_id hinj (EmbeddedRibbonGraph.IsCarriedBy.symm
    (φ := Diffeomorph.refl (𝓡 3) Z.manifold.carrier ∞) hc')
  have hfm : ∀ p : ↥X.graph.imageᶜ, f p ∈ Z.graph.imageᶜ := fun p h =>
    hm (fun h => p.2 (hi.superset h)) (hi'.subset h)
  let F : C(↥X.graph.imageᶜ, ↥Z.graph.imageᶜ) :=
    ⟨fun p => ⟨f p, hfm p⟩, (f.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hcomp : Z.omega.comp (Canon.singularHomologyMap 1 F) = X.omega := by
    refine Canon.addMonoidHom_ext_closedCurveClass fun γ => ?_
    rw [Canon.closedCurveClass_eq_loopHomologyClass]
    let γ₁ : C(Circle, ↥(P.graph.support)ᶜ) :=
      ⟨fun z => ⟨γ z, fun h => (γ z).2 (hi.superset h)⟩,
        (continuous_subtype_val.comp γ.continuous).subtype_mk _⟩
    let γ₂ : C(Circle, ↥(P'.graph.support)ᶜ) :=
      ⟨fun z => ⟨f (γ z), hm (γ₁ z).2⟩,
        ((f.continuous.comp continuous_subtype_val).comp γ.continuous).subtype_mk _⟩
    show Z.omega (Canon.singularHomologyMap 1 F (Canon.loopHomologyClass γ)) = _
    rw [Canon.singularHomologyMap_loopHomologyClass, hω γ γ₁ fun _ => rfl,
      hω' _ γ₂ fun _ => rfl]
    exact hf.evalLoop_eq γ₁ γ₂ fun _ => rfl
  refine ⟨f, ?_, hcar, F, fun _ => rfl, DFunLike.congr_fun hcomp⟩
  simpa [Manifold.Orientation.toOther_ofOther] using
    ((Manifold.Orientation.ofOther X.manifold.orientation).preserves_toOther_iff _ f).2 hp


/-- **A coloured triple diffeomorphic to one that reads a ribbon graph with a class reads a
diffeomorphic ribbon graph with a class.** -/
theorem exists_isTripleReading_of_isDiffeomorphic (h : X.IsDiffeomorphic Z)
    (hZ : CGP.IsTripleReading Z T' w') :
    ∃ (g : X.manifold.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ Z.manifold.carrier)
      (T : RibbonGraphB.InManifold (WeightModuleB r)
        (Manifold.Orientation.ofOther X.manifold.orientation))
      (w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1),
      CGP.IsTripleDiffeomorphism g T w T' w' ∧ CGP.IsTripleReading X T w := by
  have hi : Z.graph.image = T'.support := hZ.image_eq
  obtain ⟨φ, ho, hcar, F, hF, hω⟩ := h
  obtain ⟨P, R, rfl, hc, hω'⟩ := hZ
  have hp : (Manifold.Orientation.ofOther Z.manifold.orientation).Preserves
      (Manifold.Orientation.ofOther X.manifold.orientation) φ.symm := by
    refine ((Manifold.Orientation.ofOther Z.manifold.orientation).preserves_toOther_iff _ _).1 ?_
    simpa [Manifold.Orientation.toOther_ofOther] using ho.symm_diffeomorph
  obtain ⟨ℓ, -, hℓ⟩ := CGP.exists_isTripleDiffeomorphism_map φ.symm hp
    (RibbonGraphB.InManifold.carries_mapDiffeomorph P.graph φ.symm hp)
    (ContinuousMap.id ↥(P.graph.support)ᶜ) w'
  rw [singularCohomologyB.map_id, LinearMap.id_apply] at hℓ
  refine ⟨φ.symm.symm, _, _, hℓ.symm, P.mapDiffeomorph φ.symm hp, R,
    P.mapDiffeomorph_graph φ.symm hp, ?_, fun γ γ' hγ => ?_⟩
  · have hinj : ∀ y : Z.manifold.carrier,
        Function.Injective (Canon.differential (𝓡 3) (𝓡 3) id y) := fun y => by
      rw [Canon.differential, mfderiv_id]
      exact fun _ _ h => h
    have h₁ := hcar.trans φ.contMDiff contMDiff_id hinj hc
    have h₂ := h₁.trans φ.contMDiff φ.symm.contMDiff
      (fun y => ((φ.symm.isLocalDiffeomorph y).bijective_mfderiv (by simp)).1)
      (isCarriedBy_mapDiffeomorph P R φ.symm hp)
    rwa [show (φ.symm ∘ φ : X.manifold.carrier → X.manifold.carrier) = id from
      funext φ.symm_apply_apply] at h₂
  · let δ : C(Circle, ↥(P.graph.support)ᶜ) :=
      ⟨fun z => ⟨F (γ z), fun h => (F (γ z)).2 (hi.superset h)⟩,
        (continuous_subtype_val.comp (F.comp γ).continuous).subtype_mk _⟩
    rw [← hω, Canon.singularHomologyMap_loopHomologyClass, hω' (F.comp γ) δ fun _ => rfl]
    refine (hℓ.evalLoop_eq δ γ' fun z => ?_).symm
    exact (hγ z).trans ((φ.symm_apply_apply _).symm.trans (congrArg φ.symm (hF (γ z)).symm))

/-- **Coloured triples are diffeomorphic exactly when they read diffeomorphic ribbon graphs with a
class.** -/
theorem isDiffeomorphic_iff_isTripleDiffeomorphism [Nonempty Z.manifold.carrier] :
    X.IsDiffeomorphic Z ↔
      ∃ (f : X.manifold.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ Z.manifold.carrier)
        (T : RibbonGraphB.InManifold (WeightModuleB r)
          (Manifold.Orientation.ofOther X.manifold.orientation))
        (w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1)
        (T' : RibbonGraphB.InManifold (WeightModuleB r)
          (Manifold.Orientation.ofOther Z.manifold.orientation))
        (w' : singularCohomologyB ℤ ↥(T'.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1),
        CGP.IsTripleReading X T w ∧ CGP.IsTripleReading Z T' w' ∧
          CGP.IsTripleDiffeomorphism f T w T' w' := by
  refine ⟨fun h => ?_, fun ⟨f, T, w, T', w', hX, hZ, hf⟩ =>
    isDiffeomorphic_of_isTripleDiffeomorphism hX hZ hf⟩
  obtain ⟨T', w', hZ⟩ := exists_isTripleReading Z
  obtain ⟨f, T, w, hf, hX⟩ := exists_isTripleReading_of_isDiffeomorphic h hZ
  exact ⟨f, T, w, T', w', hX, hZ, hf⟩

/-- Being diffeomorphic is transitive for coloured triples. -/
theorem isDiffeomorphic_trans {Y : ColouredTriple r} [Nonempty Z.manifold.carrier]
    (h : X.IsDiffeomorphic Y) (h' : Y.IsDiffeomorphic Z) : X.IsDiffeomorphic Z := by
  obtain ⟨g, T, w, T', w', hY, hZ, hg⟩ := isDiffeomorphic_iff_isTripleDiffeomorphism.1 h'
  obtain ⟨f, T₀, w₀, hf, hX⟩ := exists_isTripleReading_of_isDiffeomorphic h hY
  exact isDiffeomorphic_of_isTripleDiffeomorphism hX hZ (isTripleDiffeomorphism_trans hf hg)

end Published3.Links

end
