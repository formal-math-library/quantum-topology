/-
The crossing added by a placed stabilisation keeps the Spin^c class of a generator.
-/
import Canon.Lemmas.FloerTheory.Naturality.StabilisationPlacement
import Canon.Lemmas.FloerAnalysis.BDC.Proofs.BandMaps
import Canon.Lemmas.FloerAnalysis.SpinClass.Proofs.BendClass
import Canon.Lemmas.FloerAnalysis.SpinClass.Proofs.StageClassCarried
import Canon.Lemmas.FurtherProofs.FloerNaturality.CrossingClass.Proofs.PlacedBend
import Canon.Lemmas.FurtherProofs.LightFloer.Proofs.FloerAnalysis.SpinClass.GeneratorClasses
import Canon.Lemmas.FloerTheory.Naturality.StageEdges.JoinedPath
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerAnalysis.SpinClass.Proofs.FrameExists

/-!
# The class of a generator through a stabilisation

On a placed stabilisation the generators are the tuples `x × {c}`, `c` the crossing of the new
circles. A bend keeps the class of a generator, and the stabilisation with its circles is the
image of a bend under a diffeomorphism which keeps every `Spin^c` structure.  So `x × {c}` has the
class of `x` (Ozsváth and Szabó, Section 10).

## Main results

* `FurtherProofs.CrossingClass.mem_spinGenerators_iff_of_appendsCrossing`.
-/

noncomputable section

open Set Metric Function HeegaardFloer FloerAnalysis FloerAnalysis.BendLevel
  FloerTheory.NaturalityStabilisation
open scoped Manifold ContDiff

namespace FurtherProofs.CrossingClass

variable {X : BasedThreeManifold} {D D' : AnalyticDiagram X.orientation} {J : D.StructurePath}
  {J' : D'.StructurePath} {K : StabilisationDatum D J} {ε : Ioo (0 : ℝ) (1 / 4)}
  {h : K.ConnectedSum ε ≃ₜ D'.Surface}

/-- The circles of a placed stabilisation are numbered by the old ones and a new one. -/
theorem exists_numbering (hp : K.IsPlacedBy ε D' J' h) :
    ∃ σ ρ : Fin (D'.genus + 1 - 1) ≃ Option (Fin (D.genus + 1 - 1)),
      (∀ i, range (D'.lower i) = placedCircle h K.lowerCircle D.lower (σ i)) ∧
      ∀ i, range (D'.upper i) = placedCircle h K.upperCircle D.upper (ρ i) := by
  obtain ⟨ha, hb, -⟩ := DiagramClasses.isCurveFamily_and_crosses D.isDiagram (a := D.lower)
    (b := D.upper) fun _ _ => ⟨rfl, rfl⟩
  obtain ⟨ha', hb', -⟩ := DiagramClasses.isCurveFamily_and_crosses D'.isDiagram (a := D'.lower)
    (b := D'.upper) fun _ _ => ⟨rfl, rfl⟩
  have hrange : ∀ (c : Circle → K.Torus) (a : Fin (D.genus + 1 - 1) → Circle → D.Surface),
      range (placedCircle h c a) = insert (h ∘ K.newPart ε '' range c)
        (range fun i => h ∘ K.oldPart ε '' range (a i)) := fun c a => by
    ext S
    simp [placedCircle, Option.exists, eq_comm]
  obtain ⟨σ, hσ⟩ := exists_equiv_of_range_eq
    (injective_placedCircle (h := h) subset_union_left (fun k => subset_union_of_subset_left
      (subset_iUnion (fun i => range (D.lower i)) k) _) ha.disjoint)
    (Transport.injective_range_of_disjoint ha'.disjoint)
    (hp.2.2.2.1.trans (hrange K.lowerCircle D.lower).symm)
  obtain ⟨ρ, hρ⟩ := exists_equiv_of_range_eq
    (injective_placedCircle (h := h) subset_union_right (fun k => subset_union_of_subset_right
      (subset_iUnion (fun i => range (D.upper i)) k) _) hb.disjoint)
    (Transport.injective_range_of_disjoint hb'.disjoint)
    (hp.2.2.2.2.1.trans (hrange K.upperCircle D.upper).symm)
  exact ⟨σ, ρ, hσ, hρ⟩

/-- The new circles meet the old surface only in the disc. -/
theorem inclusion_newPart_notMem (hp : K.IsPlacedBy ε D' J' h) {t : K.Torus}
    (ht : t ∈ range K.lowerCircle ∪ range K.upperCircle) :
    D'.inclusion (h (K.newPart ε t)) ∉ D.inclusion '' (K.chart.symm '' closedBall 0 1)ᶜ := by
  rintro ⟨y, hy, hyt⟩
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hout, -⟩ := hp
  have h1 : K.oldPart ε y = K.newPart ε t :=
    h.injective (D'.isDiagram.complexStructure.isEmbedding.injective ((hout y hy).trans hyt))
  have hys : y ∈ (K.oldPart ε).source := by
    rw [(K.isPlumbing ε).1]
    exact fun h => hy (image_mono (closedBall_subset_closedBall (ε.2.2.le.trans (by norm_num))) h)
  obtain ⟨hyc, -, hlt, -⟩ := ((K.isPlumbing ε).2.2.2.2.2 y hys t (mem_newPart_source ht)).1 h1
  exact hy ⟨K.chart y, mem_closedBall_zero_iff.2 hlt.le, K.chart.left_inv hyc⟩

/-- The class of a generator is that of the tuple with the crossing added. -/
theorem mem_spinGenerators_of_appendsCrossing (hp : K.IsPlacedBy ε D' J' h)
    {s : Manifold.VectorFieldClass (𝓡 3) X.carrier} {x : D.Generator} {x' : D'.Generator}
    (happ : K.AppendsCrossing ε h x.1 x'.1) (hx : x ∈ D.spinGenerators s) :
    x' ∈ D'.spinGenerators s := by
  have hD := D.isDiagram.complexStructure
  have hD' := D'.isDiagram.complexStructure
  have hout := hp.2.2.2.2.2.2.choose_spec.2.2.2.1
  obtain ⟨σ, ρ, hσ, hρ⟩ := exists_numbering hp
  obtain ⟨p, τ, hpx, hpx'⟩ := happ
  obtain ⟨p₁, hp₁, hs⟩ := hx
  obtain ⟨π, rfl⟩ := (SymmetricProductSpace.mk_eq_mk_iff p₁ p).1 (hp₁.trans hpx.symm)
  replace hs := SpinClass.isGeneratorSpinClass_comp_perm π hs
  set p := p₁ ∘ π
  -- the points are on the circles
  obtain ⟨⟨a, ha, hax⟩, b, hb, hbx⟩ := x.2
  obtain ⟨σ₁, hσ₁⟩ := (SymmetricProductSpace.mk_eq_mk_iff a p).1 (hax.trans hpx.symm)
  obtain ⟨τ₁, hτ₁⟩ := (SymmetricProductSpace.mk_eq_mk_iff b p).1 (hbx.trans hpx.symm)
  have hpl : ∀ k, p k ∈ range (D.lower (σ₁ k)) := fun k => (congrFun hσ₁ k).symm ▸ ha (σ₁ k)
  have hpu : ∀ k, p k ∈ range (D.upper (τ₁ k)) := fun k => (congrFun hτ₁ k).symm ▸ hb (τ₁ k)
  -- the new circles meet in the crossing
  have hinj : InjOn (h ∘ K.newPart ε) (range K.lowerCircle ∪ range K.upperCircle) :=
    h.injective.comp_injOn ((K.newPart ε).injOn.mono fun t ht => mem_newPart_source ht)
  have hi₀ : range (D'.lower (σ.symm none)) = h ∘ K.newPart ε '' range K.lowerCircle := by
    rw [hσ, σ.apply_symm_apply]
    rfl
  have hj₀ : range (D'.upper (ρ.symm none)) = h ∘ K.newPart ε '' range K.upperCircle := by
    rw [hρ, ρ.apply_symm_apply]
    rfl
  have hq : range (D'.lower (σ.symm none)) ∩ range (D'.upper (ρ.symm none)) =
      {h (K.newPart ε K.crossing)} := by
    rw [hi₀, hj₀, ← hinj.image_inter subset_union_left subset_union_right, K.inter_eq,
      image_singleton]
    rfl
  have hij : Disjoint
      (D'.inclusion '' (range (D'.lower (σ.symm none)) ∪ range (D'.upper (ρ.symm none))))
      (D.inclusion '' (K.chart.symm '' closedBall 0 1)ᶜ) := by
    rw [hi₀, hj₀, ← image_union, image_image]
    refine disjoint_left.2 ?_
    rintro _ ⟨t, ht, rfl⟩
    exact inclusion_newPart_notMem hp ht
  -- the bend
  have hcont : ∀ {c : Circle → D.Surface},
      Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ (D.inclusion ∘ c) → Continuous c := fun hc =>
    hD.isEmbedding.continuous_iff.2 hc.contMDiff.continuous
  set C : Set D.Surface := (⋃ i, range (D.lower i)) ∪ (⋃ i, range (D.upper i)) ∪ {D.basepoint}
  have hC : IsCompact C := ((isCompact_iUnion fun i =>
    isCompact_range (hcont (D.isDiagram.lower_isSmoothEmbedding i))).union
      (isCompact_iUnion fun i =>
        isCompact_range (hcont (D.isDiagram.upper_isSmoothEmbedding i)))).union isCompact_singleton
  obtain ⟨ψ, V, Φ, hV, hψC, hΦs, hΦψ, hlow, hupp, hΦα, hΦβ⟩ :=
    exists_bend_of_isPlacedBy hp hq hij hC K.disjoint_disc
  have hfix : ∀ y ∈ C, Φ (D.inclusion y) = D.inclusion y := fun y hy =>
    hΦψ _ fun h => disjoint_left.1 hψC h (mem_image_of_mem _ hy)
  have hlC : ∀ i, range (D.lower i) ⊆ C := fun i y hy => .inl (.inl (mem_iUnion.2 ⟨i, hy⟩))
  have huC : ∀ i, range (D.upper i) ⊆ C := fun i y hy => .inl (.inr (mem_iUnion.2 ⟨i, hy⟩))
  obtain ⟨fr, hfr⟩ := DInvariant.FloerAnalysis.SpinClass.exists_isLocalFrameOn X.orientation
  have hcl := (MOV.closure_interior_fst (M := X.toClosed) hD.isHeegaardSplitting).1
  have hco : (interior D.lowerBody)ᶜ = D.upperBody := by
    rw [MOV.interior_fst_eq hD.isHeegaardSplitting, compl_compl]
  rw [← hco] at hs
  nth_rw 1 [← hcl] at hs
  have hoff : ∀ {c : Circle → D.Surface}, range c ⊆ C →
      Disjoint ψ.source (range (D.inclusion ∘ c)) := fun hc =>
    hψC.mono_right (range_comp D.inclusion _ ▸ image_mono hc)
  have hz := DiagramClasses.basepoint_notMem D.isDiagram (a := D.lower) (b := D.upper)
    (fun _ _ => ⟨rfl, rfl⟩) (w' := fun _ => D.basepoint) (fun _ => rfl) 0
  have hmem : ∀ {c : Circle → D.Surface} {y : D.Surface}, D.inclusion y ∈ range (D.inclusion ∘ c) ↔
      y ∈ range c := fun {c y} => by rw [range_comp, hD.isEmbedding.injective.mem_set_image]
  have helim : ∀ (c : Circle → EuclideanSpace ℝ (Fin 3))
      (a : Fin (D.genus + 1 - 1) → Circle → D.Surface) (o : Option (Fin (D.genus + 1 - 1))),
      range (o.elim (ψ.symm ∘ c) fun i => D.inclusion ∘ a i) =
        o.elim (ψ.symm '' range c) fun i => range (D.inclusion ∘ a i) := by
    rintro c a (_ | i)
    exacts [range_comp ψ.symm c, rfl]
  have H := SpinClass.isGeneratorSpinClass_bend (U := interior D.lowerBody) hfr hV.mem_maximalAtlas
    hV.closedBall_subset hV.mem_iff hV.mem_iff_of_notMem
    (fun i => (D.isDiagram.lower_isSmoothEmbedding i).contMDiff.continuous)
    (fun i => (D.isDiagram.upper_isSmoothEmbedding i).contMDiff.continuous) (fun i => hoff (hlC i))
    (fun i => hoff (huC i)) (by rw [hcl, hco, ← hD.range_eq]; exact mem_range_self _)
    (fun h => disjoint_left.1 hψC h (mem_image_of_mem _ (.inr rfl)))
    (fun i h => (hz i).1 (hmem.1 h)) (fun i h => (hz i).2 (hmem.1 h)) σ₁ τ₁
    (fun k => hmem.2 (hpl k)) (fun k => hmem.2 (hpu k)) σ ρ τ
    (α' := fun k => (σ k).elim (ψ.symm ∘ ovalLoop 1 1) fun i => D.inclusion ∘ D.lower i)
    (β' := fun k => (ρ k).elim (ψ.symm ∘ ovalLoop (-1) 2) fun i => D.inclusion ∘ D.upper i)
    (fun k => helim _ _ _) (fun k => helim _ _ _) hs
  replace H := (isGeneratorSpinClass_image_iff Φ (hΦs s)).2 H
  rw [hlow, hupp, hfix _ (.inr rfl), ← hout _ basepoint_notMem_disc, ← hp.2.2.2.2.2.1] at H
  -- the circles and the points
  have hcirc : ∀ (c : Circle → EuclideanSpace ℝ (Fin 3)) (c' : Circle → K.Torus)
      (a : Fin (D.genus + 1 - 1) → Circle → D.Surface),
      Φ '' (ψ.symm '' range c) = D'.inclusion '' (h ∘ K.newPart ε '' range c') →
      (∀ i, range (a i) ⊆ C) → (∀ i, range (a i) ⊆ (K.chart.symm '' closedBall 0 1)ᶜ) →
      ∀ o, D'.inclusion '' placedCircle h c' a o =
        range (Φ ∘ o.elim (ψ.symm ∘ c) fun i => D.inclusion ∘ a i) := by
    rintro c c' a hc haC haK (_ | i)
    · rw [range_comp, helim]
      exact hc.symm
    · rw [range_comp, helim]
      show D'.inclusion '' (h ∘ K.oldPart ε '' range (a i)) = Φ '' range (D.inclusion ∘ a i)
      rw [range_comp D.inclusion, image_image, image_image]
      exact image_congr fun y hy => (hout y (haK i hy)).trans (hfix y (haC i hy)).symm
  refine ⟨h ∘ joinTuple (K.oldPart ε) (K.newPart ε) τ (p, K.crossing), hpx',
    SpinClass.isGeneratorSpinClass_of_range_eq (Equiv.refl _) (Equiv.refl _) (Equiv.refl _)
      (fun i => ?_) (fun j => ?_) (fun k => ?_) H⟩
  · rw [range_comp, hσ]
    exact hcirc _ _ _ (hi₀ ▸ hΦα) hlC (fun i y hy => notMem_disc (.inl (mem_iUnion.2 ⟨i, hy⟩))) _
  · rw [range_comp, hρ]
    exact hcirc _ _ _ (hj₀ ▸ hΦβ) huC (fun i y hy => notMem_disc (.inr (mem_iUnion.2 ⟨i, hy⟩))) _
  · show D'.inclusion (h (joinTuple (K.oldPart ε) (K.newPart ε) τ (p, K.crossing) k)) =
      Φ ((τ k).elim (ψ.symm 0) (D.inclusion ∘ p))
    rw [joinTuple]
    cases τ k with
    | none =>
      have h0 : ∀ {σ : ℝ} {i : Fin 3}, ψ.symm 0 ∈ ψ.symm '' range (ovalLoop σ i) := fun {σ i} =>
        mem_image_of_mem _ ⟨-1, ovalLoop_neg_one σ i⟩
      have h1 : Φ (ψ.symm 0) ∈ D'.inclusion '' {h (K.newPart ε K.crossing)} := by
        rw [← hq, image_inter hD'.isEmbedding.injective, ← hΦα, ← hΦβ]
        exact ⟨mem_image_of_mem _ h0, mem_image_of_mem _ h0⟩
      rw [image_singleton] at h1
      exact (mem_singleton_iff.1 h1).symm
    | some i =>
      exact (hout _ (notMem_disc (.inl (mem_iUnion.2 ⟨_, hpl i⟩)))).trans
        (hfix _ (hlC _ (hpl i))).symm

/-- **The crossing added by a stabilisation keeps the class**: the tuple `x × {c}` has the `Spin^c`
structure of the generator `x`. -/
theorem mem_spinGenerators_iff_of_appendsCrossing (hp : K.IsPlacedBy ε D' J' h)
    (s : Manifold.VectorFieldClass (𝓡 3) X.carrier) {x : D.Generator} {x' : D'.Generator}
    (happ : K.AppendsCrossing ε h x.1 x'.1) :
    x ∈ D.spinGenerators s ↔ x' ∈ D'.spinGenerators s := by
  refine ⟨mem_spinGenerators_of_appendsCrossing hp happ, fun hx' => ?_⟩
  obtain ⟨t, ht, -⟩ := SpinClass.existsUnique_mem_spinGenerators' D x
  obtain ⟨r, -, hr⟩ := SpinClass.existsUnique_mem_spinGenerators' D' x'
  rwa [hr s hx', ← hr t (mem_spinGenerators_of_appendsCrossing hp happ ht)]

end FurtherProofs.CrossingClass

end
