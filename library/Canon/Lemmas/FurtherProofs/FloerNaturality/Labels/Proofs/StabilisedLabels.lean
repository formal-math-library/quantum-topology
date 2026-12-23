/-
Labels of generators on a stabilised diagram.
-/
import Canon.Lemmas.FurtherTheory.CircleFamilies
import Canon.Lemmas.FurtherProofs.FloerNaturality.CrossingClass.Proofs.KeepsClass
import Canon.Lemmas.FurtherProofs.FloerNaturality.Labels.Proofs.MovedLabels
import Canon.Lemmas.FurtherProofs.FloerNaturality.MarkedData.Proofs.CircleOrder
import Canon.Lemmas.FurtherProofs.FloerNaturality.Sides.Proofs.PlacedCut

/-!
# Labels on a stabilised diagram

A stabilisation adds the crossing of the two new circles to every generator. When a generator has
the label of a map to the circle, the new generator has the label of every map on the new surface
which is the old one on the old lower circles and does not wind along the new lower circle: a loop
of discs at the new generator turns along the old circles as one at the old generator does, and it
does not turn along the new ones.

## Main results

* `FurtherProofs.FloerNaturality.hasLabel_model_iff`: the model of a stabilisation.
* `FurtherProofs.FloerNaturality.hasLabel_equiv_iff`: the order of the circles does not matter.
* `FurtherProofs.FloerNaturality.hasLabel_sewn_iff`: surfaces that are read as the model.
* `FurtherProofs.FloerNaturality.HasLabel.appendsCrossing`: placed stabilisations.
-/

open Set Function Topology Metric HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
open FloerAnalysis.Stab FloerAnalysis.DomainDetermines Bruschlinsky
open FloerTheory.AbsoluteGrading (circleSum circleSum_cls)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.FloerNaturality

section Model

variable {D : PointedDiagram} {c : BoundaryCoordinates D.Surface 1}
  (hc : (c.coord 0).target = ball 0 4)
  (hdis : Disjoint (c.coord 0).source
    (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper ∪ range D.w))

variable {v : C(D.Surface, Circle)} {v' : C(ModelSurface c, Circle)}
  (hv : ∀ k t, v' (oldMap c (D.lower k t)) = v (D.lower k t))
  (hv₀ : ∀ γ : C(Circle, ModelSurface c), IsEmbedding γ →
    range γ = newMap c '' range torusLower → Circle.degree (v'.comp γ) = 0)
include hv hv₀

/-- The turns along the old lower circles count, as those along the new one do not wind. -/
private theorem circleSum_model {f : D.Surface → ℤ} {g : ModelSurface c → ℤ} {n : ℤ}
    (hold : ∀ q ∈ (oldMap c).source, q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper) →
      g (oldMap c q) = f q + n) {p : Fin D.d → ℤ} (hp : HasTurns D.lower D.upper f p)
    {p' : Fin (modelDiagram D c hc hdis).d → ℤ}
    (hp' : HasTurns (modelDiagram D c hc hdis).lower (modelDiagram D c hc hdis).upper g p')
    (ha : ∀ k, Continuous (D.lower k))
    (ha' : ∀ k, Continuous ((modelDiagram D c hc hdis).lower k)) :
    circleSum (modelDiagram D c hc hdis).lower ha' p' (cls v') =
      circleSum D.lower ha p (cls v) := by
  have hlow : ∀ k : Fin D.d, (modelDiagram D c hc hdis).lower k.castSucc = oldMap c ∘ D.lower k :=
    fun k => Fin.snoc_castSucc (α := fun _ => Circle → ModelSurface c) (newMap c ∘ torusLower)
      (fun i => oldMap c ∘ D.lower i) k
  have hupp : ∀ k : Fin D.d, (modelDiagram D c hc hdis).upper k.castSucc = oldMap c ∘ D.upper k :=
    fun k => Fin.snoc_castSucc (α := fun _ => Circle → ModelSurface c) (newMap c ∘ torusUpper)
      (fun i => oldMap c ∘ D.upper i) k
  have hpk : ∀ k : Fin D.d, p' k.castSucc = p k := fun k => by
    obtain ⟨θ, hθ⟩ := exists_angle_notMem (modelDiagram D c hc hdis).isCurveFamily_lower
      (modelDiagram D c hc hdis).isCurveFamily_upper (modelDiagram D c hc hdis).crosses k.castSucc
    have hθ' : ∀ j, D.lower k (Circle.exp θ) ∉ range (D.upper j) := by
      rintro j ⟨s, hs⟩
      refine hθ j.castSucc ⟨s, ?_⟩
      rw [hlow, hupp]
      exact congrArg (oldMap c) hs
    exact (hasJump_old_of_hasJump_model (fun t => by
      rw [oldMap_source]
      exact notMem_small_disc c ((notMem_coord_source D c hdis).1 k t))
      (eventually_sidePoint_mem_offCurves D.isCurveFamily_lower D.isCurveFamily_upper hθ') hold
        (hlow k ▸ hp' k.castSucc θ hθ)).unique (hp k θ hθ')
  have hlast : Circle.degree (v'.comp ⟨(modelDiagram D c hc hdis).lower (Fin.last D.d),
      ha' (Fin.last D.d)⟩) = 0 :=
    hv₀ _ ((modelDiagram D c hc hdis).lower_isSmoothEmbedding (Fin.last D.d)).isEmbedding
      ((congrArg range (Fin.snoc_last (α := fun _ => Circle → ModelSurface c)
        (newMap c ∘ torusLower) fun i => oldMap c ∘ D.lower i)).trans (range_comp _ _))
  have hdeg : ∀ k : Fin D.d, Circle.degree (v'.comp ⟨(modelDiagram D c hc hdis).lower k.castSucc,
      ha' k.castSucc⟩) = Circle.degree (v.comp ⟨D.lower k, ha k⟩) :=
    fun k => congrArg Circle.degree (ContinuousMap.ext fun t =>
      (congrArg v' (congrFun (hlow k) t)).trans (hv k t))
  refine (circleSum_cls _ _ _ _).trans ((Fin.sum_univ_castSucc (n := D.d) _).trans
    (Eq.trans ?_ (circleSum_cls _ _ _ _).symm))
  refine (congrArg₂ (· + ·) (Finset.sum_congr rfl fun k _ => ?_)
    ((congrArg (p' (Fin.last D.d) * ·) hlast).trans (mul_zero _))).trans (add_zero _)
  exact congrArg₂ (· * ·) (hpk k) (hdeg k)

/-- **Labels on the model of a stabilisation**: a generator with the crossing of the new circles
added has the labels that are the old one on the old lower circles, and zero on the new one. -/
theorem hasLabel_model_iff (hk : D.k = 1) (m : Fin D.k) {x : D.Generator} :
    HasLabel (cls v') (modelDiagram D c hc hdis).lower (modelDiagram D c hc hdis).upper
      ((modelDiagram D c hc hdis).w m) (modelGenerator hc hdis x).1 ↔
        HasLabel (cls v) D.lower D.upper (D.w m) x.1 := by
  have ha := D.isCurveFamily_lower
  have hb := D.isCurveFamily_upper
  have ha' := (modelDiagram D c hc hdis).isCurveFamily_lower
  have hb' := (modelDiagram D c hc hdis).isCurveFamily_upper
  have hab' := (modelDiagram D c hc hdis).crosses
  have hwo := oldMap_mem_offCurves_model (hc := hc) (hdis := hdis)
    ((notMem_coord_source D c hdis).2.2 m) (D.w_notMem m)
  constructor
  · intro hx φ μ f p hac hμ hf hp
    obtain ⟨ψ, g, hg, hold, hnew⟩ := exists_class_model (hc := hc) (hdis := hdis) hf
    obtain ⟨ν, hν, -⟩ := DiagramClasses.existsUnique_hasClassMaslovIndex ha' hb' hab' ψ
    obtain ⟨p', -, hp', -⟩ := exists_hasTurns ha' hb' hg
    obtain rfl : ν = μ := maslovIndex_model_eq x x φ ψ f g μ ν hold hnew hf hg hμ hν
    exact (congrArg (fun n => ν - 2 * n) (hold _ hwo.1 (D.w_notMem m)).symm).trans
      ((hx ψ ν g p' ha'.continuous hν hg hp').trans (circleSum_model hc hdis hv hv₀ (n := 0)
        (by simpa using hold) hp hp' hac _))
  · intro hx ψ μ g p' hac' hμ hg hp'
    obtain ⟨φ, f, n, hf, hold, hnew⟩ := exists_class_of_model hg
    obtain ⟨μ₀, hμ₀, -⟩ := DiagramClasses.existsUnique_hasClassMaslovIndex ha hb D.crosses φ
    obtain ⟨ψ', g', hg', hold', hnew'⟩ := exists_class_model (hc := hc) (hdis := hdis) hf
    obtain ⟨μ', hμ', -⟩ := DiagramClasses.existsUnique_hasClassMaslovIndex ha' hb' hab' ψ'
    have h₁ : μ' = μ₀ := maslovIndex_model_eq x x φ ψ' f g' μ₀ μ' hold' hnew' hf hg' hμ₀ hμ'
    have h₂ : μ = μ' + 2 * n * D.k := (modelDiagram D c hc hdis).isMaslovIndex_eq_add (μ := μ')
      (μ' := μ) hμ' hμ hg' hg (eqOn_model_of_translate hold' hnew' hold hnew)
    have h₃ : g ((modelDiagram D c hc hdis).w m) = f (D.w m) + n := hold _ hwo.1 (D.w_notMem m)
    obtain ⟨p, -, hp, -⟩ := exists_hasTurns ha hb hf
    refine Eq.trans ?_ ((hx φ μ₀ f p ha.continuous hμ₀ hf hp).trans
      (circleSum_model hc hdis hv hv₀ hold hp hp' _ hac').symm)
    rw [h₃, h₂, h₁, hk]
    push_cast
    ring

end Model

section Order

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  [CompactSpace S] {d d' : ℕ} {a b : Fin d → Circle → S} {a' b' : Fin d' → Circle → S} {z : S}
  {κ : H1 S}

omit [Nonempty S] in
/-- Families with the same circles cross. -/
private theorem crosses_of_equiv {a' b' : Fin d → Circle → S} (ha : IsAttachingFamily a z)
    (hb : IsAttachingFamily b z) (ha' : IsAttachingFamily a' z) (hb' : IsAttachingFamily b' z)
    (hab : Crosses a b) {σ ρ : Fin d ≃ Fin d} (hσ : ∀ i, range (a' i) = range (a (σ i)))
    (hρ : ∀ i, range (b' i) = range (b (ρ i))) : Crosses a b' ∧ Crosses a' b' := by
  have h := FurtherTheory.crosses_of_range_eq ha.1 ha.2.1 hb.1 hb.2.1 hb'.1 hb'.2.1 hab
    (by rw [show range ∘ b' = (range ∘ b) ∘ ρ from funext hρ, ρ.surjective.range_comp])
  exact ⟨h, Duality.crosses_symm (FurtherTheory.crosses_of_range_eq hb'.1 hb'.2.1 ha.1 ha.2.1
    ha'.1 ha'.2.1 (Duality.crosses_symm h)
      (by rw [show range ∘ a' = (range ∘ a) ∘ σ from funext hσ, σ.surjective.range_comp]))⟩

variable (ha : IsAttachingFamily a z) (hb : IsAttachingFamily b z) (ha' : IsAttachingFamily a' z)
  (hb' : IsAttachingFamily b' z) (hab : Crosses a b) {σ ρ τ : Fin d' ≃ Fin d}
  (hσ : ∀ i, range (a' i) = range (a (σ i))) (hρ : ∀ i, range (b' i) = range (b (ρ i)))
include ha hb ha' hb' hab hσ hρ

/-- The order and the parameters of the circles do not matter for labels. -/
theorem HasLabel.of_equiv {q : Fin d → S} {q' : Fin d' → S} (hq : ∀ i, q' i = q (τ i))
    (h : HasLabel κ a b z (SymmetricProductSpace.mk q)) :
    HasLabel κ a' b' z (SymmetricProductSpace.mk q') := by
  obtain rfl : d' = d := by simpa using Fintype.card_congr σ
  obtain ⟨hab₁, hab'⟩ := crosses_of_equiv ha hb ha' hb' hab hσ hρ
  rw [← (SymmetricProductSpace.mk_eq_mk_iff q q').2 ⟨τ, funext hq⟩]
  have hσ' : range ∘ a' = (range ∘ a) ∘ σ := funext hσ
  have hρ' : range ∘ b' = (range ∘ b) ∘ ρ := funext hρ
  intro φ' μ f p' hac' hμ hf hp'
  obtain ⟨⟨u, hu'⟩, rfl⟩ := Quot.exists_rep φ'
  have hu : IsWhitneyDisk (torus (range ∘ a)) (torus (range ∘ b)) (SymmetricProductSpace.mk q)
      (SymmetricProductSpace.mk q) u := by
    have h := hu'
    rwa [hσ', hρ', torus_comp_perm, torus_comp_perm] at h
  obtain ⟨hi, hm⟩ := isMaslovIndex_perm_iff hσ hρ rfl rfl hu hu'
  have hA : ⋃ i, (range ∘ a') i = ⋃ i, (range ∘ a) i := hσ' ▸ σ.surjective.iUnion_comp _
  have hB : ⋃ i, (range ∘ b') i = ⋃ i, (range ∘ b) i := hρ' ▸ ρ.surjective.iUnion_comp _
  have hoff : offCurves (range ∘ a') (range ∘ b') = offCurves (range ∘ a) (range ∘ b) :=
    congrArg compl (congrArg₂ _ hA hB)
  have hoff₁ : offCurves (range ∘ a) (range ∘ b') = offCurves (range ∘ a) (range ∘ b) :=
    congrArg compl (congrArg₂ _ rfl hB)
  have hf' : IsDomain (range ∘ a) (range ∘ b) (Quot.mk _ ⟨u, hu⟩) f := fun w hw n =>
    (hm w n).symm.trans (hf w (hoff ▸ hw) n)
  obtain ⟨p, -, hp, -⟩ := exists_hasTurns ha.isCurveFamily hb.isCurveFamily hf'
  obtain ⟨-, r, -, hr⟩ := exists_hasTurns ha'.isCurveFamily hb'.isCurveFamily hf
  have e := hp'.circleSum_add_eq_zero ha'.isCurveFamily hb'.isCurveFamily hab'
    (fun w hw => hf.eventually_eq ha'.isCurveFamily hb'.isCurveFamily hw) hr
  have e' := HasTurns.circleSum_add_eq_zero ha.isCurveFamily hb'.isCurveFamily hab₁ (f := f)
    (fun w hw => hf'.eventually_eq ha.isCurveFamily hb.isCurveFamily (hoff₁ ▸ hw))
    (p := p) (q := r) (fun k t ht => hp k t fun j hj => ht (ρ.symm j) (by
      rw [hρ, ρ.apply_symm_apply]; exact hj))
    fun k t ht => hr k t fun j hj => ht (σ j) (hσ j ▸ hj)
  rw [h _ μ f p ha.isCurveFamily.continuous ((hi μ).1 hμ) hf' hp]
  exact LinearMap.congr_fun (add_right_cancel (e'.trans e.symm)) κ

/-- **The order and the parameters of the circles** do not matter for labels. -/
theorem hasLabel_equiv_iff {q : Fin d → S} {q' : Fin d' → S} (hq : ∀ i, q' i = q (τ i)) :
    HasLabel κ a' b' z (SymmetricProductSpace.mk q') ↔
      HasLabel κ a b z (SymmetricProductSpace.mk q) := by
  obtain rfl : d' = d := by simpa using Fintype.card_congr σ
  exact ⟨.of_equiv ha' hb' ha hb (crosses_of_equiv ha hb ha' hb' hab hσ hρ).2 (σ := σ.symm)
    (ρ := ρ.symm) (τ := τ.symm) (fun i => by rw [hσ, σ.apply_symm_apply])
    (fun i => by rw [hρ, ρ.apply_symm_apply]) fun i => by rw [hq, τ.apply_symm_apply],
    .of_equiv ha hb ha' hb' hab hσ hρ hq⟩

end Order

section Sewn

open FloerTheory.AbsoluteGrading (isAttachingFamily_of_isDiagramFamily)
open FloerAnalysis.Isotopy (isDiagramFamily_lower isDiagramFamily_upper)

variable {D : PointedDiagram} {c : BoundaryCoordinates D.Surface 1}
  (hc : (c.coord 0).target = ball 0 4)
  (hdis : Disjoint (c.coord 0).source
    (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper ∪ range D.w))
  {T : Type} [TopologicalSpace T] [ChartedSpace ℂ T] [RiemannSurface T] [Nonempty T]
  [CompactSpace T] {d : ℕ} {a b : Fin d → Circle → T} {z : T}

include hc hdis

/-- **Labels on a surface that is read as the model**, for families with the circles of the model in
any order. -/
theorem hasLabel_sewn_iff (Φ : ModelSurface c ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ T)
    (hΦ : IsOrientationPreservingOn Φ univ) (hk : D.k = 1) (m : Fin D.k)
    (hz : Φ (oldMap c (D.w m)) = z) (ha : IsAttachingFamily a z) (hb : IsAttachingFamily b z)
    {σ ρ τ : Fin d ≃ Option (Fin D.d)}
    (hσ : ∀ i, range (a i) = (σ i).elim (Φ ∘ newMap c '' range torusLower)
      fun k => Φ ∘ oldMap c '' range (D.lower k))
    (hρ : ∀ i, range (b i) = (ρ i).elim (Φ ∘ newMap c '' range torusUpper)
      fun k => Φ ∘ oldMap c '' range (D.upper k)) {v : C(D.Surface, Circle)} {v' : C(T, Circle)}
    (hv : ∀ k t, v' (Φ (oldMap c (D.lower k t))) = v (D.lower k t))
    (hv₀ : ∀ γ : C(Circle, T), IsEmbedding γ → range γ = Φ ∘ newMap c '' range torusLower →
      Circle.degree (v'.comp γ) = 0) {x : D.Generator} {q : Fin D.d → D.Surface}
    (hq : SymmetricProductSpace.mk q = x.1) {q' : Fin d → T}
    (hq' : ∀ i, q' i = (τ i).elim (Φ (newMap c (AngleTorus.mk 1 1))) fun k => Φ (oldMap c (q k))) :
    HasLabel (cls v') a b z (SymmetricProductSpace.mk q') ↔
      HasLabel (cls v) D.lower D.upper (D.w m) x.1 := by
  let M := modelDiagram D c hc hdis
  let Φ' : C(ModelSurface c, T) := Φ.toHomeomorph
  have h₁ := hasLabel_model_iff hc hdis (v := v) (v' := v'.comp Φ') hv
    (fun γ hγ hr => hv₀ (Φ'.comp γ) (Φ.toHomeomorph.isEmbedding.comp hγ) (by
      rw [ContinuousMap.coe_comp, range_comp, hr, ← image_comp]
      rfl)) hk m (x := x)
  rw [← pullback_cls] at h₁
  have h₂ := (hasLabel_pushforward_iff (D := M) Φ hΦ m (cls v') (modelGenerator hc hdis x)).trans h₁
  have hr : ∀ {γ : Fin D.d → Circle → D.Surface} {δ : Circle → AngleTorus} (o : Option (Fin D.d)),
      o.elim (Φ ∘ newMap c '' range δ) (fun k => Φ ∘ oldMap c '' range (γ k)) =
        range (Φ ∘ modelCircles D c γ δ (finSuccEquivLast.symm o)) := by
    rintro γ δ (_ | k)
    · rw [finSuccEquivLast_symm_none, modelCircles, Fin.snoc_last, ← comp_assoc, range_comp]
      rfl
    · rw [finSuccEquivLast_symm_some, modelCircles, Fin.snoc_castSucc, ← comp_assoc, range_comp]
      rfl
  have hx' : (M.pushGenerator Φ hΦ (modelGenerator hc hdis x)).1 =
      SymmetricProductSpace.mk (Φ ∘ Fin.cons (newMap c (AngleTorus.mk 1 1)) (oldPiece c ∘ q)) := by
    refine Eq.trans (congrArg (SymFamily.symmetricMap Φ) ?_) (SymFamily.symmetricMap_mk Φ _)
    rw [coe_modelGenerator, ← hq, gluePoint_mk]
    rfl
  rw [hx'] at h₂
  have hq₀ : ∀ o : Option (Fin D.d), (o.elim (Φ (newMap c (AngleTorus.mk 1 1)))
      fun k => Φ (oldMap c (q k))) = (Φ ∘ Fin.cons (newMap c (AngleTorus.mk 1 1)) (oldPiece c ∘ q))
        ((finSuccEquiv D.d).symm o) := by
    rintro (_ | k) <;> simp [coe_oldPiece]
  let N := M.pushforward Φ hΦ
  subst hz
  refine Iff.trans (hasLabel_equiv_iff (σ := σ.trans finSuccEquivLast.symm)
    (ρ := ρ.trans finSuccEquivLast.symm) (τ := τ.trans (finSuccEquiv D.d).symm)
    (isAttachingFamily_of_isDiagramFamily (D := N) hk (isDiagramFamily_lower N) m)
    (isAttachingFamily_of_isDiagramFamily (D := N) hk (isDiagramFamily_upper N) m) ha hb N.crosses
    (fun i => (hσ i).trans (hr (σ i))) (fun i => (hρ i).trans (hr (ρ i)))
    fun i => (hq' i).trans (hq₀ (τ i))) h₂

end Sewn

section Placed

open FloerTheory.NaturalityStabilisation
open FloerTheory.AbsoluteGrading (isAttachingFamily_of_isDiagramFamily)
open FloerAnalysis.Isotopy (isDiagramFamily_lower isDiagramFamily_upper)

variable {X : BasedThreeManifold} {D D' : AnalyticDiagram X.orientation} {J : D.StructurePath}
  {J' : D'.StructurePath} {K : StabilisationDatum D J} {ε : Ioo (0 : ℝ) (1 / 4)}
  {h : K.ConnectedSum ε ≃ₜ D'.Surface}

/-- **Labels on a placed stabilisation**: a generator with the crossing of the new circles added has
the labels that are the old one on the old lower circles, and zero on the new one. -/
theorem HasLabel.appendsCrossing (hp : K.IsPlacedBy ε D' J' h) (hg : 0 < D.genus)
    {v : C(D.Surface, Circle)} {v' : C(D'.Surface, Circle)}
    (hv : ∀ k t, v' (h (K.oldPart ε (D.lower k t))) = v (D.lower k t))
    (hv₀ : ∀ γ : C(Circle, D'.Surface), IsEmbedding γ →
      range γ = h '' (K.newPart ε '' range K.lowerCircle) → Circle.degree (v'.comp γ) = 0)
    {x : D.Generator} {x' : D'.Generator} (hx' : K.AppendsCrossing ε h x.1 x'.1)
    (hx : HasLabel (cls v) D.lower D.upper D.basepoint x.1) :
    HasLabel (cls v') D'.lower D'.upper D'.basepoint x'.1 := by
  obtain ⟨c, φ, hc, hsub, hφ, hold, hl, hu⟩ := exists_sumMarking K ε
  obtain ⟨σ, ρ, hσ, hρ⟩ := CrossingClass.exists_numbering hp
  have hd' : 0 < D'.genus + 1 - 1 := (σ.symm none).pos
  let E := AnalyticBridge.pointed D hg
  let E' := AnalyticBridge.pointed D' hd'
  have hdis : Disjoint (c.coord 0).source
      (Manifold3.circleSet E.lower ∪ Manifold3.circleSet E.upper ∪ range E.w) := by
    refine K.disjoint_disc.mono hsub (union_subset_union_right _ ?_)
    rintro _ ⟨i, rfl⟩
    rfl
  let e : K.ConnectedSum ε ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ D'.Surface :=
    ⟨h.toEquiv, (Transport.contMDiff_omega hp.1).of_le le_top,
      (Transport.contMDiff_omega hp.2.1).of_le le_top⟩
  let e' : K.ConnectedSum ε ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D'.Surface :=
    ⟨h.toEquiv, BP.contMDiff_biholomorphism e, BP.contMDiff_biholomorphism e.symm⟩
  let Φ : ModelSurface c ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D'.Surface := φ.trans e'
  have hΦ : IsOrientationPreservingOn Φ univ := fun y _ => BP.det_mfderiv_comp_pos (f := φ)
    (g := e') (φ.contMDiff.mdifferentiable (by simp) _) (e'.contMDiff.mdifferentiable (by simp) _)
    (hφ y (mem_univ _)) (BP.isOrientationPreservingOn_biholomorphism e _ (mem_univ _))
  have hΦo : ∀ y ∉ K.chart.symm '' closedBall 0 1, Φ (oldMap c y) = h (K.oldPart ε y) :=
    fun y hy => congrArg h (hold y hy)
  have hΦn : ∀ {a : Circle → AngleTorus} {b : Circle → K.Torus},
      (φ ∘ newMap c) '' range a = K.newPart ε '' range b →
        Φ ∘ newMap c '' range a = h ∘ K.newPart ε '' range b := fun hab => by
    rw [image_comp h, ← hab, ← image_comp]
    rfl
  have hcr : Φ (newMap c (AngleTorus.mk 1 1)) = h (K.newPart ε K.crossing) := by
    obtain ⟨t, ht, hte⟩ := hl.le (mem_image_of_mem _ ⟨1, rfl⟩)
    obtain ⟨t', ht', hte'⟩ := hu.le (mem_image_of_mem _ ⟨1, rfl⟩)
    obtain rfl : t = t' := (K.newPart ε).injOn (mem_newPart_source (.inl ht))
      (mem_newPart_source (.inr ht')) (hte.trans hte'.symm)
    obtain rfl : t = K.crossing := K.inter_eq.le ⟨ht, ht'⟩
    exact congrArg h hte.symm
  have hcirc : ∀ {γ : Fin (D.genus + 1 - 1) → Circle → D.Surface} {δ : Circle → AngleTorus}
      {δ' : Circle → K.Torus}, (∀ k t, γ k t ∉ K.chart.symm '' closedBall 0 1) →
      (φ ∘ newMap c) '' range δ = K.newPart ε '' range δ' → ∀ o, placedCircle h δ' γ o =
        o.elim (Φ ∘ newMap c '' range δ) fun k => Φ ∘ oldMap c '' range (γ k) := by
    rintro γ δ δ' hγ hδ (_ | k)
    · exact (hΦn hδ).symm
    · refine image_congr ?_
      rintro _ ⟨t, rfl⟩
      exact (hΦo _ (hγ k t)).symm
  have hlow : ∀ k t, D.lower k t ∉ K.chart.symm '' closedBall 0 1 := fun k t =>
    notMem_disc (.inl (mem_iUnion.2 ⟨k, t, rfl⟩))
  have hupp : ∀ k t, D.upper k t ∉ K.chart.symm '' closedBall 0 1 := fun k t =>
    notMem_disc (.inr (mem_iUnion.2 ⟨k, t, rfl⟩))
  obtain ⟨q, τ, hqx, hqx'⟩ := hx'
  have hq : ∀ k, q k ∉ K.chart.symm '' closedBall 0 1 := fun k => by
    obtain ⟨r, hr, hrx⟩ := x.2.1
    obtain ⟨π, rfl⟩ := (SymmetricProductSpace.mk_eq_mk_iff r q).1 (hrx.trans hqx.symm)
    obtain ⟨t, ht : _ = (r ∘ π) k⟩ := hr (π k)
    exact ht ▸ hlow _ t
  have : CompactSpace D'.Surface := E'.isOfType.compactSpace
  rw [← hqx']
  refine (hasLabel_sewn_iff (D := E) hc hdis Φ hΦ rfl (0 : Fin 1)
    ((hΦo _ basepoint_notMem_disc).trans hp.2.2.2.2.2.1.symm)
    (isAttachingFamily_of_isDiagramFamily (D := E') rfl (isDiagramFamily_lower E') (0 : Fin 1))
    (isAttachingFamily_of_isDiagramFamily (D := E') rfl (isDiagramFamily_upper E') (0 : Fin 1))
    (fun i => (hσ i).trans (hcirc hlow hl (σ i))) (fun i => (hρ i).trans (hcirc hupp hu (ρ i)))
    (fun k t => (congrArg v' (hΦo _ (hlow k t))).trans (hv k t))
    (fun γ hγ hr => hv₀ γ hγ (hr.trans ((hΦn hl).trans (image_comp _ _ _)))) hqx
    (τ := τ) fun i => ?_).2 hx
  simp only [comp_apply, joinTuple]
  cases τ i
  · exact hcr.symm
  · exact (hΦo _ (hq _)).symm

end Placed

end FurtherProofs.FloerNaturality
