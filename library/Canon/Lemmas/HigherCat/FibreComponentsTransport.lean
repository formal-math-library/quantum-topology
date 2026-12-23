import Canon.Lemmas.CobordismProgram.SequentialWeakEquivalence
import Canon.Lemmas.FusionFieldTheory.FixedPoints.EdgeTransport
import Canon.Lemmas.HigherCat.KanEdge
import Canon.Lemmas.HigherCat.KanFibration

/-!
# Components of the fibres of a Kan fibration moved along an edge

For a Kan fibration and an edge of its base between two points, the components of the fibres over
the two points correspond: two of them correspond when representatives are joined by an edge over
the given one.

## Main results

* `HigherCat.exists_fibreTransport`: the bijection, with its characterisation.
-/

universe u

open CategoryTheory Limits Simplicial Opposite HomotopicalAlgebra

open scoped SSet.modelCategoryQuillen

noncomputable section

namespace HigherCat

variable {E K : SSet.{u}} (p : E ⟶ K) [Fibration p]

/-- Two lifts of an edge with one start have ends joined over the end. -/
theorem exists_edge_between_targets {a b : E _⦋1⦌} (h : E.δ 1 a = E.δ 1 b)
    (hp : p.app _ a = p.app _ b) :
    ∃ c : E _⦋1⦌, E.δ 1 c = E.δ 0 a ∧ E.δ 0 c = E.δ 0 b ∧
      p.app _ c = K.σ 0 (K.δ 0 (p.app _ a)) := by
  obtain ⟨Q, hQ, hQ₁, hQ₀⟩ := FusionFieldTheory.exists_edge_between_ends p (𝟙 K) inferInstance
    (l₀ := a) (l₁ := b) (P := E.σ 0 (E.δ 1 a)) hp
    ((SSet.σ_naturality_apply p 0 _).trans (congrArg (K.σ 0) (SSet.δ_naturality_apply p 1 a)))
    (SSet.δ_comp_σ_succ_apply 0 _) ((SSet.δ_comp_σ_self_apply 0 _).trans h)
    (SSet.δ_naturality_apply p 0 a)
    ((SSet.δ_naturality_apply p 0 b).trans (congrArg (K.δ 0) hp.symm))
  exact ⟨Q, hQ₁, hQ₀, hQ⟩

/-- Two lifts of an edge with one end have starts joined over the start. -/
theorem exists_edge_between_sources {a b : E _⦋1⦌} (h : E.δ 0 a = E.δ 0 b)
    (hp : p.app _ a = p.app _ b) :
    ∃ c : E _⦋1⦌, E.δ 1 c = E.δ 1 a ∧ E.δ 0 c = E.δ 1 b ∧
      p.app _ c = K.σ 0 (K.δ 1 (p.app _ a)) := by
  obtain ⟨y, hy, hyp⟩ := FusionFieldTheory.exists_horn_filler_over (n := 0) p 2
    (K.σ 0 (p.app _ a)) ![b, a, a]
    (fun j hj => by
      fin_cases j
      · exact hp.symm.trans (SSet.δ_comp_σ_self_apply 0 _).symm
      · exact (SSet.δ_comp_σ_succ_apply 0 _).symm
      · exact absurd rfl hj)
    (fun j k hjk hj hk => by
      fin_cases j <;> fin_cases k <;> simp at hjk hj hk
      exact h.symm)
  refine ⟨E.δ 2 y, ?_, ?_, ?_⟩
  · exact (SSet.δ_comp_δ_apply (i := 1) (j := 1) le_rfl y).trans
      (congrArg (E.δ 1) (hy 1 (by decide)))
  · exact (SSet.δ_comp_δ_apply (i := 0) (j := 1) (by decide) y).trans
      (congrArg (E.δ 1) (hy 0 (by decide)))
  · exact (SSet.δ_naturality_apply p 2 y).trans ((congrArg (K.δ 2) hyp).trans
      (SSet.δ_comp_σ_of_gt_apply (i := 1) (j := 0) (by decide) _))

/-- An edge of the base lifts to one with a given end. -/
theorem exists_edge_lift_of_target (g : K _⦋1⦌) (x : E _⦋0⦌) (hx : p.app _ x = K.δ 0 g) :
    ∃ a : E _⦋1⦌, E.δ 0 a = x ∧ p.app _ a = g := by
  obtain ⟨φ, hφ, hφp⟩ := SSet.horn.IsCompatible.exists_lift (n := 0) (i := (1 : Fin 2))
    (f := fun _ _ => SSet.yonedaEquiv.symm x) (by simp) p (SSet.yonedaEquiv.symm g)
    fun j hj => by
      obtain rfl : j = 0 := by fin_cases j <;> first | rfl | exact absurd rfl hj
      rw [SSet.yonedaEquiv_symm_comp, SSet.stdSimplex.δ_comp_yonedaEquiv_symm, hx]
  refine ⟨SSet.yonedaEquiv φ, ?_, ?_⟩
  · rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, hφ 0 (by decide), Equiv.apply_symm_apply]
  · exact (SSet.yonedaEquiv_comp _ _).symm.trans
      ((congrArg SSet.yonedaEquiv hφp).trans (Equiv.apply_symm_apply _ _))

variable {x x' : Δ[0] ⟶ K}

omit [Fibration p] in
/-- A point of the fibre lies over its base point. -/
theorem app_fst_fibre (z : (pullback p x) _⦋0⦌) :
    p.app _ ((pullback.fst p x).app _ z) = SSet.yonedaEquiv x := by
  have h := congrArg (fun m : pullback p x ⟶ K => m.app _ z) (pullback.condition (f := p) (g := x))
  refine h.trans ?_
  exact congrArg (x.app (op ⦋0⦌)) (SSet.yonedaEquiv.symm.injective
    (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _))

omit [Fibration p] in
/-- An edge of the total space over the base point joins components of the fibre. -/
theorem π₀_mk_eq_of_edge_over {z z' : (pullback p x) _⦋0⦌} {c : E _⦋1⦌}
    (h₁ : E.δ 1 c = (pullback.fst p x).app _ z) (h₀ : E.δ 0 c = (pullback.fst p x).app _ z')
    (hc : p.app _ c = K.σ 0 (SSet.yonedaEquiv x)) :
    SSet.π₀.mk z = SSet.π₀.mk z' := by
  let γ : Δ[1] ⟶ pullback p x :=
    pullback.lift (SSet.yonedaEquiv.symm c) (SSet.stdSimplex.isTerminalObj₀.from _) (by
      rw [SSet.yonedaEquiv_symm_comp, hc, FusionFieldTheory.yonedaEquiv_symm_σ]
      refine Eq.trans ?_ (congrArg (SSet.stdSimplex.isTerminalObj₀.from Δ[1] ≫ ·)
        ((congrArg SSet.yonedaEquiv.symm (SSet.yonedaEquiv_const _).symm).trans
          ((SSet.yonedaEquiv.symm_apply_apply _).trans (SSet.yonedaEquiv.injective
            (SSet.yonedaEquiv_const _)))))
      exact (SSet.comp_const _ _).symm.trans
        (congrArg (SSet.stdSimplex.isTerminalObj₀.from Δ[1] ≫ ·) (SSet.yonedaEquiv_symm_zero _).symm))
  have key : ∀ (j : Fin 2) (w : (pullback p x) _⦋0⦌),
      E.δ j c = (pullback.fst p x).app _ w → (pullback p x).δ j (SSet.yonedaEquiv γ) = w := by
    intro j w hw
    refine SSet.yonedaEquiv.symm.injective (pullback.hom_ext ?_
      (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _))
    rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp]
    refine congrArg SSet.yonedaEquiv.symm ?_
    rw [SSet.δ_naturality_apply, ← SSet.yonedaEquiv_comp, pullback.lift_fst,
      Equiv.apply_symm_apply, hw]
  exact SSet.π₀.sound (SSet.Edge.mk (SSet.yonedaEquiv γ) (key 1 z h₁) (key 0 z' h₀))

/-- Components of the fibre are joined by edges of the total space over the base point. -/
theorem exists_edge_over_of_π₀_mk_eq {z z' : (pullback p x) _⦋0⦌}
    (h : SSet.π₀.mk z = SSet.π₀.mk z') :
    ∃ c : E _⦋1⦌, E.δ 1 c = (pullback.fst p x).app _ z ∧ E.δ 0 c = (pullback.fst p x).app _ z' ∧
      p.app _ c = K.σ 0 (SSet.yonedaEquiv x) := by
  have := kanComplex_stdSimplex_zero.{u}
  have : Fibration (pullback.snd p x) := fibration_of_isPullback (IsPullback.of_hasPullback p x)
  have : SSet.KanComplex (pullback p x) :=
    CobordismProgram.kanComplex_of_fibration (pullback.snd p x)
  obtain ⟨e⟩ := nonempty_edge_of_π₀_mk_eq _ h
  refine ⟨(pullback.fst p x).app _ e.edge, ?_, ?_, ?_⟩
  · rw [← SSet.δ_naturality_apply, e.src_eq]
  · rw [← SSet.δ_naturality_apply, e.tgt_eq]
  · have h₁ := congrArg (fun m : pullback p x ⟶ K => m.app _ e.edge)
      (pullback.condition (f := p) (g := x))
    refine h₁.trans ((congrArg (x.app (op ⦋1⦌)) (SSet.yonedaEquiv.symm.injective
      (SSet.stdSimplex.isTerminalObj₀.hom_ext _ (SSet.yonedaEquiv.symm
        ((Δ[0] : SSet.{u}).σ 0 (SSet.yonedaEquiv (𝟙 Δ[0]))))))).trans ?_)
    exact (SSet.σ_naturality_apply x 0 _).trans (congrArg (K.σ 0)
      ((SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv (Category.id_comp x))))

/-- **Components of the fibres correspond along an edge of the base**: `T` sends the component of
`z` to that of `z'` whenever an edge over the given one goes from `z` to `z'`. -/
theorem exists_fibreTransport (g : SSet.Edge (SSet.yonedaEquiv x) (SSet.yonedaEquiv x')) :
    ∃ T : SSet.π₀ (pullback p x) ≃ SSet.π₀ (pullback p x'),
      ∀ (z : (pullback p x) _⦋0⦌) (z' : (pullback p x') _⦋0⦌) (a : E _⦋1⦌),
        E.δ 1 a = (pullback.fst p x).app _ z → E.δ 0 a = (pullback.fst p x').app _ z' →
          p.app _ a = g.edge → T (SSet.π₀.mk z) = SSet.π₀.mk z' := by
  let R : (pullback p x) _⦋0⦌ → (pullback p x') _⦋0⦌ → Prop := fun z z' =>
    ∃ a : E _⦋1⦌, E.δ 1 a = (pullback.fst p x).app _ z ∧
      E.δ 0 a = (pullback.fst p x').app _ z' ∧ p.app _ a = g.edge
  have hex : ∀ z, ∃ z', R z z' := fun z => by
    obtain ⟨a, ha, hp⟩ := FusionFieldTheory.exists_edge_lift p g.edge _
      ((app_fst_fibre p z).trans g.src_eq.symm)
    have h₀ : p.app _ (E.δ 0 a) = SSet.yonedaEquiv x' :=
      (SSet.δ_naturality_apply p 0 a).trans ((congrArg (K.δ 0) hp).trans g.tgt_eq)
    refine ⟨SSet.yonedaEquiv (pullback.lift (SSet.yonedaEquiv.symm (E.δ 0 a)) (𝟙 _) ?_), a, ha,
      ?_, hp⟩
    · rw [SSet.yonedaEquiv_symm_comp, h₀, Equiv.symm_apply_apply, Category.id_comp]
    · rw [← SSet.yonedaEquiv_comp, pullback.lift_fst, Equiv.apply_symm_apply]
  have hex' : ∀ z', ∃ z, R z z' := fun z' => by
    obtain ⟨a, ha, hp⟩ := exists_edge_lift_of_target p g.edge _
      ((app_fst_fibre p z').trans g.tgt_eq.symm)
    have h₁ : p.app _ (E.δ 1 a) = SSet.yonedaEquiv x :=
      (SSet.δ_naturality_apply p 1 a).trans ((congrArg (K.δ 1) hp).trans g.src_eq)
    refine ⟨SSet.yonedaEquiv (pullback.lift (SSet.yonedaEquiv.symm (E.δ 1 a)) (𝟙 _) ?_), a, ?_,
      ha, hp⟩
    · rw [SSet.yonedaEquiv_symm_comp, h₁, Equiv.symm_apply_apply, Category.id_comp]
    · rw [← SSet.yonedaEquiv_comp, pullback.lift_fst, Equiv.apply_symm_apply]
  have hfun : ∀ z w z' w', R z z' → R w w' → SSet.π₀.mk z = SSet.π₀.mk w →
      SSet.π₀.mk z' = SSet.π₀.mk w' := by
    rintro z w z' w' ⟨a, ha₁, ha₀, ha⟩ ⟨b, hb₁, hb₀, hb⟩ h
    obtain ⟨c, hc₁, hc₀, hc⟩ := exists_edge_over_of_π₀_mk_eq p h
    -- the second edge, moved to the start of the first
    obtain ⟨y, hy, hyp⟩ := FusionFieldTheory.exists_horn_filler_over (n := 0) p 1
      (K.σ 0 g.edge) ![b, b, c]
      (fun j hj => by
        fin_cases j
        · exact hb.trans (SSet.δ_comp_σ_self_apply 0 _).symm
        · exact absurd rfl hj
        · refine hc.trans (Eq.trans ?_
            (SSet.δ_comp_σ_of_gt_apply (i := 1) (j := 0) (by decide) _).symm)
          exact congrArg (K.σ 0) g.src_eq.symm)
      (fun j k hjk hj hk => by
        fin_cases j <;> fin_cases k <;> simp at hjk hj hk
        exact hb₁.trans hc₀.symm)
    have d₁ : E.δ 1 (E.δ 1 y) = E.δ 1 a :=
      ((SSet.δ_comp_δ_apply (i := 1) (j := 1) le_rfl y).symm.trans
        ((congrArg (E.δ 1) (hy 2 (by decide))).trans hc₁)).trans ha₁.symm
    have d₀ : E.δ 0 (E.δ 1 y) = E.δ 0 b :=
      (SSet.δ_comp_δ_apply (i := 0) (j := 0) le_rfl y).trans
        (congrArg (E.δ 0) (hy 0 (by decide)))
    have dp : p.app _ (E.δ 1 y) = g.edge :=
      (SSet.δ_naturality_apply p 1 y).trans ((congrArg (K.δ 1) hyp).trans
        (SSet.δ_comp_σ_succ_apply 0 _))
    obtain ⟨e, he₁, he₀, hep⟩ := exists_edge_between_targets p d₁.symm (ha.trans dp.symm)
    exact π₀_mk_eq_of_edge_over p (he₁.trans ha₀) (he₀.trans (d₀.trans hb₀))
      (hep.trans (congrArg (K.σ 0) ((congrArg (K.δ 0) ha).trans g.tgt_eq)))
  have hinj : ∀ z w z' w', R z z' → R w w' → SSet.π₀.mk z' = SSet.π₀.mk w' →
      SSet.π₀.mk z = SSet.π₀.mk w := by
    rintro z w z' w' ⟨a, ha₁, ha₀, ha⟩ ⟨b, hb₁, hb₀, hb⟩ h
    obtain ⟨c, hc₁, hc₀, hc⟩ := exists_edge_over_of_π₀_mk_eq p h
    -- the first edge, moved to the end of the second
    obtain ⟨y, hy, hyp⟩ := FusionFieldTheory.exists_horn_filler_over (n := 0) p 1
      (K.σ 1 g.edge) ![c, c, a]
      (fun j hj => by
        fin_cases j
        · refine hc.trans (Eq.trans ?_
            (SSet.δ_comp_σ_of_le_apply (i := 0) (j := 0) le_rfl _).symm)
          exact congrArg (K.σ 0) g.tgt_eq.symm
        · exact absurd rfl hj
        · exact ha.trans (SSet.δ_comp_σ_succ_apply 1 _).symm)
      (fun j k hjk hj hk => by
        fin_cases j <;> fin_cases k <;> simp at hjk hj hk
        exact hc₁.trans ha₀.symm)
    have d₀ : E.δ 0 (E.δ 1 y) = E.δ 0 b :=
      ((SSet.δ_comp_δ_apply (i := 0) (j := 0) le_rfl y).trans
        ((congrArg (E.δ 0) (hy 0 (by decide))).trans hc₀)).trans hb₀.symm
    have d₁ : E.δ 1 (E.δ 1 y) = E.δ 1 a :=
      (SSet.δ_comp_δ_apply (i := 1) (j := 1) le_rfl y).symm.trans
        (congrArg (E.δ 1) (hy 2 (by decide)))
    have dp : p.app _ (E.δ 1 y) = g.edge :=
      (SSet.δ_naturality_apply p 1 y).trans ((congrArg (K.δ 1) hyp).trans
        (SSet.δ_comp_σ_self_apply 1 _))
    obtain ⟨e, he₁, he₀, hep⟩ := exists_edge_between_sources p d₀ (dp.trans hb.symm)
    exact π₀_mk_eq_of_edge_over p (he₁.trans (d₁.trans ha₁)) (he₀.trans hb₁)
      (hep.trans (congrArg (K.σ 0) ((congrArg (K.δ 1) dp).trans g.src_eq)))
  choose F hF using hex
  let T₀ : SSet.π₀ (pullback p x) → SSet.π₀ (pullback p x') :=
    SSet.π₀.lift (fun z => SSet.π₀.mk (F z)) fun z w e =>
      hfun z w _ _ (hF z) (hF w) (SSet.π₀.sound e)
  have hT₀ : ∀ z z', R z z' → T₀ (SSet.π₀.mk z) = SSet.π₀.mk z' := fun z z' h =>
    (SSet.π₀.lift_mk _ _ _).trans (hfun z z _ _ (hF z) h rfl)
  have hbij : Function.Bijective T₀ := by
    refine ⟨fun c d h => ?_, fun c => ?_⟩
    · obtain ⟨z, rfl⟩ := SSet.π₀.mk_surjective c
      obtain ⟨w, rfl⟩ := SSet.π₀.mk_surjective d
      rw [hT₀ z _ (hF z), hT₀ w _ (hF w)] at h
      exact hinj z w _ _ (hF z) (hF w) h
    · obtain ⟨z', rfl⟩ := SSet.π₀.mk_surjective c
      obtain ⟨z, hz⟩ := hex' z'
      exact ⟨SSet.π₀.mk z, hT₀ z z' hz⟩
  exact ⟨Equiv.ofBijective T₀ hbij, fun z z' a h₁ h₀ hp => hT₀ z z' ⟨a, h₁, h₀, hp⟩⟩

end HigherCat
