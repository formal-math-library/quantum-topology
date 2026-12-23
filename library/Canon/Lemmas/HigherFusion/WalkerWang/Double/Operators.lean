import Canon.Lemmas.HigherFusion.WalkerWang.Double.Configurations
import Canon.Lemmas.HigherFusion.WalkerWang.Double.Steps

/-!
# String operators in the doubled graph

Between configurations that agree away from the inner edges and outside `U`, the string operators
of the selected curves on the doubled graph have the entries of the string operators on the
graph, and neither leads out of these configurations.

## Main definitions

* `HigherFusion.WalkerWang.loopEntries`, `HigherFusion.WalkerWang.plaquetteEntries`: the matrices
  of `B_p^s` and of `B_p`.

## Main results

* `HigherFusion.WalkerWang.loopEntries_liftConfig`: the entries agree.
* `HigherFusion.WalkerWang.agreesAway_of_loopEntries_ne_zero` and
  `HigherFusion.WalkerWang.exists_eq_liftConfig_of_loopEntries_ne_zero`: the configurations are
  kept.
-/

open CombinatorialMapB FusionTheory LatticeConjectures

set_option synthInstance.maxSize 1024

namespace HigherFusion.WalkerWang

universe u

variable {M D : Type u} [Fintype M] [DecidableEq M] {V E F : Type*}
  [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {Γ : CombinatorialMapB D V E F} {P : Type*} (L : PlaquetteCurves Γ P) (T : FusionTheory M)
  (B : T.Braiding) (b : {dir : E → D // Γ.IsBranching dir})

/-- The matrix of `B_p^s`. -/
noncomputable def loopEntries (p : P) (s : M) :
    Matrix ((x : E ⊕ V) → T.SiteBasis Γ x) ((x : E ⊕ V) → T.SiteBasis Γ x) ℂ :=
  (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm (L.loopOp T B b p s)

/-- The matrix of `B_p`. -/
noncomputable def plaquetteEntries (p : P) :
    Matrix ((x : E ⊕ V) → T.SiteBasis Γ x) ((x : E ⊕ V) → T.SiteBasis Γ x) ℂ :=
  (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm (L.plaquetteOp T B b p)

/-- An entry of `B_p` in those of the `B_p^s`. -/
theorem plaquetteEntries_apply (p : P) (c' c : (x : E ⊕ V) → T.SiteBasis Γ x) :
    plaquetteEntries L T B b p c' c =
      ((∑ s : M, T.qdim s * T.qdim s : ℝ) : ℂ)⁻¹ *
        ∑ s : M, (T.qdim s : ℂ) * loopEntries L T B b p s c' c := by
  simp [plaquetteEntries, loopEntries, PlaquetteCurves.plaquetteOp, map_sum, map_smul,
    Matrix.sum_apply]

/-- Where some entry of `B_p` is non-zero, so is that of some `B_p^s`. -/
theorem exists_loopEntries_ne_zero {p : P} {c' c : (x : E ⊕ V) → T.SiteBasis Γ x}
    (h : plaquetteEntries L T B b p c' c ≠ 0) : ∃ s, loopEntries L T B b p s c' c ≠ 0 := by
  by_contra hn
  push Not at hn
  exact h (by simp [plaquetteEntries_apply, hn])

/-- A non-zero entry of `B_p^s` changes only the edges and vertices of the curve. -/
theorem agree_of_loopEntries_ne_zero {p : P} {s : M} {c' c : (x : E ⊕ V) → T.SiteBasis Γ x}
    (h : loopEntries L T B b p s c' c ≠ 0) :
    (∀ e, (∀ x ∈ L.loop p, x.2.1 = false → Γ.edge x.1 ≠ e) →
        T.dartLabel Γ c' (b.1 e) = T.dartLabel Γ c (b.1 e)) ∧
      ∀ v, v ∉ L.plaquetteVertices p → c' (Sum.inr v) = c (Sum.inr v) := by
  by_contra hn
  simp only [loopEntries, PlaquetteCurves.loopOp, StarAlgEquiv.symm_apply_apply,
    Matrix.of_apply, if_neg hn, ne_eq, not_true_eq_false] at h

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [DecidableEq D] in
/-- The label at the tail of an edge fixes the labels of both darts. -/
theorem dartLabel_eq_of_dir {c c' : (x : E ⊕ V) → T.SiteBasis Γ x} (d : D)
    (h : T.dartLabel Γ c' (b.1 (Γ.edge d)) = T.dartLabel Γ c (b.1 (Γ.edge d))) :
    T.dartLabel Γ c' d = T.dartLabel Γ c d := by
  rcases eq_dir_or_eq_flip_dir b d with hd | ⟨-, hd⟩
  · rwa [hd] at h
  · rw [← hd, dartLabel_flip, dartLabel_flip, h]

variable {L b} {Pr : P → Prop} {U : Finset V} (hU : ∀ r, Pr r → L.plaquetteVertices r ⊆ U)
include hU

omit [Fintype V] [Fintype E] [DecidableEq E] in
/-- The edge of a new point on a middle is the copy of the old edge. -/
theorem doubled_edge_of_mid {x : DoubledSidePoint L Pr b U} (hx : x.2.1 = false) :
    (doubled b U L.trivalent).edge x.1 = (Γ.edge (doubledPoint hU x).1, false) ∧
      Inner b U (Γ.edge (doubledPoint hU x).1) := by
  have hi : Inner b U (Γ.edge (doubledPoint hU x).1) := inner_of_selected hU
    (selected_doubledPoint hU x) ((doubledPoint_spec hU x).2.1.symm.trans hx)
  rw [(doubledPoint_spec hU x).1]
  exact ⟨by simp [doubled, doubleEdge, hi], hi⟩

omit [Fintype V] [Fintype E] [DecidableEq E] in
/-- An edge that is not inner is off every selected curve. -/
theorem edge_ne_of_not_inner {r : P} (hr : Pr r) {e : E} (he : ¬ Inner b U e) :
    ∀ x ∈ L.loop r, x.2.1 = false → Γ.edge x.1 ≠ e := by
  intro x hx hm h
  exact he (h ▸ inner_of_selected hU ⟨r, hr, Or.inl hx⟩ hm)

/-- A string operator of a selected curve keeps what lies away from `U`. -/
theorem agreesAway_of_loopEntries_ne_zero {r : P} (hr : Pr r) {s : M}
    {c₀ c c' : (x : E ⊕ V) → T.SiteBasis Γ x} (hc : AgreesAway b U c₀ c)
    (h : loopEntries L T B b r s c' c ≠ 0) : AgreesAway b U c₀ c' := by
  obtain ⟨he, hv⟩ := agree_of_loopEntries_ne_zero L T B b h
  exact ⟨fun d hd => (dartLabel_eq_of_dir T b d
      (he _ (edge_ne_of_not_inner hU hr hd))).trans (hc.1 d hd),
    fun v hv' => (hv v fun h => hv' (hU r hr h)).trans (hc.2 v hv')⟩

/-- From the image of such a configuration a string operator of a selected curve leads only to
such images. -/
theorem exists_eq_liftConfig_of_loopEntries_ne_zero (r : {r // Pr r}) {s : M}
    {c₀ c : (x : E ⊕ V) → T.SiteBasis Γ x}
    {w : (x : (E × Bool) ⊕ (V × Bool)) → T.SiteBasis (doubled b U L.trivalent) x}
    (h : loopEntries (doubledCurves b hU) T B (doubledBranching b U L.trivalent) r s w
      (liftConfig b U L.trivalent c₀ c) ≠ 0) :
    ∃ c', AgreesAway b U c₀ c' ∧ liftConfig b U L.trivalent c₀ c' = w := by
  obtain ⟨he, hv⟩ := agree_of_loopEntries_ne_zero _ T B _ h
  have hflip : ∀ d, (if Inner b U (Γ.edge d) then
        T.dartLabel (doubled b U L.trivalent) w (Γ.flip d, false)
      else T.dartLabel Γ c₀ (Γ.flip d)) =
      T.dual (if Inner b U (Γ.edge d) then
        T.dartLabel (doubled b U L.trivalent) w (d, false)
      else T.dartLabel Γ c₀ d) := fun d => by
    by_cases hd : Inner b U (Γ.edge d)
    · rw [if_pos hd, if_pos hd, ← dartLabel_flip]
      congr 1
      simp [doubled, doubleFlip_apply, hd]
    · rw [if_neg hd, if_neg hd, dartLabel_flip]
  let c' : (x : E ⊕ V) → T.SiteBasis Γ x := fun x => match x with
    | Sum.inl e => ⟨fun d => if Inner b U e then
          T.dartLabel (doubled b U L.trivalent) w (d.1, false)
        else T.dartLabel Γ c₀ d.1, fun d => by
          obtain ⟨d, rfl⟩ := d
          exact hflip d⟩
    | Sum.inr v => if v ∈ U then w (Sum.inr (v, false)) else c₀ (Sum.inr v)
  refine ⟨c', ⟨fun d hd => if_neg hd, fun v hv => if_neg hv⟩, ?_⟩
  refine config_ext (fun x => ?_) fun x => ?_
  · obtain ⟨d, t⟩ := x
    rw [dartLabel_liftConfig]
    by_cases hd : t = false ∧ Inner b U (Γ.edge d)
    · obtain ⟨rfl, hd⟩ := hd
      simp only [liftLabel, if_pos hd]
      exact if_pos hd
    · have hkeep := dartLabel_eq_of_dir T (doubledBranching b U L.trivalent) (d, t)
        (he _ fun x _ hm hx' => by
          obtain ⟨e₁, e₂⟩ := doubled_edge_of_mid hU hm
          rw [e₁] at hx'
          obtain ⟨h1, h2⟩ := Prod.mk.inj hx'
          rw [h1] at e₂
          rw [if_pos e₂] at h2
          exact hd ⟨h2.symm, e₂⟩)
      rw [hkeep, dartLabel_liftConfig]
      cases t
      · simp only [liftLabel, if_neg fun h => hd ⟨rfl, h⟩]
      · rfl
  · obtain ⟨v, t⟩ := x
    by_cases hv' : t = false ∧ v ∈ U
    · obtain ⟨rfl, hv'⟩ := hv'
      exact ((if_pos hv').trans (if_neg Bool.false_ne_true)).trans (if_pos hv')
    · rw [hv (v, t) fun hm => hv' ⟨((mem_plaquetteVertices_doubledCurves hU r _).1 hm).2,
        hU r.1 r.2 ((mem_plaquetteVertices_doubledCurves hU r _).1 hm).1⟩]
      by_cases hm : v ∈ U
      · cases t
        · exact absurd ⟨rfl, hm⟩ hv'
        · exact (if_pos hm).trans ((if_pos rfl).trans ((if_pos hm).trans (if_pos rfl)).symm)
      · exact (if_neg hm).trans (if_neg hm).symm

omit [Fintype V] [Fintype E] [DecidableEq E] in
/-- Configurations with the same labels away from a curve do so in the doubled graph. -/
theorem dartLabel_liftConfig_dir_iff (r : {r // Pr r})
    {c₀ c c' : (x : E ⊕ V) → T.SiteBasis Γ x} (hc : AgreesAway b U c₀ c)
    (hc' : AgreesAway b U c₀ c') :
    (∀ e, (∀ x ∈ (doubledCurves b hU).loop r, x.2.1 = false →
          (doubled b U L.trivalent).edge x.1 ≠ e) →
        T.dartLabel (doubled b U L.trivalent) (liftConfig b U L.trivalent c₀ c')
            ((doubledBranching b U L.trivalent).1 e) =
          T.dartLabel (doubled b U L.trivalent) (liftConfig b U L.trivalent c₀ c)
            ((doubledBranching b U L.trivalent).1 e)) ↔
      ∀ e, (∀ x ∈ L.loop r.1, x.2.1 = false → Γ.edge x.1 ≠ e) →
        T.dartLabel Γ c' (b.1 e) = T.dartLabel Γ c (b.1 e) := by
  constructor
  · intro h e he
    by_cases hi : Inner b U e
    · have h1 : (doubledBranching b U L.trivalent).1 (e, false) = (b.1 e, false) := rfl
      have := h (e, false) fun x hx hm hx' => by
        rw [(doubled_edge_of_mid hU hm).1] at hx'
        exact he (doubledPoint hU x)
          (map_loop_doubledCurves (b := b) hU r ▸ List.mem_map_of_mem hx)
          ((doubledPoint_spec hU x).2.1.symm.trans hm) (Prod.mk.inj hx').1
      simpa [dartLabel_liftConfig, h1, liftLabel, b.2.1, hi] using this
    · have hi' : ¬ Inner b U (Γ.edge (b.1 e)) := by rwa [b.2.1]
      rw [hc.1 _ hi', hc'.1 _ hi']
  · rintro h ⟨e, t⟩ he
    rw [dartLabel_liftConfig, dartLabel_liftConfig]
    cases t
    · change liftLabel b U c₀ c' (b.1 e, false) = liftLabel b U c₀ c (b.1 e, false)
      by_cases hi : Inner b U e
      · simp only [liftLabel, b.2.1, hi, if_true]
        refine h e fun x hx hm hxe => ?_
        rw [← map_loop_doubledCurves (b := b) hU r] at hx
        obtain ⟨x', hx', rfl⟩ := List.mem_map.1 hx
        have hm' := (doubledPoint_spec hU x').2.1.trans hm
        exact he x' hx' hm' (((doubled_edge_of_mid hU hm').1).trans (Prod.ext hxe rfl))
      · simp only [liftLabel, b.2.1, hi, if_false]
    · rfl

omit [Fintype V] [Fintype E] [DecidableEq E] in
/-- Configurations with the same states away from a curve do so in the doubled graph. -/
theorem liftConfig_vertex_iff (r : {r // Pr r})
    {c₀ c c' : (x : E ⊕ V) → T.SiteBasis Γ x} (hc : AgreesAway b U c₀ c)
    (hc' : AgreesAway b U c₀ c') :
    (∀ v, v ∉ (doubledCurves b hU).plaquetteVertices r →
        liftConfig b U L.trivalent c₀ c' (Sum.inr v) =
          liftConfig b U L.trivalent c₀ c (Sum.inr v)) ↔
      ∀ v, v ∉ L.plaquetteVertices r.1 → c' (Sum.inr v) = c (Sum.inr v) := by
  constructor
  · intro h v hv
    by_cases hm : v ∈ U
    · have := h (v, false) fun h' =>
        hv ((mem_plaquetteVertices_doubledCurves hU r _).1 h').1
      simp only [liftConfig, hm, Bool.false_eq_true] at this
      exact this
    · rw [hc.2 v hm, hc'.2 v hm]
  · rintro h ⟨v, t⟩ hv
    cases t
    · by_cases hm : v ∈ U
      · simp only [liftConfig, hm, Bool.false_eq_true]
        exact h v fun h' => hv ((mem_plaquetteVertices_doubledCurves hU r _).2 ⟨h', rfl⟩)
      · exact (if_neg hm).trans (if_neg hm).symm
    · rfl

omit [Fintype V] [Fintype E] [DecidableEq E] in
/-- The states of a selected curve in the doubled graph are the old ones. -/
theorem forall_isStateAt_liftConfig_iff (r : {r // Pr r})
    {c₀ c : (x : E ⊕ V) → T.SiteBasis Γ x} (hc : AgreesAway b U c₀ c)
    (X : (doubledCurves b hU).plaquetteVertices r → Σ a b c, T.V a b c) :
    (∀ (w : (doubledCurves b hU).plaquetteVertices r) (d : D × Bool),
        (doubled b U L.trivalent).vert d = w →
        (doubled b U L.trivalent).IsRoot (doubledBranching b U L.trivalent).1 d →
        T.IsStateAt (doubled b U L.trivalent) (doubledBranching b U L.trivalent).1
          (liftConfig b U L.trivalent c₀ c) d (X w)) ↔
      ∀ (v : L.plaquetteVertices r.1) (d : D), Γ.vert d = v → Γ.IsRoot b.1 d →
        T.IsStateAt Γ b.1 c d (X (frontVertexEquiv hU r v)) := by
  refine (frontVertexEquiv hU r).surjective.forall.trans (forall_congr' fun v => ?_)
  have hv : v.1 ∈ U := hU r.1 r.2 v.2
  constructor
  · intro h d hd hr
    refine (isStateAt_liftConfig_iff L.trivalent hc (hd ▸ hv) _).1 (h (d, false) ?_ ?_)
    · exact Prod.ext hd rfl
    · exact (doubled_isRoot_iff L.trivalent d false).2 hr
  · rintro h ⟨d, t⟩ hd hr
    have hd1 : Γ.vert d = v.1 := congrArg Prod.fst hd
    have ht : t = false := congrArg Prod.snd hd
    subst ht
    exact (isStateAt_liftConfig_iff L.trivalent hc (hd1 ▸ hv) _).2
      (h d hd1 ((doubled_isRoot_iff L.trivalent d false).1 hr))

/-- **The entries of the string operators agree.** -/
theorem loopEntries_liftConfig (r : {r // Pr r}) (s : M)
    {c₀ c c' : (x : E ⊕ V) → T.SiteBasis Γ x} (hc : AgreesAway b U c₀ c)
    (hc' : AgreesAway b U c₀ c') :
    loopEntries (doubledCurves b hU) T B (doubledBranching b U L.trivalent) r s
        (liftConfig b U L.trivalent c₀ c') (liftConfig b U L.trivalent c₀ c) =
      loopEntries L T B b r.1 s c' c := by
  simp only [loopEntries, PlaquetteCurves.loopOp, StarAlgEquiv.symm_apply_apply, Matrix.of_apply]
  have hs : ((doubledCurves b hU).start r).2.1 = false := (doubledCurves b hU).start_mid r
  obtain ⟨e₁, e₂⟩ := doubled_edge_of_mid hU hs
  rw [doubledPoint_start (b := b) hU r] at e₁ e₂
  have hlab : ∀ {a : (x : E ⊕ V) → T.SiteBasis Γ x}, AgreesAway b U c₀ a →
      T.dartLabel (doubled b U L.trivalent) (liftConfig b U L.trivalent c₀ a)
        ((doubledBranching b U L.trivalent).1
          ((doubled b U L.trivalent).edge ((doubledCurves b hU).start r).1)) =
      T.dartLabel Γ a (b.1 (Γ.edge (L.start r.1).1)) := fun {a} _ => by
    rw [e₁, dartLabel_liftConfig]
    change liftLabel b U c₀ a (b.1 (Γ.edge (L.start r.1).1), false) = _
    simp only [liftLabel, b.2.1, e₂, if_true]
  have hout : ((doubledBranching b U L.trivalent).1
        ((doubled b U L.trivalent).edge ((doubledCurves b hU).start r).1) =
          ((doubledCurves b hU).start r).1) ↔
      b.1 (Γ.edge (L.start r.1).1) = (L.start r.1).1 := by
    rw [doubledBranching_dir_iff hU, doubledPoint_start]
  refine if_congr (and_congr (dartLabel_liftConfig_dir_iff T hU r hc hc')
    (liftConfig_vertex_iff T hU r hc hc')) ?_ rfl
  rw [hlab hc, hlab hc', decide_eq_decide.2 hout]
  refine Fintype.sum_equiv (Equiv.arrowCongr (frontVertexEquiv hU r).symm (Equiv.refl _)) _ _
    fun X' => Fintype.sum_equiv (Equiv.arrowCongr (frontVertexEquiv hU r).symm (Equiv.refl _)) _ _
      fun X => if_congr ?_ ?_ rfl
  · refine ⟨fun h v d h1 h2 => ⟨?_, ?_⟩, fun h w d h1 h2 => ⟨?_, ?_⟩⟩
    · exact (forall_isStateAt_liftConfig_iff T hU r hc' X').1
        (fun w d h1 h2 => (h w d h1 h2).1) v d h1 h2
    · exact (forall_isStateAt_liftConfig_iff T hU r hc X).1
        (fun w d h1 h2 => (h w d h1 h2).2) v d h1 h2
    · exact (forall_isStateAt_liftConfig_iff T hU r hc' X').2
        (fun v d h1 h2 => (h v d h1 h2).1) w d h1 h2
    · exact (forall_isStateAt_liftConfig_iff T hU r hc X).2
        (fun v d h1 h2 => (h v d h1 h2).2) w d h1 h2
  · simp only [transferMatrix_doubledCurves, Matrix.submatrix_apply, frontStateEquiv_apply]
    rfl

/-- The entries of the plaquette operators agree. -/
theorem plaquetteEntries_liftConfig (r : {r // Pr r})
    {c₀ c c' : (x : E ⊕ V) → T.SiteBasis Γ x} (hc : AgreesAway b U c₀ c)
    (hc' : AgreesAway b U c₀ c') :
    plaquetteEntries (doubledCurves b hU) T B (doubledBranching b U L.trivalent) r
        (liftConfig b U L.trivalent c₀ c') (liftConfig b U L.trivalent c₀ c) =
      plaquetteEntries L T B b r.1 c' c := by
  simp only [plaquetteEntries_apply, loopEntries_liftConfig T B hU r _ hc hc']

/-- The products of two plaquette operators agree on such configurations. -/
theorem plaquetteEntries_mul_liftConfig (r r' : {r // Pr r})
    {c₀ c a : (x : E ⊕ V) → T.SiteBasis Γ x} (hc : AgreesAway b U c₀ c)
    (ha : AgreesAway b U c₀ a) :
    (plaquetteEntries (doubledCurves b hU) T B (doubledBranching b U L.trivalent) r *
        plaquetteEntries (doubledCurves b hU) T B (doubledBranching b U L.trivalent) r')
        (liftConfig b U L.trivalent c₀ a) (liftConfig b U L.trivalent c₀ c) =
      (plaquetteEntries L T B b r.1 * plaquetteEntries L T B b r'.1) a c := by
  classical
  simp only [Matrix.mul_apply]
  refine (Finset.sum_bij_ne_zero (fun a' _ _ => liftConfig b U L.trivalent c₀ a')
    (fun _ _ _ => Finset.mem_univ _) ?_ ?_ ?_).symm
  · intro a₁ _ h₁ a₂ _ h₂ he
    obtain ⟨s₁, hs₁⟩ := exists_loopEntries_ne_zero L T B b (right_ne_zero_of_mul h₁)
    obtain ⟨s₂, hs₂⟩ := exists_loopEntries_ne_zero L T B b (right_ne_zero_of_mul h₂)
    exact liftConfig_injective L.trivalent
      (agreesAway_of_loopEntries_ne_zero T B hU r'.2 hc hs₁)
      (agreesAway_of_loopEntries_ne_zero T B hU r'.2 hc hs₂) he
  · intro w _ hw
    obtain ⟨s, hs⟩ := exists_loopEntries_ne_zero _ T B _ (right_ne_zero_of_mul hw)
    obtain ⟨a', ha', rfl⟩ := exists_eq_liftConfig_of_loopEntries_ne_zero T B hU r' hs
    rw [plaquetteEntries_liftConfig T B hU r ha' ha,
      plaquetteEntries_liftConfig T B hU r' hc ha'] at hw
    exact ⟨a', Finset.mem_univ _, hw, rfl⟩
  · intro a' _ h
    obtain ⟨s, hs⟩ := exists_loopEntries_ne_zero L T B b (right_ne_zero_of_mul h)
    have ha' := agreesAway_of_loopEntries_ne_zero T B hU r'.2 hc hs
    rw [plaquetteEntries_liftConfig T B hU r ha' ha,
      plaquetteEntries_liftConfig T B hU r' hc ha']

/-- A product of two selected plaquette operators keeps what lies away from `U`. -/
theorem agreesAway_of_mul_ne_zero (r r' : {r // Pr r})
    {c₀ c a : (x : E ⊕ V) → T.SiteBasis Γ x} (hc : AgreesAway b U c₀ c)
    (h : (plaquetteEntries L T B b r.1 * plaquetteEntries L T B b r'.1) a c ≠ 0) :
    AgreesAway b U c₀ a := by
  rw [Matrix.mul_apply] at h
  obtain ⟨a', -, ha'⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨s, hs⟩ := exists_loopEntries_ne_zero L T B b (right_ne_zero_of_mul ha')
  obtain ⟨t, ht⟩ := exists_loopEntries_ne_zero L T B b (left_ne_zero_of_mul ha')
  exact agreesAway_of_loopEntries_ne_zero T B hU r.2
    (agreesAway_of_loopEntries_ne_zero T B hU r'.2 hc hs) ht

end HigherFusion.WalkerWang
