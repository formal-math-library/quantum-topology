import Canon.LatticeConjectures.WalkerWang
import Canon.Lemmas.LatticeConjectures.WalkerWang.Doubling.Configurations
import Canon.Lemmas.LatticeConjectures.WalkerWang.Doubling.Curves

/-!
# Plaquette operators on two copies of a graph with cut edges

The string operator of a curve that runs along no cut edge has, between two images of
configurations, the entry that it has between the configurations: all its steps happen at
vertices of the first copy, which look like those of the graph.

## Main results

* `LatticeConjectures.Doubling.loopOp_lift`: the entries of the string operators.
* `LatticeConjectures.Doubling.plaquetteOp_lift`: the entries of the plaquette operators.
* `LatticeConjectures.Doubling.conditions_of_plaquetteOp_ne_zero`: where they can be non-zero.
-/

-- the steps act on states and pairs of junctions, whose types need a larger search for instances
set_option synthInstance.maxSize 1024

open CombinatorialMapB FusionTheory

namespace LatticeConjectures.Doubling

universe u

variable {M D : Type u} [Fintype M] [DecidableEq M] {V E F : Type*}
  [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {T : FusionTheory M} {Γ : CombinatorialMapB D V E F} {P : Type*}

/-- The matrix of an operator on the configurations. -/
noncomputable abbrev entries (A : EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x) →L[ℂ]
      EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x)) :
    Matrix ((x : E ⊕ V) → T.SiteBasis Γ x) ((x : E ⊕ V) → T.SiteBasis Γ x) ℂ :=
  (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm A

variable (L : PlaquetteCurves Γ P) (B : T.Braiding) (b : {dir : E → D // Γ.IsBranching dir})

/-- A string operator keeps the labels off its curve and the sites away from it, and needs
admissibility at the vertices of its curve. -/
theorem conditions_of_loopOp_ne_zero {p : P} {s : M}
    {c' c : (x : E ⊕ V) → T.SiteBasis Γ x} (h : entries (L.loopOp T B b p s) c' c ≠ 0) :
    (∀ e, (∀ x ∈ L.loop p, x.2.1 = false → Γ.edge x.1 ≠ e) →
        T.dartLabel Γ c' (b.1 e) = T.dartLabel Γ c (b.1 e)) ∧
      (∀ v, v ∉ L.plaquetteVertices p → c' (Sum.inr v) = c (Sum.inr v)) ∧
      ∀ v ∈ L.plaquetteVertices p, T.IsAdmissibleAt Γ b.1 c v := by
  rw [entries, PlaquetteCurves.loopOp, StarAlgEquiv.symm_apply_apply, Matrix.of_apply] at h
  obtain ⟨⟨he, hv⟩, h⟩ := ite_ne_right_iff.1 h
  refine ⟨he, hv, fun v hvp r hr hroot => ?_⟩
  obtain ⟨X', -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨X, -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨hX, -⟩ := ite_ne_right_iff.1 h
  rcases hroot with hroot | hroot
  · exact ⟨_, (hX ⟨v, hvp⟩ r hr hroot).2⟩
  · obtain ⟨r', ⟨hr', hroot'⟩, -⟩ := b.2.existsUnique_isRoot L.trivalent v
    exact absurd hroot' (hroot r' hr')

/-- A plaquette operator keeps the labels off its curve and the sites away from it, and needs
admissibility at the vertices of its curve. -/
theorem conditions_of_plaquetteOp_ne_zero {p : P} {c' c : (x : E ⊕ V) → T.SiteBasis Γ x}
    (h : entries (L.plaquetteOp T B b p) c' c ≠ 0) :
    (∀ e, (∀ x ∈ L.loop p, x.2.1 = false → Γ.edge x.1 ≠ e) →
        T.dartLabel Γ c' (b.1 e) = T.dartLabel Γ c (b.1 e)) ∧
      (∀ v, v ∉ L.plaquetteVertices p → c' (Sum.inr v) = c (Sum.inr v)) ∧
      ∀ v ∈ L.plaquetteVertices p, T.IsAdmissibleAt Γ b.1 c v := by
  simp only [entries, PlaquetteCurves.plaquetteOp, map_smul, map_sum, Matrix.smul_apply,
    Matrix.sum_apply] at h
  obtain ⟨s, -, hs⟩ := Finset.exists_ne_zero_of_sum_ne_zero (smul_ne_zero_iff.1 h).2
  exact conditions_of_loopOp_ne_zero L B b (smul_ne_zero_iff.1 hs).2

variable {b} (τ : E → Bool) {U : Finset V}

/-- A step in the first copy. -/
def stepFst : LoopStep D → LoopStep (D × Bool)
  | Sum.inl (Sum.inl d) => Sum.inl (Sum.inl (d, false))
  | Sum.inl (Sum.inr (d, r)) => Sum.inl (Sum.inr ((d, false), r))
  | Sum.inr x => Sum.inr x

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
/-- A slide in the first copy is the slide. -/
theorem slideMatrix_fst (s : M) (d : D) :
    T.slideMatrix (map Γ b τ) (branch Γ b τ) s (d, false) = T.slideMatrix Γ b s d := by
  have hr : (map Γ b τ).rot (d, false) = (Γ.rot d, false) := rfl
  simp only [slideMatrix, hr, isRoot_map_iff, branch_edge_fst]

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
/-- A swing in the first copy is the swing. -/
theorem crossMatrix_fst (s : M) (d : D) (top back : Bool) :
    T.crossMatrix B (map Γ b τ) (branch Γ b τ) s (d, false) top back =
      T.crossMatrix B Γ b s d top back := by
  simp only [crossMatrix, branch_edge_fst]

variable {τ} {p : P} (hp : IsClean L τ p)
include hp

omit [Fintype E] [DecidableEq E] [Fintype V] in
/-- The vertices of a clean curve are those of the curve in the first copy. -/
theorem mem_plaquetteVertices_curves {w : V × Bool} :
    w ∈ (curves L b τ).plaquetteVertices (cleanPlaquette L b τ p) ↔
      w.2 = false ∧ w.1 ∈ L.plaquetteVertices p := by
  obtain ⟨v, i⟩ := w
  simp only [PlaquetteCurves.plaquetteVertices, List.mem_toFinset, loop_curves L b τ hp]
  constructor
  · intro h
    obtain ⟨y, hy, hyw⟩ := List.mem_map.1 h
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    obtain ⟨h1, h2⟩ := Prod.mk.inj hyw
    exact ⟨h2.symm, List.mem_map.2 ⟨x, hx, h1⟩⟩
  · rintro ⟨rfl, h⟩
    obtain ⟨x, hx, hxv⟩ := List.mem_map.1 h
    exact List.mem_map.2 ⟨_, List.mem_map_of_mem hx, Prod.ext hxv rfl⟩

/-- The vertices of a clean curve and those of the curve in the first copy. -/
def vertexEquiv : {v // v ∈ L.plaquetteVertices p} ≃
    {w // w ∈ (curves L b τ).plaquetteVertices (cleanPlaquette L b τ p)} where
  toFun v := ⟨(v.1, false), (mem_plaquetteVertices_curves L hp).2 ⟨rfl, v.2⟩⟩
  invFun w := ⟨w.1.1, ((mem_plaquetteVertices_curves L hp).1 w.2).2⟩
  left_inv _ := rfl
  right_inv w := Subtype.ext (Prod.ext rfl ((mem_plaquetteVertices_curves L hp).1 w.2).1.symm)

variable (T) in
/-- The states at the vertices of the curve with the two junctions, in the graph and in the first
copy. -/
def statesEquiv :
    ((L.plaquetteVertices p → Σ a b c, T.V a b c) ×
        ((Σ a b c, T.V a b c) × (Σ a b c, T.V a b c))) ≃
      (((curves L b τ).plaquetteVertices (cleanPlaquette L b τ p) → Σ a b c, T.V a b c) ×
        ((Σ a b c, T.V a b c) × (Σ a b c, T.V a b c))) :=
  ((vertexEquiv L hp).arrowCongr (Equiv.refl _)).prodCongr (Equiv.refl _)

omit [Fintype E] [DecidableEq E] [Fintype V] in
/-- A step of a clean curve in the first copy is the step. -/
theorem stepMatrix_curves (s : M) (st : LoopStep D) :
    (curves L b τ).stepMatrix T B (branch Γ b τ) (cleanPlaquette L b τ p) s (stepFst st) =
      Matrix.reindex (statesEquiv T L hp) (statesEquiv T L hp) (L.stepMatrix T B b p s st) := by
  classical
  ext Y' Y
  obtain ⟨X', rfl⟩ := (statesEquiv T L hp).surjective Y'
  obtain ⟨X, rfl⟩ := (statesEquiv T L hp).surjective Y
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
    Equiv.symm_apply_apply]
  have harr : ∀ f g : L.plaquetteVertices p → Σ a b c, T.V a b c,
      (vertexEquiv (b := b) L hp).arrowCongr (Equiv.refl _) f =
        (vertexEquiv (b := b) L hp).arrowCongr (Equiv.refl _) g ↔ f = g := fun f g =>
    ((vertexEquiv (b := b) L hp).arrowCongr (Equiv.refl _)).injective.eq_iff
  rcases st with (d | ⟨d, top, back⟩) | (top | ⟨down, above⟩)
  · simp only [stepFst, PlaquetteCurves.stepMatrix, Matrix.of_apply, slideMatrix_fst]
    by_cases hd : Γ.vert d ∈ L.plaquetteVertices p
    · have hd' : (map Γ b τ).vert (d, false) ∈
          (curves L b τ).plaquetteVertices (cleanPlaquette L b τ p) :=
        (mem_plaquetteVertices_curves L hp).2 ⟨rfl, hd⟩
      rw [dif_pos hd', dif_pos hd]
      refine if_congr ?_ rfl rfl
      refine and_congr ⟨fun h w hw => ?_, fun h w hw => ?_⟩ Iff.rfl
      · exact h (vertexEquiv L hp w) fun e => hw ((vertexEquiv L hp).injective e)
      · obtain ⟨w, rfl⟩ := (vertexEquiv L hp).surjective w
        exact h w fun e => hw (congrArg (vertexEquiv L hp) e)
    · rw [dif_neg hd,
        dif_neg fun h => hd ((mem_plaquetteVertices_curves L hp).1 h).2]
  · simp only [stepFst, PlaquetteCurves.stepMatrix, Matrix.of_apply, crossMatrix_fst]
    exact if_congr (and_congr (harr _ _) Iff.rfl) rfl rfl
  · simp only [stepFst, PlaquetteCurves.stepMatrix, Matrix.smul_apply, Matrix.one_apply,
      (statesEquiv T L hp).injective.eq_iff]
  · simp only [stepFst, PlaquetteCurves.stepMatrix, Matrix.of_apply]
    exact if_congr (harr _ _) rfl rfl

omit hp [Fintype E] [Fintype V] [DecidableEq V] [DecidableEq E] in
/-- The steps along a chord in the first copy. -/
theorem chordSteps_point (x y : Γ.SidePoint L.mid L.corner) :
    (curves L b τ).chordSteps (branch Γ b τ) (point Γ b τ false x) (point Γ b τ false y) =
      (L.chordSteps b x y).map stepFst := by
  have hl : legsPassed (mid := (curves L b τ).mid) (corner := (curves L b τ).corner)
      (point Γ b τ false x) (point Γ b τ false y) = legsPassed x y :=
          legsPassed_point Γ b τ false x y
  have hx : (point Γ b τ false x).1 = (x.1, false) ∧ (point Γ b τ false x).2 = x.2 := ⟨rfl, rfl⟩
  have hy : (point Γ b τ false y).1 = (y.1, false) ∧ (point Γ b τ false y).2 = y.2 := ⟨rfl, rfl⟩
  have hrot : ∀ j : ℕ, ((map Γ b τ).rot ^ j) (x.1, false) = ((Γ.rot ^ j) x.1, false) :=
    fun j => rotPerm_pow Γ j x.1 false
  have hsheet : (point Γ b τ false x).2.2.1 = x.2.2.1 := rfl
  unfold PlaquetteCurves.chordSteps
  simp only [hl, hsheet, hx.1, hx.2, hy.1, hy.2, hrot, ne_eq, branch_edge_fst, List.map_append,
    List.map_flatMap, apply_ite (List.map stepFst), List.map_cons, List.map_nil, stepFst]

omit [Fintype E] [Fintype V] [DecidableEq V] in
/-- The steps along a clean curve in the first copy. -/
theorem loopSteps_curves :
    (curves L b τ).loopSteps (branch Γ b τ) (cleanPlaquette L b τ p) =
      (L.loopSteps b p).map stepFst := by
  have hs : (curves L b τ).start (cleanPlaquette L b τ p) = point Γ b τ false (L.start p) :=
    startPoint_cleanPlaquette L b τ hp
  have hs0 : L.start p ∈ L.loop p := L.entersAt_iff_mem_loop.1 (IsCurveFamily.entersAt_start p)
  have hτs := hp _ hs0 (L.start_mid p)
  rw [PlaquetteCurves.loopSteps, loop_curves L b τ hp, List.flatMap_map,
    PlaquetteCurves.loopSteps, List.map_flatMap]
  refine List.flatMap_congr fun x hx => ?_
  have hch : (curves L b τ).chord (point Γ b τ false x) = point Γ b τ false (L.chord x) := rfl
  rw [hch, chordSteps_point, List.map_append, hs]
  refine congrArg (· ++ _) ?_
  have hne : point Γ b τ false x ≠ point Γ b τ false (L.start p) ↔ x ≠ L.start p :=
    (point_injective Γ b τ false).ne_iff
  by_cases hc : x ≠ L.start p ∧ x.2.1 = false ∧ Γ.edge x.1 = Γ.edge (L.start p).1
  · have hτ := hp _ hx hc.2.1
    have hed : (map Γ b τ).edge (point Γ b τ false x).1 =
        (map Γ b τ).edge (point Γ b τ false (L.start p)).1 := by
      change edgeFun Γ b τ (x.1, false) = edgeFun Γ b τ ((L.start p).1, false)
      simp [edgeFun, hτs, hc.2.2]
    rw [if_pos ⟨hne.2 hc.1, hc.2.1, hed⟩, if_pos hc]
    simp only [List.map_cons, List.map_nil, stepFst, List.cons.injEq, and_true,
      Sum.inr.injEq, Prod.mk.injEq]
    have hout : ∀ z : Γ.SidePoint L.mid L.corner,
        (branch Γ b τ).1 ((map Γ b τ).edge (point Γ b τ false z).1) = (point Γ b τ false z).1 ↔
          b.1 (Γ.edge z.1) = z.1 := fun z => branch_edge_fst Γ b τ z.1
    have hrank : ∀ z : Γ.SidePoint L.mid L.corner,
        (curves L b τ).rankFromRight (branch Γ b τ) (point Γ b τ false z) =
          L.rankFromRight b z := fun z => by
      simp only [PlaquetteCurves.rankFromRight, hout]
      rfl
    refine ⟨by simp only [hout], ?_⟩
    simp only [PlaquetteCurves.isHigher, hrank]
    rfl
  · rw [if_neg, if_neg hc]
    · rfl
    · rintro ⟨h1, h2, h3⟩
      exact hc ⟨hne.1 h1, h2, congrArg Prod.fst h3⟩

omit [Fintype E] [Fintype V] in
/-- The product of the steps of a clean curve in the first copy. -/
theorem transferMatrix_curves (s : M) :
    (curves L b τ).transferMatrix T B (branch Γ b τ) (cleanPlaquette L b τ p) s =
      Matrix.reindex (statesEquiv T L hp) (statesEquiv T L hp) (L.transferMatrix T B b p s) := by
  classical
  simp only [PlaquetteCurves.transferMatrix, loopSteps_curves L hp, List.map_map,
    ← List.map_reverse]
  rw [← Matrix.coe_reindexAlgEquiv ℂ ℂ, map_list_prod, List.map_map]
  refine congrArg List.prod (List.map_congr_left fun st _ => ?_)
  exact stepMatrix_curves L B hp s st

variable (hU : ∀ d, τ (Γ.edge d) = false → Γ.vert d ∈ U) (hpU : L.plaquetteVertices p ⊆ U)
include hU hpU

/-- **The entries of a string operator between images.** -/
theorem loopOp_lift (s : M) {c₀ c' c : (x : E ⊕ V) → T.SiteBasis Γ x} (hc' : Agree τ U c₀ c')
    (hc : Agree τ U c₀ c) :
    entries ((curves L b τ).loopOp T B (branch Γ b τ) (cleanPlaquette L b τ p) s)
        (lift B hU c₀ c') (lift B hU c₀ c) =
      entries (L.loopOp T B b p s) c' c := by
  classical
  have hs : (curves L b τ).start (cleanPlaquette L b τ p) = point Γ b τ false (L.start p) :=
    startPoint_cleanPlaquette L b τ hp
  have hs0 : L.start p ∈ L.loop p := L.entersAt_iff_mem_loop.1 (IsCurveFamily.entersAt_start p)
  have hτs := hp _ hs0 (L.start_mid p)
  have hrun : ∀ x ∈ L.loop p, x.2.1 = false →
      (map Γ b τ).edge (x.1, false) = (Γ.edge x.1, false) := fun x hx hm => by
    change edgeFun Γ b τ (x.1, false) = _
    simp [edgeFun, hp x hx hm]
  have hbr : ∀ e, τ e = false → (branch Γ b τ).1 (e, false) = (b.1 e, false) := fun e he => by
    change branchFun Γ b τ (e, false) = _
    simp [branchFun, he]
  have hlab : ∀ (c : (x : E ⊕ V) → T.SiteBasis Γ x) e, τ e = false →
      T.dartLabel (map Γ b τ) (lift B hU c₀ c) ((branch Γ b τ).1 (e, false)) =
        T.dartLabel Γ c (b.1 e) := fun c e he => by
    rw [hbr e he, dartLabel_lift]
    simp [liftLabel, keptLabel, hU (b.1 e) (by rw [b.2.1, he])]
  simp only [entries, PlaquetteCurves.loopOp, StarAlgEquiv.symm_apply_apply, Matrix.of_apply,
    loop_curves L b τ hp]
  refine if_congr ?_ ?_ rfl
  · refine ⟨fun ⟨he, hv⟩ => ⟨fun e hne => ?_, fun v hv' => ?_⟩, fun ⟨he, hv⟩ => ⟨?_, ?_⟩⟩
    · cases hτ : τ e
      · have h := he (e, false) fun y hy hm h => by
          obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
          exact hne x hx hm (congrArg Prod.fst h)
        rwa [hlab c' e hτ, hlab c e hτ] at h
      · rw [hc'.1 (b.1 e) (by rw [b.2.1, hτ]), hc.1 (b.1 e) (by rw [b.2.1, hτ])]
    · by_cases hvU : v ∈ U
      · have h := hv (v, false) fun hm => hv' ((mem_plaquetteVertices_curves L hp).1 hm).2
        rwa [lift_vertex B hU c₀ c' hvU, lift_vertex B hU c₀ c hvU] at h
      · rw [hc'.2 v hvU, hc.2 v hvU]
    · rintro ⟨e, j⟩ hne
      cases hτ : τ e
      · cases j
        · rw [hlab c' e hτ, hlab c e hτ]
          exact he e fun x hx hm h => hne _ (List.mem_map_of_mem hx) hm
            ((hrun x hx hm).trans (congrArg (·, false) h))
        · have h1 : (branch Γ b τ).1 (e, true) = (Γ.flip (b.1 e), true) := by
            change branchFun Γ b τ (e, true) = _
            simp [branchFun, hτ]
          rw [h1, dartLabel_lift, dartLabel_lift]
          simp [liftLabel, edge_flip_apply, b.2.1, hτ]
      · have h1 : ∀ d, Γ.edge d = e → ∀ i,
            liftLabel τ U c₀ c' (d, i) = liftLabel τ U c₀ c (d, i) := fun d hd i => by
          have hd' : τ (Γ.edge d) = true := by rw [hd, hτ]
          cases i <;> simp [liftLabel, keptLabel, hd', hc'.1 d hd', hc.1 d hd']
        rw [dartLabel_lift, dartLabel_lift]
        refine h1 _ ?_ _
        exact (congrArg Prod.fst (edgeFun_branchFun Γ b τ (e, j)) :)
    · rintro ⟨v, i⟩ hv'
      cases i
      · by_cases hvU : v ∈ U
        · rw [lift_vertex B hU c₀ c' hvU, lift_vertex B hU c₀ c hvU]
          exact hv v fun hm => hv' ((mem_plaquetteVertices_curves L hp).2 ⟨rfl, hm⟩)
        · exact (if_neg hvU).trans (if_neg hvU).symm
      · rfl
  · have hed : (map Γ b τ).edge ((curves L b τ).start (cleanPlaquette L b τ p)).1 =
        (Γ.edge (L.start p).1, false) := by
      rw [hs]
      exact hrun _ hs0 (L.start_mid p)
    have hstate : ∀ {c : (x : E ⊕ V) → T.SiteBasis Γ x} {r : D} {y : Σ a b c, T.V a b c},
        Γ.vert r ∈ U → (T.IsStateAt (map Γ b τ) (branch Γ b τ).1 (lift B hU c₀ c) (r, false) y ↔
          T.IsStateAt Γ b.1 c r y) := fun {c r y} hr => by
      have hl : T.stateLabels (map Γ b τ) (branch Γ b τ).1 (lift B hU c₀ c) (r, false) =
          T.stateLabels Γ b.1 c r := by
        have hr1 : (map Γ b τ).rot (r, false) = (Γ.rot r, false) := rfl
        have hr2 : (map Γ b τ).rot (Γ.rot r, false) = (Γ.rot (Γ.rot r), false) := rfl
        simp only [stateLabels, hr1, hr2, isRoot_map_iff, branch_edge_fst, dartLabel_lift,
          liftLabel, keptLabel, vert_rot_apply, if_pos hr]
      have hsite : lift (b := b) B hU c₀ c (Sum.inr ((map Γ b τ).vert (r, false))) =
          c (Sum.inr (Γ.vert r)) := lift_vertex B hU c₀ c hr
      unfold IsStateAt
      rw [hl, hsite]
    have hb : decide ((branch Γ b τ).1 (Γ.edge (L.start p).1, false) = ((L.start p).1, false)) =
        decide (b.1 (Γ.edge (L.start p).1) = (L.start p).1) := by
      refine decide_eq_decide.2 ?_
      rw [hbr _ hτs]
      simp
    simp only [hed, hlab _ _ hτs]
    rw [show ((curves L b τ).start (cleanPlaquette L b τ p)).1 = ((L.start p).1, false) from
      congrArg Sigma.fst hs, hb]
    refine (Fintype.sum_equiv ((vertexEquiv L hp).arrowCongr (Equiv.refl _)) _ _ fun X' => ?_).symm
    refine Fintype.sum_equiv ((vertexEquiv L hp).arrowCongr (Equiv.refl _)) _ _ fun X => ?_
    refine if_congr ⟨fun h w r hr hroot => ?_, fun h w r hr hroot => ?_⟩
      (Finset.sum_congr rfl fun ψ _ => Finset.sum_congr rfl fun ψ' _ => ?_) rfl
    · obtain ⟨w, rfl⟩ := (vertexEquiv L hp).surjective w
      obtain ⟨r, i⟩ := r
      obtain ⟨hr, rfl⟩ := Prod.mk.inj hr
      rw [isRoot_map_iff] at hroot
      have hmem : Γ.vert r ∈ U := hr ▸ hpU w.2
      rw [hstate hmem, hstate hmem]
      simp only [Equiv.arrowCongr_apply, Equiv.coe_refl, Function.comp_apply,
        Equiv.symm_apply_apply, id]
      exact h w r hr hroot
    · have hmem : Γ.vert r ∈ U := hr ▸ hpU w.2
      have h' := h (vertexEquiv L hp w) (r, false) (Prod.ext hr rfl)
        ((isRoot_map_iff Γ b τ r false).2 hroot)
      rw [hstate hmem, hstate hmem] at h'
      simpa only [Equiv.arrowCongr_apply, Equiv.coe_refl, Function.comp_apply,
        Equiv.symm_apply_apply, id] using h'
    · rw [transferMatrix_curves L B hp, Matrix.reindex_apply, Matrix.submatrix_apply]
      rfl

/-- **The entries of a plaquette operator between images.** -/
theorem plaquetteOp_lift {c₀ c' c : (x : E ⊕ V) → T.SiteBasis Γ x} (hc' : Agree τ U c₀ c')
    (hc : Agree τ U c₀ c) :
    entries ((curves L b τ).plaquetteOp T B (branch Γ b τ) (cleanPlaquette L b τ p))
        (lift B hU c₀ c') (lift B hU c₀ c) =
      entries (L.plaquetteOp T B b p) c' c := by
  simp only [entries, PlaquetteCurves.plaquetteOp, map_smul, map_sum, Matrix.smul_apply,
    Matrix.sum_apply]
  exact congrArg _ (Finset.sum_congr rfl fun s _ =>
    congrArg _ (loopOp_lift L B hp hU hpU s hc' hc))

end LatticeConjectures.Doubling
