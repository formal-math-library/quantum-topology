import Canon.Lemmas.FurtherTheory.SplitEdgeLocal.LocalProjection

/-!
# The plaquette operators commute

The product of two plaquette operators of the Levin–Wen model looks only at the set of vertices of
the two boundaries. In the double of the graph along this set every vertex has a non-zero space, so
the product is there a block of the product of two operators of string nets, and these commute.
So the plaquette operators commute on the whole space, whatever the defects.

## Main definitions

* `FurtherTheory.StringNet.RegionIndex`: the states of a set of vertices next to fixed labels.
* `FurtherTheory.StringNet.doubleNet`: such a state as a net of the double.

## Main results

* `FurtherTheory.StringNet.commute_plaquetteMatrix`: the operators of string nets commute.
* `FurtherTheory.StringNet.plaquetteColumn_doubleNet`: the entries are those of the double.
* `FurtherNotions.LevinWen.sum_plaquetteEntry_mul_comm`: the plaquette operators commute.
-/

universe v u

namespace FurtherTheory.StringNet

open CategoryTheory MonoidalCategory Autonomous TensorCat DaggerCategory _root_.StringNet Function
  FurtherNotions.LevinWen Supplements.LevinWen
open scoped Classical

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C] [PivotalCategoryB C]
  [IsFusion ℂ C]
  {D V E F : Type} [Fintype D] [Fintype V] [Fintype E]
  {Γ : CombinatorialMapB D V E F} {o : Orientation Γ.dual}
  {first : {a : V → D // ∀ v, Γ.vert (a v) = v}} {N : V → Prop}

variable (Γ o first N) in
/-- The states of the vertices in `N` next to the labels `l₀`: a labelling equal to `l₀` away
from the links within `N`, with the index of a frame vector at every vertex in `N`. -/
abbrev RegionIndex (l₀ : E → SimpleClass C) :=
  Σ l : {l : E → SimpleClass C // AgreesOutside Γ N l₀ l}, ∀ v : {v // N v}, Fin (Module.finrank ℂ
    (𝟙_ C ⟶ boundaryWord Γ.dual o (fun v => Γ.flip (first.1 v)) (fun e => (l.1 e).out) v.1))

variable {a : ∀ s : E ⊕ V, SplitEdgeSite C Γ o first false s}

/-- The configuration with a state of the vertices in `N`, unchanged elsewhere. -/
noncomputable def ofRegion (a : ∀ s : E ⊕ V, SplitEdgeSite C Γ o first false s)
    (r : RegionIndex Γ o first N fun e => (a (Sum.inl e)).down) :
    ∀ s : E ⊕ V, SplitEdgeSite C Γ o first false s
  | Sum.inl e => ULift.up (r.1.1 e)
  | Sum.inr v => if hv : N v then
      ⟨fun h => r.1.1 (Γ.edge h.1), Fin.cast (congrArg (fun W => Module.finrank ℂ (𝟙_ C ⟶ W))
        (vertexWord_edge r.1.1 v)).symm (r.2 ⟨v, hv⟩)⟩
    else a (Sum.inr v)

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] [PivotalCategoryB C] [Fintype V] [Fintype E] in
/-- Every vertex in `N` fits in the configuration with a state. -/
theorem vertexFits_ofRegion (r : RegionIndex Γ o first N fun e => (a (Sum.inl e)).down) {v : V}
    (hv : N v) : IsStable (ofRegion a r) v := fun h =>
  congrFun (congrArg Sigma.fst (dif_pos hv : ofRegion a r (Sum.inr v) = _)) h

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] [PivotalCategoryB C] [Fintype V] [Fintype E] in
/-- The configuration with a state is unchanged away from `N`. -/
theorem ofRegion_of_not (r : RegionIndex Γ o first N fun e => (a (Sum.inl e)).down) {v : V}
    (hv : ¬ N v) : ofRegion a r (Sum.inr v) = a (Sum.inr v) :=
  dif_neg hv

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] [PivotalCategoryB C] [Fintype V] [Fintype E] in
/-- The configuration with a state has its indices at the vertices in `N`. -/
theorem val_ofRegion (r : RegionIndex Γ o first N fun e => (a (Sum.inl e)).down) {v : V}
    (hv : N v) : ((ofRegion a r (Sum.inr v)).2 : ℕ) = r.2 ⟨v, hv⟩ :=
  congrArg (fun x : SplitEdgeSite C Γ o first false (Sum.inr v) => (x.2 : ℕ)) (dif_pos hv)

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] [PivotalCategoryB C] [Fintype V] [Fintype E] in
/-- The configurations with a state are all those that agree outside `N` and fit at its
vertices. -/
theorem exists_ofRegion_eq {c : ∀ s : E ⊕ V, SplitEdgeSite C Γ o first false s}
    (hl : AgreesOutside Γ N (fun e => (a (Sum.inl e)).down) fun e => (c (Sum.inl e)).down)
    (hv : ∀ v, ¬ N v → c (Sum.inr v) = a (Sum.inr v))
    (hc : ∀ v, N v → IsStable c v) : ∃ r, ofRegion (N := N) a r = c := by
  refine ⟨⟨⟨_, hl⟩, fun v => Fin.cast (congrArg (fun W => Module.finrank ℂ (𝟙_ C ⟶ W))
    ((congrArg (vertexWord C Γ o first v.1) (funext (hc v.1 v.2))).trans
      (vertexWord_edge (fun e => (c (Sum.inl e)).down) v.1))) (c (Sum.inr v.1)).2⟩,
    funext fun s => ?_⟩
  rcases s with e | v
  · rfl
  · by_cases hn : N v
    · refine (dif_pos hn).trans ?_
      exact Sigma.ext (funext (hc v hn)).symm ((Fin.heq_ext_iff (congrArg
        (fun x => Module.finrank ℂ (𝟙_ C ⟶ vertexWord C Γ o first v x))
          (funext (hc v hn)).symm)).2 rfl)
    · exact (dif_neg hn).trans (hv v hn).symm

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] [PivotalCategoryB C] [IsFusion ℂ C]
  [Fintype V] [Fintype E] in
/-- Two states with one labelling and equal indices are equal. -/
theorem regionIndex_ext {l₀ : E → SimpleClass C} {r s : RegionIndex Γ o first N l₀}
    (hl : r.1.1 = s.1.1) (hv : ∀ v, (r.2 v : ℕ) = s.2 v) : r = s := by
  obtain ⟨⟨l, h⟩, j⟩ := r
  obtain ⟨⟨l', h'⟩, j'⟩ := s
  change l = l' at hl
  subst hl
  exact congrArg (Sigma.mk _) (funext fun v => Fin.ext (hv v))

variable (hpos : ∀ v, N v → 0 < Module.finrank ℂ (𝟙_ C ⟶ boundaryWord Γ.dual o
  (fun v => Γ.flip (first.1 v)) (fun e => ((a (Sum.inl e)).down).out) v))

/-- A state of the vertices in `N` as a net of the double: its indices at the copies, the first
frame vector elsewhere. -/
noncomputable def doubleNet (r : RegionIndex Γ o first N fun e => (a (Sum.inl e)).down) :
    NetIndex C (doubleMap Γ N) (doubleOrientation Γ N o) (doubleFirst Γ N first) :=
  ⟨doubleLabel Γ N (fun e => (a (Sum.inl e)).down) r.1.1, fun w => if hw : IsCopy Γ N w then
      Fin.cast (congrArg (fun W => Module.finrank ℂ (𝟙_ C ⟶ W))
        ((boundaryWord_double r.1.2 (v := Γ.vert hw.choose) hw.choose_spec.1).symm.trans
          (congrArg (boundaryWord (doubleMap Γ N).dual (doubleOrientation Γ N o)
              (fun v => (doubleMap Γ N).flip ((doubleFirst Γ N first).1 v))
              fun e => (doubleLabel Γ N (fun e => (a (Sum.inl e)).down) r.1.1 e).out)
            ((vert_double_eq Γ N false hw.choose_spec.1 (first.2 _).symm).symm.trans
              hw.choose_spec.2))))
        (r.2 ⟨_, hw.choose_spec.1⟩)
    else ⟨0, finrank_double_pos first r.1.2 hpos (fun v hv => (r.2 ⟨v, hv⟩).pos) w⟩⟩

omit [Fintype V] [Fintype E] in
/-- The index at the copy of a vertex. -/
theorem val_doubleNet_copy (r : RegionIndex Γ o first N fun e => (a (Sum.inl e)).down) {v : V}
    (hv : N v) :
    ((doubleNet hpos r).2 ((doubleMap Γ N).vert (first.1 v, false)) : ℕ) = r.2 ⟨v, hv⟩ := by
  have hw : IsCopy Γ N ((doubleMap Γ N).vert (first.1 v, false)) :=
    ⟨first.1 v, by rw [IsNear, first.2]; exact hv, rfl⟩
  simp only [doubleNet, dif_pos hw, Fin.val_cast]
  exact congrArg (fun v => (r.2 v : ℕ))
    (Subtype.ext ((vert_double_imp Γ N hw.choose_spec.2).1.trans (first.2 v)))

omit [Fintype V] [Fintype E] in
/-- The index at a vertex that is no copy. -/
theorem val_doubleNet_of_not_isCopy (r : RegionIndex Γ o first N fun e => (a (Sum.inl e)).down)
    {w : DoubleVert Γ N} (hw : ¬ IsCopy Γ N w) : ((doubleNet hpos r).2 w : ℕ) = 0 := by
  simp only [doubleNet, dif_neg hw]

omit [Fintype V] [Fintype E] in
/-- Different states give different nets. -/
theorem doubleNet_injective : Injective (doubleNet (N := N) hpos) := by
  intro r s h
  refine regionIndex_ext (funext fun e => ?_) fun v => ?_
  · obtain ⟨d, rfl⟩ := Γ.edge_surjective e
    have := congrArg (fun x : NetIndex C (doubleMap Γ N) _ _ =>
      x.1 ((doubleMap Γ N).edge (doubleDart Γ N d))) h
    exact (doubleLabel_doubleDart Γ N r.1.2 d).symm.trans
      (this.trans (doubleLabel_doubleDart Γ N s.1.2 d))
  · have := congrArg (fun x : NetIndex C (doubleMap Γ N) _ _ =>
      (x.2 ((doubleMap Γ N).vert (first.1 v.1, false)) : ℕ)) h
    exact (val_doubleNet_copy hpos r v.2).symm.trans (this.trans (val_doubleNet_copy hpos s v.2))

variable {p : F} (hp : ∀ v, PlaquetteHasVertex Γ p v → N v)

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] [PivotalCategoryB C] [IsFusion ℂ C]
  [Fintype V] [Fintype E] in
include hp in
/-- Labellings that differ on the boundary of the plaquette only have doubles that differ on the
boundary of its copy only. -/
theorem doubleLabel_eq_off {L : Type*} {l₀ l l' : E → L}
    (h : ∀ e, ¬ PlaquetteHasLink Γ p e → l' e = l e) (e : DoubleLink Γ N)
    (he : ¬ PlaquetteHasLink (doubleMap Γ N) (doublePlaquette Γ N p) e) :
    doubleLabel Γ N l₀ l' e = doubleLabel Γ N l₀ l e := by
  obtain ⟨x, rfl⟩ := (doubleMap Γ N).edge_surjective e
  rw [plaquetteHasLink_double_iff Γ N p hp] at he
  rw [doubleLabel_edge, doubleLabel_edge]
  split_ifs with hx
  · exact h _ fun hl => he ⟨hx.1, hl⟩
  · rfl

omit [Fintype V] [Fintype E] in
/-- A copy is off the boundary of the copy of the plaquette when its vertex is off that of the
plaquette. -/
theorem not_plaquetteHasVertex_copy (hp : ∀ v, PlaquetteHasVertex Γ p v → N v) {v : V}
    (hv : ¬ PlaquetteHasVertex Γ p v) :
    ¬ PlaquetteHasVertex (doubleMap Γ N) (doublePlaquette Γ N p)
      ((doubleMap Γ N).vert (first.1 v, false)) := fun h => by
  obtain ⟨g, hg, he⟩ := (plaquetteHasVertex_double_iff Γ N p hp _).1 h
  exact hv (((vert_double_imp Γ N he).1.trans (first.2 v)) ▸ hg)

include hp in
omit [Fintype V] [Fintype E] in
/-- Two states give locally related configurations exactly when their nets do. -/
theorem locallyRelated_doubleNet_iff (r s : RegionIndex Γ o first N fun e => (a (Sum.inl e)).down) :
    LocallyRelated (doublePlaquette Γ N p) (wholeConfig (doubleNet hpos r))
        (wholeConfig (doubleNet hpos s)) ↔
      LocallyRelated p (ofRegion a r) (ofRegion a s) := by
  constructor
  · rintro ⟨h₁, h₂, -⟩
    have hl : ∀ e, ¬ PlaquetteHasLink Γ p e → s.1.1 e = r.1.1 e := fun e he => by
      obtain ⟨d, rfl⟩ := Γ.edge_surjective e
      by_cases hn : IsNear Γ N d ∧ IsNear Γ N (Γ.flip d)
      · have := congrArg ULift.down (h₁ ((doubleMap Γ N).edge (doubleDart Γ N d))
          fun h => he ((plaquetteHasLink_doubleDart_iff Γ N p hp d).1 h))
        exact (doubleLabel_doubleDart Γ N s.1.2 d).symm.trans
          (this.trans (doubleLabel_doubleDart Γ N r.1.2 d))
      · exact (s.1.2 d hn).trans (r.1.2 d hn).symm
    refine ⟨fun e he => congrArg ULift.up (hl e he), fun v hv => ?_,
      fun v hv => ⟨vertexFits_ofRegion r (hp v hv), vertexFits_ofRegion s (hp v hv)⟩⟩
    by_cases hn : N v
    · have hlv : (fun d : {d : D // Γ.vert d = v} => s.1.1 (Γ.edge d.1)) =
          fun d => r.1.1 (Γ.edge d.1) := funext fun d => hl _ fun hd =>
        hv (d.2 ▸ plaquetteHasVertex_of_plaquetteHasLink d.1 hd)
      have h3 : ((doubleNet hpos s).2 ((doubleMap Γ N).vert (first.1 v, false)) : ℕ) =
          (doubleNet hpos r).2 ((doubleMap Γ N).vert (first.1 v, false)) :=
        congrArg (fun x : SplitEdgeSite C (doubleMap Γ N) (doubleOrientation Γ N o)
          (doubleFirst Γ N first) false (Sum.inr _) => (x.2 : ℕ))
          (h₂ _ (not_plaquetteHasVertex_copy hp hv))
      rw [val_doubleNet_copy hpos s hn, val_doubleNet_copy hpos r hn] at h3
      refine (dif_pos hn).trans (Eq.trans ?_ (dif_pos hn).symm)
      exact Sigma.ext hlv ((Fin.heq_ext_iff (congrArg
        (fun x => Module.finrank ℂ (𝟙_ C ⟶ vertexWord C Γ o first v x)) hlv)).2 h3)
    · exact (ofRegion_of_not s hn).trans (ofRegion_of_not r hn).symm
  · rintro ⟨h₁, h₂, -⟩
    have hl : ∀ e, ¬ PlaquetteHasLink (doubleMap Γ N) (doublePlaquette Γ N p) e →
        (doubleNet hpos s).1 e = (doubleNet hpos r).1 e :=
      doubleLabel_eq_off (l₀ := fun e => (a (Sum.inl e)).down) (l := r.1.1) (l' := s.1.1) hp
        fun e he => congrArg ULift.down (h₁ e he)
    refine ⟨fun e he => congrArg ULift.up (hl e he), fun w hw => ?_,
      fun w _ => ⟨fun _ => rfl, fun _ => rfl⟩⟩
    have hlw : (fun d : {d : D × Bool // (doubleMap Γ N).vert d = w} =>
          (doubleNet hpos s).1 ((doubleMap Γ N).edge d.1)) =
        fun d => (doubleNet hpos r).1 ((doubleMap Γ N).edge d.1) := funext fun d => hl _ fun hd =>
      hw (d.2 ▸ plaquetteHasVertex_of_plaquetteHasLink d.1 hd)
    have hval : ((doubleNet hpos s).2 w : ℕ) = (doubleNet hpos r).2 w := by
      by_cases hc : IsCopy Γ N w
      · obtain ⟨g, hg, rfl⟩ := hc
        have e := (vert_double_eq Γ N false hg (first.2 (Γ.vert g)).symm)
        have hv : ¬ PlaquetteHasVertex Γ p (Γ.vert g) := fun h =>
          hw ((plaquetteHasVertex_double_iff Γ N p hp _).2 ⟨g, h, rfl⟩)
        rw [e, val_doubleNet_copy hpos s hg, val_doubleNet_copy hpos r hg]
        exact (val_ofRegion s hg).symm.trans ((congrArg
          (fun x : SplitEdgeSite C Γ o first false (Sum.inr (Γ.vert g)) => (x.2 : ℕ))
            (h₂ _ hv)).trans (val_ofRegion r hg))
      · rw [val_doubleNet_of_not_isCopy hpos s hc, val_doubleNet_of_not_isCopy hpos r hc]
    exact Sigma.ext hlw ((Fin.heq_ext_iff (congrArg (fun x => Module.finrank ℂ
      (𝟙_ C ⟶ vertexWord C (doubleMap Γ N) (doubleOrientation Γ N o) (doubleFirst Γ N first) w x))
        hlw)).2 hval)

variable [DaggerCategory C] [IsUnitarySphericalFusion C]
  (B : {B : ∀ W : C, Fin (Module.finrank ℂ (𝟙_ C ⟶ W)) → (𝟙_ C ⟶ W) //
    ∀ W, IsOrthonormalFamily (B W)})

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C] [PivotalCategoryB C]
  [IsFusion ℂ C] [IsUnitarySphericalFusion C] [Fintype V] [Fintype E] in
/-- Frame vectors with one index at equal objects are equal. -/
theorem frame_heq_of_val {W W' : C} (h : W = W') (i : Fin (Module.finrank ℂ (𝟙_ C ⟶ W)))
    (j : Fin (Module.finrank ℂ (𝟙_ C ⟶ W'))) (hij : (i : ℕ) = j) :
    HEq (B.1 W i) (B.1 W' j) := by
  subst h
  rw [Fin.ext hij]

include hp in
/-- **The entries are those of the double.** -/
theorem plaquetteColumn_doubleNet [Fintype (DoubleVert Γ N)] [Fintype (DoubleLink Γ N)]
    [Fintype (DoubleFace Γ N)]
    (r s : RegionIndex Γ o first N fun e => (a (Sum.inl e)).down) :
    plaquetteColumn (doubleMap Γ N) (doubleOrientation Γ N o) (doubleFirst Γ N first) B.1
        (scalarDim_re_pos IsUnitarySphericalFusion.isUnitaryPivotal)
        (fun W => linearIndependent_of_comp_dagger (B.1 W) (B.2 W)) (doublePlaquette Γ N p)
        (configOfIndex (doubleNet hpos r)) (configOfIndex (doubleNet hpos s)) =
      plaquetteEntry B p (ofRegion a r) (ofRegion a s) := by
  rw [← halfConfig_wholeConfig, ← halfConfig_wholeConfig,
    plaquetteColumn_halfConfig B _ _ _ (fun _ _ => rfl) fun _ _ => rfl]
  have hfr : ∀ (r : RegionIndex Γ o first N fun e => (a (Sum.inl e)).down)
      (v : {v // PlaquetteHasVertex Γ p v}) (h : IsStable (ofRegion a r) v.1)
      (h' : IsStable (wholeConfig (doubleNet hpos r)) (boundaryVertexEquiv Γ N p hp first v).1),
      HEq (stableVertex B.1 (ofRegion a r) v.1 h)
        (stableVertex B.1 (wholeConfig (doubleNet hpos r))
          (boundaryVertexEquiv Γ N p hp first v).1 h') := fun r v h h' => by
    rw [stableVertex_wholeConfig]
    have hfst : (fun d : {d : D // Γ.vert d = v.1} => r.1.1 (Γ.edge d.1)) =
        (ofRegion a r (Sum.inr v.1)).1 :=
      (congrArg Sigma.fst (dif_pos (hp _ v.2) : ofRegion a r (Sum.inr v.1) = _)).symm
    refine (comp_eqToHom_heq _ _).trans (frame_heq_of_val B ?_ _ _ ?_)
    · exact (congrArg (vertexWord C Γ o first v.1) hfst.symm).trans
        ((vertexWord_edge r.1.1 v.1).trans (boundaryWord_double r.1.2 (hp _ v.2)).symm)
    · exact (val_ofRegion r (hp _ v.2)).trans (val_doubleNet_copy hpos r (hp _ v.2)).symm
  by_cases h : LocallyRelated p (ofRegion a r) (ofRegion a s)
  · rw [plaquetteEntry_of_locallyRelated B h,
      plaquetteEntry_of_locallyRelated B ((locallyRelated_doubleNet_iff hpos hp r s).2 h)]
    exact loopAmplitude_double hp r.1.2 s.1.2 _ _ (fun v => hfr r v _ _) fun v => hfr s v _ _
  · rw [plaquetteEntry_eq_zero B h,
      plaquetteEntry_eq_zero B (mt (locallyRelated_doubleNet_iff hpos hp r s).1 h)]

omit [Fintype V] [Fintype E] in
include hp in
/-- A row of the double at a state vanishes off the states. -/
theorem exists_doubleNet_eq [Fintype (DoubleVert Γ N)] [Fintype (DoubleLink Γ N)]
    [Fintype (DoubleFace Γ N)] (r : RegionIndex Γ o first N fun e => (a (Sum.inl e)).down)
    {c : ∀ s : (D × Bool) ⊕ DoubleVert Γ N, SplitEdgeSite C (doubleMap Γ N)
      (doubleOrientation Γ N o) (doubleFirst Γ N first) true s}
    (h : plaquetteColumn (doubleMap Γ N) (doubleOrientation Γ N o) (doubleFirst Γ N first) B.1
      (scalarDim_re_pos IsUnitarySphericalFusion.isUnitaryPivotal)
      (fun W => linearIndependent_of_comp_dagger (B.1 W) (B.2 W)) (doublePlaquette Γ N p)
      (configOfIndex (doubleNet hpos r)) c ≠ 0) :
    ∃ s, configOfIndex (doubleNet hpos s) = c := by
  have hc : IsNet c := by
    by_contra hc
    exact h ((sum_plaquetteColumn_smul_netState B.1 _ _ _ _).1 c hc)
  obtain ⟨t, rfl⟩ : ∃ t, configOfIndex t = c :=
    ⟨indexOfConfig ⟨c, hc⟩, congrArg Subtype.val
      ((netEquiv C (doubleMap Γ N) _ _).right_inv ⟨c, hc⟩)⟩
  rw [← halfConfig_wholeConfig, ← halfConfig_wholeConfig,
    plaquetteColumn_halfConfig B _ _ _ (fun _ _ => rfl) fun _ _ => rfl] at h
  have hr := locallyRelated_of_ne_zero B h
  let l : E → SimpleClass C := fun e =>
    t.1 ((doubleMap Γ N).edge (doubleDart Γ N (surjInv Γ.edge_surjective e)))
  have hedge : ∀ d, l (Γ.edge d) = t.1 ((doubleMap Γ N).edge (doubleDart Γ N d)) := fun d => by
    rcases (Γ.edge_eq_iff _ _).1 (surjInv_eq Γ.edge_surjective (Γ.edge d)).symm with e | e
    · exact congrArg (fun g => t.1 ((doubleMap Γ N).edge (doubleDart Γ N g))) e
    · refine (congrArg (fun g => t.1 ((doubleMap Γ N).edge (doubleDart Γ N g))) e).trans ?_
      rw [edge_doubleDart, edge_doubleDart, Γ.flip_flip]
      by_cases hn : IsNear Γ N d ∧ IsNear Γ N (Γ.flip d)
      · rw [← doubleFlip_of_near Γ N false hn.1 hn.2]
        exact congrArg t.1 ((doubleMap Γ N).edge_flip_eq _).symm
      · have hf : ∀ g, ¬ (IsNear Γ N g ∧ IsNear Γ N (Γ.flip g)) → t.1 ((doubleMap Γ N).edge
            (g, false)) = (a (Sum.inl (Γ.edge g))).down := fun g hg => by
          refine (congrArg ULift.down (hr.1 ((doubleMap Γ N).edge (g, false)) fun he =>
            hg (isNear_of_plaquetteHasLink Γ N p hp
              ((plaquetteHasLink_double_iff Γ N p hp _).1 he).2))).trans ?_
          exact (doubleLabel_edge Γ N (fun e => (a (Sum.inl e)).down) r.1.1 (g, false)).trans
            (if_neg fun h => hg h.2)
        rw [hf d hn, hf _ (by rw [Γ.flip_flip]; exact fun h => hn h.symm), Γ.edge_flip_eq]
  have hl : AgreesOutside Γ N (fun e => (a (Sum.inl e)).down) l := fun d hn => by
    rw [hedge]
    refine (congrArg ULift.down (hr.1 _ fun he => hn (isNear_of_plaquetteHasLink Γ N p hp
      ((plaquetteHasLink_doubleDart_iff Γ N p hp d).1 he)))).trans ?_
    exact (doubleLabel_doubleDart Γ N r.1.2 d).trans (r.1.2 d hn)
  have hlab : doubleLabel Γ N (fun e => (a (Sum.inl e)).down) l = t.1 := funext fun e => by
    obtain ⟨⟨g, b⟩, rfl⟩ := (doubleMap Γ N).edge_surjective e
    rw [doubleLabel_edge]
    split_ifs with hx
    · obtain ⟨hb, -, -⟩ := hx
      change b = false at hb
      subst hb
      rw [← Γ.edge_flip_eq g, hedge, edge_doubleDart, Γ.flip_flip]
    · refine Eq.symm ((congrArg ULift.down (hr.1 ((doubleMap Γ N).edge (g, b)) fun he => ?_)).trans
        ((doubleLabel_edge Γ N (fun e => (a (Sum.inl e)).down) r.1.1 (g, b)).trans (if_neg hx)))
      obtain ⟨hb, he⟩ := (plaquetteHasLink_double_iff Γ N p hp _).1 he
      exact hx ⟨hb, isNear_of_plaquetteHasLink Γ N p hp he⟩
  refine ⟨⟨⟨l, hl⟩, fun v => Fin.cast (congrArg (fun W => Module.finrank ℂ (𝟙_ C ⟶ W))
    ((congrArg (fun f : DoubleLink Γ N → SimpleClass C => boundaryWord (doubleMap Γ N).dual
      (doubleOrientation Γ N o) (fun v => (doubleMap Γ N).flip ((doubleFirst Γ N first).1 v))
        (fun e => (f e).out) _) hlab.symm).trans (boundaryWord_double hl v.2)))
      (t.2 ((doubleMap Γ N).vert (first.1 v.1, false)))⟩,
    congrArg configOfIndex (Sigma.ext hlab (Function.hfunext rfl fun w w' hw => ?_))⟩
  obtain rfl := eq_of_heq hw
  refine (Fin.heq_ext_iff (congrArg (fun f : DoubleLink Γ N → SimpleClass C => Module.finrank ℂ
    (𝟙_ C ⟶ boundaryWord (doubleMap Γ N).dual (doubleOrientation Γ N o)
      (fun v => (doubleMap Γ N).flip ((doubleFirst Γ N first).1 v)) (fun e => (f e).out) w))
        hlab)).2 ?_
  by_cases hc' : IsCopy Γ N w
  · obtain ⟨g, hg, rfl⟩ := hc'
    rw [vert_double_eq Γ N false hg (first.2 (Γ.vert g)).symm]
    exact val_doubleNet_copy hpos _ hg
  · rw [val_doubleNet_of_not_isCopy hpos _ hc']
    have hv : ¬ PlaquetteHasVertex (doubleMap Γ N) (doublePlaquette Γ N p) w := fun h => by
      obtain ⟨g, hg, e⟩ := (plaquetteHasVertex_double_iff Γ N p hp w).1 h
      exact hc' ⟨g, hp _ hg, e⟩
    have h3 : (t.2 w : ℕ) = ((doubleNet hpos r).2 w : ℕ) :=
      congrArg (fun x : SplitEdgeSite C (doubleMap Γ N) (doubleOrientation Γ N o)
        (doubleFirst Γ N first) false (Sum.inr w) => (x.2 : ℕ)) (hr.2.1 w hv)
    rw [h3, val_doubleNet_of_not_isCopy hpos r hc']

variable [Fintype F]

omit [Fintype F] in
/-- The product of two plaquette operators, summed over the states of their boundaries. -/
theorem _root_.Supplements.LevinWen.sum_plaquetteEntry_mul_eq (p q : F)
    (hp : ∀ v, PlaquetteHasVertex Γ p v → N v) (hq : ∀ v, PlaquetteHasVertex Γ q v → N v)
    [Fintype (RegionIndex Γ o first N fun e => (a (Sum.inl e)).down)]
    [Fintype (DoubleVert Γ N)] [Fintype (DoubleLink Γ N)] [Fintype (DoubleFace Γ N)]
    (r s : RegionIndex Γ o first N fun e => (a (Sum.inl e)).down) :
    ∑ c, plaquetteEntry B p (ofRegion a r) c * plaquetteEntry B q c (ofRegion a s) =
      ((Matrix.of fun c' c => plaquetteColumn (doubleMap Γ N) (doubleOrientation Γ N o)
          (doubleFirst Γ N first) B.1 (scalarDim_re_pos IsUnitarySphericalFusion.isUnitaryPivotal)
          (fun W => linearIndependent_of_comp_dagger (B.1 W) (B.2 W))
          (doublePlaquette Γ N q) c c') *
        (Matrix.of fun c' c => plaquetteColumn (doubleMap Γ N) (doubleOrientation Γ N o)
          (doubleFirst Γ N first) B.1 (scalarDim_re_pos IsUnitarySphericalFusion.isUnitaryPivotal)
          (fun W => linearIndependent_of_comp_dagger (B.1 W) (B.2 W)) (doublePlaquette Γ N p) c c'))
        (configOfIndex (doubleNet hpos s)) (configOfIndex (doubleNet hpos r)) := by
  have hinj : Injective fun t : RegionIndex Γ o first N fun e => (a (Sum.inl e)).down =>
      configOfIndex (doubleNet hpos t) := fun t t' h => doubleNet_injective hpos
    ((netEquiv C (doubleMap Γ N) _ _).injective (Subtype.ext h))
  have hinj' : Injective (ofRegion (N := N) a) := fun t t' h => by
    refine regionIndex_ext (funext fun e => congrArg ULift.down (congrFun h (Sum.inl e)))
      fun v => ?_
    exact (val_ofRegion t v.2).symm.trans ((congrArg
      (fun x : SplitEdgeSite C Γ o first false (Sum.inr v.1) => (x.2 : ℕ))
        (congrFun h (Sum.inr v.1))).trans (val_ofRegion t' v.2))
  rw [Matrix.mul_apply]
  refine (Fintype.sum_of_injective _ hinj' (fun t => plaquetteEntry B p (ofRegion a r)
    (ofRegion a t) * plaquetteEntry B q (ofRegion a t) (ofRegion a s)) _ (fun c hc => ?_)
      fun _ => rfl).symm.trans (Fintype.sum_of_injective _ hinj _ _ (fun c hc => ?_) fun t => ?_)
  · by_contra hne
    have ha := locallyRelated_of_ne_zero B (left_ne_zero_of_mul hne)
    refine hc (exists_ofRegion_eq (fun d hn => ?_) (fun v hv => ?_) fun v hv => ?_)
    · refine (congrArg ULift.down (ha.1 _ fun he => hn (isNear_of_plaquetteHasLink Γ N p hp
        he))).trans (r.1.2 d hn)
    · exact (ha.2.1 v fun h => hv (hp v h)).trans (ofRegion_of_not r hv)
    · by_cases hvp : PlaquetteHasVertex Γ p v
      · exact (ha.2.2 v hvp).2
      · intro d
        have hd : (c (Sum.inl (Γ.edge d.1))) = ofRegion a r (Sum.inl (Γ.edge d.1)) :=
          ha.1 _ fun h => hvp (d.2 ▸ plaquetteHasVertex_of_plaquetteHasLink d.1 h)
        refine (congrFun (congrArg Sigma.fst (ha.2.1 v hvp)) d).trans
          ((vertexFits_ofRegion r hv d).trans ?_)
        exact (congrArg ULift.down hd).symm
  · by_contra hne
    exact hc (exists_doubleNet_eq hpos hp B r (right_ne_zero_of_mul hne))
  · simp only [Matrix.of_apply]
    rw [plaquetteColumn_doubleNet hpos hp B, plaquetteColumn_doubleNet hpos hq B, mul_comm]

omit hpos hp [Fintype F] in
/-- **The plaquette operators commute** on the whole space. -/
theorem _root_.FurtherNotions.LevinWen.sum_plaquetteEntry_mul_comm (p q : F)
    (c c'' : ∀ s : E ⊕ V, SplitEdgeSite C Γ o first false s) :
    ∑ c', plaquetteEntry B p c c' * plaquetteEntry B q c' c'' =
      ∑ c', plaquetteEntry B q c c' * plaquetteEntry B p c' c'' := by
  suffices H : ∀ p q, ∑ c', plaquetteEntry B p c c' * plaquetteEntry B q c' c'' ≠ 0 →
      ∑ c', plaquetteEntry B p c c' * plaquetteEntry B q c' c'' =
        ∑ c', plaquetteEntry B q c c' * plaquetteEntry B p c' c'' by
    by_cases h : ∑ c', plaquetteEntry B p c c' * plaquetteEntry B q c' c'' = 0
    · by_contra hne
      rw [h] at hne
      exact hne (h.symm.trans (H q p (Ne.symm hne)).symm)
    · exact H p q h
  intro p q h
  obtain ⟨d, -, hd⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have ha := locallyRelated_of_ne_zero B (left_ne_zero_of_mul hd)
  have hb := locallyRelated_of_ne_zero B (right_ne_zero_of_mul hd)
  let N : V → Prop := fun v => PlaquetteHasVertex Γ p v ∨ PlaquetteHasVertex Γ q v
  have hp : ∀ v, PlaquetteHasVertex Γ p v → N v := fun _ => Or.inl
  have hq : ∀ v, PlaquetteHasVertex Γ q v → N v := fun _ => Or.inr
  have hfit := isStable_iff_of_locallyRelated ha
  have hc : ∀ v, N v → IsStable c v := fun v hv =>
    hv.elim (fun h => (ha.2.2 v h).1) fun h => (hfit v).1 (hb.2.2 v h).1
  obtain ⟨r, hr⟩ := exists_ofRegion_eq (a := c) (c := c) (fun _ _ => rfl) (fun _ _ => rfl) hc
  obtain ⟨s, hs⟩ := exists_ofRegion_eq (a := c) (c := c'') (fun e he =>
      (congrArg ULift.down (hb.1 _ fun h => he (isNear_of_plaquetteHasLink Γ N q hq h))).trans
        (congrArg ULift.down (ha.1 _ fun h => he (isNear_of_plaquetteHasLink Γ N p hp h))))
    (fun v hv => (hb.2.1 v fun h => hv (Or.inr h)).trans (ha.2.1 v fun h => hv (Or.inl h)))
    (fun v hv => (isStable_iff_of_locallyRelated hb v).2 ((hfit v).2 (hc v hv)))
  let _ : Fintype (DoubleVert Γ N) := Fintype.ofFinite _
  let _ : Fintype (DoubleLink Γ N) := Fintype.ofFinite _
  let _ : Fintype (DoubleFace Γ N) := Fintype.ofFinite _
  have := SimpleClass.finite_of_isFiniteAbelian ℂ C
  let _ : Fintype (RegionIndex Γ o first N fun e => (c (Sum.inl e)).down) := Fintype.ofFinite _
  have hpos := fun v (hv : N v) => finrank_pos_of_vertexFits (a := c) v (hc v hv)
  have e₁ := sum_plaquetteEntry_mul_eq hpos B p q hp hq r s
  have e₂ := sum_plaquetteEntry_mul_eq hpos B q p hq hp r s
  rw [hr, hs] at e₁ e₂
  have hcomm := commute_plaquetteMatrix (Γ := doubleMap Γ N) (o := doubleOrientation Γ N o)
    (first := doubleFirst Γ N first) B.1
    (scalarDim_re_pos IsUnitarySphericalFusion.isUnitaryPivotal)
    (fun W => linearIndependent_of_comp_dagger (B.1 W) (B.2 W))
    (doublePlaquette Γ N q) (doublePlaquette Γ N p)
  unfold Commute SemiconjBy at hcomm
  replace hcomm := congrFun (congrFun hcomm (configOfIndex (doubleNet hpos s)))
    (configOfIndex (doubleNet hpos r))
  simp only [Matrix.mul_apply, Matrix.of_apply] at hcomm
  rw [e₁, e₂]
  simp only [Matrix.mul_apply, Matrix.of_apply]
  convert hcomm using 1 <;> exact Finset.sum_congr (by convert rfl) fun _ _ => rfl

end FurtherTheory.StringNet
