import Canon.Lemmas.FurtherTheory.SplitEdgeLocal.DoubleTransfer
import Canon.Lemmas.StringNet.Mirror

/-!
# The local plaquette operator is an orthogonal projection

In the double of a graph along a set of vertices every vertex has a non-zero space when those of
the set have: it is the copy or the mirror image of one of them, or it has two half-edges with
dual labels. So the amplitude of a loop is there a block
of the operator of string nets, and the plaquette operator is an orthogonal projection, whatever the
configuration away from the plaquette.

## Main results

* `FurtherTheory.StringNet.finrank_double_pos`: the vertices of the double have non-zero spaces.
* `FurtherTheory.StringNet.localMatrix_projection`: the amplitude is an orthogonal projection.
* `FurtherNotions.LevinWen.conj_plaquetteEntry`,
  `FurtherNotions.LevinWen.sum_plaquetteEntry_mul_self`: so is the plaquette operator.
-/

universe v u

namespace FurtherTheory.StringNet

open CategoryTheory MonoidalCategory Autonomous TensorCat DaggerCategory _root_.StringNet Function
  FurtherNotions.LevinWen Supplements.LevinWen
open scoped Classical ComplexConjugate

section Pair

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [RigidCategory C] [PivotalCategoryB C] [IsFusion ℂ C]

omit [Linear ℂ C] [RigidCategory C] [PivotalCategoryB C] [IsFusion ℂ C] in
/-- The coevaluation of a dual pair is not zero unless both objects are. -/
theorem coevaluation_ne_zero {X Y : C} [ExactPairing X Y] (h : 𝟙 X ≠ 0 ∨ 𝟙 Y ≠ 0) :
    η_ X Y ≠ 0 := by
  intro hz
  have key : ∀ {A T A' : C} (e : T ≅ A) (f : A ≅ A'), e.hom ≫ f.hom = 0 → 𝟙 A = 0 := by
    intro A T A' e f h
    rw [← e.inv_hom_id, ← Category.comp_id e.hom, ← f.hom_inv_id, ← Category.assoc e.hom, h,
      Limits.zero_comp, Limits.comp_zero]
  rcases h with h | h
  · have hzz := ExactPairing.evaluation_coevaluation X Y
    rw [hz, MonoidalPreadditive.zero_whiskerRight, Limits.zero_comp] at hzz
    exact h (key (λ_ X) (ρ_ X).symm hzz.symm)
  · have hzz := ExactPairing.coevaluation_evaluation X Y
    rw [hz, MonoidalPreadditive.whiskerLeft_zero, Limits.zero_comp] at hzz
    exact h (key (ρ_ Y) (λ_ Y).symm hzz.symm)

/-- A simple label and its dual leave a non-zero space at a vertex with two half-edges. -/
theorem finrank_signed_pair_pos (s : Bool) (i : SimpleClass C) :
    0 < Module.finrank ℂ (𝟙_ C ⟶ signed s i.out ⊗ (signed (!s) i.out ⊗ 𝟙_ C)) := by
  have hi : 𝟙 i.out ≠ 0 := id_nonzero _
  have := fun X Y : C => IsLocallyFinite.finite_hom (k := ℂ) X Y
  have := IsFusion.simple_unit ℂ C
  have hne : ∀ (X Y : C) (_ : ExactPairing X Y), 𝟙 X ≠ 0 ∨ 𝟙 Y ≠ 0 →
      ∃ f : 𝟙_ C ⟶ X ⊗ (Y ⊗ 𝟙_ C), f ≠ 0 := fun X Y _ h => by
    refine ⟨η_ X Y ≫ (whiskerLeftIso X (ρ_ Y).symm).hom, fun hf => coevaluation_ne_zero h ?_⟩
    rw [← Category.comp_id (η_ X Y), ← (whiskerLeftIso X (ρ_ Y).symm).hom_inv_id,
      ← Category.assoc, hf, Limits.zero_comp]
  rw [Module.finrank_pos_iff_exists_ne_zero]
  cases s
  · exact hne (i.outᘁ : C) i.out (PivotalCategoryB.leftDualPairing i.out) (Or.inr hi)
  · exact hne i.out (i.outᘁ : C) inferInstance (Or.inl hi)

end Pair

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C] [PivotalCategoryB C]
  [IsFusion ℂ C]
  {D V E F : Type} [Fintype D] [Fintype V] [Fintype E]
  {Γ : CombinatorialMapB D V E F} {p : F} {o : Orientation Γ.dual}
  {first : {a : V → D // ∀ v, Γ.vert (a v) = v}} {N : V → Prop}

omit [Fintype V] [Fintype E] in
/-- At a mirror image of a vertex in `N` the space is dual to the space at the
vertex. -/
theorem finrank_double_mirror {l₀ l : E → SimpleClass C} {h : D} (hn : IsNear Γ N h)
    (base : DoubleVert Γ N → D × Bool)
    (hb : base ((doubleMap Γ N).vert (h, true)) = doubleFlip Γ N (h, true)) :
    Module.finrank ℂ (𝟙_ C ⟶ boundaryWord (doubleMap Γ N).dual (doubleOrientation Γ N o) base
        (fun e => (doubleLabel Γ N l₀ l e).out) ((doubleMap Γ N).vert (h, true))) =
      Module.finrank ℂ (𝟙_ C ⟶ boundaryWord Γ.dual o (fun v => Γ.flip (first.1 v))
        (fun e => (l₀ e).out) (Γ.vert h)) := by
  let M := Γ.dual.mirror
  let oM : Orientation M := ⟨o.1, o.2⟩
  let b : V → D := Function.update first.1 (Γ.vert h) h
  have hface : ∀ d, M.face d = Γ.vert d := fun d => congrArg Γ.vert (Γ.flip_flip d)
  have hbM : ∀ v, M.face (b v) = v := fun v => by
    rw [hface]
    by_cases hv : v = Γ.vert h
    · simp [b, hv]
    · simp [b, Function.update_of_ne hv, first.2 v]
  have hnear : ∀ d, M.face d = Γ.vert h → IsNear Γ N d := fun d hd =>
    (congrArg N ((hface d).symm.trans hd)).mpr hn
  have hstep : ∀ d, (M.rot⁻¹ * M.flip) d = Γ.rot⁻¹ d := fun d => by
    change ((Γ.rot⁻¹ * Γ.flip)⁻¹)⁻¹ (Γ.flip d) = _
    rw [inv_inv, Equiv.Perm.mul_apply, Γ.flip_flip]
  have hnext : ∀ d, M.face d = Γ.vert h →
      doubleFlip Γ N ((M.rot⁻¹ * M.flip) d, true) =
        ((doubleMap Γ N).dual.rot⁻¹ * (doubleMap Γ N).dual.flip) (doubleFlip Γ N (d, true)) := by
    intro d hd
    rw [hstep]
    change _ = ((doubleRot Γ N)⁻¹ * doubleFlip Γ N)⁻¹ (doubleFlip Γ N (doubleFlip Γ N (d, true)))
    rw [mul_inv_rev, inv_inv, Equiv.Perm.mul_apply, doubleFlip_doubleFlip]
    exact congrArg (doubleFlip Γ N) (if_pos (hnear d hd) : doubleRot Γ N (d, true) = _).symm
  have hinj : ∀ d d', M.face d = Γ.vert h → M.face d' = Γ.vert h →
      doubleFlip Γ N (d, true) = doubleFlip Γ N (d', true) → d = d' :=
    fun d d' _ _ e => congrArg Prod.fst ((doubleFlip Γ N).injective e)
  have hb0 : b (Γ.vert h) = h := Function.update_self _ _ _
  have hword : boundaryWord (doubleMap Γ N).dual (doubleOrientation Γ N o) base
        (fun e => (doubleLabel Γ N l₀ l e).out) ((doubleMap Γ N).vert (h, true)) =
      boundaryWord M oM b (fun e => (l₀ e).out) (Γ.vert h) := by
    refine boundaryWord_rename (φ := fun d => doubleFlip Γ N (d, true)) hbM hnext hinj ?_
      (fun d _ => ?_) fun d _ => ?_
    · rw [hb0, hb]
    · have e := (doubleOrientation Γ N o).2 (d, true)
      change (doubleOrientation Γ N o).1 (doubleFlip Γ N (d, true)) = _ at e
      rw [e]
      change (!xor true (o.1 d)) = o.1 d
      simp
    · change (doubleLabel Γ N l₀ l ((doubleMap Γ N).edge ((doubleMap Γ N).flip (d, true)))).out = _
      rw [(doubleMap Γ N).edge_flip_eq, doubleLabel_edge, if_neg (fun e => by simp at e)]
      rfl
  rw [hword]
  let d := Γ.dual.rot⁻¹ h
  have hd : Γ.dual.rot d = h := Γ.dual.rot.apply_symm_apply h
  have hfd : Γ.dual.face d = Γ.vert h := by
    change Γ.vert (Γ.flip ((Γ.rot⁻¹ * Γ.flip)⁻¹ h)) = _
    rw [mul_inv_rev, inv_inv, Equiv.Perm.mul_apply]
    exact (congrArg Γ.vert (Γ.flip.apply_symm_apply (Γ.rot h))).trans (vert_rot Γ h)
  have h1 := finrank_unit_hom_boundaryWord_mirror ℂ Γ.dual o (M' := M) rfl rfl rfl oM rfl
    (fun e => (l₀ e).out) d
  rw [hd] at h1
  refine Eq.trans ?_ (h1.trans ?_)
  · rw [boundaryWord, hb0]
  · obtain ⟨T⟩ := nonempty_linearEquiv_hom_boundaryWord ℂ Γ.dual o (base := fun _ => d)
      (base' := fun v => Γ.flip (first.1 v)) (fun e => (l₀ e).out) (Γ.vert h)
      ((dual_face_first (first := first) _).trans hfd.symm)
    exact T.finrank_eq

omit [MonoidalLinear ℂ C] [Fintype V] [Fintype E] in
/-- At a half-edge away from the boundary and its mirror image the space is that of a label and
its dual. -/
theorem finrank_double_pair_pos {l₀ l : E → SimpleClass C} {h : D} (hn : ¬ IsNear Γ N h)
    (b : Bool) (base : DoubleVert Γ N → D × Bool)
    (hb : base ((doubleMap Γ N).vert (h, b)) = doubleFlip Γ N (h, b)) :
    0 < Module.finrank ℂ (𝟙_ C ⟶ boundaryWord (doubleMap Γ N).dual (doubleOrientation Γ N o) base
        (fun e => (doubleLabel Γ N l₀ l e).out) ((doubleMap Γ N).vert (h, b))) := by
  have hstep : ∀ c, ((doubleMap Γ N).dual.rot⁻¹ * (doubleMap Γ N).dual.flip)
      (doubleFlip Γ N (h, c)) = doubleFlip Γ N (h, !c) := by
    intro c
    change ((doubleRot Γ N)⁻¹ * doubleFlip Γ N)⁻¹ (doubleFlip Γ N (doubleFlip Γ N (h, c))) = _
    rw [mul_inv_rev, inv_inv, Equiv.Perm.mul_apply, doubleFlip_doubleFlip]
    exact congrArg (doubleFlip Γ N) (if_neg hn : doubleRot Γ N (h, c) = _)
  have hwalk : walk (doubleMap Γ N).dual (doubleFlip Γ N (h, b)) =
      [doubleFlip Γ N (h, b), doubleFlip Γ N (h, !b)] := by
    rw [walk_eq_iterate (doubleMap Γ N).dual (n := 2) (by norm_num)]
    · simp only [List.iterate, hstep]
    · rw [Function.iterate_succ_apply, Function.iterate_one, hstep, hstep, Bool.not_not]
    · intro m hm hm0 e
      obtain rfl : m = 1 := by omega
      rw [Function.iterate_one, hstep] at e
      simp at e
  have hflip : ∀ c, (doubleFlip Γ N) (h, c) = (h, !c) := fun c =>
    doubleFlip_of_not_near Γ N c fun e => hn e.1
  rw [boundaryWord, hb, hwalk]
  have hleg : ∀ c, leg (doubleMap Γ N).dual (doubleOrientation Γ N o)
      (fun e => (doubleLabel Γ N l₀ l e).out) (doubleFlip Γ N (h, c)) =
        signed (xor (!c) (o.1 h)) (l₀ (Γ.edge h)).out := by
    intro c
    rw [hflip]
    change signed (xor (!c) (o.1 h)) (doubleLabel Γ N l₀ l ((doubleMap Γ N).edge (h, !c))).out = _
    rw [doubleLabel_edge, if_neg fun e => hn e.2.1]
  change 0 < Module.finrank ℂ (𝟙_ C ⟶ leg (doubleMap Γ N).dual (doubleOrientation Γ N o)
      (fun e => (doubleLabel Γ N l₀ l e).out) (doubleFlip Γ N (h, b)) ⊗
    (leg (doubleMap Γ N).dual (doubleOrientation Γ N o)
      (fun e => (doubleLabel Γ N l₀ l e).out) (doubleFlip Γ N (h, !b)) ⊗ 𝟙_ C))
  rw [hleg, hleg, show xor (!!b) (o.1 h) = !xor (!b) (o.1 h) by simp]
  exact finrank_signed_pair_pos _ _

variable (first) in
omit [Fintype V] [Fintype E] in
/-- When the vertices in `N` have non-zero spaces, for the old labels and the new, every vertex
of the double has one. -/
theorem finrank_double_pos {l₀ l : E → SimpleClass C} (hl : AgreesOutside Γ N l₀ l)
    (hpos : ∀ v, N v → 0 < Module.finrank ℂ
      (𝟙_ C ⟶ boundaryWord Γ.dual o (fun v => Γ.flip (first.1 v)) (fun e => (l₀ e).out) v))
    (hpos' : ∀ v, N v → 0 < Module.finrank ℂ
      (𝟙_ C ⟶ boundaryWord Γ.dual o (fun v => Γ.flip (first.1 v)) (fun e => (l e).out) v))
    (v : DoubleVert Γ N) :
    0 < Module.finrank ℂ (𝟙_ C ⟶ boundaryWord (doubleMap Γ N).dual (doubleOrientation Γ N o)
      (fun v => (doubleMap Γ N).flip ((doubleFirst Γ N first).1 v))
      (fun e => (doubleLabel Γ N l₀ l e).out) v) := by
  obtain ⟨x, rfl, hx⟩ : ∃ x, (doubleMap Γ N).vert x = v ∧ (doubleFirst Γ N first).1 v = x :=
    ⟨_, (doubleFirst Γ N first).2 v, rfl⟩
  obtain ⟨h, b⟩ := x
  by_cases hn : IsNear Γ N h
  · cases b with
    | false =>
      have e : (doubleMap Γ N).vert (first.1 (Γ.vert h), false) = (doubleMap Γ N).vert (h, false) :=
        (vert_double_eq Γ N false hn (first.2 _).symm).symm
      rw [← e, boundaryWord_double hl hn]
      exact hpos' _ hn
    | true =>
      rw [finrank_double_mirror (first := first) hn _ (congrArg (doubleMap Γ N).flip hx)]
      exact hpos _ hn
  · exact finrank_double_pair_pos hn b _ (congrArg (doubleMap Γ N).flip hx)

variable [DaggerCategory C] [IsUnitarySphericalFusion C]
  (B : {B : ∀ W : C, Fin (Module.finrank ℂ (𝟙_ C ⟶ W)) → (𝟙_ C ⟶ W) //
    ∀ W, IsOrthonormalFamily (B W)})

/-- **The amplitude of a loop is an orthogonal projection** on the states of the boundary of its
plaquette. -/
theorem localMatrix_projection {l₀ : E → SimpleClass C}
    (hpos : ∀ v, PlaquetteHasVertex Γ p v → 0 < Module.finrank ℂ
      (𝟙_ C ⟶ boundaryWord Γ.dual o (fun v => Γ.flip (first.1 v)) (fun e => (l₀ e).out) v))
    [Fintype (LocalIndex Γ o first p l₀)] (a b : LocalIndex Γ o first p l₀) :
    conj (localMatrix Γ o first B p b a) = localMatrix Γ o first B p a b ∧
      ∑ r, localMatrix Γ o first B p a r * localMatrix Γ o first B p r b =
        localMatrix Γ o first B p a b := by
  let _ : Fintype (DoubleVert Γ (PlaquetteHasVertex Γ p)) := Fintype.ofFinite _
  let _ : Fintype (DoubleLink Γ (PlaquetteHasVertex Γ p)) := Fintype.ofFinite _
  let _ : Fintype (DoubleFace Γ (PlaquetteHasVertex Γ p)) := Fintype.ofFinite _
  have hp : ∀ v, PlaquetteHasVertex Γ p v → PlaquetteHasVertex Γ p v := fun _ h => h
  let T := doubleIndexEquiv Γ (PlaquetteHasVertex Γ p) p o first hp l₀
  let _ : Fintype (LocalIndex (doubleMap Γ (PlaquetteHasVertex Γ p))
      (doubleOrientation Γ (PlaquetteHasVertex Γ p) o)
      (doubleFirst Γ (PlaquetteHasVertex Γ p) first)
      (doublePlaquette Γ (PlaquetteHasVertex Γ p) p)
      (doubleLabel Γ (PlaquetteHasVertex Γ p) l₀ l₀)) := Fintype.ofEquiv _ T
  obtain ⟨h₁, h₂⟩ := localMatrix_projection_of_pos B
    (fun v _ => finrank_double_pos first (l := l₀) (fun _ _ => rfl) hpos hpos v) (T a) (T b)
  simp only [T, localMatrix_doubleIndexEquiv hp] at h₁ h₂
  refine ⟨h₁, Eq.trans ?_ h₂⟩
  refine Fintype.sum_equiv T _ _ fun r => ?_
  rw [← localMatrix_doubleIndexEquiv hp B a r, ← localMatrix_doubleIndexEquiv hp B r b]

/-- A configuration of whole links related to `a` as a state of the boundary next to the labels
of `a`. -/
noncomputable def localState {a c : ∀ s : E ⊕ V, SplitEdgeSite C Γ o first false s}
    (h : LocallyRelated p a c) : LocalIndex Γ o first p fun e => (a (Sum.inl e)).down :=
  ⟨⟨fun e => (c (Sum.inl e)).down, fun e he => congrArg ULift.down (h.1 e he)⟩, fun v =>
    Fin.cast (congrArg (fun W => Module.finrank ℂ (𝟙_ C ⟶ W))
      ((congrArg (vertexWord C Γ o first v.1)
      (funext (h.2.2 v.1 v.2).2)).trans (vertexWord_edge (fun e => (c (Sum.inl e)).down) v.1)))
      (c (Sum.inr v.1)).2⟩

/-- The configuration with a state of the boundary, unchanged elsewhere. -/
noncomputable def ofLocalState (a : ∀ s : E ⊕ V, SplitEdgeSite C Γ o first false s)
    (r : LocalIndex Γ o first p fun e => (a (Sum.inl e)).down) :
    ∀ s : E ⊕ V, SplitEdgeSite C Γ o first false s
  | Sum.inl e => ULift.up (r.1.1 e)
  | Sum.inr v => if hv : PlaquetteHasVertex Γ p v then
      ⟨fun h => r.1.1 (Γ.edge h.1), Fin.cast (congrArg (fun W => Module.finrank ℂ (𝟙_ C ⟶ W))
        (vertexWord_edge r.1.1 v)).symm (r.2 ⟨v, hv⟩)⟩
    else a (Sum.inr v)

omit [DaggerCategory C] [IsUnitarySphericalFusion C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
  [PivotalCategoryB C] [Fintype V] [Fintype E] in
/-- The configuration with a state of the boundary is related to the original one. -/
theorem locallyRelated_ofLocalState {a : ∀ s : E ⊕ V, SplitEdgeSite C Γ o first false s}
    (ha : ∀ v, PlaquetteHasVertex Γ p v → IsStable a v)
    (r : LocalIndex Γ o first p fun e => (a (Sum.inl e)).down) :
    LocallyRelated p a (ofLocalState a r) := by
  refine ⟨fun e he => congrArg ULift.up (r.1.2 e he), fun v hv => dif_neg hv,
    fun v hv => ⟨ha v hv, fun h => ?_⟩⟩
  exact congrFun (congrArg Sigma.fst (dif_pos hv :
    ofLocalState a r (Sum.inr v) = _)) h

variable {a b : ∀ s : E ⊕ V, SplitEdgeSite C Γ o first false s}

/-- The entry between two configurations related to `a` is the amplitude between their states. -/
theorem localMatrix_localState {c d : ∀ s : E ⊕ V, SplitEdgeSite C Γ o first false s}
    (hc : LocallyRelated p a c) (hd : LocallyRelated p a d) :
    localMatrix Γ o first B p (localState hc) (localState hd) = plaquetteEntry B p c d := by
  have h : LocallyRelated p c d := ⟨fun e he => (hd.1 e he).trans (hc.1 e he).symm,
    fun v hv => (hd.2.1 v hv).trans (hc.2.1 v hv).symm,
    fun v hv => ⟨(hc.2.2 v hv).2, (hd.2.2 v hv).2⟩⟩
  exact (loopAmplitude_congr rfl rfl (fun v => heq_of_eq (frame_comp_eqToHom B.1 _ _).symm)
    fun v => heq_of_eq (frame_comp_eqToHom B.1 _ _).symm).trans
      (plaquetteEntry_of_locallyRelated B h).symm

omit [DaggerCategory C] [IsUnitarySphericalFusion C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
  [PivotalCategoryB C] [Fintype V] [Fintype E] in
/-- The vertices of a configuration with stable spins have non-zero spaces. -/
theorem finrank_pos_of_vertexFits (v : V) (ha : IsStable a v) :
    0 < Module.finrank ℂ (𝟙_ C ⟶ boundaryWord Γ.dual o (fun v => Γ.flip (first.1 v))
      (fun e => ((a (Sum.inl e)).down).out) v) :=
  (Fin.cast (congrArg (fun W => Module.finrank ℂ (𝟙_ C ⟶ W))
    ((congrArg (vertexWord C Γ o first v) (funext ha)).trans
      (vertexWord_edge (fun e => (a (Sum.inl e)).down) v))) (a (Sum.inr v)).2).pos

omit [Fintype E] [Fintype V] [DaggerCategory C] [IsUnitarySphericalFusion C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [PivotalCategoryB C] in
/-- Locally related configurations are related in the other direction. -/
theorem locallyRelated_symm (h : LocallyRelated p a b) : LocallyRelated p b a :=
  ⟨fun e he => (h.1 e he).symm, fun v hv => (h.2.1 v hv).symm,
    fun v hv => (h.2.2 v hv).symm⟩

/-- **The plaquette operator is Hermitian.** -/
theorem _root_.FurtherNotions.LevinWen.conj_plaquetteEntry (p : F)
    (a b : ∀ s : E ⊕ V, SplitEdgeSite C Γ o first false s) :
    conj (plaquetteEntry B p b a) = plaquetteEntry B p a b := by
  by_cases h : LocallyRelated p a b
  · let _ : Fintype (LocalIndex Γ o first p fun e => (a (Sum.inl e)).down) :=
      haveI := SimpleClass.finite_of_isFiniteAbelian ℂ C
      Fintype.ofFinite _
    have haa : LocallyRelated p a a :=
      ⟨fun _ _ => rfl, fun _ _ => rfl, fun v hv => ⟨(h.2.2 v hv).1, (h.2.2 v hv).1⟩⟩
    rw [← localMatrix_localState B h haa, ← localMatrix_localState B haa h]
    exact (localMatrix_projection B (fun v hv => finrank_pos_of_vertexFits v (h.2.2 v hv).1)
      _ _).1
  · rw [plaquetteEntry_eq_zero B h, plaquetteEntry_eq_zero B fun h' => h (locallyRelated_symm h'),
      map_zero]

/-- **The plaquette operator is idempotent.** -/
theorem _root_.FurtherNotions.LevinWen.sum_plaquetteEntry_mul_self [Fintype F] (p : F)
    (a b : ∀ s : E ⊕ V, SplitEdgeSite C Γ o first false s) :
    ∑ c, plaquetteEntry B p a c * plaquetteEntry B p c b = plaquetteEntry B p a b := by
  by_cases h : LocallyRelated p a b
  · let _ : Fintype (LocalIndex Γ o first p fun e => (a (Sum.inl e)).down) :=
      haveI := SimpleClass.finite_of_isFiniteAbelian ℂ C
      Fintype.ofFinite _
    have hfit : ∀ v, PlaquetteHasVertex Γ p v → IsStable a v := fun v hv => (h.2.2 v hv).1
    have haa : LocallyRelated p a a :=
      ⟨fun _ _ => rfl, fun _ _ => rfl, fun v hv => ⟨hfit v hv, hfit v hv⟩⟩
    rw [← localMatrix_localState B haa h,
      ← (localMatrix_projection B (fun v hv => finrank_pos_of_vertexFits v (hfit v hv)) _ _).2]
    have hinv : ∀ r, localState (locallyRelated_ofLocalState hfit r) = r := by
      intro r
      refine Sigma.ext rfl (heq_of_eq (funext fun v => Fin.ext ?_))
      have e : ofLocalState a r (Sum.inr v.1) = _ := dif_pos v.2
      exact (congrArg (fun x : SplitEdgeSite C Γ o first false (Sum.inr v.1) => (x.2 : ℕ)) e).trans
        rfl
    refine (Fintype.sum_of_injective (ofLocalState a) (fun r r' e => ?_) _ _ (fun c hc => ?_)
      fun r => ?_).symm
    · rw [← hinv r, ← hinv r']
      congr 1
    · by_contra hne
      have hac := locallyRelated_of_ne_zero B (left_ne_zero_of_mul hne)
      refine hc ⟨localState hac, funext fun s => ?_⟩
      rcases s with e | v
      · rfl
      · by_cases hv : PlaquetteHasVertex Γ p v
        · refine (dif_pos hv).trans ?_
          exact Sigma.ext (funext (hac.2.2 v hv).2).symm ((Fin.heq_ext_iff (congrArg
            (fun x => Module.finrank ℂ (𝟙_ C ⟶ vertexWord C Γ o first v x))
              (funext (hac.2.2 v hv).2).symm)).2 rfl)
        · exact (dif_neg hv).trans (hac.2.1 v hv).symm
    · rw [← localMatrix_localState B haa (locallyRelated_ofLocalState hfit r),
        ← localMatrix_localState B (locallyRelated_ofLocalState hfit r) h, hinv]
  · rw [plaquetteEntry_eq_zero B h]
    refine Finset.sum_eq_zero fun c _ => ?_
    by_contra hne
    have ha := locallyRelated_of_ne_zero B (left_ne_zero_of_mul hne)
    have hb := locallyRelated_of_ne_zero B (right_ne_zero_of_mul hne)
    exact h ⟨fun e he => (hb.1 e he).trans (ha.1 e he),
      fun v hv => (hb.2.1 v hv).trans (ha.2.1 v hv),
      fun v hv => ⟨(ha.2.2 v hv).1, (hb.2.2 v hv).2⟩⟩

end FurtherTheory.StringNet
