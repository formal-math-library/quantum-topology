import Canon.Lemmas.FurtherNotions.LevinWen.WholeLinks

/-!
# The matrix of a plaquette operator on the states of its boundary

With the labels away from the boundary of a plaquette fixed, the plaquette operator is a matrix
on the labels of the links of the boundary and the vectors at its vertices. When the fixed labels
leave a non-zero space at every other vertex this matrix is a block of the matrix of the operator
of string nets, so it is an orthogonal projection.

## Main definitions

* `FurtherTheory.StringNet.LocalIndex`: the states of the boundary.
* `FurtherTheory.StringNet.localMatrix`: the matrix.

## Main results

* `FurtherTheory.StringNet.localMatrix_projection_of_pos`: it is an orthogonal projection when
  the other vertices have non-zero spaces.
-/

universe v u

namespace FurtherTheory.StringNet

open CategoryTheory MonoidalCategory Autonomous TensorCat DaggerCategory _root_.StringNet
  FurtherNotions.LevinWen
open scoped Classical ComplexConjugate

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C] [PivotalCategoryB C]
  [IsFusion ℂ C]
  {D V E F : Type} [Fintype D] [Fintype V] [Fintype E]

/-- The labellings that agree with `l₀` away from the boundary of `p`. -/
abbrev BoundaryLabel (Γ : CombinatorialMapB D V E F) (p : F) (l₀ : E → SimpleClass C) :=
  {l : E → SimpleClass C // ∀ e, ¬ PlaquetteHasLink Γ p e → l e = l₀ e}

/-- The states of the boundary of `p` next to the labels `l₀`: such a labelling with the index of
a frame vector at every vertex of the boundary. -/
abbrev LocalIndex (Γ : CombinatorialMapB D V E F) (o : Orientation Γ.dual)
    (first : {a : V → D // ∀ v, Γ.vert (a v) = v}) (p : F) (l₀ : E → SimpleClass C) :=
  Σ l : BoundaryLabel Γ p l₀, ∀ v : {v // PlaquetteHasVertex Γ p v}, Fin (Module.finrank ℂ
    (𝟙_ C ⟶ boundaryWord Γ.dual o (fun v => Γ.flip (first.1 v)) (fun e => (l.1 e).out) v.1))

variable [DaggerCategory C] [IsUnitarySphericalFusion C]

/-- The amplitude of the loop around `p` between two states of the boundary. -/
noncomputable def localMatrix (Γ : CombinatorialMapB D V E F) (o : Orientation Γ.dual)
    (first : {a : V → D // ∀ v, Γ.vert (a v) = v})
    (B : {B : ∀ W : C, Fin (Module.finrank ℂ (𝟙_ C ⟶ W)) → (𝟙_ C ⟶ W) //
      ∀ W, IsOrthonormalFamily (B W)}) (p : F) {l₀ : E → SimpleClass C}
    (a b : LocalIndex Γ o first p l₀) : ℂ :=
  loopAmplitude Γ o first p a.1.1 b.1.1 (fun e he => (b.1.2 e he).trans (a.1.2 e he).symm)
    (fun v => B.1 _ (a.2 v)) fun v => B.1 _ (b.2 v)

variable {Γ : CombinatorialMapB D V E F} {o : Orientation Γ.dual}
  {first : {a : V → D // ∀ v, Γ.vert (a v) = v}}
  (B : {B : ∀ W : C, Fin (Module.finrank ℂ (𝟙_ C ⟶ W)) → (𝟙_ C ⟶ W) //
    ∀ W, IsOrthonormalFamily (B W)}) {p : F} {l₀ : E → SimpleClass C}

omit [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] [PivotalCategoryB C]
  [IsFusion ℂ C] [DaggerCategory C] [IsUnitarySphericalFusion C] [Fintype V] [Fintype E] in
/-- At a vertex away from the boundary the word is that of the fixed labels. -/
theorem boundaryWord_far {v : V} (hv : ¬ PlaquetteHasVertex Γ p v) (l : BoundaryLabel Γ p l₀) :
    boundaryWord Γ.dual o (fun v => Γ.flip (first.1 v)) (fun e => (l.1 e).out) v =
      boundaryWord Γ.dual o (fun v => Γ.flip (first.1 v)) (fun e => (l₀ e).out) v := by
  refine (listObj_congr fun d hd => ?_)
  have hd' : ¬ PlaquetteHasLink Γ p (Γ.edge d) := not_plaquetteHasLink_of_face hv
    ((mem_walk_base_iff Γ.dual dual_face_first v d).1 hd)
  exact congrArg (fun x : SimpleClass C => signed (o.1 d) x.out) (l.2 _ hd')

/-- The labelling with indices at all vertices of a state of the boundary, with the first frame
vector at the other vertices. -/
noncomputable def extendIndex (hpos : ∀ v, ¬ PlaquetteHasVertex Γ p v → 0 < Module.finrank ℂ
      (𝟙_ C ⟶ boundaryWord Γ.dual o (fun v => Γ.flip (first.1 v)) (fun e => (l₀ e).out) v))
    (a : LocalIndex Γ o first p l₀) : NetIndex C Γ o first :=
  ⟨a.1.1, fun v => if hv : PlaquetteHasVertex Γ p v then a.2 ⟨v, hv⟩
    else ⟨0, lt_of_lt_of_eq (hpos v hv)
      (congrArg (fun W => Module.finrank ℂ (𝟙_ C ⟶ W)) (boundaryWord_far hv a.1)).symm⟩⟩

variable (hpos : ∀ v, ¬ PlaquetteHasVertex Γ p v → 0 < Module.finrank ℂ
  (𝟙_ C ⟶ boundaryWord Γ.dual o (fun v => Γ.flip (first.1 v)) (fun e => (l₀ e).out) v))

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] [PivotalCategoryB C] [IsFusion ℂ C]
  [DaggerCategory C] [IsUnitarySphericalFusion C] [Fintype V] [Fintype E] in
/-- Two states of the boundary with the same labelling with indices are equal. -/
theorem extendIndex_injective : Function.Injective (extendIndex hpos) := by
  rintro ⟨⟨l, hl⟩, j⟩ ⟨⟨l', hl'⟩, j'⟩ h
  obtain ⟨rfl : l = l', h₂⟩ := Sigma.mk.inj h
  refine congrArg (Sigma.mk _) (funext fun v => ?_)
  have := congrFun (eq_of_heq h₂) v.1
  simpa [v.2] using this

/-- The matrix on the states of the boundary is a block of the matrix of string nets. -/
theorem plaquetteColumn_extendIndex (a b : LocalIndex Γ o first p l₀) :
    plaquetteColumn Γ o first B.1 (scalarDim_re_pos IsUnitarySphericalFusion.isUnitaryPivotal)
        (fun W => linearIndependent_of_comp_dagger (B.1 W) (B.2 W)) p
        (configOfIndex (extendIndex hpos a)) (configOfIndex (extendIndex hpos b)) =
      localMatrix Γ o first B p a b := by
  have hl : ∀ e, ¬ PlaquetteHasLink Γ p e → (extendIndex hpos b).1 e = (extendIndex hpos a).1 e :=
    fun e he => (b.1.2 e he).trans (a.1.2 e he).symm
  have hfar : ∀ v, ¬ PlaquetteHasVertex Γ p v → configOfIndex (extendIndex hpos b) (Sum.inr v) =
      configOfIndex (extendIndex hpos a) (Sum.inr v) := fun v hv => by
    have hlv : (fun d : {d : D // Γ.vert d = v} => (extendIndex hpos b).1 (Γ.edge d.1)) =
        fun d => (extendIndex hpos a).1 (Γ.edge d.1) := funext fun d => hl _ fun hd =>
      hv (d.2 ▸ plaquetteHasVertex_of_plaquetteHasLink d.1 hd)
    refine (configOfIndex_vertex_iff _ _ v ((boundaryWord_far hv a.1).trans
      (boundaryWord_far hv b.1).symm) hlv).2 ?_
    simp only [extendIndex, dif_neg hv]
    rfl
  refine (plaquetteColumn_configOfIndex B p _ _).trans ((dif_pos ⟨hl, hfar⟩).trans
    (loopAmplitude_congr rfl rfl (fun v => ?_) fun v => ?_))
  all_goals simp [extendIndex, v.2]

/-- A row of the matrix of string nets at a state of the boundary vanishes off such states. -/
theorem exists_extendIndex_eq (a : LocalIndex Γ o first p l₀)
    {c : ∀ s : D ⊕ V, SplitEdgeSite C Γ o first true s}
    (h : plaquetteColumn Γ o first B.1 (scalarDim_re_pos IsUnitarySphericalFusion.isUnitaryPivotal)
      (fun W => linearIndependent_of_comp_dagger (B.1 W) (B.2 W)) p
      (configOfIndex (extendIndex hpos a)) c ≠ 0) :
    ∃ b : LocalIndex Γ o first p l₀, configOfIndex (extendIndex hpos b) = c := by
  have hc : IsNet c := by
    by_contra hc
    exact h ((sum_plaquetteColumn_smul_netState B.1 _ _ p _).1 c hc)
  obtain ⟨r, rfl⟩ : ∃ r, configOfIndex r = c :=
    ⟨indexOfConfig ⟨c, hc⟩, congrArg Subtype.val ((netEquiv C Γ o first).right_inv ⟨c, hc⟩)⟩
  rw [plaquetteColumn_configOfIndex] at h
  split_ifs at h with hr
  swap
  · exact absurd rfl h
  let b : LocalIndex Γ o first p l₀ := ⟨⟨r.1, fun e he => (hr.1 e he).trans (a.1.2 e he)⟩,
    fun v => r.2 v.1⟩
  refine ⟨b, congrArg configOfIndex (Sigma.ext rfl (heq_of_eq (funext fun v => Fin.ext ?_)))⟩
  by_cases hv : PlaquetteHasVertex Γ p v
  · simp [extendIndex, b, hv]
  · have h2 : ((configOfIndex r (Sum.inr v)).2 : ℕ) =
        ((configOfIndex (extendIndex hpos a) (Sum.inr v)).2 : ℕ) :=
      congrArg (fun x : SplitEdgeSite C Γ o first true (Sum.inr v) => (x.2 : ℕ)) (hr.2 v hv)
    simp only [configOfIndex, extendIndex, Fin.val_cast, dif_neg hv] at h2 ⊢
    exact h2.symm

include hpos in
/-- When the fixed labels leave a non-zero space at every vertex away from the boundary, the
matrix is an orthogonal projection. -/
theorem localMatrix_projection_of_pos [Fintype (LocalIndex Γ o first p l₀)] [Fintype F]
    (a b : LocalIndex Γ o first p l₀) :
    conj (localMatrix Γ o first B p b a) = localMatrix Γ o first B p a b ∧
      ∑ r, localMatrix Γ o first B p a r * localMatrix Γ o first B p r b =
        localMatrix Γ o first B p a b := by
  have : IsSpherical C := inferInstance
  simp only [← plaquetteColumn_extendIndex B hpos]
  refine ⟨conj_plaquetteColumn IsUnitarySphericalFusion.isUnitaryPivotal B.1 B.2 p _ _, ?_⟩
  have hidem := congrFun (congrFun (isIdempotentElem_plaquetteMatrix B.1
      (scalarDim_re_pos IsUnitarySphericalFusion.isUnitaryPivotal)
      (fun W => linearIndependent_of_comp_dagger (B.1 W) (B.2 W)) (Γ := Γ) (o := o)
      (first := first) p).eq (configOfIndex (extendIndex hpos b)))
      (configOfIndex (extendIndex hpos a))
  simp only [Matrix.mul_apply, Matrix.of_apply] at hidem
  refine Eq.trans ?_ hidem
  have hinj : Function.Injective fun r => configOfIndex (extendIndex hpos r) := fun r r' h =>
    extendIndex_injective hpos ((netEquiv C Γ o first).injective (Subtype.ext h))
  refine Fintype.sum_of_injective _ hinj _ _ (fun c hc => ?_) fun r => mul_comm _ _
  rw [show plaquetteColumn Γ o first B.1 _ _ p (configOfIndex (extendIndex hpos a)) c = 0 from
    by_contra fun h => hc (exists_extendIndex_eq B hpos a h), mul_zero]

end FurtherTheory.StringNet
