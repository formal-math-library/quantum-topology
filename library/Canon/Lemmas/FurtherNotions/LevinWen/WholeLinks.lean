import Canon.Lemmas.FurtherTheory.SplitEdgeLocal.Agreement
import Canon.StringNet.SplitEdge

/-!
# The plaquette operator on configurations of whole links

The matrix elements of the plaquette operator of the Levin–Wen model are the amplitudes of a loop
between the morphisms at the vertices on the boundary of the plaquette. Between configurations
whose spins are all stable they are those of the operator of string nets.

## Main definitions

* `FurtherNotions.LevinWen.LocallyRelated`: the pairs of configurations with a matrix element.

## Main results

* `FurtherNotions.LevinWen.plaquetteColumn_halfConfig`: the two matrices agree.
-/

universe v u t

namespace FurtherNotions.LevinWen

open CategoryTheory MonoidalCategory Autonomous TensorCat DaggerCategory StringNet
  FurtherTheory.StringNet Supplements.LevinWen
open scoped Classical

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C] [PivotalCategoryB C]
  [IsFusion ℂ C]
  {D V E F : Type t} [Fintype D] [Fintype V] [Fintype E]
  {Γ : CombinatorialMapB D V E F} {o : Orientation Γ.dual}
  {first : {a : V → D // ∀ v, Γ.vert (a v) = v}}

/-- The two configurations differ at most on the links and vertices of the boundary of the plaquette
`p`, and the spins there are stable in both. -/
def LocallyRelated (p : F) (c c' : ∀ s : E ⊕ V, SplitEdgeSite C Γ o first false s) : Prop :=
  (∀ e, ¬ PlaquetteHasLink Γ p e → c' (Sum.inl e) = c (Sum.inl e)) ∧
  (∀ v, ¬ PlaquetteHasVertex Γ p v → c' (Sum.inr v) = c (Sum.inr v)) ∧
  ∀ v, PlaquetteHasVertex Γ p v → IsStable c v ∧ IsStable c' v

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] [PivotalCategoryB C] [Fintype V] [Fintype E] in
/-- The same spins are stable in related configurations. -/
theorem _root_.Supplements.LevinWen.isStable_iff_of_locallyRelated {p : F}
    {c c' : ∀ s : E ⊕ V, SplitEdgeSite C Γ o first false s} (h : LocallyRelated p c c') (v : V) :
    IsStable c' v ↔ IsStable c v := by
  by_cases hv : PlaquetteHasVertex Γ p v
  · exact iff_of_true (h.2.2 v hv).2 (h.2.2 v hv).1
  · refine forall_congr' fun d => ?_
    rw [h.2.1 v hv, h.1 (Γ.edge d.1) fun hd =>
      hv (d.2 ▸ plaquetteHasVertex_of_plaquetteHasLink d.1 hd)]

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C] [PivotalCategoryB C]
  [IsFusion ℂ C] [Fintype D] [Fintype V] [Fintype E] in
/-- Frame vectors of equal vertex states are equal. -/
theorem frame_heq (B : ∀ W : C, Fin (Module.finrank ℂ (𝟙_ C ⟶ W)) → (𝟙_ C ⟶ W)) {ι : Type*}
    {W : ι → C} {x y : Σ i, Fin (Module.finrank ℂ (𝟙_ C ⟶ W i))} (h : y = x) {U U' : C}
    (hU : W x.1 = U) (hU' : W y.1 = U') (hUU : U' = U) :
    HEq (B _ y.2 ≫ eqToHom hU') (B _ x.2 ≫ eqToHom hU) := by
  subst h hU hUU
  rfl

/-- The amplitude depends only on the labels and the morphisms at the vertices of the boundary. -/
theorem loopAmplitude_congr [DaggerCategory C] [IsUnitarySphericalFusion C] {p : F} {l₁ l₂ l₁' l₂' :
    E → SimpleClass C}
    (h : l₁ = l₂) (h' : l₁' = l₂')
    {hl₁ : ∀ e, ¬ PlaquetteHasLink Γ p e → l₁' e = l₁ e}
    {hl₂ : ∀ e, ¬ PlaquetteHasLink Γ p e → l₂' e = l₂ e} {ψ₁ χ₁ ψ₂ χ₂}
    (hψ : ∀ v, HEq (ψ₁ v) (ψ₂ v)) (hχ : ∀ v, HEq (χ₁ v) (χ₂ v)) :
    loopAmplitude Γ o first p l₁ l₁' hl₁ ψ₁ χ₁ = loopAmplitude Γ o first p l₂ l₂' hl₂ ψ₂ χ₂ := by
  subst h h'
  rw [funext fun v => eq_of_heq (hψ v), funext fun v => eq_of_heq (hχ v)]

variable [DaggerCategory C] [IsUnitarySphericalFusion C]
  (B : {B : ∀ W : C, Fin (Module.finrank ℂ (𝟙_ C ⟶ W)) → (𝟙_ C ⟶ W) //
    ∀ W, IsOrthonormalFamily (B W)})

/-- The configuration of whole links of a labelling with indices at the vertices. -/
noncomputable def wholeConfig (q : NetIndex C Γ o first) :
    ∀ s : E ⊕ V, SplitEdgeSite C Γ o first false s
  | Sum.inl e => ULift.up (q.1 e)
  | Sum.inr v => configOfIndex q (Sum.inr v)

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] [PivotalCategoryB C] [Fintype V] [Fintype E]
    [DaggerCategory C] [IsUnitarySphericalFusion C] in
/-- The configuration of whole links shows the configuration without defects. -/
theorem halfConfig_wholeConfig (q : NetIndex C Γ o first) :
    halfConfig false (wholeConfig q) = configOfIndex q :=
  funext fun s => by rcases s with h | v <;> rfl

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] [PivotalCategoryB C] [Fintype V] [Fintype E]
    [DaggerCategory C] [IsUnitarySphericalFusion C] in
/-- A configuration whose spins are all stable is that of a labelling with indices. -/
theorem exists_wholeConfig_eq (c : ∀ s : E ⊕ V, SplitEdgeSite C Γ o first false s)
    (hc : ∀ v, IsStable c v) :
    ∃ q : NetIndex C Γ o first, wholeConfig q = c := by
  refine ⟨⟨fun e => (c (Sum.inl e)).down, fun v => Fin.cast
    (congrArg (fun W => Module.finrank ℂ (𝟙_ C ⟶ W)) ((congrArg (vertexWord C Γ o first v)
      (funext (hc v))).trans (vertexWord_edge (fun e => (c (Sum.inl e)).down) v)))
      (c (Sum.inr v)).2⟩, ?_⟩
  funext s
  rcases s with e | v
  · rfl
  · exact Sigma.ext (funext (hc v)).symm ((Fin.heq_ext_iff
      (congrArg (fun x => Module.finrank ℂ (𝟙_ C ⟶ vertexWord C Γ o first v x))
        (funext (hc v)).symm)).2 rfl)

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] [PivotalCategoryB C] [Fintype V] [Fintype E]
    [IsUnitarySphericalFusion C] in
/-- The vertex morphism of the configuration of a labelling is the frame vector of its index. -/
theorem _root_.Supplements.LevinWen.stableVertex_wholeConfig (q : NetIndex C Γ o first) (v : V)
    (h : IsStable (wholeConfig q) v) : stableVertex B.1 (wholeConfig q) v h = B.1 _ (q.2 v) :=
  (frame_comp_eqToHom B.1 _ _).trans (congrArg _ (Fin.ext rfl))

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] [PivotalCategoryB C] [Fintype V] [Fintype E]
    [DaggerCategory C] [IsUnitarySphericalFusion C] in
/-- The halves of a whole link agree. -/
theorem linkAgrees_halfConfig (c : ∀ s : E ⊕ V, SplitEdgeSite C Γ o first false s) (e : E) :
    LinkAgrees (halfConfig false c) e := fun h _ =>
  congrArg (fun e => (c (Sum.inl e)).down) (Γ.edge_flip_eq h)

/-- Between related configurations the matrix element is the amplitude of the loop. -/
theorem _root_.Supplements.LevinWen.plaquetteEntry_of_locallyRelated {p : F}
    {c c' : ∀ s : E ⊕ V, SplitEdgeSite C Γ o first false s} (h : LocallyRelated p c c') :
    plaquetteEntry B p c c' = loopAmplitude Γ o first p (fun e => (c (Sum.inl e)).down)
      (fun e => (c' (Sum.inl e)).down) (fun e he => congrArg ULift.down (h.1 e he))
      (fun v => stableVertex B.1 c v.1 (h.2.2 v.1 v.2).1)
      fun v => stableVertex B.1 c' v.1 (h.2.2 v.1 v.2).2 :=
  dif_pos h

/-- Between configurations that are not related the matrix element is zero. -/
theorem _root_.Supplements.LevinWen.plaquetteEntry_eq_zero {p : F}
    {c c' : ∀ s : E ⊕ V, SplitEdgeSite C Γ o first false s} (h : ¬ LocallyRelated p c c') :
    plaquetteEntry B p c c' = 0 :=
  dif_neg h

/-- Configurations with a matrix element that is not zero differ on the boundary at most. -/
theorem locallyRelated_of_ne_zero {p : F} {c c' : ∀ s : E ⊕ V, SplitEdgeSite C Γ o first false s}
    (h : plaquetteEntry B p c c' ≠ 0) : LocallyRelated p c c' :=
  by_contra fun h' => h (plaquetteEntry_eq_zero B h')

/-- The matrix element between the configurations of two labellings with indices. -/
theorem _root_.Supplements.LevinWen.plaquetteEntry_wholeConfig (p : F)
    (q q' : NetIndex C Γ o first) : plaquetteEntry B p (wholeConfig q) (wholeConfig q') =
      if h : (∀ e, ¬ PlaquetteHasLink Γ p e → q'.1 e = q.1 e) ∧ ∀ v, ¬ PlaquetteHasVertex Γ p v →
          configOfIndex q' (Sum.inr v) = configOfIndex q (Sum.inr v) then
        loopAmplitude Γ o first p q.1 q'.1 h.1 (fun v => B.1 _ (q.2 v.1)) fun v => B.1 _ (q'.2 v.1)
      else 0 := by
  split_ifs with h
  · refine (plaquetteEntry_of_locallyRelated B ⟨fun e he => congrArg ULift.up (h.1 e he), h.2,
      fun _ _ => ⟨fun _ => rfl, fun _ => rfl⟩⟩).trans ?_
    simp only [stableVertex_wholeConfig]
    rfl
  · exact plaquetteEntry_eq_zero B fun h' =>
      h ⟨fun e he => congrArg ULift.down (h'.1 e he), h'.2.1⟩

/-- **The plaquette matrix of string nets is the local one.** On configurations of whole links in
which every spin is stable the plaquette operator has the matrix of the operator of string nets. -/
theorem plaquetteColumn_halfConfig (p : F)
    (c c' : ∀ s : E ⊕ V, SplitEdgeSite C Γ o first false s)
    (hc : ∀ v, IsStable c v) (hc' : ∀ v, IsStable c' v) :
    plaquetteColumn Γ o first B.1 (scalarDim_re_pos IsUnitarySphericalFusion.isUnitaryPivotal)
        (fun W => linearIndependent_of_comp_dagger (B.1 W) (B.2 W)) p
        (halfConfig false c) (halfConfig false c') = plaquetteEntry B p c c' := by
  obtain ⟨q, rfl⟩ := exists_wholeConfig_eq c hc
  obtain ⟨q', rfl⟩ := exists_wholeConfig_eq c' hc'
  rw [halfConfig_wholeConfig, halfConfig_wholeConfig, plaquetteEntry_wholeConfig]
  exact plaquetteColumn_configOfIndex B p q q'

end FurtherNotions.LevinWen
