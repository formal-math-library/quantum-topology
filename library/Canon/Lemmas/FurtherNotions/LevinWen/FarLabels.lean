import Canon.Lemmas.FurtherTheory.SplitEdgeLocal.DoubleTransfer

/-!
# The amplitude of a loop does not see labels away from the plaquette

The amplitude of a loop around a plaquette depends on the labels of the links at the vertices on the
boundary of the plaquette and on the morphisms at these vertices, and on nothing else.

## Main results

* `FurtherNotions.LevinWen.loopAmplitude_congr_near`: the amplitudes for two labellings that agree near
  the plaquette.
-/

universe v u t

namespace FurtherNotions.LevinWen

open CategoryTheory MonoidalCategory Autonomous TensorCat StateSum DaggerCategory StringNet
  FurtherTheory.StringNet
open scoped Classical

/-- The word of a vertex depends only on the colours of the links there. -/
theorem boundaryWord_congr_near {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [RightRigidCategory C] {D V E F : Type t} [Fintype D] {Γ : CombinatorialMapB D V E F}
    {o : Orientation Γ.dual} {first : {a : V → D // ∀ v, Γ.vert (a v) = v}} {X X' : E → C} {v : V}
    (hX : ∀ d, Γ.vert d = v → X' (Γ.edge d) = X (Γ.edge d)) :
    boundaryWord Γ.dual o (fun v => Γ.flip (first.1 v)) X v =
      boundaryWord Γ.dual o (fun v => Γ.flip (first.1 v)) X' v :=
  (boundaryWord_rename (M := Γ.dual) (M' := Γ.dual) (o := o) (o' := o) (φ := id)
    (base' := fun v => Γ.flip (first.1 v)) (f' := v) (dual_face_first (Γ := Γ) (first := first))
    (fun _ _ => rfl) (fun _ _ _ _ h => h) rfl (fun _ _ => rfl) fun d hd =>
      (congrArg X' (Γ.edge_flip_eq d).symm).trans ((hX _ hd).trans
        (congrArg X (Γ.edge_flip_eq d)))).symm

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C] [PivotalCategoryB C]
  [IsFusion ℂ C] [DaggerCategory C]
  {D V E F : Type t} [Fintype D] [Fintype V] [Fintype E]
  {Γ : CombinatorialMapB D V E F} {o : Orientation Γ.dual}
  {first : {a : V → D // ∀ v, Γ.vert (a v) = v}} {p : F} {l l' m m' : E → SimpleClass C}
  {hl : ∀ e, ¬ PlaquetteHasLink Γ p e → l' e = l e}
  {hm : ∀ e, ¬ PlaquetteHasLink Γ p e → m' e = m e}
  (h : ∀ d, PlaquetteHasVertex Γ p (Γ.vert d) → m (Γ.edge d) = l (Γ.edge d))
  (h' : ∀ d, PlaquetteHasVertex Γ p (Γ.vert d) → m' (Γ.edge d) = l' (Γ.edge d))
  {ψ : ∀ v : {v // PlaquetteHasVertex Γ p v}, 𝟙_ C ⟶
    boundaryWord Γ.dual o (fun v => Γ.flip (first.1 v)) (fun e => (l e).out) v.1}
  {χ : ∀ v : {v // PlaquetteHasVertex Γ p v}, 𝟙_ C ⟶
    boundaryWord Γ.dual o (fun v => Γ.flip (first.1 v)) (fun e => (l' e).out) v.1}
  {ψ' : ∀ v : {v // PlaquetteHasVertex Γ p v}, 𝟙_ C ⟶
    boundaryWord Γ.dual o (fun v => Γ.flip (first.1 v)) (fun e => (m e).out) v.1}
  {χ' : ∀ v : {v // PlaquetteHasVertex Γ p v}, 𝟙_ C ⟶
    boundaryWord Γ.dual o (fun v => Γ.flip (first.1 v)) (fun e => (m' e).out) v.1}
  (hψ : ∀ v, HEq (ψ v) (ψ' v)) (hχ : ∀ v, HEq (χ v) (χ' v))

include h h' hψ hχ in
omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] [Fintype E] in
/-- Merging the loop gives the same pairing at the vertices of the boundary. -/
theorem mergedPairing_congr_near (A : C)
    (x : ∀ e : {e // PlaquetteHasLink Γ p e},
      loopColour o (loopAt p A) (fun e => (l e).out) e.1 ⟶ (l' e.1).out)
    (y : ∀ e : {e // PlaquetteHasLink Γ p e},
      (l' e.1).out ⟶ loopColour o (loopAt p A) (fun e => (l e).out) e.1)
    (x' : ∀ e : {e // PlaquetteHasLink Γ p e},
      loopColour o (loopAt p A) (fun e => (m e).out) e.1 ⟶ (m' e.1).out)
    (y' : ∀ e : {e // PlaquetteHasLink Γ p e},
      (m' e.1).out ⟶ loopColour o (loopAt p A) (fun e => (m e).out) e.1)
    (hx : ∀ e, HEq (x e) (x' e)) (hy : ∀ e, HEq (y e) (y' e)) :
    mergedPairing A hl ψ χ x y = mergedPairing A hm ψ' χ' x' y' := by
  unfold mergedPairing
  refine Finset.prod_congr rfl fun v _ => ?_
  have hn : ∀ d, Γ.dual.face d = v.1 → PlaquetteHasVertex Γ p (Γ.vert (Γ.flip d)) := fun d hd => by
    have := v.2
    rwa [← hd] at this
  have hX : ∀ d, Γ.dual.face d = v.1 → (m (Γ.dual.edge d)).out = (l (Γ.dual.edge d)).out :=
    fun d hd => congrArg (fun x : SimpleClass C => x.out)
      ((congrArg m (Γ.edge_flip_eq d).symm).trans ((h _ (hn d hd)).trans
        (congrArg l (Γ.edge_flip_eq d))))
  have hX' : ∀ d, Γ.dual.face d = v.1 → (m' (Γ.dual.edge d)).out = (l' (Γ.dual.edge d)).out :=
    fun d hd => congrArg (fun x : SimpleClass C => x.out)
      ((congrArg m' (Γ.edge_flip_eq d).symm).trans ((h' _ (hn d hd)).trans
        (congrArg l' (Γ.edge_flip_eq d))))
  have hbase := dual_face_first (Γ := Γ) (first := first)
  have hc := cornerVertex_heq (M := Γ.dual) (M' := Γ.dual) (o := o) (o' := o) (φ := id)
    (base' := fun v => Γ.flip (first.1 v)) (a := loopAt p A) (a' := loopAt p A)
    (X := fun e => (l e).out) (X' := fun e => (m e).out) (f' := v.1) hbase (fun _ _ => rfl)
    (fun _ _ _ _ h => h) rfl (fun _ _ => rfl) (fun _ _ => rfl) hX (hψ v)
  have hcol : ∀ d, Γ.dual.face d = v.1 → loopColour o (loopAt p A) (fun e => (l e).out) (Γ.edge d) =
      loopColour o (loopAt p A) (fun e => (m e).out) (Γ.edge d) := fun d hd =>
    (loopColour_rename (M := Γ.dual) (M' := Γ.dual) (o := o) (o' := o) (φ := id)
      (a := loopAt p A) (a' := loopAt p A) (X := fun e => (l e).out) (X' := fun e => (m e).out)
      (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) hX hd).symm
  have hw : ∀ {X X' : E → C}, (∀ d, Γ.dual.face d = v.1 → X' (Γ.dual.edge d) = X (Γ.dual.edge d)) →
      boundaryWord Γ.dual o (fun v => Γ.flip (first.1 v)) X v.1 =
        boundaryWord Γ.dual o (fun v => Γ.flip (first.1 v)) X' v.1 := fun {X X'} hX =>
    boundaryWord_congr_near fun d hd => (congrArg X' (Γ.edge_flip_eq d).symm).trans
      ((hX _ ((congrArg Γ.vert (Γ.flip_flip d)).trans hd)).trans (congrArg X (Γ.edge_flip_eq d)))
  refine daggerInner_heq (hw hX') (comp_heq rfl (hw fun d hd => (hcol d hd).symm) (hw hX') hc ?_)
    (hχ v)
  refine listMap_iterate_heq (φ := id) (p := fun d => Γ.dual.face d = v.1)
    (fun d => face_next Γ.dual d) (fun _ _ => rfl)
    (A := fun d => signed (o.1 d) (loopColour o (loopAt p A) (fun e => (l e).out) (Γ.edge d)))
    (A' := fun d => signed (o.1 d) (loopColour o (loopAt p A) (fun e => (m e).out) (Γ.edge d)))
    (B := fun d => signed (o.1 d) (l' (Γ.edge d)).out)
    (B' := fun d => signed (o.1 d) (m' (Γ.edge d)).out)
    (fun d hd => signed_eq rfl (hcol d hd)) (fun d hd => signed_eq rfl (hX' d hd).symm)
    (fun d hd => ?_) _ (hbase v.1)
  refine signedMap_heq rfl (hcol d hd) (hX' d hd).symm ?_ ?_
  all_goals
    by_cases he : PlaquetteHasLink Γ p (Γ.edge d)
  · simp only [mergeMaps, id_eq, dif_pos he]
    exact hx _
  · simp only [mergeMaps, id_eq, dif_neg he, farIso]
    exact farIso_heq (hX d hd).symm (hcol d hd) (hX' d hd).symm |>.1
  · simp only [mergeMaps, id_eq, dif_pos he]
    exact hy _
  · simp only [mergeMaps, id_eq, dif_neg he, farIso]
    exact farIso_heq (hX d hd).symm (hcol d hd) (hX' d hd).symm |>.2

variable [IsUnitarySphericalFusion C]

include h h' hψ hχ in
/-- **The amplitude does not see labels away from the plaquette.** -/
theorem loopAmplitude_congr_near :
    loopAmplitude Γ o first p l l' hl ψ χ = loopAmplitude Γ o first p m m' hm ψ' χ' := by
  have hb : ∀ e : {e // PlaquetteHasLink Γ p e}, m e.1 = l e.1 ∧ m' e.1 = l' e.1 := fun e => by
    obtain ⟨d, hd⟩ := Γ.edge_surjective e.1
    have hv := plaquetteHasVertex_of_plaquetteHasLink d (hd.symm ▸ e.2)
    rw [← hd]
    exact ⟨h d hv, h' d hv⟩
  unfold loopAmplitude
  refine congrArg _ (finsum_congr fun i => congrArg _ (congrArg₂ (· * ·) ?_ ?_))
  · refine Finset.prod_congr rfl fun e he => ?_
    have := hb ⟨e, (Finset.mem_filter.1 he).2⟩
    rw [this.1, this.2]
  · have hX : ∀ e : {e // PlaquetteHasLink Γ p e},
        loopColour o (loopAt p i.out) (fun e => (l e).out) e.1 =
          loopColour o (loopAt p i.out) (fun e => (m e).out) e.1 := fun e => by
      rw [loopColour, loopColour, (hb e).1]
    have hY : ∀ e : {e // PlaquetteHasLink Γ p e}, (l' e.1).out = (m' e.1).out := fun e => by
      rw [(hb e).2]
    refine (sum_prod_loopedVertex_eq (l := l) (l' := l') (ι := fun e => Fin (Module.finrank ℂ
        (loopColour o (loopAt p i.out) (fun e => (m e).out) e.1 ⟶ (m' e.1).out))) i.out hl ψ χ
      (fun e j => eqToHom (hX e) ≫ traceBasis ℂ _ _ j ≫ eqToHom (hY e).symm)
      (fun e j => eqToHom (hY e) ≫ traceDualBasis ℂ _ _ j ≫ eqToHom (hX e).symm)
      fun e => isDualPair_eqToHom (hX e) (hY e) (isDualPair_traceBasis ℂ _ _)).trans ?_
    refine Eq.trans ?_ (sum_prod_loopedVertex_eq (l := m) (l' := m') i.out hm ψ' χ'
      (fun e j => traceBasis ℂ _ _ j) (fun e j => traceDualBasis ℂ _ _ j)
      fun e => isDualPair_traceBasis ℂ _ _).symm
    exact Finset.sum_congr rfl fun j _ => mergedPairing_congr_near h h' hψ hχ i.out _ _ _ _
      (fun e => eqToHom_comp_heq _ _ _) fun e => eqToHom_comp_heq _ _ _

end FurtherNotions.LevinWen
