import Canon.Lemmas.FurtherTheory.SplitEdgeLocal.UnitWalk
import Canon.Lemmas.StringNet.FaceConfig
import Canon.Lemmas.StringNet.LoopedVertex
import Canon.Lemmas.StringNet.PlaquetteAlgebra
import Canon.Lemmas.StringNet.Project
import Canon.Lemmas.StringNet.Resolution
import Canon.Lemmas.StringNet.SplitEdgeHermitian
import Canon.Lemmas.StringNet.StateSumLoops
import Canon.TensorCat.OrthonormalFamily
import Canon.TensorCat.UnitarySpherical

/-!
# The matrix of a plaquette operator, by merging a loop into the links

The plaquette operator of string nets adds a loop around the puncture in a plaquette. Merged into
the links on the boundary of the plaquette, the loop changes only the morphisms at the vertices of
the boundary, so the matrix of the operator in the basis of nets is a sum over the colours of the
loop and dual bases of the trace pairing at these links.

## Main results

* `FurtherTheory.StringNet.loops_loopAt_mk`: a loop around a plaquette, merged into the links of
  its boundary.
* `FurtherTheory.StringNet.plaquetteColumn_configOfIndex`: the matrix of the plaquette operator.
-/

universe v u t

namespace FurtherTheory.StringNet

open CategoryTheory MonoidalCategory Autonomous TensorCat TensorNetwork StateSum DaggerCategory
  _root_.StringNet
open scoped Classical TensorProduct

section Cast

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- A product of identifications is an identification. -/
theorem listMap_eqToHom_eq {L : Type*} {A A' : L → C} (g : ∀ x, A x ⟶ A' x) :
    ∀ (l : List L) (_ : ∀ x ∈ l, ∃ e : A x = A' x, g x = eqToHom e)
      (e : listObj A l = listObj A' l), listMap g l = eqToHom e
  | [], _, _ => (eqToHom_refl _ _).symm
  | x :: l, h, e => by
    have key : ∀ (X X' Y Y' : C) (a : X = X') (b : Y = Y') (c : X ⊗ Y = X' ⊗ Y'),
        (eqToHom a ⊗ₘ eqToHom b) = eqToHom c := by
      intro X X' Y Y' a b c
      subst a b
      simp
    obtain ⟨ex, hx⟩ := h x List.mem_cons_self
    have hl : listObj A l = listObj A' l := by
      have : ∀ l : List L, (∀ y ∈ l, A y = A' y) → listObj A l = listObj A' l := by
        intro l hl
        induction l with
        | nil => rfl
        | cons a l ih =>
          change A a ⊗ listObj A l = A' a ⊗ listObj A' l
          rw [hl a List.mem_cons_self, ih fun y hy => hl y (List.mem_cons_of_mem a hy)]
      exact this l fun y hy => (h y (List.mem_cons_of_mem x hy)).fst
    rw [listMap_cons, hx,
      listMap_eqToHom_eq g l (fun y hy => h y (List.mem_cons_of_mem x hy)) hl]
    exact key _ _ _ _ ex hl e

end Cast

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C] [PivotalCategoryB C]
  [IsFusion ℂ C]
  {D V E F : Type t} [Fintype D] [Fintype V] [Fintype E] [Fintype F]
  {Γ : CombinatorialMapB D V E F} {o : Orientation Γ.dual}
  {first : {a : V → D // ∀ v, Γ.vert (a v) = v}}

omit [Fintype V] [Fintype E] [Fintype F] in
/-- The first sides of the cells of the vertices. -/
theorem dual_face_first (v : V) : Γ.dual.face (Γ.flip (first.1 v)) = v :=
  (congrArg Γ.vert (Γ.flip_flip (first.1 v))).trans (first.2 v)

/-- Away from the boundary of the plaquette the strand next to the loop is the strand. -/
noncomputable def farIso {p : F} (A : C) (l l' : E → SimpleClass C)
    (hl : ∀ e, ¬ PlaquetteHasLink Γ p e → l' e = l e) {e : E}
    (he : ¬ PlaquetteHasLink Γ p e) :
    loopColour o (loopAt p A) (fun e => (l e).out) e ≅ (l' e).out :=
  eqToIso (loopColour_eq_of_not_plaquetteHasLink he A fun e => (l e).out) ≪≫
    (unitLegIso C (l e).out).symm ≪≫ eqToIso (congrArg (fun x : SimpleClass C => x.out)
        (hl e he).symm)

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] [Fintype V] [Fintype E] [Fintype F] in
/-- A loop does not change the label of a link away from its plaquette. -/
theorem finrank_hom_eq_zero_of_far {p : F} (A : C) {l l' : E → SimpleClass C} {e : E}
    (he : ¬ PlaquetteHasLink Γ p e) (hne : l' e ≠ l e) :
    Module.finrank ℂ (loopColour o (loopAt p A) (fun e => (l e).out) e ⟶ (l' e).out) = 0 := by
  have hker : Limits.HasKernels C := IsLocallyFinite.hasKernels ℂ C
  have : Subsingleton ((l e).out ⟶ (l' e).out) := SimpleClass.homOrthogonal_out (Ne.symm hne)
  let i := eqToIso (loopColour_eq_of_not_plaquetteHasLink (o := o) he A fun e => (l e).out) ≪≫
    (unitLegIso C (l e).out).symm
  rw [(Linear.homCongr ℂ i (Iso.refl _)).finrank_eq, Module.finrank_zero_of_subsingleton]

omit [Fintype V] [Fintype E] [Fintype F] in
/-- Away from the boundary of the plaquette the space of a strand is one-dimensional and the
identification, with the inverse of the dimension, is a dual pair. -/
theorem isDualPair_far {p : F} (A : C) (l l' : E → SimpleClass C)
    (hl : ∀ e, ¬ PlaquetteHasLink Γ p e → l' e = l e) {e : E}
    (he : ¬ PlaquetteHasLink Γ p e) :
    IsDualPair (tracePairing (scalarTraceForm ℂ)
        (loopColour o (loopAt p A) (fun e => (l e).out) e) (l' e).out)
      (fun _ : Fin (Module.finrank ℂ
          (loopColour o (loopAt p A) (fun e => (l e).out) e ⟶ (l' e).out)) =>
        (farIso A l l' hl he).hom)
      (fun _ => (PivotalCategoryB.scalarDim ℂ (l' e).out)⁻¹ • (farIso A l l' hl he).inv) := by
  let u := farIso (o := o) A l l' hl he
  have hd : PivotalCategoryB.scalarDim ℂ (l' e).out ≠ 0 :=
    scalarDim_ne_zero_of_simple ℂ ‹_› _
  have hone : Module.finrank ℂ (loopColour o (loopAt p A) (fun e => (l e).out) e ⟶ (l' e).out) =
      1 := by
    rw [(Linear.homCongr ℂ u (Iso.refl _)).finrank_eq, finrank_eq_one_iff_of_nonzero' (𝟙 _)
      (id_nonzero _)]
    intro w
    obtain ⟨c, rfl⟩ := IsLocallyFinite.exists_eq_smul_id_of_simple ℂ (l' e).out inferInstance w
    exact ⟨c, rfl⟩
  have htr : scalarTraceForm ℂ _ ((farIso (o := o) A l l' hl he).hom ≫
      (farIso (o := o) A l l' hl he).inv) = PivotalCategoryB.scalarDim ℂ (l' e).out := by
    rw [scalarTraceForm_comp_comm, Iso.inv_hom_id,
      scalarTraceForm_id ℂ (IsFusion.unit_end (k := ℂ) (C := C))]
  refine ⟨fun x => ?_, fun y => ?_⟩
  · obtain ⟨c, hc⟩ := IsLocallyFinite.exists_eq_smul_id_of_simple ℂ (l' e).out inferInstance
      (u.inv ≫ x)
    obtain rfl : x = c • u.hom := by
      rw [← Iso.hom_inv_id_assoc u x, hc, Linear.comp_smul, Category.comp_id]
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, tracePairing_apply, u, htr,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, hone, one_smul]
    rw [mul_left_comm, inv_mul_cancel₀ hd, mul_one]
  · obtain ⟨c, hc⟩ := IsLocallyFinite.exists_eq_smul_id_of_simple ℂ (l' e).out inferInstance
      (y ≫ u.hom)
    obtain rfl : y = c • u.inv := by
      rw [← Category.comp_id y, ← u.hom_inv_id, ← Category.assoc, hc, Linear.smul_comp,
        Category.id_comp]
    simp only [map_smul, smul_eq_mul, tracePairing_apply, u, htr, smul_smul,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, hone, one_smul]
    rw [mul_assoc, mul_inv_cancel₀ hd, mul_one]

omit [Fintype V] [Fintype E] [Fintype F] in
/-- At a vertex away from the plaquette the loop changes nothing. -/
theorem loopedVertex_of_not_plaquetteHasVertex {p : F} (A : C) (l l' : E → SimpleClass C)
    (hl : ∀ e, ¬ PlaquetteHasLink Γ p e → l' e = l e)
    (s : ∀ e, Fin (Module.finrank ℂ
      (loopColour o (loopAt p A) (fun e => (l e).out) e ⟶ (l' e).out)))
    {v : V} (hv : ¬ PlaquetteHasVertex Γ p v)
    (ψ : 𝟙_ C ⟶ boundaryWord Γ.dual o (fun v => Γ.flip (first.1 v)) (fun e => (l e).out) v)
    (he : boundaryWord Γ.dual o (fun v => Γ.flip (first.1 v)) (fun e => (l e).out) v =
      boundaryWord Γ.dual o (fun v => Γ.flip (first.1 v)) (fun e => (l' e).out) v) :
    loopedVertex Γ o first p A l l' hl s v ψ = ψ ≫ eqToHom he := by
  have hfar : ∀ d ∈ walk Γ.dual (Γ.flip (first.1 v)), ¬ PlaquetteHasLink Γ p (Γ.edge d) :=
    fun d hd => not_plaquetteHasLink_of_face hv ((mem_walk_base_iff Γ.dual dual_face_first v d).1
        hd)
  let g : ∀ e, (l e).out ⟶ loopColour o (loopAt p A) (fun e => (l e).out) e := fun e =>
    if h : PlaquetteHasLink Γ p e then 0 else (unitLegIso C (l e).out).hom ≫
      eqToHom (loopColour_eq_of_not_plaquetteHasLink h A fun e => (l e).out).symm
  let g' : ∀ e, loopColour o (loopAt p A) (fun e => (l e).out) e ⟶ (l e).out := fun e =>
    if h : PlaquetteHasLink Γ p e then 0 else
      eqToHom (loopColour_eq_of_not_plaquetteHasLink h A fun e => (l e).out) ≫
        (unitLegIso C (l e).out).inv
  have key := cornerVertex_eq_of_unit_walk o (fun v => Γ.flip (first.1 v)) (loopAt p A)
    (fun e => (l e).out) v
    (fun d hd => ⟨loopAt_of_ne (fun h => hfar d hd ⟨d, h, rfl⟩) A,
      loopAt_of_ne (fun h => hfar d hd ⟨Γ.flip d,
        (vert_flip_eq_vert_next Γ.dual d).trans h, Γ.edge_flip_eq d⟩) A⟩)
    (fun d hd => loopColour_eq_of_not_plaquetteHasLink (hfar d hd) A fun e => (l e).out) g g'
    (fun d hd => ⟨dif_neg (hfar d hd), dif_neg (hfar d hd)⟩) ψ
  unfold loopedVertex
  rw [key]
  refine (Category.assoc _ _ _).trans (congrArg (ψ ≫ ·)
    ((listMap_comp _ _ _).symm.trans (listMap_eqToHom_eq _ _ (fun d hd => ?_) he)))
  have hd' := hfar d hd
  have hee : (l (Γ.edge d)).out = (l' (Γ.edge d)).out :=
    congrArg (fun x : SimpleClass C => x.out) (hl _ hd').symm
  refine ⟨congrArg (signed (o.1 d)) hee, ?_⟩
  refine (signedMap_comp _ _ _ _ _).trans ?_
  have h₁ : g (Γ.edge d) ≫ (linkChange Γ p (Γ.edge d) (fun he => farIso A l l' hl he) (s
      (Γ.edge d))).1 =
      eqToHom hee := by
    simp [g, linkChange, farIso, hd']
  have h₂ : (linkChange Γ p (Γ.edge d) (fun he => farIso A l l' hl he) (s (Γ.edge d))).2 ≫ g'
      (Γ.edge d) =
      eqToHom hee.symm := by
    simp [g', linkChange, farIso, hd']
  refine (congrArg₂ (signedMap (o.1 d)) h₁ h₂).trans ?_
  have : ∀ (b : Bool) {X Y : C} (h : X = Y) (h' : Y = X) (e : signed b X = signed b Y),
      signedMap b (eqToHom h) (eqToHom h') = eqToHom e := by
    intro b X Y h h' e
    subst h
    simp
  exact this _ hee hee.symm _

section Loop

variable {p : F} (A : C) (l : E → SimpleClass C)
  (ψ : ∀ v, 𝟙_ C ⟶ boundaryWord Γ.dual o (fun v => Γ.flip (first.1 v)) (fun e => (l e).out) v)

omit [Fintype V] [Fintype F] in
/-- The change of colours from a graph with a loop around a plaquette to labels of the links
vanishes unless the labels agree away from the boundary, and then is the sum over the dual bases
on the boundary, divided by the dimensions away from it. -/
theorem graphClass_project_loop (l' : E → SimpleClass C) :
    graphClass ℂ Γ.dual o _ (fun e => (l' e).out)
        (toMixedSpace ℂ Γ.dual o _ (fun e => (l' e).out)
          (project ℂ Γ.dual o (fun v => Γ.flip (first.1 v))
            (loopColour o (loopAt p A) fun e => (l e).out) (fun e => (l' e).out)
            (PiTensorProduct.tprod ℂ fun v => cornerVertex o (fun v => Γ.flip (first.1 v))
              (loopAt p A) (fun _ => η_ _ _) (fun e => (l e).out) v (ψ v)))) =
      if hl : ∀ e, ¬ PlaquetteHasLink Γ p e → l' e = l e then
        (∏ e, if PlaquetteHasLink Γ p e then 1
            else (PivotalCategoryB.scalarDim ℂ (l' e).out)⁻¹ : ℂ) •
          ∑ s, mk ℂ Γ.dual o _ (fun e => (l' e).out)
            (fun v => loopedVertex Γ o first p A l l' hl s v (ψ v))
      else 0 := by
  split_ifs with hl
  · let c : E → ℂ := fun e => if PlaquetteHasLink Γ p e then 1
      else (PivotalCategoryB.scalarDim ℂ (l' e).out)⁻¹
    let b : ∀ e, Fin (Module.finrank ℂ
        (loopColour o (loopAt p A) (fun e => (l e).out) e ⟶ (l' e).out)) →
        (loopColour o (loopAt p A) (fun e => (l e).out) e ⟶ (l' e).out) :=
      fun e s => (linkChange Γ p e (fun he => farIso A l l' hl he) s).1
    let b' : ∀ e, Fin (Module.finrank ℂ
        (loopColour o (loopAt p A) (fun e => (l e).out) e ⟶ (l' e).out)) →
        ((l' e).out ⟶ loopColour o (loopAt p A) (fun e => (l e).out) e) :=
      fun e s => (linkChange Γ p e (fun he => farIso A l l' hl he) s).2
    have hpair : ∀ e, IsDualPair (tracePairing (scalarTraceForm ℂ)
        (loopColour o (loopAt p A) (fun e => (l e).out) e) (l' e).out)
        (b e) (fun s => c e • b' e s) := by
      intro e
      by_cases he : PlaquetteHasLink Γ p e
      · simp only [b, b', c, linkChange, dif_pos he, if_pos he, one_smul]
        exact isDualPair_traceBasis ℂ _ _
      · simp only [b, b', c, linkChange, dif_neg he, if_neg he]
        simpa [farIso] using isDualPair_far (o := o) A l l' hl he
    rw [project_eq_sum_mixedSpaceMap ℂ Γ.dual o _ dual_face_first _ _ b
      (fun e s => c e • b' e s) hpair]
    simp only [LinearMap.comp_apply, LinearMap.sum_apply, LinearEquiv.coe_coe,
      LinearEquiv.apply_symm_apply, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hsm : mixedSpaceMap ℂ Γ.dual o (fun v => Γ.flip (first.1 v))
          (fun e => c e • b' e (s e)) (fun e => b e (s e)) =
        (∏ e, c e) • mixedSpaceMap ℂ Γ.dual o (fun v => Γ.flip (first.1 v))
          (fun e => b' e (s e)) (fun e => b e (s e)) :=
      ((mixedSpaceMapMultilinear ℂ Γ.dual o _ dual_face_first _ _ _ _) fun e => b e
          (s e)).map_smul_univ
        c fun e => b' e (s e)
    have h := LinearMap.congr_fun (map_rightComp_listMap_signedMap ℂ Γ.dual o
      (fun v => Γ.flip (first.1 v)) (fun e => b e (s e)) fun e => b' e (s e))
      (PiTensorProduct.tprod ℂ fun v => cornerVertex o (fun v => Γ.flip (first.1 v))
        (loopAt p A) (fun _ => η_ _ _) (fun e => (l e).out) v (ψ v))
    rw [PiTensorProduct.map_tprod] at h
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at h
    rw [hsm, LinearMap.smul_apply, map_smul, ← graphClass_toMixedSpace_tprod]
    refine congrArg (_ • ·) (congrArg _ ?_)
    exact ((LinearEquiv.symm_apply_eq _).1 h.symm).trans rfl
  · push Not at hl
    obtain ⟨e, he, hne⟩ := hl
    have : IsEmpty (∀ e, Fin (Module.finrank ℂ
        (loopColour o (loopAt p A) (fun e => (l e).out) e ⟶ (l' e).out))) :=
      isEmpty_pi.2 ⟨e, by rw [finrank_hom_eq_zero_of_far A he hne]; exact Fin.isEmpty'⟩
    unfold project
    rw [finsum_of_isEmpty, LinearMap.zero_apply, map_zero, map_zero]

omit [Fintype V] [Fintype F] in
/-- **A loop around a plaquette merged into the links of its boundary.** -/
theorem loops_loopAt_mk [Fintype (SimpleClass C)] :
    loops ℂ Γ.dual o (fun v => Γ.flip (first.1 v)) (loopAt p A)
        (mk ℂ Γ.dual o _ (fun e => (l e).out) ψ) =
      ∑ l' : E → SimpleClass C, if hl : ∀ e, ¬ PlaquetteHasLink Γ p e → l' e = l e then
        (∏ e ∈ Finset.univ.filter (PlaquetteHasLink Γ p),
            PivotalCategoryB.scalarDim ℂ (l' e).out) •
          ∑ s, mk ℂ Γ.dual o _ (fun e => (l' e).out)
            (fun v => loopedVertex Γ o first p A l l' hl s v (ψ v))
      else 0 := by
  rw [show loops ℂ Γ.dual o _ (loopAt p A) (mk ℂ Γ.dual o _ (fun e => (l e).out) ψ) =
      mk ℂ Γ.dual o (fun v => Γ.flip (first.1 v)) (loopColour o (loopAt p A) fun e => (l e).out)
        (fun v => cornerVertex o (fun v => Γ.flip (first.1 v)) (loopAt p A) (fun _ => η_ _ _)
          (fun e => (l e).out) v (ψ v)) from loops_mk ℂ Γ.dual o _ _ ⟨_, ψ⟩]
  rw [← graphClass_toMixedSpace_tprod, ← sum_prod_smul_graphClass_project ℂ Γ.dual o _
    dual_face_first]
  refine Finset.sum_congr rfl fun l' _ => ?_
  rw [graphClass_project_loop]
  split_ifs with hl
  · rw [smul_smul, ← Finset.prod_mul_distrib, Finset.prod_filter]
    refine congrArg (· • _) (Finset.prod_congr rfl fun e _ => ?_)
    split_ifs with he
    · exact mul_one _
    · exact mul_inv_cancel₀ (scalarDim_ne_zero_of_simple ℂ ‹_› _)
  · exact smul_zero _

end Loop

section Matrix

variable [DaggerCategory C] [IsUnitarySphericalFusion C]
  (B : {B : ∀ W : C, Fin (Module.finrank ℂ (𝟙_ C ⟶ W)) → (𝟙_ C ⟶ W) //
    ∀ W, IsOrthonormalFamily (B W)})

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] [PivotalCategoryB C] [Fintype V] [Fintype E]
    [Fintype F] [DaggerCategory C]
    [IsUnitarySphericalFusion C] in
/-- The indices of two labellings with equal labels at a vertex are equal exactly when the
configurations agree at the vertex. -/
theorem configOfIndex_vertex_iff (q q' : NetIndex C Γ o first) (v : V)
    (h : boundaryWord Γ.dual o (fun v => Γ.flip (first.1 v)) (fun e => (q.1 e).out) v =
      boundaryWord Γ.dual o (fun v => Γ.flip (first.1 v)) (fun e => (q'.1 e).out) v)
    (hl : (fun d : {d : D // Γ.vert d = v} => q'.1 (Γ.edge d.1)) = fun d => q.1 (Γ.edge d.1)) :
    configOfIndex q' (Sum.inr v) = configOfIndex q (Sum.inr v) ↔
      Fin.cast (congrArg (fun W => Module.finrank ℂ (𝟙_ C ⟶ W)) h) (q.2 v) = q'.2 v := by
  have hn : Module.finrank ℂ (𝟙_ C ⟶ vertexWord C Γ o first v fun d => q'.1 (Γ.edge d.1)) =
      Module.finrank ℂ (𝟙_ C ⟶ vertexWord C Γ o first v fun d => q.1 (Γ.edge d.1)) :=
    congrArg (fun x => Module.finrank ℂ (𝟙_ C ⟶ vertexWord C Γ o first v x)) hl
  constructor
  · intro e
    have h2 : ((configOfIndex q' (Sum.inr v)).2 : ℕ) = ((configOfIndex q (Sum.inr v)).2 : ℕ) :=
      congrArg (fun x : SplitEdgeSite C Γ o first true (Sum.inr v) => (x.2 : ℕ)) e
    exact Fin.ext h2.symm
  · intro e
    exact Sigma.ext hl ((Fin.heq_ext_iff hn).2 (congrArg Fin.val e).symm)

omit [IsUnitarySphericalFusion C] [Fintype F] in
/-- The sum over the dual bases of the pairings at all vertices, and at the vertices of the
boundary only. -/
theorem sum_prod_daggerInner_loopedVertex {p : F} (A : C) (q q' : NetIndex C Γ o first)
    (hl : ∀ e, ¬ PlaquetteHasLink Γ p e → q'.1 e = q.1 e) :
    ∑ s, ∏ v, daggerInner (loopedVertex Γ o first p A q.1 q'.1 hl s v (B.1 _ (q.2 v)))
        (B.1 _ (q'.2 v)) =
      (if ∀ v, ¬ PlaquetteHasVertex Γ p v → configOfIndex q' (Sum.inr v) = configOfIndex q (Sum.inr
        v)
        then 1 else 0) *
        ∑ s, ∏ v : {v // PlaquetteHasVertex Γ p v},
          daggerInner (loopedVertex Γ o first p A q.1 q'.1 hl s v.1 (B.1 _ (q.2 v.1)))
            (B.1 _ (q'.2 v.1)) := by
  have := IsFusion.simple_unit ℂ C
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← Finset.prod_mul_prod_compl (Finset.univ.filter (PlaquetteHasVertex Γ p)), mul_comm]
  congr 1
  · have hfactor : ∀ v, ¬ PlaquetteHasVertex Γ p v →
        daggerInner (loopedVertex Γ o first p A q.1 q'.1 hl s v (B.1 _ (q.2 v)))
          (B.1 _ (q'.2 v)) =
        if configOfIndex q' (Sum.inr v) = configOfIndex q (Sum.inr v) then 1 else 0 := by
      intro v hv
      have hlv : (fun d : {d : D // Γ.vert d = v} => q'.1 (Γ.edge d.1)) =
          fun d => q.1 (Γ.edge d.1) := funext fun d => hl _ fun hd =>
        hv (d.2 ▸ plaquetteHasVertex_of_plaquetteHasLink d.1 hd)
      have hw : boundaryWord Γ.dual o (fun v => Γ.flip (first.1 v)) (fun e => (q.1 e).out) v =
          boundaryWord Γ.dual o (fun v => Γ.flip (first.1 v)) (fun e => (q'.1 e).out) v :=
        (vertexWord_edge q.1 v).symm.trans
          ((congrArg (vertexWord C Γ o first v) hlv.symm).trans (vertexWord_edge q'.1 v))
      rw [loopedVertex_of_not_plaquetteHasVertex A q.1 q'.1 hl s hv _ hw, frame_comp_eqToHom,
        daggerInner_frame B.1 B.2]
      exact if_congr (configOfIndex_vertex_iff q q' v hw hlv).symm rfl rfl
    rw [Finset.prod_congr rfl fun v hv => hfactor v (by simpa using hv)]
    split_ifs with hall
    · exact Finset.prod_eq_one fun v hv => if_pos (hall v (by simpa using hv))
    · push Not at hall
      obtain ⟨v, hv, hne⟩ := hall
      exact Finset.prod_eq_zero (i := v) (by simpa using hv) (if_neg hne)
  · exact (Finset.prod_subtype (Finset.univ.filter (PlaquetteHasVertex Γ p)) (fun v => by simp)
      fun v => daggerInner (loopedVertex Γ o first p A q.1 q'.1 hl s v (B.1 _ (q.2 v)))
        (B.1 _ (q'.2 v)))

omit [Fintype F] in
/-- A graph with simple labels is the combination of the nets of its coefficients in the bases
of the vertex spaces. -/
theorem mk_eq_sum_netState (l : E → SimpleClass C)
    (φ : ∀ v, 𝟙_ C ⟶ boundaryWord Γ.dual o (fun v => Γ.flip (first.1 v)) (fun e => (l e).out) v) :
    mk ℂ Γ.dual o _ (fun e => (l e).out) φ =
      ∑ j : ∀ v, Fin (Module.finrank ℂ (𝟙_ C ⟶ boundaryWord Γ.dual o (fun v => Γ.flip (first.1 v))
          (fun e => (l e).out) v)),
        ((∏ v, daggerInner (φ v) (B.1 _ (j v))) * (∏ e, rootDim (l e))⁻¹) •
          netState Γ o first B.1 (configOfIndex ⟨l, j⟩) := by
  let P := (graphClass ℂ Γ.dual o (fun v => Γ.flip (first.1 v)) (fun e => (l e).out) ∘ₗ
    (toMixedSpace ℂ Γ.dual o (fun v => Γ.flip (first.1 v))
      (fun e => (l e).out)).toLinearMap).compMultilinearMap (PiTensorProduct.tprod ℂ)
  have hP : ∀ φ, P φ = mk ℂ Γ.dual o _ (fun e => (l e).out) φ := fun φ =>
    graphClass_toMixedSpace_tprod ℂ Γ.dual o _ _ φ
  have hφ : (fun v => ∑ a, daggerInner (φ v) (B.1 _ a) • B.1 _ a) = φ :=
    funext fun v => sum_daggerInner_smul_frame B.1 B.2 (φ v)
  conv_lhs => rw [← hP, ← hφ, MultilinearMap.map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hW : ∏ e, rootDim (l e) ≠ 0 := Finset.prod_ne_zero_iff.2 fun e _ =>
    rootDim_ne_zero (scalarDim_re_pos IsUnitarySphericalFusion.isUnitaryPivotal (l e))
  have hnet : netState Γ o first B.1 (configOfIndex ⟨l, j⟩) =
      (∏ e, rootDim (l e)) • mk ℂ Γ.dual o _ (fun e => (l e).out) fun v => B.1 _ (j v) := by
    have h1 := weightedDualGraphMap_stateVec_indexOfConfig B.1
      ((netEquiv C Γ o first) ⟨l, j⟩)
    have h2 : indexOfConfig ((netEquiv C Γ o first) ⟨l, j⟩) = ⟨l, j⟩ :=
      (netEquiv C Γ o first).left_inv ⟨l, j⟩
    rw [h2, stateVec, weightedDualGraphMap_labelIncl_labelTprod,
      finprod_eq_prod_of_fintype] at h1
    exact h1.symm
  rw [MultilinearMap.map_smul_univ, hP, hnet, smul_smul, mul_assoc, inv_mul_cancel₀ hW, mul_one]

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] [Fintype V] [Fintype F] in
/-- The weights of the roots of the dimensions on the boundary of a plaquette. -/
theorem rootDim_weight {p : F} {l l' : E → SimpleClass C}
    (hl : ∀ e, ¬ PlaquetteHasLink Γ p e → l' e = l e) :
    (∏ e, rootDim (l e)) * (∏ e ∈ Finset.univ.filter (PlaquetteHasLink Γ p),
        PivotalCategoryB.scalarDim ℂ (l' e).out) * (∏ e, rootDim (l' e))⁻¹ =
      ∏ e ∈ Finset.univ.filter (PlaquetteHasLink Γ p), rootDim (l e) * rootDim (l' e) := by
  rw [Finset.prod_filter, Finset.prod_filter, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun e _ => ?_
  have h := rootDim_ne_zero (scalarDim_re_pos (C := C) IsUnitarySphericalFusion.isUnitaryPivotal
    (l' e))
  split_ifs with he
  · rw [← rootDim_sq IsUnitarySphericalFusion.isUnitaryPivotal]
    field_simp
  · rw [hl e he] at h ⊢
    rw [mul_one, mul_inv_cancel₀ h]

omit [Fintype F] in
/-- **The matrix of the plaquette operator of string nets.** Its entries vanish unless the
configurations agree away from the boundary of the plaquette. -/
theorem plaquetteColumn_configOfIndex (p : F) (q q' : NetIndex C Γ o first) :
    plaquetteColumn Γ o first B.1 (scalarDim_re_pos IsUnitarySphericalFusion.isUnitaryPivotal)
        (fun W => linearIndependent_of_comp_dagger (B.1 W) (B.2 W)) p
        (configOfIndex q) (configOfIndex q') =
      if h : (∀ e, ¬ PlaquetteHasLink Γ p e → q'.1 e = q.1 e) ∧ ∀ v, ¬ PlaquetteHasVertex Γ p v →
          configOfIndex q' (Sum.inr v) = configOfIndex q (Sum.inr v) then
        (PivotalCategoryB.categoryDim ℂ fun i : SimpleClass C => i.out)⁻¹ *
          ∑ᶠ i : SimpleClass C, PivotalCategoryB.scalarDim ℂ i.out *
            ((∏ e ∈ Finset.univ.filter (PlaquetteHasLink Γ p),
                rootDim (q.1 e) * rootDim (q'.1 e)) *
              ∑ s, ∏ v : {v // PlaquetteHasVertex Γ p v},
                daggerInner (loopedVertex Γ o first p i.out q.1 q'.1 h.1 s v.1 (B.1 _ (q.2 v.1)))
                  (B.1 _ (q'.2 v.1)))
      else 0 := by
  let hd := scalarDim_re_pos (C := C) IsUnitarySphericalFusion.isUnitaryPivotal
  let hB := fun W => linearIndependent_of_comp_dagger (B.1 W) (B.2 W)
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian ℂ C
  let _ := Fintype.ofFinite (SimpleClass C)
  let Di : ℂ := (∑ i : SimpleClass C, PivotalCategoryB.scalarDim ℂ i.out ^ 2)⁻¹
  let K : NetIndex C Γ o first → ℂ := fun r =>
    if hl : ∀ e, ¬ PlaquetteHasLink Γ p e → r.1 e = q.1 e then
      Di * ∑ i : SimpleClass C, PivotalCategoryB.scalarDim ℂ i.out *
        ((∏ e ∈ Finset.univ.filter (PlaquetteHasLink Γ p), rootDim (q.1 e) * rootDim (r.1 e)) *
          ∑ s, ∏ v, daggerInner (loopedVertex Γ o first p i.out q.1 r.1 hl s v (B.1 _ (q.2 v)))
            (B.1 _ (r.2 v)))
    else 0
  let g : (∀ s : D ⊕ V, SplitEdgeSite C Γ o first true s) → ℂ := fun c =>
    if h : IsNet c then K (indexOfConfig ⟨c, h⟩) else 0
  have hnet : netState Γ o first B.1 (configOfIndex q) =
      (∏ e, rootDim (q.1 e)) • mk ℂ Γ.dual o _ (fun e => (q.1 e).out) fun v => B.1 _ (q.2 v) := by
    have h1 := weightedDualGraphMap_stateVec_indexOfConfig B.1 ((netEquiv C Γ o first) q)
    have h2 : indexOfConfig ((netEquiv C Γ o first) q) = q := (netEquiv C Γ o first).left_inv q
    rw [h2, stateVec, weightedDualGraphMap_labelIncl_labelTprod, finprod_eq_prod_of_fintype] at h1
    exact h1.symm
  have hK : ∀ r, g (configOfIndex r) = K r := fun r => by
    simp only [g, dif_pos (isNet_configOfIndex r)]
    exact congrArg K ((netEquiv C Γ o first).left_inv r)
  have hsum : ∑ c, g c • netState Γ o first B.1 c =
      plaquette ℂ Γ.dual o _ p (netState Γ o first B.1 (configOfIndex q)) := by
    have h1 : ∑ c, g c • netState Γ o first B.1 c =
        ∑ r, K r • netState Γ o first B.1 (configOfIndex r) := by
      rw [← Finset.sum_subset (Finset.filter_subset IsNet Finset.univ) (fun c _ hc => by
          rw [Finset.mem_filter, not_and] at hc
          simp [g, hc (Finset.mem_univ c)]),
        Finset.sum_subtype (Finset.univ.filter IsNet) (p := fun c => IsNet c) (fun c => by simp)]
      exact ((netEquiv C Γ o first).sum_comp fun c : {c // IsNet c} =>
        g c.1 • netState Γ o first B.1 c.1).symm.trans
          (Finset.sum_congr rfl fun r _ => congrArg (· • _) (hK r))
    rw [h1, hnet, map_smul, plaquette, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype,
      LinearMap.smul_apply, LinearMap.sum_apply,
      show (Finset.univ : Finset (NetIndex C Γ o first)) = Finset.univ.sigma fun _ => Finset.univ
        from Finset.ext (by simp), Finset.sum_sigma]
    simp only [LinearMap.smul_apply, loops_loopAt_mk, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm (s := (Finset.univ : Finset (SimpleClass C)))]
    refine Finset.sum_congr rfl fun l' _ => ?_
    by_cases hl : ∀ e, ¬ PlaquetteHasLink Γ p e → l' e = q.1 e
    · simp only [dif_pos hl, mk_eq_sum_netState B, Finset.smul_sum, smul_smul, K,
        Finset.mul_sum, Finset.sum_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun j _ => congrArg (· • _) ?_
      rw [← rootDim_weight hl]
      simp only [Di]
      ring
    · simp only [dif_neg hl, K, zero_smul, smul_zero, Finset.sum_const_zero]
  have huniq := (existsUnique_netState B.1 hd hB
    (plaquette ℂ Γ.dual o _ p (netState Γ o first B.1 (configOfIndex q)))).unique
    ⟨fun c hc => dif_neg hc, hsum⟩
    (sum_plaquetteColumn_smul_netState B.1 hd hB p (configOfIndex q))
  refine ((congrFun huniq (configOfIndex q')).symm.trans (hK q')).trans ?_
  split_ifs with h
  · simp only [K, dif_pos h.1, sum_prod_daggerInner_loopedVertex B _ q q' h.1, if_pos h.2, one_mul,
      PivotalCategoryB.categoryDim, finsum_eq_sum_of_fintype, Di]
  · by_cases hl : ∀ e, ¬ PlaquetteHasLink Γ p e → q'.1 e = q.1 e
    · simp only [K, dif_pos hl, sum_prod_daggerInner_loopedVertex B _ q q' hl,
        if_neg fun hv => h ⟨hl, hv⟩, zero_mul, mul_zero, Finset.sum_const_zero]
    · exact dif_neg hl

end Matrix

end FurtherTheory.StringNet
