import Canon.Lemmas.FurtherTheory.SplitEdgeLocal.Agreement

/-!
# The amplitude of a loop does not depend on the dual bases

The amplitude of the Levin–Wen plaquette operator merges the loop into the links of the boundary
by dual bases for the trace pairing. The pairing of the vertices on the boundary is multilinear
in the members of the bases, so any dual bases give the same amplitude.

## Main definitions

* `FurtherTheory.StringNet.mergedPairing`: the pairing at the vertices of the boundary after the
  loop has been merged by given morphisms.

## Main results

* `FurtherTheory.StringNet.sum_prod_loopedVertex_eq`: the sum over the dual bases is the same for
  all dual bases.
-/

universe v u t w

namespace FurtherTheory.StringNet

open CategoryTheory MonoidalCategory Autonomous TensorCat TensorNetwork StateSum DaggerCategory
  _root_.StringNet
open scoped Classical TensorProduct

/-- A sum over indices that are unique off a set is a sum over the indices on the set. -/
theorem sum_restrict_eq {E M : Type*} [Fintype E] [AddCommMonoid M] (P : E → Prop) (n : E → ℕ)
    (hn : ∀ e, ¬ P e → n e = 1) (f : (∀ e : {e // P e}, Fin (n e.1)) → M) :
    ∑ s : ∀ e, Fin (n e), f (fun e => s e.1) = ∑ m, f m := by
  refine Fintype.sum_equiv
    { toFun := fun (s : ∀ e, Fin (n e)) (e : {e // P e}) => s e.1
      invFun := fun m e => if he : P e then m ⟨e, he⟩ else ⟨0, (hn e he).symm ▸ Nat.zero_lt_one⟩
      left_inv := fun s => funext fun e => by
        by_cases he : P e
        · simp [he]
        · simp only [dif_neg he]
          have := hn e he
          have := (s e).isLt
          ext
          dsimp only
          omega
      right_inv := fun m => funext fun e => by simp [e.2] } _ _ fun _ => rfl

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C] [PivotalCategoryB C]
  [IsFusion ℂ C] [DaggerCategory C]
  {D V E F : Type t} [Fintype D] [Fintype V] [Fintype E] [Fintype F]
  {Γ : CombinatorialMapB D V E F} {o : Orientation Γ.dual}
  {first : {a : V → D // ∀ v, Γ.vert (a v) = v}} {p : F} (A : C) {l l' : E → SimpleClass C}
  (hl : ∀ e, ¬ PlaquetteHasLink Γ p e → l' e = l e)

/-- Morphisms on the links of the boundary, completed by the identifications away from it. -/
noncomputable def mergeMaps
    (x : ∀ e : {e // PlaquetteHasLink Γ p e},
      loopColour o (loopAt p A) (fun e => (l e).out) e.1 ⟶ (l' e.1).out)
    (y : ∀ e : {e // PlaquetteHasLink Γ p e},
      (l' e.1).out ⟶ loopColour o (loopAt p A) (fun e => (l e).out) e.1) (e : E) :
    (loopColour o (loopAt p A) (fun e => (l e).out) e ⟶ (l' e).out) ×
      ((l' e).out ⟶ loopColour o (loopAt p A) (fun e => (l e).out) e) :=
  if he : PlaquetteHasLink Γ p e then (x ⟨e, he⟩, y ⟨e, he⟩)
  else ((farIso A l l' hl he).hom, (farIso A l l' hl he).inv)

variable (ψ : ∀ v : {v // PlaquetteHasVertex Γ p v},
    𝟙_ C ⟶ boundaryWord Γ.dual o (fun v => Γ.flip (first.1 v)) (fun e => (l e).out) v.1)
  (χ : ∀ v : {v // PlaquetteHasVertex Γ p v},
    𝟙_ C ⟶ boundaryWord Γ.dual o (fun v => Γ.flip (first.1 v)) (fun e => (l' e).out) v.1)

/-- The product over the vertices of the boundary of their pairings with `χ` after the loop has
been merged by given morphisms. -/
noncomputable def mergedPairing
    (x : ∀ e : {e // PlaquetteHasLink Γ p e},
      loopColour o (loopAt p A) (fun e => (l e).out) e.1 ⟶ (l' e.1).out)
    (y : ∀ e : {e // PlaquetteHasLink Γ p e},
      (l' e.1).out ⟶ loopColour o (loopAt p A) (fun e => (l e).out) e.1) : ℂ :=
  ∏ v, daggerInner
    (cornerVertex o (fun v => Γ.flip (first.1 v)) (loopAt p A) (fun _ => η_ _ _)
        (fun e => (l e).out) v.1 (ψ v) ≫
      listMap (fun d => signedMap (o.1 d) (mergeMaps A hl x y (Γ.edge d)).1
        (mergeMaps A hl x y (Γ.edge d)).2) (walk Γ.dual (Γ.flip (first.1 v.1))))
    (χ v)

/-- The pairing with `χ` at each vertex of the boundary, on the tensor product. -/
private noncomputable def pairingForm [Simple (𝟙_ C)] :
    (⨂[ℂ] v : {v // PlaquetteHasVertex Γ p v},
      (𝟙_ C ⟶ boundaryWord Γ.dual o (fun v => Γ.flip (first.1 v)) (fun e => (l' e).out) v.1))
      →ₗ[ℂ] ℂ :=
  PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra ℂ _ ℂ).compLinearMap fun v =>
    { toFun := fun u => daggerInner u (χ v)
      map_add' := fun u u' => daggerInner_add_left u u' (χ v)
      map_smul' := fun c u => daggerInner_smul_left c u (χ v) })

/-- The action of the morphisms on the tensor product over the vertices of the boundary. -/
private noncomputable def mergeAct
    (x : ∀ e : {e // PlaquetteHasLink Γ p e},
      loopColour o (loopAt p A) (fun e => (l e).out) e.1 ⟶ (l' e.1).out)
    (y : ∀ e : {e // PlaquetteHasLink Γ p e},
      (l' e.1).out ⟶ loopColour o (loopAt p A) (fun e => (l e).out) e.1) :
    (⨂[ℂ] v : {v // PlaquetteHasVertex Γ p v}, (𝟙_ C ⟶ boundaryWord Γ.dual o
        (fun v => Γ.flip (first.1 v)) (loopColour o (loopAt p A) fun e => (l e).out) v.1))
      →ₗ[ℂ] ⨂[ℂ] v : {v // PlaquetteHasVertex Γ p v}, (𝟙_ C ⟶ boundaryWord Γ.dual o
        (fun v => Γ.flip (first.1 v)) (fun e => (l' e).out) v.1) :=
  PiTensorProduct.map fun v : {v // PlaquetteHasVertex Γ p v} =>
    Linear.rightComp ℂ (𝟙_ C) (listMap (fun d => signedMap (o.1 d)
      (mergeMaps A hl x y (Γ.edge d)).1 (mergeMaps A hl x y (Γ.edge d)).2)
      (walk Γ.dual (Γ.flip (first.1 v.1))))

/-- The corners of the loop at the vertices of the boundary. -/
private noncomputable def cornerTensor :=
  PiTensorProduct.tprod ℂ fun v : {v // PlaquetteHasVertex Γ p v} =>
    cornerVertex o (fun v => Γ.flip (first.1 v)) (loopAt p A) (fun _ => η_ _ _)
      (fun e => (l e).out) v.1 (ψ v)

omit [Fintype E] [Fintype F] in
omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
private theorem mergedPairing_eq [Simple (𝟙_ C)]
    (x : ∀ e : {e // PlaquetteHasLink Γ p e},
      loopColour o (loopAt p A) (fun e => (l e).out) e.1 ⟶ (l' e.1).out)
    (y : ∀ e : {e // PlaquetteHasLink Γ p e},
      (l' e.1).out ⟶ loopColour o (loopAt p A) (fun e => (l e).out) e.1) :
    mergedPairing A hl ψ χ x y =
      pairingForm χ (mergeAct A hl x y (cornerTensor A ψ)) := by
  simp [mergedPairing, pairingForm, mergeAct, cornerTensor]
  rfl

omit [Fintype E] [Fintype F] [DaggerCategory C] in
omit [Fintype V] in
/-- A link of the boundary has a dart of each sign, in the cell of one vertex of the boundary. -/
private theorem exists_dart (e : {e // PlaquetteHasLink Γ p e}) (s : Bool) :
    ∃ d, Γ.edge d = e.1 ∧ o.1 d = s ∧
      PlaquetteHasVertex Γ p (Γ.dual.face d) := by
  obtain ⟨d, hd, hs⟩ := exists_edge_eq_and_sign Γ.dual o e.1 s
  exact ⟨d, hd, hs, plaquetteHasVertex_of_plaquetteHasLink (Γ.flip d)
    (show PlaquetteHasLink Γ p (Γ.edge (Γ.flip d)) from
      ((Γ.edge_flip_eq d).trans hd) ▸ e.2)⟩

omit [Fintype E] [Fintype F] [DaggerCategory C] in
omit [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] [IsFusion ℂ C]
  [Fintype V] in
private theorem mergeMaps_update_of_ne
    {x : ∀ e : {e // PlaquetteHasLink Γ p e},
      loopColour o (loopAt p A) (fun e => (l e).out) e.1 ⟶ (l' e.1).out}
    {y : ∀ e : {e // PlaquetteHasLink Γ p e},
      (l' e.1).out ⟶ loopColour o (loopAt p A) (fun e => (l e).out) e.1}
    {e : {e // PlaquetteHasLink Γ p e}} (a) {d : D}
    (h : Γ.edge d ≠ e.1) :
    mergeMaps A hl (Function.update x e a) y (Γ.edge d) = mergeMaps A hl x y (Γ.edge d) ∧
      ∀ b, mergeMaps A hl x (Function.update y e b) (Γ.edge d) =
        mergeMaps A hl x y (Γ.edge d) := by
  unfold mergeMaps
  constructor
  · split_ifs with he
    · rw [Function.update_of_ne fun hh => h (congrArg Subtype.val hh)]
    · rfl
  · intro b
    split_ifs with he
    · rw [Function.update_of_ne fun hh => h (congrArg Subtype.val hh)]
    · rfl

omit [Fintype E] [Fintype F] [DaggerCategory C] in
omit [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] [IsFusion ℂ C]
  [Fintype V] in
private theorem mergeMaps_update_self
    {x : ∀ e : {e // PlaquetteHasLink Γ p e},
      loopColour o (loopAt p A) (fun e => (l e).out) e.1 ⟶ (l' e.1).out}
    {y : ∀ e : {e // PlaquetteHasLink Γ p e},
      (l' e.1).out ⟶ loopColour o (loopAt p A) (fun e => (l e).out) e.1}
    (e : {e // PlaquetteHasLink Γ p e}) (a b) :
    mergeMaps A hl (Function.update x e a) y e.1 = (a, y e) ∧
      mergeMaps A hl x (Function.update y e b) e.1 = (x e, b) := by
  unfold mergeMaps
  rw [dif_pos e.2, dif_pos e.2, Function.update_self, Function.update_self]
  exact ⟨rfl, rfl⟩

omit [IsFusion ℂ C] [Fintype V] in
omit [Fintype E] [Fintype F] [DaggerCategory C] in
private theorem mergeAct_update_left
    (x : ∀ e : {e // PlaquetteHasLink Γ p e},
      loopColour o (loopAt p A) (fun e => (l e).out) e.1 ⟶ (l' e.1).out)
    (y : ∀ e : {e // PlaquetteHasLink Γ p e},
      (l' e.1).out ⟶ loopColour o (loopAt p A) (fun e => (l e).out) e.1)
    (e : {e // PlaquetteHasLink Γ p e}) (a b) (c : ℂ) :
    mergeAct (first := first) A hl (Function.update x e (a + b)) y =
        mergeAct A hl (Function.update x e a) y + mergeAct A hl (Function.update x e b) y ∧
      mergeAct (first := first) A hl (Function.update x e (c • a)) y =
        c • mergeAct A hl (Function.update x e a) y := by
  obtain ⟨d₀, hd₀, hs, hv⟩ := exists_dart (o := o) e true
  obtain ⟨e, he⟩ := e
  change Γ.edge d₀ = e at hd₀
  subst hd₀
  have hne : ∀ (a b) (d : D), d ≠ d₀ →
      signedMap (o.1 d) (mergeMaps A hl (Function.update x ⟨_, he⟩ a) y (Γ.edge d)).1
          (mergeMaps A hl (Function.update x ⟨_, he⟩ a) y (Γ.edge d)).2 =
        signedMap (o.1 d) (mergeMaps A hl (Function.update x ⟨_, he⟩ b) y (Γ.edge d)).1
          (mergeMaps A hl (Function.update x ⟨_, he⟩ b) y (Γ.edge d)).2 := by
    intro a b d hd
    by_cases hed : Γ.edge d = Γ.edge d₀
    · have hsd : o.1 d = false := by
        rw [sign_eq_not_of_edge_eq Γ.dual o hed hd, hs]
        rfl
      rw [hed, (mergeMaps_update_self A hl (x := x) (y := y) ⟨_, he⟩ a (y ⟨_, he⟩)).1,
        (mergeMaps_update_self A hl (x := x) (y := y) ⟨_, he⟩ b (y ⟨_, he⟩)).1]
      exact signedMap_congr_left hsd _ _ _
    · rw [(mergeMaps_update_of_ne A hl (e := ⟨_, he⟩) a hed).1,
        (mergeMaps_update_of_ne A hl (e := ⟨_, he⟩) b hed).1]
  have hmem := (mem_walk_base_iff Γ.dual (dual_face_first (first := first)) _ d₀).2 rfl
  have hnot : ∀ v : {v // PlaquetteHasVertex Γ p v}, v ≠ ⟨_, hv⟩ →
      d₀ ∉ walk Γ.dual (Γ.flip (first.1 v.1)) := fun v hne h =>
    hne (Subtype.ext ((mem_walk_base_iff Γ.dual (dual_face_first (first := first)) _ _).1 h).symm)
  have h₀ := fun a => (mergeMaps_update_self A hl (x := x) (y := y) ⟨_, he⟩ a (y ⟨_, he⟩)).1
  refine ⟨map_rightComp_listMap_add ℂ (fun v : {v // PlaquetteHasVertex Γ p v} =>
      walk Γ.dual (Γ.flip (first.1 v.1))) d₀ ⟨_, hv⟩ (fun d hd => ⟨hne _ _ d hd, hne _ _ d hd⟩)
      (by rw [h₀, h₀, h₀]; exact signedMap_add_left hs _ _ _) (nodup_walk _ _) hmem hnot,
    map_rightComp_listMap_smul ℂ (fun v : {v // PlaquetteHasVertex Γ p v} =>
      walk Γ.dual (Γ.flip (first.1 v.1))) d₀ ⟨_, hv⟩ c (fun d hd => hne _ _ d hd)
      (by rw [h₀, h₀]; exact signedMap_smul_left hs c _ _) (nodup_walk _ _) hmem hnot⟩

omit [IsFusion ℂ C] [Fintype V] in
omit [Fintype E] [Fintype F] [DaggerCategory C] in
private theorem mergeAct_update_right
    (x : ∀ e : {e // PlaquetteHasLink Γ p e},
      loopColour o (loopAt p A) (fun e => (l e).out) e.1 ⟶ (l' e.1).out)
    (y : ∀ e : {e // PlaquetteHasLink Γ p e},
      (l' e.1).out ⟶ loopColour o (loopAt p A) (fun e => (l e).out) e.1)
    (e : {e // PlaquetteHasLink Γ p e}) (a b) (c : ℂ) :
    mergeAct (first := first) A hl x (Function.update y e (a + b)) =
        mergeAct A hl x (Function.update y e a) + mergeAct A hl x (Function.update y e b) ∧
      mergeAct (first := first) A hl x (Function.update y e (c • a)) =
        c • mergeAct A hl x (Function.update y e a) := by
  obtain ⟨d₀, hd₀, hs, hv⟩ := exists_dart (o := o) e false
  obtain ⟨e, he⟩ := e
  change Γ.edge d₀ = e at hd₀
  subst hd₀
  have hne : ∀ (a b) (d : D), d ≠ d₀ →
      signedMap (o.1 d) (mergeMaps A hl x (Function.update y ⟨_, he⟩ a) (Γ.edge d)).1
          (mergeMaps A hl x (Function.update y ⟨_, he⟩ a) (Γ.edge d)).2 =
        signedMap (o.1 d) (mergeMaps A hl x (Function.update y ⟨_, he⟩ b) (Γ.edge d)).1
          (mergeMaps A hl x (Function.update y ⟨_, he⟩ b) (Γ.edge d)).2 := by
    intro a b d hd
    by_cases hed : Γ.edge d = Γ.edge d₀
    · have hsd : o.1 d = true := by
        rw [sign_eq_not_of_edge_eq Γ.dual o hed hd, hs]
        rfl
      rw [hed, (mergeMaps_update_self A hl (x := x) (y := y) ⟨_, he⟩ (x ⟨_, he⟩) a).2,
        (mergeMaps_update_self A hl (x := x) (y := y) ⟨_, he⟩ (x ⟨_, he⟩) b).2]
      exact signedMap_congr_right hsd _ _ _
    · rw [(mergeMaps_update_of_ne A hl (e := ⟨_, he⟩) (x ⟨_, he⟩) hed).2 a,
        (mergeMaps_update_of_ne A hl (e := ⟨_, he⟩) (x ⟨_, he⟩) hed).2 b]
  have hmem := (mem_walk_base_iff Γ.dual (dual_face_first (first := first)) _ d₀).2 rfl
  have hnot : ∀ v : {v // PlaquetteHasVertex Γ p v}, v ≠ ⟨_, hv⟩ →
      d₀ ∉ walk Γ.dual (Γ.flip (first.1 v.1)) := fun v hne h =>
    hne (Subtype.ext ((mem_walk_base_iff Γ.dual (dual_face_first (first := first)) _ _).1 h).symm)
  have h₀ := fun b => (mergeMaps_update_self A hl (x := x) (y := y) ⟨_, he⟩ (x ⟨_, he⟩) b).2
  refine ⟨map_rightComp_listMap_add ℂ (fun v : {v // PlaquetteHasVertex Γ p v} =>
      walk Γ.dual (Γ.flip (first.1 v.1))) d₀ ⟨_, hv⟩ (fun d hd => ⟨hne _ _ d hd, hne _ _ d hd⟩)
      (by rw [h₀, h₀, h₀]; exact signedMap_add_right hs _ _ _) (nodup_walk _ _) hmem hnot,
    map_rightComp_listMap_smul ℂ (fun v : {v // PlaquetteHasVertex Γ p v} =>
      walk Γ.dual (Γ.flip (first.1 v.1))) d₀ ⟨_, hv⟩ c (fun d hd => hne _ _ d hd)
      (by rw [h₀, h₀]; exact signedMap_smul_right hs c _ _) (nodup_walk _ _) hmem hnot⟩

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] [Fintype E] [Fintype F] [DaggerCategory C] in
omit [Fintype V] in
/-- Away from the boundary the space of a strand next to the loop is a line. -/
theorem finrank_hom_eq_one_of_far (hl : ∀ e, ¬ PlaquetteHasLink Γ p e → l' e = l e) {e : E} (he :
    ¬ PlaquetteHasLink Γ p e) :
    Module.finrank ℂ (loopColour o (loopAt p A) (fun e => (l e).out) e ⟶ (l' e).out) = 1 := by
  rw [(Linear.homCongr ℂ (farIso (o := o) A l l' hl he) (Iso.refl _)).finrank_eq,
    finrank_eq_one_iff_of_nonzero' (𝟙 _) (id_nonzero _)]
  intro w
  obtain ⟨c, rfl⟩ := IsLocallyFinite.exists_eq_smul_id_of_simple ℂ (l' e).out inferInstance w
  exact ⟨c, rfl⟩

/-- The pairing after merging, linear in the morphism on each link of the boundary. -/
private noncomputable def pairingMultilinear [Simple (𝟙_ C)] :
    MultilinearMap ℂ (fun e : {e // PlaquetteHasLink Γ p e} =>
      (loopColour o (loopAt p A) (fun e => (l e).out) e.1 ⟶ (l' e.1).out))
      (MultilinearMap ℂ (fun e : {e // PlaquetteHasLink Γ p e} =>
        ((l' e.1).out ⟶ loopColour o (loopAt p A) (fun e => (l e).out) e.1)) ℂ) where
  toFun x :=
    { toFun := fun y => pairingForm χ (mergeAct A hl x y (cornerTensor A ψ))
      map_update_add' := by
        intro hinst y e a b
        obtain rfl : hinst = fun a b => a.instDecidableEq b := Subsingleton.elim _ _
        rw [(mergeAct_update_right A hl x y e a b 0).1, LinearMap.add_apply, map_add]
      map_update_smul' := by
        intro hinst y e c a
        obtain rfl : hinst = fun a b => a.instDecidableEq b := Subsingleton.elim _ _
        rw [(mergeAct_update_right A hl x y e a a c).2, LinearMap.smul_apply, map_smul] }
  map_update_add' := by
    intro hinst x e a b
    obtain rfl : hinst = fun a b => a.instDecidableEq b := Subsingleton.elim _ _
    refine MultilinearMap.ext fun y => ?_
    simp only [MultilinearMap.coe_mk, add_apply]
    rw [(mergeAct_update_left A hl x y e a b 0).1, LinearMap.add_apply, map_add]
  map_update_smul' := by
    intro hinst x e c a
    obtain rfl : hinst = fun a b => a.instDecidableEq b := Subsingleton.elim _ _
    refine MultilinearMap.ext fun y => ?_
    simp only [MultilinearMap.coe_mk, smul_apply]
    rw [(mergeAct_update_left A hl x y e a a c).2, LinearMap.smul_apply, map_smul]

omit [Fintype F] in
omit [Fintype E] in
/-- The pairings of the plaquette operator are those of merging by its dual bases. -/
private theorem prod_loopedVertex_eq
    (s : ∀ e, Fin (Module.finrank ℂ
      (loopColour o (loopAt p A) (fun e => (l e).out) e ⟶ (l' e).out))) :
    ∏ v : {v // PlaquetteHasVertex Γ p v},
        daggerInner (loopedVertex Γ o first p A l l' hl s v.1 (ψ v)) (χ v) =
      mergedPairing A hl ψ χ (fun e => traceBasis ℂ _ _ (s e.1))
        fun e => traceDualBasis ℂ _ _ (s e.1) := by
  refine Finset.prod_congr rfl fun v _ => congrArg (fun x => daggerInner x (χ v)) ?_
  unfold loopedVertex
  refine congrArg (_ ≫ ·) (listMap_congr fun d _ => ?_)
  by_cases he : PlaquetteHasLink Γ p (Γ.edge d)
  · simp [linkChange, mergeMaps, he]
  · simp [linkChange, mergeMaps, farIso, he]


omit [Fintype F] in
/-- **The sum over the dual bases does not depend on their choice.** The pairings at the vertices
of the boundary, summed over the dual bases chosen in the plaquette operator, agree with the sum
over any dual bases for the trace pairing. -/
theorem sum_prod_loopedVertex_eq [IsUnitarySphericalFusion C]
    {ι : {e // PlaquetteHasLink Γ p e} → Type w} [∀ e, Fintype (ι e)]
    (b : ∀ e, ι e → (loopColour o (loopAt p A) (fun e => (l e).out) e.1 ⟶ (l' e.1).out))
    (b' : ∀ e, ι e → ((l' e.1).out ⟶ loopColour o (loopAt p A) (fun e => (l e).out) e.1))
    (hb : ∀ e, IsDualPair (tracePairing (scalarTraceForm ℂ)
      (loopColour o (loopAt p A) (fun e => (l e).out) e.1) (l' e.1).out) (b e) (b' e)) :
    ∑ s, ∏ v : {v // PlaquetteHasVertex Γ p v},
        daggerInner (loopedVertex Γ o first p A l l' hl s v.1 (ψ v)) (χ v) =
      ∑ m : ∀ e, ι e, mergedPairing A hl ψ χ (fun e => b e (m e)) fun e => b' e (m e) := by
  have := IsFusion.simple_unit ℂ C
  let pr := fun e : {e // PlaquetteHasLink Γ p e} => tracePairing (scalarTraceForm ℂ)
    (loopColour o (loopAt p A) (fun e => (l e).out) e.1) (l' e.1).out
  have key := sum_dualPair_eq pr (pairingMultilinear A hl ψ χ) (fun e => traceBasis ℂ _ _) (fun e =>
      traceDualBasis ℂ _ _) b b'
    (fun e => isDualPair_traceBasis ℂ _ _) hb
  rw [Finset.sum_congr rfl fun s _ => prod_loopedVertex_eq A hl ψ χ s,
    sum_restrict_eq (PlaquetteHasLink Γ p) _ (fun e he => finrank_hom_eq_one_of_far A hl he)
      fun m => mergedPairing A hl ψ χ (fun e => traceBasis ℂ _ _ (m e))
        fun e => traceDualBasis ℂ _ _ (m e),
    Finset.sum_congr rfl fun m _ => mergedPairing_eq A hl ψ χ _ _,
    Finset.sum_congr rfl fun m _ => mergedPairing_eq A hl ψ χ _ _]
  exact key

end FurtherTheory.StringNet
