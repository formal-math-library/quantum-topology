import Canon.Lemmas.CombinatorialMap.Truncation
import Canon.Lemmas.Graph.Classed.Basic
import Canon.Lemmas.Graph.PlanarRotation

/-!
# Cutting an edge by a new vertex keeps a graph planar

* `CombinatorialMapB.cutRot`, `CombinatorialMapB.cutFlip`: the rotation and the flip of a map in
  which an edge is cut in two by a new vertex of valency two; the vertices are one more, the
  faces and the components are as many as before.
* `Graph.IsPlanar.of_cut`: a graph obtained from a planar graph by cutting an edge is planar.
* `Graph.isPlanar_toGraph_of_cut`: the same for the multigraphs of edge lists.
* `Graph.Classed.isPlanarInstance_subdivide`: `Graph.Classed.subdivide` keeps planar instances.
-/

open Equiv

namespace CombinatorialMapB

variable {D : Type*}

/-- The rotation of a map with two new darts that form a vertex of valency two. -/
def cutRot (σ : Perm D) : Perm (D ⊕ Bool) :=
  Perm.sumCongr σ Equiv.boolNot

/-- The rotation of the cut map acts on the old darts as the old rotation. -/
@[simp]
theorem cutRot_inl (σ : Perm D) (d : D) : cutRot σ (Sum.inl d) = Sum.inl (σ d) :=
  rfl

/-- The rotation of the cut map exchanges the two new darts. -/
@[simp]
theorem cutRot_inr (σ : Perm D) (t : Bool) : cutRot σ (Sum.inr t) = Sum.inr (!t) :=
  rfl

/-- Two darts on one cycle of the rotation are on one cycle of the rotation of the cut map. -/
theorem sameCycle_cutRot_inl {σ : Perm D} {d d' : D} (h : σ.SameCycle d d') :
    (cutRot σ).SameCycle (Sum.inl d) (Sum.inl d') := by
  obtain ⟨k, rfl⟩ := h
  refine ⟨k, ?_⟩
  have hpow : cutRot σ ^ k = Perm.sumCongr (σ ^ k) (Equiv.boolNot ^ k) :=
    (map_zpow (Perm.sumCongrHom D Bool) (σ, Equiv.boolNot) k).symm
  rw [hpow]
  rfl

/-- The two new darts are on one cycle of the rotation of the cut map. -/
theorem sameCycle_cutRot_inr (σ : Perm D) (t t' : Bool) :
    (cutRot σ).SameCycle (Sum.inr t) (Sum.inr t') := by
  rcases Bool.eq_or_eq_not t' t with rfl | rfl
  · exact Perm.SameCycle.refl _ _
  · exact ⟨1, by rw [zpow_one, cutRot_inr]⟩

/-- The vertices of the cut map are the old vertices and the new vertex. -/
theorem numOrbits_cutRot [Finite D] (σ : Perm D) :
    numOrbits ({cutRot σ} : Set (Perm (D ⊕ Bool))) = numOrbits ({σ} : Set (Perm D)) + 1 := by
  have h1 : numOrbits ({Equiv.boolNot} : Set (Perm Bool)) = 1 := by
    refine numOrbits_eq_one false fun t => ?_
    cases t
    · exact ⟨1, one_mem _, rfl⟩
    · exact ⟨Equiv.boolNot, Subgroup.subset_closure (Set.mem_singleton _), rfl⟩
  rw [← h1]
  refine numOrbits_eq_add_of_map Sum.inl Sum.inr id ?_ ?_ ?_ (fun _ => rfl) (fun _ => rfl) ?_
  · rintro g rfl x
    exact orbitRel_closure_of_mem (Set.mem_singleton _) (Sum.inl x : D ⊕ Bool)
  · rintro g rfl x
    exact orbitRel_closure_of_mem (Set.mem_singleton _) (Sum.inr x : D ⊕ Bool)
  · rintro g rfl (d | t)
    · exact Sum.LiftRel.inl (orbitRel_closure_of_mem (Set.mem_singleton _) d)
    · exact Sum.LiftRel.inr (orbitRel_closure_of_mem (Set.mem_singleton _) t)
  · rintro (d | t) <;> exact Setoid.refl' _ _

variable [DecidableEq D]

/-- The flip of a map in which the edge of the dart `b` is cut in two: the flip `α` on the old
darts and the exchange of the two new darts, carried along the exchange of `b` and the new
dart `s`. So the other dart of the edge of `b` is paired with the new dart `s`, and `b` with
the other new dart. -/
def cutFlip (α : Perm D) (b : D) (s : Bool) : Perm (D ⊕ Bool) :=
  swap (Sum.inl b) (Sum.inr s) * Perm.sumCongr α Equiv.boolNot * swap (Sum.inl b) (Sum.inr s)

/-- In the cut map the dart `b` is paired with the new dart other than `s`. -/
theorem cutFlip_inl_self (α : Perm D) (b : D) (s : Bool) :
    cutFlip α b s (Sum.inl b) = Sum.inr (!s) := by
  unfold cutFlip
  rw [Perm.mul_apply, Perm.mul_apply, swap_apply_left, Perm.sumCongr_apply, Sum.map_inr,
    swap_apply_of_ne_of_ne Sum.inr_ne_inl]
  · rfl
  · simp

/-- In the cut map the new dart other than `s` is paired with `b`. -/
theorem cutFlip_inr_not (α : Perm D) (b : D) (s : Bool) :
    cutFlip α b s (Sum.inr (!s)) = Sum.inl b := by
  unfold cutFlip
  rw [Perm.mul_apply, Perm.mul_apply, swap_apply_of_ne_of_ne Sum.inr_ne_inl (by simp),
    Perm.sumCongr_apply, Sum.map_inr]
  change swap (Sum.inl b) (Sum.inr s) (Sum.inr (!(!s))) = _
  rw [Bool.not_not, swap_apply_right]

/-- In the cut map the new dart `s` is paired with the old partner of `b`. -/
theorem cutFlip_inr {α : Perm D} {b : D} (s : Bool) (h : α b ≠ b) :
    cutFlip α b s (Sum.inr s) = Sum.inl (α b) := by
  unfold cutFlip
  rw [Perm.mul_apply, Perm.mul_apply, swap_apply_right, Perm.sumCongr_apply, Sum.map_inl,
    swap_apply_of_ne_of_ne (fun h' => h (Sum.inl_injective h')) Sum.inl_ne_inr]

/-- In the cut map the old partner of `b` is paired with the new dart `s`. -/
theorem cutFlip_inl_of_apply_eq {α : Perm D} {a b : D} (s : Bool) (ha : α a = b) (hab : a ≠ b) :
    cutFlip α b s (Sum.inl a) = Sum.inr s := by
  unfold cutFlip
  rw [Perm.mul_apply, Perm.mul_apply,
    swap_apply_of_ne_of_ne (fun h' => hab (Sum.inl_injective h')) Sum.inl_ne_inr,
    Perm.sumCongr_apply, Sum.map_inl, ha, swap_apply_left]

/-- In the cut map the darts of the other edges are paired as before. -/
theorem cutFlip_inl_of_ne {α : Perm D} {b d : D} (s : Bool) (hd : d ≠ b) (hd' : α d ≠ b) :
    cutFlip α b s (Sum.inl d) = Sum.inl (α d) := by
  unfold cutFlip
  rw [Perm.mul_apply, Perm.mul_apply,
    swap_apply_of_ne_of_ne (fun h' => hd (Sum.inl_injective h')) Sum.inl_ne_inr,
    Perm.sumCongr_apply, Sum.map_inl,
    swap_apply_of_ne_of_ne (fun h' => hd' (Sum.inl_injective h')) Sum.inl_ne_inr]

variable {σ α : Perm D} {a b : D}

/-- The faces of the cut map are the old faces: each of the two faces along the cut edge has one
more dart. -/
theorem numOrbits_cutRot_mul_cutFlip (hab : α a = b) (hba : α b = a) (hne : a ≠ b) (s : Bool) :
    numOrbits ({cutRot σ * cutFlip α b s} : Set (Perm (D ⊕ Bool))) =
      numOrbits ({σ * α} : Set (Perm D)) := by
  have hφa : (cutRot σ * cutFlip α b s) (Sum.inl a) = Sum.inr (!s) := by
    rw [Perm.mul_apply, cutFlip_inl_of_apply_eq s hab hne, cutRot_inr]
  have hφb : (cutRot σ * cutFlip α b s) (Sum.inl b) = Sum.inr s := by
    rw [Perm.mul_apply, cutFlip_inl_self, cutRot_inr, Bool.not_not]
  have hφs : (cutRot σ * cutFlip α b s) (Sum.inr s) = Sum.inl ((σ * α) b) := by
    rw [Perm.mul_apply, cutFlip_inr s (by rw [hba]; exact hne), cutRot_inl, Perm.mul_apply]
  have hφn : (cutRot σ * cutFlip α b s) (Sum.inr (!s)) = Sum.inl ((σ * α) a) := by
    rw [Perm.mul_apply, cutFlip_inr_not, cutRot_inl, Perm.mul_apply, hab]
  have hφd : ∀ d, d ≠ a → d ≠ b →
      (cutRot σ * cutFlip α b s) (Sum.inl d) = Sum.inl ((σ * α) d) := by
    intro d hda hdb
    have hd' : α d ≠ b := fun h => hda (α.injective (h.trans hab.symm))
    rw [Perm.mul_apply, cutFlip_inl_of_ne s hdb hd', cutRot_inl, Perm.mul_apply]
  have step : ∀ y : D ⊕ Bool, MulAction.orbitRel
      (Subgroup.closure ({cutRot σ * cutFlip α b s} : Set (Perm (D ⊕ Bool)))) (D ⊕ Bool)
      ((cutRot σ * cutFlip α b s) y) y :=
    fun y => orbitRel_closure_of_mem (Set.mem_singleton _) y
  have step' : ∀ d : D, MulAction.orbitRel (Subgroup.closure ({σ * α} : Set (Perm D))) D
      ((σ * α) d) d :=
    fun d => orbitRel_closure_of_mem (Set.mem_singleton _) d
  refine numOrbits_eq_of_map Sum.inl (Sum.elim id fun t => if t = s then b else a) ?_ ?_
    (fun _ => rfl) ?_
  · rintro g rfl x
    by_cases hxa : x = a
    · have h1 := step (Sum.inr (!s))
      have h2 := step (Sum.inl a)
      rw [hφn] at h1
      rw [hφa] at h2
      rw [hxa]
      exact Setoid.trans' _ h1 h2
    by_cases hxb : x = b
    · have h1 := step (Sum.inr s)
      have h2 := step (Sum.inl b)
      rw [hφs] at h1
      rw [hφb] at h2
      rw [hxb]
      exact Setoid.trans' _ h1 h2
    · have h1 := step (Sum.inl x)
      rwa [hφd x hxa hxb] at h1
  · rintro g rfl (d | t)
    · by_cases hda : d = a
      · rw [hda, hφa]
        simp
      by_cases hdb : d = b
      · rw [hdb, hφb]
        simp
      · rw [hφd d hda hdb]
        exact step' d
    · rcases Bool.eq_or_eq_not t s with rfl | rfl
      · rw [hφs]
        simpa using step' b
      · rw [hφn]
        simpa using step' a
  · rintro (d | t)
    · exact Setoid.refl' _ _
    · rcases Bool.eq_or_eq_not t s with rfl | rfl
      · have h := step (Sum.inl b)
        rw [hφb] at h
        simpa using h
      · have h := step (Sum.inl a)
        rw [hφa] at h
        simpa using h

/-- The components of the cut map are the old components. -/
theorem numOrbits_cutRot_cutFlip (hab : α a = b) (hba : α b = a) (hne : a ≠ b) (s : Bool) :
    numOrbits ({cutRot σ, cutFlip α b s} : Set (Perm (D ⊕ Bool))) =
      numOrbits ({σ, α} : Set (Perm D)) := by
  have hr : cutRot σ ∈ ({cutRot σ, cutFlip α b s} : Set (Perm (D ⊕ Bool))) :=
    Set.mem_insert _ _
  have hf : cutFlip α b s ∈ ({cutRot σ, cutFlip α b s} : Set (Perm (D ⊕ Bool))) :=
    Set.mem_insert_of_mem _ (Set.mem_singleton _)
  have hσ : σ ∈ ({σ, α} : Set (Perm D)) := Set.mem_insert _ _
  have hα : α ∈ ({σ, α} : Set (Perm D)) := Set.mem_insert_of_mem _ (Set.mem_singleton _)
  have hfd : ∀ d, d ≠ a → d ≠ b → cutFlip α b s (Sum.inl d) = Sum.inl (α d) := fun d hda hdb =>
    cutFlip_inl_of_ne s hdb fun h => hda (α.injective (h.trans hab.symm))
  -- the four darts at the cut lie in one orbit
  have k1 : MulAction.orbitRel (Subgroup.closure {cutRot σ, cutFlip α b s}) (D ⊕ Bool)
      (Sum.inr s) (Sum.inl a) := by
    have h := orbitRel_closure_of_mem hf (Sum.inl a)
    rwa [cutFlip_inl_of_apply_eq s hab hne] at h
  have k2 : MulAction.orbitRel (Subgroup.closure {cutRot σ, cutFlip α b s}) (D ⊕ Bool)
      (Sum.inr (!s)) (Sum.inl a) := by
    have h := orbitRel_closure_of_mem hr (Sum.inr s)
    rw [cutRot_inr] at h
    exact Setoid.trans' _ h k1
  have k3 : MulAction.orbitRel (Subgroup.closure {cutRot σ, cutFlip α b s}) (D ⊕ Bool)
      (Sum.inl b) (Sum.inl a) := by
    have h := orbitRel_closure_of_mem hf (Sum.inr (!s))
    rw [cutFlip_inr_not] at h
    exact Setoid.trans' _ h k2
  have kab : MulAction.orbitRel (Subgroup.closure ({σ, α} : Set (Perm D))) D b a := by
    have h := orbitRel_closure_of_mem hα a
    rwa [hab] at h
  refine numOrbits_eq_of_map Sum.inl (Sum.elim id fun _ => a) ?_ ?_ (fun _ => rfl) ?_
  · rintro g (rfl | rfl) x
    · exact orbitRel_closure_of_mem hr (Sum.inl x)
    · by_cases hxa : x = a
      · rw [hxa, hab]
        exact k3
      by_cases hxb : x = b
      · rw [hxb, hba]
        exact Setoid.symm' _ k3
      · have h := orbitRel_closure_of_mem hf (Sum.inl x)
        rwa [hfd x hxa hxb] at h
  · rintro g (rfl | rfl) (d | t)
    · exact orbitRel_closure_of_mem hσ d
    · exact Setoid.refl' _ _
    · by_cases hda : d = a
      · rw [hda, cutFlip_inl_of_apply_eq s hab hne]
        exact Setoid.refl' _ _
      by_cases hdb : d = b
      · rw [hdb, cutFlip_inl_self]
        exact Setoid.symm' _ kab
      · rw [hfd d hda hdb]
        exact orbitRel_closure_of_mem hα d
    · rcases Bool.eq_or_eq_not t s with rfl | rfl
      · rw [cutFlip_inr t (by rw [hba]; exact hne), hba]
        exact Setoid.refl' _ _
      · rw [cutFlip_inr_not]
        exact kab
  · rintro (d | t)
    · exact Setoid.refl' _ _
    · rcases Bool.eq_or_eq_not t s with rfl | rfl
      · exact k1
      · exact k2

end CombinatorialMapB

namespace Graph

open CombinatorialMapB

variable {α β α' β' : Type*}

/-- The darts of a graph with one more edge: the old darts and the two darts of the new edge. -/
def dartOptionEquiv {E E' : Type*} (ge : Option E ≃ E') : (E × Bool) ⊕ Bool ≃ E' × Bool where
  toFun := Sum.elim (fun d => (ge (some d.1), d.2)) fun t => (ge none, t)
  invFun d' := (ge.symm d'.1).elim (Sum.inr d'.2) fun j => Sum.inl (j, d'.2)
  left_inv := by rintro (⟨j, t⟩ | t) <;> simp
  right_inv := by
    rintro ⟨j', t⟩
    have h' := ge.apply_symm_apply j'
    rcases h : ge.symm j' with _ | j <;> rw [h] at h' <;> simp [h, h']

/-- The number of edges of a graph with one more edge. -/
theorem ncard_edgeSet_of_optionEquiv {G : Graph α β} {G' : Graph α' β'}
    (hE : G.edgeSet.Finite) (ge : Option ↥G.edgeSet ≃ ↥G'.edgeSet) :
    G'.edgeSet.ncard = G.edgeSet.ncard + 1 := by
  have : Finite ↥G.edgeSet := hE
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq, ← Nat.card_congr ge, Finite.card_option]

/-- **Cutting an edge by a new vertex keeps a graph planar.** Let `G` be planar and let `G'`
have finitely many vertices and the edges of `G` and one more (`ge`). Let `f` be an injective
map of the vertices and `w` a vertex outside its image, and let `i` be an edge of `G` with
ends `u` and `v`. If the edges of `G` other than `i` keep their ends (carried along `f`), the
edge `i` joins `f u` and `w` in `G'`, and the new edge joins `f v` and `w`, then `G'` is
planar. -/
theorem IsPlanar.of_cut {G : Graph α β} (hG : G.IsPlanar) (G' : Graph α' β')
    (hV : G'.vertexSet.Finite) {f : α → α'} (hf : Function.Injective f) {w : α'}
    (hw : ∀ x, f x ≠ w) (ge : Option ↥G.edgeSet ≃ ↥G'.edgeSet) (i : ↥G.edgeSet) {u v : α}
    (hi : G.IsLink i u v)
    (hlink : ∀ j : ↥G.edgeSet, j ≠ i → ∀ x y, G.IsLink j x y → G'.IsLink (ge (some j)) (f x) (f y))
    (hu : G'.IsLink (ge (some i)) (f u) w) (hv : G'.IsLink (ge none) (f v) w) : G'.IsPlanar := by
  classical
  obtain ⟨-, hE, base, σ, ⟨hl, hb, hc⟩, heul⟩ := hG
  have : Finite ↥G.edgeSet := hE
  obtain ⟨c, hcu, hcv⟩ : ∃ c : Bool, base (i, c) = u ∧ base (i, !c) = v := by
    rcases (hl i).eq_and_eq_or_eq_and_eq hi with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨false, h1, h2⟩
    · exact ⟨true, h2, h1⟩
  have hab : G.dartFlip (i, c) = (i, !c) := rfl
  have hba : G.dartFlip (i, !c) = (i, c) := by
    change (i, !(!c)) = (i, c)
    rw [Bool.not_not]
  have hne : ((i, c) : ↥G.edgeSet × Bool) ≠ (i, !c) := fun h => by simpa using congrArg Prod.snd h
  have hflip : ∀ z, dartOptionEquiv ge (Perm.sumCongr G.dartFlip Equiv.boolNot z) =
      G'.dartFlip (dartOptionEquiv ge z) := by
    rintro (⟨j, t⟩ | t) <;> rfl
  refine isPlanar_of_dartEquiv G' hV
    ((swap (Sum.inl (i, !c)) (Sum.inr (!c))).trans (dartOptionEquiv ge)) (cutRot σ)
    (cutFlip G.dartFlip (i, !c) (!c)) (Sum.elim (fun d => f (base d)) fun _ => w)
    (fun d => ?_) ?_ ?_ ?_ ?_
  · change dartOptionEquiv ge (swap _ _ (swap _ _ (Perm.sumCongr G.dartFlip Equiv.boolNot
      (swap _ _ d)))) = G'.dartFlip (dartOptionEquiv ge (swap _ _ d))
    rw [swap_apply_self, hflip]
  · subst hcu hcv
    rintro (⟨j, t⟩ | t)
    · by_cases hj : j = i
      · subst hj
        rcases Bool.eq_or_eq_not t c with rfl | rfl
        · rw [cutFlip_inl_of_apply_eq (!t) hab hne, Equiv.trans_apply,
            swap_apply_of_ne_of_ne (fun h => hne (Sum.inl_injective h)) Sum.inl_ne_inr]
          exact hu
        · rw [cutFlip_inl_self, Equiv.trans_apply, swap_apply_left]
          exact hv
      · have h1 : ((j, t) : ↥G.edgeSet × Bool) ≠ (i, !c) := fun h => hj (congrArg Prod.fst h)
        have h2 : G.dartFlip (j, t) ≠ (i, !c) := fun h => hj (congrArg Prod.fst h)
        have h3 : G.IsLink j (base (j, t)) (base (G.dartFlip (j, t))) := by
          cases t
          · exact hl j
          · exact (hl j).symm
        rw [cutFlip_inl_of_ne (!c) h1 h2, Equiv.trans_apply,
          swap_apply_of_ne_of_ne (fun h => h1 (Sum.inl_injective h)) Sum.inl_ne_inr]
        exact hlink j hj _ _ h3
    · rcases Bool.eq_or_eq_not t c with rfl | rfl
      · have h1 := cutFlip_inr_not G.dartFlip (i, !t) (!t)
        rw [Bool.not_not] at h1
        rw [h1, Equiv.trans_apply, swap_apply_of_ne_of_ne Sum.inr_ne_inl (by simp)]
        exact hv.symm
      · rw [cutFlip_inr (!c) (by rw [hba]; exact hne), hba, Equiv.trans_apply, swap_apply_right]
        exact hu.symm
  · rintro (d | t)
    · exact congrArg f (hb d)
    · rfl
  · rintro (d | t) (d' | t') h
    · exact sameCycle_cutRot_inl (hc d d' (hf h))
    · exact absurd h (hw _)
    · exact absurd h.symm (hw _)
    · exact sameCycle_cutRot_inr σ t t'
  · rw [numOrbits_cutRot, numOrbits_cutRot_mul_cutFlip hab hba hne,
      numOrbits_cutRot_cutFlip hab hba hne, ncard_edgeSet_of_optionEquiv hE ge]
    change numOrbits ({σ} : Set (Perm (↥G.edgeSet × Bool))) + numOrbits {σ * G.dartFlip} =
      G.edgeSet.ncard + 2 * numOrbits {σ, G.dartFlip} at heul
    omega

/-- The edges of the multigraph of a list with one more pair: the edges of the shorter list,
at the same places, and the last place. -/
def edgeOptionEquiv {n n' : ℕ} {es : List (Fin n × Fin n)} {es' : List (Fin n' × Fin n')}
    (hlen : es'.length = es.length + 1) :
    Option ↥(Code.toGraph es).edgeSet ≃ ↥(Code.toGraph es').edgeSet where
  toFun o := o.elim ⟨⟨es.length, by omega⟩, Set.mem_univ _⟩
    fun j => ⟨⟨j.1.1, by have := j.1.2; omega⟩, Set.mem_univ _⟩
  invFun j' := if hj : j'.1.1 < es.length then some ⟨⟨j'.1.1, hj⟩, Set.mem_univ _⟩ else none
  left_inv := by
    rintro (_ | ⟨j, hj⟩)
    · simp
    · simp
  right_inv := by
    rintro ⟨j', hj'⟩
    by_cases hj : j'.1 < es.length
    · simp [hj]
    · simp only [hj, dif_neg, not_false_eq_true, Option.elim_none]
      exact Subtype.ext (Fin.ext (by have := j'.2; change es.length = j'.1; omega))

/-- The unordered pair of the two entries of the `j`-th sorted pair of a list of unordered
pairs is the `j`-th unordered pair of the list. -/
theorem mk_getElem_map_inf_sup {m : ℕ} (M : List (Sym2 (Fin m))) (j : ℕ) (hj : j < M.length) :
    s(((M.map fun e : Sym2 (Fin m) => (e.inf, e.sup))[j]'(by simpa using hj)).1,
      ((M.map fun e : Sym2 (Fin m) => (e.inf, e.sup))[j]'(by simpa using hj)).2) = M[j] := by
  rw [List.getElem_map]
  exact Sym2.sortEquiv.symm_apply_apply M[j]

/-- **Cutting an edge of the multigraph of an edge list.** Let the multigraph of the list `es`
on `Fin n` be planar, and let `es'` be a list on `Fin (n + 1)` with one more pair. If the `i`-th
pair of `es` has the entries `u`, `v`, the `i`-th pair of `es'` has the entries `u` and the new
vertex, the last pair of `es'` has the entries `v` and the new vertex, and the other pairs
have the same entries in both lists (in one of the two orders), then the multigraph of `es'`
is planar. -/
theorem isPlanar_toGraph_of_cut {n : ℕ} {es : List (Fin n × Fin n)}
    {es' : List (Fin (n + 1) × Fin (n + 1))} (h : (Code.toGraph es).IsPlanar)
    (hlen : es'.length = es.length + 1) {i : ℕ} (hi : i < es.length) {u v : Fin n}
    (huv : s(es[i].1, es[i].2) = s(u, v))
    (hne : ∀ (j : ℕ) (hj : j < es.length), j ≠ i →
      s(es'[j].1, es'[j].2) = s(es[j].1.castSucc, es[j].2.castSucc))
    (hu : s(es'[i].1, es'[i].2) = s(u.castSucc, Fin.last n))
    (hv : s(es'[es.length].1, es'[es.length].2) = s(v.castSucc, Fin.last n)) :
    (Code.toGraph es').IsPlanar := by
  refine IsPlanar.of_cut h (Code.toGraph es') Set.finite_univ (Fin.castSucc_injective n)
    (w := Fin.last n) (fun x => (Fin.castSucc_lt_last x).ne) (edgeOptionEquiv hlen)
    ⟨⟨i, hi⟩, Set.mem_univ _⟩ (u := u) (v := v) huv.symm (fun j hj x y hxy => ?_) hu.symm hv.symm
  have hji : j.1.1 ≠ i := fun h => hj (Subtype.ext (Fin.ext h))
  have h1 : s(x, y) = s(es[j.1.1].1, es[j.1.1].2) := hxy
  change s(x.castSucc, y.castSucc) = s(es'[j.1.1].1, es'[j.1.1].2)
  rw [hne j.1.1 j.1.2 hji]
  exact congrArg (Sym2.map Fin.castSucc) h1

/-- **Cutting an edge of a planar instance.** Let the list `L` of unordered pairs on `Fin n` be
a planar instance, and let `L'` be a list on `Fin (n + 1)` with one more pair. If the `i`-th
pair of `L` is `s(u, v)`, the `i`-th pair of `L'` joins `u` to the new vertex, the last pair of
`L'` joins `v` to the new vertex, and the other pairs are the same in both lists, then `L'` is
a planar instance. -/
theorem isPlanarInstance_of_cut {n : ℕ} {L : List (Sym2 (Fin n))}
    {L' : List (Sym2 (Fin (n + 1)))} (h : IsPlanarInstance ⟨n, L⟩)
    (hlen : L'.length = L.length + 1) {i : ℕ} (hi : i < L.length) {u v : Fin n}
    (huv : L[i] = s(u, v))
    (hne : ∀ (j : ℕ) (hj : j < L.length), j ≠ i → L'[j] = L[j].map Fin.castSucc)
    (hu : L'[i] = s(u.castSucc, Fin.last n)) (hv : L'[L.length] = s(v.castSucc, Fin.last n)) :
    IsPlanarInstance ⟨n + 1, L'⟩ := by
  refine isPlanar_toGraph_of_cut h (by simpa using hlen) (i := i) (by simpa using hi)
    (u := u) (v := v) ?_ (fun j hj hji => ?_) ?_ ?_
  · rw [mk_getElem_map_inf_sup L i hi, huv]
  · have hj' : j < L.length := by simpa using hj
    rw [mk_getElem_map_inf_sup L' j (by omega), hne j hj' hji]
    exact (congrArg (Sym2.map Fin.castSucc) (mk_getElem_map_inf_sup L j hj')).symm
  · rw [mk_getElem_map_inf_sup L' i (by omega), hu]
  · have hl : (L.map fun e : Sym2 (Fin n) => (e.inf, e.sup)).length = L.length := by simp
    simp only [hl]
    rw [mk_getElem_map_inf_sup L' L.length (by omega), hv]

/-- **Cutting an edge keeps a planar instance planar.** If the multigraph of a list of edges
with classes is a planar instance, so is the multigraph in which the `i`-th edge is cut in two
by a new vertex. -/
theorem Classed.isPlanarInstance_subdivide {r : ℕ} (G : Classed r) (i : ℕ)
    (h : IsPlanarInstance G.toSym) : IsPlanarInstance (G.subdivide i).toSym := by
  unfold Classed.subdivide
  split
  · exact h
  · next e he =>
    obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 he
    refine isPlanarInstance_of_cut h (by simp) (i := i) (by simpa using hi)
      (u := G.2[i].1.1) (v := G.2[i].1.2) (by simp) (fun j hj hji => ?_) ?_ ?_
    · have hj' : j < G.2.length := by simpa using hj
      simp [hj', Ne.symm hji]
    · simp [hi]
    · simp

end Graph
