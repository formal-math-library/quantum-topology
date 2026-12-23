/-
Families of embeddings of discs as simplices of the official spaces of operations.
-/
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Fold.DiscsCalculus
import Canon.Published2.LittleDiscs

/-!
# Operations of the little discs

The proofs work with families of embeddings of numbered unit discs in numbered unit discs, over a
standard simplex.  They are the singular simplices of the official space of operations
`Published2.LittleDiscs.Operation`, for the trivial group of frames.

## Main definitions

* `Published2.Links.LittleDiscs.operationEquiv`: the simplex of a family.
* `Published2.Links.LittleDiscs.pointEquiv`: the bijection of an isomorphism of pointed sets.

## Main results

* `operationEquiv_comp`, `operationEquiv_ofIso`, `operationEquiv_relabel`,
  `operationEquiv_moveCentre`: composites, bijections, new numbers for the discs and the action of
  the isometries agree.
-/

open CategoryTheory Operad Canon Published2.LittleDiscs

noncomputable section

namespace Published2.Links.LittleDiscs

variable {n l : ℕ} {X X' Y Y' Z : Canon.SegalGamma}

/-- The disc `i` of a family of embeddings of discs, at the parameter `s`. -/
def disc (φ : RectilinearFamily n X Y l) (i : Fin X.card) (s : TopologicalSimplex l) :
    LittleDisk (EuclideanSpace ℝ (Fin n)) where
  radius := φ.radius i s
  centre := φ.centre i s
  radius_pos := φ.radius_pos i s
  radius_add_norm_le := by
    by_cases h : φ.map.toFun i = none
    · simp [φ.centre_of_none i h, φ.radius_of_none i h]
    · exact (add_comm _ _).trans_le (φ.inside i s h)
  radius_eq_one h := by
    have hn : n = 0 := (finrank_euclideanSpace_fin (𝕜 := ℝ)).symm.trans
      Module.finrank_zero_of_subsingleton
    rw [φ.radius_of_dim_zero hn]
    rfl

/-- The operation of a family of embeddings of discs at the parameter `s`. -/
def operation (φ : RectilinearFamily n X Y l) (s : TopologicalSimplex l) :
    Operation (EuclideanSpace ℝ (Fin n)) Unit (Fin X.card) (Fin Y.card) where
  slot i := (φ.map.toFun i).map fun j => (j, disc φ i s, ())
  apart i i' j d d' hi h h' := by
    simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h h'
    obtain ⟨_, hj, rfl, rfl⟩ := h
    obtain ⟨_, hj', rfl, rfl⟩ := h'
    exact (LittleDisk.apart_iff _ _).2 <| (φ.separated i i' s hi (by simp [hj])
      (hj.trans hj'.symm)).trans_eq (dist_eq_norm _ _)

private theorem continuous_operation (φ : RectilinearFamily n X Y l) :
    Continuous (operation φ) := by
  refine continuous_induced_rng.2 (continuous_pi fun i => ?_)
  simp only [Function.comp_def, operation]
  cases φ.map.toFun i with
  | none => exact continuous_const
  | some j =>
    refine continuous_inr.comp (continuous_sigmaMk.comp (.prodMk (continuous_induced_rng.2 ?_)
      continuous_const))
    exact (φ.radius i).continuous.prodMk (φ.centre i).continuous

section Continuity

variable {S T W : Type*} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [TopologicalSpace W]

private theorem continuous_slot (w : W) {g : T × LittleDisk E × Unit → W}
    (hg : ∀ t, Continuous fun d => g (t, d)) (i : S) :
    Continuous fun c : Operation E Unit S T => (c.slot i).elim w g := by
  let F (c : Operation E Unit S T) (i : S) : Unit ⊕ (Σ _ : T, LittleDisk E × Unit) :=
    (c.slot i).elim (Sum.inl ()) fun x => Sum.inr ⟨x.1, x.2⟩
  have hF : Continuous F := continuous_induced_dom
  have h : Continuous (Sum.elim (fun _ : Unit => w)
      fun x : Σ _ : T, LittleDisk E × Unit => g (x.1, x.2)) :=
    continuous_const.sumElim (continuous_sigma hg)
  refine (h.comp ((continuous_apply i).comp hF)).congr fun c => ?_
  cases h : c.slot i <;> simp [F, h]

private theorem continuous_radius_centre :
    Continuous fun d : LittleDisk E × Unit => (d.1.radius, d.1.centre) :=
  (continuous_induced_dom : Continuous fun d : LittleDisk E => (d.radius, d.centre)).comp
    continuous_fst

private theorem slot_map_fst (c : C(TopologicalSimplex l, Operation E Unit S T)) (i : S)
    (s s' : TopologicalSimplex l) :
    ((c s).slot i).map Prod.fst = ((c s').slot i).map Prod.fst := by
  let _ : TopologicalSpace (Option T) := ⊥
  have : DiscreteTopology (Option T) := ⟨rfl⟩
  have h := (continuous_slot (E := E) (T := T) none (g := fun x => some x.1)
    (fun t => continuous_const (y := some t)) i).comp c.continuous
  have key (o : Option (T × LittleDisk E × Unit)) :
    o.elim none (fun x => some x.1) = o.map Prod.fst := by cases o <;> rfl
  exact (key _).symm.trans ((PreconnectedSpace.constant inferInstance h).trans (key _))

end Continuity

/-- The family of embeddings of discs of a simplex of the space of operations. -/
def ofOperation (c : C(TopologicalSimplex l,
    Operation (EuclideanSpace ℝ (Fin n)) Unit (Fin X.card) (Fin Y.card))) :
    RectilinearFamily n X Y l where
  map := ⟨fun i => ((c (Classical.arbitrary _)).slot i).map Prod.fst⟩
  centre i := ⟨fun s => ((c s).slot i).elim 0 fun x => x.2.1.centre,
    (continuous_slot _ (fun _ => continuous_radius_centre.snd) i).comp c.continuous⟩
  radius i := ⟨fun s => ((c s).slot i).elim 1 fun x => x.2.1.radius,
    (continuous_slot _ (fun _ => continuous_radius_centre.fst) i).comp c.continuous⟩
  radius_pos i s := by
    dsimp
    cases (c s).slot i with
    | none => exact one_pos
    | some x => exact x.2.1.radius_pos
  inside i s _ := by
    dsimp
    cases (c s).slot i with
    | none => simp
    | some x => exact (add_comm _ _).trans_le x.2.1.radius_add_norm_le
  separated i i' s hi h h' := by
    dsimp at h h' ⊢
    rw [slot_map_fst c i _ s] at h h'
    rw [slot_map_fst c i' _ s] at h'
    obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 (Option.map_eq_none_iff.not.1 h)
    obtain ⟨x', hx', hxx'⟩ := Option.map_eq_some_iff.1 (h'.symm.trans (congrArg (Option.map _) hx))
    rw [hx, hx', dist_eq_norm]
    exact (LittleDisk.apart_iff _ _).1 ((c s).apart i i' x.1 _ _ hi hx (hx'.trans (hxx' ▸ rfl)))
  centre_of_none i h := by
    ext1 s
    dsimp at h ⊢
    rw [slot_map_fst c i _ s, Option.map_eq_none_iff] at h
    rw [h]
    rfl
  radius_of_none i h := by
    ext1 s
    dsimp at h ⊢
    rw [slot_map_fst c i _ s, Option.map_eq_none_iff] at h
    rw [h]
    rfl
  radius_of_dim_zero := by
    rintro rfl i
    ext1 s
    dsimp
    cases (c s).slot i with
    | none => rfl
    | some x => exact x.2.1.radius_eq_one inferInstance

/-- **The families of embeddings of discs over a standard simplex are the continuous maps from the
simplex to the official space of operations.**  The number of the disc in which a disc is embedded
does not change, as the simplex is connected. -/
def operationEquiv : RectilinearFamily n X Y l ≃ C(TopologicalSimplex l,
    Operation (EuclideanSpace ℝ (Fin n)) Unit (Fin X.card) (Fin Y.card)) where
  toFun φ := ⟨operation φ, continuous_operation φ⟩
  invFun := ofOperation
  left_inv φ := by
    refine RectilinearFamily.ext (SegalGamma.Hom.ext (funext fun i => ?_)) (funext fun i => ?_)
      (funext fun i => ?_)
    · exact (Option.map_map _ _ _).trans Option.map_id'
    · ext1 s
      change ((φ.map.toFun i).map _).elim _ _ = _
      cases h : φ.map.toFun i with
      | none => rw [φ.centre_of_none i h]; rfl
      | some j => rfl
    · ext1 s
      change ((φ.map.toFun i).map _).elim _ _ = _
      cases h : φ.map.toFun i with
      | none => rw [φ.radius_of_none i h]; rfl
      | some j => rfl
  right_inv c := by
    ext1 s
    refine Operation.ext (funext fun i => ?_)
    change (((c _).slot i).map Prod.fst).map _ = _
    rw [slot_map_fst c i _ s]
    cases h : (c s).slot i with
    | none => rfl
    | some x =>
      refine congrArg some (Prod.ext rfl (Prod.ext (LittleDisk.ext ?_ ?_) rfl))
      · change ((c s).slot i).elim _ _ = _
        rw [h]
        rfl
      · change ((c s).slot i).elim _ _ = _
        rw [h]
        rfl

/-- **Composites** of families are the official composites of operations. -/
theorem operationEquiv_comp (φ : RectilinearFamily n X Y l) (ψ : RectilinearFamily n Y Z l)
    (s : TopologicalSimplex l) : operationEquiv (φ.comp ψ) s =
      (operationEquiv ψ s).comp 1 (operationEquiv φ s) := by
  refine Operation.ext (funext fun i => ?_)
  change ((φ.map.toFun i).bind ψ.map.toFun).map (fun k => (k, disc (φ.comp ψ) i s, ())) =
    ((φ.map.toFun i).map fun j => (j, disc φ i s, ())).bind fun x =>
      ((ψ.map.toFun x.1).map fun k => (k, disc ψ x.1 s, ())).map fun y => (y.1, compDisc 1 y.2 x.2)
  cases h : φ.map.toFun i with
  | none => rfl
  | some j =>
    cases h' : ψ.map.toFun j with
    | none => simp [h']
    | some k =>
      have hd : disc (φ.comp ψ) i s = (disc ψ j s).comp (disc φ i s) := by
        refine LittleDisk.ext ?_ ?_
        · change φ.compRadius ψ i s = _
          simp [RectilinearFamily.compRadius, h, h', disc, LittleDisk.comp]
        · change φ.compCentre ψ i s = _
          simp [RectilinearFamily.compCentre, h, h', disc, LittleDisk.comp, add_comm]
      simp only [Option.bind_some, Option.map_some, h', hd]
      rfl

/-- The bijection of the points other than the base point given by an isomorphism of finite pointed
sets. -/
def pointEquiv (e : X ≅ Y) : Fin X.card ≃ Fin Y.card where
  toFun i := (e.hom.toFun i).get (by
    obtain ⟨j, hj, -⟩ := RectilinearFamily.exists_toFun_eq_some e i
    simp [hj])
  invFun j := (e.inv.toFun j).get (by
    obtain ⟨i, hi, -⟩ := RectilinearFamily.exists_toFun_eq_some e.symm j
    exact Option.isSome_iff_exists.2 ⟨i, hi⟩)
  left_inv i := by
    obtain ⟨j, hj, hi⟩ := RectilinearFamily.exists_toFun_eq_some e i
    simp [hj, hi]
  right_inv j := by
    obtain ⟨i, hi, hj⟩ := RectilinearFamily.exists_toFun_eq_some e.symm j
    simp_all

private theorem toFun_eq_some (e : X ≅ Y) (i : Fin X.card) :
    e.hom.toFun i = some (pointEquiv e i) :=
  (Option.some_get _).symm

/-- **The family of an isomorphism** of finite pointed sets is constant at the official operation of
the bijection. -/
theorem operationEquiv_ofIso (e : X ≅ Y) (s : TopologicalSimplex l) :
    operationEquiv (.ofIso n e l) s = .ofEquiv (pointEquiv e) := by
  refine Operation.ext (funext fun i => ?_)
  change (e.hom.toFun i).map _ = _
  rw [toFun_eq_some]
  rfl

/-- **New numbers for the discs** are given to families as they are to the official operations. -/
theorem operationEquiv_relabel (a : X' ≅ X) (b : Y ≅ Y') (φ : RectilinearFamily n X Y l)
    (s : TopologicalSimplex l) : operationEquiv (φ.relabel a b) s =
      (operationEquiv φ s).relabel (pointEquiv a).symm (pointEquiv b) := by
  refine Operation.ext (funext fun i => ?_)
  obtain ⟨hc, hr⟩ := φ.relabel_apply a b i _ (toFun_eq_some a i) s
  have hd : disc (φ.relabel a b) i s = disc φ (pointEquiv a i) s := LittleDisk.ext hr hc
  change ((a.hom.toFun i).bind fun j => (φ.map.toFun j).bind b.hom.toFun).map
      (fun j => (j, disc (φ.relabel a b) i s, ())) =
    ((φ.map.toFun (pointEquiv a i)).map fun j => (j, disc φ (pointEquiv a i) s, ())).map
      fun x => (pointEquiv b x.1, x.2)
  rw [toFun_eq_some, hd, Option.bind_some]
  cases φ.map.toFun (pointEquiv a i) with
  | none => rfl
  | some j => exact congrArg (Option.map _) (toFun_eq_some b j)

/-- **An isometry acts on families** by its action on the official operations. -/
theorem operationEquiv_moveCentre (L : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (φ : RectilinearFamily n X Y l) (s : TopologicalSimplex l) :
    operationEquiv (φ.moveCentre L) s = (operationEquiv φ s).rotate L := by
  refine Operation.ext (funext fun i => ?_)
  change (φ.map.toFun i).map _ = ((φ.map.toFun i).map _).map _
  rw [Option.map_map]
  rfl

end Published2.Links.LittleDiscs
