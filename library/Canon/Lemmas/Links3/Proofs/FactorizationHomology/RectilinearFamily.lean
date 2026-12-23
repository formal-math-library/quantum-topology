import Canon.Other.Proofs.HigherCategory.FactorizationHomology.RectilinearFamily
import Canon.Published3.InfinityCat.LittleDiscs

/-!
# Families of rectilinear embeddings

A family of rectilinear embeddings of discs over a simplex is a continuous map from the simplex to
the space of morphisms of the official category of operators of the little discs operad.  Identities
and composites are those of the official category, point by point.

## Main results

* `rectilinearEquiv`: families are continuous maps to the space of morphisms.
* `rectilinearEquiv_id`, `rectilinearEquiv_comp`: identities and composites.
* `index_rectilinearEquiv`, `rectilinearEquiv_comap`: index maps and pullbacks.
-/

noncomputable section

open CategoryTheory InfinityCat.OperadicNerve Metric

namespace Published3.Links.RectilinearFamily

variable {n l : ℕ} {X Y Z : Canon.SegalGamma}

/-- The family of copies of the disc given by a finite pointed set. -/
abbrev fam (X : Canon.SegalGamma) : LittleDiscs n :=
  ⟨X.card, fun _ => PUnit.unit⟩

/-- The rectilinear embedding of a disc at a point of the simplex, the identity for a disc that is
sent to the base point. -/
def disc (f : Canon.RectilinearFamily n X Y l) (i : Fin X.card) (s : Canon.TopologicalSimplex l) :
    Operad.LittleDisk (EuclideanSpace ℝ (Fin n)) where
  radius := f.radius i s
  centre := f.centre i s
  radius_pos := f.radius_pos i s
  radius_add_norm_le := by
    by_cases h : f.map.toFun i = none
    · simp [f.radius_of_none i h, f.centre_of_none i h]
    · rw [add_comm]
      exact f.inside i s h
  radius_eq_one h := by
    have hn : n = 0 := by
      by_contra hn
      have := Fin.pos_iff_nonempty.1 (Nat.pos_of_ne_zero hn)
      exact not_subsingleton (EuclideanSpace ℝ (Fin n)) h
    rw [f.radius_of_dim_zero hn]
    rfl

/-- The image of the disc under a rectilinear embedding is a ball. -/
theorem image_range {a b : UnitDisc n} (d : a ⟶ b) :
    Subtype.val '' Set.range ((UnitDisc.points n).map d) = ball d.centre d.radius := by
  ext v
  refine ⟨?_, fun hv => ⟨_, ⟨⟨d.radius⁻¹ • (v - d.centre), ?_⟩, rfl⟩, ?_⟩⟩
  · rintro ⟨_, ⟨(w : ball (0 : EuclideanSpace ℝ (Fin n)) 1), rfl⟩, rfl⟩
    change d.radius • (w : EuclideanSpace ℝ (Fin n)) + d.centre ∈ _
    rw [mem_ball_iff_norm, add_sub_cancel_right, norm_smul, Real.norm_of_nonneg d.radius_pos.le]
    exact mul_lt_of_lt_one_right d.radius_pos (mem_ball_zero_iff.1 w.2)
  · rw [mem_ball_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg d.radius_pos.le,
      inv_mul_lt_one₀ d.radius_pos]
    exact mem_ball_iff_norm.1 hv
  · change d.radius • d.radius⁻¹ • (v - d.centre) + d.centre = v
    rw [smul_inv_smul₀ d.radius_pos.ne', sub_add_cancel]

/-- Two rectilinear embeddings have disjoint images exactly if the centres are far apart. -/
theorem disjoint_range_iff {a a' b : UnitDisc n} (d : a ⟶ b) (e : a' ⟶ b) :
    Disjoint (Set.range ((UnitDisc.points n).map d)) (Set.range ((UnitDisc.points n).map e)) ↔
      d.radius + e.radius ≤ dist d.centre e.centre := by
  rw [← disjoint_ball_ball_iff d.radius_pos e.radius_pos, ← image_range d, ← image_range e]
  exact (Set.disjoint_image_iff Subtype.val_injective).symm

/-- The map of a rectilinear embedding is injective. -/
theorem injective_map {a b : UnitDisc n} (d : a ⟶ b) :
    Function.Injective ((UnitDisc.points n).map d) := by
  intro (v : ball (0 : EuclideanSpace ℝ (Fin n)) 1) (w : ball (0 : EuclideanSpace ℝ (Fin n)) 1) h
  have h1 : d.radius • (v : EuclideanSpace ℝ (Fin n)) + d.centre =
    d.radius • (w : EuclideanSpace ℝ (Fin n)) + d.centre := congrArg Subtype.val h
  exact Subtype.ext (smul_right_injective _ d.radius_pos.ne' (add_right_cancel h1))

/-- What a family does with a disc at a point of the simplex. -/
def component (f : Canon.RectilinearFamily n X Y l) (s : Canon.TopologicalSimplex l)
    (i : Fin X.card) : Fam.Component (fam X : LittleDiscs n) (fam Y) i :=
  (f.map.toFun i).elim (.inl PUnit.unit) fun j => .inr ⟨j, disc f i s⟩

theorem of_component_eq_inr {f : Canon.RectilinearFamily n X Y l} {s : Canon.TopologicalSimplex l}
    {i : Fin X.card} {j : Fin Y.card}
    {d : (fam X : LittleDiscs n).2 i ⟶ (fam Y : LittleDiscs n).2 j}
    (h : component f s i = .inr ⟨j, d⟩) : f.map.toFun i = some j ∧ disc f i s = d := by
  unfold component at h
  rcases hi : f.map.toFun i with - | j'
  · simp [hi] at h
  · rw [hi] at h
    obtain ⟨rfl, h⟩ := Sigma.mk.inj (Sum.inr.inj h)
    exact ⟨rfl, eq_of_heq h⟩

/-- The morphism of the category of operators that a family is at a point of the simplex. -/
def toHom (f : Canon.RectilinearFamily n X Y l) (s : Canon.TopologicalSimplex l) :
    (fam X : LittleDiscs n) ⟶ fam Y :=
  ⟨component f s, fun _ _ d _ => injective_map d, fun i i' j d d' hii' hi hi' => by
    obtain ⟨hj, rfl⟩ := of_component_eq_inr hi
    obtain ⟨hj', rfl⟩ := of_component_eq_inr hi'
    exact (disjoint_range_iff _ _).2 (f.separated i i' s hii' (by simp [hj]) (hj.trans hj'.symm))⟩

/-- A family as a continuous map to the space of morphisms. -/
def toMap (f : Canon.RectilinearFamily n X Y l) :
    C(Canon.TopologicalSimplex l, (fam X : LittleDiscs n) ⟶ fam Y) where
  toFun := toHom f
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    unfold component
    rcases f.map.toFun i with - | j
    · exact continuous_const
    · exact continuous_inr.comp (continuous_sigmaMk.comp (continuous_induced_rng.2
        ((f.radius i).continuous.prodMk (f.centre i).continuous)))

/-- The radius and the centre of a component, those of the identity for a disc that is sent to the
base point. -/
def params {i : Fin X.card} (c : Fam.Component (fam X : LittleDiscs n) (fam Y) i) :
    ℝ × EuclideanSpace ℝ (Fin n) :=
  Sum.elim (fun _ => (1, 0)) (fun p => (p.2.radius, p.2.centre)) c

theorem continuous_params {i : Fin X.card} :
    Continuous (params : Fam.Component (fam X : LittleDiscs n) (fam Y) i → _) :=
  continuous_const.sumElim (continuous_sigma fun _ => continuous_induced_dom)

theorem index_toHom (f : Canon.RectilinearFamily n X Y l) (s : Canon.TopologicalSimplex l)
    (i : Fin X.card) : Fam.Hom.index (toHom f s) i = f.map.toFun i := by
  change Sum.elim _ _ (component f s i) = _
  unfold component
  rcases f.map.toFun i with - | j <;> rfl

theorem params_component (f : Canon.RectilinearFamily n X Y l) (s : Canon.TopologicalSimplex l)
    (i : Fin X.card) : params (component f s i) = (f.radius i s, f.centre i s) := by
  unfold component
  rcases h : f.map.toFun i with - | j
  · rw [f.radius_of_none i h, f.centre_of_none i h]
    rfl
  · rfl

theorem bijective_toMap : Function.Bijective (toMap : Canon.RectilinearFamily n X Y l → _) := by
  have : PreconnectedSpace (Canon.TopologicalSimplex l) :=
    isPreconnected_iff_preconnectedSpace.1 (convex_stdSimplex ℝ _).isPreconnected
  obtain ⟨s₀⟩ : Nonempty (Canon.TopologicalSimplex l) := inferInstance
  refine ⟨fun f g h => ?_, fun F => ?_⟩
  · have hs (s) : toHom f s = toHom g s := congrArg (· s) h
    have hp (i s) : (f.radius i s, f.centre i s) = (g.radius i s, g.centre i s) := by
      rw [← params_component, ← params_component]
      exact congrArg (fun F : (fam X : LittleDiscs n) ⟶ fam Y => params (F.1 i)) (hs s)
    refine Canon.RectilinearFamily.ext (Canon.SegalGamma.Hom.ext (funext fun i => ?_))
      (funext fun i => ContinuousMap.ext fun s => congrArg Prod.snd (hp i s))
      (funext fun i => ContinuousMap.ext fun s => congrArg Prod.fst (hp i s))
    rw [← index_toHom f s₀, ← index_toHom g s₀, hs]
  · have hα (s) : Fam.Hom.index (F s) = Fam.Hom.index (F s₀) :=
      ((Fam.isLocallyConstant_hom_index _ _).comp_continuous
        F.continuous).apply_eq_of_preconnectedSpace s s₀
    have hF (s) (i : Fin X.card) : ((F s).1 i = .inl PUnit.unit ∧ Fam.Hom.index (F s₀) i = none) ∨
        ∃ (j : Fin Y.card) (d : (fam X : LittleDiscs n).2 i ⟶ (fam Y : LittleDiscs n).2 j),
          (F s).1 i = .inr ⟨j, d⟩ ∧ Fam.Hom.index (F s₀) i = some j := by
      rw [← hα s]
      change (_ ∧ Sum.elim _ _ ((F s).1 i) = _) ∨ ∃ j d, _ ∧ Sum.elim _ _ ((F s).1 i) = _
      rcases (F s).1 i with ⟨⟩ | ⟨j, d⟩
      · exact .inl ⟨rfl, rfl⟩
      · exact .inr ⟨j, d, rfl, rfl⟩
    have hc (i : Fin X.card) : Continuous fun s => params ((F s).1 i) :=
      continuous_params.comp ((continuous_apply i).comp (continuous_subtype_val.comp F.continuous))
    refine ⟨⟨⟨Fam.Hom.index (F s₀)⟩, fun i => ⟨_, (hc i).snd⟩, fun i => ⟨_, (hc i).fst⟩,
      fun i s => ?_, fun i s hi => ?_, fun i i' s hii' hi hi' => ?_, fun i hi => ?_, fun i hi => ?_,
      fun hn i => ?_⟩, ?_⟩
    · change 0 < (params ((F s).1 i)).1
      rcases hF s i with ⟨h, -⟩ | ⟨j, d, h, -⟩ <;> rw [h]
      exacts [one_pos, d.radius_pos]
    · change ‖(params ((F s).1 i)).2‖ + (params ((F s).1 i)).1 ≤ 1
      obtain ⟨-, h⟩ | ⟨j, d, h, -⟩ := hF s i
      · exact absurd h hi
      · rw [h, add_comm]
        exact d.radius_add_norm_le
    · change (params ((F s).1 i)).1 + (params ((F s).1 i')).1 ≤
        dist (params ((F s).1 i)).2 (params ((F s).1 i')).2
      obtain ⟨-, h⟩ | ⟨j, d, h, hj⟩ := hF s i
      · exact absurd h hi
      obtain ⟨-, h⟩ | ⟨j', d', h', hj'⟩ := hF s i'
      · exact absurd (hi'.trans h) hi
      obtain rfl : j = j' := Option.some_injective _ (hj.symm.trans (hi'.trans hj'))
      rw [h, h']
      exact (disjoint_range_iff d d').1 ((F s).2.2 i i' j d d' hii' h h')
    · refine ContinuousMap.ext fun s => ?_
      change (params ((F s).1 i)).2 = 0
      obtain ⟨h, -⟩ | ⟨j, d, -, h⟩ := hF s i
      · rw [h]
        rfl
      · exact absurd (h.symm.trans hi) (Option.some_ne_none _)
    · refine ContinuousMap.ext fun s => ?_
      change (params ((F s).1 i)).1 = 1
      obtain ⟨h, -⟩ | ⟨j, d, -, h⟩ := hF s i
      · rw [h]
        rfl
      · exact absurd (h.symm.trans hi) (Option.some_ne_none _)
    · refine ContinuousMap.ext fun s => ?_
      change (params ((F s).1 i)).1 = 1
      obtain ⟨h, -⟩ | ⟨j, d, h, -⟩ := hF s i <;> rw [h]
      · rfl
      · subst hn
        exact d.radius_eq_one inferInstance
    · refine ContinuousMap.ext fun s => Subtype.ext (funext fun i => ?_)
      change (Fam.Hom.index (F s₀) i).elim _ _ = _
      obtain ⟨h, h0⟩ | ⟨j, d, h, h0⟩ := hF s i
      · rw [h, h0]
        rfl
      · rw [h, h0]
        exact congrArg (fun d : (fam X : LittleDiscs n).2 i ⟶ (fam Y : LittleDiscs n).2 j =>
            (.inr ⟨j, d⟩ : Fam.Component (fam X : LittleDiscs n) (fam Y) i))
          (Operad.LittleDisk.ext (congrArg (fun c => (params c).1) h)
            (congrArg (fun c => (params c).2) h))

/-- **Families of rectilinear embeddings** over a simplex are the continuous maps from the simplex
to the space of morphisms of the category of operators of the little discs operad. -/
def rectilinearEquiv : Canon.RectilinearFamily n X Y l ≃
    C(Canon.TopologicalSimplex l, (fam X : LittleDiscs n) ⟶ fam Y) :=
  .ofBijective toMap bijective_toMap

/-- **The identity family** is constant, the identity of the category of operators. -/
theorem rectilinearEquiv_id : rectilinearEquiv (Canon.RectilinearFamily.id n X l) =
    ContinuousMap.const _ (𝟙 (fam X)) :=
  ContinuousMap.ext fun _ => Subtype.ext (funext fun _ => congrArg Sum.inr rfl)

/-- **Composites of families** are composites in the category of operators, at every point of the
simplex. -/
theorem rectilinearEquiv_comp (f : Canon.RectilinearFamily n X Y l)
    (g : Canon.RectilinearFamily n Y Z l) (s : Canon.TopologicalSimplex l) :
    rectilinearEquiv (f.comp g) s = rectilinearEquiv f s ≫ rectilinearEquiv g s := by
  refine Subtype.ext (funext fun i => ?_)
  change ((f.map.toFun i).bind g.map.toFun).elim _ _ =
    Fam.compComponent (Y := fam Y) ((f.map.toFun i).elim _ _) (component g s)
  rcases hi : f.map.toFun i with - | j
  · rfl
  change (g.map.toFun j).elim _ _ = Sum.map _ (Sigma.map _ _) ((g.map.toFun j).elim _ _)
  rcases hj : g.map.toFun j with - | c
  · rfl
  refine congrArg (fun d : (fam X : LittleDiscs n).2 i ⟶ (fam Z : LittleDiscs n).2 c =>
    (.inr ⟨c, d⟩ : Fam.Component (fam X : LittleDiscs n) (fam Z) i)) (Operad.LittleDisk.ext ?_ ?_)
  · change f.compRadius g i s = g.radius j s * f.radius i s
    simp [Canon.RectilinearFamily.compRadius, hi, hj]
  · change f.compCentre g i s = g.radius j s • f.centre i s + g.centre j s
    simp [Canon.RectilinearFamily.compCentre, hi, hj, add_comm]

/-- The index map of a family is that of the morphisms. -/
theorem index_rectilinearEquiv (f : Canon.RectilinearFamily n X Y l)
    (s : Canon.TopologicalSimplex l) (i : Fin X.card) :
    Fam.Hom.index (rectilinearEquiv f s) i = f.map.toFun i :=
  index_toHom f s i

/-- Families are pulled back along continuous maps of simplices. -/
theorem rectilinearEquiv_comap {l' : ℕ} (f : Canon.RectilinearFamily n X Y l)
    (u : C(Canon.TopologicalSimplex l', Canon.TopologicalSimplex l)) :
    rectilinearEquiv (f.comap u) = (rectilinearEquiv f).comp u :=
  rfl

end Published3.Links.RectilinearFamily

end
