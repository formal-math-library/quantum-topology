import Canon.Lemmas.FurtherTheory.SetCentres.Segal
import Canon.Lemmas.InfinityCat.CoherentDiscrete

/-!
# Functors to sets on families of finite sets of points

A cube of dimension zero is a point.  So the families of unions of cubes of dimension zero are the
nerve of an ordinary category, and every one of them is a quotient of a family of single points.
A functor to sets on this category that turns splittings into products is therefore a set, its
value at one point, with a chosen element, the value at the empty family; and the natural
transformations between two such functors are the maps of these sets that preserve the chosen
elements.

## Main results

* `FurtherTheory.SetCentres.isIso_rectNerve_zero`
* `FurtherTheory.SetCentres.hom_ext_of_point`
* `FurtherTheory.SetCentres.exists_hom_of_point`
-/

universe w

open CategoryTheory SSet Simplicial Opposite InfinityCat FactorizationHomology

noncomputable section

namespace FurtherTheory.SetCentres

/-! ### The spaces of morphisms are discrete -/

/-- The point of the cube of dimension zero. -/
def zeroCube : Cube 0 := ⟨fun i => i.elim0, fun i => i.elim0⟩

/-- An embedding of points in points is determined by its map of points. -/
theorem emb1_zero_ext {k l : ℕ} {ε ε' : Emb1 (Sum.inl k : Piece 0) (Sum.inl l)}
    (h : ∀ c : Fin k, (ε.map (c, zeroCube)).1 = (ε'.map (c, zeroCube)).1) : ε = ε' := by
  refine Emb1.ext (ContinuousMap.ext fun p => ?_)
    (ContinuousMap.ext fun _ => Units.ext (Subsingleton.elim _ _))
  obtain ⟨c, y⟩ := p
  obtain rfl : y = zeroCube := Subtype.ext (Subsingleton.elim _ _)
  exact Prod.ext (h c) (Subtype.ext (Subsingleton.elim _ _))

instance discreteTopology_emb1_zero (k l : ℕ) :
    DiscreteTopology (Emb1 (Sum.inl k : Piece 0) (Sum.inl l)) :=
  DiscreteTopology.of_continuous_injective
    (f := fun (ε : Emb1 (Sum.inl k : Piece 0) (Sum.inl l)) (c : Fin k) =>
      (ε.map (c, zeroCube)).1)
    (continuous_pi fun c => continuous_fst.comp
      ((continuous_eval_const (F := C(Fin k × Cube 0, Fin l × Cube 0)) (c, zeroCube)).comp
        (Emb1.continuous_map _ _)))
    fun _ _ h => emb1_zero_ext fun c => congrFun h c

/-- The spaces of morphisms of families of unions of cubes of dimension zero are discrete. -/
theorem discreteTopology_hom_zero (a b : RectFam.{w} 0) : DiscreteTopology (a ⟶ b) := by
  obtain ⟨m, k, rfl⟩ := RectFam.exists_eq_cubes a
  obtain ⟨m', k', rfl⟩ := RectFam.exists_eq_cubes b
  have : ∀ i : Fin m, DiscreteTopology
      (FrFam.Slot (Sum.inl (k i) : Piece 0) (RectFam.cubesFam.{w} k')) := fun i =>
    inferInstanceAs (DiscreteTopology
      (PUnit.{1} ⊕ (Σ j : Fin m', Emb1 (Sum.inl (k i) : Piece 0) (Sum.inl (k' j)))))
  exact inferInstanceAs (DiscreteTopology
    {f : {f : ∀ i : Fin m, FrFam.Slot (Sum.inl (k i) : Piece 0) (RectFam.cubesFam.{w} k') //
      FrFam.Slot.IsDisjoint (X := RectFam.cubesFam.{w} k) f} //
      FrFam.Hom.IsRectilinear (X := RectFam.cubesFam.{w} k) (Y := RectFam.cubesFam.{w} k') f})

/-- The families of unions of cubes of dimension zero are the nerve of an ordinary category. -/
theorem isIso_rectNerve_zero : IsIso (rectNerve.{w} 0) := by
  have h : ∀ d, IsIso ((CoherentNerve.ofNerve (RectFam.{w} 0)).app d) := fun d =>
    (isIso_iff_bijective _).2 <|
      CoherentNerve.ofNerve_app_bijective_of_discrete (RectFam.{w} 0) (fun a b d' s => by
        have : DiscreteTopology (TopCat.of (a ⟶ b)) := discreteTopology_hom_zero a b
        obtain ⟨f, hf⟩ := TopCat.toSSet_simplex_eq_const (TopCat.of (a ⟶ b)) d' s
        refine ⟨f, hf.trans ?_⟩
        rw [CoherentNerve.constSimplex, RectFam.homEquiv'_eq]
        rfl) d
  have := NatIso.isIso_of_isIso_app (CoherentNerve.ofNerve (RectFam.{w} 0))
  exact inferInstanceAs (IsIso (CoherentNerve.ofNerve (RectFam.{w} 0) ≫ RectFam.nerveIso.hom))

/-! ### Families of single points -/

/-- The morphism to the unions of cubes is coCartesian. -/
theorem rectCoCartesian_unionHom {n m l : ℕ} {k : Fin m → ℕ} {α : Fin m → Option (Fin l)}
    {N : Fin l → ℕ} (e : ∀ j, (Σ i : {i // α i = some j}, Fin (k i)) ≃ Fin (N j)) :
    rectCoCartesian n (RectFam.unionHom.{w} e) := by
  refine (congrArg (IsCoCartesianEdge (cubeFamilies.proj.{w} n)) ?_).mpr
    (RectFam.isCoCartesianEdge_unionHom e)
  exact Subtype.ext (RectFam.nerveMap_app_edge _)

/-- The family of `N` single points. -/
abbrev singlePoints (N : ℕ) : RectFam.{w} 0 := RectFam.cubes fun _ : Fin N => 1

/-- The morphism of families of single points given by a map of pointed sets with at most one
preimage at each point. -/
def pointHom {M N : ℕ} (o : Fin M → Option (Fin N))
    (ho : ∀ i i' p, o i = some p → o i' = some p → i = i') :
    singlePoints.{w} M ⟶ singlePoints N :=
  ⟨⟨fun i => FrFam.Slot.ofOption (Y := (singlePoints.{w} N).1) (o i) fun _ => some (Emb1.id _),
    FrFam.Slot.isDisjoint_ofOption (X := (singlePoints.{w} M).1) (Y := (singlePoints.{w} N).1) _ _
      fun i i' p _ _ hne h h' _ _ => absurd (ho i i' p h h') hne⟩,
    fun i => by
      change (FrFam.Slot.ofOption (Y := (singlePoints.{w} N).1) (o i) _).IsRect
      rcases o i with _ | p
      · exact trivial
      · exact IsRectPair.id 1⟩

/-- A morphism sends different single points to different points. -/
theorem eq_of_slot_eq {M : ℕ} {X : RectFam.{w} 0} (g : singlePoints M ⟶ X) {i i' : Fin M}
    {j : Fin X.1.card} {ε ε' : Emb1 (Sum.inl 1) (X.1.piece j)} (h : g.1.1 i = Sum.inr ⟨j, ε⟩)
    (h' : g.1.1 i' = Sum.inr ⟨j, ε'⟩)
    (hp : ε.map ((0 : Fin 1), zeroCube) = ε'.map ((0 : Fin 1), zeroCube)) : i = i' := by
  by_contra hne
  exact Set.disjoint_left.1 (g.1.2 i i' j ε ε' hne h h') ⟨_, rfl⟩ ⟨_, hp.symm⟩

/-- A morphism from single points to a family lifts to the points of the family. -/
theorem exists_comp_unionHom_eq {M N m : ℕ} {k : Fin m → ℕ} {α : Fin N → Option (Fin m)}
    (e : ∀ j, (Σ _ : {i // α i = some j}, Fin 1) ≃ Fin (k j))
    (g : singlePoints.{w} M ⟶ RectFam.cubes k) :
    ∃ g' : singlePoints M ⟶ singlePoints N, g' ≫ RectFam.unionHom e = g := by
  let q : ∀ j, Emb1 (Sum.inl 1 : Piece 0) (Sum.inl (k j)) → {i // α i = some j} :=
    fun j ε => ((e j).symm (ε.map ((0 : Fin 1), zeroCube)).1).1
  have hq : ∀ j ε, e j ⟨q j ε, 0⟩ = (ε.map ((0 : Fin 1), zeroCube)).1 := fun j ε =>
    (e j).symm.injective (((e j).symm_apply_apply _).trans
      (Sigma.ext rfl (heq_of_eq (Subsingleton.elim (α := Fin 1) _ _))))
  let o : Fin M → Option (Fin N) := fun i =>
    Sum.elim (fun _ => none) (fun s => some (q s.1 s.2).1) (g.1.1 i)
  have ho : ∀ i p, o i = some p → ∃ j ε, g.1.1 i = Sum.inr ⟨j, ε⟩ ∧ (q j ε).1 = p := by
    intro i p h
    rcases hg : g.1.1 i with x | ⟨j, ε⟩
    · exact absurd (h.symm.trans (congrArg (Sum.elim _ _) hg)) (Option.some_ne_none p)
    · exact ⟨j, ε, rfl, Option.some_injective _ ((congrArg (Sum.elim _ _) hg).symm.trans h)⟩
  have ho' : ∀ i i' p, o i = some p → o i' = some p → i = i' := fun i i' p h h' => by
    obtain ⟨j, ε, hg, rfl⟩ := ho i p h
    obtain ⟨j', ε', hg', hp⟩ := ho i' _ h'
    obtain rfl : j' = j := Option.some_injective _
      ((q j' ε').2.symm.trans ((congrArg α hp).trans (q j ε).2))
    refine eq_of_slot_eq g hg hg' (Prod.ext ?_ (Subtype.ext (Subsingleton.elim _ _)))
    exact (hq j' ε).symm.trans
      ((congrArg (fun t => e j' ⟨t, 0⟩) (Subtype.ext hp.symm)).trans (hq j' ε'))
  refine ⟨pointHom o ho', Subtype.ext (Subtype.ext (funext fun i => ?_))⟩
  change FrFam.Slot.comp (Y := (singlePoints.{w} N).1) (RectFam.unionSlot e)
    (FrFam.Slot.ofOption (Y := (singlePoints.{w} N).1) (o i) _) = g.1.1 i
  rcases hg : g.1.1 i with x | ⟨j, ε⟩
  · have h : o i = none := congrArg (Sum.elim _ _) hg
    rw [h]
    rfl
  · have h : o i = some (q j ε).1 := congrArg (Sum.elim _ _) hg
    rw [h]
    refine (FrFam.Slot.comp_inr_inr (Y := (singlePoints.{w} N).1) _ _ _
      (RectFam.unionSlot_of_some e (q j ε).2)).trans ?_
    refine congrArg (fun t => Sum.inr (⟨j, t⟩ : Σ j, Emb1 _ _)) (emb1_zero_ext fun c => ?_)
    obtain rfl : c = 0 := Subsingleton.elim (α := Fin 1) _ _
    exact hq j ε

/-- Every family of unions of points is a quotient of the family of its points. -/
theorem exists_points (X : RectFam.{w} 0) : ∃ (N : ℕ) (c : singlePoints N ⟶ X),
    rectCoCartesian 0 c ∧ (∀ i, (RectFam.index 0).map c i ≠ none) ∧
      ∀ (M : ℕ) (g : singlePoints M ⟶ X), ∃ g' : singlePoints M ⟶ singlePoints N, g' ≫ c = g := by
  obtain ⟨m, k, rfl⟩ := RectFam.exists_eq_cubes X
  obtain ⟨N, ⟨σ⟩⟩ : ∃ N, Nonempty ((Σ i, Fin (k i)) ≃ Fin N) := ⟨_, ⟨finSigmaFinEquiv⟩⟩
  let α : Fin N → Option (Fin m) := fun p => some (σ.symm p).1
  let e : ∀ j, (Σ _ : {p // α p = some j}, Fin 1) ≃ Fin (k j) := fun j =>
    (Equiv.sigmaUnique _ _).trans
      ((σ.symm.subtypeEquiv fun p => Option.some_inj).trans (Equiv.sigmaSubtype j))
  exact ⟨N, RectFam.unionHom e, rectCoCartesian_unionHom (k := fun _ => 1) e,
    fun i => (congrFun (RectFam.index_unionHom (k := fun _ => 1) e) i).trans_ne
      (Option.some_ne_none _),
    fun M g => exists_comp_unionHom_eq e g⟩

/-- A morphism from single points to one point is determined by the points that it keeps. -/
theorem hom_ext_toPoint {N : ℕ} {f g : singlePoints.{w} N ⟶ singlePoints 1}
    (h : ∀ i, (RectFam.index 0).map f i ≠ none ↔ (RectFam.index 0).map g i ≠ none) : f = g := by
  refine Subtype.ext (Subtype.ext (funext fun i => ?_))
  have hi : (f.1.1 i).index ≠ none ↔ (g.1.1 i).index ≠ none := h i
  rcases hf : f.1.1 i with x | ⟨j, ε⟩ <;> rcases hg : g.1.1 i with x' | ⟨j', ε'⟩ <;>
    rw [hf, hg] at hi
  · exact absurd rfl (hi.2 (Option.some_ne_none j'))
  · exact absurd rfl (hi.1 (Option.some_ne_none j))
  · obtain rfl : j = j' := Subsingleton.elim (α := Fin 1) _ _
    exact congrArg (fun t => Sum.inr (⟨j, t⟩ : Σ j, Emb1 _ _))
      (emb1_zero_ext fun _ => Subsingleton.elim (α := Fin 1) _ _)

/-- The projection of a family of single points to one of them. -/
theorem exists_keepPoint {N : ℕ} (p : Fin N) : ∃ c : singlePoints.{w} N ⟶ singlePoints 1,
    rectCoCartesian 0 c ∧ ∀ i, (RectFam.index 0).map c i ≠ none ↔ i = p := by
  let α : Fin N → Option (Fin 1) := fun i => if i = p then some 0 else none
  have h : ∀ i j, α i = some j ↔ i = p := fun i j => by
    simp [α, Subsingleton.elim j 0]
  let e : ∀ j, (Σ _ : {i // α i = some j}, Fin 1) ≃ Fin 1 := fun j =>
    (Equiv.sigmaUnique _ _).trans ((Equiv.subtypeEquivRight fun i => h i j).trans
      (Equiv.ofUnique _ _))
  refine ⟨RectFam.unionHom e, rectCoCartesian_unionHom (k := fun _ => 1) e, fun i => ?_⟩
  have hi := congrFun (RectFam.index_unionHom.{w} (n := 0) (k := fun _ => 1) e) i
  exact Option.ne_none_iff_exists'.trans
    ⟨fun ⟨j, hj⟩ => (h i j).1 (hi.symm.trans hj), fun hp => ⟨(0 : Fin 1), hi.trans ((h i 0).2 hp)⟩⟩

/-- A morphism from single points to one point keeps one of the points, or it factors through the
empty family. -/
theorem exists_eq_or_factors {N : ℕ} (h : singlePoints.{w} N ⟶ singlePoints 1) :
    (∃ p, ∀ i, (RectFam.index 0).map h i ≠ none ↔ i = p) ∨
      ∃ (a : singlePoints.{w} N ⟶ RectFam.cubes (fun i : Fin 0 => i.elim0))
        (b : RectFam.cubes.{w} (fun i : Fin 0 => i.elim0) ⟶ singlePoints 1), a ≫ b = h := by
  by_cases hp : ∃ p, (RectFam.index 0).map h p ≠ none
  · obtain ⟨p, hp⟩ := hp
    refine Or.inl ⟨p, fun i => ⟨fun hi => ?_, fun hi => hi ▸ hp⟩⟩
    have key : ∀ i, (RectFam.index 0).map h i ≠ none → ∃ ε, h.1.1 i = Sum.inr ⟨(0 : Fin 1), ε⟩ := by
      intro i hi
      replace hi : (h.1.1 i).index ≠ none := hi
      rcases hh : h.1.1 i with x | ⟨j, ε⟩
      · rw [hh] at hi
        exact absurd rfl hi
      · obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
        exact ⟨ε, rfl⟩
    obtain ⟨ε, hε⟩ := key i hi
    obtain ⟨ε', hε'⟩ := key p hp
    exact eq_of_slot_eq h hε hε' (Prod.ext (Subsingleton.elim (α := Fin 1) _ _)
      (Subtype.ext (Subsingleton.elim _ _)))
  · refine Or.inr ⟨⟨⟨fun _ => Sum.inl PUnit.unit, fun _ _ _ _ _ _ h => absurd h Sum.inl_ne_inr⟩,
      fun _ => trivial⟩, ⟨⟨fun i => i.elim0, fun i => i.elim0⟩, fun i => i.elim0⟩,
      hom_ext_toPoint fun i => ?_⟩
    exact iff_of_false (fun h' => h' rfl) fun h' => hp ⟨i, h'⟩

/-! ### Segal functors on families of points -/

variable {L L' : RectFam.{w} 0 ⥤ Type} (hL : IsSegal (RectFam.index 0) (rectCoCartesian 0) L)

include hL in
/-- The value of a Segal functor does not change along a coCartesian morphism that keeps all
members. -/
theorem IsSegal.map_bijective {X Y : RectFam.{w} 0} {f : X ⟶ Y} (hf : rectCoCartesian 0 f)
    (h : ∀ i, (RectFam.index 0).map f i ≠ none) : Function.Bijective (L.map f) := by
  have := hL Unit X (fun _ => Y) (fun _ => f) (fun _ => hf) fun i => ⟨(), h i, fun _ _ => rfl⟩
  exact (Equiv.funUnique Unit (L.obj Y)).bijective.comp this

include hL in
/-- The values of a Segal functor at the points of a family of single points. -/
theorem IsSegal.bijective_points {N : ℕ} {c : Fin N → (singlePoints.{w} N ⟶ singlePoints 1)}
    (hc : ∀ p, rectCoCartesian 0 (c p))
    (h : ∀ p i, (RectFam.index 0).map (c p) i ≠ none ↔ i = p) :
    Function.Bijective fun (x : L.obj (singlePoints N)) p => L.map (c p) x :=
  hL (Fin N) (singlePoints N) (fun _ => singlePoints 1) c hc fun i =>
    ⟨i, (h i i).2 rfl, fun p hp => ((h p i).1 hp).symm⟩

variable (hL' : IsSegal (RectFam.index 0) (rectCoCartesian 0) L')

include hL hL' in
/-- Natural transformations between Segal functors on families of points are determined by their
value at one point. -/
theorem hom_ext_of_point {t t' : L ⟶ L'}
    (h : t.app (RectFam.cubes fun _ : Fin 1 => 1) = t'.app (RectFam.cubes fun _ : Fin 1 => 1)) :
    t = t' := by
  ext X x
  obtain ⟨N, c, hc, hi, -⟩ := exists_points X
  obtain ⟨z, rfl⟩ := (hL.map_bijective hc hi).surjective x
  choose e he he' using fun p : Fin N => exists_keepPoint.{w} p
  have hz : t.app _ z = t'.app _ z := (hL'.bijective_points he he').injective (funext fun p =>
    (NatTrans.naturality_apply t (e p) z).symm.trans
      ((congrArg (fun f => f (L.map (e p) z)) h).trans (NatTrans.naturality_apply t' (e p) z)))
  exact (NatTrans.naturality_apply t c z).trans ((congrArg (L'.map c) hz).trans
    (NatTrans.naturality_apply t' c z).symm)

include hL hL' in
/-- A map of the values at one point that preserves the elements coming from the empty family
extends to a natural transformation of Segal functors on families of points. -/
theorem exists_hom_of_point
    (u : L.obj (RectFam.cubes fun _ : Fin 1 => 1) ⟶ L'.obj (RectFam.cubes fun _ : Fin 1 => 1))
    (hu : ∀ (f : RectFam.cubes (fun i : Fin 0 => i.elim0) ⟶ RectFam.cubes fun _ : Fin 1 => 1)
      (x : L.obj _) (x' : L'.obj _), u (L.map f x) = L'.map f x') :
    ∃ t : L ⟶ L', t.app (RectFam.cubes fun _ : Fin 1 => 1) = u := by
  choose e he he' using fun (N : ℕ) (p : Fin N) => exists_keepPoint.{w} p
  choose T hT using fun (N : ℕ) (z : L.obj (singlePoints N)) =>
    (hL'.bijective_points (he N) (he' N)).surjective fun p => u (L.map (e N p) z)
  -- the map at a family of single points is compatible with every morphism to one point
  have hpt : ∀ (N : ℕ) (z : L.obj (singlePoints N)) (f : singlePoints N ⟶ singlePoints 1),
      L'.map f (T N z) = u (L.map f z) := fun N z f => by
    obtain ⟨p, hp⟩ | ⟨a, b, rfl⟩ := exists_eq_or_factors f
    · obtain rfl : f = e N p := hom_ext_toPoint fun i => (hp i).trans (he' N p i).symm
      exact congrFun (hT N z) p
    · exact (Functor.map_comp_apply L' a b _).trans ((hu b _ _).symm.trans
        (congrArg u (Functor.map_comp_apply L a b z).symm))
  -- it is natural in families of single points
  have hnat : ∀ (M N : ℕ) (g : singlePoints M ⟶ singlePoints N) (z : L.obj (singlePoints M)),
      L'.map g (T M z) = T N (L.map g z) := fun M N g z =>
    (hL'.bijective_points (he N) (he' N)).injective (funext fun p =>
      (Functor.map_comp_apply L' g (e N p) _).symm.trans ((hpt M z _).trans
        ((congrArg u (Functor.map_comp_apply L g (e N p) z)).trans (congrFun (hT N _) p).symm)))
  choose N c hc hi hl using exists_points.{w}
  choose s hs using fun X => (hL.map_bijective (hc X) (hi X)).surjective
  refine ⟨{ app := fun X => ↾fun x => L'.map (c X) (T (N X) (s X x)), naturality := ?_ }, ?_⟩
  · intro X Y f
    ext x
    obtain ⟨g, hg⟩ := hl Y _ (c X ≫ f)
    have h : L.map g (s X x) = s Y (L.map f x) :=
      (hL.map_bijective (hc Y) (hi Y)).injective <| by
        rw [← Functor.map_comp_apply, hg, Functor.map_comp_apply, hs, hs]
    change L'.map (c Y) (T (N Y) (s Y (L.map f x))) = L'.map f (L'.map (c X) (T (N X) (s X x)))
    rw [← h, ← hnat, ← Functor.map_comp_apply, hg, Functor.map_comp_apply]
  · ext x
    change L'.map (c (singlePoints 1)) (T _ (s _ x)) = u x
    rw [hpt, hs]

end FurtherTheory.SetCentres

end
