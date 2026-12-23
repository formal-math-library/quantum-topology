import Canon.Lemmas.FurtherTheory.SetCentres.Segal
import Canon.Lemmas.FieldTheoryResults.DefectTriple.SplitFamilies

/-!
# Natural maps between functors to sets on the families of left module colours

A functor to sets on the envelope of the operad of left modules that turns disjoint unions into
products is given by its values at the algebra colour and the module colour.  So a natural map
between two such functors is determined by its two components there, and two maps that respect
the action of the algebra on the module extend to a natural map when the action separates the
elements of the algebra.

## Main results

* `FurtherTheory.SetCentres.hom_ext_of_colours`: natural maps with the same components at the two
  colours are equal.
* `FurtherTheory.SetCentres.exists_hom_of_colours`: maps at the two colours that respect the
  action extend.
-/

universe w

open CategoryTheory SSet Simplicial Opposite InfinityCat FactorizationHomology ChainFactorization

noncomputable section

namespace FurtherTheory.SetCentres

open FieldTheoryResults.DefectTriple (split splitCounit)

/-- The family of the points of `S`, one member for each. -/
abbrev pointFamily (S : leftModuleOperad.Pair) : ModuleFamily.{w} :=
  ⟨S.1, S, id⟩

/-- The family with one point, which is marked if it lies in `T`. -/
abbrev pointColour (T : Set (Fin 1)) : ModuleFamily.{w} :=
  ⟨1, leftModuleOperad.Pair.mk 1 T, fun _ => 0⟩

/-! ### Morphisms out of a family of points -/

section Fibres

variable {S : leftModuleOperad.Pair} {Y : ModuleFamily.{w}}

/-- A morphism out of a family of points is determined by its fibres. -/
theorem hom_ext_fibre {f g : pointFamily.{w} S ⟶ Y}
    (h : ∀ j, f.1.1.fibre j = g.1.1.fibre j) : f = g := by
  have hm : f.1.1.map = g.1.1.map := funext fun i => Option.ext fun j => by
    rw [← f.1.1.mem_fibre, ← g.1.1.mem_fibre, h]
  exact ModuleFamily.hom_ext hm (funext h) (funext fun i => (f.2 i).trans
    ((congrArg (fun m => (m i).map Y.index) hm).trans (g.2 i).symm))

open Classical in
/-- Disjoint lists of points, of unmarked ones over an unmarked point and of unmarked ones
followed by a marked one over a marked point, are the fibres of a morphism. -/
theorem exists_hom_fibre (l : Fin Y.points.1 → List (Fin S.1)) (h₁ : ∀ j, (l j).Nodup)
    (h₂ : ∀ i j j', i ∈ l j → i ∈ l j' → j = j') (h₃ : ∀ i ∈ S.2, ∀ j, i ∈ l j → j ∈ Y.points.2)
    (h₄ : ∀ j ∈ Y.points.2, ∃ l' s, l j = l' ++ [s] ∧ s ∈ S.2 ∧ ∀ i ∈ l', i ∉ S.2) :
    ∃ f : pointFamily.{w} S ⟶ Y, ∀ j, f.1.1.fibre j = l j := by
  let m : Fin S.1 → Option (Fin Y.points.1) := fun i =>
    if h : ∃ j, i ∈ l j then some h.choose else none
  have hm : ∀ i j, i ∈ l j ↔ m i = some j := fun i j => by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have h' : ∃ j, i ∈ l j := ⟨j, h⟩
      exact (dif_pos h').trans (congrArg some (h₂ i _ _ h'.choose_spec h))
    · by_cases h' : ∃ j, i ∈ l j
      · exact Option.some_injective _ ((dif_pos h').symm.trans h) ▸ h'.choose_spec
      · exact absurd ((dif_neg h').symm.trans h).symm (Option.some_ne_none j)
  exact ⟨⟨(⟨(m, l), h₁, hm, fun i hi j h => h₃ i hi j ((hm i j).2 h), h₄⟩,
    fun i => (m i).map Y.index), fun _ => rfl⟩, fun _ => rfl⟩

/-- The members that a morphism out of a family of points keeps are those in the fibres. -/
theorem index_map_ne_none_iff (f : pointFamily.{w} S ⟶ Y) (i : Fin S.1) :
    ModuleFamily.indexFunctor.map f i ≠ none ↔ ∃ j, i ∈ f.1.1.fibre j := by
  have h : ModuleFamily.indexFunctor.map f i = none ↔ f.1.1.map i = none :=
    (iff_of_eq (congrArg (· = none) (f.2 i))).trans Option.map_eq_none_iff
  exact (not_congr h).trans (Option.ne_none_iff_exists'.trans
    (exists_congr fun j => (f.1.1.mem_fibre i j).symm))

end Fibres

/-! ### Values of functors that turn disjoint unions into products -/

/-- Two morphisms of the class between which the members are shared out make the value of a Segal
functor a product. -/
theorem bijective_pair {C : Type*} [Category* C] {σ : C ⥤ FinPtd.{w}} {W : MorphismProperty C}
    {L : C ⥤ Type} (hL : IsSegal σ W L) {X Y Z : C} (f : X ⟶ Y) (g : X ⟶ Z) (hf : W f) (hg : W g)
    (h : ∀ i : Fin (σ.obj X).card, σ.map f i ≠ none ↔ σ.map g i = none) :
    Function.Bijective fun x => (L.map f x, L.map g x) := by
  have hb := hL Bool X (fun b => cond b Y Z) (fun b => match b with
      | true => f
      | false => g)
    (fun b => match b with
      | true => hf
      | false => hg) fun i => by
      by_cases hi : σ.map f i = none
      · refine ⟨false, fun h' => (h i).2 h' hi, fun b hb => ?_⟩
        cases b
        exacts [rfl, absurd hi hb]
      · refine ⟨true, hi, fun b hb => ?_⟩
        cases b
        exacts [absurd ((h i).1 hi) hb, rfl]
  refine ⟨fun x y hxy => hb.1 (funext fun b => ?_), fun y => ?_⟩
  · cases b
    exacts [congrArg Prod.snd hxy, congrArg Prod.fst hxy]
  · obtain ⟨x, hx⟩ := hb.2 fun b => match b with
      | true => y.1
      | false => y.2
    exact ⟨x, Prod.ext (congrFun hx true) (congrFun hx false)⟩

section Values

variable {L : ModuleFamily.{w} ⥤ Type}
  (hL : IsSegal ModuleFamily.indexFunctor moduleCoCartesian L)

/-- The morphism that puts the points of a family into their members. -/
abbrev collect (X : ModuleFamily.{w}) : pointFamily.{w} X.points ⟶ X :=
  ModuleFamily.regroup (pointFamily X.points) X.index

include hL

/-- Grouping the points of a family in another way does not change the value. -/
theorem bijective_regroup (X : ModuleFamily.{w}) {k : ℕ} (α : Fin X.card → Fin k) :
    Function.Bijective (L.map (ModuleFamily.regroup X α)) := by
  have h := hL Unit _ (fun _ => _) (fun _ => ModuleFamily.regroup X α)
    (fun _ => ModuleFamily.isCoCartesianEdge_regroup _ _)
    fun _ => ⟨(), Option.some_ne_none _, fun _ _ => rfl⟩
  exact ⟨fun x y hxy => h.1 (funext fun _ => hxy),
    fun y => (h.2 fun _ => y).imp fun x hx => congrFun hx ()⟩

/-- The value at a family is that at the family of its points. -/
theorem bijective_collect (X : ModuleFamily.{w}) : Function.Bijective (L.map (collect X)) :=
  bijective_regroup hL _ _

/-- The value at a family of points is the product of those at the colours of the points. -/
theorem bijective_keep (S : leftModuleOperad.Pair) : Function.Bijective
    fun (x : L.obj (pointFamily S)) i => L.map (ModuleFamily.keep (pointFamily S) i) x :=
  hL (Fin S.1) _ _ _ (ModuleFamily.isCoCartesianEdge_keep (pointFamily S)) fun i =>
    ⟨i, (index_map_ne_none_iff _ i).2 ⟨(0 : Fin 1), List.mem_singleton_self i⟩, fun _ hk =>
      (List.mem_singleton.1 ((index_map_ne_none_iff _ i).1 hk).choose_spec).symm⟩

end Values

/-- A point goes to a point of the same colour. -/
theorem exists_hom_single {S : leftModuleOperad.Pair} {T : Set (Fin 1)} (i : Fin S.1)
    (h : i ∈ S.2 ↔ (0 : Fin 1) ∈ T) :
    ∃ f : pointFamily.{w} S ⟶ pointColour T, f.1.1.fibre (0 : Fin 1) = [i] := by
  obtain ⟨f, hf⟩ := exists_hom_fibre (S := S) (Y := pointColour.{w} T) (fun _ => [i])
    (fun _ => List.nodup_singleton _) (fun _ _ _ _ _ => Subsingleton.elim (α := Fin 1) _ _)
    (fun k hk (j : Fin 1) hj => by
      rw [Subsingleton.elim j 0]
      exact h.1 (List.mem_singleton.1 hj ▸ hk))
    (fun (j : Fin 1) hj => ⟨[], i, rfl, h.2 (Subsingleton.elim j 0 ▸ hj),
      fun _ h => absurd h List.not_mem_nil⟩)
  exact ⟨f, hf (0 : Fin 1)⟩

/-- The projection of the pair to its module colour is coCartesian. -/
theorem moduleCoCartesian_toModule : moduleCoCartesian toModule.{w} :=
  ModuleFamily.isCoCartesianEdge_of_fibre_singleton toModule (fun _ : Fin 1 => (1 : Fin 2))
    fun _ => rfl

/-- Morphisms to the pair of an algebra and a module point, by fibres. -/
theorem exists_hom_actingPair {S : leftModuleOperad.Pair} (l l' : List (Fin S.1)) (s : Fin S.1)
    (hs : s ∈ S.2) (hl : ∀ i ∈ l ++ l', i ∉ S.2) (hn : (l ++ (l' ++ [s])).Nodup) :
    ∃ g : pointFamily.{w} S ⟶ ModuleFamily.actingPair,
      g.1.1.fibre (0 : Fin 2) = l ∧ g.1.1.fibre (1 : Fin 2) = l' ++ [s] := by
  obtain ⟨h₁, h₂, hd⟩ := List.nodup_append.1 hn
  obtain ⟨g, hg⟩ := exists_hom_fibre (S := S) (Y := ModuleFamily.actingPair.{w})
    (fun j : Fin 2 => if j = 0 then l else l' ++ [s]) (Fin.forall_fin_two.2 ⟨h₁, h₂⟩)
    (fun i => Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨fun _ _ => rfl,
      fun h h' => absurd rfl (hd i h i h')⟩, Fin.forall_fin_two.2
        ⟨fun h h' => absurd rfl (hd i h' i h), fun _ _ => rfl⟩⟩)
    (fun i hi => Fin.forall_fin_two.2
      ⟨fun h => absurd hi (hl i (List.mem_append_left _ h)), fun _ => rfl⟩)
    (Fin.forall_fin_two.2
      ⟨fun h => absurd (Set.mem_singleton_iff.1 h : (0 : Fin 2) = 1) (by decide),
        fun _ => ⟨l', s, rfl, hs, fun i h => hl i (List.mem_append_right _ h)⟩⟩)
  exact ⟨g, hg (0 : Fin 2), hg (1 : Fin 2)⟩

/-! ### One more module point -/

/-- The points of `S` and one more marked point. -/
def addModule (S : leftModuleOperad.Pair) : leftModuleOperad.Pair :=
  leftModuleOperad.Pair.mk (S.1 + 1) {i | ∀ j : Fin S.1, j.castSucc = i → j ∈ S.2}

/-- The last point is marked. -/
theorem last_mem_addModule (S : leftModuleOperad.Pair) : Fin.last S.1 ∈ (addModule S).2 :=
  fun j hj => absurd hj (Fin.castSucc_ne_last j)

/-- The other points are marked as in `S`. -/
theorem castSucc_mem_addModule {S : leftModuleOperad.Pair} (j : Fin S.1) :
    j.castSucc ∈ (addModule S).2 ↔ j ∈ S.2 :=
  ⟨fun h => h j rfl, fun h _ hk => Fin.castSucc_injective _ hk ▸ h⟩

/-- The value at the points of `S` and one more marked point is the product of the values at the
points of `S` and at the module colour. -/
theorem exists_addModule (S : leftModuleOperad.Pair) :
    ∃ (d : pointFamily.{w} (addModule S) ⟶ pointFamily S)
      (e : pointFamily.{w} (addModule S) ⟶ ModuleFamily.module),
      (∀ j : Fin S.1, d.1.1.fibre j = [j.castSucc]) ∧ e.1.1.fibre (0 : Fin 1) = [Fin.last S.1] ∧
        ∀ L : ModuleFamily.{w} ⥤ Type, IsSegal ModuleFamily.indexFunctor moduleCoCartesian L →
          Function.Bijective fun y => (L.map d y, L.map e y) := by
  obtain ⟨d, hd⟩ := exists_hom_fibre (S := addModule S) (Y := pointFamily.{w} S)
    (fun j : Fin S.1 => [j.castSucc]) (fun _ => List.nodup_singleton _)
    (fun i j j' hj hj' => Fin.castSucc_injective _
      ((List.mem_singleton.1 hj).symm.trans (List.mem_singleton.1 hj')))
    (fun i hi j hj => (castSucc_mem_addModule j).1 (List.mem_singleton.1 hj ▸ hi))
    (fun j hj => ⟨[], j.castSucc, rfl, (castSucc_mem_addModule j).2 hj,
      fun _ h => absurd h List.not_mem_nil⟩)
  obtain ⟨e, he⟩ := exists_hom_single.{w} (S := addModule S) (T := Set.univ) (Fin.last S.1)
    (iff_of_true (last_mem_addModule S) (Set.mem_univ _))
  have hdc : moduleCoCartesian d := ModuleFamily.isCoCartesianEdge_of_fibre_singleton d _ hd
  have hec : moduleCoCartesian e := ModuleFamily.isCoCartesianEdge_of_fibre_singleton e
    (fun _ => Fin.last S.1) fun (j : Fin 1) => Subsingleton.elim 0 j ▸ he
  refine ⟨d, e, hd, he, fun L hL => bijective_pair hL d e hdc hec (Fin.lastCases
    ⟨fun h => ?_, fun h => absurd h ((index_map_ne_none_iff e _).2
      ⟨(0 : Fin 1), he ▸ List.mem_singleton_self _⟩)⟩
    fun j => iff_of_true ((index_map_ne_none_iff d _).2 ⟨j, hd j ▸ List.mem_singleton_self _⟩)
      (of_not_not fun h => ?_))⟩
  · obtain ⟨j, hj⟩ := (index_map_ne_none_iff d _).1 h
    rw [hd] at hj
    exact absurd (List.mem_singleton.1 hj).symm (Fin.castSucc_ne_last j)
  · obtain ⟨t, ht⟩ := (index_map_ne_none_iff e _).1 h
    rw [Subsingleton.elim (α := Fin 1) t 0, he] at ht
    exact Fin.castSucc_ne_last j (List.mem_singleton.1 ht)

/-- Unmarked points of `S` and the added marked point after them, in two lists, are a morphism to
the pair of an algebra and a module point. -/
theorem exists_hom_addModule {S : leftModuleOperad.Pair} (l l' : List (Fin S.1))
    (hl : ∀ i ∈ l ++ l', i ∉ S.2) (hn : (l ++ l').Nodup) :
    ∃ g : pointFamily.{w} (addModule S) ⟶ ModuleFamily.actingPair,
      g.1.1.fibre (0 : Fin 2) = l.map Fin.castSucc ∧
        g.1.1.fibre (1 : Fin 2) = l'.map Fin.castSucc ++ [Fin.last S.1] := by
  have hn' : ((l ++ l').map Fin.castSucc ++ [Fin.last S.1]).Nodup :=
    List.nodup_append.2 ⟨hn.map (Fin.castSucc_injective _), List.nodup_singleton _,
      fun i hi j hj => by
        obtain ⟨k, -, rfl⟩ := List.mem_map.1 hi
        exact List.mem_singleton.1 hj ▸ Fin.castSucc_ne_last k⟩
  rw [List.map_append, List.append_assoc] at hn'
  refine exists_hom_actingPair.{w} (S := addModule S) _ _ _ (last_mem_addModule S)
    (fun i hi hi' => ?_) hn'
  rcases List.mem_append.1 hi with h | h <;> obtain ⟨j, hj, rfl⟩ := List.mem_map.1 h
  exacts [hl j (List.mem_append_left _ hj) ((castSucc_mem_addModule j).1 hi'),
    hl j (List.mem_append_right _ hj) ((castSucc_mem_addModule j).1 hi')]

/-! ### Elements with corresponding values at the points -/

section Matched

variable {L L' : ModuleFamily.{w} ⥤ Type}
  (θ : ∀ T, L.obj (pointColour T) → L'.obj (pointColour T))

/-- Two elements over a family of points *match* when `θ` carries the values of the first at the
colours of the points to those of the second. -/
def Matched {S : leftModuleOperad.Pair} (x : L.obj (pointFamily S)) (x' : L'.obj (pointFamily S)) :
    Prop :=
  ∀ i, θ {_j | i ∈ S.2} (L.map (ModuleFamily.keep (pointFamily S) i) x) =
    L'.map (ModuleFamily.keep (pointFamily S) i) x'

variable {θ} {S : leftModuleOperad.Pair} {x : L.obj (pointFamily S)} {x' : L'.obj (pointFamily S)}

/-- The colour of a point that a morphism keeps. -/
theorem colour_eq {T : Set (Fin 1)} (f : pointFamily.{w} S ⟶ pointColour T) (i : Fin S.1)
    (hf : f.1.1.fibre (0 : Fin 1) = [i]) : T = {_j | i ∈ S.2} := by
  have hi : f.1.1.map i = some (0 : Fin 1) :=
    (f.1.1.mem_fibre i (0 : Fin 1)).1 (hf ▸ List.mem_singleton_self i)
  refine Set.ext fun j => ?_
  obtain rfl : (0 : Fin 1) = j := Subsingleton.elim _ _
  refine ⟨fun h => ?_, fun h => f.1.1.mem_of_map_eq h hi⟩
  obtain ⟨l, s, hl, hs, -⟩ := f.1.1.exists_fibre_eq (j := (0 : Fin 1)) h
  exact List.mem_singleton.1 (hf ▸ hl ▸ List.mem_append_right l List.mem_cons_self) ▸ hs

/-- Whether two elements correspond at a point does not depend on the morphism that keeps it. -/
theorem apply_single {T T' : Set (Fin 1)} {f : pointFamily.{w} S ⟶ pointColour T}
    {g : pointFamily.{w} S ⟶ pointColour T'} (i : Fin S.1)
    (hf : f.1.1.fibre (0 : Fin 1) = [i]) (hg : g.1.1.fibre (0 : Fin 1) = [i])
    (h : θ T (L.map f x) = L'.map f x') : θ T' (L.map g x) = L'.map g x' := by
  obtain rfl := colour_eq f i hf
  obtain rfl := colour_eq g i hg
  obtain rfl : f = g := hom_ext_fibre fun (j : Fin 1) => by
    rw [Subsingleton.elim j 0]
    exact hf.trans hg.symm
  exact h

omit x x' in
/-- Elements correspond along a composite when their images do along its second part. -/
theorem apply_comp_iff {X Y : ModuleFamily.{w}} {T : Set (Fin 1)} (g : X ⟶ Y)
    (f : Y ⟶ pointColour T) (y : L.obj X) (y' : L'.obj X) :
    θ T (L.map (g ≫ f) y) = L'.map (g ≫ f) y' ↔
      θ T (L.map f (L.map g y)) = L'.map f (L'.map g y') := by
  rw [Functor.map_comp_apply, Functor.map_comp_apply]

/-- The values at a morphism to the module colour. -/
theorem Matched.apply_module (h : Matched θ x x')
    (hact : ∀ (z : L.obj ModuleFamily.actingPair) (z' : L'.obj ModuleFamily.actingPair),
      θ ∅ (L.map ModuleFamily.toAlgebra z) = L'.map ModuleFamily.toAlgebra z' →
      θ Set.univ (L.map toModule z) = L'.map toModule z' →
        θ Set.univ (L.map actPair z) = L'.map actPair z')
    (f : pointFamily.{w} S ⟶ ModuleFamily.module) :
    θ Set.univ (L.map f x) = L'.map f x' := by
  generalize hl : f.1.1.fibre (0 : Fin 1) = l
  induction l generalizing f with
  | nil =>
    obtain ⟨l, s, hl', -, -⟩ := f.1.1.exists_fibre_eq (j := (0 : Fin 1)) (Set.mem_univ _)
    exact absurd (hl'.symm.trans hl) (by simp)
  | cons p l ih =>
    rcases l with _ | ⟨q, l⟩
    · exact apply_single p rfl hl (h p)
    · obtain ⟨l', s, hl', hs, hls⟩ := f.1.1.exists_fibre_eq (j := (0 : Fin 1)) (Set.mem_univ _)
      rw [hl] at hl'
      rcases l' with _ | ⟨p', l'⟩
      · exact absurd hl' (by simp)
      obtain ⟨rfl, hl''⟩ := List.cons.inj hl'
      obtain ⟨g, hg₀, hg₁⟩ := exists_hom_actingPair.{w} [p] l' s hs hls
        (by
          have := f.1.1.nodup_fibre (0 : Fin 1)
          rw [hl, hl''] at this
          exact this)
      have hg₁' : (g ≫ toModule).1.1.fibre (0 : Fin 1) = q :: l :=
        (List.flatMap_singleton _ _).trans (hg₁.trans hl''.symm)
      have hgf : g ≫ actPair = f := hom_ext_fibre fun (j : Fin 1) => by
        rw [Subsingleton.elim j 0, hl, hl'']
        change g.1.1.fibre (0 : Fin 2) ++ (g.1.1.fibre (1 : Fin 2) ++ []) = _
        rw [hg₀, hg₁, List.append_nil]
        rfl
      rw [← hgf]
      exact (apply_comp_iff g actPair x x').2 (hact _ _
        ((apply_comp_iff g ModuleFamily.toAlgebra x x').1
          (apply_single p rfl ((List.flatMap_singleton _ _).trans hg₀) (h p)))
        ((apply_comp_iff g toModule x x').1 (ih _ hg₁')))

/-- The values at a morphism to the algebra colour. -/
theorem Matched.apply_algebra (hL : IsSegal ModuleFamily.indexFunctor moduleCoCartesian L)
    (hL' : IsSegal ModuleFamily.indexFunctor moduleCoCartesian L') (h : Matched θ x x')
    (hv : Function.Surjective (θ Set.univ))
    (hact : ∀ (z : L.obj ModuleFamily.actingPair) (z' : L'.obj ModuleFamily.actingPair),
      θ ∅ (L.map ModuleFamily.toAlgebra z) = L'.map ModuleFamily.toAlgebra z' →
      θ Set.univ (L.map toModule z) = L'.map toModule z' →
        θ Set.univ (L.map actPair z) = L'.map actPair z')
    (hfaith : ∀ a b : L'.obj ModuleFamily.algebra, (∀ z z' : L'.obj ModuleFamily.actingPair,
      L'.map ModuleFamily.toAlgebra z = a → L'.map ModuleFamily.toAlgebra z' = b →
        L'.map toModule z = L'.map toModule z' → L'.map actPair z = L'.map actPair z') → a = b)
    (f : pointFamily.{w} S ⟶ ModuleFamily.algebra) :
    θ ∅ (L.map f x) = L'.map f x' := by
  refine hfaith _ _ fun z z' hz hz' hzz' => ?_
  obtain ⟨m, hm⟩ := hv (L'.map toModule z)
  obtain ⟨d, e, hd, he, hb⟩ := exists_addModule.{w} S
  obtain ⟨y, hy⟩ := (hb L hL).2 (x, m)
  obtain ⟨y', hy'⟩ := (hb L' hL').2 (x', L'.map toModule z)
  obtain ⟨hyd, hye⟩ := Prod.mk.inj hy
  obtain ⟨hyd', hye'⟩ := Prod.mk.inj hy'
  have hyy : Matched θ y y' := Fin.lastCases
    (apply_single _ he rfl ((congrArg (θ Set.univ) hye).trans (hm.trans hye'.symm)))
    fun j => apply_single (f := d ≫ ModuleFamily.keep (pointFamily S) j) _
      ((List.flatMap_singleton _ _).trans (hd j)) rfl
        ((apply_comp_iff d _ y y').2 (hyd.symm ▸ hyd'.symm ▸ h j))
  obtain ⟨F, hF₀, hF₁⟩ := exists_hom_addModule.{w} (f.1.1.fibre (0 : Fin 1)) []
    (fun i hi hi' => f.1.1.mem_of_map_eq hi' ((f.1.1.mem_fibre i (0 : Fin 1)).1
      ((List.mem_append.1 hi).resolve_right List.not_mem_nil)))
    ((List.append_nil _).symm ▸ f.1.1.nodup_fibre (0 : Fin 1))
  have hFd : F ≫ ModuleFamily.toAlgebra = d ≫ f := hom_ext_fibre fun (j : Fin 1) => by
    rw [Subsingleton.elim j 0]
    exact (List.flatMap_singleton _ _).trans (hF₀.trans (List.map_eq_flatMap.trans
      (congrArg (List.flatMap · (f.1.1.fibre (0 : Fin 1))) (funext hd).symm)))
  have hFe : F ≫ toModule = e := hom_ext_fibre fun (j : Fin 1) => by
    rw [Subsingleton.elim j 0]
    exact (List.flatMap_singleton _ _).trans (hF₁.trans he.symm)
  have hz'' : L'.map F y' = z' := by
    refine (bijective_pair hL' ModuleFamily.toAlgebra toModule
      ModuleFamily.isCoCartesianEdge_toAlgebra moduleCoCartesian_toModule
        (Fin.forall_fin_two.2 ⟨iff_of_true (Option.some_ne_none _) rfl,
          iff_of_false (fun h => h rfl) (Option.some_ne_none _)⟩)).1 (Prod.ext ?_ ?_)
    · change L'.map ModuleFamily.toAlgebra (L'.map F y') = L'.map ModuleFamily.toAlgebra z'
      rw [← Functor.map_comp_apply, hFd, Functor.map_comp_apply, hyd', hz']
    · change L'.map toModule (L'.map F y') = L'.map toModule z'
      rw [← Functor.map_comp_apply, hFe]
      exact hye'.trans hzz'
  have hFz := hact (L.map F y) z
    (by rw [← Functor.map_comp_apply, hFd, Functor.map_comp_apply, hyd, hz])
    (by
      rw [← Functor.map_comp_apply, hFe]
      exact (congrArg (θ Set.univ) hye).trans hm)
  rw [← hFz, ← hz'']
  exact (apply_comp_iff F actPair y y').1 (hyy.apply_module hact _)

end Matched

/-! ### Natural maps -/

section Natural

variable {L L' : ModuleFamily.{w} ⥤ Type}
  (hL : IsSegal ModuleFamily.indexFunctor moduleCoCartesian L)
  (hL' : IsSegal ModuleFamily.indexFunctor moduleCoCartesian L')

include hL hL'

/-- Natural maps with the same components at the algebra and the module colour are equal. -/
theorem hom_ext_of_colours {t t' : L ⟶ L'}
    (ha : t.app ModuleFamily.algebra = t'.app ModuleFamily.algebra)
    (hm : t.app ModuleFamily.module = t'.app ModuleFamily.module) : t = t' := by
  refine NatTrans.ext (funext fun X => ConcreteCategory.hom_ext _ _ fun x => ?_)
  obtain ⟨y, rfl⟩ := (bijective_collect hL X).2 x
  rw [NatTrans.naturality_apply, NatTrans.naturality_apply]
  refine congrArg _ ((bijective_keep hL' X.points).1 (funext fun i => ?_))
  have hi : t.app (ModuleFamily.colour (pointFamily X.points) i) =
      t'.app (ModuleFamily.colour (pointFamily X.points) i) := by
    rcases ModuleFamily.colour_eq_or (pointFamily.{w} X.points) i with h | h
    exacts [h ▸ hm, h ▸ ha]
  change L'.map _ (t.app _ y) = L'.map _ (t'.app _ y)
  rw [← NatTrans.naturality_apply, ← NatTrans.naturality_apply, hi]

/-- Maps at the algebra and the module colour that respect the action are the components of a
natural map, if the one at the module colour is surjective and the action separates the elements
of the algebra. -/
theorem exists_hom_of_colours
    (u : L.obj ModuleFamily.algebra ⟶ L'.obj ModuleFamily.algebra)
    (v : L.obj ModuleFamily.module ⟶ L'.obj ModuleFamily.module) (hv : Function.Surjective v)
    (hact : ∀ (z : L.obj ModuleFamily.actingPair) (z' : L'.obj ModuleFamily.actingPair),
      u (L.map ModuleFamily.toAlgebra z) = L'.map ModuleFamily.toAlgebra z' →
      v (L.map toModule z) = L'.map toModule z' → v (L.map actPair z) = L'.map actPair z')
    (hfaith : ∀ a b : L'.obj ModuleFamily.algebra, (∀ z z' : L'.obj ModuleFamily.actingPair,
      L'.map ModuleFamily.toAlgebra z = a → L'.map ModuleFamily.toAlgebra z' = b →
        L'.map toModule z = L'.map toModule z' → L'.map actPair z = L'.map actPair z') → a = b) :
    ∃ t : L ⟶ L', t.app ModuleFamily.algebra = u ∧ t.app ModuleFamily.module = v := by
  classical
  obtain ⟨θ, hθ₀, hθ₁⟩ : ∃ θ : ∀ T, L.obj (pointColour T) → L'.obj (pointColour T),
      θ ∅ = u ∧ θ Set.univ = v :=
    ⟨fun T => if h : T = ∅ then h ▸ u else
      (Subsingleton.eq_univ_of_nonempty (Set.nonempty_iff_ne_empty.2 h)).symm ▸ v,
        dif_pos rfl, dif_neg Set.univ_nonempty.ne_empty⟩
  have hv' : Function.Surjective (θ Set.univ) := hθ₁ ▸ hv
  have hact' : ∀ (z : L.obj ModuleFamily.actingPair) (z' : L'.obj ModuleFamily.actingPair),
      θ ∅ (L.map ModuleFamily.toAlgebra z) = L'.map ModuleFamily.toAlgebra z' →
      θ Set.univ (L.map toModule z) = L'.map toModule z' →
        θ Set.univ (L.map actPair z) = L'.map actPair z' := by
    rw [hθ₀, hθ₁]
    exact hact
  have happ : ∀ {S : leftModuleOperad.Pair} {y : L.obj (pointFamily S)}
      {y' : L'.obj (pointFamily S)} (_ : Matched θ y y') (T : Set (Fin 1))
      (f : pointFamily.{w} S ⟶ pointColour T), θ T (L.map f y) = L'.map f y' :=
    fun {S y y'} h T => Subsingleton.set_cases
      (p := fun T => ∀ f : pointFamily.{w} S ⟶ pointColour T, θ T (L.map f y) = L'.map f y')
        (h.apply_algebra hL hL' hv' hact' hfaith) (h.apply_module hact') T
  have hyy : ∀ {S : leftModuleOperad.Pair} (y : L.obj (pointFamily S)),
      ∃ y' : L'.obj (pointFamily S), Matched θ y y' := fun {S} y =>
    ((bijective_keep hL' S).2 fun i => θ _ (L.map (ModuleFamily.keep (pointFamily S) i) y)).imp
      fun y' h i => (congrFun h i).symm
  have hex : ∀ X (x : L.obj X), ∃ x' : L'.obj X, ∀ y y', L.map (collect X) y = x →
      Matched θ y y' → L'.map (collect X) y' = x' := fun X x => by
    obtain ⟨y, rfl⟩ := (bijective_collect hL X).2 x
    obtain ⟨y', h⟩ := hyy y
    refine ⟨L'.map (collect X) y', fun z z' hz hzz' => congrArg _ ?_⟩
    obtain rfl := (bijective_collect hL X).1 hz
    exact (bijective_keep hL' X.points).1 (funext fun i => (hzz' i).symm.trans (h i))
  choose τ hτ using hex
  refine ⟨{ app := fun X => ↾τ X, naturality := fun X Y f => ?_ }, ?_, ?_⟩
  · refine ConcreteCategory.hom_ext _ _ fun x => ?_
    obtain ⟨y, rfl⟩ := (bijective_collect hL X).2 x
    obtain ⟨y', h⟩ := hyy y
    let g : pointFamily.{w} X.points ⟶ pointFamily Y.points := (split.map f).hom
    have hg : g ≫ collect Y = collect X ≫ f := splitCounit.naturality f
    have h' : Matched θ (L.map g y) (L'.map g y') := fun j =>
      (apply_comp_iff g (ModuleFamily.keep (pointFamily Y.points) j) y y').1 (happ h _ _)
    have e := hτ Y (L.map f (L.map (collect X) y)) _ _
      (by rw [← Functor.map_comp_apply, hg, Functor.map_comp_apply]) h'
    rw [← Functor.map_comp_apply, hg, Functor.map_comp_apply] at e
    exact e.symm.trans (congrArg (L'.map f) (hτ X _ y y' rfl h))
  · refine ConcreteCategory.hom_ext _ _ fun x => ?_
    obtain ⟨y, rfl⟩ := (bijective_collect hL _).2 x
    obtain ⟨y', h⟩ := hyy y
    exact (hτ _ _ y y' rfl h).symm.trans ((happ h ∅ _).symm.trans (congrFun hθ₀ _))
  · refine ConcreteCategory.hom_ext _ _ fun x => ?_
    obtain ⟨y, rfl⟩ := (bijective_collect hL _).2 x
    obtain ⟨y', h⟩ := hyy y
    exact (hτ _ _ y y' rfl h).symm.trans ((happ h Set.univ _).symm.trans (congrFun hθ₁ _))

end Natural

end FurtherTheory.SetCentres

end
