import Canon.InfinityCat.StronglyInitial
import Canon.Lemmas.InfinityCat.CoherentHorn
import Canon.Lemmas.InfinityCat.CoherentRetract

/-!
# An initial object of a simplicial category is strongly initial in its coherent nerve

Let `i` be an object of a simplicial category `C` all of whose mapping objects `sHom i y` are
points, as for the ground ring in the simplicial category of commutative dg algebras over it.
A simplex of the coherent nerve of `C` with first vertex `i` is determined by its face opposite
to that vertex and every simplex extends to one, so `i` is strongly initial.

## Main results

* `CoherentNerve.eq_of_initial`: two simplicial functors with first object `i` that agree away
  from the first element are equal.
* `CoherentNerve.exists_extension_initial`: every simplex is a face opposite to `i`.
* `CoherentNerve.isStronglyInitial_of_initial`: the vertex of `i` is strongly initial.
-/

universe v u

open CategoryTheory Simplicial SimplicialCategory Opposite SSet

namespace CoherentNerve

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] {i : C}

/-- Two simplicial functors from a simplicial thickening with the same values on all chains of
paths are equal. -/
theorem eq_of_chainValue_eq {J : Type v} [LinearOrder J]
    {S S' : EnrichedFunctor SSet.{v} (SimplicialThickening J) C}
    (h : ∀ d t, chainValue S d t = chainValue S' d t) : S = S' := by
  have hobj : ∀ a, S.obj ⟨a⟩ = S'.obj ⟨a⟩ := fun a =>
    congrArg Sigma.fst (h (op ⦋0⦌) ⟨a, a, Chains.id a _⟩)
  obtain ⟨obj, map, map_id, map_comp⟩ := S
  obtain ⟨obj', map', map_id', map_comp'⟩ := S'
  obtain rfl : obj = obj' := funext fun a => hobj a.as
  congr
  funext a b
  ext d w
  exact eq_of_heq (Sigma.mk.inj_iff.1 (eq_of_heq
    (Sigma.mk.inj_iff.1 (h d ⟨a.as, b.as, w⟩)).2)).2

/-- Two simplicial functors from the simplicial thickening of an order with a least element `z`
that send `z` to an object with trivial mapping objects out of it and agree on the chains that
start elsewhere are equal. -/
theorem eq_of_initial {J : Type v} [LinearOrder J] {z : J}
    (hi : ∀ (y : C) (d : SimplexCategoryᵒᵖ), Subsingleton ((sHom i y).obj d))
    {S S' : EnrichedFunctor SSet.{v} (SimplicialThickening J) C} (hS : S.obj ⟨z⟩ = i)
    (hS' : S'.obj ⟨z⟩ = i)
    (h : ∀ (a b : J), a ≠ z → ∀ (d : SimplexCategoryᵒᵖ) (w : (Chains a b).obj d),
      chainValue S d ⟨a, b, w⟩ = chainValue S' d ⟨a, b, w⟩) :
    S = S' := by
  have hobj : ∀ a, S.obj ⟨a⟩ = S'.obj ⟨a⟩ := fun a => by
    by_cases ha : a = z
    · subst ha; rw [hS, hS']
    · exact congrArg Sigma.fst (h a a ha (op ⦋0⦌) (Chains.id a _))
  refine eq_of_chainValue_eq fun d ⟨a, b, w⟩ => ?_
  by_cases ha : a = z
  · subst ha
    rw [chainValue, chainValue, ← mk_sCast hS (hobj b) ((S.map _ _).app d w),
      ← mk_sCast hS' rfl ((S'.map _ _).app d w)]
    have := hi (S'.obj ⟨b⟩) d
    rw [Subsingleton.elim (sCast hS (hobj b) _) (sCast hS' rfl _)]
  · exact h a b ha d w

section

variable {n : ℕ} (hi : ∀ (y : C) (d : SimplexCategoryᵒᵖ), Unique ((sHom i y).obj d))
  (S : EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin (n + 1)))) C)

/-- The map of orders that sends an element to its predecessor and `0` to `0`. -/
def predMap (n : ℕ) : ULift.{v} (Fin (n + 2)) →o ULift.{v} (Fin (n + 1)) :=
  (SimplexCategory.σ (0 : Fin (n + 1))).toOrderHom.uliftMap

/-- The objects of the simplex with first vertex `i` over a given face. -/
noncomputable def initialObj (i : C) (a : ULift.{v} (Fin (n + 2))) : C :=
  if a = ULift.up 0 then i else S.obj ⟨predMap n a⟩

/-- Away from `0` the objects of the extension are those of the face. -/
theorem initialObj_of_ne {a : ULift.{v} (Fin (n + 2))} (ha : a ≠ ULift.up 0) :
    S.obj ⟨predMap n a⟩ = initialObj S i a :=
  (if_neg ha).symm

/-- A chain of paths that starts after `0` ends after `0`. -/
theorem ne_zero_of_chain {a b : ULift.{v} (Fin (n + 2))} {d : SimplexCategoryᵒᵖ}
    (v : (Chains a b).obj d) (ha : a ≠ ULift.up 0) : b ≠ ULift.up 0 := by
  intro h
  have hab : a ≤ b := SimplicialThickening.Path.le ((v : ComposableArrows _ _).obj 0)
  exact ha (ULift.ext _ _ (le_antisymm (h ▸ hab : a ≤ ULift.up 0) (Fin.zero_le a.down)))

open Classical in
/-- The coherent diagram with first object `i` over a given face: the unique simplex out of
`i`, and the values of the face elsewhere. -/
noncomputable def initialDiagram : Diagram (initialObj S i) where
  app a b d v :=
    if ha : a = ULift.up 0 then
      sCast (show i = initialObj S i a from (if_pos ha).symm) rfl (hi (initialObj S i b) d).default
    else
      sCast (initialObj_of_ne S ha) (initialObj_of_ne S (ne_zero_of_chain v ha))
        ((S.map ⟨predMap n a⟩ ⟨predMap n b⟩).app d (Chains.push (predMap n) v))
  app_map a b d d' θ v := by
    by_cases ha : a = ULift.up 0
    · have : Subsingleton ((sHom (initialObj S i a) (initialObj S i b)).obj d') := by
        rw [show initialObj S i a = i from if_pos ha]
        exact (hi _ d').instSubsingleton
      exact Subsingleton.elim _ _
    · rw [dif_neg ha, dif_neg ha, sCast_map]
      congr 1
      exact NatTrans.naturality_apply
        (((SimplicialThickening.functor (predMap n)).comp SSet S).map ⟨a⟩ ⟨b⟩) θ v
  app_id a d := by
    by_cases ha : a = ULift.up 0
    · have : Subsingleton ((sHom (initialObj S i a) (initialObj S i a)).obj d) := by
        nth_rw 1 [show initialObj S i a = i from if_pos ha]
        exact (hi _ d).instSubsingleton
      exact Subsingleton.elim _ _
    · rw [dif_neg ha]
      refine (congrArg (sCast _ _) ?_).trans (sCast_sId (initialObj_of_ne S ha) d)
      exact map_app_id ((SimplicialThickening.functor (predMap n)).comp SSet S) a d
  app_comp a c b d s t := by
    by_cases ha : a = ULift.up 0
    · have : Subsingleton ((sHom (initialObj S i a) (initialObj S i b)).obj d) := by
        rw [show initialObj S i a = i from if_pos ha]
        exact (hi _ d).instSubsingleton
      exact Subsingleton.elim _ _
    · rw [dif_neg ha, dif_neg ha, dif_neg (ne_zero_of_chain s ha),
        sComp_sCast _ (initialObj_of_ne S (ne_zero_of_chain s ha))]
      congr 1
      exact map_app_comp ((SimplicialThickening.functor (predMap n)).comp SSet S) s t

include hi in
/-- Every simplex of the coherent nerve is the face opposite to the first vertex of a simplex
with first vertex `i`. -/
theorem exists_extension_initial :
    ∃ T : EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin (n + 2)))) C,
      T.obj ⟨ULift.up 0⟩ = i ∧
        (SimplicialThickening.functor
          (SimplexCategory.δ (0 : Fin (n + 2))).toOrderHom.uliftMap).comp SSet T = S := by
  refine ⟨(initialDiagram hi S).toFunctor, by simp [Diagram.toFunctor, initialObj], ?_⟩
  let f : ULift.{v} (Fin (n + 1)) →o ULift.{v} (Fin (n + 2)) :=
    (SimplexCategory.δ (0 : Fin (n + 2))).toOrderHom.uliftMap
  have hf : ∀ k, f k ≠ ULift.up 0 := fun k h =>
    Fin.succAbove_ne 0 k.down (congrArg ULift.down h)
  have hp : ∀ k, predMap n (f k) = k := fun k =>
    ULift.ext _ _ (Fin.predAbove_succAbove (0 : Fin (n + 1)) k.down)
  refine eq_of_chainValue_eq fun d ⟨a, b, w⟩ => ?_
  change (⟨initialObj S i (f a), initialObj S i (f b),
    (initialDiagram hi S).app (f a) (f b) d (Chains.push f w)⟩ :
      Σ X Y : C, (sHom X Y).obj d) = _
  simp only [initialDiagram, dif_neg (hf a)]
  refine (mk_sCast _ _ _).trans ?_
  refine congrArg (chainValue S d) (Chains.sigma_mk_eq w _ (hp a) (hp b) fun k => ?_)
  change predMap n '' (f '' (w.obj k).I) = _
  rw [Set.image_image]
  exact (Set.image_congr fun x _ => hp x).trans (Set.image_id _)

end

/-- A chain of paths that starts after the least element is the image of a chain under the map
that omits it. -/
theorem sigma_push_predMap {n : ℕ} {a b : ULift.{v} (Fin (n + 2))} {d : SimplexCategoryᵒᵖ}
    (w : (Chains a b).obj d) (ha : a ≠ ULift.up 0) :
    (⟨_, _, Chains.push (SimplexCategory.δ (0 : Fin (n + 2))).toOrderHom.uliftMap
        (Chains.push (predMap n) w)⟩ : Σ a b, (Chains a b).obj d) = ⟨a, b, w⟩ := by
  have key : ∀ x : ULift.{v} (Fin (n + 2)), x ≠ ULift.up 0 →
      (SimplexCategory.δ (0 : Fin (n + 2))).toOrderHom.uliftMap (predMap n x) = x := fun x hx =>
    ULift.ext _ _ (Fin.succAbove_predAbove (p := (0 : Fin (n + 1)))
      (fun h => hx (ULift.ext _ _ h)))
  refine Chains.sigma_mk_eq w _ (key a ha) (key b (ne_zero_of_chain w ha)) fun k => ?_
  change _ '' (predMap n '' (w.obj k).I) = _
  rw [Set.image_image]
  refine (Set.image_congr fun x hx => key x fun h => ?_).trans (Set.image_id _)
  have hle : a ≤ x := (w.obj k).left_le x hx
  exact ha (ULift.ext _ _ (le_antisymm (h ▸ hle : a ≤ ULift.up 0) (Fin.zero_le a.down)))

/-- Two simplices of the coherent nerve with first vertex `i` and, in positive dimension, the
same face opposite to it are equal. -/
theorem eq_of_face_initial
    (hi : ∀ (y : C) (d : SimplexCategoryᵒᵖ), Subsingleton ((sHom i y).obj d)) :
    ∀ {n : ℕ}
      (S S' : EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin (n + 1)))) C),
      S.obj ⟨ULift.up 0⟩ = i → S'.obj ⟨ULift.up 0⟩ = i →
      (∀ m, (h : n = m + 1) → ∀ e : ⦋m⦌ ⟶ ⦋n⦌, (∀ x, e.toOrderHom x ≠ 0) →
        (SimplicialNerve C).map e.op S = (SimplicialNerve C).map e.op S') → S = S'
  | 0, S, S', hS, hS', _ => eq_of_initial hi hS hS' fun a _ ha =>
      absurd (ULift.ext _ _ (Fin.fin_one_eq_zero a.down)) ha
  | m + 1, S, S', hS, hS', h => eq_of_initial hi hS hS' fun a b ha d w => by
      have h' := congrArg (fun x => chainValue x d ⟨_, _, Chains.push (predMap m) w⟩)
        (h m rfl (SimplexCategory.δ 0) fun x => Fin.succAbove_ne 0 x)
      simp only [chainValue_map] at h'
      rwa [sigma_push_predMap w ha] at h'

variable (i) in
/-- An object with trivial mapping objects out of it gives a strongly initial vertex of the
coherent nerve. -/
theorem isStronglyInitial_of_initial
    (hi : ∀ (y : C) (d : SimplexCategoryᵒᵖ), Unique ((sHom i y).obj d))
    (x : (SimplicialNerve C) _⦋0⦌) (hx : EnrichedFunctor.obj x ⟨ULift.up 0⟩ = i) :
    InfinityCat.IsStronglyInitial x := by
  intro n σ hσ
  let face : ∀ {m : ℕ} (g : ⦋m⦌ ⟶ ⦋n + 1⦌), (∃ c, ∀ y, g.toOrderHom y ≠ c) →
      (∂Δ[n + 1] : SSet.{max u v}) _⦋m⦌ := fun g hg =>
    ⟨stdSimplex.objEquiv.symm g, by
      obtain ⟨c, hc⟩ := hg
      intro h
      obtain ⟨y, hy⟩ := h c
      exact hc y hy⟩
  have nat : ∀ {m m' : ℕ} (g : ⦋m⦌ ⟶ ⦋n + 1⦌) (hg : ∃ c, ∀ y, g.toOrderHom y ≠ c)
      (e : ⦋m'⦌ ⟶ ⦋m⦌) (hge : ∃ c, ∀ y, (e ≫ g).toOrderHom y ≠ c),
      (SimplicialNerve C).map e.op (σ.app _ (face g hg)) = σ.app _ (face (e ≫ g) hge) := by
    intro m m' g hg e hge
    exact (NatTrans.naturality_apply σ e.op (face g hg)).symm
  have hbot : ∀ {m : ℕ} (g : ⦋m⦌ ⟶ ⦋n + 1⦌) (hg : ∃ c, ∀ y, g.toOrderHom y ≠ c),
      g.toOrderHom 0 = 0 → EnrichedFunctor.obj (σ.app _ (face g hg)) ⟨ULift.up 0⟩ = i := by
    intro m g hg hg0
    have hge : ∃ c, ∀ y, (SimplexCategory.const ⦋0⦌ ⦋m⦌ 0 ≫ g).toOrderHom y ≠ c :=
      ⟨Fin.last _, fun y h => Fin.last_pos.ne (hg0.symm.trans h)⟩
    have h := nat g hg (SimplexCategory.const ⦋0⦌ ⦋m⦌ 0) hge
    have e : face _ hge = InfinityCat.boundaryVertex n 0 := by
      apply Subtype.ext
      refine congrArg stdSimplex.objEquiv.symm ?_
      ext y : 3
      exact hg0
    rw [e, hσ] at h
    exact (congrArg (fun z => EnrichedFunctor.obj z ⟨ULift.up 0⟩) h).trans hx
  obtain ⟨T, hT₀, hT⟩ := exists_extension_initial hi
    (σ.app _ (face (SimplexCategory.δ (0 : Fin (n + 2))) ⟨0, fun y => Fin.succAbove_ne 0 y⟩))
  refine ⟨(yonedaEquiv (n := ⦋n + 1⦌) (X := SimplicialNerve C)).symm T,
    boundary.hom_ext fun j => ?_⟩
  rw [← Category.assoc, boundary.ι_ι]
  apply (yonedaEquiv (n := ⦋n⦌)).injective
  refine Eq.trans (b := (SimplicialNerve C).map (SimplexCategory.δ j).op T) rfl ?_
  have hj : ∃ c, ∀ y, (SimplexCategory.δ j).toOrderHom y ≠ c :=
    ⟨j, fun y => Fin.succAbove_ne j y⟩
  have e : yonedaEquiv (boundary.ι j ≫ σ) = σ.app _ (face (SimplexCategory.δ j) hj) := rfl
  rw [e]
  obtain rfl | hj0 := eq_or_ne j 0
  · exact hT
  · have hδ : (SimplexCategory.δ j).toOrderHom 0 = 0 := Fin.succAbove_ne_zero_zero hj0
    refine eq_of_face_initial (fun y d => (hi y d).instSubsingleton) _ _ ?_ (hbot _ hj hδ)
      fun m hm g hg => ?_
    · change T.obj ⟨ULift.up ((SimplexCategory.δ j).toOrderHom 0)⟩ = i
      rw [hδ, hT₀]
    · subst hm
      have hne : ∀ y, (g ≫ SimplexCategory.δ j).toOrderHom y ≠ 0 := fun y h =>
        hg y ((Fin.succAbove_eq_zero_iff hj0).1 h)
      obtain ⟨q, hq⟩ : ∃ q : ⦋m⦌ ⟶ ⦋m + 1⦌,
          q ≫ SimplexCategory.δ 0 = g ≫ SimplexCategory.δ j := by
        refine ⟨g ≫ SimplexCategory.δ j ≫ SimplexCategory.σ 0, ?_⟩
        ext y : 3
        exact Fin.succAbove_predAbove (p := (0 : Fin (m + 2))) (hne y)
      refine Eq.trans ?_ (nat _ hj g ⟨0, hne⟩).symm
      refine Eq.trans ?_ (congrArg (fun z => σ.app _ z) (Subtype.ext (congrArg
        stdSimplex.objEquiv.symm hq) : face (q ≫ SimplexCategory.δ 0)
          ⟨0, fun y => Fin.succAbove_ne 0 _⟩ = face _ ⟨0, hne⟩))
      rw [← nat (SimplexCategory.δ 0) ⟨0, fun y => Fin.succAbove_ne 0 y⟩ q
        ⟨0, fun y => Fin.succAbove_ne 0 _⟩, ← hT]
      let T' : (SimplicialNerve C).obj (op ⦋m + 1 + 1⦌) := T
      change (SimplicialNerve C).map g.op ((SimplicialNerve C).map (SimplexCategory.δ j).op T') =
        (SimplicialNerve C).map q.op ((SimplicialNerve C).map
          (SimplexCategory.δ (0 : Fin (m + 3))).op T')
      exact ((Functor.map_comp_apply (SimplicialNerve C)
        (SimplexCategory.δ j).op g.op T').symm.trans
        (congrArg (fun e => (SimplicialNerve C).map e T') (congrArg Quiver.Hom.op hq.symm))).trans
        (Functor.map_comp_apply (SimplicialNerve C) (SimplexCategory.δ 0).op q.op T')

end CoherentNerve
