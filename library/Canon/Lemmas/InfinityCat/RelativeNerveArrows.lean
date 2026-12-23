import Canon.Lemmas.InfinityCat.CoherentBottomAction
import Canon.Lemmas.InfinityCat.CoherentTransformation
import Canon.Export.Higher.RelativeNerve

/-!
# Strict families of arrows as cylinders in a coherent nerve

Let `S` and `T` be functors from a category `I` to the category underlying a simplicial category
`C` and let `P` be a diagram of simplicial sets with maps from `P i` to the mapping object from
`S i` to `T i` that commute with the morphisms of `I`.  The relative nerve of `P` then gives a
cylinder in the coherent nerve of `C` from `S` to `T`: a chain of paths that crosses from the
start to the end goes to the simplex of `P` at the last elements before the crossing, moved to
the end of the paths and preceded by the morphism of `S`.

## Main definitions

* `CoherentNerve.StrictArrows S T P`: the data.
* `CoherentNerve.StrictArrows.cylinder`: the cylinder.
* `CoherentNerve.nerveToCoherent F`: the map of nerves of a functor to the underlying category.
-/

universe u

open CategoryTheory Simplicial SimplicialCategory MonoidalCategory Opposite
open Export (RelativeNerveSimplex relativeNerve)

noncomputable section

namespace CoherentNerve

variable {C : Type (u + 1)} [Category.{u} C] [SimplicialCategory C]
  {I : Type (u + 1)} [SmallCategory I]

/-- A functor to the category underlying `C`, as a map to its coherent nerve. -/
def nerveToCoherent (F : I ⥤ C) : nerve I ⟶ SimplicialNerve C where
  app d := ↾fun (x : ComposableArrows I d.unop.len) => ofOrderFunctor (down.{u} _ ⋙ x ⋙ F)
  naturality d d' g := by
    ext x
    exact ofOrderFunctor_comp g.unop.toOrderHom.uliftMap (down.{u} _ ⋙ (x : ComposableArrows I _) ⋙ F)

/-- Simplices of maps from `S i` to `T i` given by the simplices of `P i`, naturally in `i`. -/
structure StrictArrows (S T : I ⥤ C) (P : I ⥤ SSet.{u + 1}) where
  /-- The maps given by the simplices at an object. -/
  app : ∀ i, P.obj i ⟶ liftedHom (S.obj i) (T.obj i)
  natural : ∀ {i j : I} (g : i ⟶ j) {d : SimplexCategoryᵒᵖ} (x : (P.obj i).obj d),
    sComp (constSimplex (S.map g) d) ((app j).app d ((P.map g).app d x)).down =
      sComp ((app i).app d x).down (constSimplex (T.map g) d)

namespace StrictArrows

variable {S T : I ⥤ C} {P : I ⥤ SSet.{u + 1}} (A : StrictArrows S T P)

variable (S T) in
/-- The value of the two functors at the two ends. -/
def endObj (s : Fin 2) (i : I) : C :=
  match s with
  | 0 => S.obj i
  | 1 => T.obj i

/-- The value between two ends. -/
def endApp (s t : Fin 2) (h : s ≤ t) {i j : I} (g : i ⟶ j) {d : SimplexCategoryᵒᵖ}
    (x : s = 0 → t = 1 → (P.obj j).obj d) : (sHom (endObj S T s i) (endObj S T t j)).obj d :=
  match s, t, h, x with
  | 0, 0, _, _ => constSimplex (S.map g) d
  | 0, 1, _, x => sComp (constSimplex (S.map g) d) ((A.app j).app d (x rfl rfl)).down
  | 1, 0, h, _ => absurd h (by decide)
  | 1, 1, _, _ => constSimplex (T.map g) d

/-- The values between ends commute with the simplicial operators. -/
theorem endApp_map (s t : Fin 2) (h : s ≤ t) {i j : I} (g : i ⟶ j)
    {d d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d') (x : s = 0 → t = 1 → (P.obj j).obj d)
    (x' : s = 0 → t = 1 → (P.obj j).obj d')
    (hx : ∀ hs ht, x' hs ht = (P.obj j).map θ (x hs ht)) :
    A.endApp s t h g x' = (sHom _ _).map θ (A.endApp s t h g x) := by
  fin_cases s <;> fin_cases t
  · exact (map_constSimplex (S.map g) θ).symm
  · change sComp _ ((A.app j).app d' (x' rfl rfl)).down = _
    rw [hx rfl rfl]
    refine Eq.trans ?_ (sComp_map θ _ _).symm
    exact congrArg₂ sComp (map_constSimplex (S.map g) θ).symm
      (congrArg ULift.down (NatTrans.naturality_apply (A.app j) θ (x rfl rfl)))
  · exact absurd h (by decide)
  · exact (map_constSimplex (T.map g) θ).symm

/-- The value at an identity is an identity. -/
theorem endApp_id (s : Fin 2) (h : s ≤ s) {i : I} (g : i ⟶ i) (hg : g = 𝟙 i)
    {d : SimplexCategoryᵒᵖ} (x : s = 0 → s = 1 → (P.obj i).obj d) :
    A.endApp s s h g x = sId (endObj S T s i) d := by
  subst hg
  fin_cases s
  · exact (congrArg (constSimplex · d) (S.map_id i)).trans (constSimplex_id _ _)
  · exact (congrArg (constSimplex · d) (T.map_id i)).trans (constSimplex_id _ _)

/-- The values between ends commute with composition. -/
theorem endApp_comp (r s t : Fin 2) (hrs : r ≤ s) (hst : s ≤ t) (hrt : r ≤ t) {i j l : I}
    (f : i ⟶ j) (g : j ⟶ l) (fg : i ⟶ l) (hfg : fg = f ≫ g) {d : SimplexCategoryᵒᵖ}
    (x : r = 0 → s = 1 → (P.obj j).obj d) (y : s = 0 → t = 1 → (P.obj l).obj d)
    (z : r = 0 → t = 1 → (P.obj l).obj d)
    (hx : ∀ hr hs ht, z hr ht = (P.map g).app d (x hr hs))
    (hy : ∀ hr hs ht, z hr ht = y hs ht) :
    A.endApp r t hrt fg z = sComp (A.endApp r s hrs f x) (A.endApp s t hst g y) := by
  subst hfg
  fin_cases r <;> fin_cases s <;> fin_cases t <;>
    first
    | exact absurd hrs (by decide)
    | exact absurd hst (by decide)
    | skip
  · exact (congrArg (constSimplex · d) (S.map_comp f g)).trans (sComp_constSimplex _ _ d).symm
  · change sComp _ ((A.app l).app d (z rfl rfl)).down = _
    rw [hy rfl rfl rfl, S.map_comp]
    exact (congrArg (sComp · _) (sComp_constSimplex _ _ d).symm).trans (sComp_assoc _ _ _)
  · change sComp _ ((A.app l).app d (z rfl rfl)).down = _
    rw [hx rfl rfl rfl, S.map_comp]
    refine (congrArg (sComp · _) (sComp_constSimplex _ _ d).symm).trans ?_
    refine (sComp_assoc _ _ _).trans ?_
    exact (congrArg (sComp _) (A.natural g _)).trans (sComp_assoc _ _ _).symm
  · exact (congrArg (constSimplex · d) (T.map_comp f g)).trans (sComp_constSimplex _ _ d).symm

variable {n : SimplexCategory} (z : RelativeNerveSimplex.{u + 1} P n)

/-- The simplex of the family at an operator, moved to a later object of the chain. -/
def pushedFamily {k : SimplexCategory} (θ : k ⟶ n) (b : Fin (n.len + 1))
    (h : θ.toOrderHom (Fin.last k.len) ≤ b) : (P.obj (z.chain.obj b)).obj (op k) :=
  (P.map (z.chain.map (homOfLE h))).app (op k) (z.family k θ)

/-- The moved simplices depend only on the operator. -/
theorem pushedFamily_congr {k : SimplexCategory} {θ θ' : k ⟶ n} (e : θ = θ')
    (b : Fin (n.len + 1)) (h : θ.toOrderHom (Fin.last k.len) ≤ b)
    (h' : θ'.toOrderHom (Fin.last k.len) ≤ b) : pushedFamily z θ b h = pushedFamily z θ' b h' := by
  subst e
  rfl

/-- Two moves along the chain are one. -/
theorem chain_map_map {a b c : Fin (n.len + 1)} (f : a ⟶ b) (g : b ⟶ c) (h : a ⟶ c)
    {k : SimplexCategoryᵒᵖ} (x : (P.obj (z.chain.obj a)).obj k) :
    (P.map (z.chain.map g)).app k ((P.map (z.chain.map f)).app k x) =
      (P.map (z.chain.map h)).app k x := by
  rw [Subsingleton.elim h (f ≫ g), z.chain.map_comp, P.map_comp]
  rfl

/-- Moving further along the chain. -/
theorem map_pushedFamily {k : SimplexCategory} (θ : k ⟶ n) {b b' : Fin (n.len + 1)}
    (h : θ.toOrderHom (Fin.last k.len) ≤ b) (g : b ⟶ b') :
    (P.map (z.chain.map g)).app (op k) (pushedFamily z θ b h) =
      pushedFamily z θ b' (h.trans (leOfHom g)) :=
  chain_map_map z _ _ _ _

/-- The moved simplices are compatible with operators. -/
theorem pushedFamily_comp {k l : SimplexCategory} (ψ : l ⟶ k) (θ : k ⟶ n) (b : Fin (n.len + 1))
    (h : θ.toOrderHom (Fin.last k.len) ≤ b) :
    pushedFamily z (ψ ≫ θ) b ((θ.toOrderHom.monotone (Fin.le_last _)).trans h) =
      (P.obj (z.chain.obj b)).map ψ.op (pushedFamily z θ b h) :=
  (chain_map_map z _ _ _ _).symm.trans ((congrArg _ (z.compat k l ψ θ)).trans
    (NatTrans.naturality_apply (P.map (z.chain.map (homOfLE h))) ψ.op (z.family k θ)))

variable (τ : Fin (n.len + 1) →o Fin 2)

omit [SimplicialCategory C] in
/-- The ends of a path are ordered. -/
theorem down_le {a b : ULift.{u} (Fin (n.len + 1))} {d : SimplexCategoryᵒᵖ}
    (s : (Chains a b).obj d) : a.down ≤ b.down :=
  (Chains.le_of_chain s : a ≤ b)

/-- The marking of the vertices of the thickening. -/
def liftMark : ULift.{u} (Fin (n.len + 1)) →o Fin 2 :=
  τ.comp ⟨ULift.down, fun _ _ h => h⟩

/-- The last elements before the crossing, as an operator. -/
def crossing {a b : ULift.{u} (Fin (n.len + 1))} (ha : τ a.down = 0) {d : SimplexCategoryᵒᵖ}
    (s : (Chains a b).obj d) : d.unop ⟶ n :=
  SimplexCategory.Hom.mk ((⟨ULift.down, fun _ _ h => h⟩ :
    ULift.{u} (Fin (n.len + 1)) →o Fin (n.len + 1)).comp
      (BottomAction.lastZeros (liftMark τ) ha s))

/-- The last elements before the crossing are before the end of the paths. -/
theorem crossing_le {a b : ULift.{u} (Fin (n.len + 1))} (ha : τ a.down = 0)
    {d : SimplexCategoryᵒᵖ} (s : (Chains a b).obj d) :
    (crossing τ ha s).toOrderHom (Fin.last d.unop.len) ≤ b.down :=
  (s.obj _).le_right _ (BottomAction.isGreatest_lastZero (liftMark τ) ha (s.obj _)).1.1

/-- The simplex of maps of a chain of paths that crosses. -/
def crossValue {a b : ULift.{u} (Fin (n.len + 1))} {d : SimplexCategoryᵒᵖ}
    (s : (Chains a b).obj d) (ha : τ a.down = 0) : (P.obj (z.chain.obj b.down)).obj d :=
  pushedFamily z (crossing τ ha s) b.down (crossing_le τ ha s)

/-- The diagram of a simplex of the relative nerve and a simplex of the interval. -/
def diagram : Diagram fun a : ULift.{u} (Fin (n.len + 1)) =>
    endObj S T (τ a.down) (z.chain.obj a.down) where
  app a b _ s := A.endApp _ _ (τ.monotone (down_le s))
    (z.chain.map (homOfLE (down_le s))) (fun ha _ => crossValue z τ s ha)
  app_map a b d d' θ s := A.endApp_map _ _ _ _ θ _ _ fun ha _ =>
    (pushedFamily_congr z (show crossing τ ha ((Chains a b).map θ s) =
        θ.unop ≫ crossing τ ha s from rfl) _ _ _).trans
      (pushedFamily_comp z θ.unop _ _ _)
  app_id a d := A.endApp_id _ _ _ (z.chain.map_id _) _
  app_comp a c b d s t := by
    refine A.endApp_comp _ _ _ _ _ _ _ _ _ ?_ _ _ _ ?_ ?_
    · exact (congrArg z.chain.map (Subsingleton.elim _ _)).trans (z.chain.map_comp
        (homOfLE (down_le s)) (homOfLE (down_le t)))
    · intro ha hc _
      refine (pushedFamily_congr z ?_ _ _ ((crossing_le τ ha s).trans
        (down_le t))).trans (map_pushedFamily z _ _ _).symm
      exact congrArg (fun f => SimplexCategory.Hom.mk ((⟨ULift.down, fun _ _ h => h⟩ :
        ULift.{u} (Fin (n.len + 1)) →o Fin (n.len + 1)).comp f))
        (BottomAction.lastZeros_comp_right (liftMark τ) ha hc s t)
    · intro ha hc _
      exact pushedFamily_congr z (congrArg (fun f => SimplexCategory.Hom.mk ((⟨ULift.down, fun _ _ h => h⟩ :
        ULift.{u} (Fin (n.len + 1)) →o Fin (n.len + 1)).comp f))
        (BottomAction.lastZeros_comp_left (liftMark τ) ha hc s t)) _ _ _

/-- The cylinder of the relative nerve in the coherent nerve. -/
def cylinder : (Δ[1] : SSet.{u + 1}) ⊗ relativeNerve P ⟶ SimplicialNerve C where
  app d := ↾fun q => (A.diagram (show RelativeNerveSimplex P d.unop from q.2)
    (SSet.stdSimplex.asOrderHom q.1)).toFunctor
  naturality d d' g := by
    ext ⟨t, z⟩
    refine EnrichedFunctor.ext _ (fun _ => rfl) fun a b => (Category.comp_id _).trans ?_
    ext e s
    change A.endApp _ _ _ _ _ = A.endApp _ _ _ _ _
    congr 1
    funext ha _
    exact pushedFamily_congr (show RelativeNerveSimplex P d.unop from z)
      (congrArg (fun f => SimplexCategory.Hom.mk ((⟨ULift.down, fun _ _ h => h⟩ :
          ULift.{u} (Fin (d.unop.len + 1)) →o Fin (d.unop.len + 1)).comp f))
        (BottomAction.lastZeros_push (liftMark (SSet.stdSimplex.asOrderHom t))
          g.unop.toOrderHom.uliftMap ha s).symm) _ _ _

open CartesianMonoidalCategory in
/-- The cylinder starts at the first functor. -/
theorem lift_zero_cylinder :
    lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ A.cylinder =
      relativeNerve.proj P ≫ nerveToCoherent S := by
  ext d z
  exact EnrichedFunctor.ext _ (fun _ => rfl) fun a b => (Category.comp_id _).trans rfl

open CartesianMonoidalCategory in
/-- The cylinder ends at the second functor. -/
theorem lift_one_cylinder :
    lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ A.cylinder =
      relativeNerve.proj P ≫ nerveToCoherent T := by
  ext d z
  exact EnrichedFunctor.ext _ (fun _ => rfl) fun a b => (Category.comp_id _).trans rfl

end StrictArrows

end CoherentNerve

end
