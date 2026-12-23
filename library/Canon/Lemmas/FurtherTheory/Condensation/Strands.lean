import Canon.Lemmas.FurtherTheory.Condensation.PartialBij
import Canon.Lemmas.HigherCat.DiscreteDouble
import Canon.Lemmas.HigherCat.LineNerveKMonoidal
import Canon.Lemmas.HigherCat.Suspension
import Canon.Lemmas.HigherCat.ZeroLineSquareComplete

/-!
# A 2-category in which a condensation is not a retraction

A strand diagram from `m` to `n` is an arrow of the category of monotone partial bijections of
finite ordinals; juxtaposition is strictly associative and unital, `0` is a retract of `1` and
only of itself, and the only isomorphisms are identities.

The 2-category of marked strands has two objects `x` and `y`. Its 1-morphisms are natural numbers,
composed by addition, those from `y` to `x` being positive, and its 2-morphisms are the strand
diagrams. So every composite `y ⟶ x ⟶ y` is positive, hence no identity, while the identity of `y`
is a retract of the composite of `1 : y ⟶ x` and `0 : x ⟶ y`. Its double nerve, with discrete
levels, is a complete 2-fold Segal space.

## Main definitions

* `FurtherTheory.Condensation.chainMonoid`: chains of strand diagrams under juxtaposition.
* `FurtherTheory.Condensation.markedStrands`: the double nerve of the 2-category of marked strands.
* `FurtherTheory.Condensation.loopMap`: the map out of a suspension with both ends at `y`.

## Main results

* `FurtherTheory.Condensation.isCompleteNFoldSegal_markedStrands`.
* `FurtherTheory.Condensation.one_le_size_composite`: no composite `y ⟶ x ⟶ y` is the
  identity.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace

namespace FurtherTheory.Condensation

/-! ### Retractions of the unit -/

/-- A number that the unit `0` retracts onto is `0`; with this the counter-proof on a misglued
walking condensation shows that its marked strand vanishes. -/
theorem PartialBij.size_eq_zero_of_retract {x : PartialBij.{0}} (i : x ⟶ ⟨0⟩)
    (p : (⟨0⟩ : PartialBij.{0}) ⟶ x) (w : i ≫ p = 𝟙 x) : x.size = 0 := by
  by_contra hx
  obtain ⟨j, hj, -⟩ := PartialBij.comp_rel.1
    (w.symm ▸ PartialBij.id_rel.2 ⟨rfl, Nat.pos_of_ne_zero hx⟩ : (i ≫ p).rel 0 0)
  exact Nat.not_lt_zero j (i.lt_right hj)

/-! ### The monoid of chains of strand diagrams -/

variable {k l : ℕ}

/-- Two chains of strand diagrams with the same numbers and the same graphs are equal. -/
theorem chain_ext {F G : ComposableArrows PartialBij.{0} l}
    (ho : ∀ i, (F.obj i).size = (G.obj i).size)
    (hm : ∀ (i j : Fin (l + 1)) (h : i ⟶ j) (a b : ℕ), (F.map h).rel a b ↔ (G.map h).rel a b) :
    F = G :=
  CategoryTheory.Functor.hext (fun i => PartialBij.ext (ho i)) fun i j h =>
    PartialBij.hom_heq (PartialBij.ext (ho i)) (PartialBij.ext (ho j)) (hm i j h)

/-- Chains of strand diagrams form a monoid under juxtaposition. -/
instance chainMonoid : Monoid (ComposableArrows PartialBij.{0} l) where
  mul F G :=
    { obj := fun i => (F.obj i).add (G.obj i)
      map := fun h => PartialBij.addHom (F.map h) (G.map h)
      map_id := fun i => by rw [F.map_id, G.map_id, PartialBij.addHom_id]
      map_comp := fun h h' => by rw [F.map_comp, G.map_comp, PartialBij.addHom_comp] }
  one := (Functor.const _).obj ⟨0⟩
  mul_assoc F G H := CategoryTheory.Functor.hext
    (fun i => PartialBij.ext (Nat.add_assoc _ _ _))
    fun i j h => PartialBij.addHom_assoc (F.map h) (G.map h) (H.map h)
  one_mul F := CategoryTheory.Functor.hext (fun i => PartialBij.ext (Nat.zero_add _))
    fun i j h => PartialBij.addHom_id_zero_left (F.map h)
  mul_one F := CategoryTheory.Functor.hext (fun i => PartialBij.ext (Nat.add_zero _))
    fun i j h => PartialBij.addHom_id_zero_right (F.map h)

/-- The numbers of a product of chains add. -/
theorem size_mul (F G : ComposableArrows PartialBij.{0} l) (i : Fin (l + 1)) :
    ((F * G).obj i).size = (F.obj i).size + (G.obj i).size := rfl

/-! ### The double nerve -/

/-- The objects of the 2-category of marked strands, `true` being `y` and `false` being `x`,
along the vertices of a chain of 1-morphisms, which are chains of strand diagrams; those from `y`
to `x` are positive at every stage. -/
def IsMarked (v : Fin (k + 1) → Bool) (c : MonoidChain (ComposableArrows PartialBij.{0} l) k) :
    Prop :=
  ∀ p q, p ≤ q → v p = true → v q = false → ∀ i, 1 ≤ ((c.1 p q).obj i).size

/-- Restriction of a chain of strand diagrams along a map of its index. -/
def reindexChain {b b' : SimplexCategory} (ψ : b' ⟶ b) (F : ComposableArrows PartialBij.{0} b.len) :
    ComposableArrows PartialBij.{0} b'.len :=
  (nerve PartialBij.{0}).map ψ.op F

/-- A simplex of the double nerve: `l` composable 2-morphisms between chains of `k`
1-morphisms. -/
abbrev MarkedCell (k l : ℕ) : Type :=
  {d : (Fin (k + 1) → Bool) × MonoidChain (ComposableArrows PartialBij.{0} l) k // IsMarked d.1 d.2}

/-- Restriction of cells along maps of the two indices. -/
def MarkedCell.reindex {a b a' b' : SimplexCategory} (θ : a' ⟶ a) (ψ : b' ⟶ b)
    (c : MarkedCell a.len b.len) : MarkedCell a'.len b'.len :=
  ⟨(fun p => c.1.1 (θ.toOrderHom p),
    ⟨fun p q => reindexChain ψ (c.1.2.1 (θ.toOrderHom p) (θ.toOrderHom q)),
      fun _ _ h => congrArg (reindexChain ψ) (c.1.2.2.1 _ _ (θ.toOrderHom.monotone h)),
      fun _ _ _ h h' => congrArg (reindexChain ψ)
        (c.1.2.2.2 _ _ _ (θ.toOrderHom.monotone h) (θ.toOrderHom.monotone h'))⟩),
    fun _ _ h hp hq i => c.2 _ _ (θ.toOrderHom.monotone h) hp hq (ψ.toOrderHom i)⟩

/-- The bisimplicial set of the 2-category of marked strands. -/
def markedStrandsSet : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ Type where
  obj K := MarkedCell (K.unop 0).len (K.unop 1).len
  map f := ↾MarkedCell.reindex (f.unop 0) (f.unop 1)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The double nerve of the 2-category of marked strands, with discrete levels. -/
def markedStrands : NUpleSimplicialSpace.{0} 2 :=
  markedStrandsSet ⋙ HigherCat.discrete

/-- The first direction at the level `l` of the second. -/
def markedColumn (l : ℕ) : SSet.{0} where
  obj a := MarkedCell a.unop.len l
  map θ := ↾MarkedCell.reindex θ.unop (𝟙 ⦋l⦌)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The second direction at the level `k` of the first. -/
def markedRow (k : ℕ) : SSet.{0} where
  obj b := MarkedCell k b.unop.len
  map ψ := ↾MarkedCell.reindex (𝟙 ⦋k⦌) ψ.unop
  map_id _ := rfl
  map_comp _ _ := rfl

/-- A cell is determined by its objects and its steps. -/
theorem markedCell_ext {c c' : MarkedCell k l} (hv : c.1.1 = c'.1.1)
    (hs : ∀ m : Fin k, c.1.2.1 m.castSucc m.succ = c'.1.2.1 m.castSucc m.succ) : c = c' :=
  Subtype.ext (Prod.ext hv (MonoidChain.ext_of_steps hs))

/-- The step `m` of the cells of a row. -/
def rowStep (k : ℕ) (m : Fin k) : markedRow k ⟶ nerve PartialBij.{0} where
  app _ := ↾fun c => c.1.2.1 m.castSucc m.succ
  naturality _ _ _ := rfl

/-- The first direction is strict Segal: chains of composable cells compose. -/
instance markedColumn.isStrictSegal (l : ℕ) : (markedColumn l).IsStrictSegal where
  segal n := by
    constructor
    · intro c c' h
      refine markedCell_ext (c := (show MarkedCell n l from c))
        (c' := (show MarkedCell n l from c')) (funext fun p => ?_) fun m => ?_
      · exact congrArg (fun t => (show MarkedCell 0 l from t.vertex p).1.1 0) h
      · exact congrArg (fun t => (show MarkedCell 1 l from t.arrow m).1.2.1 0 1) h
    · intro P
      let v : Fin (n + 1) → Bool := fun p => (show MarkedCell 0 l from P.vertex p).1.1 0
      let e : Fin n → MarkedCell 1 l := fun m => P.arrow m
      let c : MonoidChain (ComposableArrows PartialBij.{0} l) n :=
        MonoidChain.ofList (List.ofFn fun m => (e m).1.2.1 0 1) n
      have h₀ : ∀ m, (e m).1.1 0 = v m.castSucc := fun m =>
        congrArg (fun w => (show MarkedCell 0 l from w).1.1 0) (P.arrow_src m)
      have h₁ : ∀ m, (e m).1.1 1 = v m.succ := fun m =>
        congrArg (fun w => (show MarkedCell 0 l from w).1.1 0) (P.arrow_tgt m)
      have hc : IsMarked v c := by
        intro p q hpq hp hq i
        induction q using Fin.induction with
        | zero =>
          rw [Fin.le_zero_iff.1 hpq, hq] at hp
          exact Bool.noConfusion hp
        | succ q ih =>
          rcases eq_or_lt_of_le hpq with rfl | hlt
          · rw [hq] at hp
            exact Bool.noConfusion hp
          · have hpq' : p ≤ q.castSucc := Fin.le_castSucc_iff.2 hlt
            rw [← c.2.2 p q.castSucc q.succ hpq' (Fin.castSucc_le_succ q), size_mul]
            cases hv : v q.castSucc with
            | false => exact le_add_right (ih hpq' hv)
            | true =>
              refine le_add_left ?_
              rw [show c.1 q.castSucc q.succ = (e q).1.2.1 0 1 from
                MonoidChain.ofList_ofFn_apply_succ _ q]
              exact (e q).2 0 1 (by decide) ((h₀ q).trans hv) ((h₁ q).trans hq) i
      refine ⟨(⟨(v, c), hc⟩ : MarkedCell n l), SSet.Path.ext (funext fun p => ?_)
        (funext fun m => ?_)⟩
      · exact markedCell_ext (funext fun a => by rw [Fin.fin_one_eq_zero a]; rfl) fun m => m.elim0
      · refine markedCell_ext (c' := e m) (funext fun a => ?_) fun a => ?_
        · fin_cases a
          · exact (h₀ m).symm
          · exact (h₁ m).symm
        · obtain rfl : a = 0 := Fin.fin_one_eq_zero a
          exact MonoidChain.ofList_ofFn_apply_succ (fun m => (e m).1.2.1 0 1) m

/-- The second direction is strict Segal: chains of 2-morphisms compose stepwise. -/
instance markedRow.isStrictSegal (k : ℕ) : (markedRow k).IsStrictSegal where
  segal n := by
    constructor
    · intro c c' h
      refine markedCell_ext (c := (show MarkedCell k n from c))
        (c' := (show MarkedCell k n from c')) (funext fun p => ?_) fun m => ?_
      · exact congrArg (fun t => (show MarkedCell k 0 from t.vertex 0).1.1 p) h
      · refine (SSet.StrictSegal.isStrictSegal (Nerve.strictSegal PartialBij.{0})).segal n |>.1 ?_
        exact SSet.Path.ext
          (funext fun i => congrArg (fun t => (rowStep k m).app _ (t.vertex i)) h)
          (funext fun i => congrArg (fun t => (rowStep k m).app _ (t.arrow i)) h)
    · intro P
      let v : Fin (k + 1) → Bool := (show MarkedCell k 0 from P.vertex 0).1.1
      have hv : ∀ i, (show MarkedCell k 0 from P.vertex i).1.1 = v := by
        intro i
        induction i using Fin.induction with
        | zero => rfl
        | succ i ih =>
          have h₀ := congrArg (fun w => (show MarkedCell k 0 from w).1.1) (P.arrow_src i)
          have h₁ := congrArg (fun w => (show MarkedCell k 0 from w).1.1) (P.arrow_tgt i)
          exact (h₁.symm.trans h₀).trans ih
      have hex : ∀ m : Fin k, ∃ F : ComposableArrows PartialBij.{0} n,
          (nerve PartialBij.{0}).spine n F = P.map (rowStep k m) := fun m =>
        (SSet.StrictSegal.isStrictSegal (Nerve.strictSegal PartialBij.{0})).segal n |>.2
          (P.map (rowStep k m))
      choose s hs using hex
      let c : MonoidChain (ComposableArrows PartialBij.{0} n) k := MonoidChain.ofList (List.ofFn
          s) k
      have hvert : ∀ i : Fin (n + 1), ∀ p q,
          reindexChain (b := ⦋n⦌) (SimplexCategory.const ⦋0⦌ ⦋n⦌ i) (c.1 p q) =
            (show MarkedCell k 0 from P.vertex i).1.2.1 p q := by
        intro i p q
        refine congrArg (fun t : MonoidChain (ComposableArrows PartialBij.{0} 0) k => t.1 p q)
          (MonoidChain.ext_of_steps (m := ⟨fun p q =>
              reindexChain (b := ⦋n⦌) (SimplexCategory.const ⦋0⦌ ⦋n⦌ i) (c.1 p q),
            fun p q h => congrArg (reindexChain (b := ⦋n⦌) (SimplexCategory.const ⦋0⦌ ⦋n⦌ i))
              (c.2.1 p q h),
            fun p q r h h' => congrArg (reindexChain (b := ⦋n⦌) (SimplexCategory.const ⦋0⦌ ⦋n⦌ i))
              (c.2.2 p q r h h')⟩) fun m => ?_)
        change reindexChain (b := ⦋n⦌) _ (c.1 m.castSucc m.succ) = _
        rw [show c.1 m.castSucc m.succ = s m from MonoidChain.ofList_ofFn_apply_succ s m]
        exact congrArg (fun t => t.vertex i) (hs m)
      have hc : IsMarked v c := fun p q hpq hp hq i => by
        have e := congrArg (fun t : ComposableArrows PartialBij.{0} 0 => (t.obj 0).size) (hvert i
            p q)
        change ((c.1 p q).obj i).size = _ at e
        rw [e]
        exact (show MarkedCell k 0 from P.vertex i).2 p q hpq ((congrFun (hv i) p).trans hp)
          ((congrFun (hv i) q).trans hq) 0
      refine ⟨(⟨(v, c), hc⟩ : MarkedCell k n), SSet.Path.ext (funext fun i => ?_)
        (funext fun i => ?_)⟩
      · exact Subtype.ext (Prod.ext (hv i).symm
          (Subtype.ext (funext fun p => funext fun q => hvert i p q)))
      · refine markedCell_ext (c' := (show MarkedCell k 1 from P.arrow i)) ?_ fun m => ?_
        · have h₀ := congrArg (fun w => (show MarkedCell k 0 from w).1.1) (P.arrow_src i)
          exact (h₀.trans (hv _)).symm
        · change reindexChain (b := ⦋n⦌) _ (c.1 m.castSucc m.succ) = _
          rw [show c.1 m.castSucc m.succ = s m from MonoidChain.ofList_ofFn_apply_succ s m]
          exact congrArg (fun t => t.arrow i) (hs m)

/-- An invertible 1-morphism is an identity: its weight is `0`, and one from `y` to `x` is
positive. -/
theorem isCompleteSegalSpace_markedColumn :
    IsCompleteSegalSpace (markedColumn 0 ⋙ HigherCat.discrete) := by
  refine isCompleteSegalSpace_comp_discrete_of_forall_δ_δ _ fun t _ ⟨w, hw⟩ _ _ =>
    ⟨(markedColumn 0).δ 1 ((markedColumn 0).δ 2 t), ?_⟩
  let T : MarkedCell 2 0 := t
  let W : MarkedCell 0 0 := w
  have e02 : T.1.1 0 = T.1.1 2 :=
    (congrArg (fun z => (show MarkedCell 1 0 from z).1.1 0) hw).symm.trans
      (congrArg (fun z => (show MarkedCell 1 0 from z).1.1 1) hw)
  have wt : ((T.1.2.1 0 1).obj 0).size + ((T.1.2.1 1 2).obj 0).size = 0 := by
    rw [← size_mul, T.1.2.2.2 0 1 2 (by decide) (by decide)]
    refine (congrArg (fun z => ((show MarkedCell 1 0 from z).1.2.1 0 1).obj 0 |>.size) hw).symm
      |>.trans ?_
    change ((W.1.2.1 0 0).obj 0).size = 0
    rw [W.1.2.2.1 0 0 le_rfl]
    rfl
  have e01 : T.1.1 0 = T.1.1 1 := by
    cases h₀ : T.1.1 0 <;> cases h₁ : T.1.1 1
    · rfl
    · have := T.2 1 2 (by decide) h₁ (e02.symm.trans h₀) 0
      omega
    · have := T.2 0 1 (by decide) h₀ h₁ 0
      omega
    · rfl
  refine markedCell_ext (k := 1) (funext fun a => ?_) fun a => ?_
  · fin_cases a
    · rfl
    · exact e01
  · obtain rfl : a = 0 := Fin.fin_one_eq_zero a
    change reindexChain (b := ⦋0⦌) _ (T.1.2.1 0 0) = reindexChain (b := ⦋0⦌) _ (T.1.2.1 0 1)
    refine congrArg _ ?_
    rw [T.1.2.2.1 0 0 le_rfl]
    refine ComposableArrows.ext₀ (congrArg PartialBij.mk ?_)
    change 0 = ((T.1.2.1 0 1).obj 0).size
    omega

/-- An invertible 2-morphism is an identity, stepwise. -/
theorem isCompleteSegalSpace_markedRow (k : ℕ) :
    IsCompleteSegalSpace (markedRow k ⋙ HigherCat.discrete) := by
  refine isCompleteSegalSpace_comp_discrete_of_forall_δ_δ _ fun t t' ⟨w, hw⟩ ⟨w', hw'⟩ h =>
    ⟨(markedRow k).δ 1 ((markedRow k).δ 2 t), ?_⟩
  let T : MarkedCell k 2 := t
  let T' : MarkedCell k 2 := t'
  refine markedCell_ext (l := 1) rfl fun m => ?_
  let F : ComposableArrows PartialBij.{0} 2 := T.1.2.1 m.castSucc m.succ
  let F' : ComposableArrows PartialBij.{0} 2 := T'.1.2.1 m.castSucc m.succ
  let E : ComposableArrows PartialBij.{0} 0 := (show MarkedCell k 0 from w).1.2.1 m.castSucc m.succ
  let E' : ComposableArrows PartialBij.{0} 0 := (show MarkedCell k 0 from w').1.2.1 m.castSucc
      m.succ
  have g : (nerve PartialBij.{0}).σ 0 E = (nerve PartialBij.{0}).δ 1 F :=
    congrArg (fun z => (show MarkedCell k 1 from z).1.2.1 m.castSucc m.succ) hw
  have g' : (nerve PartialBij.{0}).σ 0 E' = (nerve PartialBij.{0}).δ 1 F' :=
    congrArg (fun z => (show MarkedCell k 1 from z).1.2.1 m.castSucc m.succ) hw'
  have e : (nerve PartialBij.{0}).δ 2 F = (nerve PartialBij.{0}).δ 0 F' :=
    congrArg (fun z => (show MarkedCell k 1 from z).1.2.1 m.castSucc m.succ) h
  obtain ⟨a, b, c, f, f', hF⟩ := ComposableArrows.mk₂_surjective F
  obtain ⟨a', b', c', g₁, g₂, hF'⟩ := ComposableArrows.mk₂_surjective F'
  rw [hF] at g e
  rw [hF'] at g' e
  have hab : a = b' := congrArg (fun G : ComposableArrows PartialBij.{0} 1 => G.obj 0) e
  have hbc : b = c' := congrArg (fun G : ComposableArrows PartialBij.{0} 1 => G.obj 1) e
  subst hab hbc
  have hac : a = c :=
    (congrArg (fun G : ComposableArrows PartialBij.{0} 1 => G.obj 0) g).symm.trans
      (congrArg (fun G : ComposableArrows PartialBij.{0} 1 => G.obj 1) g)
  have hba : a' = b :=
    (congrArg (fun G : ComposableArrows PartialBij.{0} 1 => G.obj 0) g').symm.trans
      (congrArg (fun G : ComposableArrows PartialBij.{0} 1 => G.obj 1) g')
  subst hac hba
  have hE : E.obj 0 = a := congrArg (fun G : ComposableArrows PartialBij.{0} 1 => G.obj 0) g
  have hE' : E'.obj 0 = a' := congrArg (fun G : ComposableArrows PartialBij.{0} 1 => G.obj 0) g'
  have rel : ∀ {G G' : ComposableArrows PartialBij.{0} 1}, G = G' → ∀ i j,
      (G.map' 0 1).rel i j ↔ (G'.map' 0 1).rel i j := by
    rintro G _ rfl i j
    exact Iff.rfl
  have idRel : ∀ (G : ComposableArrows PartialBij.{0} 0) (x : PartialBij.{0}), G.obj 0 = x →
      ∀ i j, (((nerve PartialBij.{0}).σ 0 G : ComposableArrows PartialBij.{0} 1).map' 0 1).rel i j ↔
        (𝟙 x : x ⟶ x).rel i j := by
    rintro G x rfl i j
    exact Iff.of_eq (congrArg (fun h : G.obj 0 ⟶ G.obj 0 => h.rel i j) (G.map_id 0))
  have id₁ : f ≫ f' = 𝟙 a :=
    PartialBij.hom_ext fun i j => (rel g i j).symm.trans (idRel E a hE i j)
  have id₂ : g₁ ≫ g₂ = 𝟙 a' :=
    PartialBij.hom_ext fun i j => (rel g' i j).symm.trans (idRel E' a' hE' i j)
  have hfg : f = g₂ := PartialBij.hom_ext fun i j => rel e i j
  subst hfg
  have : IsIso f := ⟨f', id₁, by
    have hg : g₁ = f' := by
      rw [← Category.comp_id g₁, ← id₁, ← Category.assoc, id₂, Category.id_comp]
    exact hg ▸ id₂⟩
  obtain ⟨h₀, hf⟩ := PartialBij.eq_eqToHom_of_isIso f
  subst h₀
  rw [eqToHom_refl] at hf
  subst hf
  change (nerve PartialBij.{0}).σ 0 ((nerve PartialBij.{0}).δ 1 ((nerve PartialBij.{0}).δ 2 F)) =
    (nerve PartialBij.{0}).δ 2 F
  rw [hF]
  refine chain_ext (fun i => ?_) fun i j h' p q => ?_
  · fin_cases i <;> rfl
  · fin_cases i <;> fin_cases j
    all_goals first
      | exact Iff.rfl
      | exact absurd h'.le (by decide)

/-- The 2-category of marked strands is a complete 2-fold Segal space. -/
theorem isCompleteNFoldSegal_markedStrands : IsCompleteNFoldSegal markedStrands := by
  refine ⟨(isNFoldSegal_comp_discrete_iff _).2 ⟨fun i K => ?_, fun i K L => ?_⟩,
    fun _ => discrete_kanComplex _, fun i => (satisfiesCSS_comp_discrete_iff _ i).2 fun K => ?_⟩
  · fin_cases i
    · exact markedColumn.isStrictSegal (K 1).len
    · exact markedRow.isStrictSegal (K 0).len
  · fin_cases i
    · refine ⟨fun c c' h => markedCell_ext (k := 0) ?_ fun m => m.elim0, fun d => ?_⟩
      · have h' := congrArg (fun z => (show MarkedCell 0 _ from z).1.1) h
        exact h'
      · let D : MarkedCell 0 _ := d
        refine ⟨(⟨(D.1.1, MonoidChain.ofList [] 0), fun p q _ hp hq => ?_⟩ : MarkedCell 0 _),
          markedCell_ext (k := 0) rfl fun m => m.elim0⟩
        rw [Fin.fin_one_eq_zero p] at hp
        rw [Fin.fin_one_eq_zero q, hp] at hq
        exact Bool.noConfusion hq
    · exact (Function.bijective_id : Function.Bijective (id : MarkedCell (K 0).len 0 → _))
  · fin_cases i
    · exact isCompleteSegalSpace_markedColumn
    · exact isCompleteSegalSpace_markedRow (zeroAfter (1 : Fin 2) K 0).len

/-! ### Objects and maps -/

/-- The object given by a mark. -/
def markedObj (v : Bool) : markedStrands.Obj :=
  (⟨(fun _ => v, MonoidChain.ofList [] 0), fun _ _ _ hp hq => by
    rw [hp] at hq
    exact Bool.noConfusion hq⟩ : MarkedCell 0 0)

/-- No two 1-morphisms `y ⟶ x ⟶ y` of marked strands compose to the identity. -/
theorem one_le_size_composite (t : MarkedCell 2 0) (h₀ : t.1.1 0 = true)
    (h₁ : t.1.1 1 = false) : 1 ≤ ((t.1.2.1 0 2).obj 0).size := by
  rw [← t.1.2.2.2 0 1 2 (by decide) (by decide), size_mul]
  exact le_add_right (t.2 0 1 (by decide) h₀ h₁ 0)

/-- The value of a simplex of a suspension in the chains of loops at `y`. -/
def loopEntry {n : ℕ} {K : SimplexCategory} (c : K ⟶ ⦋1⦌)
    (z : Option (ComposableArrows PartialBij.{0} n)) (p q : Fin (K.len + 1)) :
    ComposableArrows PartialBij.{0} n :=
  if c.toOrderHom p = 0 ∧ c.toOrderHom q = 1 then z.getD 1 else 1

/-- The values form a chain. -/
def loopChain {n : ℕ} {K : SimplexCategory} (c : K ⟶ ⦋1⦌)
    (z : Option (ComposableArrows PartialBij.{0} n)) : MonoidChain (ComposableArrows
        PartialBij.{0} n) K.len :=
  ⟨loopEntry c z, fun p q h => by
    refine if_neg ?_
    rintro ⟨hp, hq⟩
    have := c.toOrderHom.monotone h
    rw [hp, hq] at this
    exact absurd this (by decide),
  fun p q r h h' => by
    have := c.toOrderHom.monotone h
    have := c.toOrderHom.monotone h'
    unfold loopEntry
    generalize c.toOrderHom p = a, c.toOrderHom q = b, c.toOrderHom r = d at *
    fin_cases a <;> fin_cases b <;> fin_cases d <;> simp_all⟩

/-- The map out of a suspension given by a map into the category of strand diagrams, with both
ends at `y`. -/
def loopMap {P : NUpleSimplicialSpace.{0} 1} (ξ : P ⟶ discreteSpace.obj (nerve PartialBij.{0})) :
    suspension.obj P ⟶ markedStrands where
  app K :=
    { app := fun L => ↾fun s : SuspensionSimplex P K.unop L =>
        (⟨(fun _ => true, loopChain s.1.1.down
          (s.1.2.map fun z => (ξ.app (op (restIndex K.unop))).app L z)),
          fun _ _ _ _ hq => Bool.noConfusion hq⟩ : MarkedCell (K.unop 0).len (K.unop 1).len)
      naturality := fun L L' θ => by
        refine ConcreteCategory.hom_ext _ _ fun s => ?_
        obtain ⟨⟨⟨c⟩, z⟩, hz⟩ := s
        cases z with
        | none => rfl
        | some z =>
          refine markedCell_ext rfl fun m => ?_
          exact congrArg (fun w => loopEntry c (some w) m.castSucc m.succ)
            (NatTrans.naturality_apply (ξ.app (op (restIndex K.unop))) θ z) }
  naturality K K' f := by
    ext L s
    obtain ⟨⟨⟨c⟩, z⟩, hz⟩ := s
    refine markedCell_ext rfl fun m => ?_
    change loopEntry (f.unop 0 ≫ c) ((if IsConstantMap (f.unop 0 ≫ c) then none
        else z.map ((P.map (restHom f.unop).op).app L)).map _) m.castSucc m.succ =
      reindexChain (f.unop 1) (loopEntry c (z.map _)
        ((f.unop 0).toOrderHom m.castSucc) ((f.unop 0).toOrderHom m.succ))
    by_cases hc : IsConstantMap (f.unop 0 ≫ c)
    · rw [if_pos hc]
      have hne : ¬ (c.toOrderHom ((f.unop 0).toOrderHom m.castSucc) = 0 ∧
          c.toOrderHom ((f.unop 0).toOrderHom m.succ) = 1) := by
        rintro ⟨h₀, h₁⟩
        have a := (f.unop 0 ≫ c).toOrderHom.monotone (Fin.zero_le m.castSucc)
        have b := (f.unop 0 ≫ c).toOrderHom.monotone (Fin.le_last m.succ)
        rw [← hc] at b
        exact absurd (h₁ ▸ h₀ ▸ b.trans a) (by decide)
      unfold loopEntry
      rw [if_neg hne]
      exact if_neg hne
    · rw [if_neg hc]
      cases z with
      | none => exact absurd (hz.1 rfl) fun h => hc (h.comp _)
      | some z =>
        unfold loopEntry
        change ite ((c.toOrderHom ((f.unop 0).toOrderHom m.castSucc) = 0 ∧
          c.toOrderHom ((f.unop 0).toOrderHom m.succ) = 1)) _ _ = _
        split_ifs with h
        · exact congrArg (fun t => t.app L z) (ξ.naturality (restHom f.unop).op)
        · rfl

/-- The composable arrows `1 : y ⟶ x` and `0 : x ⟶ y`, of composite `1`. -/
def properTriangle : (markedStrands.obj (op ((consFunctor 1).obj (⦋2⦌, zeroIndex 1)))) _⦋0⦌ :=
  (⟨(fun p => decide (p ≠ 1), MonoidChain.ofList [ComposableArrows.mk₀ (PartialBij.mk 1), 1] 2),
    fun p q h hp hq i => by
      obtain rfl : i = 0 := Fin.fin_one_eq_zero i
      fin_cases p <;> fin_cases q <;> simp_all [MonoidChain.ofList_apply]⟩ : MarkedCell 2 0)

end FurtherTheory.Condensation
