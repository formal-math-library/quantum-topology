import Canon.InfinityCat.AlgebraObjects
import Canon.Lemmas.InfinityCat.CoCartesian
import Canon.Lemmas.InfinityCat.FullSubcomplex
import Canon.Lemmas.InfinityCat.KanExtension.Dual
import Canon.Lemmas.InfinityCat.KanExtension.JoinChains
import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations

/-!
# Families of relative right Kan extensions

Let `q : X ⟶ S` be an inner fibration, `Y` a class of objects of the opposite of a category `Q`
and `v` a map of the nerve of `Q` to `S`.  Suppose given a class of maps on the nerve of `Q` over
`v` that have limit cones over `q` at the objects outside `Y`, and that every admitted map on the
chains in `Y` extends to one of the class.  Then families of admitted maps on the chains in `Y`,
indexed by any simplicial set, extend to families of maps of the class: restriction from the
class to the chains in `Y` is a trivial fibration (Lurie, *Higher topos theory*,
Proposition 4.3.2.15).

## Main definitions and results

* `InfinityCat.KanExtension.chainsIn`: the chains in `Y`.
* `InfinityCat.KanExtension.outsideCone`: the objects of `Y` under an outside object, as a cone.
* `InfinityCat.KanExtension.exists_boundary_family_extension`,
  `InfinityCat.KanExtension.exists_family_extension_of_mono`,
  `InfinityCat.KanExtension.exists_family_extension`
-/

universe w v u

open CategoryTheory Simplicial SSet Opposite MonoidalCategory CartesianMonoidalCategory
open InfinityCat.Stair

noncomputable section

namespace InfinityCat.KanExtension

variable {Q : Type (max u v)} [Category.{v} Q] (Y : Qᵒᵖ → Prop)

/-- The chains in `Y`. -/
def chainsIn : (nerve Q).Subcomplex where
  obj _ := {x | ∀ i, Y (op ((x : ComposableArrows Q _).obj i))}
  map _ _ hx _ := hx _

/-- The cone of the objects of `Y` over `b` in the opposite category. -/
def outsideCone (b : Qᵒᵖ) : Join (Below Y b) (Fin 1) ⥤ Qᵒᵖ :=
  coneFunctor (k := 0) Y (ComposableArrows.mk₀ (b, (0 : Fin 1))) ⋙ CategoryTheory.Prod.fst _ _

/-- The cone over a chain of one object stays at the time `0`. -/
theorem coneFunctor_eq_outsideCone {k : ℕ} (b : Qᵒᵖ) :
    coneFunctor Y (ComposableArrows.mk₀ (b, (0 : Fin (k + 1)))) =
      outsideCone Y b ⋙ Functor.prod' (𝟭 _) ((Functor.const _).obj 0) := by
  refine CategoryTheory.Functor.hext (fun x ↦ ?_) fun x y f ↦ ?_
  · rcases x with a | a <;> rfl
  · cases f with
    | left a b g => exact heq_of_eq (Prod.ext rfl (Subsingleton.elim _ _))
    | right a b g =>
      obtain rfl : a = 0 := Subsingleton.elim (α := Fin 1) _ _
      obtain rfl : b = 0 := Subsingleton.elim (α := Fin 1) _ _
      exact heq_of_eq (Prod.ext rfl (Subsingleton.elim _ _))
    | edge a b =>
      obtain rfl : b = 0 := Subsingleton.elim (α := Fin 1) _ _
      exact heq_of_eq (Prod.ext rfl (Subsingleton.elim _ _))

variable {Y} {k : ℕ}

/-- The chains of `Q × [k]` that lie in `Y` or miss a time. -/
def boundaryPart (Y : Qᵒᵖ → Prop) (k : ℕ) : (nerve (Q × Fin (k + 1))).Subcomplex where
  obj _ := {x | (∀ i, Y (op ((x : ComposableArrows (Q × Fin (k + 1)) _).obj i).1)) ∨
    ∃ l, ∀ i, ((x : ComposableArrows (Q × Fin (k + 1)) _).obj i).2 ≠ l}
  map _ _ hx := hx.imp (fun h _ ↦ h _) fun ⟨l, h⟩ ↦ ⟨l, fun _ ↦ h _⟩

/-- Read backwards, the chains in `Y` or missing a time are again those. -/
theorem mem_reverse_boundaryPart_iff {d : ℕ} (x : ComposableArrows (Qᵒᵖ × Fin (k + 1)) d) :
    (x : (nerve (Qᵒᵖ × Fin (k + 1))) _⦋d⦌) ∈
        (reverseSubcomplex (reverseTime Q k) (boundaryPart Y k)).obj (op ⦋d⦌) ↔
      (∀ i, Y (x.obj i).1) ∨ ∃ l, ∀ i, (x.obj i).2 ≠ l := by
  change ((∀ i : Fin (d + 1), Y (op (x.obj i.rev).1.unop)) ∨
    ∃ l, ∀ i : Fin (d + 1), (x.obj i.rev).2.rev ≠ l) ↔ _
  refine or_congr ⟨fun h i ↦ by simpa using h i.rev, fun h i ↦ h _⟩
    ⟨fun ⟨l, h⟩ ↦ ⟨l.rev, fun i e ↦ h i.rev (by simp [e])⟩,
      fun ⟨l, h⟩ ↦ ⟨l.rev, fun i e ↦ h i.rev (Fin.rev_injective e)⟩⟩

/-- The boundary part, read backwards, is closed under stairs. -/
theorem isStairClosed_boundaryPart :
    IsStairClosed Y (reverseSubcomplex (reverseTime Q k) (boundaryPart Y k)) where
  mem_of_forall x h := (mem_reverse_boundaryPart_iff x).2 (Or.inl h)
  mem_of_missing x l h := (mem_reverse_boundaryPart_iff x).2 (Or.inr ⟨l, h⟩)
  mem_of_face {n} y a b hb hflat h := by
    refine (mem_reverse_boundaryPart_iff y).2 ?_
    rcases (mem_reverse_boundaryPart_iff _).1 h with hY | ⟨l, hl⟩
    · left
      intro i
      rcases Fin.eq_self_or_eq_succAbove a.succ.castSucc i with rfl | ⟨j, rfl⟩
      · have e : (y.obj a.castSucc.castSucc).1 = (y.obj a.castSucc.succ).1 :=
          (congrArg (fun g : Arrow Qᵒᵖ ↦ g.right) hflat).symm
        rw [show a.succ.castSucc = a.castSucc.succ from Fin.castSucc_succ a, ← e]
        have := hY a.castSucc
        rwa [show ((nerve (Qᵒᵖ × Fin (k + 1))).δ a.succ.castSucc y :
          ComposableArrows _ (n + 1)).obj a.castSucc = y.obj (a.succ.castSucc.succAbove a.castSucc)
          from rfl, Fin.succAbove_of_castSucc_lt _ _ (by simp)] at this
      · exact hY j
    · right
      refine ⟨l, fun i ↦ ?_⟩
      rcases Fin.eq_self_or_eq_succAbove a.succ.castSucc i with rfl | ⟨j, rfl⟩
      · rw [show a.succ.castSucc = a.castSucc.succ from Fin.castSucc_succ a, hb.2.2]
        have hne : b ≠ a.succ.castSucc := fun e ↦ by
          subst e
          have e : (y.obj a.castSucc.castSucc).1 = (y.obj a.castSucc.succ).1 :=
            (congrArg (fun g : Arrow Qᵒᵖ ↦ g.right) hflat).symm
          exact hb.1.1 ((Fin.castSucc_succ a).symm ▸ e ▸ hb.1.2 a.castSucc.castSucc
            (by simp [Fin.lt_def]))
        obtain ⟨j, rfl⟩ := (Fin.eq_self_or_eq_succAbove a.succ.castSucc b).resolve_left hne
        exact hl j
      · exact hl j

/-- The boundary part, read backwards, contains its cones. -/
theorem isConeClosed_boundaryPart :
    IsConeClosed Y (reverseSubcomplex (reverseTime Q k) (boundaryPart Y k)) := by
  intro r π hπ hmem
  obtain ⟨l, hl⟩ : ∃ l, ∀ i, (π.obj i).2 ≠ l :=
    ((mem_reverse_boundaryPart_iff π).1 hmem).resolve_left fun h ↦ hπ.1 (h 0)
  rintro ⟨⟨d⟩⟩ _ ⟨x, rfl⟩
  refine (mem_reverse_boundaryPart_iff _).2 (Or.inr ⟨l, fun i ↦ ?_⟩)
  change ((coneFunctor Y π).obj ((x : ComposableArrows _ _).obj i)).2 ≠ l
  rcases (x : ComposableArrows _ _).obj i with a | a
  · exact fun e ↦ hl 0 (hπ.2.trans e)
  · exact hl a

/-- Morphisms of `Q × [k]` with the same component in `Q` are the same. -/
theorem heq_of_fst_eq {a a' : Q} {s s' t t' : Fin (k + 1)} {f : (a, s) ⟶ (a', s')}
    {g : (a, t) ⟶ (a', t')} (h : s = t) (h' : s' = t') (e : f.1 = g.1) : HEq f g := by
  subst h h'
  exact heq_of_eq (Prod.ext e (Subsingleton.elim _ _))

variable {X S : SSet.{max u v}} {q : X ⟶ S} {v : nerve Q ⟶ S} {Good : Set (nerve Q ⟶ X)}

/-- A map on the chains in `Y` or missing a time extends, if its maps at the single times have
limit cones at the outside objects, and at a single time if some map of the class extends it. -/
theorem exists_boundaryPart_extension [InnerFibration q] (hk : k ≠ 0)
    (f : (boundaryPart Y k : SSet.{max u v}) ⟶ X)
    (hf : f ≫ q = (boundaryPart Y k).ι ≫ nerveMap (CategoryTheory.Prod.fst _ _) ≫ v)
    (G₀ : nerve Q ⟶ X)
    (hG₀ : ∀ d x hx, f.app d ⟨(nerveMap (Functor.prod' (𝟭 Q)
      ((Functor.const _).obj (Fin.last k)))).app d x, hx⟩ = G₀.app d x)
    (hlim : ∀ b, ¬ Y b → NerveCone.IsColimitOver (opFunctor.map q)
      (nerveMap (outsideCone Y b) ≫ dual (𝟭 Qᵒᵖ) G₀)) :
    ∃ G : nerve (Q × Fin (k + 1)) ⟶ X, (boundaryPart Y k).ι ≫ G = f ∧
      G ≫ q = nerveMap (CategoryTheory.Prod.fst _ _) ≫ v := by
  obtain ⟨G, h₁, h₂, -⟩ := exists_extension_dual (isStairClosed_boundaryPart (Y := Y))
    isConeClosed_boundaryPart f _ hf fun π hπ ↦ by
    obtain ⟨⟨b, t⟩, rfl⟩ : ∃ a, ComposableArrows.mk₀ a = π :=
      ⟨π.obj 0, ComposableArrows.ext₀ rfl⟩
    obtain rfl : t = 0 := hπ.2
    have hmiss : ∀ d (x : (nerve Q).obj d), (nerveMap (Functor.prod' (𝟭 Q)
        ((Functor.const _).obj (Fin.last k)))).app d x ∈ (boundaryPart Y k).obj d := fun d x ↦
      Or.inr ⟨0, fun i e ↦ hk (congrArg Fin.val (show Fin.last k = 0 from e))⟩
    have hval : ∀ d x hx, (reverseRestrict (reverseTime Q k) (boundaryPart Y k) ≫
        opFunctor.map f).app d
          ⟨(nerveMap (coneFunctor Y (ComposableArrows.mk₀ (b, (0 : Fin (k + 1)))))).app d x, hx⟩ =
        (nerveMap (outsideCone Y b) ≫ dual (𝟭 Qᵒᵖ) G₀).app d x := fun d x hx ↦ by
      refine congrArg opObjEquiv.symm (Eq.trans ?_ (hG₀ d _ (hmiss d _)))
      refine congrArg (f.app d) (Subtype.ext ?_)
      simp only [coneFunctor_eq_outsideCone]
      exact CategoryTheory.Functor.hext (fun i ↦ Prod.ext rfl (Fin.rev_zero _))
        fun i j g ↦ heq_of_fst_eq (Fin.rev_zero _) (Fin.rev_zero _) rfl
    refine ⟨_, ?_, hlim b hπ.1, fun d x hx ↦ (hval d x hx).symm⟩
    ext d x
    have hx : (nerveMap (coneFunctor Y (ComposableArrows.mk₀ (b, (0 : Fin (k + 1)))))).app d x ∈
        (reverseSubcomplex (reverseTime Q k) (boundaryPart Y k)).obj d :=
      (mem_reverse_boundaryPart_iff _).2 (Or.inr ⟨Fin.last k, fun i ↦ by
        change ((coneFunctor Y _).obj _).2 ≠ _
        rcases (x : ComposableArrows _ _).obj i with a | a <;>
          exact fun e ↦ hk (by simpa [Fin.ext_iff, coneFunctor] using e.symm)⟩)
    refine (congrArg ((opFunctor.map q).app d) (hval d x hx).symm).trans ?_
    exact congrArg opObjEquiv.symm (congrArg (fun φ ↦ φ.app d ⟨_, hx⟩) hf)
  exact ⟨G, h₁, h₂⟩

/-- A vertex of an internal hom under a map is the restriction of the uncurried map to it. -/
theorem homVertexEquiv_symm_app {A K X : SSet.{w}} (l : K ⟶ (ihom A).obj X) (t : K _⦋0⦌) :
    (homVertexEquiv A X).symm (l.app _ t) = lift (𝟙 A) (const t) ≫ MonoidalClosed.uncurry l := by
  apply (homVertexEquiv A X).injective
  rw [Equiv.apply_symm_apply, homVertexEquiv_eq_yonedaEquiv]
  have e : fst A Δ[0] ≫ lift (𝟙 A) (const t) = A ◁ (const t : Δ[0] ⟶ K) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, Category.comp_id, whiskerLeft_fst]
    · rw [Category.assoc, lift_snd, comp_const, whiskerLeft_snd, comp_const]
  rw [← Category.assoc, e, MonoidalClosed.curry_natural_left, MonoidalClosed.curry_uncurry,
    const_comp, yonedaEquiv_const]

/-- A constant family is a constant map to the internal hom. -/
theorem curry_fst_comp {A K X : SSet.{w}} (w : A ⟶ X) :
    MonoidalClosed.curry (fst A K ≫ w) = const (homVertexEquiv A X w) := by
  let c : K ⟶ Δ[0] := const (yonedaEquiv (𝟙 (Δ[0] : SSet.{w})))
  have e : fst A K = A ◁ c ≫ fst A Δ[0] := (whiskerLeft_fst A c).symm
  rw [e, Category.assoc, MonoidalClosed.curry_natural_left, homVertexEquiv_eq_yonedaEquiv]
  exact (const_comp _ _).trans (congrArg SSet.const (yonedaEquiv_comp (𝟙 _) _).symm)

/-- A map to the internal hom lands over a given map when its uncurried form does. -/
theorem comp_ihom_map_eq_const_iff {A K X S : SSet.{w}} {q : X ⟶ S} (l : K ⟶ (ihom A).obj X) (w : A ⟶ S) :
    l ≫ (ihom A).map q = const (homVertexEquiv A S w) ↔
      MonoidalClosed.uncurry l ≫ q = fst A K ≫ w := by
  rw [← curry_fst_comp, MonoidalClosed.eq_curry_iff, MonoidalClosed.uncurry_natural_right]

variable (Q) in
/-- A chain of pairs as a chain of `Q` and a simplex of times. -/
def timesSplit (k : ℕ) : nerve (Q × Fin (k + 1)) ⟶ nerve Q ⊗ Δ[k] where
  app _ := ↾fun x ↦ (x ⋙ CategoryTheory.Prod.fst _ _,
    stdSimplex.objEquiv.symm
      (SimplexCategory.Hom.mk (x ⋙ CategoryTheory.Prod.snd _ _).toOrderHom))
  naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun _ ↦ rfl

variable (Q) in
/-- A chain of `Q` and a simplex of times as a chain of pairs. -/
def timesJoin (k : ℕ) : nerve Q ⊗ Δ[k] ⟶ nerve (Q × Fin (k + 1)) where
  app _ := ↾fun x ↦
    x.1.prod' (SimplexCategory.toCat.map (stdSimplex.objEquiv x.2)).toFunctor
  naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun _ ↦ rfl

/-- Joining inverts splitting. -/
theorem timesJoin_timesSplit (k : ℕ) : timesJoin Q k ≫ timesSplit Q k = 𝟙 _ := by
  ext n ⟨σ, t⟩
  · rfl
  · apply stdSimplex.objEquiv.injective
    ext i
    rfl

/-- A chain of the boundary part whose times take all values lies in `Y`. -/
theorem mem_chainsIn_of_boundaryPart {d} (x : (nerve (Q × Fin (k + 1))).obj d)
    (hx : x ∈ (boundaryPart Y k).obj d)
    (hx' : ((timesSplit Q k).app d x).2 ∉ (∂Δ[k] : (Δ[k] : SSet.{max u v}).Subcomplex).obj d) :
    ((timesSplit Q k).app d x).1 ∈ (chainsIn Y).obj d :=
  hx.resolve_right fun ⟨l, hl⟩ ↦ hx' fun h ↦ (h l).elim fun j hj ↦ hl j hj

/-- Families on the boundary and on the chains in `Y` that agree give a map on the boundary
part. -/
theorem exists_glue_boundaryPart {Z : SSet.{max u v}} (P : nerve Q ⊗ (∂Δ[k] : SSet.{max u v}) ⟶ Z)
    (B : (chainsIn Y : SSet.{max u v}) ⊗ Δ[k] ⟶ Z)
    (hcompat : ∀ d (y : (chainsIn Y : SSet.{max u v}).obj d) (s : (∂Δ[k] : SSet.{max u v}).obj d),
      P.app d (y.1, s) = B.app d (y, s.1)) :
    ∃ f : (boundaryPart Y k : SSet.{max u v}) ⟶ Z,
      (∀ d x y (s : (∂Δ[k] : SSet.{max u v}).obj d),
        (timesSplit Q k).app d x.1 = (y, s.1) → f.app d x = P.app d (y, s)) ∧
      ∀ d x (y : (chainsIn Y : SSet.{max u v}).obj d) s,
        (timesSplit Q k).app d x.1 = (y.1, s) → f.app d x = B.app d (y, s) := by
  classical
  let value : ∀ d (x : (boundaryPart Y k : SSet.{max u v}).obj d), Z.obj d := fun d x ↦
    if h : ((timesSplit Q k).app d x.1).2 ∈ (∂Δ[k] : (Δ[k] : SSet.{max u v}).Subcomplex).obj d
    then P.app d (((timesSplit Q k).app d x.1).1, ⟨_, h⟩)
    else B.app d
      ((⟨_, mem_chainsIn_of_boundaryPart x.1 x.2 h⟩ : (chainsIn Y : SSet.{max u v}).obj d), ((timesSplit Q k).app d x.1).2)
  have hvalP : ∀ d x y (s : (∂Δ[k] : SSet.{max u v}).obj d),
      (timesSplit Q k).app d x.1 = (y, s.1) → value d x = P.app d (y, s) := by
    intro d x y s e
    obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
    refine (dif_pos (show ((timesSplit Q k).app d x.1).2 ∈ (∂Δ[k] :
      (Δ[k] : SSet.{max u v}).Subcomplex).obj d from e₂.symm ▸ s.2)).trans ?_
    exact congrArg (P.app d) (Prod.ext e₁ (Subtype.ext e₂))
  have hvalB : ∀ d x (y : (chainsIn Y : SSet.{max u v}).obj d) s,
      (timesSplit Q k).app d x.1 = (y.1, s) → value d x = B.app d (y, s) := by
    intro d x y s e
    obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
    by_cases hs : s ∈ (∂Δ[k] : (Δ[k] : SSet.{max u v}).Subcomplex).obj d
    · exact (hvalP d x y.1 ⟨s, hs⟩ e).trans (hcompat d y ⟨s, hs⟩)
    · refine (dif_neg (show ((timesSplit Q k).app d x.1).2 ∉ (∂Δ[k] :
        (Δ[k] : SSet.{max u v}).Subcomplex).obj d from e₂.symm ▸ hs)).trans ?_
      exact congrArg (B.app d) (Prod.ext (Subtype.ext e₁) e₂)
  let f : (boundaryPart Y k : SSet.{max u v}) ⟶ Z :=
    { app := fun d ↦ ↾value d
      naturality := fun d d' φ ↦ by
        refine ConcreteCategory.hom_ext _ _ fun x ↦ ?_
        change value d' _ = Z.map φ (value d x)
        have e := NatTrans.naturality_apply (timesSplit Q k) φ x.1
        by_cases h : ((timesSplit Q k).app d x.1).2 ∈
            (∂Δ[k] : (Δ[k] : SSet.{max u v}).Subcomplex).obj d
        · let y := ((timesSplit Q k).app d x.1).1
          let s : (∂Δ[k] : SSet.{max u v}).obj d := ⟨_, h⟩
          refine (hvalP d' _ ((nerve Q).map φ y) ((∂Δ[k] : SSet.{max u v}).map φ s) e).trans ?_
          rw [hvalP d x y s rfl]
          exact NatTrans.naturality_apply P φ ((y, s) : (nerve Q).obj d × (∂Δ[k] : SSet.{max u v}).obj d)
        · let y : (chainsIn Y : SSet.{max u v}).obj d :=
            ⟨_, mem_chainsIn_of_boundaryPart x.1 x.2 h⟩
          let s := ((timesSplit Q k).app d x.1).2
          refine (hvalB d' _ ((chainsIn Y : SSet.{max u v}).map φ y) ((Δ[k] : SSet.{max u v}).map φ s) e).trans ?_
          rw [hvalB d x y s rfl]
          exact NatTrans.naturality_apply B φ ((y, s) : (chainsIn Y : SSet.{max u v}).obj d × (Δ[k] : SSet.{max u v}).obj d) }
  exact ⟨f, hvalP, hvalB⟩

/-- A family on the boundary of a simplex with a filling on the chains in `Y` extends, if it
has limit cones at the outside objects over each vertex. -/
theorem exists_boundary_family_extension [InnerFibration q] (hk : k ≠ 0)
    (P : nerve Q ⊗ (∂Δ[k] : SSet.{max u v}) ⟶ X) (hP : P ≫ q = fst _ _ ≫ v)
    (B : (chainsIn Y : SSet.{max u v}) ⊗ Δ[k] ⟶ X)
    (hB : B ≫ q = fst _ _ ≫ (chainsIn Y).ι ≫ v)
    (hcompat : (chainsIn Y).ι ▷ _ ≫ P = (chainsIn Y : SSet.{max u v}) ◁ ∂Δ[k].ι ≫ B)
    (hlim : ∀ (a : (∂Δ[k] : SSet.{max u v}) _⦋0⦌) (b : Qᵒᵖ), ¬ Y b →
      NerveCone.IsColimitOver (opFunctor.map q)
        (nerveMap (outsideCone Y b) ≫ dual (𝟭 Qᵒᵖ) (lift (𝟙 _) (const a) ≫ P))) :
    ∃ G : nerve Q ⊗ Δ[k] ⟶ X, nerve Q ◁ ∂Δ[k].ι ≫ G = P ∧ (chainsIn Y).ι ▷ _ ≫ G = B ∧
      G ≫ q = fst _ _ ≫ v := by
  have hcompat' : ∀ d (x : (chainsIn Y : SSet.{max u v}).obj d)
      (s : (∂Δ[k] : SSet.{max u v}).obj d), P.app d (x.1, s) = B.app d (x, s.1) := fun d x s ↦
    congrArg (fun φ ↦ φ.app d (x, s)) hcompat
  obtain ⟨f, hvalP, hvalB⟩ := exists_glue_boundaryPart (Y := Y) P B hcompat'
  have hfq : f ≫ q =
      (boundaryPart Y k).ι ≫ nerveMap (CategoryTheory.Prod.fst _ _) ≫ v := by
    ext d x
    change q.app d (f.app d x) = _
    by_cases h : ((timesSplit Q k).app d x.1).2 ∈
        (∂Δ[k] : (Δ[k] : SSet.{max u v}).Subcomplex).obj d
    · rw [hvalP d x _ ⟨_, h⟩ rfl]
      exact congrArg (fun φ ↦ φ.app d (((timesSplit Q k).app d x.1).1,
        (⟨_, h⟩ : (∂Δ[k] : SSet.{max u v}).obj d))) hP
    · rw [hvalB d x ⟨_, mem_chainsIn_of_boundaryPart x.1 x.2 h⟩ _ rfl]
      exact congrArg (fun φ ↦ φ.app d
        ((⟨_, mem_chainsIn_of_boundaryPart x.1 x.2 h⟩ : (chainsIn Y : SSet.{max u v}).obj d),
          ((timesSplit Q k).app d x.1).2)) hB
  let last : (∂Δ[k] : SSet.{max u v}) _⦋0⦌ :=
    ⟨stdSimplex.obj₀Equiv.symm (Fin.last k), fun h ↦ by
      obtain ⟨j, hj⟩ := h 0
      exact hk (congrArg Fin.val (hj : Fin.last k = 0))⟩
  let G₀ : nerve Q ⟶ X := lift (𝟙 _) (const last) ≫ P
  obtain ⟨G, hG, hGv⟩ := exists_boundaryPart_extension hk f hfq G₀ (fun d x hx ↦
    hvalP d ⟨_, hx⟩ x ((const last : nerve Q ⟶ (∂Δ[k] : SSet.{max u v})).app d x) rfl)
    (hlim last)
  refine ⟨timesJoin Q k ≫ G, ?_, ?_, by rw [Category.assoc, hGv]; rfl⟩
  · ext d ⟨x, s⟩
    have hs : ((timesJoin Q k).app d (x, s.1)) ∈ (boundaryPart Y k).obj d := by
      refine Or.inr ?_
      obtain ⟨l, hl⟩ := not_forall.1 s.2
      exact ⟨l, fun j hj ↦ hl ⟨j, hj⟩⟩
    refine (congrArg (fun φ ↦ φ.app d ⟨_, hs⟩) hG).trans ?_
    exact hvalP d _ x s (congrArg (fun φ ↦ φ.app d (x, s.1)) (timesJoin_timesSplit (Q := Q) k))
  · ext d ⟨x, s⟩
    have hx : ((timesJoin Q k).app d (x.1, s)) ∈ (boundaryPart Y k).obj d := Or.inl x.2
    refine (congrArg (fun φ ↦ φ.app d ⟨_, hx⟩) hG).trans ?_
    exact hvalB d _ x s (congrArg (fun φ ↦ φ.app d (x.1, s)) (timesJoin_timesSplit (Q := Q) k))

/-- **Restriction to the chains in `Y` lifts against monomorphisms.**  Families of admitted maps
on the chains in `Y` extend to families of maps of a class with limit cones, as soon as single
ones do, with given values on a part of the parameters. -/
theorem exists_family_extension_of_mono [InnerFibration q]
    (Given : Set ((chainsIn Y : SSet.{max u v}) ⟶ X))
    (hlim : ∀ G ∈ Good, G ≫ q = v → ∀ b, ¬ Y b → NerveCone.IsColimitOver (opFunctor.map q)
      (nerveMap (outsideCone Y b) ≫ dual (𝟭 Qᵒᵖ) G))
    (hex : ∀ g, g ≫ q = (chainsIn Y).ι ≫ v → g ∈ Given →
      ∃ G, (chainsIn Y).ι ≫ G = g ∧ G ≫ q = v ∧ G ∈ Good)
    {K₀ K : SSet.{max u v}} (i₀ : K₀ ⟶ K) [Mono i₀]
    (g : (chainsIn Y : SSet.{max u v}) ⊗ K ⟶ X) (hg : g ≫ q = fst _ _ ≫ (chainsIn Y).ι ≫ v)
    (hgiven : ∀ t : K _⦋0⦌, lift (𝟙 _) (const t) ≫ g ∈ Given) (G₀ : nerve Q ⊗ K₀ ⟶ X)
    (hG₀ : (chainsIn Y).ι ▷ K₀ ≫ G₀ = (chainsIn Y : SSet.{max u v}) ◁ i₀ ≫ g)
    (hG₀q : G₀ ≫ q = fst _ _ ≫ v) (hG₀g : ∀ t : K₀ _⦋0⦌, lift (𝟙 _) (const t) ≫ G₀ ∈ Good) :
    ∃ G : nerve Q ⊗ K ⟶ X, (chainsIn Y).ι ▷ K ≫ G = g ∧ G ≫ q = fst _ _ ≫ v ∧
      (∀ t : K _⦋0⦌, lift (𝟙 _) (const t) ≫ G ∈ Good) ∧ nerve Q ◁ i₀ ≫ G = G₀ := by
  let A : SSet.{max u v} := chainsIn Y
  let i : A ⟶ nerve Q := (chainsIn Y).ι
  let E : ((ihom (nerve Q)).obj X).Subcomplex :=
    fibre ((ihom (nerve Q)).map q) (homVertexEquiv _ _ v) ⊓
      fullSubcomplex _ {w | (homVertexEquiv _ _).symm w ∈ Good}
  let T : ((ihom A).obj X).Subcomplex :=
    fibre ((ihom A).map q) (homVertexEquiv _ _ (i ≫ v)) ⊓
      fullSubcomplex _ {w | (homVertexEquiv _ _).symm w ∈ Given ∨
        ∃ G ∈ Good, G ≫ q = v ∧ i ≫ G = (homVertexEquiv _ _).symm w}
  have hEv : MonoidalClosed.uncurry E.ι ≫ q = fst _ _ ≫ v :=
    (comp_ihom_map_eq_const_iff E.ι v).1 (by
      rw [show E.ι = Subcomplex.homOfLE inf_le_left ≫ (fibre _ _).ι from rfl, Category.assoc,
        fibre_ι_comp, comp_const])
  have hTv : MonoidalClosed.uncurry T.ι ≫ q = fst _ _ ≫ i ≫ v :=
    (comp_ihom_map_eq_const_iff T.ι _).1 (by
      rw [show T.ι = Subcomplex.homOfLE inf_le_left ≫ (fibre _ _).ι from rfl, Category.assoc,
        fibre_ι_comp, comp_const])
  have hpre : ∀ {L : SSet.{max u v}} (l : L ⟶ (ihom (nerve Q)).obj X),
      MonoidalClosed.uncurry (l ≫ (MonoidalClosed.pre i).app X) =
        i ▷ L ≫ MonoidalClosed.uncurry l := fun {L} l ↦ MonoidalClosed.uncurry_pre_app (Y := L) (X := X) l i
  have hr : Subcomplex.range (E.ι ≫ (MonoidalClosed.pre i).app X) ≤ T := by
    refine le_inf (range_le_fibre _ _ _ ?_) (range_le_fullSubcomplex _ fun w ↦ Or.inr
      ⟨_, (vertex_mem_fullSubcomplex_iff _).1 w.2.2, ?_, rfl⟩)
    · rw [comp_ihom_map_eq_const_iff, hpre, Category.assoc, hEv]
      rfl
    · rw [← show (E.ι.app _ w) = w.1 from rfl, homVertexEquiv_symm_app, Category.assoc, hEv,
        lift_fst_assoc, Category.id_comp]
  let r : (E : SSet.{max u v}) ⟶ T := Subcomplex.lift _ hr
  have hlift : ∀ k : ℕ, HasLiftingProperty (∂Δ[k] : (Δ[k] : SSet.{max u v}).Subcomplex).ι r := by
    intro k
    refine ⟨fun {t b} sq ↦ ?_⟩
    have hw : t ≫ E.ι ≫ (MonoidalClosed.pre i).app X = (∂Δ[k] : (Δ[k] : SSet.{max u v}).Subcomplex).ι ≫ b ≫ T.ι := by
      simpa [r] using congrArg (· ≫ T.ι) sq.w
    have hbdry : i ▷ _ ≫ MonoidalClosed.uncurry (t ≫ E.ι) =
        A ◁ ∂Δ[k].ι ≫ MonoidalClosed.uncurry (b ≫ T.ι) := by
      rw [← hpre, Category.assoc, hw, MonoidalClosed.uncurry_natural_left]
    suffices H : ∃ G : nerve Q ⊗ Δ[k] ⟶ X, nerve Q ◁ ∂Δ[k].ι ≫ G =
          MonoidalClosed.uncurry (t ≫ E.ι) ∧
        i ▷ _ ≫ G = MonoidalClosed.uncurry (b ≫ T.ι) ∧ G ≫ q = fst _ _ ≫ v ∧
        ∀ a : (Δ[k] : SSet.{max u v}) _⦋0⦌, lift (𝟙 _) (const a) ≫ G ∈ Good by
      obtain ⟨G, h₁, h₂, h₃, h₄⟩ := H
      have hl : Subcomplex.range (MonoidalClosed.curry G) ≤ E := by
        refine le_inf (range_le_fibre _ _ _ ?_) (range_le_fullSubcomplex _ fun a ↦ ?_)
        · rw [comp_ihom_map_eq_const_iff, MonoidalClosed.uncurry_curry, h₃]
        · change _ ∈ Good
          rw [homVertexEquiv_symm_app, MonoidalClosed.uncurry_curry]
          exact h₄ a
      refine ⟨⟨⟨Subcomplex.lift _ hl, ?_, ?_⟩⟩⟩
      · rw [← cancel_mono E.ι]
        apply MonoidalClosed.uncurry_injective
        rw [Category.assoc, Subcomplex.lift_ι, MonoidalClosed.uncurry_natural_left,
          MonoidalClosed.uncurry_curry, h₁]
      · rw [← cancel_mono T.ι]
        apply MonoidalClosed.uncurry_injective
        rw [Category.assoc, Subcomplex.lift_ι, ← Category.assoc, Subcomplex.lift_ι, hpre,
          MonoidalClosed.uncurry_curry, h₂]
    have hb : MonoidalClosed.uncurry (b ≫ T.ι) ≫ q = fst _ _ ≫ i ≫ v := by
      rw [MonoidalClosed.uncurry_natural_left, Category.assoc, hTv, ← Category.assoc,
        whiskerLeft_fst]
    have ht : MonoidalClosed.uncurry (t ≫ E.ι) ≫ q = fst _ _ ≫ v := by
      rw [MonoidalClosed.uncurry_natural_left, Category.assoc, hEv, ← Category.assoc,
        whiskerLeft_fst]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · let a : (Δ[0] : SSet.{max u v}) _⦋0⦌ := yonedaEquiv (𝟙 _)
      obtain ⟨G₀, hG₁, hG₂, hG₃⟩ : ∃ G₀, i ≫ G₀ = lift (𝟙 A) (const a) ≫
          MonoidalClosed.uncurry (b ≫ T.ι) ∧ G₀ ≫ q = v ∧ G₀ ∈ Good := by
        rw [← homVertexEquiv_symm_app]
        rcases (vertex_mem_fullSubcomplex_iff _).1 (b.app _ a).2.2 with h | ⟨G, h₁, h₂, h₃⟩
        · refine hex _ ?_ h
          rw [homVertexEquiv_symm_app,
            Category.assoc, hb, lift_fst_assoc, Category.id_comp]
        · exact ⟨G, h₃, h₂, h₁⟩
      refine ⟨fst _ _ ≫ G₀, ?_, ?_, by rw [Category.assoc, hG₂], fun a' ↦ by
        rwa [lift_fst_assoc, Category.id_comp]⟩
      · ext d ⟨x, hx⟩
        exact (hx.2 fun j ↦ ⟨0, Subsingleton.elim (α := Fin 1) _ _⟩).elim
      · rw [← Category.assoc, whiskerRight_fst, Category.assoc, hG₁, ← Category.assoc]
        conv_rhs => rw [← Category.id_comp (MonoidalClosed.uncurry _)]
        congr 1
        apply CartesianMonoidalCategory.hom_ext
        · rw [Category.assoc, lift_fst, Category.comp_id, Category.id_comp]
        · ext
    obtain ⟨G, hG₁, hG₂, hG₃⟩ := exists_boundary_family_extension hk.ne'
      (MonoidalClosed.uncurry (t ≫ E.ι)) ht (MonoidalClosed.uncurry (b ≫ T.ι)) hb hbdry
      fun a b' hb' ↦ by
        refine hlim _ ?_ ?_ b' hb'
        · rw [← homVertexEquiv_symm_app]
          exact (vertex_mem_fullSubcomplex_iff _).1 (t.app _ a).2.2
        · rw [Category.assoc, ht, lift_fst_assoc, Category.id_comp]
    refine ⟨G, hG₁, hG₂, hG₃, fun a ↦ ?_⟩
    have ha : a ∈ (∂Δ[k] : (Δ[k] : SSet.{max u v}).Subcomplex).obj (op ⦋0⦌) := fun h ↦ by
      obtain ⟨j, hj⟩ := h 0
      obtain ⟨j', hj'⟩ := h (Fin.last k)
      rw [Subsingleton.elim (α := Fin 1) j' j, hj] at hj'
      exact hk.ne (congrArg Fin.val hj')
    let a' : (∂Δ[k] : SSet.{max u v}) _⦋0⦌ := ⟨a, ha⟩
    have e : lift (𝟙 (nerve Q)) (const a) = lift (𝟙 _) (const a') ≫
        nerve Q ◁ ∂Δ[k].ι := by
      rw [lift_whiskerLeft, const_comp]
      rfl
    rw [e, Category.assoc, hG₁]
    change _ ≫ MonoidalClosed.uncurry _ ∈ _
    rw [← homVertexEquiv_symm_app]
    exact (vertex_mem_fullSubcomplex_iff _).1 (t.app _ a').2.2
  have hrlp : (MorphismProperty.monomorphisms SSet.{max u v}).rlp r := by
    rw [rlp_monomorphisms]
    rintro _ _ _ ⟨k⟩
    exact hlift k
  have hgT : Subcomplex.range (MonoidalClosed.curry g) ≤ T := by
    refine le_inf (range_le_fibre _ _ _ ?_) (range_le_fullSubcomplex _ fun a ↦ Or.inl ?_)
    · rw [comp_ihom_map_eq_const_iff, MonoidalClosed.uncurry_curry]
      exact hg
    · rw [homVertexEquiv_symm_app, MonoidalClosed.uncurry_curry]
      exact hgiven a
  have hG₀E : Subcomplex.range (MonoidalClosed.curry G₀) ≤ E := by
    refine le_inf (range_le_fibre _ _ _ ?_) (range_le_fullSubcomplex _ fun a ↦ ?_)
    · rw [comp_ihom_map_eq_const_iff, MonoidalClosed.uncurry_curry]
      exact hG₀q
    · change _ ∈ Good
      rw [homVertexEquiv_symm_app, MonoidalClosed.uncurry_curry]
      exact hG₀g a
  have : HasLiftingProperty i₀ r := hrlp _ (MorphismProperty.monomorphisms.infer_property _)
  have sq : CommSq (Subcomplex.lift _ hG₀E) i₀ r (Subcomplex.lift _ hgT) := ⟨by
    rw [← cancel_mono T.ι]
    apply MonoidalClosed.uncurry_injective
    rw [Category.assoc, Subcomplex.lift_ι, ← Category.assoc, Subcomplex.lift_ι, hpre,
      MonoidalClosed.uncurry_curry, Category.assoc, Subcomplex.lift_ι,
      MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry]
    exact hG₀⟩
  refine ⟨MonoidalClosed.uncurry (sq.lift ≫ E.ι), ?_, ?_, fun a ↦ ?_, ?_⟩
  · rw [← hpre, Category.assoc]
    have h := congrArg (· ≫ T.ι) sq.fac_right
    simp only [Category.assoc, Subcomplex.lift_ι, r] at h
    rw [h, MonoidalClosed.uncurry_curry]
  · rw [MonoidalClosed.uncurry_natural_left, Category.assoc, hEv, ← Category.assoc,
      whiskerLeft_fst]
  · rw [← homVertexEquiv_symm_app]
    exact (vertex_mem_fullSubcomplex_iff _).1 (sq.lift.app _ a).2.2
  · rw [← MonoidalClosed.uncurry_natural_left, ← Category.assoc, sq.fac_left, Subcomplex.lift_ι,
      MonoidalClosed.uncurry_curry]

/-- **Families of relative right Kan extensions.**  Families of admitted maps on the chains in
`Y` extend to families of maps of a class with limit cones, as soon as single ones do. -/
theorem exists_family_extension [InnerFibration q] (Given : Set ((chainsIn Y : SSet.{max u v}) ⟶ X))
    (hlim : ∀ G ∈ Good, G ≫ q = v → ∀ b, ¬ Y b → NerveCone.IsColimitOver (opFunctor.map q)
      (nerveMap (outsideCone Y b) ≫ dual (𝟭 Qᵒᵖ) G))
    (hex : ∀ g, g ≫ q = (chainsIn Y).ι ≫ v → g ∈ Given →
      ∃ G, (chainsIn Y).ι ≫ G = g ∧ G ≫ q = v ∧ G ∈ Good)
    {K : SSet.{max u v}} (g : (chainsIn Y : SSet.{max u v}) ⊗ K ⟶ X)
    (hg : g ≫ q = fst _ _ ≫ (chainsIn Y).ι ≫ v)
    (hgiven : ∀ t : K _⦋0⦌, lift (𝟙 _) (const t) ≫ g ∈ Given) :
    ∃ G : nerve Q ⊗ K ⟶ X, (chainsIn Y).ι ▷ K ≫ G = g ∧ G ≫ q = fst _ _ ≫ v ∧
      ∀ t : K _⦋0⦌, lift (𝟙 _) (const t) ≫ G ∈ Good := by
  obtain ⟨G, h₁, h₂, h₃, -⟩ := exists_family_extension_of_mono Given hlim hex
    (⊥ : K.Subcomplex).ι g hg hgiven
    { app := fun d ↦ ↾fun x ↦ (x.2.2 : False).elim
      naturality := fun d d' _ ↦ ConcreteCategory.hom_ext _ _ fun x ↦ (x.2.2 : False).elim }
    (SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ fun x ↦ (x.2.2 : False).elim)
    (SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ fun x ↦ (x.2.2 : False).elim)
    fun t ↦ (t.2 : False).elim
  exact ⟨G, h₁, h₂, h₃⟩

end InfinityCat.KanExtension
