import Canon.Lemmas.InfinityCat.KanExtension.Dual
import Canon.Lemmas.InfinityCat.KanExtension.Missing
import Canon.Lemmas.InfinityCat.KanExtension.Single
import Mathlib.Data.Finset.Sort

/-!
# Right Kan extensions on the chains missing a time

Let `P` be a class of objects of `Q`.  A map given on the chains in `P` of `Q × [k]` that miss a
time, with right Kan extensions over `q` of each slice given, extends to all chains missing a
time with these slices.  The number of times grows one by one, each set of times by the
extension theorem for right Kan extensions (Lurie, *Higher topos theory*, Proposition 4.3.2.15).

## Main definitions and results

* `InfinityCat.KanExtension.slice`: the chains at one time.
* `InfinityCat.KanExtension.IsRightKanExtension`: right Kan extensions over a map.
* `InfinityCat.KanExtension.exists_extension_missing`
-/

universe v u

open CategoryTheory Simplicial SSet Opposite
open InfinityCat.Stair

namespace InfinityCat.KanExtension

variable {Q : Type (max u v)} [Category.{v} Q] {k : ℕ}

variable (Q) in
/-- The chains at the time `t`. -/
abbrev slice (t : Fin (k + 1)) : nerve Q ⟶ nerve (Q × Fin (k + 1)) :=
  nerveMap (Prod.sectL Q t)

/-- The cone at a single object at a time is that at the object. -/
theorem coneFunctor_zero {Y : Q → Prop} (π : ComposableArrows (Q × Fin (k + 1)) 0)
    (hπ : (π.obj 0).2 = 0) :
    (coneFunctor Y π) = (cone Y (ComposableArrows.mk₀ (π.obj 0).1) ⋙
      Prod.sectL Q (0 : Fin (k + 1)) : Join (Below Y (π.obj 0).1) (Fin 1) ⥤ _) := by
  have hobj : ∀ a, (coneFunctor Y π).obj a = (cone Y (ComposableArrows.mk₀ (π.obj 0).1) ⋙
      Prod.sectL Q (0 : Fin (k + 1)) : Join (Below Y (π.obj 0).1) (Fin 1) ⥤ _).obj a := fun a ↦ by
    rcases a with a | a
    · rfl
    · obtain rfl : a = 0 := Subsingleton.elim (α := Fin 1) _ _
      exact Prod.ext rfl hπ
  refine CategoryTheory.Functor.ext hobj fun a b h ↦
    ((Arrow.mk_eq_mk_iff _ _).1 (Stair.arrow_ext ?_ (congrArg Prod.snd (hobj a))
      (congrArg Prod.snd (hobj b)))).2.2
  cases h with
  | left a b g => rfl
  | right a b g =>
    obtain rfl : a = 0 := Subsingleton.elim (α := Fin 1) _ _
    obtain rfl : b = 0 := Subsingleton.elim (α := Fin 1) _ _
    exact congrArg (fun h : π.obj 0 ⟶ π.obj 0 ↦ Arrow.mk h.1)
      ((congrArg π.map (Subsingleton.elim g (𝟙 0))).trans (π.map_id 0))
  | edge c d =>
    obtain rfl : d = 0 := Subsingleton.elim (α := Fin 1) _ _
    exact congrArg (fun h : π.obj 0 ⟶ π.obj 0 ↦ Arrow.mk (c.hom ≫ h.1)) (π.map_id 0)

/-- Chains with the same objects and the same components of arrows are equal. -/
theorem chain_ext {p : ℕ} {x y : ComposableArrows (Q × Fin (k + 1)) p}
    (h : ∀ i, (x.obj i).2 = (y.obj i).2)
    (h' : ∀ i j (g : i ⟶ j), Arrow.mk (x.map g).1 = Arrow.mk (y.map g).1) : x = y :=
  CategoryTheory.Functor.ext
    (fun i ↦ Prod.ext (congrArg Comma.left (h' i i (𝟙 i))) (h i))
    fun i j g ↦ ((Arrow.mk_eq_mk_iff _ _).1 (Stair.arrow_ext (h' i j g) (h i) (h j))).2.2

variable (Q k) in
/-- The chains with at most `m` times. -/
def fewTimes (m : ℕ) : (nerve (Q × Fin (k + 1))).Subcomplex where
  obj _ := {x | ∃ T : Finset (Fin (k + 1)), T.card ≤ m ∧
    ∀ i, ((x : ComposableArrows (Q × Fin (k + 1)) _).obj i).2 ∈ T}
  map _ _ hx := ⟨hx.choose, hx.choose_spec.1, fun _ ↦ hx.choose_spec.2 _⟩

/-- The times of a set, in increasing order. -/
def timesFunctor {m : ℕ} (T : Finset (Fin (k + 1))) (hT : T.card = m + 1) :
    Q × Fin (m + 1) ⥤ Q × Fin (k + 1) :=
  (𝟭 Q).prod (T.orderEmbOfFin hT).monotone.functor

/-- A chain with times in a set is a chain for the increasing enumeration of the set. -/
theorem exists_timesFunctor {m p : ℕ} (T : Finset (Fin (k + 1))) (hT : T.card = m + 1)
    (x : ComposableArrows (Q × Fin (k + 1)) p) (hx : ∀ i, (x.obj i).2 ∈ T) :
    ∃ y : ComposableArrows (Q × Fin (m + 1)) p, y ⋙ timesFunctor T hT = x := by
  have hex : ∀ i, ∃ t, T.orderEmbOfFin hT t = (x.obj i).2 := fun i ↦ by
    have : (x.obj i).2 ∈ Set.range (T.orderEmbOfFin hT) := by
      rw [Finset.range_orderEmbOfFin]; exact hx i
    exact this
  choose t ht using hex
  have hmono : Monotone t := fun i j h ↦ (T.orderEmbOfFin hT).le_iff_le.1 (by
    rw [ht, ht]; exact leOfHom (x.map (homOfLE h)).2)
  refine ⟨Functor.prod' (x ⋙ CategoryTheory.Prod.fst _ _) hmono.functor, ?_⟩
  exact chain_ext ht fun _ _ _ ↦ rfl

variable {X S : SSet.{max u v}}

/-- A map on the nerve of `Q` is a right Kan extension over `q` from `P`: it has limit cones at
the other objects. -/
def IsRightKanExtension (q : X ⟶ S) (P : Q → Prop) (F : nerve Q ⟶ X) : Prop :=
  ∀ b : Qᵒᵖ, ¬ P b.unop → NerveCone.IsColimitOver (opFunctor.map q)
    (nerveMap (cone (fun a : Qᵒᵖ ↦ P a.unop) (ComposableArrows.mk₀ b)) ≫ dual (𝟭 Qᵒᵖ) F)

variable {q : X ⟶ S} {P : Q → Prop}

/-- At the last time, the reversed cone at a single object lies in the slice. -/
theorem reversed_coneFunctor (π : ComposableArrows (Qᵒᵖ × Fin (k + 1)) 0) (hπ : (π.obj 0).2 = 0)
    (d : SimplexCategoryᵒᵖ)
    (x : (nerve (Join (Below (fun a : Qᵒᵖ ↦ P a.unop) (π.obj 0).1) (Fin 1))).obj d) :
    opObjEquiv ((nerveReverseAlong (reverseTime Q k)).app d
        ((nerveMap (coneFunctor (fun a : Qᵒᵖ ↦ P a.unop) π)).app d x)) =
      (slice Q (Fin.rev 0)).app (op (SimplexCategory.mk d.unop.len))
        (opObjEquiv ((nerveReverseAlong (𝟭 Qᵒᵖ)).app d
          ((nerveMap (cone (fun a : Qᵒᵖ ↦ P a.unop) (ComposableArrows.mk₀ (π.obj 0).1))).app d
            x))) := by
  rw [coneFunctor_zero π hπ]
  rfl

/-- **Right Kan extensions on the chains missing a time.** -/
theorem exists_extension_missing [InnerFibration q]
    (f : ((missing Q k ⊓ within P k : (nerve (Q × Fin (k + 1))).Subcomplex) : SSet.{max u v}) ⟶ X)
    (v : nerve (Q × Fin (k + 1)) ⟶ S) (hfv : f ≫ q = (missing Q k ⊓ within P k).ι ≫ v)
    (F : Fin (k + 1) → (nerve Q ⟶ X)) (hFv : ∀ t, F t ≫ q = slice Q t ≫ v)
    (hF : ∀ t, IsRightKanExtension q P (F t))
    (hFf : ∀ t d (x : (nerve Q).obj d)
      (hx : (slice Q t).app d x ∈ (missing Q k ⊓ within P k).obj d),
        f.app d ⟨_, hx⟩ = (F t).app d x) :
    ∃ g : (missing Q k : SSet.{max u v}) ⟶ X,
      Subcomplex.homOfLE inf_le_left ≫ g = f ∧ g ≫ q = (missing Q k).ι ≫ v ∧
        ∀ t d (x : (nerve Q).obj d) (hx : (slice Q t).app d x ∈ (missing Q k).obj d),
          g.app d ⟨_, hx⟩ = (F t).app d x := by
  classical
  let PM := missing Q k ⊓ within P k
  let A : ℕ → (nerve (Q × Fin (k + 1))).Subcomplex := fun m ↦ fewTimes Q k m ⊔ PM
  let Good : ∀ m, ((A m : SSet.{max u v}) ⟶ X) → Prop := fun m g ↦
    Subcomplex.homOfLE le_sup_right ≫ g = f ∧ g ≫ q = (A m).ι ≫ v ∧
      ∀ t d (x : (nerve Q).obj d) (hx : (slice Q t).app d x ∈ (A m).obj d),
        g.app d ⟨_, hx⟩ = (F t).app d x
  -- one time
  have h₁ : ∃ g, Good 1 g := by
    obtain ⟨g, hgf, hgF, hgv⟩ := exists_glue_family PM (fun t : Fin (k + 1) ↦ slice Q t) f F q v
      hfv hFv (fun t d x hx ↦ (hFf t d x hx).symm) (fun t t' d x x' _ e ↦ by
        obtain rfl : t = t' :=
          congrArg (fun c : ComposableArrows (Q × Fin (k + 1)) d.unop.len ↦ (c.obj 0).2) e
        obtain rfl : x = x' := congrArg (fun c ↦ (nerveMap (CategoryTheory.Prod.fst Q
          (Fin (k + 1)))).app d c) e
        rfl)
    have hle : A 1 ≤ PM ⊔ ⨆ t : Fin (k + 1), Subcomplex.range (slice Q t) := by
      refine sup_le (fun d x hx ↦ ?_) le_sup_left
      obtain ⟨T, hT, hxT⟩ := hx
      let c : ComposableArrows (Q × Fin (k + 1)) d.unop.len := x
      have ht : ∀ i, (c.obj i).2 = (c.obj 0).2 := fun i ↦
        Finset.card_le_one.1 hT _ (hxT i) _ (hxT 0)
      refine Or.inr ?_
      simp only [Subfunctor.iSup_obj, Set.mem_iUnion]
      refine ⟨(c.obj 0).2, c ⋙ CategoryTheory.Prod.fst _ _, ?_⟩
      exact chain_ext (fun i ↦ (ht i).symm) fun _ _ _ ↦ rfl
    refine ⟨Subcomplex.homOfLE hle ≫ g, ?_, by rw [Category.assoc, hgv]; rfl, fun t d x hx ↦ ?_⟩
    · rw [← hgf]; rfl
    · rw [← hgF t]; rfl
  -- one more time
  have hstep : ∀ m, 1 ≤ m → m + 1 ≤ k → (∃ g, Good m g) → ∃ g, Good (m + 1) g := by
    rintro m hm hmk ⟨g, hgf, hgv, hgF⟩
    let ι' := {T : Finset (Fin (k + 1)) // T.card = m + 1}
    let φ : ι' → (nerve (Q × Fin (m + 1)) ⟶ nerve (Q × Fin (k + 1))) :=
      fun T ↦ nerveMap (timesFunctor T.1 T.2)
    let Y : Qᵒᵖ → Prop := fun a ↦ P a.unop
    have hmem : ∀ (T : ι') d (y : (nerve (Q × Fin (m + 1))).obj d),
        (φ T).app d y ∈ (A m).obj d ↔ y ∈ (missing Q m ⊔ within P m).obj d := by
      intro T d y
      let c : ComposableArrows (Q × Fin (m + 1)) d.unop.len := y
      constructor
      · rintro (⟨U, hU, hyU⟩ | ⟨-, hP⟩)
        · refine Or.inl ?_
          by_contra hl
          simp only [missing, Set.mem_ofPred_eq, not_exists, not_forall, not_not] at hl
          have hsub : T.1 ⊆ U := fun t ht ↦ by
            obtain ⟨s, rfl⟩ : t ∈ Set.range (T.1.orderEmbOfFin T.2) := by
              rw [Finset.range_orderEmbOfFin]; exact ht
            obtain ⟨i, hi⟩ := hl s
            exact hi ▸ hyU i
          have := (Finset.card_le_card hsub).trans hU
          rw [T.2] at this
          omega
        · exact Or.inr hP
      · rintro (⟨l, hl⟩ | hP)
        · refine Or.inl ⟨T.1.erase (T.1.orderEmbOfFin T.2 l), ?_, fun i ↦
            Finset.mem_erase.2 ⟨fun e ↦ hl i ((T.1.orderEmbOfFin T.2).injective e),
              Finset.orderEmbOfFin_mem _ _ _⟩⟩
          rw [Finset.card_erase_of_mem (Finset.orderEmbOfFin_mem _ _ _), T.2]
          omega
        · refine Or.inr ⟨?_, hP⟩
          obtain ⟨l, hl⟩ : ∃ l, l ∉ T.1 := by
            by_contra hall
            push Not at hall
            have h := Finset.card_le_card (show Finset.univ ⊆ T.1 from fun l _ ↦ hall l)
            rw [Finset.card_univ, Fintype.card_fin, T.2] at h
            omega
          exact ⟨l, fun i e ↦ hl (e ▸ Finset.orderEmbOfFin_mem _ _ _)⟩
    have hfill : ∀ T : ι', ∃ G : nerve (Q × Fin (m + 1)) ⟶ X, G ≫ q = φ T ≫ v ∧
        ∀ d y (hy : (φ T).app d y ∈ (A m).obj d), G.app d y = g.app d ⟨_, hy⟩ := by
      intro T
      let R := (A m).preimage (φ T)
      have hRrev : reverseSubcomplex (reverseTime Q m) R =
          missing Qᵒᵖ m ⊔ within Y m ⊔ ⊥ := by
        rw [sup_bot_eq]
        ext d x
        refine (hmem T _ _).trans ?_
        let c : ComposableArrows (Qᵒᵖ × Fin (m + 1)) d.unop.len := x
        constructor
        · rintro (⟨l, hl⟩ | hP)
          · refine Or.inl ⟨l.rev, fun i e ↦ hl i.rev ?_⟩
            change ((c.obj i.rev.rev).2).rev = l
            rw [Fin.rev_rev, e, Fin.rev_rev]
          · refine Or.inr fun i ↦ ?_
            have h : P (c.obj i.rev.rev).1.unop := hP i.rev
            rwa [Fin.rev_rev] at h
        · rintro (⟨l, hl⟩ | hP)
          · exact Or.inl ⟨l.rev, fun i e ↦ hl i.rev (Fin.rev_injective e)⟩
          · exact Or.inr fun i ↦ hP i.rev
      let f' : (R : SSet.{max u v}) ⟶ X :=
        Subcomplex.lift (R.ι ≫ φ T) (by rintro d _ ⟨y, rfl⟩; exact y.2) ≫ g
      obtain ⟨G, hG, hGv, -⟩ := exists_extension_dual (q := q) (Y := Y) (R := R)
        (hRrev ▸ isStairClosed_sup ⊥ fun y a b _ _ h ↦ h.elim)
        (hRrev ▸ isConeClosed_sup ⊥ fun r π _ h ↦ h.elim)
        f' (φ T ≫ v) (by rw [Category.assoc, hgv]; rfl)
        (fun π hπ ↦ by
          let t : Fin (k + 1) := T.1.orderEmbOfFin T.2 (Fin.rev 0)
          refine ⟨nerveMap (cone Y (ComposableArrows.mk₀ (π.obj 0).1)) ≫ dual (𝟭 Qᵒᵖ) (F t),
            ?_, hF t _ hπ.1, fun d x hx ↦ ?_⟩
          · ext d x
            refine congrArg opObjEquiv.symm ((congrArg (fun ψ ↦ ψ.app _ (opObjEquiv
              ((nerveReverseAlong (𝟭 Qᵒᵖ)).app d ((nerveMap (cone Y
                (ComposableArrows.mk₀ (π.obj 0).1))).app d x)))) (hFv t)).trans ?_)
            exact congrArg (fun c ↦ v.app _ ((φ T).app _ c)) (reversed_coneFunctor π hπ.2 d x).symm
          · refine congrArg opObjEquiv.symm ?_
            let c := opObjEquiv ((nerveReverseAlong (𝟭 Qᵒᵖ)).app d ((nerveMap (cone Y
              (ComposableArrows.mk₀ (π.obj 0).1))).app d x))
            have e : (φ T).app _ (opObjEquiv ((nerveReverseAlong (reverseTime Q m)).app d
                ((nerveMap (coneFunctor Y π)).app d x))) = (slice Q t).app _ c :=
              congrArg ((φ T).app _) (reversed_coneFunctor π hπ.2 d x)
            have hc : (slice Q t).app _ c ∈ (A m).obj _ := e ▸ hx
            exact ((congrArg (g.app _) (Subtype.ext e)).trans (hgF t _ c hc)).symm)
      exact ⟨G, hGv, fun d y hy ↦ congrArg (fun ψ ↦ ψ.app d ⟨y, hy⟩) hG⟩
    choose G hGv hGg using hfill
    obtain ⟨g', hg', -, hg'v⟩ := exists_glue_family (A m) φ g G q v hgv hGv hGg
      (fun T T' d y y' hy e ↦ by
        have hT : ∀ (U : ι') (z : (nerve (Q × Fin (m + 1))).obj d), (φ U).app d z ∉ (A m).obj d →
            ∀ s, s ∈ U.1 ↔ ∃ i, (((φ U).app d z : ComposableArrows _ _).obj i).2 = s := by
          intro U z hz s
          refine ⟨fun hs ↦ ?_, fun ⟨i, hi⟩ ↦ hi ▸ Finset.orderEmbOfFin_mem _ _ _⟩
          obtain ⟨l, rfl⟩ : s ∈ Set.range (U.1.orderEmbOfFin U.2) := by
            rw [Finset.range_orderEmbOfFin]; exact hs
          by_contra hne
          exact hz ((hmem U d z).2 (Or.inl ⟨l, fun i e ↦
            hne ⟨i, congrArg (U.1.orderEmbOfFin U.2) e⟩⟩))
        obtain rfl : T = T' := Subtype.ext (Finset.ext fun s ↦
          (hT T y hy s).trans ((iff_of_eq (congrArg (fun z : ComposableArrows _ _ ↦
            ∃ i, (z.obj i).2 = s) e)).trans (hT T' y' (fun h ↦ hy (e.symm ▸ h)) s).symm))
        obtain rfl : y = y' := by
          let c : ComposableArrows (Q × Fin (m + 1)) d.unop.len := y
          let c' : ComposableArrows (Q × Fin (m + 1)) d.unop.len := y'
          have hobj : ∀ i, c.obj i = c'.obj i := fun i ↦ Prod.ext
            (congrArg (fun z : ComposableArrows (Q × Fin (k + 1)) d.unop.len ↦ (z.obj i).1) e)
            ((T.1.orderEmbOfFin T.2).injective
              (congrArg (fun z : ComposableArrows (Q × Fin (k + 1)) d.unop.len ↦ (z.obj i).2) e))
          exact chain_ext (fun i ↦ congrArg Prod.snd (hobj i)) fun i j h ↦
            congrArg (fun z : ComposableArrows (Q × Fin (k + 1)) d.unop.len ↦
              Arrow.mk (z.map h).1) e
        rfl)
    have hle : A (m + 1) ≤ A m ⊔ ⨆ T : ι', Subcomplex.range (φ T) := by
      refine sup_le (fun d x hx ↦ ?_) (le_sup_right.trans le_sup_left)
      obtain ⟨T, hT, hxT⟩ := hx
      by_cases hTm : T.card ≤ m
      · exact Or.inl (Or.inl ⟨T, hTm, hxT⟩)
      obtain ⟨y, hy⟩ := exists_timesFunctor T (le_antisymm hT (by omega)) x hxT
      refine Or.inr ?_
      simp only [Subfunctor.iSup_obj, Set.mem_iUnion]
      exact ⟨⟨T, le_antisymm hT (by omega)⟩, y, hy⟩
    refine ⟨Subcomplex.homOfLE hle ≫ g', ?_, by rw [Category.assoc, hg'v]; rfl,
      fun t d x hx ↦ ?_⟩
    · rw [← hgf, ← hg']; rfl
    · have hx' : (slice Q t).app d x ∈ (A m).obj d := by
        rcases hx with hx | hx
        · exact Or.inl ⟨{t}, by simpa using hm, fun i ↦ Finset.mem_singleton.2 rfl⟩
        · exact Or.inr hx
      exact (congrArg (fun ψ ↦ ψ.app d ⟨_, hx'⟩) hg').trans (hgF t d x hx')
  -- all times but one
  obtain ⟨g, hgf, hgv, hgF⟩ : ∃ g, Good (max k 1) g := by
    refine Nat.le_induction (P := fun m _ ↦ m ≤ max k 1 → ∃ g, Good m g) (fun _ ↦ h₁)
      (fun m hm ih hmk ↦ hstep m hm (by omega) (ih (by omega))) (max k 1) (le_max_right _ _) le_rfl
  have hle : missing Q k ≤ A (max k 1) := fun d x hx ↦ by
    obtain ⟨l, hl⟩ := hx
    refine Or.inl ⟨Finset.univ.erase l, ?_, fun i ↦
      Finset.mem_erase.2 ⟨hl i, Finset.mem_univ _⟩⟩
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    omega
  refine ⟨Subcomplex.homOfLE hle ≫ g, ?_, by rw [Category.assoc, hgv]; rfl, fun t d x hx ↦ ?_⟩
  · rw [← hgf]; rfl
  · exact hgF t d x (hle d hx)

end InfinityCat.KanExtension
