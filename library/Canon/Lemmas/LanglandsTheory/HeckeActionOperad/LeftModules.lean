import Canon.InfinityCat.LeftModuleOperad
import Canon.LanglandsStatement.HeckeActionOperad

/-!
# Hecke actions at one point as left modules

On Hecke colours with one label each and a module with one label, the maps of Hecke actions are the
maps of Lurie's category of left modules without nullary operations.  In the order of the fibres the
colours that act later come first, and the module comes last.

## Main definitions

* `LanglandsTheory.HeckeActions.LeftModules.leftModules`: the functor to the category of left modules;
  `exists_map_eq_iff` describes the maps in its image, and `before_iff_sublist` their order.
-/

universe w

open CategoryTheory InfinityCat LanglandsStatement LanglandsStatement.HeckeActionOperad

namespace LanglandsTheory.HeckeActions.LeftModules

/-- A finite set with a strict order, total on it, has exactly one list in this order. -/
lemma existsUnique_list {α : Type} [Fintype α] (p : α → Prop) (r : α → α → Prop)
    (irr : ∀ a, ¬ r a a) (tr : ∀ a b c, r a b → r b c → r a c)
    (tot : ∀ a b, p a → p b → a ≠ b → r a b ∨ r b a) :
    ∃! l : List α, l.Pairwise r ∧ ∀ a, a ∈ l ↔ p a := by
  classical
  have : Std.Irrefl r := ⟨irr⟩
  have key : ∀ s : Finset α, (∀ a ∈ s, p a) → ∃ l : List α, l.Pairwise r ∧ ∀ a, a ∈ l ↔ a ∈ s := by
    intro s
    induction s using Finset.strongInduction with
    | H s ih =>
      intro hs
      rcases s.eq_empty_or_nonempty with rfl | hne
      · exact ⟨[], List.Pairwise.nil, by simp⟩
      · obtain ⟨x, hx, hmin⟩ : ∃ x ∈ s, ∀ y ∈ s, ¬ r y x := by
          have : IsTrans α r := ⟨tr⟩
          obtain ⟨x, hx, h⟩ := (Finite.wellFounded_of_trans_of_irrefl r).has_min (s : Set α) hne
          exact ⟨x, hx, h⟩
        obtain ⟨l, hl, hm⟩ := ih (s.erase x) (Finset.erase_ssubset hx)
          fun a ha => hs a (Finset.mem_of_mem_erase ha)
        refine ⟨x :: l, List.pairwise_cons.2 ⟨fun y hy => ?_, hl⟩, fun a => ?_⟩
        · obtain ⟨hyx, hys⟩ := Finset.mem_erase.1 ((hm y).1 hy)
          exact (tot x y (hs x hx) (hs y hys) (Ne.symm hyx)).resolve_right (hmin y hys)
        · rw [List.mem_cons, hm, Finset.mem_erase]
          by_cases h : a = x
          · simp [h, hx]
          · simp [h]
  obtain ⟨l, hl, hm⟩ := key (Finset.univ.filter p) (by simp)
  refine ⟨l, ⟨hl, by simpa using hm⟩, fun l' ⟨hl', hm'⟩ => ?_⟩
  refine List.Perm.eq_of_pairwise (fun a b _ _ h h' => absurd (tr _ _ _ h h') (irr a)) hl' hl ?_
  exact (List.perm_ext_iff_of_nodup hl'.nodup hl.nodup).2 fun a => by
    rw [hm' a, hm a]; simp

/-- Hecke colours with one label each, and the module with one label. -/
abbrev atPoint (n : ℕ) : HeckeActionOperad.{w} :=
  ⟨⟨FinPtd.of n, fun _ => .whole 0 true⟩, MarkedFin.of 0, 1⟩

variable {m n k : ℕ}

/-- The colour `a'` comes before the colour `a`, in the module or in a colour. -/
def Later (f : atPoint.{w} m ⟶ atPoint n) (a a' : Fin m) : Prop :=
  Hom.before f a' a ∨ ∃ b j, (Hom.points f).before b j a' a

/-- The order of the positions in the category of left modules: colours that act later come
first, and the module comes last. -/
def Precedes (f : atPoint.{w} m ⟶ atPoint n) (x y : Fin (m + 1)) : Prop :=
  Fin.lastCases (motive := fun _ => Prop) False
    (fun a => Fin.lastCases (motive := fun _ => Prop) True (fun a' => Later f a a') y) x

lemma precedes_cast (f : atPoint.{w} m ⟶ atPoint n) (a a' : Fin m) :
    Precedes f a.castSucc a'.castSucc ↔ Later f a a' := by
  rw [Precedes, Fin.lastCases_castSucc, Fin.lastCases_castSucc]

lemma precedes_last (f : atPoint.{w} m ⟶ atPoint n) (a : Fin m) :
    Precedes f a.castSucc (Fin.last m) := by
  rw [Precedes, Fin.lastCases_castSucc, Fin.lastCases_last]
  trivial

lemma not_last_precedes (f : atPoint.{w} m ⟶ atPoint n) (y : Fin (m + 1)) :
    ¬ Precedes f (Fin.last m) y := by
  rw [Precedes, Fin.lastCases_last]
  exact id

/-- Where the positions go. -/
noncomputable def go (f : atPoint.{w} m ⟶ atPoint n) : Fin (m + 1) → Option (Fin (n + 1)) :=
  toFinPtd.map f

lemma positionsMap_left {X Y : HeckeActionOperad.{w}} (f : X ⟶ Y) (a : Fin X.points.index.card) :
    positionsMap f (Fin.castAdd _ a) =
      if (Hom.act f a).isSome then some (Fin.natAdd _ (Fin.last _))
        else ((Hom.points f).index a).map (Fin.castAdd _) :=
  Fin.addCases_left _

lemma positionsMap_right {X Y : HeckeActionOperad.{w}} (f : X ⟶ Y) (i : Fin (X.scalars.card + 1)) :
    positionsMap f (Fin.natAdd _ i) =
      (MarkedPos.keepMap (Hom.scalars f) i).map (Fin.natAdd _) :=
  Fin.addCases_right _

lemma go_last (f : atPoint.{w} m ⟶ atPoint n) : go f (Fin.last m) = some (Fin.last n) :=
  (positionsMap_right f (Fin.last 0)).trans rfl

lemma go_cast (f : atPoint.{w} m ⟶ atPoint n) (a : Fin m) :
    go f a.castSucc = if (Hom.act f a).isSome then some (Fin.last n)
      else ((Hom.points f).index a).map Fin.castSucc :=
  positionsMap_left f a

lemma go_eq_last (f : atPoint.{w} m ⟶ atPoint n) (a : Fin m) :
    go f a.castSucc = some (Fin.last n) ↔ (Hom.act f a).isSome := by
  rw [go_cast]
  split_ifs with h
  · exact iff_of_true rfl h
  · refine iff_of_false (fun e => ?_) h
    obtain ⟨b, -, hb⟩ := Option.map_eq_some_iff.1 e
    exact (Fin.castSucc_lt_last b).ne hb

lemma go_eq_cast (f : atPoint.{w} m ⟶ atPoint n) (a : Fin m) (b : Fin n) :
    go f a.castSucc = some b.castSucc ↔ (Hom.points f).index a = some b := by
  rw [go_cast]
  split_ifs with h
  · rw [Hom.index_of_act f a h]
    exact iff_of_false (fun e => (Fin.castSucc_lt_last b).ne' (Option.some_injective _ e))
      fun e => nomatch e
  · exact Option.map_eq_some_iff.trans
      ⟨fun ⟨c, hc, hcb⟩ => hc.trans (congrArg some (Fin.castSucc_injective _ hcb)),
        fun e => ⟨b, e, rfl⟩⟩

lemma later_iff_before (f : atPoint.{w} m ⟶ atPoint n) {a a' : Fin m}
    (h : (Hom.act f a).isSome) : Later f a a' ↔ Hom.before f a' a := by
  refine or_iff_left ?_
  rintro ⟨b, j, hb⟩
  exact not_isSome_act f ((Hom.points f).meets_of_before b j a' a hb).2.2.choose h

lemma later_iff_points (f : atPoint.{w} m ⟶ atPoint n) {a a' : Fin m} {b : Fin n}
    (h : (Hom.points f).index a = some b) (j : Fin 1) :
    Later f a a' ↔ (Hom.points f).before b j a' a := by
  constructor
  · rintro (hb | ⟨c, i, hb⟩)
    · exact absurd (Hom.acting_of_before f a' a hb).2.1 (not_isSome_act f h)
    · have hc := ((Hom.points f).meets_of_before c i a' a hb).2.2.choose
      obtain rfl : c = b := Option.some_injective _ (hc.symm.trans h)
      exact (Subsingleton.elim (α := Fin 1) i j) ▸ hb
  · exact fun hb => Or.inr ⟨b, j, hb⟩

lemma precedes_irrefl (f : atPoint.{w} m ⟶ atPoint n) (x : Fin (m + 1)) : ¬ Precedes f x x := by
  induction x using Fin.lastCases with
  | last => exact not_last_precedes f _
  | cast a =>
    rw [precedes_cast]
    rintro (h | ⟨b, j, h⟩)
    · exact Hom.before_irrefl f a h
    · exact (Hom.points f).before_irrefl b j a h

lemma precedes_trans (f : atPoint.{w} m ⟶ atPoint n) (x y z : Fin (m + 1)) (h : Precedes f x y)
    (h' : Precedes f y z) : Precedes f x z := by
  induction x using Fin.lastCases with
  | last => exact absurd h (not_last_precedes f _)
  | cast a =>
    induction y using Fin.lastCases with
    | last => exact absurd h' (not_last_precedes f _)
    | cast a' =>
      induction z using Fin.lastCases with
      | last => exact precedes_last f a
      | cast a'' =>
        rw [precedes_cast] at h h' ⊢
        rcases h with h | ⟨b, j, h⟩
        · have ha' := (Hom.acting_of_before f a' a h).1.1
          exact Or.inl (Hom.before_trans f _ _ _ ((later_iff_before f ha').1 h') h)
        · have hb := ((Hom.points f).meets_of_before b j a' a h).1.2.choose
          exact Or.inr ⟨b, j, (Hom.points f).before_trans b j _ _ _
            ((later_iff_points f hb j).1 h') h⟩

lemma precedes_total (f : atPoint.{w} m ⟶ atPoint n) (p : Fin (n + 1)) (x y : Fin (m + 1))
    (hx : go f x = some p) (hy : go f y = some p) (hne : x ≠ y) :
    Precedes f x y ∨ Precedes f y x := by
  induction x using Fin.lastCases with
  | last =>
    induction y using Fin.lastCases with
    | last => exact absurd rfl hne
    | cast a' => exact Or.inr (precedes_last f a')
  | cast a =>
    induction y using Fin.lastCases with
    | last => exact Or.inl (precedes_last f a)
    | cast a' =>
      rw [precedes_cast, precedes_cast]
      have hne' : a ≠ a' := fun e => hne (congrArg _ e)
      induction p using Fin.lastCases with
      | last =>
        exact (Hom.before_total f a' a ⟨(go_eq_last f a').1 hy, rfl⟩ ⟨(go_eq_last f a).1 hx, rfl⟩
          hne'.symm).imp Or.inl Or.inl
      | cast b =>
        have hb := (go_eq_cast f a b).1 hx
        have hb' := (go_eq_cast f a' b).1 hy
        exact ((Hom.points f).before_total b (0 : Fin 1) a' a ⟨rfl, hb', (0 : Fin 1), trivial⟩
          ⟨rfl, hb, (0 : Fin 1), trivial⟩ hne'.symm).imp (fun h => Or.inr ⟨b, _, h⟩)
            fun h => Or.inr ⟨b, _, h⟩

/-- The positions over one position, in their order. -/
noncomputable def over (f : atPoint.{w} m ⟶ atPoint n) (p : Fin (n + 1)) : List (Fin (m + 1)) :=
  (existsUnique_list (fun x => go f x = some p) (Precedes f) (precedes_irrefl f)
    (precedes_trans f) (precedes_total f p)).choose

lemma pairwise_over (f : atPoint.{w} m ⟶ atPoint n) (p : Fin (n + 1)) :
    (over f p).Pairwise (Precedes f) :=
  (existsUnique_list (fun x => go f x = some p) (Precedes f) (precedes_irrefl f)
    (precedes_trans f) (precedes_total f p)).choose_spec.1.1

lemma mem_over (f : atPoint.{w} m ⟶ atPoint n) (p : Fin (n + 1)) (x : Fin (m + 1)) :
    x ∈ over f p ↔ go f x = some p :=
  (existsUnique_list (fun x => go f x = some p) (Precedes f) (precedes_irrefl f)
    (precedes_trans f) (precedes_total f p)).choose_spec.1.2 x

lemma eq_over (f : atPoint.{w} m ⟶ atPoint n) (p : Fin (n + 1)) {l : List (Fin (m + 1))}
    (h : l.Pairwise (Precedes f)) (h' : ∀ x, x ∈ l ↔ go f x = some p) : l = over f p :=
  (existsUnique_list (fun x => go f x = some p) (Precedes f) (precedes_irrefl f)
    (precedes_trans f) (precedes_total f p)).unique ⟨h, h'⟩ ⟨pairwise_over f p, mem_over f p⟩

/-- The pair of `LM^⊗` with `n` algebra points and a last module point. -/
abbrev leftModule (n : ℕ) : leftModuleOperad.Pair := .mk (n + 1) {Fin.last n}

/-- A map of Hecke colours at one point as a map of the category of left modules. -/
noncomputable def toLeftModule (f : atPoint.{w} m ⟶ atPoint n) : leftModule m ⟶ leftModule n :=
  ⟨(go f, over f), by
    have : Std.Irrefl (Precedes f) := ⟨precedes_irrefl f⟩
    refine ⟨fun p => (pairwise_over f p).nodup, fun x p => mem_over f p x, ?_, ?_⟩
    · rintro _ rfl p hp
      exact Option.some_injective _ (hp.symm.trans (go_last f))
    · rintro _ rfl
      obtain ⟨l, l', h⟩ := List.append_of_mem ((mem_over f _ _).2 (go_last f))
      have hp := pairwise_over f (Fin.last n)
      rw [h] at hp
      obtain rfl : l' = [] := by
        rcases l' with _ | ⟨y, l'⟩
        · rfl
        · exact absurd ((List.pairwise_append.1 hp).2.1.rel_head_tail List.mem_cons_self)
            (not_last_precedes f y)
      refine ⟨l, Fin.last m, h, rfl, fun x hx e => ?_⟩
      obtain rfl : x = Fin.last m := e
      exact not_last_precedes f _ ((List.pairwise_append.1 hp).2.2 _ hx _ List.mem_cons_self)⟩

/-- Over one position, the order of a composite is that of the first map. -/
lemma precedes_comp (f : atPoint.{w} m ⟶ atPoint n) (g : atPoint.{w} n ⟶ atPoint k)
    {x y : Fin (m + 1)} {q : Fin (n + 1)} {p : Fin (k + 1)} (hx : go f x = some q)
    (hy : go f y = some q) (hq : go g q = some p) (h : Precedes f x y) : Precedes (f ≫ g) x y := by
  induction x using Fin.lastCases with
  | last => exact absurd h (not_last_precedes f _)
  | cast a =>
    induction y using Fin.lastCases with
    | last => exact precedes_last _ a
    | cast a' =>
      rw [precedes_cast] at h ⊢
      induction q using Fin.lastCases with
      | last =>
        have ha := (go_eq_last f a).1 hx
        have ha' := (go_eq_last f a').1 hy
        exact Or.inl ⟨⟨(isSome_compAct f g a').2 (Or.inl ha'), rfl⟩,
          ⟨(isSome_compAct f g a).2 (Or.inl ha), rfl⟩,
          Or.inl ⟨ha', ha, (later_iff_before f ha).1 h⟩⟩
      | cast b =>
        have ha := (go_eq_cast f a b).1 hx
        have ha' := (go_eq_cast f a' b).1 hy
        have hb := (later_iff_points f ha (0 : Fin 1)).1 h
        induction p using Fin.lastCases with
        | last =>
          have hg := (go_eq_last g b).1 hq
          exact Or.inl ⟨⟨(isSome_compAct f g a').2 (Or.inr ⟨b, ha', hg⟩), rfl⟩,
            ⟨(isSome_compAct f g a).2 (Or.inr ⟨b, ha, hg⟩), rfl⟩,
            Or.inr (Or.inr ⟨b, b, ha', ha, Or.inr ⟨rfl, _, hb⟩⟩)⟩
        | cast c =>
          have hc := (go_eq_cast g b c).1 hq
          exact Or.inr ⟨c, (0 : Fin 1), ⟨rfl, FactorisationOperad.comp_eq_some ha' hc, (0 : Fin 1),
            trivial⟩, ⟨rfl, FactorisationOperad.comp_eq_some ha hc, (0 : Fin 1), trivial⟩,
            Or.inl ⟨b, hc, (0 : Fin 1), ha', ha, trivial, hb⟩⟩

/-- Over two positions, the order of a composite is that of the second map. -/
lemma precedes_comp_of_precedes (f : atPoint.{w} m ⟶ atPoint n) (g : atPoint.{w} n ⟶ atPoint k)
    {x y : Fin (m + 1)} {q q' : Fin (n + 1)} {p : Fin (k + 1)} (hx : go f x = some q)
    (hy : go f y = some q') (hq : go g q = some p) (hq' : go g q' = some p)
    (h : Precedes g q q') : Precedes (f ≫ g) x y := by
  induction q using Fin.lastCases with
  | last => exact absurd h (not_last_precedes g _)
  | cast b =>
    induction x using Fin.lastCases with
    | last =>
      exact absurd (Option.some_injective _ (hx.symm.trans (go_last f))) (Fin.castSucc_lt_last b).ne
    | cast a =>
      induction y using Fin.lastCases with
      | last => exact precedes_last _ a
      | cast a' =>
        rw [precedes_cast]
        have ha := (go_eq_cast f a b).1 hx
        induction q' using Fin.lastCases with
        | last =>
          have ha' := (go_eq_last f a').1 hy
          obtain rfl : p = Fin.last k := Option.some_injective _ (hq'.symm.trans (go_last g))
          have hg := (go_eq_last g b).1 hq
          exact Or.inl ⟨⟨(isSome_compAct f g a').2 (Or.inl ha'), rfl⟩,
            ⟨(isSome_compAct f g a).2 (Or.inr ⟨b, ha, hg⟩), rfl⟩,
            Or.inr (Or.inl ⟨ha', not_isSome_act f ha⟩)⟩
        | cast b' =>
          have ha' := (go_eq_cast f a' b').1 hy
          rw [precedes_cast] at h
          induction p using Fin.lastCases with
          | last =>
            have hg := (go_eq_last g b).1 hq
            have hg' := (go_eq_last g b').1 hq'
            exact Or.inl ⟨⟨(isSome_compAct f g a').2 (Or.inr ⟨b', ha', hg'⟩), rfl⟩,
              ⟨(isSome_compAct f g a).2 (Or.inr ⟨b, ha, hg⟩), rfl⟩,
              Or.inr (Or.inr ⟨b', b, ha', ha, Or.inl ((later_iff_before g hg).1 h)⟩)⟩
          | cast c =>
            have hc := (go_eq_cast g b c).1 hq
            have hc' := (go_eq_cast g b' c).1 hq'
            exact Or.inr ⟨c, (0 : Fin 1), ⟨rfl, FactorisationOperad.comp_eq_some ha' hc',
              (0 : Fin 1), trivial⟩, ⟨rfl, FactorisationOperad.comp_eq_some ha hc, (0 : Fin 1),
              trivial⟩, Or.inr ⟨b', b, ha', ha, (later_iff_points g hc _).1 h⟩⟩

lemma toLeftModule_id (n : ℕ) : toLeftModule (𝟙 (atPoint.{w} n)) = 𝟙 (leftModule n) := by
  have hgo : go (𝟙 (atPoint.{w} n)) = some := toFinPtd.map_id (atPoint.{w} n)
  refine leftModuleOperad.Pair.Hom.ext hgo (funext fun p => (eq_over _ p
    (List.pairwise_singleton _ p) fun x => ?_).symm)
  rw [hgo, List.mem_singleton, Option.some_inj]

lemma toLeftModule_comp (f : atPoint.{w} m ⟶ atPoint n) (g : atPoint.{w} n ⟶ atPoint k) :
    toLeftModule (f ≫ g) = toLeftModule f ≫ toLeftModule g := by
  have hgo : go (f ≫ g) = fun x => (go f x).bind (go g) := toFinPtd.map_comp f g
  refine leftModuleOperad.Pair.Hom.ext hgo (funext fun p => (eq_over _ p
    (List.pairwise_flatMap.2 ⟨fun q hq => ?_, ?_⟩) fun x => ?_).symm)
  · have hq := (mem_over g p q).1 hq
    exact (pairwise_over f q).imp_of_mem fun hx hy h =>
      precedes_comp f g ((mem_over f q _).1 hx) ((mem_over f q _).1 hy) hq h
  · exact (pairwise_over g p).imp_of_mem fun hq hq' h x hx y hy =>
      precedes_comp_of_precedes f g ((mem_over f _ _).1 hx) ((mem_over f _ _).1 hy)
        ((mem_over g p _).1 hq) ((mem_over g p _).1 hq') h
  · rw [hgo, List.mem_flatMap]
    refine Iff.trans ?_ Option.bind_eq_some_iff.symm
    exact ⟨fun ⟨q, hq, hx⟩ => ⟨q, (mem_over f q x).1 hx, (mem_over g p q).1 hq⟩,
      fun ⟨q, hx, hq⟩ => ⟨q, (mem_over g p q).2 hq, (mem_over f q x).2 hx⟩⟩

/-- Two orders with the same lists agree over each position. -/
lemma precedes_of_over_eq {f f' : atPoint.{w} m ⟶ atPoint n} (h : over f = over f')
    {p : Fin (n + 1)} {x y : Fin (m + 1)} (hx : go f x = some p) (hy : go f y = some p)
    (hxy : Precedes f x y) : Precedes f' x y := by
  have hl := pairwise_over f' p
  rw [← h] at hl
  let S : Fin (m + 1) → Fin (m + 1) → Prop := fun x y =>
    (Precedes f x y ∧ Precedes f' x y) ∨ (Precedes f y x ∧ Precedes f' y x)
  have : Std.Symm S := ⟨fun _ _ => Or.symm⟩
  have hS : (over f p).Pairwise S := ((pairwise_over f p).and hl).imp Or.inl
  have hne : x ≠ y := fun e => precedes_irrefl f y (e ▸ hxy)
  rcases hS.forall ((mem_over f p x).2 hx) ((mem_over f p y).2 hy) hne with h | h
  · exact h.2
  · exact absurd (precedes_trans f _ _ _ hxy h.1) (precedes_irrefl f x)

lemma before_of_toLeftModule_eq {f f' : atPoint.{w} m ⟶ atPoint n}
    (h : toLeftModule f = toLeftModule f') {a a' : Fin m} (hb : Hom.before f a' a) :
    Hom.before f' a' a := by
  have hgo : go f = go f' := congrArg leftModuleOperad.Pair.Hom.map h
  have ha := (Hom.acting_of_before f a' a hb).2.1
  have ha' := (Hom.acting_of_before f a' a hb).1.1
  refine (later_iff_before f' ((go_eq_last f' a).1 (hgo ▸ (go_eq_last f a).2 ha))).1 ?_
  exact (precedes_cast f' a a').1 (precedes_of_over_eq (congrArg leftModuleOperad.Pair.Hom.fibre h)
    ((go_eq_last f a).2 ha) ((go_eq_last f a').2 ha') ((precedes_cast f a a').2 (Or.inl hb)))

lemma points_before_of_toLeftModule_eq {f f' : atPoint.{w} m ⟶ atPoint n}
    (h : toLeftModule f = toLeftModule f') {a a' : Fin m} {b : Fin n} {j : Fin 1}
    (hb : (Hom.points f).before b j a' a) : (Hom.points f').before b j a' a := by
  have hgo : go f = go f' := congrArg leftModuleOperad.Pair.Hom.map h
  obtain ⟨⟨-, ha', -⟩, -, ha, -⟩ := (Hom.points f).meets_of_before b j a' a hb
  refine (later_iff_points f' ((go_eq_cast f' a b).1 (hgo ▸ (go_eq_cast f a b).2 ha)) j).1 ?_
  exact (precedes_cast f' a a').1 (precedes_of_over_eq (congrArg leftModuleOperad.Pair.Hom.fibre h)
    ((go_eq_cast f a b).2 ha) ((go_eq_cast f a' b).2 ha')
    ((precedes_cast f a a').2 (Or.inr ⟨b, j, hb⟩)))

lemma toLeftModule_injective :
    Function.Injective (toLeftModule : (atPoint.{w} m ⟶ atPoint n) → _) := by
  intro f f' h
  have hgo : go f = go f' := congrArg leftModuleOperad.Pair.Hom.map h
  refine Hom.ext_of (FactorisationOperad.Hom.ext_of (funext fun a => Option.ext fun b => ?_)
    (fun _ _ _ _ _ => Subsingleton.elim (α := Fin 1) _ _)
    fun _ _ _ _ => ⟨points_before_of_toLeftModule_eq h, points_before_of_toLeftModule_eq h.symm⟩)
    (funext fun i => Fin.elim0 i) (fun a => ?_) (funext fun _ => Subsingleton.elim (α := Fin 1) _ _)
    fun _ _ => ⟨before_of_toLeftModule_eq h, before_of_toLeftModule_eq h.symm⟩
  · exact (go_eq_cast f a b).symm.trans (hgo.symm ▸ go_eq_cast f' a b)
  · have hs : (Hom.act f a).isSome ↔ (Hom.act f' a).isSome :=
      (go_eq_last f a).symm.trans (hgo.symm ▸ go_eq_last f' a)
    rcases h₁ : Hom.act f a with _ | l <;> rcases h₂ : Hom.act f' a with _ | l' <;>
      rw [h₁, h₂] at hs
    · exact absurd (hs.2 rfl) Bool.false_ne_true
    · exact absurd (hs.1 rfl) Bool.false_ne_true
    · exact congrArg some (funext fun _ => Subsingleton.elim (α := Fin 1) _ _)

/-- An entry comes before another one in a list. -/
def Before (l : List (Fin (m + 1))) (x y : Fin (m + 1)) : Prop :=
  x ∈ l ∧ y ∈ l ∧ l.idxOf x < l.idxOf y

lemma before_total {l : List (Fin (m + 1))} {x y : Fin (m + 1)} (hx : x ∈ l) (hy : y ∈ l)
    (h : x ≠ y) : Before l x y ∨ Before l y x :=
  (lt_or_gt_of_ne fun e => h ((List.idxOf_inj hx).1 e)).imp (fun h => ⟨hx, hy, h⟩)
    fun h => ⟨hy, hx, h⟩

lemma pairwise_before {l : List (Fin (m + 1))} (h : l.Nodup) : l.Pairwise (Before l) :=
  List.pairwise_iff_getElem.2 fun i j hi hj hij =>
    ⟨List.getElem_mem hi, List.getElem_mem hj, by rwa [h.idxOf_getElem, h.idxOf_getElem]⟩

open leftModuleOperad.Pair in
lemma map_last (g : leftModule m ⟶ leftModule n) : Hom.map g (Fin.last m) = some (Fin.last n) := by
  obtain ⟨l, s, h, rfl, -⟩ := Hom.exists_fibre_eq g (j := Fin.last n) rfl
  exact (Hom.mem_fibre g _ _).1 (h ▸ List.mem_append_right l List.mem_cons_self)

/-- The position of the factorisation part to which a map of left modules sends a position. -/
def pointOf (g : leftModule m ⟶ leftModule n) (a : Fin m) : Option (Fin n) :=
  (leftModuleOperad.Pair.Hom.map g a.castSucc).bind (Fin.lastCases none some)

lemma pointOf_eq_some (g : leftModule m ⟶ leftModule n) (a : Fin m) (b : Fin n) :
    pointOf g a = some b ↔ a.castSucc ∈ leftModuleOperad.Pair.Hom.fibre g b.castSucc := by
  rw [leftModuleOperad.Pair.Hom.mem_fibre, pointOf]
  rcases leftModuleOperad.Pair.Hom.map g a.castSucc with _ | p
  · exact iff_of_false (fun h => nomatch h) fun h => nomatch h
  · rw [Option.bind_some]
    induction p using Fin.lastCases with
    | last =>
      rw [Fin.lastCases_last]
      exact iff_of_false (fun h => nomatch h)
        fun h => (Fin.castSucc_lt_last b).ne' (Option.some_injective _ h)
    | cast c =>
      rw [Fin.lastCases_castSucc]
      exact ⟨fun h => congrArg _ (congrArg Fin.castSucc (Option.some_injective _ h)),
        fun h => congrArg some (Fin.castSucc_injective _ (Option.some_injective _ h))⟩

/-- A point that is sent to the module acts. -/
def actOf (g : leftModule m ⟶ leftModule n) (a : Fin m) : Option (Fin 1 → Fin 1) :=
  if leftModuleOperad.Pair.Hom.map g a.castSucc = some (Fin.last n) then some id else none

lemma isSome_actOf (g : leftModule m ⟶ leftModule n) (a : Fin m) :
    (actOf g a).isSome ↔ a.castSucc ∈ leftModuleOperad.Pair.Hom.fibre g (Fin.last n) := by
  rw [leftModuleOperad.Pair.Hom.mem_fibre, actOf]
  split_ifs with h
  · exact iff_of_true rfl h
  · exact iff_of_false Bool.false_ne_true h

lemma fibre_disjoint (g : leftModule m ⟶ leftModule n) {p q : Fin (n + 1)} {x : Fin (m + 1)}
    (h : x ∈ leftModuleOperad.Pair.Hom.fibre g p) (h' : x ∈ leftModuleOperad.Pair.Hom.fibre g q) :
    p = q :=
  Option.some_injective _ (((leftModuleOperad.Pair.Hom.mem_fibre g x p).1 h).symm.trans
    ((leftModuleOperad.Pair.Hom.mem_fibre g x q).1 h'))

/-- A map of left modules without nullary operations as a map of Hecke colours at one point. -/
def ofLeftModule (g : leftModule m ⟶ leftModule n)
    (hg : ∀ b : Fin n, leftModuleOperad.Pair.Hom.fibre g b.castSucc ≠ []) :
    atPoint.{w} m ⟶ atPoint n where
  points :=
    { index := pointOf g
      label := fun _ _ _ _ => (0 : Fin 1)
      reflects := fun _ _ _ _ _ _ => trivial
      isHecke_eq_false := fun _ _ _ h => nomatch h
      exists_eq_label := fun (b : Fin n) _ j => by
        obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ (hg b)
        induction x using Fin.lastCases with
        | last =>
          have := ((leftModuleOperad.Pair.Hom.mem_fibre g _ _).1 hx).symm.trans (map_last g)
          exact absurd (Option.some_injective _ this) (Fin.castSucc_lt_last b).ne
        | cast a =>
          exact ⟨a, (pointOf_eq_some g a b).2 hx, (0 : Fin 1), rfl,
            Subsingleton.elim (α := Fin 1) _ _⟩
      before := fun (b : Fin n) _ (a : Fin m) (a' : Fin m) =>
        Before (leftModuleOperad.Pair.Hom.fibre g b.castSucc) a'.castSucc a.castSucc
      before_congr := fun _ _ _ _ => rfl
      meets_of_before := fun b _ a a' h =>
        ⟨⟨rfl, (pointOf_eq_some g a b).2 h.2.1, (0 : Fin 1), trivial⟩,
          rfl, (pointOf_eq_some g a' b).2 h.1, (0 : Fin 1), trivial⟩
      acyclic := fun a h => by
        have key : ∀ x y : Fin m, Relation.TransGen (fun a a' : Fin m => ∃ (b : Fin n) (_ : Fin 1),
            Before (leftModuleOperad.Pair.Hom.fibre g b.castSucc) a'.castSucc a.castSucc) x y →
            ∃ b : Fin n,
              Before (leftModuleOperad.Pair.Hom.fibre g b.castSucc) y.castSucc x.castSucc := by
          intro x y h
          induction h with
          | single h => exact ⟨h.choose, h.choose_spec.choose_spec⟩
          | tail _ h ih =>
            obtain ⟨b, hb⟩ := ih
            obtain ⟨c, -, hc⟩ := h
            obtain rfl : b = c := Fin.castSucc_injective _ (fibre_disjoint g hb.1 hc.2.1)
            exact ⟨b, hc.1, hb.2.1, hc.2.2.trans hb.2.2⟩
        obtain ⟨b, hb⟩ := key a a h
        exact lt_irrefl _ hb.2.2
      before_trans := fun _ _ _ _ _ h h' => ⟨h'.1, h.2.1, h'.2.2.trans h.2.2⟩
      before_total := fun b _ a a' ha ha' hne =>
        before_total ((pointOf_eq_some g a' b).1 ha'.2.choose)
          ((pointOf_eq_some g a b).1 ha.2.choose) fun e => hne (Fin.castSucc_injective _ e).symm }
  scalars := fun i => Fin.elim0 i
  act := actOf g
  index_of_act (a : Fin m) h := by
    change pointOf g a = none
    rcases hp : pointOf g a with _ | b
    · rfl
    · exact absurd (fibre_disjoint g ((pointOf_eq_some g a b).1 hp) ((isSome_actOf g a).1 h))
        (Fin.castSucc_lt_last b).ne
  cluster_of_act _ _ _ _ := trivial
  label := id
  before (a : Fin m) (a' : Fin m) :=
    Before (leftModuleOperad.Pair.Hom.fibre g (Fin.last n)) a'.castSucc a.castSucc
  acting_of_before a a' h := ⟨⟨(isSome_actOf g a).2 h.2.1, rfl⟩, (isSome_actOf g a').2 h.1, rfl⟩
  before_irrefl _ h := lt_irrefl _ h.2.2
  before_trans _ _ _ h h' := ⟨h'.1, h.2.1, h'.2.2.trans h.2.2⟩
  before_total a a' ha ha' hne :=
    before_total ((isSome_actOf g a').1 ha'.1) ((isSome_actOf g a).1 ha.1)
      fun e => hne (Fin.castSucc_injective _ e).symm

lemma go_ofLeftModule (g : leftModule m ⟶ leftModule n)
    (hg : ∀ b : Fin n, leftModuleOperad.Pair.Hom.fibre g b.castSucc ≠ []) :
    go (ofLeftModule.{w} g hg) = leftModuleOperad.Pair.Hom.map g := by
  funext x
  induction x using Fin.lastCases with
  | last => exact (go_last _).trans (map_last g).symm
  | cast a =>
    refine Option.ext fun p => ?_
    induction p using Fin.lastCases with
    | last =>
      exact (go_eq_last _ a).trans ((isSome_actOf g a).trans
        (leftModuleOperad.Pair.Hom.mem_fibre g _ _))
    | cast b =>
      exact (go_eq_cast _ a b).trans ((pointOf_eq_some g a b).trans
        (leftModuleOperad.Pair.Hom.mem_fibre g _ _))

lemma toLeftModule_ofLeftModule (g : leftModule m ⟶ leftModule n)
    (hg : ∀ b : Fin n, leftModuleOperad.Pair.Hom.fibre g b.castSucc ≠ []) :
    toLeftModule (ofLeftModule.{w} g hg) = g := by
  have hgo := go_ofLeftModule.{w} g hg
  refine leftModuleOperad.Pair.Hom.ext hgo (funext fun p => (eq_over _ p ?_ fun x => ?_).symm)
  · refine (pairwise_before (leftModuleOperad.Pair.Hom.nodup_fibre g p)).imp fun {x y} h => ?_
    induction x using Fin.lastCases with
    | last =>
      obtain rfl : p = Fin.last n := Option.some_injective _
        (((leftModuleOperad.Pair.Hom.mem_fibre g _ _).1 h.1).symm.trans (map_last g))
      obtain ⟨l, s, hl, rfl, hn⟩ :=
        leftModuleOperad.Pair.Hom.exists_fibre_eq g (j := Fin.last n) rfl
      obtain ⟨-, hy, hlt⟩ := h
      have hlen := List.idxOf_lt_length_of_mem hy
      rw [hl, List.idxOf_append_of_notMem fun hm => hn _ hm rfl] at hlt
      rw [hl, List.length_append] at hlen
      simp only [List.idxOf_cons_self, List.length_singleton] at hlt hlen
      omega
    | cast a =>
      induction y using Fin.lastCases with
      | last => exact precedes_last _ a
      | cast a' =>
        rw [precedes_cast]
        induction p using Fin.lastCases with
        | last => exact Or.inl h
        | cast b => exact Or.inr ⟨b, (0 : Fin 1), h⟩
  · rw [hgo, leftModuleOperad.Pair.Hom.mem_fibre]

lemma before_iff_sublist_over (f : atPoint.{w} m ⟶ atPoint n) (a a' : Fin m) :
    Hom.before f a a' ↔ [a'.castSucc, a.castSucc].Sublist (over f (Fin.last n)) := by
  have hl {x y} (h : [x, y].Sublist (over f (Fin.last n))) : Precedes f x y :=
    List.pairwise_iff_forall_sublist.1 (pairwise_over f (Fin.last n)) h
  constructor
  · intro h
    obtain ⟨⟨ha, -⟩, ha', -⟩ := Hom.acting_of_before f a a' h
    let S : Fin (m + 1) → Fin (m + 1) → Prop := fun x y =>
      [x, y].Sublist (over f (Fin.last n)) ∨ [y, x].Sublist (over f (Fin.last n))
    have : Std.Symm S := ⟨fun _ _ => Or.symm⟩
    have hS : (over f (Fin.last n)).Pairwise S :=
      List.pairwise_iff_forall_sublist.2 fun h => Or.inl h
    refine (hS.forall ((mem_over f _ _).2 ((go_eq_last f a').2 ha'))
      ((mem_over f _ _).2 ((go_eq_last f a).2 ha)) fun e => ?_).resolve_right fun h' => ?_
    · obtain rfl := Fin.castSucc_injective _ e
      exact Hom.before_irrefl f _ h
    · exact Hom.before_irrefl f _ (Hom.before_trans f _ _ _ h
        ((later_iff_before f ha).1 ((precedes_cast f a a').1 (hl h'))))
  · intro h
    exact (later_iff_before f ((go_eq_last f a').1 ((mem_over f _ _).1
      (h.subset List.mem_cons_self)))).1 ((precedes_cast f a' a).1 (hl h))

/-! ### The functor -/

/-- Hecke actions at one point as a subcategory of the category of left modules. -/
noncomputable def leftModules :
    InducedCategory HeckeActionOperad.{w} atPoint ⥤ leftModuleOperad.Pair where
  obj := leftModule
  map f := toLeftModule f.hom
  map_id := toLeftModule_id
  map_comp f g := toLeftModule_comp f.hom g.hom

instance faithful_leftModules : leftModules.{w}.Faithful :=
  ⟨fun h => InducedCategory.hom_ext (toLeftModule_injective h)⟩

/-- The maps of left modules in the subcategory are those without nullary operations. -/
theorem exists_map_eq_iff {m n : InducedCategory HeckeActionOperad.{w} atPoint}
    (g : leftModules.{w}.obj m ⟶ leftModules.{w}.obj n) :
    (∃ f, leftModules.{w}.map f = g) ↔
      ∀ j ∉ (leftModules.{w}.obj n).2, leftModuleOperad.Pair.Hom.fibre g j ≠ [] := by
  constructor
  · rintro ⟨f, rfl⟩ j hj
    induction j using Fin.lastCases with
    | last => exact absurd rfl hj
    | cast b =>
      obtain ⟨a, h, -⟩ := (Hom.points f.hom).exists_eq_label b rfl (0 : Fin 1)
      exact List.ne_nil_of_mem
        ((mem_over f.hom b.castSucc (Fin.castSucc a)).2 ((go_eq_cast f.hom a b).2 h))
  · intro h
    have hg (b : Fin n) : leftModuleOperad.Pair.Hom.fibre g b.castSucc ≠ [] :=
      h _ (Fin.castSucc_lt_last b).ne
    exact ⟨InducedCategory.homMk (ofLeftModule g hg), toLeftModule_ofLeftModule g hg⟩

/-- One colour acts before another exactly when it is nearer to the module. -/
theorem before_iff_sublist {m n : InducedCategory HeckeActionOperad.{w} atPoint} (f : m ⟶ n)
    (a a' : Fin m) : f.hom.before a a' ↔ ∀ j ∈ (leftModules.{w}.obj n).2, [a'.val, a.val].Sublist
      ((leftModuleOperad.Pair.Hom.fibre (leftModules.{w}.map f) j).map Fin.val) := by
  refine (before_iff_sublist_over f.hom a a').trans ⟨?_, fun h => ?_⟩
  · rintro h _ rfl
    exact h.map Fin.val
  · obtain ⟨l, hl, e⟩ := List.sublist_map_iff.1 (h _ rfl)
    exact (List.map_injective_iff.2 Fin.val_injective e : [a'.castSucc, a.castSucc] = l) ▸ hl

end LanglandsTheory.HeckeActions.LeftModules
