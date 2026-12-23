import Canon.AlgebraicTopology.Quasicategory.SymmetricMonoidal.Basic
import Canon.LanglandsStatement.SatakeFunctor.FactorisationOperad
import Canon.Lemmas.List.PairSublist

/-!
# The associative operad inside the factorisation operad

Colours of Hecke kind with one label have the operations of the associative operad, except that
without inputs.  So tuples of such colours have as maps the maps of `Assoc^⊗` without empty fibre,
where the inputs over an output are ordered as in the fibre.

## Main results

* `LanglandsTheory.FactorisationOperad.ofAssoc`: the map of single labels of a map of `Assoc^⊗`.
* `LanglandsTheory.FactorisationOperad.ofAssoc_injective`,
  `LanglandsTheory.FactorisationOperad.exists_ofAssoc_eq`: every map of single labels is that of
  exactly one map of `Assoc^⊗`.
* `LanglandsTheory.FactorisationOperad.ofAssoc_comp`: composites correspond.
-/

universe w

open CategoryTheory InfinityCat
open LanglandsStatement.FactorisationOperad (Hom Meets comp_eq_some)

namespace LanglandsTheory.FactorisationOperad

/-- The tuple of `n` colours of Hecke kind with one label each. -/
def singleLabels (n : ℕ) : LanglandsStatement.FactorisationOperad.{w} where
  index := FinPtd.of n
  colour _ := .whole 0 true

variable {l m n : ℕ}

/-- The map of single labels of a map of `Assoc^⊗` without empty fibre: the inputs over an output
are convolved in the order of the fibre. -/
def ofAssoc (f : Ass.Hom m n) (hf : ∀ b, f.fibre b ≠ []) :
    Hom (singleLabels.{w} m) (singleLabels n) where
  index a := f.toFinPointed.hom.toFun (some a)
  label _ _ _ _ := (0 : Fin 1)
  reflects _ _ _ _ _ _ := trivial
  isHecke_eq_false _ _ _ h := nomatch h
  exists_eq_label b _ _ := by
    obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ (hf b)
    exact ⟨a, (f.mem_fibre a b).1 ha, (0 : Fin 1), rfl, Subsingleton.elim (α := Fin 1) _ _⟩
  before b _ a a' := [a, a'].Sublist (f.fibre b)
  before_congr _ _ _ _ := rfl
  meets_of_before b _ a a' h :=
    ⟨⟨rfl, (f.mem_fibre a b).1 (List.left_mem_of_pair_sublist h), (0 : Fin 1), trivial⟩,
      rfl, (f.mem_fibre a' b).1 (List.right_mem_of_pair_sublist h), (0 : Fin 1), trivial⟩
  acyclic a h := by
    have key : ∀ x y, Relation.TransGen (fun a a' : Fin m => ∃ (b : Fin n) (_ : Fin 1),
        [a, a'].Sublist (f.fibre b)) x y → ∃ b, [x, y].Sublist (f.fibre b) := by
      intro x y h
      induction h with
      | single h => obtain ⟨b, -, h⟩ := h; exact ⟨b, h⟩
      | tail _ h ih =>
        obtain ⟨b, ih⟩ := ih
        obtain ⟨b', -, h⟩ := h
        obtain rfl : b = b' := Option.some_injective _
          (((f.mem_fibre _ b).1 (List.right_mem_of_pair_sublist ih)).symm.trans
            ((f.mem_fibre _ b').1 (List.left_mem_of_pair_sublist h)))
        exact ⟨b, List.pair_sublist_trans (f.nodup b) ih h⟩
    obtain ⟨b, hb⟩ := key a a h
    exact List.nodup_iff_sublist.1 (f.nodup b) a hb
  before_trans b _ _ _ _ := List.pair_sublist_trans (f.nodup b)
  before_total b _ a a' h h' hne :=
    List.pair_sublist_total ((f.mem_fibre a b).2 h.2.1) ((f.mem_fibre a' b).2 h'.2.1) hne

/-- A map of `Assoc^⊗` is determined by its map of single labels. -/
lemma ofAssoc_injective {f g : Ass.Hom m n} {hf : ∀ b, f.fibre b ≠ []}
    {hg : ∀ b, g.fibre b ≠ []} (h : ofAssoc.{w} f hf = ofAssoc g hg) : f = g := by
  have hi : ∀ a : Fin m,
      f.toFinPointed.hom.toFun (some a) = g.toFinPointed.hom.toFun (some a) :=
    congrFun (congrArg Hom.index h)
  have hb : ∀ (b : Fin n) (a a' : Fin m), [a, a'].Sublist (f.fibre b) →
      [a, a'].Sublist (g.fibre b) := fun b a a' =>
    (congrArg (fun k : Hom (singleLabels.{w} m) (singleLabels n) =>
      k.before b (0 : Fin 1) a a') h).mp
  refine Ass.Hom.ext (InducedCategory.hom_ext (Pointed.Hom.ext (funext fun x => ?_)))
    (funext fun b => List.eq_of_pair_sublist (f.nodup b) (g.nodup b) (fun a => ?_) (hb b))
  · cases x with
    | none => exact f.toFinPointed.hom.map_point.trans g.toFinPointed.hom.map_point.symm
    | some a => exact hi a
  · rw [f.mem_fibre, g.mem_fibre, hi]

/-- Every map of single labels of Hecke kind is that of a map of `Assoc^⊗`. -/
lemma exists_ofAssoc_eq (f : Hom (singleLabels.{w} m) (singleLabels n)) :
    ∃ (g : Ass.Hom m n) (hg : ∀ b, g.fibre b ≠ []), ofAssoc.{w} g hg = f := by
  have hm : ∀ {b : Fin n} {a : Fin m}, f.index a = some b →
      Meets f.index f.label b (0 : Fin 1) a := fun h => ⟨rfl, h, (0 : Fin 1), trivial⟩
  choose l hl hl' hl'' using fun b : Fin n =>
    List.exists_pair_sublist_iff (P := fun a => f.index a = some b) (r := f.before b (0 : Fin 1))
      (fun a a' h => ⟨(f.meets_of_before b _ a a' h).1.2.1, (f.meets_of_before b _ a a' h).2.2.1⟩)
      (f.before_irrefl b _) (f.before_trans b _)
      fun a a' h h' => f.before_total b _ a a' (hm h) (hm h')
  refine ⟨⟨FinPointed.ofPartial f.index, l, hl, fun a b => hl' b a⟩, fun b => ?_, ?_⟩
  · obtain ⟨a, h, -⟩ := f.exists_eq_label b rfl (0 : Fin 1)
    exact List.ne_nil_of_mem ((hl' b a).2 h)
  · exact Hom.ext_of rfl (fun _ _ _ _ _ => Subsingleton.elim (α := Fin 1) _ _) fun b j a a' => by
      obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      exact hl'' b a a'

/-- The map of single labels of a composite of `Assoc^⊗` is the composite of those maps. -/
lemma ofAssoc_comp {f : Ass.Hom l m} {g : Ass.Hom m n} (hf : ∀ b, f.fibre b ≠ [])
    (hg : ∀ c, g.fibre c ≠ []) (h : ∀ c, Ass.Hom.fibre (Assoc.category.comp f g) c ≠ []) :
    ofAssoc.{w} (Assoc.category.comp f g) h = (ofAssoc f hf).comp (ofAssoc g hg) := by
  refine Hom.ext_of (funext fun a => ?_) (fun _ _ _ _ _ => Subsingleton.elim (α := Fin 1) _ _)
    fun c j a a' => ?_
  · change g.toFinPointed.hom.toFun (f.toFinPointed.hom.toFun (some a)) =
      (f.toFinPointed.hom.toFun (some a)).bind fun b => g.toFinPointed.hom.toFun (some b)
    cases f.toFinPointed.hom.toFun (some a) with
    | none => exact g.toFinPointed.hom.map_point
    | some b => rfl
  have hf' : ∀ {a b}, a ∈ f.fibre b → (ofAssoc.{w} f hf).index a = some b :=
    fun {a b} => (f.mem_fibre a b).1
  have hg' : ∀ {b c}, b ∈ g.fibre c → (ofAssoc.{w} g hg).index b = some c :=
    fun {b c} => (g.mem_fibre b c).1
  refine (List.pair_sublist_flatMap (s := g.fibre c) (f := f.fibre)).trans ⟨?_, ?_⟩
  · rintro (⟨b, hb, h⟩ | ⟨b, b', h, ha, ha'⟩)
    · have ha := hf' (List.left_mem_of_pair_sublist h)
      have ha' := hf' (List.right_mem_of_pair_sublist h)
      exact ⟨⟨rfl, comp_eq_some ha (hg' hb), (0 : Fin 1), trivial⟩,
        ⟨rfl, comp_eq_some ha' (hg' hb), (0 : Fin 1), trivial⟩,
        Or.inl ⟨b, hg' hb, (0 : Fin 1), ha, ha', trivial, h⟩⟩
    · exact ⟨⟨rfl, comp_eq_some (hf' ha) (hg' (List.left_mem_of_pair_sublist h)), (0 : Fin 1),
          trivial⟩,
        ⟨rfl, comp_eq_some (hf' ha') (hg' (List.right_mem_of_pair_sublist h)), (0 : Fin 1),
          trivial⟩,
        Or.inr ⟨b, b', hf' ha, hf' ha', h⟩⟩
  · rintro ⟨-, -, ⟨b, hb, i, -, -, -, h⟩ | ⟨b, b', ha, ha', h⟩⟩
    · exact Or.inl ⟨b, (g.mem_fibre _ _).2 hb, h⟩
    · exact Or.inr ⟨b, b', h, (f.mem_fibre _ _).2 ha, (f.mem_fibre _ _).2 ha'⟩

end LanglandsTheory.FactorisationOperad
