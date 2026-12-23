/-
Hubs with other names of their ends.
-/
import Canon.Lemmas.FurtherNotions.RTDefect.Hubs.Attach

/-!
# Renamed hubs

The ends of a hub can have other names, and ends of edges in regions can be left out.  Joins and
states remain the same.

## Main definitions

* `FurtherNotions.RTDefect.Hub.rename f g F`: the hub `F` with other names of its ends.

## Main results

* `FurtherNotions.RTDefect.Hub.joinSteps_rename`: joins of renamed hubs.
* `FurtherNotions.RTDefect.Hub.nonempty_linearEquiv_rename`: the states of a renamed hub.
-/

open CategoryTheory MonoidalCategory MonObj TensorCat DefectTQFT.RTDefect FurtherTheory.RTDefect

noncomputable section

universe v u w

namespace FurtherNotions.RTDefect.Hub

variable {B : Type u} [Category.{v} B] [MonoidalCategory B] {D D' : Type*} {W : Type w}
  {A : W → B} {θ : 𝟭 B ≅ 𝟭 B}

/-- The hub `F` with the names `f` of its ends, which had the names `g` before.  Ends without a new
name are left out. -/
def rename (f : D' → Option D) (g : D → D') (F : Hub D' A) : Hub D A where
  obj := F.obj
  ends := F.ends.filterMap f
  act x := F.act (g x)

section Names

variable {f : D' → Option D} {g : D → D'} (hfg : ∀ y x, f y = some x → g x = y)

include hfg

/-- The new names are those of some of the ends, in the same order. -/
theorem map_filterMap_sublist (l : List D') : ((l.filterMap f).map g).Sublist l := by
  induction l with
  | nil => exact .slnil
  | cons y l ih =>
    cases h : f y with
    | none => rw [List.filterMap_cons_none h]; exact ih.cons y
    | some x => rw [List.filterMap_cons_some h, List.map_cons, hfg y x h]; exact ih.cons_cons y

theorem mem_of_mem_filterMap {l : List D'} {x : D} (hx : x ∈ l.filterMap f) : g x ∈ l :=
  (map_filterMap_sublist hfg l).subset (List.mem_map_of_mem hx)

/-- A hub with other names can be read from other ends on. -/
theorem IsTurned.rename {F G : Hub D' A} (h : F.IsTurned θ G) :
    (F.rename f g).IsTurned θ (G.rename f g) := by
  obtain ⟨l, l', hF, hG, e, he, he'⟩ := h
  exact ⟨l.filterMap f, l'.filterMap f, (congrArg _ hF).trans List.filterMap_append,
    (congrArg _ hG).trans List.filterMap_append, e,
    fun x hx => he _ (mem_of_mem_filterMap hfg hx), fun x hx => he' _ (mem_of_mem_filterMap hfg hx)⟩

/-- The names of the ends can be changed before or after a join. -/
theorem IsTurned.rename_join [BraidedCategory B] (F G : Hub D' A) :
    ((F.join G).rename f g).IsTurned θ ((F.rename f g).join (G.rename f g)) := by
  refine ⟨_, _, .of_iso List.filterMap_append (Iso.refl _) fun x hx i =>
    .trans ?_ (conjAct_refl _).symm⟩
  obtain ⟨y, -, hy⟩ := List.mem_filterMap.1 hx
  by_cases hF : x ∈ F.ends.filterMap f
  · exact (join_act_of_mem (F := F.rename f g) hF i).trans
      (join_act_of_mem (mem_of_mem_filterMap hfg hF) i).symm
  · refine (join_act_of_notMem (F := F.rename f g) hF i).trans
      (join_act_of_notMem (fun h => hF (List.mem_filterMap.2 ⟨g x, h, ?_⟩)) i).symm
    rw [hfg y x hy, hy]

end Names

/-- If the edges between some hubs have names, the hubs with the new names are joined in the same
way. -/
theorem joinSteps_rename [BraidedCategory B] {V V' U : Type*} {f : V' × V' → Option (V × V)}
    {g : V × V → V' × V'} (hfg : ∀ y x, f y = some x → g x = y) {N : Multiset U}
    {F : U → Hub (V' × V') A} {H : Hub (V' × V') A}
    (hf : ∀ u ∈ N, ∀ u' ∈ N, ∀ y ∈ (F u).ends, y.swap ∈ (F u').ends →
      ∃ x, f y = some x ∧ f y.swap = some x.swap)
    (h : Relation.ReflTransGen (JoinStep θ) (N.map fun u => Quotient.mk _ (F u))
      {Quotient.mk _ H}) :
    Relation.ReflTransGen (JoinStep θ) (N.map fun u => Quotient.mk _ ((F u).rename f g))
      {Quotient.mk _ (H.rename f g)} := by
  let r : Quotient (turnedSetoid θ (V' × V') A) → Quotient (turnedSetoid θ (V × V) A) :=
    Quotient.map (rename f g) fun _ _ h => h.rename hfg
  suffices key : ∀ M, Relation.ReflTransGen (JoinStep θ) (N.map fun u => Quotient.mk _ (F u)) M →
      Relation.ReflTransGen (JoinStep θ) (N.map fun u => Quotient.mk _ ((F u).rename f g))
        (M.map r) from key _ h
  intro M h
  induction h with
  | refl => rw [Multiset.map_map]; exact .refl
  | tail h h' ih =>
    refine ih.tail ?_
    have hM := bind_cycle_eq h
    obtain ⟨F', G, y, R, hF, hG⟩ := h'
    have mem {z} (hz : z ∈ F'.ends ∨ z ∈ G.ends) : ∃ u ∈ N, z ∈ (F u).ends := by
      have hz' : z ∈ (N.map fun u => Quotient.mk (turnedSetoid θ (V' × V') A) (F u)).bind fun c =>
          (cycle c).toMultiset := by
        rw [hM, Multiset.cons_bind, Multiset.cons_bind]
        exact hz.elim (Multiset.mem_add.2 <| .inl ·) fun hz =>
          Multiset.mem_add.2 (.inr (Multiset.mem_add.2 (.inl hz)))
      rw [Multiset.bind_map] at hz'
      exact Multiset.mem_bind.1 hz'
    obtain ⟨u, hu, hy⟩ := mem (.inl (List.mem_of_getLast? hF))
    obtain ⟨u', hu', hy'⟩ := mem (.inr (List.mem_of_head? hG))
    obtain ⟨x, hx, hx'⟩ := hf u hu u' hu' y hy hy'
    have hj : r (Quotient.mk _ (F'.join G)) = Quotient.mk _ ((F'.rename f g).join (G.rename f g)) :=
      Quotient.sound (.rename_join hfg F' G)
    rw [Multiset.map_cons, Multiset.map_cons, Multiset.map_cons, hj]
    refine .intro (F'.rename f g) (G.rename f g) x (R.map r) ?_ ?_
    · obtain ⟨l, hl⟩ := List.getLast?_eq_some_iff.1 hF
      simp [rename, hl, hx]
    · obtain ⟨l, hl⟩ := List.head?_eq_some_iff.1 hG
      simp [rename, hl, hx']

section Pairs

variable [BraidedCategory B] {V V' : Type*} {f : V' × V' → Option (V × V)} {g : V × V → V' × V'}
  (hfg : ∀ y x, f y = some x → g x = y) {y : V' × V'} {x : V × V} (hx : f y = some x)
  (hx' : f y.swap = some x.swap)
include hx hx'

omit [BraidedCategory B] in
/-- The edge at which two hubs are joined has a new name, too. -/
theorem IsSeam.filterMap {l l' : List (V' × V')} (h : IsSeam y l l') :
    IsSeam x (l.filterMap f) (l'.filterMap f) := by
  have key {l l' : List (V' × V')} (h : y ∈ l.getLast? ∧ y.swap ∈ l'.head?) :
      x ∈ (l.filterMap f).getLast? ∧ x.swap ∈ (l'.filterMap f).head? := by
    obtain ⟨l, rfl⟩ := List.getLast?_eq_some_iff.1 h.1
    obtain ⟨l', rfl⟩ := List.head?_eq_some_iff.1 h.2
    simp [hx, hx']
  exact h.imp key key

include hfg

/-- Two pairs of hubs that are the same at the ends with new names are joined at such an end. -/
theorem exists_joinStep_rename (hθ : IsTwist θ) {F F' G G' : Hub (V' × V') A}
    (hF : (F.rename f g).IsTurned θ (F'.rename f g))
    (hG : (G.rename f g).IsTurned θ (G'.rename f g)) (hy : y ∈ F.ends) (hy' : y.swap ∈ G.ends)
    (hn : (F.ends ++ G.ends).Nodup) (hn' : (F'.ends ++ G'.ends).Nodup) :
    ∃ H H', JoinStep θ (Quotient.mk _ F ::ₘ {Quotient.mk _ G}) {Quotient.mk _ H} ∧
      JoinStep θ (Quotient.mk _ F' ::ₘ {Quotient.mk _ G'}) {Quotient.mk _ H'} ∧
        (H.rename f g).IsTurned θ (H'.rename f g) := by
  have mem {F F' : Hub (V' × V') A} (h : (F.rename f g).IsTurned θ (F'.rename f g)) {y x}
      (hx : f y = some x) (hy : y ∈ F.ends) : y ∈ F'.ends :=
    hfg y x hx ▸ mem_of_mem_filterMap hfg (h.perm.mem_iff.1 (List.mem_filterMap.2 ⟨y, hy, hx⟩))
  have key {F G : Hub (V' × V') A} (hn : (F.ends ++ G.ends).Nodup) (hy : y ∈ F.ends)
      (hy' : y.swap ∈ G.ends) : ∃ H, JoinStep θ (Quotient.mk _ F ::ₘ {Quotient.mk _ G})
        {Quotient.mk _ H} ∧ Joined (θ := θ) x (Quotient.mk _ (F.rename f g))
          (Quotient.mk _ (G.rename f g)) (Quotient.mk _ (H.rename f g)) := by
    obtain ⟨d, hd⟩ := exists_joined (θ := θ) (a := Quotient.mk _ F) (b := Quotient.mk _ G) hy hy' hn
    obtain ⟨H, rfl⟩ := Quotient.exists_rep d
    refine ⟨H, hd.joinStep hθ hn 0, ?_⟩
    obtain ⟨F₁, G₁, h, e₁, e₂, e⟩ := hd
    exact ⟨F₁.rename f g, G₁.rename f g, h.filterMap hx hx',
      Quotient.sound (.rename hfg (Quotient.exact e₁)),
      Quotient.sound (.rename hfg (Quotient.exact e₂)),
      Quotient.sound ((IsTurned.rename_join hfg F₁ G₁).symm.trans (.rename hfg (Quotient.exact e)))⟩
  obtain ⟨H, hH, h⟩ := key hn hy hy'
  obtain ⟨H', hH', h'⟩ := key hn' (mem hF hx hy) (mem hG hx' hy')
  rw [← Quotient.sound (s := turnedSetoid θ _ _) hF,
    ← Quotient.sound (s := turnedSetoid θ _ _) hG] at h'
  refine ⟨H, H', hH, hH', Quotient.exact (h.unique h' ?_)⟩
  change (F.ends.filterMap f ++ G.ends.filterMap f).Nodup
  rw [← List.filterMap_append]
  exact hn.filterMap fun a a' b h h' => (hfg a b h).symm.trans (hfg a' b h')

end Pairs

variable (k : Type*) [CommRing k] [Preadditive B] [Linear k B] [MonoidalPreadditive B]
  [MonoidalLinear k B]

/-- If the ends of walls have names, the hub with the new names has the same states. -/
theorem nonempty_linearEquiv_rename {f : D' → Option D} {g : D → D'}
    (hfg : ∀ y x, f y = some x → g x = y) {F : Hub D' A} {σ : D → ℤˣ} {σ' : D' → ℤˣ}
    {m : W → D → D → Prop} {m' : W → D' → D' → Prop}
    (hσ : ∀ i x x', m i x x' → ∀ y ∈ F.ends, f y = some x → σ' y = σ x)
    (hm : ∀ i, ∀ y ∈ F.ends, ∀ y' ∈ F.ends,
      (m' i y y' ↔ ∃ x x', f y = some x ∧ f y' = some x' ∧ m i x x')) :
    Nonempty (states k θ σ' m' F ≃ₗ[k] states k θ σ m (F.rename f g)) := by
  refine ⟨LinearEquiv.ofEq _ _ (Submodule.ext fun a => ⟨fun h i x x' hx hl => ?_,
    fun h i y y' hy hl => ?_⟩)⟩
  · have hl' := (hl.map g).trans (map_filterMap_sublist hfg F.ends)
    have key {z} (hz : z ∈ [x, x']) : f (g z) = some z := by
      obtain ⟨y, -, hy⟩ := List.mem_filterMap.1 (hl.subset hz)
      rw [hfg y z hy, hy]
    have h₁ := hl'.subset (List.mem_cons_self ..)
    have h₂ := hl'.subset (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    rw [← hσ i x x' hx (g x) h₁ (key (by simp))]
    exact h i (g x) (g x') ((hm i _ h₁ _ h₂).2 ⟨x, x', key (by simp), key (by simp), hx⟩) hl'
  · have h₁ := hl.subset (List.mem_cons_self ..)
    have h₂ := hl.subset (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    obtain ⟨x, x', hx, hx', hxx'⟩ := (hm i y h₁ y' h₂).1 hy
    have hl' := hl.filterMap f
    rw [List.filterMap_cons_some hx, List.filterMap_cons_some hx'] at hl'
    have := h i x x' hxx' hl'
    rw [hσ i x x' hxx' y h₁ hx, ← hfg y x hx, ← hfg y' x' hx']
    exact this

end FurtherNotions.RTDefect.Hub

end
