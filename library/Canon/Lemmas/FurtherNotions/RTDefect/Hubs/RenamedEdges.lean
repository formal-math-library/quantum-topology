/-
The hubs of vertices whose edges have other names.
-/
import Canon.Lemmas.FurtherNotions.RTDefect.Hubs.Renamed
import Canon.Lemmas.FurtherNotions.RTDefect.Hubs.Vertices

/-!
# Vertices whose edges have other names

The edges at a vertex of a decorated sphere can have names at a vertex of another one, except for
some edges in regions.  Then the hubs of the two vertices are the same up to these names.

## Main definitions

* `FurtherNotions.RTDefect.AreRenamed f S' S v' v`: the edges of `S'` at `v'` have the names `f` at the
  vertex `v` of `S`.

## Main results

* `FurtherNotions.RTDefect.AreRenamed.isVertexHub`, `FurtherNotions.RTDefect.AreRenamed.exists_isVertexHub`:
  the hubs of the two vertices.
-/

open CategoryTheory MonoidalCategory MonObj TensorCat DefectTQFT DefectTQFT.StratifiedComplex
  DefectTQFT.RTDefect FurtherTheory.RTDefect

noncomputable section

universe v

namespace FurtherNotions.RTDefect

/-- The names of the neighbours `l` of `v`, if the ends of edges have the names `f`. -/
abbrev renameStar (f : ℕ × ℕ → Option (ℕ × ℕ)) (v : ℕ) (l : List ℕ) : List ℕ :=
  l.filterMap fun u => (f (v, u)).map Prod.snd

/-- The edges at the vertex `v'` of `S'` have the names `f` at the vertex `v` of `S`, but some edges
in regions have none. -/
structure AreRenamed {L : Fin 4 → Type*} (f : ℕ × ℕ → Option (ℕ × ℕ)) (S' S : StratifiedComplex L 1)
    (v' v : ℕ) : Prop where
  label_vertex : S.label {v} = S'.label {v'}
  orient_vertex : ∀ x, S.label {v} = some ⟨1, x⟩ → S.orient {v} = S'.orient {v'}
  fst_eq : ∀ u x, f (v', u) = some x → x.1 = v
  label_edge : ∀ u x, u ≠ v' → {v', u} ∈ S'.faces → f (v', u) = some x →
    v ≠ x.2 ∧ S.label {v, x.2} = S'.label {v', u}
  exists_name : ∀ u, IsWallEdge S' v' u → ∃ x, f (v', u) = some x ∧ endSign S x = endSign S' (v', u)
  isStar : ∀ l, IsStar S' v' l → IsStar S v (renameStar f v' l)

/-- Some members of a list can be rotated with the list. -/
theorem exists_isRotated_filterMap {α β : Type*} {f : α → Option β} {l : List α} {m : List β}
    (h : (l.filterMap f).IsRotated m) : ∃ l', l.IsRotated l' ∧ l'.filterMap f = m := by
  obtain ⟨n, rfl⟩ := h
  rw [List.rotate_eq_drop_append_take_mod]
  obtain ⟨l₁, l₂, rfl, h₁, h₂⟩ := List.filterMap_eq_append_iff.1
    (List.take_append_drop (n % (l.filterMap f).length) (l.filterMap f)).symm
  exact ⟨l₂ ++ l₁, List.isRotated_append, List.filterMap_append.trans (congrArg₂ _ h₂ h₁)⟩

namespace AreRenamed

section Walls

variable {L : Fin 4 → Type*} {f : ℕ × ℕ → Option (ℕ × ℕ)} {S' S : StratifiedComplex L 1} {v' v : ℕ}
  (h : AreRenamed f S' S v' v)
include h

/-- The names of the ends. -/
theorem filterMap_eq (l : List ℕ) :
    (l.map fun u => (v', u)).filterMap f = (renameStar f v' l).map fun u => (v, u) := by
  rw [List.filterMap_map, List.map_filterMap]
  refine List.filterMap_congr fun u _ => ?_
  cases hx : f (v', u) with
  | none => simp [hx]
  | some x => simp [hx, ← h.fst_eq u x hx]

/-- The neighbours in walls all have names. -/
theorem exists_map : ∃ ψ : ℕ → ℕ, (∀ u, IsWallEdge S' v' u → f (v', u) = some (v, ψ u)) ∧
    ∀ l : List ℕ, (∀ u ∈ l, u ≠ v' ∧ {v', u} ∈ S'.faces) →
      onWalls S v (renameStar f v' l) = (onWalls S' v' l).map ψ := by
  have h₁ (u) (hu : IsWallEdge S' v' u) : ∃ t, f (v', u) = some (v, t) := by
    obtain ⟨x, hx, -⟩ := h.exists_name u hu
    exact ⟨x.2, by rw [hx, ← h.fst_eq u x hx]⟩
  choose! ψ hψ using h₁
  refine ⟨ψ, hψ, fun l hl => ?_⟩
  have h₂ : renameStar f v' (onWalls S' v' l) = (onWalls S' v' l).map ψ :=
    List.filterMap_eq_map_iff_forall_eq_some.2 fun u hu => by
      rw [hψ u (mem_onWalls.1 hu).2]
      rfl
  rw [← h₂]
  unfold renameStar onWalls
  rw [List.filterMap_filter, List.filter_filterMap]
  refine List.filterMap_congr fun u hu => ?_
  cases hx : f (v', u) with
  | none => simp
  | some x =>
    obtain ⟨h₃, h₄⟩ := h.label_edge u x (hl u hu).1 (hl u hu).2 hx
    have h₅ : IsWallEdge S v x.2 ↔ IsWallEdge S' v' u := by
      rw [IsWallEdge, IsWallEdge, h₄, and_iff_right h₃, and_iff_right (hl u hu).1.symm]
    rw [Option.map_some, Option.filter_some]
    exact if_congr (by simpa using h₅) rfl rfl

end Walls

variable {k : Type v} [Field k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}
  {P : ∀ i j, FoldedProduct k (θ i) (θ j)}
  {E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a)}
  {S' S : StratifiedComplex (HigherLabel P E) 1} {I : Finset ι} {f : ℕ × ℕ → Option (ℕ × ℕ)}
  {v' v : ℕ} (h : AreRenamed f S' S v' v)
include h

/-- The two vertices are the same end of a strand. -/
theorem isStrandAt_iff {X : StrandLabel P E I} {ε : ℤˣ} {l : List ℕ}
    (hl : ∀ u ∈ l, u ≠ v' ∧ {v', u} ∈ S'.faces) :
    IsStrandAt S v X ε (renameStar f v' l) ↔ IsStrandAt S' v' X ε l := by
  obtain ⟨ψ, hψ, h₁⟩ := h.exists_map
  have h₂ : List.Forall₂ (IsWallOn v S ε) (onWalls S v (renameStar f v' l)) X.walls ↔
      List.Forall₂ (IsWallOn v' S' ε) (onWalls S' v' l) X.walls := by
    rw [h₁ l hl, List.forall₂_map_left_iff, List.forall₂_iff_zip, List.forall₂_iff_zip]
    refine and_congr_right fun _ => forall₂_congr fun u x => imp_congr_right fun hx => ?_
    obtain ⟨hu, hu'⟩ := mem_onWalls.1 (List.of_mem_zip hx).1
    obtain ⟨y, hy, hs⟩ := h.exists_name u hu'
    obtain rfl := Option.some.inj (hy.symm.trans (hψ u hu'))
    rw [IsWallOn, IsWallOn, (h.label_edge u _ (hl u hu).1 (hl u hu).2 hy).2, isInward_iff_endSign,
      isInward_iff_endSign, hs]
  have h₃ := h.label_vertex
  have h₄ := h.orient_vertex
  constructor <;> rintro ⟨h₅, h₆⟩
  · refine ⟨?_, h₂.1 h₆⟩
    rcases X with x | w
    · exact ⟨h₃ ▸ h₅.1, (h₄ _ h₅.1).symm.trans h₅.2⟩
    · exact h₃ ▸ h₅
  · refine ⟨?_, h₂.2 h₆⟩
    rcases X with x | w
    · exact ⟨h₃.trans h₅.1, (h₄ _ (h₃.trans h₅.1)).trans h₅.2⟩
    · exact h₃.trans h₅

variable {g : ℕ × ℕ → ℕ × ℕ} (hfg : ∀ y x, f y = some x → g x = y) {X : StrandLabel P E I}
  {l : List ℕ} (hn : l.Nodup) (hl : ∀ u ∈ l, u ≠ v' ∧ {v', u} ∈ S'.faces)
include hfg hn hl

/-- The walls act in the same way on the hubs of the two vertices. -/
theorem act_eq {u : ℕ} {x : ℕ × ℕ} (hx : f (v', u) = some x) (i : WallAmong P I) :
    (strandHub X v (onWalls S v (renameStar f v' l)) (renameStar f v' l)).act x i =
      (strandHub X v' (onWalls S' v' l) l).act (v', u) i := by
  obtain ⟨ψ, hψ, h₁⟩ := h.exists_map
  have hinj {t t' : ℕ} (ht : f (v', t) = some (v, ψ t')) (ht' : t' ∈ onWalls S' v' l) : t = t' :=
    (Prod.mk.inj ((hfg _ _ ht).symm.trans (hfg _ _ (hψ t' (mem_onWalls.1 ht').2)))).2
  have hx' : x = (v, x.2) := by rw [← h.fst_eq u x hx]
  have hn : (onWalls S' v' l).Nodup := hn.filter _
  rw [h₁ l hl]
  by_cases hu : ∃ s a, (u, (⟨i, s, a⟩ : WallAction P E X.obj)) ∈ (onWalls S' v' l).zip X.actions
  · obtain ⟨s, a, hu⟩ := hu
    have h₂ := hψ u (mem_onWalls.1 (List.of_mem_zip hu).1).2
    obtain rfl := Option.some.inj (h₂.symm.trans hx)
    have hn' : ((onWalls S' v' l).map ψ).Nodup := hn.map_on fun t ht t' ht' e =>
      hinj ((hψ t (mem_onWalls.1 ht).2).trans (by rw [e])) ht'
    refine (actionHub_act (s := s) hn' ?_).trans (actionHub_act hn hu).symm
    rw [List.zip_map_left]
    exact List.mem_map_of_mem (f := Prod.map ψ id) hu
  · rw [hx']
    refine (actionHub_act_zero fun s a h' => ?_).trans
      (actionHub_act_zero fun s a h' => hu ⟨s, a, h'⟩).symm
    rw [List.zip_map_left] at h'
    obtain ⟨⟨t, a'⟩, ht, h'⟩ := List.mem_map.1 h'
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj h'
    obtain rfl := hinj (t := u) (t' := t) (by rw [hx, hx', ← h₁]) (List.of_mem_zip ht).1
    exact hu ⟨s, a, h₂ ▸ ht⟩

/-- The hubs of the two vertices as points of strands. -/
theorem isTurned_strandHub : ((strandHub X v' (onWalls S' v' l) l).rename f g).IsTurned
    (regionProduct E I).twist
      (strandHub X v (onWalls S v (renameStar f v' l)) (renameStar f v' l)) := by
  refine ⟨_, _, .of_iso (h.filterMap_eq l) (Iso.refl _) fun x hx i => ?_⟩
  obtain ⟨y, hy, hx⟩ := List.mem_filterMap.1 hx
  obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hy
  refine ((h.act_eq hfg hn hl hx i).trans ?_).trans (conjAct_refl _).symm
  rw [← hfg _ _ hx]
  rfl

variable [LeftRigidCategory (regionProduct E I).carrier]

/-- The dual hubs of the two vertices. -/
theorem isTurned_dual : (((strandHub X v' (onWalls S' v' l) l).dual (regionProduct E I).twist
    (endSign S')).rename f g).IsTurned (regionProduct E I).twist
      ((strandHub X v (onWalls S v (renameStar f v' l)) (renameStar f v' l)).dual
        (regionProduct E I).twist (endSign S)) := by
  refine ⟨_, _, .of_iso (List.filterMap_reverse.trans (congrArg _ (h.filterMap_eq l)))
    (Iso.refl _) fun x hx i => .trans ?_ (conjAct_refl _).symm⟩
  obtain ⟨y, hy, hx⟩ := List.mem_filterMap.1 hx
  obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hy)
  have h₁ := h.act_eq hfg hn hl (X := X) hx i
  let F (s : ℤˣ) := dualAct (X := X.obj) (Y := (ᘁX.obj : (regionProduct E I).carrier))
    (Z := (i.mon E).X) (regionProduct E I).twist (-s)
  have h₂ : F (endSign S x) ((strandHub X v' (onWalls S' v' l) l).act (v', u) i) =
      F (endSign S' (v', u)) ((strandHub X v' (onWalls S' v' l) l).act (v', u) i) := by
    by_cases hu : IsWallEdge S' v' u
    · obtain ⟨y, hy, hs⟩ := h.exists_name u hu
      rw [← hs, Option.some.inj (hx.symm.trans hy)]
    · rw [actionHub_act_zero fun s a h' => hu (mem_onWalls.1 (List.of_mem_zip h').1).2]
      exact dualAct_zero.trans dualAct_zero.symm
  rw [← hfg _ _ hx] at h₁ h₂
  exact (congrArg (F _) h₁).trans h₂

omit hn hl in
/-- The hub of the first vertex with the names `f` is the hub of the second one. -/
theorem isVertexHub {F : WallHub P E I} (hF : IsVertexHub S' I v' F) :
    IsVertexHub S I v (F.rename f g) := by
  obtain ⟨h₁, hs, hF⟩ | ⟨h₁, hs, hF⟩ | ⟨h₁, hs, hF⟩ := hF <;> have hF := hF.rename hfg
  · refine .region (h.label_vertex.trans h₁) (h.isStar _ hs) (hF.trans ?_)
    exact ⟨_, _, .of_iso (h.filterMap_eq _) (Iso.refl _) fun _ _ _ => (conjAct_refl _).symm⟩
  · have hl u (hu : u ∈ _) := (hs.2.1 u).1 hu
    exact .positive ((h.isStrandAt_iff hl).2 h₁) (h.isStar _ hs)
      (hF.trans (h.isTurned_strandHub hfg hs.1 hl))
  · have hl u (hu : u ∈ _) := (hs.2.1 u).1 (List.mem_reverse.2 hu)
    exact .negative ((h.isStrandAt_iff hl).2 h₁)
      (by rw [← List.filterMap_reverse]; exact h.isStar _ hs)
      (hF.trans (h.isTurned_dual hfg (List.nodup_reverse.1 hs.1) hl))

omit hfg hn hl in
/-- If the second vertex has a hub, so does the first one. -/
theorem exists_isVertexHub (hS : IsDefectSphere (higherData P E).adjacency (i := 0) S)
    (hl : IsStar S' v' l) {F : WallHub P E I} (hF : IsVertexHub S I v F) :
    ∃ F', IsVertexHub S' I v' F' := by
  have hr := h.isStar l hl
  obtain ⟨h₁, -, -⟩ | ⟨h₁, hs, -⟩ | ⟨h₁, hs, -⟩ := hF
  · exact ⟨_, .region (h.label_vertex.symm.trans h₁) hl (.refl _)⟩
  · obtain ⟨l', hl', rfl⟩ := exists_isRotated_filterMap (hr.isRotated hS hs)
    have hl := hl.of_isRotated hl'
    exact ⟨_, .positive ((h.isStrandAt_iff fun u hu => (hl.2.1 u).1 hu).1 h₁) hl (.refl _)⟩
  · obtain ⟨l', hl', h'⟩ := exists_isRotated_filterMap (hr.isRotated hS hs)
    have hl := hl.of_isRotated hl'
    rw [← List.reverse_eq_iff, ← List.filterMap_reverse] at h'
    subst h'
    exact ⟨_, .negative ((h.isStrandAt_iff fun u hu => (hl.2.1 u).1 (List.mem_reverse.1 hu)).1 h₁)
      (by rwa [List.reverse_reverse]) (.refl _)⟩

end AreRenamed

end FurtherNotions.RTDefect

end
