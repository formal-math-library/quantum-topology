/-
The hubs of the vertices of a decorated sphere.
-/
import Canon.Lemmas.FurtherNotions.RTDefect.CommutingStrands
import Canon.Lemmas.FurtherNotions.RTDefect.Hubs.Acted
import Canon.Lemmas.FurtherNotions.RTDefect.Hubs.Marks
import Canon.Lemmas.FurtherNotions.RTDefect.Hubs.Pieces
import Canon.Lemmas.FurtherNotions.RTDefect.Hubs.SphereNet

/-!
# The hubs of vertices

Every vertex of a decorated sphere has a hub: in a region it is the unit, in a wall the algebra of
the wall, at a point of a line the multimodule of the line or, for negative points, its dual.

## Main definitions

* `FurtherNotions.RTDefect.WallHub P E I`: hubs with the walls between the regions `I`.
* `FurtherNotions.RTDefect.IsVertexHub S I v F`: `F` is the hub of the vertex `v`.

## Main results

* `FurtherNotions.RTDefect.IsVertexHub.isTurned`: it is unique.
* `FurtherNotions.RTDefect.exists_wallHub`: it exists at points of walls.
-/

open CategoryTheory MonoidalCategory MonObj TensorCat DefectTQFT DefectTQFT.StratifiedComplex
  DefectTQFT.RTDefect FurtherTheory.RTDefect

noncomputable section

universe v

namespace FurtherNotions.RTDefect

/-- The walls act on the dual of a hub with the other signs. -/
theorem Hub.IsActed.dual {B D W : Type*} [Category* B] [MonoidalCategory B] [BraidedCategory B]
    [LeftRigidCategory B] {A : W → B} [∀ i, MonObj (A i)] {θ : 𝟭 B ≅ 𝟭 B} (hθ : IsTwist θ)
    {σ : D → ℤˣ} {m : D → W → Prop} {F : Hub D A} (h : F.IsActed (fun x => -σ x) m) :
    (F.dual θ σ).IsActed σ m := by
  refine ⟨fun x hx i hi => ?_, List.pairwise_reverse.2 (h.2.imp fun h i j => ?_)⟩
  · have := isSignedAction_dualAct hθ (Y := (ᘁF.obj : B)) (h.1 x (List.mem_reverse.1 hx) i hi)
    rwa [neg_neg] at this
  · exact braidCommute_dualAct (Y := (ᘁF.obj : B)) (h j i)

variable {k : Type v} [Field k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}
  {P : ∀ i j, FoldedProduct k (θ i) (θ j)}
  {E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a)}

variable (P E) in
/-- Hubs at which the walls between the regions `I` end on edges. -/
abbrev WallHub (I : Finset ι) :=
  Hub (ℕ × ℕ) fun w : WallAmong P I => (w.mon E).X

/-- The sign of an end of an edge: `1` if the edge points to it. -/
def endSign {L : Fin 4 → Type*} (S : StratifiedComplex L 1) (x : ℕ × ℕ) : ℤˣ :=
  S.orient {x.1, x.2} * shuffleSign {x.2} {x.1}

theorem isInward_iff_endSign {L : Fin 4 → Type*} {S : StratifiedComplex L 1} {v u : ℕ} :
    IsInward S v u ↔ endSign S (v, u) = 1 := by
  rw [endSign, mul_eq_one_iff_eq_inv, Int.units_inv_eq_self, IsInward]

/-- The hub of a vertex in a region. -/
def plainHub (I : Finset ι) (v : ℕ) (star : List ℕ) : WallHub P E I where
  obj := 𝟙_ _
  ends := star.map fun u => (v, u)
  act _ _ := 0

variable {S : StratifiedComplex (HigherLabel P E) 1} {I : Finset ι}

/-- The order of the neighbours can begin anywhere at the hub of a vertex in a region. -/
theorem isTurned_plainHub {v : ℕ} {star star' : List ℕ} (h : star.IsRotated star') :
    (plainHub (P := P) (E := E) I v star).IsTurned (regionProduct E I).twist
      (plainHub I v star') := by
  obtain ⟨n, rfl⟩ := h
  refine ⟨(star.take (n % star.length)).map fun u => (v, u),
    (star.drop (n % star.length)).map fun u => (v, u), ?_, ?_, Iso.refl _, fun _ _ _ => ?_,
    fun _ _ _ => ?_⟩
  · rw [← List.map_append, List.take_append_drop]
    rfl
  · rw [← List.map_append, ← List.rotate_eq_drop_append_take_mod]
    rfl
  · simp [plainHub, conjAct]
  · simp [plainHub, conjAct]

section Actions

variable {M : (regionProduct E I).carrier} {A : List (WallAction P E M)} {p : ℕ}
  {ends star : List ℕ}

/-- Walls that act one after the other do so at a hub. -/
theorem pairwise_actionHub (hA : A.Pairwise fun e e' => BraidCommute e.2.2 e'.2.2)
    (hs : ends.Sublist star) (hn : star.Nodup) :
    (actionHub A p ends star).ends.Pairwise fun x y => ∀ i j,
      BraidCommute ((actionHub A p ends star).act x i) ((actionHub A p ends star).act y j) := by
  refine List.pairwise_map.2 (List.pairwise_iff_getElem.2 fun m n hm hn' hmn i j => ?_)
  by_cases h : ∃ s a, (star[m], (⟨i, s, a⟩ : WallAction P E M)) ∈ ends.zip A
  swap
  · rw [actionHub_act_zero fun s a h' => h ⟨s, a, h'⟩]
    simp [BraidCommute]
  by_cases h' : ∃ s a, (star[n], (⟨j, s, a⟩ : WallAction P E M)) ∈ ends.zip A
  swap
  · rw [actionHub_act_zero fun s a h => h' ⟨s, a, h⟩]
    simp [BraidCommute]
  obtain ⟨s, a, h⟩ := h
  obtain ⟨s', a', h'⟩ := h'
  rw [actionHub_act (hn.sublist hs) h, actionHub_act (hn.sublist hs) h']
  obtain ⟨f, hf⟩ := List.sublist_iff_exists_orderEmbedding_getElem?_eq.1 hs
  have key {m : ℕ} (hm : m < star.length) {e : WallAction P E M} (h : (star[m], e) ∈ ends.zip A) :
      ∃ m', f m' = m ∧ A[m']? = some e := by
    obtain ⟨m', h⟩ := List.mem_iff_getElem?.1 h
    obtain ⟨h₁, h₂⟩ := List.getElem?_zip_eq_some.1 h
    exact ⟨m', ((List.getElem?_inj hm hn).1
      ((List.getElem?_eq_getElem hm).trans (h₁.symm.trans (hf m')))).symm, h₂⟩
  obtain ⟨m', rfl, h₁⟩ := key hm h
  obtain ⟨n', rfl, h₂⟩ := key hn' h'
  obtain ⟨hm', e₁⟩ := List.getElem?_eq_some_iff.1 h₁
  obtain ⟨hn', e₂⟩ := List.getElem?_eq_some_iff.1 h₂
  have := List.pairwise_iff_getElem.1 hA m' n' hm' hn' (f.lt_iff_lt.1 hmn)
  rwa [e₁, e₂] at this

/-- The walls act on the hub of a point. -/
theorem isActed_strandHub {X : StrandLabel P E I} {ε : ℤˣ} (h : IsStrandAt S p X ε star)
    (hn : (p :: star).Nodup) :
    letI : ∀ w : WallAmong P I, MonObj (w.mon E).X := fun w => (w.mon E).mon
    (strandHub X p (onWalls S p star) star).IsActed (fun x => endSign S x * ε)
      fun x w => S.label {x.1, x.2} = some ⟨2, w.1⟩ := by
  obtain ⟨hp, hn⟩ := List.nodup_cons.1 hn
  have hs : (onWalls S p star).Sublist star := List.filter_sublist
  refine ⟨fun x hx w hw => ?_, pairwise_actionHub (pairwise_actions X) hs hn⟩
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hx
  have hl : (onWalls S p star).length = X.actions.length := by
    rw [h.label_ends.length_eq, walls_eq_map, List.length_map]
  obtain ⟨⟨w', s, a⟩, h₁, h₂⟩ := exists_mem_zip_map (fun a : WallAction P E X.obj => (a.1.1, a.2.1))
    hl (mem_onWalls.2 ⟨ht, fun e => hp (e ▸ ht), _, hw⟩)
  rw [← walls_eq_map] at h₂
  obtain ⟨h₃, h₄⟩ := (List.forall₂_iff_zip.1 h.label_ends).2 h₂
  obtain rfl : w' = w := Subtype.ext
    (eq_of_heq (Sigma.mk.inj (Option.some.inj (h₃.symm.trans hw))).2)
  have h₅ : s = endSign S (p, t) * ε := by
    have key : ∀ s t ε : ℤˣ, (t = 1 ↔ s = ε) → s = t * ε := by decide
    exact key _ _ _ (isInward_iff_endSign.symm.trans h₄)
  have h₆ : IsSignedAction (w'.mon E) s a := isSignedAction_actions X (List.of_mem_zip h₁).2
  rwa [h₅, ← actionHub_act (q := p) (p := p) (star := star) (hn.sublist hs) h₁] at h₆

end Actions

variable [LeftRigidCategory (regionProduct E I).carrier]

variable (S I) in
/-- `F` is the hub of the vertex `v` of the sphere `S`. -/
inductive IsVertexHub (v : ℕ) (F : WallHub P E I) : Prop
  | region {star : List ℕ} {i : ι} (h : S.label {v} = some ⟨3, i⟩) (hs : IsStar S v star)
      (hF : F.IsTurned (regionProduct E I).twist (plainHub I v star))
  | positive {star : List ℕ} {X : StrandLabel P E I} (h : IsStrandAt S v X 1 star)
      (hs : IsStar S v star) (hF : F.IsTurned (regionProduct E I).twist
        (strandHub X v (onWalls S v star) star))
  | negative {star : List ℕ} {X : StrandLabel P E I} (h : IsStrandAt S v X (-1) star)
      (hs : IsStar S v star.reverse) (hF : F.IsTurned (regionProduct E I).twist
        ((strandHub X v (onWalls S v star) star).dual (regionProduct E I).twist (endSign S)))

section Sphere

variable (hS : IsDefectSphere (higherData P E).adjacency (i := 0) S)
include hS

/-- The hub of a vertex is unique. -/
theorem IsVertexHub.isTurned (hθ : IsRibbon (regionProduct E I).twist) {v : ℕ} {F G : WallHub P E I}
    (hF : IsVertexHub S I v F) (hG : IsVertexHub S I v G) :
    F.IsTurned (regionProduct E I).twist G := by
  have hp {X ε star i} (h : IsStrandAt (I := I) S v X ε star) : S.label {v} ≠ some ⟨3, i⟩ :=
    fun h' => by
      have h := h.label_point
      rcases X with x | x
      · simpa using congrArg (Option.map Sigma.fst) (h.1.symm.trans h')
      · simpa using congrArg (Option.map Sigma.fst) (h.symm.trans h')
  have key {star star' X X'} (h : IsStrandAt (I := I) S v X (-1) star)
      (hs : IsStar S v star.reverse) (h' : IsStrandAt (I := I) S v X' 1 star')
      (hs' : IsStar S v star') :
      ((strandHub X v (onWalls S v star) star).dual (regionProduct E I).twist
        (endSign S)).IsTurned (regionProduct E I).twist
          (strandHub X' v (onWalls S v star') star') := by
    have hp := h.label_point
    have hp' := h'.label_point
    rcases X with x | w <;> rcases X' with x' | w'
    · exact absurd (hp.2.symm.trans hp'.2) (by decide)
    · simpa using congrArg (Option.map Sigma.fst) (hp.1.symm.trans hp')
    · simpa using congrArg (Option.map Sigma.fst) (hp.symm.trans hp'.1)
    · exact isTurned_dual_wall hθ h h' (List.nodup_reverse.1 hs.1) (hs.isRotated hS hs')
  obtain ⟨h, hs, hF⟩ | ⟨h, hs, hF⟩ | ⟨h, hs, hF⟩ := hF <;>
    obtain ⟨h', hs', hG⟩ | ⟨h', hs', hG⟩ | ⟨h', hs', hG⟩ := hG <;>
    refine hF.trans (.trans ?_ hG.symm)
  · exact isTurned_plainHub (hs.isRotated hS hs')
  · exact absurd h (hp h')
  · exact absurd h (hp h')
  · exact absurd h' (hp h)
  · exact isTurned_strandHub h h' hs.1 (hs.isRotated hS hs')
  · exact (key h' hs' h hs).symm
  · exact absurd h' (hp h)
  · exact key h hs h' hs'
  · refine Hub.IsTurned.dual hθ _ (isTurned_strandHub h h' (List.nodup_reverse.1 hs.1) ?_)
    simpa using (hs.isRotated hS hs').reverse

/-- The walls act on the hub of a vertex. -/
theorem IsVertexHub.isActed {v : ℕ} {F : WallHub P E I} (hF : IsVertexHub S I v F) :
    letI : ∀ w : WallAmong P I, MonObj (w.mon E).X := fun w => (w.mon E).mon
    F.IsActed (endSign S) fun x w => S.label {x.1, x.2} = some ⟨2, w.1⟩ := by
  let _ (w : WallAmong P I) : MonObj (w.mon E).X := (w.mon E).mon
  have hn {star} (hs : IsStar S v star) : (v :: star).Nodup :=
    List.nodup_cons.2 ⟨fun hv => ((hs.2.1 v).1 hv).1 rfl, hs.1⟩
  obtain ⟨h, hs, hF⟩ | ⟨h, hs, hF⟩ | ⟨h, hs, hF⟩ := hF <;>
    refine .of_isTurned (regionProduct E I).isTwist ?_ hF.symm
  · refine ⟨fun x hx w hw => ?_, List.pairwise_of_forall fun x y i j => ?_⟩
    · obtain ⟨t, -, rfl⟩ := List.mem_map.1 hx
      have := frontier_of_isModelledAt (higherData P E).exists_isDefectSphere S hS.1 hw (by simp) h
      obtain h' | h' := this
      · simpa using congrArg Sigma.fst h'
      · exact absurd h' (show ¬ (3 : Fin 4) < 2 by decide)
    · simp [BraidCommute, plainHub]
  · simpa using isActed_strandHub h (hn hs)
  · refine Hub.IsActed.dual (regionProduct E I).isTwist ?_
    simpa using isActed_strandHub h (((List.reverse_perm _).cons v).nodup_iff.1 (hn hs))

/-- The order of the neighbours of a vertex. -/
theorem exists_isStar {v : ℕ} (hv : v ∈ S.vertices) : ∃ star, IsStar S v star := by
  obtain ⟨Q⟩ := nonempty_cyclicOrder (D := higherData P E) hS hv
  obtain ⟨star, -, h⟩ := Q.exists_star (Q.vertex_mem 0) (Q.vertex_mem 1) (Q.vertex_ne_succ 0) 1
  exact ⟨star, h⟩

/-- Of the two edges in a wall at a point of it one points to it and the other one from it. -/
theorem endSign_of_wall {w : WallLabel P} {v a b : ℕ} (hv : S.label {v} = some ⟨2, w⟩)
    (hab : a ≠ b) (h : ∀ u, IsWallEdge S v u ↔ u = a ∨ u = b) :
    endSign S (v, b) = -endSign S (v, a) := by
  have key : ∀ s t : ℤˣ, (s = 1 ↔ ¬ t = 1) → s = -t := by decide
  obtain ⟨a', b', -, hl, hi⟩ := exists_wallEdges hS.1 hv
  refine key _ _ ?_
  rw [← isInward_iff_endSign, ← isInward_iff_endSign, (hi b ((h b).2 (.inr rfl))).2,
    (hi a ((h a).2 (.inl rfl))).2]
  rcases (h a').1 ((hl a').2 (.inl rfl)) with rfl | rfl
  · simp [hab.symm]
  · simp [hab]

/-- The hub of a point of a wall, read from the end of one of the two edges in the wall on. -/
theorem exists_wallHub {w : WallAmong P I} {v a b : ℕ} (hv : S.label {v} = some ⟨2, w.1⟩)
    (hab : a ≠ b) (h : ∀ u, IsWallEdge S v u ↔ u = a ∨ u = b) :
    ∃ l act, IsVertexHub S I v ⟨(w.mon E).X, l ++ [(v, a)], act⟩ ∧ (v, b) ∈ l ∧
      act (v, b) w = regularAct (regionProduct E I).twist true (endSign S (v, b)) (w.mon E) ∧
      act (v, a) w = regularAct (regionProduct E I).twist false (endSign S (v, a)) (w.mon E) := by
  obtain ⟨star, hs⟩ := exists_isStar hS (mem_faces.2 (by rw [hv]; rfl))
  have ha := (h a).2 (.inl rfl)
  have hb := (h b).2 (.inr rfl)
  have hmem {t} (ht : IsWallEdge S v t) : t ∈ star :=
    (hs.2.1 t).2 ⟨ht.1.symm, mem_faces.2 (by obtain ⟨-, c, hc⟩ := ht; rw [hc]; rfl)⟩
  have hb' := hmem hb
  obtain ⟨s₁, s₂, rfl⟩ := List.append_of_mem (hmem ha)
  have hr : (s₁ ++ a :: s₂).IsRotated (s₂ ++ s₁ ++ [a]) := by
    simpa using List.isRotated_append (l := s₁ ++ [a]) (l' := s₂)
  have hs := hs.of_isRotated hr
  have hb' : b ∈ s₂ ++ s₁ :=
    (List.mem_append.1 (hr.mem_iff.1 hb')).resolve_right (by simpa using hab.symm)
  let X : StrandLabel P E I := .inr (w, endSign S (v, a))
  have hf : onWalls S v (s₂ ++ s₁ ++ [a]) = [b, a] := by
    classical
    have h₆ := (List.perm_ext_iff_of_nodup (hs.1.of_append_left.filter fun u => IsWallEdge S v u)
      (List.nodup_singleton b)).2 fun t => by
        have := List.disjoint_of_nodup_append hs.1
        simp only [List.mem_filter, h, decide_eq_true_eq, List.mem_singleton]
        constructor
        · rintro ⟨ht, rfl | rfl⟩
          · exact (this ht List.mem_cons_self).elim
          · rfl
        · rintro rfl
          exact ⟨hb', .inr rfl⟩
    rw [onWalls, List.filter_append]
    simp [List.perm_singleton.1 h₆, ha]
  obtain ⟨_, _, -, -, hl⟩ := exists_wallEdges hS.1 hv
  have hsign := endSign_of_wall hS hv hab h
  have hX {u : ℕ} {s : ℤˣ} {f}
      (h : (u, (⟨w, s, f⟩ : WallAction P E X.obj)) ∈ [b, a].zip X.actions) :
      (strandHub X v [b, a] (s₂ ++ s₁ ++ [a])).act (v, u) w = f :=
    actionHub_act (by simpa using hab.symm) h
  refine ⟨(s₂ ++ s₁).map fun u => (v, u), (strandHub X v [b, a] (s₂ ++ s₁ ++ [a])).act,
    .positive (X := X) ⟨hv, hf.symm ▸ .cons ⟨(hl b hb).1, by rw [isInward_iff_endSign, hsign]⟩
      (.cons ⟨(hl a ha).1, isInward_iff_endSign⟩ .nil)⟩ hs ?_, List.mem_map_of_mem hb', ?_,
    hX (List.mem_cons_of_mem _ List.mem_cons_self)⟩
  · rw [hf]
    exact (congrArg (fun l => Hub.IsTurned _ (⟨_, l, _⟩ : WallHub P E I) _) List.map_append).mp
      (.refl (strandHub X v [b, a] (s₂ ++ s₁ ++ [a])))
  · rw [hsign]
    exact hX List.mem_cons_self

end Sphere

end FurtherNotions.RTDefect

end
