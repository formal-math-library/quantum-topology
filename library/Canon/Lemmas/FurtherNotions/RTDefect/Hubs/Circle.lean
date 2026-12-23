/-
The circle of a drawn sphere.
-/
import Canon.Lemmas.FurtherNotions.RTDefect.CommutingStrands
import Canon.Lemmas.FurtherNotions.RTDefect.Hubs.Joined

/-!
# The circle of a drawn sphere

The two rows of a drawn sphere form a circle of edges.  The hubs of its vertices are parts of one
row, which begins at the right end of the lower row, and they are joined one after the other.

## Main results

* `FurtherNotions.RTDefect.exists_rowHub`: the hub of a mark as a part of its row.
* `FurtherNotions.RTDefect.exists_pole`: the hubs of the two ends of the rows.
* `FurtherNotions.RTDefect.exists_joinSteps`: the hubs of the circle are joined.
-/

open CategoryTheory MonoidalCategory MonObj TensorCat DefectTQFT DefectTQFT.StratifiedComplex
  DefectTQFT.RTDefect FurtherTheory.RTDefect

noncomputable section

universe v u w

namespace FurtherNotions.RTDefect

namespace Hub

variable {B : Type u} [Category.{v} B] [MonoidalCategory B] {D : Type*} {W : Type w} {A : W → B}

/-- A hub as a part of a row. -/
@[simps]
def row (F : Hub D A) (back front : List D) : RowHub D A where
  obj := F.obj
  back := back
  front := front
  act := F.act

variable [Preadditive B] {θ : 𝟭 B ≅ 𝟭 B} {F : Hub D A} {x : D} {l l' : List D}

theorem conjAct_zero {M M' Z : B} (e : M ≅ M') : conjAct e (0 : Z ⊗ M ⟶ M) = 0 := by
  rw [conjAct, Limits.zero_comp, Limits.comp_zero]

/-- Nothing acts at an end that is moved to the end of a row. -/
theorem isTurned_row (h : F.ends = x :: (l ++ l')) (h₀ : ∀ i, F.act x i = 0) :
    (F.row l (l' ++ [x])).hub.IsTurned θ F := by
  refine .symm ⟨[x], l ++ l', h, by simp, Iso.refl _, fun _ _ _ => (conjAct_refl _).symm,
    fun y hy i => ?_⟩
  obtain rfl := List.mem_singleton.1 hy
  rw [h₀, conjAct_zero]
  exact (h₀ i).trans (conjAct_zero (Iso.refl F.obj)).symm

/-- The same for the lower row. -/
theorem isTurned_row_dual [BraidedCategory B] [LeftRigidCategory B] [RightRigidCategory B]
    (hθ : IsRibbon θ) (σ : D → ℤˣ) (hn : F.ends.Nodup) (h : F.ends = x :: (l ++ l'))
    (h₀ : ∀ i, F.act x i = 0) :
    ((F.row l.reverse (x :: l'.reverse)).dual θ σ).hub.IsTurned θ (F.dual θ σ) := by
  classical
  have key (y : D) (i : W) :
      dualAct (Y := (ᘁF.obj : B)) θ (-σ y) (conjAct (turnIso θ F.obj) (F.act y i)) =
        conjAct (turnIso θ _).symm (dualAct θ (-σ y) (F.act y i)) := by
    rw [← conjAct_dualAct_turn hθ (F.act y i), conjAct_symm]
  refine .symm ⟨l'.reverse, l.reverse ++ [x], by simp [Hub.dual, h], by simp, (turnIso θ _).symm,
    fun y hy i => ?_, fun y hy i => ?_⟩
  · refine .trans (congrArg (dualAct θ (-σ y)) ?_) (key y i)
    by_cases hy' : y ∈ l.reverse
    · exact if_pos hy'
    · obtain rfl : y = x := by simpa using (List.mem_append.1 hy).resolve_left hy'
      refine (if_neg hy').trans ?_
      rw [h₀, conjAct_zero]
      exact h₀ i
  · have hy' : y ∉ l.reverse := fun hy' => by
      rw [h, List.nodup_cons, List.nodup_append'] at hn
      exact hn.2.2.2 (List.mem_reverse.1 hy') (List.mem_reverse.1 hy)
    refine .trans (congrArg (dualAct θ (-σ y)) (if_neg hy')) ?_
    exact (conjAct_symm (turnIso θ _) _).symm

end Hub

variable {k : Type v} [Field k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}
  {P : ∀ i j, FoldedProduct k (θ i) (θ j)}
  {E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a)}

/-- The neighbours of a vertex in the other order. -/
theorem isStar_reverse {L : Fin 4 → Type*} {S : StratifiedComplex L 1} {p a : ℕ} {T : List ℕ}
    (hT : T ≠ []) (hn : (p :: a :: T).Nodup) (hm : ∀ u, u ∈ a :: T ↔ u ≠ p ∧ {p, u} ∈ S.faces)
    (hc : Cycle.Chain (fun u w => {p, u, w} ∈ S.faces ∧
      S.orient {p, u, w} * shuffleSign {p} {u} * shuffleSign {p, u} {w} = -1)
      (a :: T : List ℕ)) : IsStar S p (a :: T).reverse := by
  refine ⟨List.nodup_reverse.2 (List.nodup_cons.1 hn).2, fun u => by rw [List.mem_reverse, hm], ?_⟩
  have h : (a :: T).IsChain (IsTri S (-1) p) :=
    isChain_isTri hn (isChain_of_cycle hc)
  rw [Cycle.chain_coe_cons] at hc
  obtain ⟨T, z, rfl⟩ := T.eq_nil_or_concat'.resolve_left hT
  have hz : IsTri S (-1) p z a := by
    refine List.isChain_pair.1 (isChain_isTri (a := p) ?_ (hc.suffix ⟨a :: T, by simp⟩))
    have : (p :: z :: [a]).Perm (p :: a :: [z]) := by simpa using List.Perm.swap a z []
    exact this.nodup_iff.2 (hn.sublist (by simp))
  have h' : (a :: (T ++ [z] ++ [a])).IsChain (IsTri S (-1) p) := by
    have : a :: (T ++ [z] ++ [a]) = a :: T ++ z :: [a] := by simp
    rw [this, List.isChain_split]
    exact ⟨by simpa using h, List.isChain_pair.2 hz⟩
  have e : ((a :: (T ++ [z])).reverse : Cycle ℕ) = (a :: (T ++ [z]).reverse : List ℕ) :=
    Cycle.coe_eq_coe.2 (by simpa using (List.isRotated_append (l := z :: T.reverse) (l' := [a])))
  rw [e, Cycle.chain_coe_cons]
  have h'' := List.isChain_reverse.2 h'
  refine List.IsChain.imp (fun u w h => (h : IsTri S (-1) p w u).swap.2) ?_
  simpa using h''

section Strand

variable {S : StratifiedComplex (HigherLabel P E) 1} {I : Finset ι} {p : ℕ} {ends star : List ℕ}
  [LeftRigidCategory (regionProduct E I).carrier] {X : StrandLabel P E I} {τ : Set (ℕ × ℤˣ)} {r : ℕ}
  {T T' : List ℕ} (he : ends.Sublist (T ++ T'))
include he

/-- The part of the upper row at a puncture. -/
theorem isVertexHub_row (h : IsPuncture S τ p X r 1 ends) (hs : IsStar S p (r :: (T ++ T'))) :
    IsVertexHub S I p ((strandHub X p ends (r :: (T ++ T'))).row (T.map fun u => (p, u))
      (T'.map (fun u => (p, u)) ++ [(p, r)])).hub := by
  have he' := he.cons r
  refine .positive (isStrandAt_of_isPuncture h he' hs.1) hs ?_
  rw [onWalls_eq_ends h he' hs.1]
  exact Hub.isTurned_row (by simp [actionHub]) fun w => actionHub_act_zero fun s a h =>
    (List.nodup_cons.1 hs.1).1 (he.subset (List.of_mem_zip h).1)

/-- The part of the lower row at a puncture. -/
theorem isVertexHub_row_dual [RightRigidCategory (regionProduct E I).carrier]
    (hθ : IsRibbon (regionProduct E I).twist) (h : IsPuncture S τ p X r (-1) ends)
    (hs : IsStar S p (r :: (T ++ T')).reverse) :
    IsVertexHub S I p (((strandHub X p ends (r :: (T ++ T'))).row (T.map fun u => (p, u)).reverse
      ((p, r) :: (T'.map fun u => (p, u)).reverse)).dual (regionProduct E I).twist
        (endSign S)).hub := by
  have hn := List.nodup_reverse.1 hs.1
  have he' := he.cons r
  refine .negative (isStrandAt_of_isPuncture h he' hn) hs ?_
  rw [onWalls_eq_ends h he' hn]
  exact Hub.isTurned_row_dual hθ (endSign S) (hn.map (Prod.mk_right_injective p))
    (by simp [actionHub]) fun w => actionHub_act_zero fun s a h =>
      (List.nodup_cons.1 hn).1 (he.subset (List.of_mem_zip h).1)

end Strand

/-- The hub of a mark as a part of its row. -/
theorem exists_rowHub (d : EquatorialSphere P E)
    [LeftRigidCategory (regionProduct E d.regions).carrier]
    [RightRigidCategory (regionProduct E d.regions).carrier]
    (hθ : IsRibbon (regionProduct E d.regions).twist) (b : Bool) (i : Fin (d.marks b).length) :
    ∃ (back front : List (ℕ × ℕ))
      (act : ℕ × ℕ → ∀ w : WallAmong P d.regions, (w.mon E).X ⊗ d.obj b i ⟶ d.obj b i),
      let F : RowHub (ℕ × ℕ) fun w : WallAmong P d.regions => (w.mon E).X :=
        ⟨d.obj b i, back, front, act⟩
      let p := (d.marks b)[i]
      let l := (d.left :: d.marks b)[i.1]
      let r := (d.marks b ++ [d.right])[i.1 + 1]'(by simp)
      IsVertexHub d.sphere d.regions p
        (if b then F else F.dual (regionProduct E d.regions).twist (endSign d.sphere)).hub ∧
      front.head? = some (p, if b then l else r) ∧ front.getLast? = some (p, if b then r else l) ∧
      ∀ behind, ((if b then d.next b i behind else (d.next b i behind).reverse).map
          (Prod.mk p)).Sublist (F.side behind) ∧
        ∀ u w s a, (u, ⟨w, s, a⟩) ∈ d.ends b i behind → act (p, u) w = a := by
  obtain ⟨l, r, hlr, ⟨hw, _, h₀, h₁, h₂, h₃⟩, h⟩ := d.exists_isPuncture b i
  obtain ⟨rfl, rfl⟩ := eq_of_infix d hlr
  obtain ⟨_, hT, hn, hm, hc⟩ := exists_star h₀ h₁ h₂ h₃
  obtain ⟨T₁, T₂, rfl, ht₁, ht₂⟩ := exists_append_of_sublist hT
  have he : (d.next b i true ++ d.next b i false).Sublist
    (T₁ ++ (d.left :: d.marks b)[i.1] :: T₂) := ht₁.append (ht₂.cons _)
  have hn' := List.nodup_cons.1 hn
  have hen := (List.nodup_cons.1 hn'.2).2.sublist he
  have hact (behind : Bool) (u) (w : WallAmong P d.regions) (s a)
      (h : (u, (⟨w, s, a⟩ : WallAction P E (d.obj b i))) ∈ d.ends b i behind) :
      (u, (⟨w, s, a⟩ : WallAction P E (d.obj b i))) ∈
        (d.next b i true ++ d.next b i false).zip (d.strand b i).actions := by
    have := forall₂_append_zip (List.forall₂_iff_zip.2 ⟨(forall₂_strand_actions d b i).length_eq,
      fun {a b} h => h⟩)
    cases behind
    · exact this.2 _ h
    · exact this.1 _ h
  cases b
  · refine ⟨_, _, _, isVertexHub_row_dual he hθ h (isStar_reverse (by simp) hn hm hc), by simp,
      by simp [List.getLast?_cons], fun behind => ⟨?_, fun u w s a h =>
        actionHub_act hen (hact _ _ _ _ _ h)⟩⟩
    rw [if_neg Bool.false_ne_true, List.map_reverse]
    cases behind
    · exact ((ht₂.cons _).map _).reverse.cons _
    · exact (ht₁.map _).reverse
  · refine ⟨_, _, _, isVertexHub_row he h ⟨hn'.2, hm, hc⟩, by simp,
      by simp [List.getLast?_cons], fun behind => ⟨?_, fun u w s a h =>
        actionHub_act hen (hact _ _ _ _ _ h)⟩⟩
    cases behind
    · exact ((ht₂.cons _).map _).trans (List.sublist_append_left _ _)
    · exact ht₁.map _

/-- The hub of a point of a region as a part of a row between two of its neighbours. -/
theorem exists_pole {S : StratifiedComplex (HigherLabel P E) 1} {I : Finset ι}
    [LeftRigidCategory (regionProduct E I).carrier]
    (hS : IsDefectSphere (higherData P E).adjacency (i := 0) S) {v a b : ℕ} {i : ι}
    (hv : S.label {v} = some ⟨3, i⟩) (ha : v ≠ a ∧ {v, a} ∈ S.faces)
    (hb : v ≠ b ∧ {v, b} ∈ S.faces) :
    ∃ back front : List (ℕ × ℕ),
      let F : RowHub (ℕ × ℕ) fun w : WallAmong P I => (w.mon E).X :=
        ⟨𝟙_ _, back, front, fun _ _ => 0⟩
      IsVertexHub S I v F.hub ∧ front.head? = some (v, a) ∧ front.getLast? = some (v, b) := by
  obtain ⟨T, hT⟩ : ∃ T, IsStar S v (a :: T) := by
    obtain ⟨star, hs⟩ := exists_isStar hS (mem_faces.2 (by rw [hv]; rfl) : v ∈ S.vertices)
    obtain ⟨l, l', rfl⟩ := List.append_of_mem ((hs.2.1 a).2 ⟨ha.1.symm, ha.2⟩)
    exact ⟨_, hs.of_isRotated List.isRotated_append⟩
  have key {l l' : List ℕ} (h : l' ++ l = a :: T) {back front : List (ℕ × ℕ)}
      (h' : back ++ front = (l ++ l').map fun u => (v, u)) :
      IsVertexHub S I v (⟨𝟙_ _, back ++ front, fun _ _ => 0⟩ : WallHub P E I) := by
    refine .region hv hT ⟨l.map fun u => (v, u), l'.map fun u => (v, u), by simpa using h',
      by simp [plainHub, ← h], Iso.refl _, fun x hx i => (Hub.conjAct_zero (Iso.refl _)).symm,
      fun x hx i => ((congrArg (conjAct _) (Hub.conjAct_zero _)).trans
        (Hub.conjAct_zero (Iso.refl _))).symm⟩
  rcases eq_or_ne a b with rfl | hab
  · exact ⟨_, _, key (l := T) (l' := [a]) rfl (back := T.map fun u => (v, u)) (front := [(v, a)])
      (by simp), rfl, rfl⟩
  · have hbT := ((List.mem_cons.1 ((hT.2.1 b).2 ⟨hb.1.symm, hb.2⟩)).resolve_left hab.symm)
    obtain ⟨T₂, T₁, rfl⟩ := List.append_of_mem hbT
    exact ⟨_, _, key (l := T₁) (l' := a :: (T₂ ++ [b])) (by simp) (back := T₁.map fun u => (v, u))
      (front := (a :: (T₂ ++ [b])).map fun u => (v, u)) (by simp), by simp,
      by simp [List.getLast?_cons]⟩

/-- Neighbours in a row have a common edge. -/
theorem isChain_arc {α : Type*} {f g : α → Option (ℕ × ℕ)} {m : List ℕ} {l r : ℕ} {x₀ x₁ : α}
    {x : Fin m.length → α} (h₀ : f x₀ = some (l, (m ++ [r])[0]'(by simp)))
    (h₁ : g x₁ = some (r, (l :: m)[m.length]'(by simp)))
    (h : ∀ i, g (x i) = some (m[i], (l :: m)[i.1]) ∧
      f (x i) = some (m[i], (m ++ [r])[i.1 + 1]'(by simp))) :
    (x₀ :: (List.ofFn x ++ [x₁])).IsChain fun x y => ∃ z, f x = some z ∧ g y = some z.swap := by
  refine List.isChain_iff_getElem.2 fun i hi => ?_
  have hi : i < m.length + 1 := by simpa using hi
  refine ⟨((l :: m)[i], (m ++ [r])[i]'(by simpa using hi)), ?_, ?_⟩
  · rcases i with _ | i
    · exact h₀
    · have hi : i < m.length := by omega
      simpa [hi] using (h ⟨i, hi⟩).2
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · simpa [hi] using (h ⟨i, hi⟩).1
    · simpa using h₁

/-- Neighbours on a circle of two rows have a common edge. -/
theorem isChain_circle {α : Type*} {f g : α → Option (ℕ × ℕ)} {m : Bool → List ℕ} {l r : ℕ}
    {x₀ x₁ : α} {x : ∀ b, Fin (m b).length → α}
    (h₀ : g x₀ = some (l, (m false ++ [r])[0]'(by simp)) ∧
      f x₀ = some (l, (m true ++ [r])[0]'(by simp)))
    (h₁ : g x₁ = some (r, (l :: m true)[(m true).length]'(by simp)) ∧
      f x₁ = some (r, (l :: m false)[(m false).length]'(by simp)))
    (h : ∀ b i, g (x b i) = some ((m b)[i],
        if b then (l :: m b)[i.1] else (m b ++ [r])[i.1 + 1]'(by simp)) ∧
      f (x b i) = some ((m b)[i],
        if b then (m b ++ [r])[i.1 + 1]'(by simp) else (l :: m b)[i.1])) :
    ((List.ofFn (x false)).reverse ++ x₀ :: (List.ofFn (x true) ++ [x₁])).IsChain fun x y =>
      ∃ z, f x = some z ∧ g y = some z.swap := by
  refine List.isChain_split.2 ⟨?_, isChain_arc h₀.2 h₁.1 fun i => h true i⟩
  have := isChain_arc (f := g) (g := f) h₀.1 h₁.2 fun i => (h false i).symm
  rw [← List.cons_append] at this
  rw [← List.reverse_cons, List.isChain_reverse]
  refine this.left_of_append.imp ?_
  rintro x y ⟨z, hx, hy⟩
  exact ⟨z.swap, hy, by simpa using hx⟩

/-- Two lists of the same length, one of them given by a function. -/
theorem forall₂_ofFn {α β : Type*} {Q : α → β → Prop} {l : List α} {f : Fin l.length → β} :
    l.Forall₂ Q (List.ofFn f) ↔ ∀ i, Q l[i] (f i) := by
  rw [List.forall₂_iff_get]
  simp [Fin.forall_iff]

/-- Different vertices with their hubs. -/
theorem exists_map_eq {α β : Type*} [Nonempty β] {Q : α → β → Prop} {c : List α} {l : List β}
    (h : c.Forall₂ Q l) (hc : c.Nodup) : ∃ F : α → β, c.map F = l ∧ ∀ v ∈ c, Q v (F v) := by
  classical
  induction h with
  | nil => exact ⟨fun _ => Classical.arbitrary β, rfl, by simp⟩
  | @cons a b c l hab h ih =>
    rw [List.nodup_cons] at hc
    obtain ⟨F, rfl, hF⟩ := ih hc.2
    have h' {v : α} (hv : v ∈ c) : Function.update F a b v = F v :=
      Function.update_of_ne (ne_of_mem_of_not_mem hv hc.1) b F
    refine ⟨Function.update F a b, ?_, fun v hv => ?_⟩
    · rw [List.map_cons, Function.update_self]
      exact congrArg _ (List.map_congr_left fun v hv => h' hv)
    · rcases List.mem_cons.1 hv with rfl | hv
      · rwa [Function.update_self]
      · rw [h' hv]
        exact hF v hv

/-- The vertices of a circle are joined in their order. -/
theorem exists_joinSteps {S : StratifiedComplex (HigherLabel P E) 1} {I : Finset ι}
    [LeftRigidCategory (regionProduct E I).carrier] {c : List ℕ} (hc : c.Nodup)
    {l : List (RowHub (ℕ × ℕ) fun w : WallAmong P I => (w.mon E).X)}
    {G : RowHub (ℕ × ℕ) fun w : WallAmong P I => (w.mon E).X}
    (h : c.Forall₂ (fun v F => IsVertexHub S I v F.hub) (l ++ [G]))
    (hl : (l ++ [G]).IsChain RowHub.Touches) :
    ((l ++ [G]).flatMap fun F => F.back ++ F.front).Nodup ∧
      (l.foldr RowHub.attach G).back.Pairwise (fun x y => c.idxOf y.1 ≤ c.idxOf x.1) ∧
      (l.foldr RowHub.attach G).front.Pairwise (fun x y => c.idxOf x.1 ≤ c.idxOf y.1) ∧
      ∃ F : ℕ → WallHub P E I, (∀ v ∈ c, IsVertexHub S I v (F v)) ∧
        Relation.ReflTransGen (Hub.JoinStep (regionProduct E I).twist)
          (c.toFinset.val.map fun v => Quotient.mk _ (F v))
          {Quotient.mk _ (l.foldr RowHub.attach G).hub} := by
  have : Nonempty (RowHub (ℕ × ℕ) fun w : WallAmong P I => (w.mon E).X) := ⟨G⟩
  obtain ⟨F, hF, hF'⟩ := exists_map_eq h hc
  have hv' {v : ℕ} (hv : v ∈ c) {x} (hx : x ∈ (F v).back ++ (F v).front) : v = x.1 :=
    (((hF' v hv).mem_ends.2 x).1 hx).1
  have hn : ((l ++ [G]).flatMap fun F => F.back ++ F.front).Nodup := by
    rw [← hF, List.flatMap_map, List.nodup_flatMap]
    refine ⟨fun v hv => (hF' v hv).mem_ends.1, hc.pairwise_of_forall_ne
      fun v hv w hw hvw x hx hx' => hvw ((hv' hv hx).trans (hv' hw hx').symm)⟩
  have ho := RowHub.pairwise_foldr (G := G) (l := l) (z := fun x => (c.idxOf x.1 : ℤ)) (by
    rw [← hF, List.forall_mem_map]
    exact fun v hv x hx y hy => by rw [← hv' hv hx, ← hv' hv hy]) (by
    rw [← hF, List.pairwise_map]
    refine (List.pairwise_iff_getElem.2 fun i j hi hj hij => ?_)
    intro x hx y hy
    rw [← hv' (List.getElem_mem hi) hx, ← hv' (List.getElem_mem hj) hy, hc.idxOf_getElem,
      hc.idxOf_getElem]
    exact_mod_cast hij)
  simp only [Nat.cast_le] at ho
  refine ⟨hn, ho.1, ho.2, fun v => (F v).hub, hF', ?_⟩
  have h := RowHub.joinSteps_foldr (regionProduct E I).isTwist hl hn 0
  rw [← hF, List.map_map, add_zero] at h
  rw [List.toFinset_val, hc.dedup]
  exact h

end FurtherNotions.RTDefect

end
