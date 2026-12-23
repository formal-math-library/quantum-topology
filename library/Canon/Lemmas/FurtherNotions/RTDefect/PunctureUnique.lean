/-
The decorations of the points of decorated spheres.
-/
import Canon.Lemmas.DefectTQFT.Bord.ModelFacets
import Canon.Lemmas.DefectTQFT.Gray.Realise.AdjacencyReading
import Canon.Lemmas.FurtherTheory.RTDefect.PiercedSphere
import Canon.Lemmas.FurtherTheory.RTDefect.Puncture
import Canon.Lemmas.FurtherTheory.RTDefect.StarOrder
import Canon.Lemmas.FurtherNotions.RTDefect.MarkRegions

/-!
# Punctures are determined by their tangent vectors

On a decorated sphere the neighbours of a vertex have one order.  So a tangent vector fixes the
order of the walls at a puncture, and with them the strand.

## Main results

* `FurtherNotions.RTDefect.eq_of_isPuncture`: the strand and the walls at a puncture.
* `FurtherNotions.RTDefect.existsUnique_isPuncture`: every point of a wall is a puncture.
-/

open CategoryTheory MonoidalCategory TensorCat DefectTQFT DefectTQFT.RTDefect
open DefectTQFT.StratifiedComplex FurtherTheory FurtherTheory.RTDefect

noncomputable section

universe v

namespace FurtherNotions.RTDefect

variable {k : Type v} [Field k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}
  {P : ∀ i j, FoldedProduct k (θ i) (θ j)}
  {E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a)}
  {S : StratifiedComplex (rtLabels P E PEmpty.{v + 2}) 1}

/-- On either side of an edge there is one triangle. -/
theorem eq_of_triangles (hS : ∀ v ∈ S.vertices, IsModelledAt (higherData P E).adjacency S v)
    {p u t t' : ℕ} {ε : ℤˣ} (hn : [p, u, t].Nodup) (hn' : [p, u, t'].Nodup)
    (h : {p, u, t} ∈ S.faces ∧
      S.orient {p, u, t} * shuffleSign {p} {u} * shuffleSign {p, u} {t} = ε)
    (h' : {p, u, t'} ∈ S.faces ∧
      S.orient {p, u, t'} * shuffleSign {p} {u} * shuffleSign {p, u} {t'} = ε) : t = t' := by
  have hpu : p ≠ u := fun e => by simp [e] at hn
  have hf : {p, u} ∈ S.faces := S.isSome_of_subset h.1 (by
    intro a
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto) (by simp)
  have hu : u ∈ (S.link p).vertices := mem_faces_link.2 ⟨by simpa using hpu, by simp, hf⟩
  have hp : p ∈ S.vertices := mem_vertices_of_mem hf (by simp)
  obtain ⟨Λ, hΛ⟩ : ∃ Λ, IsSignedPair ((S.link p).link u) Λ := by
    rcases link_cases (S := S.link p) (src := WallLabel.source) (tgt := WallLabel.target)
      (fun m hm => PointDefects.isModelledAt_link (D := higherData P E) (hS p hp) hm)
      (fun _ => rfl) hu with ⟨_, -, h⟩ | ⟨_, -, h⟩ <;> exact ⟨_, h⟩
  have key {t : ℕ} (hn : [p, u, t].Nodup) (h : {p, u, t} ∈ S.faces ∧
      S.orient {p, u, t} * shuffleSign {p} {u} * shuffleSign {p, u} {t} = ε) :
      t ∈ ((S.link p).link u).vertices ∧ ((S.link p).link u).orient {t} = -ε := by
    have hpt : p ≠ t := fun e => by simp [e] at hn
    have hut : u ≠ t := fun e => by simp [e] at hn
    have h₁ : {u, t} ∈ (S.link p).faces := mem_faces_link.2
      ⟨by simpa using ⟨hpu, hpt⟩, by simp, h.1⟩
    have h₂ : t ∈ ((S.link p).link u).vertices := mem_faces_link.2 ⟨by simpa using hut, by simp, h₁⟩
    have h₃ := hΛ.label_eq h₂
    have htop := (eq_singleton_of_label h₃).2
    have h₄ : ((S.link p).link u).orient {t} = (S.link p).orient {u, t} * shuffleSign {t} {u} :=
      orient_link htop.2
    have h₅ : (S.link p).orient {u, t} = S.orient {p, u, t} * shuffleSign {u, t} {p} :=
      orient_link ⟨_, (label_link_of_mem h₂).symm.trans h₃, by
        rw [Finset.card_pair hut, htop.1]; rfl⟩
    refine ⟨h₂, ?_⟩
    rw [h₄, h₅, ← h.2, shuffleSign_insert_left (by simpa using hut),
      shuffleSign_insert_left (by simpa using hpu), shuffleSign_singleton_swap hpt,
      shuffleSign_singleton_swap hut, shuffleSign_singleton_swap hpu]
    generalize S.orient {p, u, t} = a
    generalize shuffleSign {u} {p} = b
    generalize shuffleSign {t} {p} = c
    generalize shuffleSign {t} {u} = d
    revert a b c d
    decide
  obtain ⟨a, -, -, ha⟩ := hΛ (-ε)
  obtain ⟨h₁, h₂⟩ := key hn h
  obtain ⟨h₁', h₂'⟩ := key hn' h'
  exact (ha _ h₁ h₂).trans (ha _ h₁' h₂').symm

/-- From one neighbour on there is one order of all neighbours of a vertex. -/
theorem eq_of_stars (hS : ∀ v ∈ S.vertices, IsModelledAt (higherData P E).adjacency S v) {p : ℕ}
    {ε : ℤˣ} : ∀ {a : ℕ} {l l' : List ℕ}, (p :: a :: l).Nodup → (p :: a :: l').Nodup →
      (a :: l).IsChain (fun u w => {p, u, w} ∈ S.faces ∧
        S.orient {p, u, w} * shuffleSign {p} {u} * shuffleSign {p, u} {w} = ε) →
      (a :: l').IsChain (fun u w => {p, u, w} ∈ S.faces ∧
        S.orient {p, u, w} * shuffleSign {p} {u} * shuffleSign {p, u} {w} = ε) →
      l.length = l'.length → l = l'
  | _, [], [], _, _, _, _, _ => rfl
  | a, b :: l, b' :: l', hn, hn', hc, hc', hl => by
    obtain rfl : b = b' := eq_of_triangles hS (hn.sublist (by simp)) (hn'.sublist (by simp))
      (List.isChain_cons_cons.1 hc).1 (List.isChain_cons_cons.1 hc').1
    exact congrArg _ (eq_of_stars hS (hn.sublist (by simp)) (hn'.sublist (by simp))
      (List.isChain_cons_cons.1 hc).2 (List.isChain_cons_cons.1 hc').2 (Nat.succ.inj hl))

/-- The order around a vertex can begin at any neighbour in it. -/
theorem exists_star {L : Fin 4 → Type*} {S : StratifiedComplex L 1} {p v : ℕ} {l star : List ℕ}
    {r : ℕ → ℕ → Prop} (hs : (v :: l).Sublist star) (hn : star.Nodup)
    (hm : ∀ u, u ∈ star ↔ u ≠ p ∧ {p, u} ∈ S.faces) (hc : Cycle.Chain r star) :
    ∃ T : List ℕ, l.Sublist T ∧ (p :: v :: T).Nodup ∧
      (∀ u, u ∈ v :: T ↔ u ≠ p ∧ {p, u} ∈ S.faces) ∧ Cycle.Chain r (v :: T : List ℕ) := by
  obtain ⟨s, s', rfl, hv, hl⟩ := List.cons_sublist_iff.1 hs
  obtain ⟨q, q', rfl⟩ := List.append_of_mem hv
  have hr : q ++ v :: q' ++ s' ~r v :: (q' ++ s' ++ q) := by
    simpa using List.isRotated_append (l := q) (l' := v :: q' ++ s')
  have hm' (u : ℕ) : u ∈ v :: (q' ++ s' ++ q) ↔ u ≠ p ∧ {p, u} ∈ S.faces :=
    hr.perm.mem_iff.symm.trans (hm u)
  exact ⟨q' ++ s' ++ q, hl.trans (by simp), List.nodup_cons.2 ⟨fun h => ((hm' p).1 h).1 rfl,
    hr.perm.nodup_iff.1 hn⟩, hm', Cycle.coe_eq_coe.2 hr ▸ hc⟩

/-- The walls at a vertex have one order from a tangent vector on. -/
theorem eq_of_isAround (hS : ∀ v ∈ S.vertices, IsModelledAt (higherData P E).adjacency S v)
    {p v : ℕ} {ε : ℤˣ} {l l' : List ℕ} (h : IsAround S p ε (v :: l)) (h' : IsAround S p ε (v :: l'))
    (hl : ∀ u, u ∈ l ↔ u ∈ l') : l = l' := by
  obtain ⟨-, _, h₀, h₁, h₂, h₃⟩ := h
  obtain ⟨T, h₁, hn, hm, hc⟩ := exists_star h₀ h₁ h₂ h₃
  obtain ⟨-, _, h₀', h₁', h₂', h₃'⟩ := h'
  obtain ⟨T', h₁', hn', hm', hc'⟩ := exists_star h₀' h₁' h₂' h₃'
  have hT := (List.nodup_cons.1 (List.nodup_cons.1 hn).2).2
  have hT' := (List.nodup_cons.1 (List.nodup_cons.1 hn').2).2
  have hp : (v :: T).Perm (v :: T') := (List.perm_ext_iff_of_nodup (List.nodup_cons.1 hn).2
    (List.nodup_cons.1 hn').2).2 fun u => (hm u).trans (hm' u).symm
  obtain rfl := eq_of_stars hS hn hn' (isChain_of_cycle hc) (isChain_of_cycle hc')
    (Nat.succ.inj hp.length_eq)
  have key {m m' : List ℕ} (h : m.Sublist T) (h' : m'.Sublist T) (hm : ∀ u, u ∈ m ↔ u ∈ m') :
      m = T.filter (· ∈ m') := by
    have e : m = m.filter (· ∈ m') :=
      (List.filter_eq_self.2 fun u hu => decide_eq_true ((hm u).1 hu)).symm
    have hs : m.Sublist (T.filter (· ∈ m')) := e ▸ h.filter _
    refine hs.eq_of_length (List.Perm.length_eq ((List.perm_ext_iff_of_nodup (hT.sublist h)
      (hT.filter _)).2 fun u => ?_))
    simp only [List.mem_filter, decide_eq_true_eq, hm]
    exact (and_iff_right_of_imp fun hu => h'.subset hu).symm
  exact (key h₁ h₁' hl).trans (key h₁' h₁' fun _ => Iff.rfl).symm

variable {R : Finset ι} {τ : Set (ℕ × ℤˣ)} {p v : ℕ} {X X' : StrandLabel P E R} {ε : ℤˣ}
  {ends ends' : List ℕ}

/-- The walls at a puncture are all those at the point. -/
theorem mem_ends_iff (h : IsPuncture S τ p X v ε ends) (u : ℕ) : u ∈ ends ↔ IsWallEdge S p u := by
  refine ⟨fun hu => ?_, fun hu => (List.mem_cons.1 (h.isAround.1 u hu)).resolve_left ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hu
    obtain ⟨-, star, hs, -, hm, -⟩ := h.isAround
    exact ⟨((hm _).1 (hs.subset (List.mem_cons_of_mem v hu))).1.symm, _,
      (h.label_ends.get hi (h.label_ends.length_eq ▸ hi)).1⟩
  · rintro rfl
    obtain ⟨c, hc⟩ := h.exists_region
    obtain ⟨-, w, hw⟩ := hu
    exact absurd (congrArg (fun z : Σ i, HigherLabel P E i => (z.1 : ℕ))
      (Option.some.inj (hc.symm.trans hw))) (by norm_num)

/-- The tangent vector and the orientation at a puncture determine the strand and the order of its
walls. -/
theorem eq_of_isPuncture (hS : ∀ v ∈ S.vertices, IsModelledAt (higherData P E).adjacency S v)
    (h : IsPuncture S τ p X v ε ends) (h' : IsPuncture S τ p X' v ε ends') :
    X = X' ∧ ends = ends' := by
  obtain rfl := eq_of_isAround hS h.isAround h'.isAround fun u =>
    (mem_ends_iff h u).trans (mem_ends_iff h' u).symm
  refine ⟨?_, rfl⟩
  match X, h with
  | .inl x, h =>
    obtain ⟨_, rfl⟩ := eq_of_isPuncture_line h' h.label_point.1
    rfl
  | .inr (w, s), h =>
    obtain ⟨_, s', rfl⟩ := eq_of_isPuncture_wall h' h.label_point.1
    have h₁ := h.label_ends
    have h₂ := h'.label_ends
    obtain ⟨a, l, ⟨-, ha⟩, -, rfl⟩ := List.forall₂_cons_right_iff.1 h₁
    obtain ⟨⟨-, ha'⟩, -⟩ := List.forall₂_cons.1 h₂
    have aux : ∀ s s' ε : ℤˣ, (-s = ε ↔ -s' = ε) → s = s' := by decide
    obtain rfl := aux s s' ε (ha.symm.trans ha')
    rfl

/-- An edge in a wall runs into a vertex if it is a positive point of the circle around it. -/
theorem isInward_iff {u : ℕ} {w : WallLabel P} (h : (S.link p).label {u} = some ⟨2, w⟩) :
    IsInward S p u ↔ (S.link p).orient {u} = 1 := by
  have h' : (S.link p).orient {u} = S.orient {p, u} * shuffleSign {u} {p} :=
    orient_link ⟨_, h, rfl⟩
  rw [h', IsInward]
  generalize S.orient {p, u} = a
  generalize shuffleSign {u} {p} = b
  revert a b
  decide

/-- At a point of a wall two edges run in the wall, one to the point and one from it. -/
theorem exists_wallEdges (hS : ∀ v ∈ S.vertices, IsModelledAt (higherData P E).adjacency S v)
    {w : WallLabel P} (hp : S.label {p} = some ⟨2, w⟩) :
    ∃ a b, a ≠ b ∧ (∀ u, IsWallEdge S p u ↔ u = a ∨ u = b) ∧
      ∀ u, IsWallEdge S p u → S.label {p, u} = some ⟨2, w⟩ ∧ (IsInward S p u ↔ u = a) := by
  have hV : p ∈ S.vertices := mem_faces.2 (by rw [hp]; rfl)
  have hF := frontier_of_isModelledAt (higherData P E).exists_isDefectSphere S hS
  obtain ⟨a, b, hab, hl, ho⟩ : (S.link p).HasTwoPoints ⟨2, w⟩ := by
    obtain ⟨z, o, hz, -, ⟨hl, -⟩ | ⟨j, y, ε, K, rfl, -, -, -, -, e⟩⟩ := hS p hV
    · exact absurd (congrArg (fun y : Σ i, rtLabels P E PEmpty.{v + 2} i => (y.1 : ℕ))
        (Option.some.inj (hz.symm.trans hp))) (by rw [hl]; norm_num)
    obtain ⟨rfl, hy⟩ : j = 2 ∧ HEq y w := by
      obtain ⟨h, h'⟩ := Sigma.mk.inj_iff.1 (Option.some.inj (hz.symm.trans hp))
      exact ⟨Fin.castSucc_injective _ h, h'⟩
    obtain rfl := eq_of_heq hy
    obtain ⟨e⟩ := e
    exact (hasTwoPoints_joinSphere (x := (⟨2, y⟩ : Σ i, rtLabels P E PEmpty.{v + 2} i)) o K
      rfl).of_iso e rfl
  have hu (u : ℕ) : IsWallEdge S p u ↔ (S.link p).label {u} = some ⟨2, w⟩ := by
    constructor
    · rintro ⟨hne, w', hw⟩
      have h : {u} ∈ (S.link p).faces := mem_faces_link.2
        ⟨by simpa using hne, by simp, mem_faces.2 (by rw [hw]; rfl)⟩
      refine (label_link_of_mem h).trans (hw.trans ?_)
      exact (hF hw (by simp) hp).elim (fun h => congrArg some h.symm) fun h => (lt_irrefl _ h).elim
    · intro h
      have hf : {u} ∈ (S.link p).faces := mem_faces.2 (by rw [h]; rfl)
      exact ⟨by simpa using (mem_faces_link.1 hf).1, w, (label_link_of_mem hf).symm.trans h⟩
  have key {a b : ℕ} (hab : a ≠ b) (hl : ∀ d, (S.link p).label {d} = some ⟨2, w⟩ ↔ d = a ∨ d = b)
      (ha : (S.link p).orient {a} = 1) (hb : (S.link p).orient {b} = -1) :
      ∃ a b, a ≠ b ∧ (∀ u, IsWallEdge S p u ↔ u = a ∨ u = b) ∧
        ∀ u, IsWallEdge S p u → S.label {p, u} = some ⟨2, w⟩ ∧ (IsInward S p u ↔ u = a) := by
    refine ⟨a, b, hab, fun u => (hu u).trans (hl u), fun u h =>
      ⟨?_, (isInward_iff ((hu u).1 h)).trans ?_⟩⟩
    · have h' := (hu u).1 h
      exact (label_link_of_mem (mem_faces.2 (by rw [h']; rfl))).symm.trans h'
    · rcases (hl u).1 ((hu u).1 h) with rfl | rfl
      · simpa using ha
      · simp [hb, hab.symm]
  rcases Int.units_eq_one_or ((S.link p).orient {a}) with h | h <;> rw [h] at ho
  · exact key hab hl h ho
  · exact key hab.symm (fun d => (hl d).trans or_comm) (ho.trans (neg_neg 1)) h

/-- Every point of a wall is made into a puncture by a tangent vector that leaves the wall, which
is one of the two normals. -/
theorem existsUnique_isPuncture (hS : IsDefectSphere (higherData P E).adjacency (i := 0) S)
    {w : WallAmong P R} (hp : S.label {p} = some ⟨2, w.1⟩) (hτ : (p, ε) ∈ τ) {c : ι}
    (hv : S.label {p, v} = some ⟨3, c⟩) :
    ∃! s : ℤˣ, ∃ ends, IsPuncture S τ p (.inr (w, s)) v ε ends := by
  obtain ⟨A⟩ := exists_adjacencyReading (higherData P E)
  obtain ⟨Q⟩ := exists_cyclicOrder (isDefectSphere_link hS (mem_faces.2 (by rw [hp]; rfl)))
    A.adjacency_surface
  obtain ⟨a, b, hab, hl, hi⟩ := exists_wallEdges hS.1 hp
  have hne {u : ℕ} (hu : IsWallEdge S p u) : u ≠ v := by
    rintro rfl
    exact absurd (congrArg (fun z : Σ i, HigherLabel P E i => (z.1 : ℕ))
      (Option.some.inj (hv.symm.trans (hi _ hu).1))) (by norm_num)
  have ha := (hl a).2 (.inl rfl)
  have hb := (hl b).2 (.inr rfl)
  have hpv : p ≠ v := by
    rintro rfl
    rw [Finset.pair_eq_singleton] at hv
    exact absurd (congrArg (fun z : Σ i, HigherLabel P E i => (z.1 : ℕ))
      (Option.some.inj (hv.symm.trans hp))) (by norm_num)
  have hmem {u : ℕ} {x} (hne : p ≠ u) (hu : S.label {p, u} = some x) : u ∈ (S.link p).vertices :=
    mem_faces_link.2 ⟨by simpa using hne, by simp, mem_faces.2 (by rw [hu]; rfl)⟩
  obtain ⟨_, h₀, h₁, h₂, h₃⟩ := Q.exists_star (hmem hpv hv) (hmem ha.1 (hi a ha).1) (hne ha).symm ε
  obtain ⟨T, -, hn, hm, hc⟩ := exists_star h₀ h₁ h₂ h₃
  have hT {u : ℕ} (hu : IsWallEdge S p u) : u ∈ T :=
    (List.mem_cons.1 ((hm u).2 ⟨hu.1.symm, mem_faces.2 (by rw [(hi u hu).1]; rfl)⟩)).resolve_left
      (hne hu)
  have key {x y : ℕ} {s : ℤˣ} (hxy : [x, y].Sublist T) (hw' : ∀ u, IsWallEdge S p u ↔ u = x ∨ u = y)
      (hx : x = a ↔ -s = ε) (hy : y = a ↔ s = ε) : IsPuncture S τ p (.inr (w, s)) v ε [x, y] := by
    have hx' := hi x ((hw' x).2 (.inl rfl))
    have hy' := hi y ((hw' y).2 (.inr rfl))
    exact ⟨⟨hp, hτ⟩, ⟨c, hv⟩, ⟨fun u hu => by simpa using .inr ((hw' u).1 hu), _, hxy.cons_cons v,
      (List.nodup_cons.1 hn).2, hm, hc⟩, .cons ⟨hx'.1, hx'.2.trans hx⟩
        (.cons ⟨hy'.1, hy'.2.trans hy⟩ .nil)⟩
  have hε : -ε ≠ ε := (by decide : ∀ ε : ℤˣ, -ε ≠ ε) ε
  obtain ⟨s, hs⟩ : ∃ s : ℤˣ, ∃ ends, IsPuncture S τ p (.inr (w, s)) v ε ends := by
    obtain ⟨q, q', rfl⟩ := List.append_of_mem (hT ha)
    rcases List.mem_append.1 (hT hb) with h | h
    · exact ⟨ε, _, key (x := b) (y := a) (((List.singleton_sublist.2 h).append
        (List.singleton_sublist.2 List.mem_cons_self))) (fun u => (hl u).trans or_comm)
          (iff_of_false hab.symm hε) (iff_of_true rfl rfl)⟩
    · exact ⟨-ε, _, key (x := a) (y := b) (((List.singleton_sublist.2
        ((List.mem_cons.1 h).resolve_left hab.symm)).cons_cons a).trans
          (List.sublist_append_right _ _)) hl (iff_of_true rfl (neg_neg ε))
            (iff_of_false hab.symm hε)⟩
  refine ⟨s, hs, fun s' ⟨_, h'⟩ => ?_⟩
  obtain ⟨_, h⟩ := hs
  exact (congrArg Prod.snd (Sum.inr.inj (eq_of_isPuncture hS.1 h h').1)).symm

end FurtherNotions.RTDefect

end
