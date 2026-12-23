/-
Isotopic webs are isomorphic 1-morphisms of the foam 2-category.
-/
import Canon.Lemmas.FoamCategories.SpaceFoam.Presentation

/-!
# Isotopic webs are isomorphic

A left-directed foam all of whose slices are webs is an isotopy of left-directed webs in the plane.
During the isotopy two vertices may lie over the same point when some open cut separates them, and
then they may change their order.

## Main definitions

* `FoamCat.SpaceFoam.IsWebIsotopy`: all slices of a foam are webs.
* `FoamCat.SpaceFoam.IsWebAt`: a 1-morphism is the web shown at some height.

## Main results

* `FoamCat.SpaceFoam.nonempty_iso_of_isotopic`: isotopic webs are isomorphic 1-morphisms.
* `FoamCat.SpaceFoam.exists_isWebAt`: every 1-morphism which does not leave the labels is a web in
  the plane.
* `FoamCat.SpaceFoam.IsWebIsotopy.exists_isWebAt`: every web in the plane is a 1-morphism.
-/

universe u

open CategoryTheory PresentedBicategory Set Filter Topology
open scoped ContDiff symmDiff

namespace FoamCat.SpaceFoam

section Words

variable {O : Finset ℕ} {x y : List ℕ} {N n : ℕ}

/-- Two neighbouring letters of a word change their places if an open cut separates them. -/
def Swap (O : Finset ℕ) (x y : List ℕ) : Prop :=
  ∃ u c d v m, m ∈ openAt O v ∧ Separates m [c, d] ∧ x = u ++ [c, d] ++ v ∧ y = u ++ [d, c] ++ v

theorem Swap.openAt_eq (h : Swap O x y) : openAt O x = openAt O y := by
  obtain ⟨u, c, d, v, m, -, -, rfl, rfl⟩ := h
  simp [openAt_append, symmDiff_right_comm]

instance : Std.Symm (Swap O) where
  symm := by
    rintro _ _ ⟨u, c, d, v, m, hm, hs, rfl, rfl⟩
    exact ⟨u, d, c, v, m, hm, by simpa [Separates, and_comm, or_comm] using hs, rfl, rfl⟩

theorem Swap.isLevel (h : Swap O x y) (hx : IsLevel N n O x) : IsLevel N n O y := by
  obtain ⟨u, c, d, v, m, hm, hs, rfl, rfl⟩ := h
  exact ((layers_bigon u v hm hs).2 hx).1.2.1

variable {k : Type u} [CommRing k] {v : Bool} {a b : FoamTwoCategory k n v} {f g : a ⟶ b}

open FoamTwoCategory

/-- Two such words are isomorphic webs: seams which an open cut separates and which cross twice form
the same foam as seams which do not cross. -/
theorem Swap.nonempty_iso (h : Swap O x y) (hx : IsLevel N n O x)
    (ha : eraseObject (label a) = region 0 N O) (hf : word f = web N O x)
    (hg : word g = web N O y) : Nonempty (f ≅ g) := by
  obtain ⟨u, c, d, w, m, hm, hs, rfl, rfl⟩ := h
  have key {c d : ℕ} {f g : a ⟶ b} (hs : Separates m [c, d])
      (hx : IsLevel N n O (u ++ [c, d] ++ w)) (hf : word f = web N O (u ++ [c, d] ++ w))
      (hg : word g = web N O (u ++ [d, c] ++ w)) :
      pictureCell k N O [(u, .cross c d, w)] ∈ cellsBetween f g ∧
        foam f g (pictureCell k N O [(u, .cross c d, w)]) ≫
          foam g f (pictureCell k N O [(u, .cross d c, w)]) = 𝟙 f := by
    obtain ⟨h₁, h₂⟩ := (layers_bigon u w hm hs).2 hx
    have m₁ : pictureCell k N O [(u, .cross c d, w)] ∈ cellsBetween f g := by
      rw [cellsBetween, ha, hf, hg]
      exact pictureCell_mem ⟨rfl, rfl⟩ (by simpa using h₁)
    have m₂ : pictureCell k N O [(u, .cross d c, w)] ∈ cellsBetween g f := by
      rw [cellsBetween, ha, hf, hg]
      exact pictureCell_mem ⟨rfl, rfl⟩ (by simpa using h₂)
    refine ⟨m₁, (foam_comp m₁ m₂).trans (.trans ?_ (foam_one f))⟩
    rw [foam_eq_foam_iff (mul_mem_cells m₁ m₂) (one_mem_cells _ _), ← pictureCell_append, ha, hf]
    refine ideal_le_ideal (fun _ _ _ ρ h => mem_ideal_of_mem ?_) _ _
      ((Move.bigon u w hm hs).foamEq (k := k) (x := u ++ [c, d] ++ w) (y := u ++ [c, d] ++ w)
        (by simp [Node.dom, Node.cod]) rfl hx (by simp [h₁, h₂]))
    cases v
    exacts [h, .inl h]
  exact ⟨⟨_, _, (key hs hx hf hg).2, (key (by simpa [Separates, and_comm, or_comm] using hs)
    (Swap.isLevel ⟨u, c, d, w, m, hm, hs, rfl, rfl⟩ hx) hg hf).2⟩⟩

/-- Words that arise from each other by such changes of places are isomorphic webs. -/
theorem nonempty_iso_of_swaps (h : Relation.ReflTransGen (Swap O) x y) (hx : IsLevel N n O x)
    (ha : eraseObject (label a) = region 0 N O) (hf : word f = web N O x)
    (hg : word g = web N O y) : Nonempty (f ≅ g) := by
  induction h using Relation.ReflTransGen.head_induction_on generalizing f with
  | refl => exact ⟨eqToIso (ZeroWords.Hom.ext (hf.trans hg.symm))⟩
  | @head x z h _ ih =>
    have hb : region 0 N (openAt O x) = eraseObject (label b) := by
      rw [← wordAct_web hx, ← ha, ← hf]
      refine (wordAct_word f).resolve_right fun h' => ?_
      rw [ha, hf, wordAct_web hx] at h'
      exact Option.some_ne_none _ h'
    let e : a ⟶ b := FoamTwoCategory.web (web N O z)
      (by rw [ha, wordAct_web (h.isLevel hx), ← h.openAt_eq, hb])
    obtain ⟨i⟩ := h.nonempty_iso (f := f) (g := e) hx ha hf rfl
    obtain ⟨j⟩ := ih (f := e) (h.isLevel hx) rfl
    exact ⟨i ≪≫ j⟩

end Words

/-! ### The vertices of a web -/

/-- Two lists differ by one change of places of neighbours which `r` relates in both directions. -/
def Tie {α : Type*} (r : α → α → Prop) (L L' : List α) : Prop :=
  ∃ u p q w, r p q ∧ r q p ∧ L = u ++ p :: q :: w ∧ L' = u ++ q :: p :: w

/-- Two sorted lists of the same elements differ by such changes of places. -/
theorem reflTransGen_tie {α : Type*} {r : α → α → Prop} {L L' : List α} (h : L.Perm L')
    (hL : L.Pairwise r) (hL' : L'.Pairwise r) : Relation.ReflTransGen (Tie r) L L' := by
  have cons {p : α} {L L' : List α} (h : Relation.ReflTransGen (Tie r) L L') :
      Relation.ReflTransGen (Tie r) (p :: L) (p :: L') := h.lift (p :: ·) <| by
    rintro _ _ ⟨u, p', q, w, h, h', rfl, rfl⟩
    exact ⟨p :: u, p', q, w, h, h', rfl, rfl⟩
  induction L generalizing L' with
  | nil => rw [List.nil_perm.1 h]
  | cons p L ih =>
    obtain ⟨A, B, rfl⟩ := List.append_of_mem (h.subset (List.mem_cons_self ..))
    have h₁ := (h.trans List.perm_middle).cons_inv
    rw [List.pairwise_cons] at hL
    rw [List.pairwise_append, List.pairwise_cons] at hL'
    refine (cons (ih h₁ hL.2 (List.pairwise_append.2 ⟨hL'.1, hL'.2.1.2, fun a ha b hb =>
      hL'.2.2 a ha b (.tail _ hb)⟩))).trans ?_
    have hA : ∀ a ∈ A, r p a ∧ r a p := fun a ha =>
      ⟨hL.1 a (h₁.symm.subset (by simp [ha])), hL'.2.2 a ha p (.head _)⟩
    clear * - hA cons
    induction A with
    | nil => exact .refl
    | cons a A ih =>
      rw [List.forall_mem_cons] at hA
      exact .head ⟨[], p, a, A ++ B, hA.1.1, hA.1.2, rfl, rfl⟩ (cons (ih hA.2))

variable {ι : Type} {κ : ι → ℕ × ℕ × ℕ} {F : SpaceFoam ι} {N : ℕ} {t : ℝ} {L L' : List (ℝ × ℕ)}

/-- The list `L` of the vertices at the height `t` from left to right, those over one point in any
order: the places and the cuts. -/
structure IsListing (F : SpaceFoam ι) (t : ℝ) (L : List (ℝ × ℕ)) : Prop where
  sorted : L.Pairwise fun p q => p.1 ≤ q.1
  nodup : L.Nodup
  mem_iff : ∀ x k, (x, k) ∈ L ↔ F.gap k ⟨x, t⟩ = 0

/-- All slices of a foam are webs, two vertices of which lie over the same point only if an open cut
separates them. -/
structure IsWebIsotopy (F : SpaceFoam ι) : Prop where
  dx_ne_zero : ∀ k z, F.gap k z = 0 → dx (F.gap k) z ≠ 0
  exists_pos : ∀ k l z, k < l → F.gap k z = 0 → F.gap l z = 0 → ∃ m, k < m ∧ m < l ∧ 0 < F.gap m z

theorem mem_openAt_filter {O : Finset ℕ} {m : ℕ} (w : List ℕ) :
    m ∈ openAt O (w.filter (· = m)) ↔ m ∈ openAt O w := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    by_cases h : c = m
    · simp [h, Finset.mem_symmDiff, ih]
    · simp [h, Finset.mem_symmDiff, ih, Ne.symm h]

/-- The open cuts over the vertices of a web. -/
theorem IsListing.mem_openAt (hF : F.IsLeftDirected κ N) (hup : F.IsWebIsotopy) {u w : List (ℝ × ℕ)}
    (h : F.IsListing t (u ++ w)) {x : ℝ} {m : ℕ} (hu : ∀ p ∈ u, p.1 ≤ x) (hw : ∀ p ∈ w, x ≤ p.1)
    (hm : 0 < m ∧ m < N) (hx : F.gap m ⟨x, t⟩ ≠ 0) :
    m ∈ openAt (F.openRight N) (w.map Prod.snd) ↔ 0 < F.gap m ⟨x, t⟩ := by
  let G : SpaceFoam Empty := ⟨fun k => if k = m then F.gap m else fun _ => 1, Empty.elim⟩
  have hm' : G.gap m = F.gap m := if_pos rfl
  have hG : ∀ {k z}, G.gap k z = 0 ↔ k = m ∧ F.gap m z = 0 := fun {k z} => by
    by_cases hk : k = m <;> simp [G, hk]
  have hside : ∀ {y k}, 1 ≤ y → G.gap k ⟨y, t⟩ ≠ 0 := fun hy hk =>
    hF.side m _ (hy.trans (le_abs_self _)) (hG.1 hk).2
  have hs : G.IsSlice (Ioi x) t ((w.filter (·.2 = m)).map Prod.snd) := isSlice_iff.2
    ⟨⟨_, rfl, ?_, fun y k => ?_⟩, fun y _ k hk => ?_, fun i => i.elim⟩
  · have key := hs.mem_openAt_iff (m := m) (O := F.openRight N) (fun k => ?_) (le_max_left x 1)
      (fun y k hk => ⟨fun hy => ⟨le_of_lt hy, ?_⟩, fun hy => hy.1.lt_of_ne ?_⟩)
      (fun k hk => hx (hG.1 hk).2) (fun k => hside (le_max_right x 1)) ?_
    · rw [← mem_openAt_filter, List.filter_map, ← hm']
      exact key
    · by_cases hk : k = m <;> simp [G, hk, hF.smooth, contDiff_const]
    · exact (not_le.1 fun h => hside h hk).le.trans (le_max_right x 1)
    · rintro rfl
      exact hx (hG.1 hk).2
    · rw [hm', hF.mem_openRight_iff hm t]
      exact hF.pos_iff (le_max_right x 1) fun y hy => hF.side m _ (hy.1.trans (le_abs_self _))
  · have hsub : (w.filter (·.2 = m)).Sublist (u ++ w) :=
      List.filter_sublist.trans (List.sublist_append_right u w)
    refine List.pairwise_map.2 (((h.sorted.and h.nodup).sublist hsub).imp_of_mem ?_)
    intro p q hp hq hpq
    refine hpq.1.lt_of_ne fun e => hpq.2 (Prod.ext e ?_)
    rw [of_decide_eq_true (List.mem_filter.1 hp).2, of_decide_eq_true (List.mem_filter.1 hq).2]
  · rw [List.mem_filter, hG, decide_eq_true_eq]
    constructor
    · rintro ⟨hy, rfl, hk⟩
      refine ⟨(List.mem_append.1 ((h.mem_iff y k).2 hk)).resolve_left fun h => ?_, rfl⟩
      exact (hu _ h).not_gt hy
    · rintro ⟨hy, rfl⟩
      have hk := (h.mem_iff y k).1 (List.mem_append_right _ hy)
      exact ⟨(hw _ hy).lt_of_ne fun e => hx (e ▸ hk), rfl, hk⟩
  · obtain ⟨rfl, hk⟩ := hG.1 hk
    rw [hm']
    exact hup.dx_ne_zero k _ hk

/-- Neighbours over one point may be read in either order. -/
theorem IsListing.swap (hF : F.IsLeftDirected κ N) (hup : F.IsWebIsotopy)
    (h : F.IsListing t L) (h' : Tie (fun p q => p.1 ≤ q.1) L L') :
    Swap (F.openRight N) (L.map Prod.snd) (L'.map Prod.snd) ∧ F.IsListing t L' := by
  obtain ⟨u, ⟨x, c⟩, ⟨y, d⟩, w, hxy, hyx, rfl, rfl⟩ := h'
  obtain rfl : x = y := le_antisymm hxy hyx
  have hp : (u ++ (x, c) :: (x, d) :: w).Perm (u ++ (x, d) :: (x, c) :: w) :=
    .append_left _ (.swap _ _ _)
  refine ⟨?_, ?_, hp.nodup_iff.1 h.nodup, fun y k => hp.symm.mem_iff.trans (h.mem_iff y k)⟩
  · have hcd : c ≠ d := by
      have := h.nodup
      grind
    have hs := h.sorted
    simp only [List.pairwise_append, List.pairwise_cons] at hs
    have hc := (h.mem_iff x c).1 (by simp)
    have hd := (h.mem_iff x d).1 (by simp)
    obtain ⟨m, hm, hm₀⟩ : ∃ m, (c < m ∧ m < d ∨ d < m ∧ m < c) ∧ 0 < F.gap m ⟨x, t⟩ := by
      rcases hcd.lt_or_gt with h | h
      · obtain ⟨m, h₁, h₂, h₃⟩ := hup.exists_pos c d _ h hc hd
        exact ⟨m, .inl ⟨h₁, h₂⟩, h₃⟩
      · obtain ⟨m, h₁, h₂, h₃⟩ := hup.exists_pos d c _ h hd hc
        exact ⟨m, .inr ⟨h₁, h₂⟩, h₃⟩
    have hcN := hF.of_gap_eq_zero hc
    have hdN := hF.of_gap_eq_zero hd
    refine ⟨u.map Prod.snd, c, d, w.map Prod.snd, m, ?_, ?_, by simp, by simp⟩
    · refine (IsListing.mem_openAt hF hup (u := u ++ [(x, c), (x, d)]) (by simpa using h) ?_
        (fun p hp => hs.2.1.1 p (.tail _ hp)) (by omega) hm₀.ne').2 hm₀
      rintro p hp
      rcases List.mem_append.1 hp with hp | hp
      · exact hs.2.2 p hp _ (.head _)
      · rcases List.mem_pair.1 hp with rfl | rfl <;> rfl
    · simp only [Separates, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left]
      omega
  · have := (List.pairwise_map (f := Prod.fst) (R := (· ≤ ·))).2 h.sorted
    exact List.pairwise_map.1 (by simpa using this)

/-- Two readings of a web differ by changes of neighbours. -/
theorem IsListing.swaps (hF : F.IsLeftDirected κ N) (hup : F.IsWebIsotopy)
    (h : F.IsListing t L) (h' : F.IsListing t L') :
    Relation.ReflTransGen (Swap (F.openRight N)) (L.map Prod.snd) (L'.map Prod.snd) := by
  have := reflTransGen_tie ((List.perm_ext_iff_of_nodup h.nodup h'.nodup).2 fun p =>
    (h.mem_iff p.1 p.2).trans (h'.mem_iff p.1 p.2).symm) h.sorted h'.sorted
  clear h'
  induction this using Relation.ReflTransGen.head_induction_on with
  | refl => exact .refl
  | head h₁ _ ih =>
    obtain ⟨h₂, h₃⟩ := h.swap hF hup h₁
    exact .head h₂ (ih h₃)

/-- The vertices of a web. -/
theorem exists_isListing (hF : F.IsLeftDirected κ N) (hup : F.IsWebIsotopy) (t : ℝ) :
    ∃ L, F.IsListing t L := by
  classical
  have hd : ∀ k (x : ℝ), HasDerivAt (fun x : ℝ => F.gap k ⟨x, t⟩) (dx (F.gap k) ⟨x, t⟩) x :=
    fun k x => hasDerivAt_dx (z := ⟨x, t⟩) ((hF.smooth k).differentiable (by simp) _)
  have hfin : ∀ k, {x : ℝ | F.gap k ⟨x, t⟩ = 0}.Finite := fun k => by
    by_contra hinf
    obtain ⟨x, -, hx⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hinf
      (isCompact_Icc (a := -1) (b := 1)) fun x hx =>
        abs_le.1 (not_le.1 fun h => hF.side k _ h hx).le
    refine (accPt_iff_frequently_nhdsNE.1 hx) ?_
    by_cases h₀ : F.gap k ⟨x, t⟩ = 0
    · exact (hd k x).eventually_ne (hup.dx_ne_zero k _ h₀)
    · exact ((hd k x).continuousAt.eventually_ne h₀).filter_mono nhdsWithin_le_nhds
  have hfin' : {p : ℝ × ℕ | F.gap p.2 ⟨p.1, t⟩ = 0}.Finite :=
    ((Finset.range N).finite_toSet.biUnion fun k _ => (hfin k).image (·, k)).subset fun p hp => by
      simpa using ⟨p.2, (hF.of_gap_eq_zero hp).2, p.1, hp, rfl⟩
  let r (p q : ℝ × ℕ) : Prop := p.1 ≤ q.1
  have : Std.Total r := ⟨fun p q => le_total p.1 q.1⟩
  have : IsTrans _ r := ⟨fun _ _ _ => le_trans⟩
  refine ⟨hfin'.toFinset.toList.insertionSort r, List.pairwise_insertionSort r _, ?_, fun x k => ?_⟩
  · exact (List.perm_insertionSort r _).nodup_iff.2 (Finset.nodup_toList _)
  · simp

/-- Readings at near heights: some word is read at both. -/
theorem IsListing.eventually (hF : F.IsLeftDirected κ N) (hup : F.IsWebIsotopy)
    (h : F.IsListing t L) : ∀ᶠ s in 𝓝 t, ∃ L₀ L₁, F.IsListing t L₀ ∧ F.IsListing s L₁ ∧
      L₀.map Prod.snd = L₁.map Prod.snd := by
  classical
  have hc : ∀ p : ℝ × ℕ, ∃ g : ℝ → ℝ, Continuous g ∧ (p ∈ L →
      ∀ᶠ w in 𝓝 (⟨p.1, t⟩ : ℂ), F.gap p.2 w = 0 ↔ w.re = g w.im) := fun p => by
    by_cases hp : p ∈ L
    · have hp₀ := (h.mem_iff _ _).1 hp
      obtain ⟨g, hg, -, h⟩ := exists_eventually_re_eq (hF.smooth p.2) hp₀ (hup.dx_ne_zero _ _ hp₀)
      exact ⟨g, hg.continuous, fun _ => h⟩
    · exact ⟨0, continuous_const, fun h => (hp h).elim⟩
  choose g hg hgp using hc
  have hgt : ∀ p ∈ L, g p t = p.1 := fun p hp =>
    ((hgp p hp).self_of_nhds.1 ((h.mem_iff _ _).1 hp)).symm
  have hm {X : Type} [TopologicalSpace X] {u v : X → ℝ} (hu : Continuous u) (hv : Continuous v) :
      Continuous fun y => (⟨u y, v y⟩ : ℂ) :=
    Complex.equivRealProdCLM.symm.continuous.comp (hu.prodMk hv)
  have hall {P : ℝ × ℕ → ℝ → Prop} (h : ∀ p ∈ L, ∀ᶠ s in 𝓝 t, P p s) :
      ∀ᶠ s in 𝓝 t, ∀ p ∈ L, P p s := (List.finite_toSet L).eventually_all.2 h
  -- the vertices at a height near `t`
  have h₁ : ∀ᶠ s in 𝓝 t, ∀ p ∈ L, F.gap p.2 ⟨g p s, s⟩ = 0 := hall fun p hp =>
    (((hm (hg p) continuous_id).tendsto' t _ (by simp [hgt p hp])).eventually (hgp p hp)).mono
      fun s hs => hs.2 rfl
  have h₂ : ∀ᶠ s in 𝓝 t, ∀ x ∈ Icc (-1 : ℝ) 1, ∀ k ∈ Finset.range N,
      F.gap k ⟨x, s⟩ = 0 → ∃ p ∈ L, p.2 = k ∧ g p s = x := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun x _ =>
      (Finset.eventually_all _).2 fun k _ => ?_
    have hc := (hm continuous_snd continuous_fst).tendsto (t, x)
    by_cases hk : F.gap k ⟨x, t⟩ = 0
    · have hp := (h.mem_iff x k).2 hk
      exact (hc.eventually (hgp _ hp)).mono fun z hz hk => ⟨_, hp, rfl, (hz.1 hk).symm⟩
    · exact (hc.eventually ((hF.smooth k).continuous.continuousAt.eventually_ne hk)).mono
        fun z hz hk => (hz hk).elim
  have h₃ : ∀ᶠ s in 𝓝 t, ∀ p ∈ L, ∀ q ∈ L, p.1 < q.1 → g p s < g q s :=
    hall fun p hp => hall fun q hq => eventually_imp_distrib_left.2 fun hpq =>
      (hg p).continuousAt.eventually_lt (hg q).continuousAt (by rwa [hgt p hp, hgt q hq])
  filter_upwards [h₁, h₂, h₃] with s h₁ h₂ h₃
  let r (p q : ℝ × ℕ) : Prop := g p s ≤ g q s
  have : Std.Total r := ⟨fun p q => le_total _ _⟩
  have : IsTrans _ r := ⟨fun _ _ _ => le_trans⟩
  have hL := List.perm_insertionSort r L
  refine ⟨L.insertionSort r, (L.insertionSort r).map fun p => (g p s, p.2), ⟨?_, ?_, ?_⟩,
    ⟨?_, ?_, fun x k => ?_⟩, by simp⟩
  · refine (List.pairwise_insertionSort r L).imp_of_mem fun hp hq hpq => ?_
    exact not_lt.1 fun h => hpq.not_gt (h₃ _ (hL.subset hq) _ (hL.subset hp) h)
  · exact hL.nodup_iff.2 h.nodup
  · exact fun x k => hL.mem_iff.trans (h.mem_iff x k)
  · exact List.pairwise_map.2 (List.pairwise_insertionSort r L)
  · refine (hL.nodup_iff.2 h.nodup).map_on fun p hp q hq hpq => ?_
    rw [Prod.mk.injEq] at hpq
    refine Prod.ext (le_antisymm (not_lt.1 fun h => ?_) (not_lt.1 fun h => ?_)) hpq.2
    exacts [(h₃ _ (hL.subset hq) _ (hL.subset hp) h).ne' hpq.1,
      (h₃ _ (hL.subset hp) _ (hL.subset hq) h).ne hpq.1]
  · simp only [List.mem_map, hL.mem_iff, Prod.mk.injEq]
    constructor
    · rintro ⟨p, hp, rfl, rfl⟩
      exact h₁ p hp
    · intro hk
      obtain ⟨p, hp, rfl, rfl⟩ := h₂ x (abs_le.1 (not_le.1 fun h => hF.side k _ h hk).le) k
        (Finset.mem_range.2 (hF.of_gap_eq_zero hk).2) hk
      exact ⟨p, hp, rfl, rfl⟩

/-- The words read at two heights differ by changes of neighbours. -/
theorem IsListing.swaps_of_isWebIsotopy (hF : F.IsLeftDirected κ N) (hup : F.IsWebIsotopy) {s : ℝ}
    (h : F.IsListing t L) (h' : F.IsListing s L') :
    Relation.ReflTransGen (Swap (F.openRight N)) (L.map Prod.snd) (L'.map Prod.snd) := by
  let P (s t : ℝ) : Prop := ∀ L L', F.IsListing s L → F.IsListing t L' →
    Relation.ReflTransGen (Swap (F.openRight N)) (L.map Prod.snd) (L'.map Prod.snd)
  have hs : Std.Symm P := ⟨fun s t h L L' hL hL' => symm_of _ (h L' L hL' hL)⟩
  refine PreconnectedSpace.induction₂ P (fun t => ?_) ⟨fun s t r h h' L L' hL hL' => ?_⟩ t s L L'
    h h'
  · obtain ⟨L, hL⟩ := exists_isListing hF hup t
    filter_upwards [hL.eventually hF hup] with s ⟨L₀, L₁, h₀, h₁, he⟩ L L' hL hL'
    exact (hL.swaps hF hup h₀).trans (he ▸ h₁.swaps hF hup hL')
  · obtain ⟨M, hM⟩ := exists_isListing hF hup t
    exact (h L M hL hM).trans (h' M L' hM hL')

/-! ### Isotopic webs -/

section TwoCategory

open FoamTwoCategory

variable {n : ℕ} {k : Type u} [CommRing k] {v : Bool} {a b : FoamTwoCategory k n v} {f g : a ⟶ b}

theorem IsSlice.exists_isListing {w : List ℕ} (h : F.IsSlice univ t w) :
    ∃ L, F.IsListing t L ∧ L.map Prod.snd = w := by
  obtain ⟨⟨L, hw, h₁, h₂⟩, -⟩ := isSlice_iff.1 h
  have h₁ := List.pairwise_map.1 h₁
  exact ⟨L, ⟨h₁.imp le_of_lt, h₁.imp fun h e => h.ne (congrArg Prod.fst e), fun x k => by
    simpa using (h₂ x k).symm⟩, hw⟩

/-- The 1-morphism `f` is the web that the foam `F` with `N` sheets shows at the height `t`. -/
def IsWebAt (N : ℕ) (F : SpaceFoam ι) (t : ℝ) (f : a ⟶ b) : Prop :=
  eraseObject (label a) = region 0 N (F.openRight N) ∧
    ∃ L, F.IsListing t L ∧ word f = web N (F.openRight N) (L.map Prod.snd)

/-- The labels of a web are bounded. -/
theorem IsListing.isLevel (hF : F.IsLeftDirected κ N) (hup : F.IsWebIsotopy)
    (hn : HasLabelsLE N n F) (hL : F.IsListing t L) :
    IsLevel N n (F.openRight N) (L.map Prod.snd) := by
  obtain ⟨w, hw⟩ := hF.ends 1 (by simp)
  obtain ⟨M, hM, rfl⟩ := hw.exists_isListing
  have hw := (hw.isLevel_iff hF).2 fun x => hn ⟨x, 1⟩ (by simp)
  have h := hM.swaps_of_isWebIsotopy hF hup hL
  generalize L.map Prod.snd = y at h ⊢
  clear * - h hw
  induction h with
  | refl => exact hw
  | tail _ h ih => exact h.isLevel ih

/-- **Isotopic webs are isomorphic 1-morphisms.** -/
theorem nonempty_iso_of_isotopic (hF : F.IsLeftDirected κ N) (hup : F.IsWebIsotopy)
    (hn : HasLabelsLE N n F) {s : ℝ} (hf : F.IsWebAt N s f) (hg : F.IsWebAt N t g) :
    Nonempty (f ≅ g) := by
  obtain ⟨ha, L, hL, hf⟩ := hf
  obtain ⟨-, L', hL', hg⟩ := hg
  exact nonempty_iso_of_swaps (hL.swaps_of_isWebIsotopy hF hup hL') (hL.isLevel hF hup hn) ha hf hg

/-- The labels where the cuts in `S` are open are those of an object. -/
theorem IsThin.exists_eraseObject_eq {S : Finset ℕ} (h : IsThin N n S) :
    ∃ o : FoamObject n, eraseObject o = region 0 N S := by
  have hle : ∀ j ≤ N, ∀ a ∈ facets S 0 j, a < n + 1 := fun j => by
    induction j using Nat.strong_induction_on with
    | h j ih =>
      intro hj a ha
      rcases j.eq_zero_or_pos with rfl | hj₀
      · simp at ha
      obtain ⟨p, -, hp, -, hS, he⟩ := exists_facets_last (S := S) hj₀
      rw [he, List.mem_append, List.mem_singleton] at ha
      rcases ha with ha | rfl
      exacts [ih p hp (by omega) a ha, Nat.lt_succ_iff.2 (h.sub_le hj hS)]
  obtain ⟨l, hl⟩ := CanLift.prf (β := List (Fin (n + 1))) (facets S 0 N) (hle N le_rfl)
  exact ⟨some l, by
    rw [eraseObject, Option.map_some, hl, eraseZeros_eq_self zero_notMem_facets, region]⟩

/-- Every web in the plane is a 1-morphism. -/
theorem IsWebIsotopy.exists_isWebAt (hup : F.IsWebIsotopy) (hF : F.IsLeftDirected κ N)
    (hn : HasLabelsLE N n F) (t : ℝ) :
    ∃ (a b : FoamTwoCategory k n v) (f : a ⟶ b), F.IsWebAt N t f := by
  obtain ⟨L, hL⟩ := exists_isListing hF hup t
  have hw := hL.isLevel hF hup hn
  obtain ⟨a, ha⟩ := IsThin.exists_eraseObject_eq
    ((isLevel_append (v := [])).1 (by rwa [List.append_nil])).2
  obtain ⟨b, hb⟩ := hw.isThin.exists_eraseObject_eq
  exact ⟨obj a, obj b, FoamTwoCategory.web (web N (F.openRight N) (L.map Prod.snd))
    (by rw [label, obj, ha, wordAct_web hw, ← hb]), ha, L, hL, rfl⟩

/-- Every 1-morphism which does not leave the labels is a web in the plane. -/
theorem exists_isWebAt (hf : wordAct (webAct n) (word f) (eraseObject (label a)) ≠ none) :
    ∃ (N : ℕ) (F : SpaceFoam Empty), F.IsLeftDirected Empty.elim N ∧ F.IsWebIsotopy ∧
      HasLabelsLE N n F ∧ ∀ t, F.IsWebAt N t f := by
  obtain ⟨l', hl'⟩ := Option.ne_none_iff_exists'.1 hf
  obtain ⟨l, hl⟩ : ∃ l, eraseObject (label a) = some l :=
    Option.ne_none_iff_exists'.1 fun h => hf (by rw [h, wordAct_webAct_none])
  have hleg := isLegal_of_eraseObject hl
  have hx := web_cutWord hleg (hl ▸ hl')
  obtain ⟨h, hh⟩ := exists_isRow (openCuts 0 l) hx.2.1.colour
  obtain ⟨F, hF, hs⟩ := hh.exists_isTube hh Empty.elim
  have ho := hF.openRight_eq hh (openCuts_subset hleg) 0
  refine ⟨l.sum, F, hF.isLeftDirected 0, ⟨fun k z => (hs z.im).dx_ne_zero z.re trivial k,
    fun k l z hkl hk hl => (hkl.ne ((hs z.im).eq_of_gap_eq_zero (mem_univ z.re) hk hl)).elim⟩,
    fun z _ => ((hs z.im).isLevel_iff (hF.isLeftDirected 0)).1 (ho ▸ hx.2.1) z.re,
    fun t => ⟨?_, ?_⟩⟩
  · rw [hl, ho, region_openCuts fun a ha => (hleg a ha).1]
  · obtain ⟨L, hL, hw⟩ := (hs t).exists_isListing
    exact ⟨L, hL, by rw [hw, ho, hx.1]⟩

end TwoCategory

end FoamCat.SpaceFoam
