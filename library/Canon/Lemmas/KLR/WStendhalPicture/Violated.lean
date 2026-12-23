import Canon.KLR.BraidingBimodule
import Canon.Lemmas.KLR.WStendhalPicture.Stack

/-!
# Violated `w`-Stendhal pictures

A picture is violated when, at some height, its leftmost strand is black. This can be seen from the
stack of its crossings and dots.

## Main definitions and results

* `KLR.WStendhalPicture.IsViolated`: the violated pictures.
* `KLR.WStendhalPicture.HasStack.isViolated_iff`: a picture is violated exactly when its stack is.
-/

universe u

open Set Filter Topology

namespace KLR

open WStendhalDiagram (Piece IsViolatedStack)

variable {I : Type u} {l : ℕ} {lam lam₀ : Fin l → I → ℕ} {w : Equiv.Perm (Fin l)} {ν : Multiset I}

/-- The strand `u` stands on the left of all others at the positions `x`. -/
def IsLeftmost {S : Type*} (x : S → ℝ) (u : S) : Prop :=
  ∀ s, s ≠ u → x u < x s

/-- There is one leftmost strand at most. -/
theorem IsLeftmost.eq {S : Type*} {x : S → ℝ} {u v : S} (h : IsLeftmost x u) (h' : IsLeftmost x v) :
    u = v := by
  by_contra hne
  exact lt_asymm (h v (Ne.symm hne)) (h' u hne)

/-- When two neighbouring strands change places, the leftmost strand stays so or is replaced by its
neighbour. -/
theorem Adjacent.isLeftmost {S : Type*} {s t : S} {x x' : S → ℝ} (h : Adjacent s t x x')
    (hx : Function.Injective x) {u : S} (hu : IsLeftmost x u) :
    u ≠ s ∧ u ≠ t ∧ IsLeftmost x' u ∨ u = s ∧ IsLeftmost x' t := by
  have hut : u ≠ t := by
    rintro rfl
    exact lt_asymm h.lt (hu s h.ne)
  rcases eq_or_ne u s with rfl | hus
  · refine .inr ⟨rfl, fun v hv => ?_⟩
    rcases eq_or_ne v u with rfl | hvu
    · exact h.lt'
    · refine (h.lt_iff_of_ne t v fun e => ?_).1 ?_
      · rcases Sym2.eq_iff.1 e with ⟨e1, e2⟩ | ⟨e1, e2⟩
        exacts [hv e2, hvu e2]
      · refine lt_of_le_of_ne (not_lt.1 fun h1 => ?_) (hx.ne hv.symm)
        exact lt_asymm (hu v hvu) ((h.lt_iff_lt v hvu hv).2 h1)
  · refine .inl ⟨hus, hut, fun v hv => (h.lt_iff_of_ne u v fun e => ?_).1 (hu v hv)⟩
    rcases Sym2.eq_iff.1 e with ⟨e1, e2⟩ | ⟨e1, e2⟩
    exacts [hus e1, hut e1]

/-- The triple of a row is violated when its leftmost strand is black. -/
theorem WStrandRow.isViolated_triple_iff {r : WStrandRow l ν} {u : Strand l ν}
    (hu : IsLeftmost r.pos u) (i : KLRAlgebra.Seq ν) :
    (r.triple i : StendhalTriple lam ν).IsViolated ↔ ∃ a, u = Sum.inr a := by
  have hf := r.fits_pos.strandRow
  constructor
  · rintro ⟨j, hj⟩
    rcases u with m | a
    · have h1 := (hf.lt_kappa_iff (r.red.symm m) j).1 (hj _)
      have h2 := hu (Sum.inr (r.order j)) (by simp)
      simp at h1
      exact absurd h1 h2.not_gt
    · exact ⟨a, rfl⟩
  · rintro ⟨a, rfl⟩
    refine ⟨r.order.symm a, fun m => (hf.lt_kappa_iff m _).2 ?_⟩
    simpa using hu (Sum.inl (r.red m)) (by simp)

/-- Two curves that do not meet on the way keep their order. -/
theorem lt_of_forall_ne {f g : C(unitInterval, ℝ)} {y z : unitInterval} (hyz : y ≤ z)
    (h : ∀ u, y ≤ u → u ≤ z → f u ≠ g u) (h0 : f y < g y) : f z < g z := by
  by_contra! h1
  obtain ⟨u, hu, e⟩ := (isPreconnected_Icc (a := y) (b := z)).intermediate_value₂
    (left_mem_Icc.2 hyz) (right_mem_Icc.2 hyz) f.continuous.continuousOn g.continuous.continuousOn
    h0.le h1
  exact h u hu.1 hu.2 e

namespace WStendhalPicture

variable {P : WStendhalPicture lam w ν} {u t : Strand l ν} {v y z : unitInterval}

/-- A strand that is leftmost at some height is so at close heights. -/
theorem eventually_isLeftmost (h : IsLeftmost (fun s => P.curve s y) u) :
    ∀ᶠ z in 𝓝 y, IsLeftmost (fun s => P.curve s z) u :=
  eventually_all.2 fun s => by
    by_cases hs : s = u
    · exact Eventually.of_forall fun z h => absurd hs h
    · filter_upwards [(isOpen_lt (P.curve u).continuous (P.curve s).continuous).mem_nhds (h s hs)]
        with z hz _ using hz

/-- The leftmost strand stays so until it crosses another one. -/
theorem isLeftmost_of_forall_ne (hyz : y ≤ z) (hu : IsLeftmost (fun s => P.curve s y) u)
    (h : ∀ x, y ≤ x → x ≤ z → ∀ s, s ≠ u → P.curve u x ≠ P.curve s x) :
    IsLeftmost (fun s => P.curve s z) u :=
  fun s hs => lt_of_forall_ne hyz (fun x hx hx' => h x hx hx' s hs) (hu s hs)

/-- When the leftmost strand crosses another one, the latter is leftmost afterwards. -/
theorem isLeftmost_of_crossing (hyv : y < v) (hvz : v < z) (hut : t ≠ u)
    (hu : ∀ x, y ≤ x → x < v → IsLeftmost (fun s => P.curve s x) u)
    (hv : P.curve u v = P.curve t v)
    (h : ∀ x, v < x → x ≤ z → ∀ s, s ≠ t → P.curve t x ≠ P.curve s x) :
    IsLeftmost (fun s => P.curve s z) t := by
  have := nhdsLT_neBot_of_exists_lt ⟨_, hyv⟩
  have := nhdsGT_neBot_of_exists_gt ⟨_, hvz⟩
  have hleft : ∀ {p : unitInterval → Prop}, (∀ᶠ x in 𝓝[<] v, p x) → ∃ x, y ≤ x ∧ x < v ∧ p x :=
    fun hp => by
      obtain ⟨x, hx, hx'⟩ := (hp.and (Ioo_mem_nhdsLT hyv)).exists
      exact ⟨x, hx'.1.le, hx'.2, hx⟩
  intro s hs
  by_cases hsu : s = u
  · subst hsu
    obtain ⟨-, -, ⟨-, h1⟩ | ⟨h1, -⟩⟩ := P.crosses hut.symm hv
    · obtain ⟨x, hx, hx'⟩ := (h1.and (Ioo_mem_nhdsGT hvz)).exists
      exact lt_of_forall_ne hx'.2.le (fun x' h1 h2 => h x' (hx'.1.trans_le h1) h2 s hs) hx
    · obtain ⟨x, h2, h3, h4⟩ := hleft h1
      exact absurd h4 (hu x h2 h3 t hut).not_gt
  · have h1 : P.curve u v < P.curve s v := by
      refine lt_of_le_of_ne (not_lt.1 fun h1 => ?_) fun e => ?_
      · have h2 : ∀ᶠ x in 𝓝[<] v, P.curve s x < P.curve u x := nhdsWithin_le_nhds
          ((isOpen_lt (P.curve s).continuous (P.curve u).continuous).mem_nhds h1)
        obtain ⟨x, h2, h3, h4⟩ := hleft h2
        exact absurd h4 (hu x h2 h3 s hsu).not_gt
      · exact (P.eq_or_eq hut.symm hv e.symm).elim hsu hs
    refine lt_of_forall_ne hvz.le (fun x hx hx' => ?_) (hv ▸ h1)
    rcases hx.eq_or_lt with rfl | hx
    · exact (hv ▸ h1).ne
    · exact h x hx hx' s hs

/-- A crossing of two strands is an event. -/
theorem WeaklyReads.mem_iff {L : List (unitInterval × Sym2 (Strand l ν))} (hL : P.WeaklyReads L)
    (hut : u ≠ t) : (y, s(u, t)) ∈ L ↔ P.curve u y = P.curve t y := by
  rw [← hL.2.2]
  constructor
  · rintro (⟨s, s', -, h, e⟩ | ⟨a, -, e⟩)
    · rcases Sym2.eq_iff.1 e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [h, h.symm]
    · rcases Sym2.eq_iff.1 e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact absurd rfl hut
  · exact fun h => .inl ⟨u, t, hut, h, rfl⟩

/-- Above a height at which the strand `u` is leftmost, a black strand is leftmost somewhere when
the triple at the bottom of the stack read off from there is violated or that on top of one of its
pieces. -/
theorem WeaklyReads.exists_isLeftmost_iff {L : List (unitInterval × Sym2 (Strand l ν))}
    (hL : P.WeaklyReads L) {L₁ L₂ : List (unitInterval × Sym2 (Strand l ν))} (h : L = L₁ ++ L₂)
    {r r' : WStrandRow l ν} {E : List (Piece lam₀ ν)}
    (hu : IsLeftmost (fun s => P.curve s y) u) (hr : IsLeftmost r.pos u)
    (h₁ : ∀ z s, s ≠ u → (z, s(u, s)) ∈ L₁ → z < y) (h₂ : ∀ z s, s ≠ u → (z, s(u, s)) ∈ L₂ → y < z)
    (hE : WStrandRow.Run P.label r (L₂.map Prod.snd) E r') :
    (∃ a z, y ≤ z ∧ IsLeftmost (fun s => P.curve s z) (Sum.inr a)) ↔
      (r.triple P.label : StendhalTriple lam₀ ν).IsViolated ∨ ∃ p ∈ E, p.top.IsViolated := by
  induction L₂ generalizing L₁ y u r E with
  | nil =>
    cases hE
    simp only [List.not_mem_nil, false_and, exists_false, or_false,
      WStrandRow.isViolated_triple_iff hr]
    refine exists_congr fun a => ⟨fun ⟨z, hyz, ha⟩ => ?_, fun e => ⟨y, le_rfl, e ▸ hu⟩⟩
    refine (isLeftmost_of_forall_ne hyz hu fun x hx _ s hs e => ?_).eq ha
    have h3 := (hL.mem_iff hs.symm).2 e
    rw [h, List.append_nil] at h3
    exact (h₁ x s hs h3).not_ge hx
  | cons q L₂ ih =>
    obtain ⟨v, e⟩ := q
    obtain _ | ⟨hd, hM⟩ := hE
    rename_i r₁ p E
    have key : ∀ a b : Prop, (a ∨ b ↔ a ∨ b ∨ a) := by tauto
    have h' : L = (L₁ ++ [(v, e)]) ++ L₂ := by rw [h, List.append_assoc]; rfl
    simp only [List.mem_append, List.mem_singleton, or_and_right, exists_or, exists_eq_left,
      hd.isValid.2.2]
    rcases hd.adjacent with ⟨rfl, a, rfl⟩ | ⟨s, t, rfl, ha⟩
    · -- a dot
      rw [ih h' hu hr (fun z s hs hz => ?_) (fun z s hs hz => h₂ z s hs (List.mem_cons_of_mem _ hz))
        hM]
      · exact key _ _
      · rcases List.mem_append.1 hz with hz | hz
        · exact h₁ z s hs hz
        · have h3 := congrArg Prod.snd (List.mem_singleton.1 hz)
          rcases Sym2.eq_iff.1 h3 with ⟨h4, h5⟩ | ⟨h4, h5⟩ <;> exact absurd (h5.trans h4.symm) hs
    · rcases ha.isLeftmost r.pos_injective hr with ⟨hus, hut, hr'⟩ | ⟨rfl, hr'⟩
      · -- a crossing of other strands
        rw [ih h' hu hr' (fun z s' hs hz => ?_)
          (fun z s hs hz => h₂ z s hs (List.mem_cons_of_mem _ hz)) hM,
          WStrandRow.isViolated_triple_iff hr, WStrandRow.isViolated_triple_iff hr']
        · exact key _ _
        · rcases List.mem_append.1 hz with hz | hz
          · exact h₁ z s' hs hz
          · have h3 := congrArg Prod.snd (List.mem_singleton.1 hz)
            rcases Sym2.eq_iff.1 h3 with ⟨h4, h5⟩ | ⟨h4, h5⟩
            exacts [absurd h4 hus, absurd h4 hut]
      · -- the leftmost strand crosses its neighbour
        have hyv : y < v := h₂ v t ha.ne.symm List.mem_cons_self
        have hv : P.curve u v = P.curve t v := (hL.mem_iff ha.ne).1 (h ▸ by simp)
        have hv1 : v < 1 := (P.crosses ha.ne hv).2.1
        have := nhdsGT_neBot_of_exists_gt ⟨_, hv1⟩
        obtain ⟨z₀, hz₀, hvz⟩ : ∃ z₀, (∀ p ∈ L, v < p.1 → z₀ < p.1) ∧ v < z₀ := by
          have h3 : ∀ᶠ z in 𝓝[>] v, ∀ p ∈ {p | p ∈ L}, v < p.1 → z < p.1 :=
            (eventually_all_finite L.finite_toSet).2 fun p _ => by
              by_cases hp : v < p.1
              · filter_upwards [Ioo_mem_nhdsGT hp] with z hz _ using hz.2
              · exact Eventually.of_forall fun z h => absurd h hp
          exact (h3.and self_mem_nhdsWithin).exists
        have hle : ∀ p ∈ L₁ ++ [(v, s(u, t))], p.1 ≤ v := fun p hp => by
          rcases List.mem_append.1 hp with hp | hp
          · exact (List.pairwise_append.1 (h ▸ hL.2.1)).2.2 p hp _ List.mem_cons_self
          · rw [List.mem_singleton.1 hp]
        have hge : ∀ p ∈ L₂, v ≤ p.1 := fun p hp =>
          (List.pairwise_append.1 (h' ▸ hL.2.1)).2.2 (v, s(u, t)) (by simp) p hp
        -- the strand `u` is leftmost below the crossing
        have hu' : ∀ x, y ≤ x → x < v → IsLeftmost (fun s => P.curve s x) u := fun x hx hxv =>
          isLeftmost_of_forall_ne hx hu fun x' hx' hxx' s hs e => by
            have h3 := (hL.mem_iff hs.symm).2 e
            rw [h] at h3
            rcases List.mem_append.1 h3 with h3 | h3
            · exact (h₁ x' s hs h3).not_ge hx'
            rcases List.mem_cons.1 h3 with h3 | h3
            · exact (hxx'.trans_lt hxv).ne (congrArg Prod.fst h3)
            · exact (hge _ h3).not_gt (hxx'.trans_lt hxv)
        -- and `t` above it
        have ht : ∀ x, v < x → x ≤ z₀ → IsLeftmost (fun s => P.curve s x) t := fun x hx hxz =>
          isLeftmost_of_crossing hyv hx ha.ne.symm hu' hv fun x' hx' hxx' s hs e =>
            (hz₀ _ ((hL.mem_iff hs.symm).2 e) hx').not_ge (hxx'.trans hxz)
        have hih := ih h' (ht z₀ hvz le_rfl) hr' (fun z s _ hz => (hle _ hz).trans_lt hvz)
          (fun z s hs hz => ?_) hM
        · rw [WStrandRow.isViolated_triple_iff hr, or_comm (b := (r₁.triple P.label).IsViolated),
            ← hih]
          constructor
          · rintro ⟨a, z, hyz, ha'⟩
            rcases lt_or_ge z z₀ with hz | hz
            · rcases lt_trichotomy z v with hzv | rfl | hzv
              · exact .inl ⟨a, (hu' z hyz hzv).eq ha'⟩
              · have := nhdsLT_neBot_of_exists_lt ⟨_, hyv⟩
                obtain ⟨x, hx, hx'⟩ := (((eventually_isLeftmost ha').filter_mono
                  nhdsWithin_le_nhds).and (Ioo_mem_nhdsLT hyv)).exists
                exact .inl ⟨a, (hu' x hx'.1.le hx'.2).eq hx⟩
              · obtain rfl := (ht z hzv hz.le).eq ha'
                exact .inr ⟨a, z₀, le_rfl, ht z₀ hvz le_rfl⟩
            · exact .inr ⟨a, z, hz, ha'⟩
          · rintro (⟨a, rfl⟩ | ⟨a, z, hz, ha'⟩)
            exacts [⟨a, y, le_rfl, hu⟩, ⟨a, z, (hyv.trans hvz).le.trans hz, ha'⟩]
        · have hzL : (z, s(t, s)) ∈ L := h' ▸ List.mem_append_right _ hz
          refine hz₀ _ hzL (lt_of_le_of_ne (hge _ hz) ?_)
          rintro rfl
          have h3 := (P.eq_or_eq ha.ne hv (hv ▸ ((hL.mem_iff hs.symm).1 hzL).symm)).resolve_right hs
          subst h3
          rw [Sym2.eq_swap] at hz
          exact List.disjoint_of_nodup_append (h' ▸ hL.1) (by simp) hz

/-- A picture is **violated** when, at some height, its leftmost strand is black. -/
def IsViolated (P : WStendhalPicture lam w ν) : Prop :=
  ∃ a y, ∀ s, s ≠ Sum.inr a → P.curve (Sum.inr a) y < P.curve s y

/-- **A picture is violated** when the triple at the bottom or above one of its crossings and dots
is. -/
theorem HasStack.isViolated_iff {E : List (Piece lam₀ ν)} (h : P.HasStack E) :
    P.IsViolated ↔ IsViolatedStack ((P.row 0).triple P.label) E := by
  obtain ⟨L, hL, hE⟩ := h
  rcases isEmpty_or_nonempty (Strand l ν) with hS | hS
  · refine iff_of_false (fun ⟨a, _⟩ => hS.false (.inr a)) ?_
    rintro (⟨a, -⟩ | ⟨p, -, a, -⟩) <;> exact hS.false (.inr a)
  · obtain ⟨u, hu⟩ := Finite.exists_min fun s => P.curve s 0
    have hu : IsLeftmost (fun s => P.curve s 0) u := fun s hs =>
      lt_of_le_of_ne (hu s) (P.curve_ne hs.symm (.inl rfl))
    have hr : IsLeftmost (P.row 0).pos u := fun s hs =>
      ((P.fits_row (.inl rfl)).lt_iff_lt (P.row 0).fits_pos P.curve_zero_injective
        (P.row 0).pos_injective u s).1 (hu s hs)
    have := hL.exists_isLeftmost_iff (L₁ := []) rfl hu hr (by simp) (fun z s hs hz => ?_) hE
    · simp only [unitInterval.nonneg', true_and] at this
      exact this
    · exact (P.crosses hs.symm ((hL.mem_iff hs.symm).1 hz)).1

end WStendhalPicture

end KLR
