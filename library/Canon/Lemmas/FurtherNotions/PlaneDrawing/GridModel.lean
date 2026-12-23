import Canon.Lemmas.FurtherNotions.PlaneDrawing.Contraction
import Canon.Lemmas.FurtherNotions.PlaneDrawing.GridApproximation

/-!
# Plane maps from connected sets of the grid

Let the vertices of a finite multigraph be represented by disjoint connected sets of vertices of
the grid, and let every edge be represented by a connected set that meets the sets of its two ends
and no others, the sets of different edges being disjoint. Then the multigraph is a plane map
(`FurtherNotions.hasPlaneWords_of_gridSets`): the edges become edges of the grid between connected sets,
which are contracted, and the loops are added afterwards.
-/

namespace FurtherNotions

open Function Relation

/-- The flip of the darts `ι × Bool` of a multigraph with the edges `ι`. -/
def edgeFlip {ι : Type*} (d : ι × Bool) : ι × Bool := (d.1, !d.2)

/-- The other dart of the other dart of an edge is the dart itself. -/
theorem involutive_edgeFlip {ι : Type*} : Involutive (edgeFlip (ι := ι)) := fun d => by
  simp [edgeFlip]

/-- The two ends of an edge of the grid are different. -/
theorem gridBase_gridFlip_ne (d : GridDart) : gridBase d ≠ gridBase (gridFlip d) := by
  obtain ⟨⟨⟨a, b⟩, c⟩, e⟩ := d
  cases c <;> cases e <;> simp [gridBase, gridFlip]

/-- A walk from a set to its complement crosses the boundary of the set: the walk stays in the set
up to a vertex `c` and continues with a vertex outside the set. -/
theorem exists_crossing {S P : Set (ℕ × ℕ)} {a b : ℕ × ℕ} (h : ReflTransGen (GridStep S) a b)
    (ha : a ∈ P) (hb : b ∉ P) :
    ∃ c d, ReflTransGen (GridStep (S ∩ P)) a c ∧ c ∈ P ∧ GridStep S c d ∧ d ∉ P := by
  induction h with
  | refl => exact absurd ha hb
  | @tail c d hac hcd ih =>
    by_cases hc : c ∈ P
    · have key : ∀ c, ReflTransGen (GridStep S) a c →
          ReflTransGen (GridStep (S ∩ P)) a c ∨
            ∃ c d, ReflTransGen (GridStep (S ∩ P)) a c ∧ c ∈ P ∧ GridStep S c d ∧ d ∉ P := by
        intro c hac
        induction hac with
        | refl => exact Or.inl .refl
        | @tail x y _ hxy ih =>
          rcases ih with h1 | h1
          · have hx : x ∈ P := by
              rcases h1.cases_tail with h2 | ⟨_, _, h3⟩
              · exact h2 ▸ ha
              · exact h3.2.1.2
            by_cases hy : y ∈ P
            · exact Or.inl (h1.tail ⟨⟨hxy.1, hx⟩, ⟨hxy.2.1, hy⟩, hxy.2.2⟩)
            · exact Or.inr ⟨x, y, h1, hx, hxy, hy⟩
          · exact Or.inr h1
      rcases key c hac with h1 | h1
      · exact ⟨c, d, h1, hc, hcd, hb⟩
      · exact h1
    · exact ih hc

/-- **Loops** can be added to a finite plane map, all at once. -/
theorem HasPlaneWords.of_loopless {ι K : Type*} [Finite ι] {base : ι × Bool → K}
    (h : HasPlaneWords edgeFlip (fun d => base (d.1, false) ≠ base (d.1, true)) base) :
    HasPlaneWords edgeFlip (fun _ => True) base := by
  classical
  have := Fintype.ofFinite ι
  suffices key : ∀ S : Finset ι, HasPlaneWords edgeFlip
      (fun d => base (d.1, false) ≠ base (d.1, true) ∨ d.1 ∈ S) base by
    have h1 := key Finset.univ
    simpa using h1
  intro S
  induction S using Finset.induction_on with
  | empty => simpa using h
  | insert e S he ih =>
    by_cases hb : base (e, false) = base (e, true)
    · have h1 := ih.add_loop involutive_edgeFlip (d := (e, false)) (by simp [hb, he])
        (by simp [edgeFlip, hb, he]) (by simp [edgeFlip]) hb.symm
      convert h1 using 2 with d
      obtain ⟨f, c⟩ := d
      simp only [Finset.mem_insert, edgeFlip, Prod.mk.injEq, Bool.not_false]
      cases c <;> simp <;> tauto
    · convert ih using 2 with d
      simp only [Finset.mem_insert]
      constructor
      · rintro (h1 | rfl | h1)
        · exact Or.inl h1
        · exact Or.inl hb
        · exact Or.inr h1
      · rintro (h1 | h1)
        · exact Or.inl h1
        · exact Or.inr (Or.inr h1)

/-- **Plane maps from connected sets of the grid.** The multigraph with the edges `ι`, the edge `e`
joining `x e` to `y e`, is a plane map as soon as its vertices are represented by disjoint connected
sets `A v` of vertices of the grid and its edges by disjoint connected sets `Y e`, so that `Y e`
meets the sets of the two ends of `e` and the set of no other vertex. -/
theorem hasPlaneWords_of_gridSets {ι K : Type*} [Finite ι] (x y : ι → K) (S : Set K)
    (hx : ∀ e, x e ∈ S) (hy : ∀ e, y e ∈ S) (A : K → Set (ℕ × ℕ)) (Y : ι → Set (ℕ × ℕ))
    (hAfin : ∀ v ∈ S, (A v).Finite) (hYfin : ∀ e, (Y e).Finite)
    (hA : ∀ v ∈ S, ∀ a ∈ A v, ∀ b ∈ A v, ReflTransGen (GridStep (A v)) a b)
    (hY : ∀ e, ∀ a ∈ Y e, ∀ b ∈ Y e, ReflTransGen (GridStep (Y e)) a b)
    (hAA : ∀ v ∈ S, ∀ w ∈ S, v ≠ w → Disjoint (A v) (A w))
    (hYY : ∀ e f, e ≠ f → Disjoint (Y e) (Y f))
    (hYA : ∀ e, ∀ v ∈ S, v ≠ x e → v ≠ y e → Disjoint (Y e) (A v))
    (hYx : ∀ e, (Y e ∩ A (x e)).Nonempty) (hYy : ∀ e, (Y e ∩ A (y e)).Nonempty) :
    HasPlaneWords edgeFlip (fun _ => True) fun d : ι × Bool => bif d.2 then y d.1 else x d.1 := by
  classical
  refine HasPlaneWords.of_loopless ?_
  choose a haY haA using hYx
  choose b hbY hbA using hYy
  -- the part of the set of an edge that is attached to its first end
  let R : ι → Set (ℕ × ℕ) := fun e => {p | ReflTransGen (GridStep (Y e ∩ (A (y e))ᶜ)) (a e) p}
  have haR : ∀ e, a e ∈ R e := fun e => .refl
  have hRY : ∀ e, x e ≠ y e → R e ⊆ Y e ∩ (A (y e))ᶜ := by
    intro e he p hp
    rcases ReflTransGen.cases_tail hp with h1 | ⟨_, _, h2⟩
    · rw [h1]
      exact ⟨haY e, fun h2 => Set.disjoint_left.1 (hAA _ (hx e) _ (hy e) he) (haA e) h2⟩
    · exact h2.2.1
  have hRR : ∀ e, ∀ p ∈ R e, ReflTransGen (GridStep (R e)) (a e) p := by
    intro e p hp
    have hp' : ReflTransGen (GridStep (Y e ∩ (A (y e))ᶜ)) (a e) p := hp
    clear hp
    induction hp' with
    | refl => exact .refl
    | tail h1 h2 ih => exact ih.tail ⟨h1, h1.tail h2, h2.2.2⟩
  -- the edge of the grid that represents an edge
  have hj : ∀ e, ∃ j : GridDart, x e ≠ y e →
      gridBase j ∈ R e ∧ gridBase (gridFlip j) ∈ Y e ∩ A (y e) := by
    intro e
    by_cases he : x e = y e
    · exact ⟨(((0, 0), false), false), fun h => absurd he h⟩
    · obtain ⟨c, d, h1, h2, ⟨h3, h4, j, rfl, rfl⟩, h5⟩ :=
        exists_crossing (P := (A (y e))ᶜ) (hY e _ (haY e) _ (hbY e)) (hRY e he (haR e)).2
          (fun h => h (hbA e))
      exact ⟨j, fun _ => ⟨h1, h4, by_contra h5⟩⟩
  choose j hj using hj
  -- the connected sets that represent the vertices
  let B : K → Set (ℕ × ℕ) := fun v => A v ∪ {p | ∃ e, x e = v ∧ x e ≠ y e ∧ p ∈ R e}
  have hBdisj : ∀ v ∈ S, ∀ w ∈ S, ∀ p, p ∈ B v → p ∈ B w → v = w := by
    intro v hv w hw p hpv hpw
    by_contra hvw
    rcases hpv with h1 | ⟨e, rfl, he, h1⟩
    · rcases hpw with h2 | ⟨f, rfl, hf, h2⟩
      · exact Set.disjoint_left.1 (hAA v hv w hw hvw) h1 h2
      · have h3 := hRY f hf h2
        by_cases h4 : v = y f
        · exact h3.2 (h4 ▸ h1)
        · exact Set.disjoint_left.1 (hYA f v hv hvw h4) h3.1 h1
    · have h3 := hRY e he h1
      rcases hpw with h2 | ⟨f, rfl, hf, h2⟩
      · by_cases h4 : w = y e
        · exact h3.2 (h4 ▸ h2)
        · exact Set.disjoint_left.1 (hYA e w hw (Ne.symm hvw) h4) h3.1 h2
      · exact Set.disjoint_left.1 (hYY e f fun h => hvw (by rw [h])) h3.1 (hRY f hf h2).1
  let t : ℕ × ℕ → Option K := fun p => if h : ∃ v ∈ S, p ∈ B v then some h.choose else none
  have ht : ∀ v ∈ S, ∀ p ∈ B v, t p = some v := by
    intro v hv p hp
    have h1 : ∃ v ∈ S, p ∈ B v := ⟨v, hv, hp⟩
    simp only [t, dif_pos h1, Option.some.injEq]
    exact hBdisj _ h1.choose_spec.1 v hv p h1.choose_spec.2 hp
  let S' : Set K := {v | ∃ e, v = x e ∨ v = y e}
  have hS' : ∀ v ∈ S', v ∈ S := by
    rintro v ⟨e, rfl | rfl⟩
    · exact hx e
    · exact hy e
  let U : Set (ℕ × ℕ) := {p | ∃ v ∈ S', p ∈ B v}
  have hU : U.Finite := by
    refine (Set.finite_iUnion fun e : ι => ((hAfin _ (hx e)).union (hAfin _ (hy e))).union
      (hYfin e)).subset ?_
    rintro p ⟨v, ⟨e, he⟩, hp | ⟨f, -, hf, hp⟩⟩
    · refine Set.mem_iUnion.2 ⟨e, Or.inl ?_⟩
      rcases he with rfl | rfl
      · exact Or.inl hp
      · exact Or.inr hp
    · exact Set.mem_iUnion.2 ⟨f, Or.inr (hRY f hf hp).1⟩
  have hBconn : ∀ v ∈ S, ∀ p ∈ B v, ∃ q ∈ A v, ReflTransGen (GridStep (B v)) q p := by
    rintro v - p (hp | ⟨e, rfl, he, hp⟩)
    · exact ⟨p, hp, .refl⟩
    · exact ⟨a e, haA e, reflTransGen_gridStep_mono (fun q hq => Or.inr ⟨e, rfl, he, hq⟩)
        (hRR e p hp)⟩
  have h1 : HasPlaneWords gridFlip (fun d => gridBase d ∈ U ∧ gridBase (gridFlip d) ∈ U) gridBase :=
    hasPlaneWords_grid.mono involutive_gridFlip (fun _ _ => trivial) fun d hd =>
      ⟨hd.2, by rw [involutive_gridFlip]; exact hd.1⟩
  have h2 := h1.contract_fibres involutive_gridFlip
    (fun d hd => ⟨hd.2, by rw [involutive_gridFlip]; exact hd.1⟩)
    (fun d _ => gridBase_gridFlip_ne d) hU (fun d hd => hd.1) t fun p hp q hq hpq => by
      obtain ⟨v, hv, hpv⟩ := hp
      obtain ⟨w, hw, hqw⟩ := hq
      rw [ht v (hS' v hv) p hpv, ht w (hS' w hw) q hqw, Option.some.injEq] at hpq
      subst hpq
      obtain ⟨p', hp', h3⟩ := hBconn v (hS' v hv) p hpv
      obtain ⟨q', hq', h4⟩ := hBconn v (hS' v hv) q hqw
      have h5 : ReflTransGen (GridStep (B v)) p q :=
        (reflTransGen_gridStep_symm h3).trans
          ((reflTransGen_gridStep_mono (fun _ h => Or.inl h)
            (hA v (hS' v hv) p' hp' q' hq')).trans h4)
      refine ReflTransGen.mono (fun c d hcd => ?_) _ _ h5
      obtain ⟨hc, hd, k, rfl, rfl⟩ := hcd
      exact ⟨k, ⟨⟨v, hv, hc⟩, ⟨v, hv, hd⟩⟩, rfl, rfl, by
        rw [ht v (hS' v hv) _ hc, ht v (hS' v hv) _ hd]⟩
  -- every edge becomes an edge of the contracted grid
  have hjx : ∀ e, x e ≠ y e → gridBase (j e) ∈ B (x e) := fun e he =>
    Or.inr ⟨e, rfl, he, (hj e he).1⟩
  have hjy : ∀ e, x e ≠ y e → gridBase (gridFlip (j e)) ∈ B (y e) := fun e he =>
    Or.inl (hj e he).2.2
  let J : ι × Bool → GridDart := fun d => bif d.2 then gridFlip (j d.1) else j d.1
  have hJt : ∀ d : ι × Bool, x d.1 ≠ y d.1 →
      t (gridBase (J d)) = some (bif d.2 then y d.1 else x d.1) := by
    rintro ⟨e, c⟩ he
    cases c
    · exact ht _ (hx e) _ (hjx e he)
    · exact ht _ (hy e) _ (hjy e he)
  have hJU : ∀ d : ι × Bool, x d.1 ≠ y d.1 → gridBase (J d) ∈ U := by
    rintro ⟨e, c⟩ he
    cases c
    · exact ⟨x e, ⟨e, Or.inl rfl⟩, hjx e he⟩
    · exact ⟨y e, ⟨e, Or.inr rfl⟩, hjy e he⟩
  have hJY : ∀ d : ι × Bool, x d.1 ≠ y d.1 → gridBase (J d) ∈ Y d.1 := by
    rintro ⟨e, c⟩ he
    cases c
    · exact (hRY e he (hj e he).1).1
    · exact (hj e he).2.1
  have hJf : ∀ d : ι × Bool, J (edgeFlip d) = gridFlip (J d) := by
    rintro ⟨e, c⟩
    cases c
    · rfl
    · exact (involutive_gridFlip _).symm
  have h3 := h2.comap involutive_gridFlip (τ' := edgeFlip (ι := ι)) (p' := fun d => x d.1 ≠ y d.1)
    (fun _ h => h) (J := J) (fun d hd => ⟨⟨hJU d hd, by
      rw [← hJf]
      exact hJU (edgeFlip d) hd⟩, by
      rw [← hJf, hJt d hd, hJt (edgeFlip d) hd]
      obtain ⟨e, c⟩ := d
      cases c
      · exact fun h => hd (Option.some.inj h)
      · exact fun h => hd (Option.some.inj h).symm⟩)
    (fun d d' hd hd' hdd' => by
      have h4 : d.1 = d'.1 := by
        by_contra h5
        exact Set.disjoint_left.1 (hYY _ _ h5) (hJY d hd) (hdd' ▸ hJY d' hd')
      have h5 := (hJt d hd).symm.trans
        ((congrArg (fun k => t (gridBase k)) hdd').trans (hJt d' hd'))
      obtain ⟨e, c⟩ := d
      obtain ⟨e', c'⟩ := d'
      simp only at h4
      subst h4
      cases c <;> cases c' <;> simp only [cond_true, cond_false, Option.some.injEq] at h5 ⊢
      · exact absurd h5 hd
      · exact absurd h5.symm hd)
    fun d _ => hJf d
  refine h3.of_ker fun d d' hd hd' => ?_
  rw [hJt d hd, hJt d' hd', Option.some.injEq]

end FurtherNotions
