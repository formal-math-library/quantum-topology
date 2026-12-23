/-
The third Reidemeister move of tangles, in a disc and in a rectangle.
-/
import Canon.Lemmas.Links2.Proofs.Tangle.TripleOrder

/-!
# Triple point moves of tangles

In the proofs a triple point move changes a plane diagram of a tangle in a round disc, and
officially in a rectangle.  The official move asks for the two crossings on the uppermost strand to
change their order, and the move of the proofs for this on all three strands; over a disc this is
the same.  The move of the proofs also keeps the directions of the strands.

## Main definitions and results

* `Published2.Links.TangleBox.TripleOver`: the official move over any region.
* `Published2.Links.TangleBox.Follows`: the tangle runs through an arc in its direction.
* `Published2.Links.TangleBox.isTriplePointMove_iff`: a triple point move of the proofs is the
  official one over a round disc that keeps the directions of the strands.
-/

open Canon Set

noncomputable section

namespace Published2.Links.TangleBox

/-- The official triple point move, `TangleB.IsTriplePointMove`, between the strands `α` and `α'`
over a region `K` with inner part `U` in place of a rectangle. -/
structure TripleOver (K U : Set (ℝ × ℝ)) {a c a' c' : ℕ} (T : TangleB a c) (T' : TangleB a' c')
    (α α' : Fin 3 → ℝ → ℝ × ℝ × ℝ) : Prop where
  agree : AgreeOver K U T T'
  strand : ∀ j, IsStrandOver K U (α j)
  strand' : ∀ j, IsStrandOver K U (α' j)
  ends : ∀ j, α j 0 = α' j 0 ∧ α j 1 = α' j 1
  carrier : T.carrier ∩ TangleB.proj ⁻¹' K =
    α 0 '' Icc 0 1 ∪ α 1 '' Icc 0 1 ∪ α 2 '' Icc 0 1
  carrier' : T'.carrier ∩ TangleB.proj ⁻¹' K =
    α' 0 '' Icc 0 1 ∪ α' 1 '' Icc 0 1 ∪ α' 2 '' Icc 0 1
  injOn : ∀ j, InjOn (TangleB.proj ∘ α j) (Icc 0 1)
  injOn' : ∀ j, InjOn (TangleB.proj ∘ α' j) (Icc 0 1)
  cross : ∃ s ∈ Icc (0 : ℝ) 1, ∃ u ∈ Icc (0 : ℝ) 1, ∃ s' ∈ Icc (0 : ℝ) 1, ∃ u' ∈ Icc (0 : ℝ) 1,
    ∃ q₁ q₂ q₃ r₃ q₁' q₂' q₃' r₃' : ℝ × ℝ × ℝ,
      TangleB.CrossOnceAt (α 0 '' Icc 0 1) (α 1 '' Icc 0 1) (α 0 s) q₁ ∧
      TangleB.CrossOnceAt (α 0 '' Icc 0 1) (α 2 '' Icc 0 1) (α 0 u) q₂ ∧
      TangleB.CrossOnceAt (α 1 '' Icc 0 1) (α 2 '' Icc 0 1) q₃ r₃ ∧
      TangleB.CrossOnceAt (α' 0 '' Icc 0 1) (α' 1 '' Icc 0 1) (α' 0 s') q₁' ∧
      TangleB.CrossOnceAt (α' 0 '' Icc 0 1) (α' 2 '' Icc 0 1) (α' 0 u') q₂' ∧
      TangleB.CrossOnceAt (α' 1 '' Icc 0 1) (α' 2 '' Icc 0 1) q₃' r₃' ∧
      (s < u ↔ u' < s')

theorem isTriplePointMove_iff_tripleOver {a c : ℕ} {T T' : TangleB a c} :
    T.IsTriplePointMove T' ↔
      ∃ p q α α', TripleOver (TangleB.rect p q) (TangleB.openRect p q) T T' α α' := by
  constructor
  · rintro ⟨p, q, hag, α, β, γ, α', β', γ', h₁, h₂, h₃, h₁', h₂', h₃', e₁, e₂, e₃, e₄, e₅, e₆, hcar,
      hcar', i₁, i₂, i₃, i₁', i₂', i₃', hx⟩
    refine ⟨p, q, ![α, β, γ], ![α', β', γ'], agreeOutside_iff.1 hag, ?_, ?_, ?_, hcar, hcar', ?_,
      ?_, hx⟩ <;> intro j <;> fin_cases j
    exacts [h₁, h₂, h₃, h₁', h₂', h₃', ⟨e₁, e₂⟩, ⟨e₃, e₄⟩, ⟨e₅, e₆⟩, i₁, i₂, i₃, i₁', i₂', i₃']
  · rintro ⟨p, q, α, α', h⟩
    exact ⟨p, q, agreeOutside_iff.2 h.agree, α 0, α 1, α 2, α' 0, α' 1, α' 2, h.strand 0,
      h.strand 1, h.strand 2, h.strand' 0, h.strand' 1, h.strand' 2, (h.ends 0).1, (h.ends 0).2,
      (h.ends 1).1, (h.ends 1).2, (h.ends 2).1, (h.ends 2).2, h.carrier, h.carrier', h.injOn 0,
      h.injOn 1, h.injOn 2,
      h.injOn' 0, h.injOn' 1, h.injOn' 2, h.cross⟩

/-- The tangle `T` runs through the arc `α` in the direction of `α`. -/
def Follows {a c : ℕ} (T : TangleB a c) (α : ℝ → ℝ × ℝ × ℝ) : Prop :=
  ∃ f : ℝ → ℝ, ContinuousOn f (Icc 0 1) ∧ StrictMonoOn f (Icc 0 1) ∧
    ((∃ i, MapsTo f (Icc 0 1) (Icc 0 1) ∧ EqOn (T.arc i ∘ f) α (Icc 0 1)) ∨
      ∃ i, EqOn (T.circle i ∘ f) α (Icc 0 1))

variable {n m : ℕ} {T T' : Tangle n m} {s w b : ℝ} {z : ℝ × ℝ} {r : ℝ}

/-- The tangle runs through an arc over a strand in its direction exactly when both start at the
same point. -/
theorem RunsOver.follows_iff (h : Fits T s w b) {σ : T.Strand} (hσ : IsShort T σ)
    {α : ℝ → ℝ × ℝ × ℝ} (hα : RunsOver T s b σ α) :
    Follows (box T h) α ↔ toBox s b (T.curve σ.1 σ.2.1) = α 0 := by
  obtain ⟨f, hfc, hf, hf', hfα⟩ := hα
  have h₀ : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have h₁ : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have hI {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : f u ∈ Icc σ.2.1 σ.2.2 := hf' ▸ mem_image_of_mem f hu
  rcases hf with ⟨hf, e₀, -⟩ | ⟨hf, e₀, e₁⟩
  · refine iff_of_true ⟨f, hfc, hf, ?_⟩ (by rw [← e₀, hfα 0 h₀])
    obtain ⟨i | i, t₀, t₁⟩ := σ
    · exact Or.inl ⟨i, fun u hu => hσ.mem_Icc (hI hu) i rfl, hfα⟩
    · exact Or.inr ⟨i, hfα⟩
  · refine iff_of_false ?_ fun e => ?_
    · -- the changes of the parameter differ by a constant
      have hcon {c : T.Component} {g : ℝ → ℝ} (hgc : ContinuousOn g (Icc 0 1))
          (hg : StrictMonoOn g (Icc 0 1)) (hc : ∀ i, c = .inl i → MapsTo g (Icc 0 1) (Icc 0 1))
          (hgα : ∀ u ∈ Icc (0 : ℝ) 1, toBox s b (T.curve c (g u)) = α u) : False := by
        have hk (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) : ∃ k : ℤ, f u - g u = k := by
          obtain ⟨-, k, -, hk⟩ := exists_period (fun i hi => hc i hi hu) (hσ.mem_Icc (hI hu))
            (toBox_injective h.depth_pos ((hgα u hu).trans (hfα u hu).symm))
          exact ⟨k, by rw [hk, add_sub_cancel_left]⟩
        obtain ⟨k, hk₀⟩ := hk 0 h₀
        obtain ⟨l, hl⟩ := hk 1 h₁
        have hlt : (l : ℝ) < k := by
          rw [← hk₀, ← hl]
          linarith [hf h₀ h₁ one_pos, hg h₀ h₁ one_pos]
        have hlt' : (l : ℝ) + 1 ≤ k := by exact_mod_cast (by exact_mod_cast hlt : l < k)
        obtain ⟨u, hu, hu'⟩ := intermediate_value_Icc' zero_le_one (hfc.sub hgc)
          (show (k : ℝ) - 1 / 2 ∈ Icc (f 1 - g 1) (f 0 - g 0) by
            rw [hk₀, hl]
            exact ⟨by linarith, by linarith⟩)
        obtain ⟨j, hj⟩ := hk u hu
        have e : (2 * (k - j) : ℤ) = (1 : ℤ) := by
          have : (2 * ((k : ℝ) - j)) = 1 := by linarith [show f u - g u = k - 1 / 2 from hu']
          exact_mod_cast this
        omega
      rintro ⟨g, hgc, hg, ⟨i, hi, hgα⟩ | ⟨i, hgα⟩⟩
      · exact hcon (c := .inl i) hgc hg (fun _ _ => hi) hgα
      · exact hcon (c := .inr i) hgc hg (by simp) hgα
    · rw [← hfα 0 h₀, e₀] at e
      exact hσ.1.ne (hσ.injOn ⟨le_rfl, hσ.1.le⟩ ⟨hσ.1.le, le_rfl⟩ (toBox_injective h.depth_pos e))

theorem RunsBy.injOn {σ : T.Strand} {α : ℝ → ℝ × ℝ × ℝ} {f : ℝ → ℝ} (h : RunsBy T s b σ α f) :
    InjOn f (Icc 0 1) := by
  rcases h.2.1 with h | h
  exacts [h.1.injOn, h.1.injOn]

section Crossings

variable {σ : Fin 3 → T.Strand} {α : Fin 3 → ℝ → ℝ × ℝ × ℝ} {f : Fin 3 → ℝ → ℝ}
  {x : Fin 3 → Fin 3 → ℝ} {i j : Fin 3}

theorem mem_strandCrossings_iff (hf : ∀ j, RunsBy T s b (σ j) (α j) (f j)) (hij : i ≠ j) {t u : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (hu : u ∈ Icc (0 : ℝ) 1) :
    (f i t, f j u) ∈ T.strandCrossings σ i j ↔ TangleB.proj (α i t) = TangleB.proj (α j u) := by
  rw [← (hf i).2.2.2 t ht, ← (hf j).2.2.2 u hu, proj_toBox_eq_iff]
  exact ⟨fun h => h.2.2.1, fun h => ⟨(hf i).2.2.1 ▸ mem_image_of_mem _ ht,
    (hf j).2.2.1 ▸ mem_image_of_mem _ hu, h, fun e => absurd e hij⟩⟩

/-- The crossings of three strands in the parameters of the arcs. -/
theorem crossPairwise_iff (hb : 0 < b) (hf : ∀ j, RunsBy T s b (σ j) (α j) (f j)) :
    CrossPairwise α x ↔ (∀ i j, i ≠ j → x i j ∈ Icc (0 : ℝ) 1) ∧
      (∀ i j, i ≠ j → T.strandCrossings σ i j = {(f i (x i j), f j (x j i))}) ∧
        ∀ i j, i < j → T.StrandOver σ i j := by
  have hlt {i j : Fin 3} {t u : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hu : u ∈ Icc (0 : ℝ) 1) :
      T.IsOver ((σ i).1, f i t) ((σ j).1, f j u) ↔ (α i t).2.1 < (α j u).2.1 := by
    rw [← (hf i).2.2.2 t ht, ← (hf j).2.2.2 u hu]
    exact (div_lt_div_iff_of_pos_right hb).symm
  constructor
  · intro h
    have hset (i j : Fin 3) (hij : i ≠ j) :
        T.strandCrossings σ i j = {(f i (x i j), f j (x j i))} := by
      refine subset_antisymm ?_ (singleton_subset_iff.2 ((mem_strandCrossings_iff hf hij
        (h.mem_Icc i j hij) (h.mem_Icc j i hij.symm)).2 ((h.eq_iff i j hij _ (h.mem_Icc i j hij) _
          (h.mem_Icc j i hij.symm)).2 ⟨rfl, rfl⟩)))
      rintro ⟨p, q⟩ hpq
      obtain ⟨t, ht, rfl⟩ := (hf i).2.2.1.symm.subset hpq.1
      obtain ⟨u, hu, rfl⟩ := (hf j).2.2.1.symm.subset hpq.2.1
      obtain ⟨rfl, rfl⟩ :=
        (h.eq_iff i j hij t ht u hu).1 ((mem_strandCrossings_iff hf hij ht hu).1 hpq)
      rfl
    refine ⟨h.mem_Icc, hset, fun i j hij p hp => ?_⟩
    rw [hset i j hij.ne, mem_singleton_iff] at hp
    rw [hp]
    exact (hlt (h.mem_Icc i j hij.ne) (h.mem_Icc j i hij.ne')).2 (h.over i j hij)
  · rintro ⟨hI, hset, hover⟩
    refine ⟨hI, fun i j hij t ht u hu => ?_, fun i j hij => ?_⟩
    · rw [← mem_strandCrossings_iff hf hij ht hu, hset i j hij, mem_singleton_iff, Prod.mk_inj,
        (hf i).injOn.eq_iff ht (hI i j hij), (hf j).injOn.eq_iff hu (hI j i hij.symm)]
    · exact (hlt (hI i j hij.ne) (hI j i hij.ne')).1
        (hover i j hij _ ((hset i j hij.ne).symm.subset rfl))

/-- A strand does not cross itself exactly when its arc has an injective projection. -/
theorem strandCrossings_self_eq_empty_iff (hf : ∀ j, RunsBy T s b (σ j) (α j) (f j)) :
    T.strandCrossings σ i i = ∅ ↔ InjOn (TangleB.proj ∘ α i) (Icc 0 1) := by
  constructor
  · intro h
    have hno {t u : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hu : u ∈ Icc (0 : ℝ) 1)
        (e : TangleB.proj (α i t) = TangleB.proj (α i u)) : ¬f i t < f i u := fun hlt => by
      rw [← (hf i).2.2.2 t ht, ← (hf i).2.2.2 u hu, proj_toBox_eq_iff] at e
      exact h.subset (show (f i t, f i u) ∈ T.strandCrossings σ i i from
        ⟨(hf i).2.2.1 ▸ mem_image_of_mem _ ht, (hf i).2.2.1 ▸ mem_image_of_mem _ hu, e,
          fun _ => hlt⟩)
    exact fun t ht u hu e => (hf i).injOn ht hu
      ((not_lt.1 (hno hu ht e.symm)).antisymm (not_lt.1 (hno ht hu e)))
  · refine fun h => eq_empty_iff_forall_notMem.2 ?_
    rintro ⟨p, q⟩ ⟨hp, hq, hm, hlt⟩
    obtain ⟨t, ht, rfl⟩ := (hf i).2.2.1.symm.subset hp
    obtain ⟨u, hu, rfl⟩ := (hf i).2.2.1.symm.subset hq
    refine (hlt rfl).ne (congrArg (f i) (h ht hu ?_))
    rw [Function.comp_apply, Function.comp_apply, ← (hf i).2.2.2 t ht, ← (hf i).2.2.2 u hu]
    exact proj_toBox_eq_iff.2 hm

/-- If every two strands cross once, the arcs have parameters of the crossings. -/
theorem exists_crossPairwise (hb : 0 < b) (hf : ∀ j, RunsBy T s b (σ j) (α j) (f j))
    (hcard : ∀ i j, i < j → (T.strandCrossings σ i j).ncard = 1)
    (hover : ∀ i j, i < j → T.StrandOver σ i j) : ∃ x, CrossPairwise α x := by
  have h (i j : Fin 3) : ∃ t, i ≠ j →
      t ∈ Icc (0 : ℝ) 1 ∧ ∃ q, T.strandCrossings σ i j = {(f i t, q)} := by
    by_cases hij : i = j
    · exact ⟨0, fun h => absurd hij h⟩
    · have : (T.strandCrossings σ i j).ncard = 1 := by
        rcases lt_or_gt_of_ne hij with h | h
        · exact hcard i j h
        · exact (ncard_strandCrossings_comm hij).trans (hcard j i h)
      obtain ⟨⟨p, q⟩, hpq⟩ := ncard_eq_one.1 this
      obtain ⟨t, ht, rfl⟩ := (hf i).2.2.1.symm.subset (hpq.symm.subset rfl : (p, q) ∈ _).1
      exact ⟨t, fun _ => ⟨ht, q, hpq⟩⟩
  choose x hx using h
  refine ⟨x, (crossPairwise_iff hb hf).2 ⟨fun i j hij => (hx i j hij).1, fun i j hij => ?_, hover⟩⟩
  obtain ⟨-, q, hq⟩ := hx i j hij
  obtain ⟨-, q', hq'⟩ := hx j i hij.symm
  have := (strandCrossings_swap hij).1 (hq.symm.subset rfl : (f i (x i j), q) ∈ _)
  rw [hq', mem_singleton_iff, Prod.mk_inj] at this
  rw [hq, this.1]

end Crossings

/-- The change of the parameter keeps the order exactly when the tangle runs in the direction of the
arc. -/
theorem RunsBy.lt_iff (h : Fits T s w b) {σ : T.Strand} (hσ : IsShort T σ) {α : ℝ → ℝ × ℝ × ℝ}
    {f : ℝ → ℝ} (hf : RunsBy T s b σ α f) {t u : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hu : u ∈ Icc (0 : ℝ) 1) :
    (Follows (box T h) α → (f t < f u ↔ t < u)) ∧ (¬Follows (box T h) α → (f t < f u ↔ u < t)) := by
  have hfol := RunsOver.follows_iff h hσ ⟨f, hf⟩
  have h₀ : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  rw [hfol, ← hf.2.2.2 0 h₀]
  rcases hf.2.1 with ⟨hf, e, -⟩ | ⟨hf, e, -⟩
  · exact ⟨fun _ => hf.lt_iff_lt ht hu, fun h => absurd (by rw [e]) h⟩
  · refine ⟨fun h' => ?_, fun _ => hf.lt_iff_gt ht hu⟩
    rw [e] at h'
    exact absurd (hσ.injOn ⟨le_rfl, hσ.1.le⟩ ⟨hσ.1.le, le_rfl⟩ (toBox_injective h.depth_pos h'))
      hσ.1.ne

theorem isTriple_box (h : Fits T s w b) {α : Fin 3 → ℝ → ℝ × ℝ × ℝ} {x : Fin 3 → Fin 3 → ℝ}
    (hT : (box T h).HasGenericProjection) (hd : disc z r ⊆ Ioo 0 w ×ˢ Ioo 0 1)
    (hα : ∀ j, IsStrandOver (disc z r) (openDisc z r) (α j))
    (hcar : (box T h).carrier ∩ TangleB.proj ⁻¹' disc z r = ⋃ j, α j '' Icc 0 1)
    (hx : CrossPairwise α x) : IsTriple (box T h) z r α x := by
  have hsub (j : Fin 3) : α j '' Icc 0 1 ⊆ (box T h).carrier ∩ TangleB.proj ⁻¹' disc z r :=
    (subset_iUnion (fun j => α j '' Icc 0 1) j).trans hcar.symm.subset
  refine ⟨hT, hα, fun j => ?_, fun j => (hsub j).trans inter_subset_left, hx⟩
  obtain ⟨σ, hσ, hrun⟩ := exists_strand h (hα j).1 (hα j).2.1 ((hsub j).trans inter_subset_left)
    fun u hu => (hd (hsub j (mem_image_of_mem _ hu)).2).2
  exact exists_smoothArc h hσ hrun

/-- A triple point move of the proofs is an official triple point move over a round disc such that
both tangles run through the strands in the same directions. -/
theorem isTriplePointMove_iff : T.IsTriplePointMove T' ↔ ∃ (s w b : ℝ) (h : Fits T s w b)
    (h' : Fits T' s w b) (z : ℝ × ℝ) (r : ℝ) (α α' : Fin 3 → ℝ → ℝ × ℝ × ℝ), 0 < r ∧
      TripleOver (disc z r) (openDisc z r) (box T h) (box T' h') α α' ∧
        ∀ j, Follows (box T h) (α j) ↔ Follows (box T' h') (α' j) := by
  have hU {α : Fin 3 → ℝ → ℝ × ℝ × ℝ} : ⋃ j, α j '' Icc (0 : ℝ) 1 =
      α 0 '' Icc 0 1 ∪ α 1 '' Icc 0 1 ∪ α 2 '' Icc 0 1 := by
    ext p
    simp [Fin.exists_fin_succ, or_assoc]
  constructor
  · rintro ⟨hT, hT', σ, σ', hσσ', hself, hself', hpair, hord⟩
    obtain ⟨s, w, b, h, h', z, r, α, α', hr, hσ, hσ', hα, hrun, hrun'⟩ :=
      exists_strandsOver hT hT' hσσ'
    have hs (j : Fin 3) : IsShort T (σ j) := ⟨(hσ.1 j).1, (hσ.1 j).2.1, (hσ.1 j).2.2.1⟩
    have hs' (j : Fin 3) : IsShort T' (σ' j) := ⟨(hσ'.1 j).1, (hσ'.1 j).2.1, (hσ'.1 j).2.2.1⟩
    have hfol (j : Fin 3) : Follows (box T h) (α j) ↔ Follows (box T' h') (α' j) := by
      rw [(hrun j).follows_iff h (hs j), (hrun' j).follows_iff h' (hs' j), (hord j).1,
        (hα.ends j).1]
    choose f hf using hrun
    choose f' hf' using hrun'
    obtain ⟨x, hx⟩ := exists_crossPairwise h.depth_pos hf (fun i j hij => (hpair i j hij).1)
      fun i j hij => (hpair i j hij).2.2.1
    obtain ⟨x', hx'⟩ := exists_crossPairwise h'.depth_pos hf' (fun i j hij => (hpair i j hij).2.1)
      fun i j hij => (hpair i j hij).2.2.2
    have hset := ((crossPairwise_iff h.depth_pos hf).1 hx).2.1
    have hset' := ((crossPairwise_iff h'.depth_pos hf').1 hx').2.1
    have hkey {i j l : Fin 3} (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) :
        f i (x i j) < f i (x i l) ↔ f' i (x' i l) < f' i (x' i j) :=
      (hord i).2 j l hij hil hjl _ ((hset i j hij).symm.subset rfl) _
        ((hset i l hil).symm.subset rfl) _ ((hset' i j hij).symm.subset rfl) _
        ((hset' i l hil).symm.subset rfl)
    have ho : x 0 1 < x 0 2 ↔ x' 0 2 < x' 0 1 := by
      have m {j l : Fin 3} (hj : 0 ≠ j) (hl : 0 ≠ l) :=
        (hf 0).lt_iff h (hs 0) (hx.mem_Icc 0 j hj) (hx.mem_Icc 0 l hl)
      have m' {j l : Fin 3} (hj : 0 ≠ j) (hl : 0 ≠ l) :=
        (hf' 0).lt_iff h' (hs' 0) (hx'.mem_Icc 0 j hj) (hx'.mem_Icc 0 l hl)
      by_cases hF : Follows (box T h) (α 0)
      · rw [← (m (by decide) (by decide)).1 hF, ← (m' (by decide) (by decide)).1 ((hfol 0).1 hF)]
        exact hkey (by decide) (by decide) (by decide)
      · rw [← (m (by decide) (by decide)).2 hF,
          ← (m' (by decide) (by decide)).2 fun hF' => hF ((hfol 0).2 hF')]
        exact hkey (by decide) (by decide) (by decide)
    obtain ⟨q₁, q₂, q₃, r₃, c₁, c₂, c₃⟩ := (exists_crossOnceAt_iff (fun j => (hα.strand j).2.1)
      (hx.mem_Icc 0 1 (by decide)) (hx.mem_Icc 0 2 (by decide))).2 ⟨x, hx, rfl, rfl⟩
    obtain ⟨q₁', q₂', q₃', r₃', c₁', c₂', c₃'⟩ := (exists_crossOnceAt_iff
      (fun j => (hα.strand' j).2.1) (hx'.mem_Icc 0 1 (by decide))
      (hx'.mem_Icc 0 2 (by decide))).2 ⟨x', hx', rfl, rfl⟩
    exact ⟨s, w, b, h, h', (z.1 + s, z.2), r, α, α', hr,
      { agree := hα.agree
        strand := hα.strand
        strand' := hα.strand'
        ends := hα.ends
        carrier := hα.carrier.trans hU
        carrier' := hα.carrier'.trans hU
        injOn := fun j => (strandCrossings_self_eq_empty_iff hf).1 (hself j)
        injOn' := fun j => (strandCrossings_self_eq_empty_iff hf').1 (hself' j)
        cross := ⟨_, hx.mem_Icc 0 1 (by decide), _, hx.mem_Icc 0 2 (by decide), _,
          hx'.mem_Icc 0 1 (by decide), _, hx'.mem_Icc 0 2 (by decide), q₁, q₂, q₃, r₃, q₁', q₂',
          q₃', r₃', c₁, c₂, c₃, c₁', c₂', c₃', ho⟩ }, hfol⟩
  · rintro ⟨s, w, b, h, h', z, r, α, α', hr, hα, hfol⟩
    obtain ⟨z, rfl⟩ : ∃ z₀ : ℝ × ℝ, z = (z₀.1 + s, z₀.2) := ⟨(z.1 - s, z.2), by simp⟩
    obtain ⟨hT, hT', hd, -⟩ := (agreeOver_iff h h' hr).1 hα.agree
    obtain ⟨s₁, hs₁, u₁, hu₁, s₂, hs₂, u₂, hu₂, q₁, q₂, q₃, r₃, q₁', q₂', q₃', r₃', c₁, c₂, c₃, c₁',
      c₂', c₃', ho⟩ := hα.cross
    obtain ⟨x, hx, rfl, rfl⟩ := (exists_crossOnceAt_iff (fun j => (hα.strand j).2.1) hs₁ hu₁).1
      ⟨q₁, q₂, q₃, r₃, c₁, c₂, c₃⟩
    obtain ⟨x', hx', rfl, rfl⟩ := (exists_crossOnceAt_iff (fun j => (hα.strand' j).2.1) hs₂ hu₂).1
      ⟨q₁', q₂', q₃', r₃', c₁', c₂', c₃'⟩
    have hcar := hα.carrier.trans hU.symm
    have hcar' := hα.carrier'.trans hU.symm
    have hX := isTriple_box h hα.agree.2.2.1 hd hα.strand hcar hx
    have hX' := isTriple_box h' hα.agree.2.2.2.1 hd hα.strand' hcar' hx'
    have hends : Function.Injective fun p : Fin 3 × Bool =>
        TangleB.proj (α p.1 (if p.2 then 1 else 0)) := by
      rintro ⟨i, e⟩ ⟨j, e'⟩ hij
      have hI (e : Bool) : (if e then 1 else 0 : ℝ) ∈ Icc (0 : ℝ) 1 := by cases e <;> simp
      obtain rfl : i = j := by
        by_contra hne
        have h₁ := ((hx.eq_iff i j hne _ (hI e) _ (hI e')).1 hij).1
        have h₂ := hX.mem_Ioo hX' hα.ends ho hne
        rw [← h₁] at h₂
        cases e <;> simp at h₂
      have := hα.injOn i (hI e) (hI e') hij
      cases e <;> cases e' <;> simp_all
    obtain ⟨σ, σ', hσ, hσ', hσσ', hrun, hrun'⟩ := exists_agreeOutsideDisc h h' hr
      ⟨hα.agree, hα.strand, hα.strand', hα.ends, hcar, hcar', fun i j => hx.disjoint,
        fun i j => hx'.disjoint⟩ hends
    have hs (j : Fin 3) : IsShort T (σ j) := ⟨(hσ.1 j).1, (hσ.1 j).2.1, (hσ.1 j).2.2.1⟩
    have hs' (j : Fin 3) : IsShort T' (σ' j) := ⟨(hσ'.1 j).1, (hσ'.1 j).2.1, (hσ'.1 j).2.2.1⟩
    have hstart (j : Fin 3) : T.curve (σ j).1 (σ j).2.1 = T'.curve (σ' j).1 (σ' j).2.1 := by
      have h₁ := (hrun j).follows_iff h (hs j)
      have h₂ := (hrun' j).follows_iff h' (hs' j)
      refine toBox_injective h.depth_pos (s := s) ?_
      by_cases hF : Follows (box T h) (α j)
      · rw [h₁.1 hF, h₂.1 ((hfol j).1 hF), (hα.ends j).1]
      · have h₃ := (hrun j).ends.resolve_left fun h => hF (h₁.2 h.1)
        have h₄ := (hrun' j).ends.resolve_left fun h => hF ((hfol j).2 (h₂.2 h.1))
        rw [h₃.1, h₄.1, (hα.ends j).2]
    choose f hf using hrun
    choose f' hf' using hrun'
    obtain ⟨hI, hset, hover⟩ := (crossPairwise_iff h.depth_pos hf).1 hx
    obtain ⟨hI', hset', hover'⟩ := (crossPairwise_iff h'.depth_pos hf').1 hx'
    refine ⟨hT, hT', σ, σ', hσσ', fun i => (strandCrossings_self_eq_empty_iff hf).2 (hα.injOn i),
      fun i => (strandCrossings_self_eq_empty_iff hf').2 (hα.injOn' i), fun i j hij =>
      ⟨by rw [hset i j hij.ne, ncard_singleton], by rw [hset' i j hij.ne, ncard_singleton],
        hover i j hij, hover' i j hij⟩,
      fun i => ⟨hstart i, fun j l hij hil hjl p hp q hq p' hp' q' hq' => ?_⟩⟩
    rw [hset i j hij, mem_singleton_iff] at hp
    rw [hset i l hil, mem_singleton_iff] at hq
    rw [hset' i j hij, mem_singleton_iff] at hp'
    rw [hset' i l hil, mem_singleton_iff] at hq'
    rw [hp, hq, hp', hq']
    have m₁ := (hf i).lt_iff h (hs i) (hI i j hij) (hI i l hil)
    have m₂ := (hf' i).lt_iff h' (hs' i) (hI' i l hil) (hI' i j hij)
    by_cases hF : Follows (box T h) (α i)
    · rw [m₁.1 hF, m₂.1 ((hfol i).1 hF)]
      exact hX.lt_iff_lt hX' hα.ends ho hij hil hjl
    · rw [m₁.2 hF, m₂.2 fun hF' => hF ((hfol i).2 hF')]
      exact hX.lt_iff_lt hX' hα.ends ho hil hij hjl.symm

end Published2.Links.TangleBox
