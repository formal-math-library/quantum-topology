/-
The value of a contraction of surface data.
-/
import Canon.Lemmas.Frobenius.OpenClosed.StateSumGlue
import Canon.Lemmas.OpenClosedTFT.Data.ContractionStep

/-!
# The value under contraction

When the pieces of a datum are evaluated at distinct arguments, plugging the copairings into the
arguments of a list of the glued pairs gives the value of the contraction, in whatever order the
pairs are listed.

## Main definitions

* `OpenClosedTFT.IsPairList`: a list enumerating the pairs of two involutions.
* `OpenClosedTFT.StateSum.glueList`: plugging the copairings into the pairs of a list in turn.

## Main results

* `OpenClosedTFT.StateSum.glueList_value`.
-/

open CategoryTheory MonoidalCategory SymmetricWord Function

universe w w' v u

namespace OpenClosedTFT

section PairList

variable {γ γ' α α' : Type*}

/-- The two pieces of a pair of circles or of intervals. -/
def pairPieces : (γ × γ) ⊕ (α × α) → List (γ ⊕ α)
  | Sum.inl p => [Sum.inl p.1, Sum.inl p.2]
  | Sum.inr p => [Sum.inr p.1, Sum.inr p.2]

/-- The pieces of a list of pairs are carried along by maps of the pieces. -/
theorem flatMap_pairPieces_map (f : γ → γ') (g : α → α') (L : List ((γ × γ) ⊕ (α × α))) :
    (L.map (Sum.map (Prod.map f f) (Prod.map g g))).flatMap pairPieces =
      (L.flatMap pairPieces).map (Sum.map f g) := by
  induction L with
  | nil => rfl
  | cons p L ih => rcases p with p | p <;> simp [pairPieces, ih]

/-- The list holds every pair of the two involutions once, in either order. -/
structure IsPairList (gc : Equiv.Perm γ) (ga : Equiv.Perm α) (L : List ((γ × γ) ⊕ (α × α))) :
    Prop where
  /-- No piece occurs twice. -/
  nodup : (L.flatMap pairPieces).Nodup
  /-- The pairs of circles are pairs of the involution. -/
  circle_eq : ∀ c c', Sum.inl (c, c') ∈ L → gc c = c' ∧ gc c' = c
  /-- The pairs of intervals are pairs of the involution. -/
  interval_eq : ∀ a b, Sum.inr (a, b) ∈ L → ga a = b ∧ ga b = a
  /-- Every moved circle occurs. -/
  circle_mem : ∀ c, gc c ≠ c → Sum.inl c ∈ L.flatMap pairPieces
  /-- Every moved interval occurs. -/
  interval_mem : ∀ a, ga a ≠ a → Sum.inr a ∈ L.flatMap pairPieces

end PairList

namespace StateSum

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [SymmetricCategory V]
  (K : KnowledgeableFrobenius V) {γ₀ : Type w} {α₀ : Type w'} [DecidableEq γ₀] [DecidableEq α₀]
  {M : V}

/-- Plugging the copairing into one pair. -/
noncomputable def gluePair :
    (γ₀ × γ₀) ⊕ (α₀ × α₀) → Multi (pieceObj K (γ := γ₀) (α := α₀)) M →
      Multi (pieceObj K (γ := γ₀) (α := α₀)) M
  | Sum.inl p => glueCirclesMap K p.1 p.2
  | Sum.inr p => glueIntervalsMap K p.1 p.2

/-- Plugging the copairings into the pairs of a list, from the first on. -/
noncomputable def glueList (L : List ((γ₀ × γ₀) ⊕ (α₀ × α₀)))
    (f : Multi (pieceObj K (γ := γ₀) (α := α₀)) M) :
    Multi (pieceObj K (γ := γ₀) (α := α₀)) M :=
  L.foldl (fun f p => gluePair K p f) f

variable {γ γ' α α' : Type} [Fintype γ] [Fintype α] [Fintype γ'] [Fintype α']
  {d : SurfaceDatum.{0, 0, 0} γ α} {e : SurfaceDatum.{0, 0, 0} γ' α'} {gc : Equiv.Perm γ}
  {ga : Equiv.Perm α} {ic : γ' → γ} {ia : α' → α}

/-- Plugging the copairings into all pairs computes the value of the contraction. -/
theorem glueList_value {L : List ((γ × γ) ⊕ (α × α))} (hL : IsPairList gc ga L)
    (h : d.IsContraction e gc ga ic ia) {nc : γ → γ₀} {na : α → α₀} (hnc : Injective nc)
    (hna : Injective na) :
    glueList K (L.map (Sum.map (Prod.map nc nc) (Prod.map na na)))
        (value K d (fun c => circleArg K (nc c)) (fun a => intervalArg K (na a))) =
      value K e (fun c => circleArg K (nc (ic c))) (fun a => intervalArg K (na (ia a))) := by
  classical
  induction hn : L.length generalizing γ α e with
  | zero =>
    obtain rfl := List.eq_nil_of_length_eq_zero hn
    obtain rfl : gc = 1 := Equiv.ext fun c => by
      by_contra hc; simpa using hL.circle_mem c hc
    obtain rfl : ga = 1 := Equiv.ext fun a => by
      by_contra ha; simpa using hL.interval_mem a ha
    let ec := Equiv.ofBijective ic ⟨h.injective_circles,
      Set.range_eq_univ.1 (h.range_circles.trans (Set.eq_univ_of_forall fun _ => rfl))⟩
    let ea := Equiv.ofBijective ia ⟨h.injective_intervals,
      Set.range_eq_univ.1 (h.range_intervals.trans (Set.eq_univ_of_forall fun _ => rfl))⟩
    obtain ⟨i⟩ := (SurfaceDatum.isContraction_relabel (d := d) ec ea).nonempty_iso h
    rw [← value_iso K _ _ _ i, value_relabel]
    have h₁ : ∀ c, ic (ec.symm c) = c := ec.apply_symm_apply
    have h₂ : ∀ a, ia (ea.symm a) = a := ea.apply_symm_apply
    simp [glueList, comp_def, h₁, h₂]
  | succ n ih =>
    obtain ⟨p, L, rfl⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_length_eq_add_one hn)
    have hn' : L.length = n := by simpa using hn
    obtain ⟨hnd, hce, hie, hcm, him⟩ := hL
    simp only [List.flatMap_cons] at hnd hcm him
    have htail : ∀ z ∈ L.flatMap pairPieces, z ∉ pairPieces p := fun z hz hz' =>
      (List.nodup_append.1 hnd).2.2 z hz' z hz rfl
    rcases p with ⟨c, c'⟩ | ⟨a, b⟩
    · obtain ⟨hc, hc'⟩ := hce c c' List.mem_cons_self
      have hne : c ≠ c' := fun e => by simp [pairPieces, e] at hnd
      have hmem : ∀ x, gc x ≠ c ∧ gc x ≠ c' ↔ x ≠ c ∧ x ≠ c' := fun x => by
        rw [and_comm]
        exact and_congr (gc.injective.ne_iff' hc) (gc.injective.ne_iff' hc')
      have hi : ∀ x, ic x ≠ c ∧ ic x ≠ c' := fun x => by
        have : gc (ic x) = ic x := (Set.ext_iff.1 h.range_circles _).1 ⟨x, rfl⟩
        exact ⟨fun e => hne (by rw [e, hc] at this; exact this.symm),
          fun e => hne (by rw [e, hc'] at this; exact this)⟩
      obtain ⟨L', rfl⟩ : ∃ L' : List (({x // x ≠ c ∧ x ≠ c'} × {x // x ≠ c ∧ x ≠ c'}) ⊕ (α × α)),
          L'.map (Sum.map (Prod.map Subtype.val Subtype.val) (Prod.map id id)) = L := by
        rw [← Set.mem_range, Set.range_list_map]
        rintro (⟨x, y⟩ | q) hq
        · have hne' : ∀ z, Sum.inl z ∈ pairPieces (Sum.inl (x, y) : (γ × γ) ⊕ (α × α)) →
              z ≠ c ∧ z ≠ c' := fun z hz => by
            have hz' := htail _ (List.mem_flatMap.2 ⟨_, hq, hz⟩)
            simpa [pairPieces] using hz'
          exact ⟨Sum.inl (⟨x, hne' x (by simp [pairPieces])⟩, ⟨y, hne' y (by simp [pairPieces])⟩),
            rfl⟩
        · exact ⟨Sum.inr q, rfl⟩
      rw [flatMap_pairPieces_map] at hnd hcm him
      have hL' : IsPairList (gc.subtypePerm hmem) ga L' := by
        refine ⟨((List.nodup_append.1 hnd).2.1).of_map _, ?_, ?_, fun x hx => ?_, fun x hx => ?_⟩
        · intro x y hxy
          have := hce x y (List.mem_cons_of_mem _ (List.mem_map.2 ⟨_, hxy, rfl⟩))
          exact ⟨Subtype.ext this.1, Subtype.ext this.2⟩
        · intro x y hxy
          exact hie x y (List.mem_cons_of_mem _ (List.mem_map.2 ⟨_, hxy, rfl⟩))
        · have := hcm x.1 fun e => hx (Subtype.ext e)
          rcases List.mem_append.1 this with h' | h'
          · simp [pairPieces, x.2.1, x.2.2] at h'
          · obtain ⟨z | z, hz, e⟩ := List.mem_map.1 h'
            · obtain rfl : z = x := Subtype.ext (Sum.inl.inj e)
              exact hz
            · cases e
        · simpa [pairPieces] using him x hx
      obtain ⟨e₁, he₁⟩ := SurfaceDatum.exists_isContraction (d.glueCircles c c')
        (gc := gc.subtypePerm hmem) (fun x => Subtype.ext (h.involutive_circles x))
        h.involutive_intervals (ic := fun x => ⟨ic x, hi x⟩)
        (fun x y e => h.injective_circles (congrArg Subtype.val e)) h.injective_intervals
        (Set.ext fun x => ⟨fun ⟨y, hy⟩ => hy ▸ Subtype.ext
            ((Set.ext_iff.1 h.range_circles _).1 ⟨y, rfl⟩),
          fun hx => ((Set.ext_iff.1 h.range_circles _).2 (congrArg Subtype.val hx)).imp
            fun y hy => Subtype.ext hy⟩) h.range_intervals
      obtain ⟨i⟩ := (he₁.of_glueCircles hne hc hc' fun _ => rfl).nonempty_iso h
      rw [← value_iso K _ _ _ i]
      refine Eq.trans ?_ (ih hL' he₁ (nc := fun x => nc x.1) (hnc.comp Subtype.val_injective) hna
        (by simpa using hn'))
      rw [List.map_cons, List.map_map, Sum.map_comp_map, Prod.map_comp_map, Prod.map_comp_map]
      change glueList K _ (glueCirclesMap K (nc c) (nc c') _) = _
      rw [value_glueCircles K d (hnc.ne hne) hne rfl rfl]
      · rfl
      · exact fun z h₁ h₂ => ⟨Multi.avoids_atom fun e => h₁ (hnc (Sum.inl.inj e)).symm,
          Multi.avoids_atom fun e => h₂ (hnc (Sum.inl.inj e)).symm⟩
      · exact fun z => ⟨Multi.avoids_atom Sum.inl_ne_inr, Multi.avoids_atom Sum.inl_ne_inr⟩
    · obtain ⟨ha, hb⟩ := hie a b List.mem_cons_self
      have hne : a ≠ b := fun e => by simp [pairPieces, e] at hnd
      have hmem : ∀ x, ga x ≠ a ∧ ga x ≠ b ↔ x ≠ a ∧ x ≠ b := fun x => by
        rw [and_comm]
        exact and_congr (ga.injective.ne_iff' ha) (ga.injective.ne_iff' hb)
      have hi : ∀ x, ia x ≠ a ∧ ia x ≠ b := fun x => by
        have : ga (ia x) = ia x := (Set.ext_iff.1 h.range_intervals _).1 ⟨x, rfl⟩
        exact ⟨fun e => hne (by rw [e, ha] at this; exact this.symm),
          fun e => hne (by rw [e, hb] at this; exact this)⟩
      obtain ⟨L', rfl⟩ : ∃ L' : List ((γ × γ) ⊕ ({x // x ≠ a ∧ x ≠ b} × {x // x ≠ a ∧ x ≠ b})),
          L'.map (Sum.map (Prod.map id id) (Prod.map Subtype.val Subtype.val)) = L := by
        rw [← Set.mem_range, Set.range_list_map]
        rintro (q | ⟨x, y⟩) hq
        · exact ⟨Sum.inl q, rfl⟩
        · have hne' : ∀ z, Sum.inr z ∈ pairPieces (Sum.inr (x, y) : (γ × γ) ⊕ (α × α)) →
              z ≠ a ∧ z ≠ b := fun z hz => by
            have hz' := htail _ (List.mem_flatMap.2 ⟨_, hq, hz⟩)
            simpa [pairPieces] using hz'
          exact ⟨Sum.inr (⟨x, hne' x (by simp [pairPieces])⟩, ⟨y, hne' y (by simp [pairPieces])⟩),
            rfl⟩
      rw [flatMap_pairPieces_map] at hnd hcm him
      have hL' : IsPairList gc (ga.subtypePerm hmem) L' := by
        refine ⟨((List.nodup_append.1 hnd).2.1).of_map _, ?_, ?_, fun x hx => ?_, fun x hx => ?_⟩
        · intro x y hxy
          exact hce x y (List.mem_cons_of_mem _ (List.mem_map.2 ⟨_, hxy, rfl⟩))
        · intro x y hxy
          have := hie x y (List.mem_cons_of_mem _ (List.mem_map.2 ⟨_, hxy, rfl⟩))
          exact ⟨Subtype.ext this.1, Subtype.ext this.2⟩
        · simpa [pairPieces] using hcm x hx
        · have := him x.1 fun e => hx (Subtype.ext e)
          rcases List.mem_append.1 this with h' | h'
          · simp [pairPieces, x.2.1, x.2.2] at h'
          · obtain ⟨z | z, hz, e⟩ := List.mem_map.1 h'
            · cases e
            · obtain rfl : z = x := Subtype.ext (Sum.inr.inj e)
              exact hz
      obtain ⟨e₁, he₁⟩ := SurfaceDatum.exists_isContraction (d.glueIntervals a b)
        h.involutive_circles (ga := ga.subtypePerm hmem)
        (fun x => Subtype.ext (h.involutive_intervals x)) h.injective_circles
        (ia := fun x => ⟨ia x, hi x⟩)
        (fun x y e => h.injective_intervals (congrArg Subtype.val e)) h.range_circles
        (Set.ext fun x => ⟨fun ⟨y, hy⟩ => hy ▸ Subtype.ext
            ((Set.ext_iff.1 h.range_intervals _).1 ⟨y, rfl⟩),
          fun hx => ((Set.ext_iff.1 h.range_intervals _).2 (congrArg Subtype.val hx)).imp
            fun y hy => Subtype.ext hy⟩)
      obtain ⟨i⟩ := (he₁.of_glueIntervals hne ha hb fun _ => rfl).nonempty_iso h
      rw [← value_iso K _ _ _ i]
      refine Eq.trans ?_ (ih hL' he₁ hnc (na := fun x => na x.1) (hna.comp Subtype.val_injective)
        (by simpa using hn'))
      rw [List.map_cons, List.map_map, Sum.map_comp_map, Prod.map_comp_map, Prod.map_comp_map]
      change glueList K _ (glueIntervalsMap K (na a) (na b) _) = _
      rw [value_glueIntervals K d (hna.ne hne) hne rfl rfl]
      · rfl
      · exact fun z => ⟨Multi.avoids_atom Sum.inr_ne_inl, Multi.avoids_atom Sum.inr_ne_inl⟩
      · exact fun z h₁ h₂ => ⟨Multi.avoids_atom fun e => h₁ (hna (Sum.inr.inj e)).symm,
          Multi.avoids_atom fun e => h₂ (hna (Sum.inr.inj e)).symm⟩

end StateSum

end OpenClosedTFT
