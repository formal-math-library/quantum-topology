/-
The Kontsevich integral of a tangle with closed components does not depend on two conventions
of its formula.
-/
import Canon.Kontsevich.FinalFramedTangle
import Canon.Lemmas.Kontsevich.StringLinkRelabel

/-!
# Two conventions in the integral of a tangle that do not matter

The coefficient of a chord diagram in the Kontsevich integral of a tangle, whose components may
be arcs or closed curves, is an integral, over the decreasing sequences of regular levels, of a
sum over the pairings. As for a tangle made of strings, two conventions enter the formula
without changing the integral.

* The sign of a point. At a regular level no point of the tangle is critical, so a sign function
  that is the opposite of `sign` at every non-critical point gives every chord the same product
  of the signs of its two points, hence the same coefficients.
* The order in which the two points of a chord are listed. If the larger point is listed first,
  the two feet of every chord exchange their names. The deframing of a chord diagram does not
  depend on these names, on components of any kinds: in each of its terms some chords with both
  feet on one component are made isolated at the beginning of that component, where they come
  in the order of their first feet; the exchange of the names changes this order and the names
  of the feet of the other chords, and both changes are isomorphisms of chord diagrams.

## Main results

* `Kontsevich.finalFramedTangleIntegral.ofFeet_map`: the class of a chord diagram does not
  change when its feet are renamed chord by chord.
* `Kontsevich.finalFramedTangleIntegral.deframed_flipFeet`: the deframing does not depend on the
  names of the two feet of a chord.
* `Kontsevich.finalFramedTangleIntegral.measurableSet_levels`: the decreasing sequences of
  regular levels of a tangle form a measurable set.
* `Kontsevich.finalFramedTangleIntegral.coefficient_eq_of_sign`: the coefficient for another
  sign.
* `Kontsevich.finalFramedTangleIntegral.coefficient_flipFeet_eq_of_isChord_swap`: the
  coefficient for chords listed in the other order.
* `Kontsevich.finalFramedTangleIntegral.finsum_coefficient_flipFeet_smul_deframed`: the term of
  the integral written with the feet of every chord exchanged.
-/

noncomputable section

namespace Kontsevich

namespace finalFramedTangleIntegral

open Jacobi MeasureTheory Set
open stringLinkIntegral (IsFeetOf IsFeetCode feetDiagram selfChords isolated flipFeet)
open scoped ContDiff

variable {n d : ℕ}

/-! ### Renaming the feet of a chord diagram -/

/-- A family of words whose words are rearrangements of the words of a chord diagram lists the
feet of a chord diagram. -/
theorem isFeetCode_of_perm {W W' : Fin n → List (Fin d × Bool)} (hW : IsFeetCode W)
    (h : ∀ i, (W' i).Perm (W i)) : IsFeetCode W' :=
  ⟨fun i => (h i).nodup_iff.mpr (hW.1 i),
    fun i i' hii' _ hf hf' => hW.2.1 i i' hii' ((h i).mem_iff.mp hf) ((h i').mem_iff.mp hf'),
    fun f => (hW.2.2 f).imp fun i hi => (h i).mem_iff.mpr hi⟩

/-- Renaming the feet by a bijection turns the list of the feet of a chord diagram into such a
list. -/
theorem isFeetCode_map (g : Equiv.Perm (Fin d × Bool)) {W : Fin n → List (Fin d × Bool)}
    (hW : IsFeetCode W) : IsFeetCode fun i => (W i).map g := by
  refine ⟨fun i => (hW.1 i).map g.injective,
    fun i i' h => List.disjoint_map g.injective (hW.2.1 i i' h), fun f => ?_⟩
  obtain ⟨i, hi⟩ := hW.2.2 (g.symm f)
  exact ⟨i, List.mem_map.mpr ⟨_, hi, g.apply_symm_apply f⟩⟩

/-- The class of a chord diagram on components of any kinds does not change when its feet are
renamed by a bijection that sends the two feet of a chord to the two feet of a chord. -/
theorem ofFeet_map (κ : Fin n → SiteKind) (g : Equiv.Perm (Fin d × Bool))
    (hg : ∀ f : Fin d × Bool, g (f.1, !f.2) = ((g f).1, !(g f).2))
    (W : Fin n → List (Fin d × Bool)) : ofFeet κ (fun i => (W i).map g) = ofFeet κ W := by
  by_cases hW : IsFeetCode W
  · have hW' := isFeetCode_map g hW
    unfold ofFeet
    rw [dif_pos hW, dif_pos hW']
    refine TangleSpace.of_iso ?_
    refine TangleDiagram.Iso.of_pair (κ := κ) (D := feetDiagram W hW) (E := feetDiagram _ hW')
      (Equiv.refl _) g (fun x => ?_) (fun s => SiteKind.SameLegs.of_eq _ rfl)
    rcases x with ⟨v, _⟩ | f
    · exact v.elim0
    · exact congrArg Sum.inr (hg f).symm
  · have hW' : ¬ IsFeetCode fun i => (W i).map g := by
      intro h
      refine hW ?_
      have h2 := isFeetCode_map g.symm h
      simpa [Function.comp_def] using h2
    unfold ofFeet
    rw [dif_neg hW, dif_neg hW']

/-! ### Rows of isolated chords -/

/-- The feet of the chords numbered by the list `l`, each chord with its two feet next to each
other: the word of a row of isolated chords. -/
def feetPairs (l : List (Fin d)) : List (Fin d × Bool) :=
  l.flatMap fun j => [(j, false), (j, true)]

/-- The row of isolated chords of a list that begins with the chord `j` begins with the two feet
of `j`. -/
theorem feetPairs_cons (j : Fin d) (l : List (Fin d)) :
    feetPairs (j :: l) = (j, false) :: (j, true) :: feetPairs l := rfl

/-- A foot lies in the row of isolated chords of a list exactly when its chord is in the
list. -/
theorem mem_feetPairs {l : List (Fin d)} {f : Fin d × Bool} : f ∈ feetPairs l ↔ f.1 ∈ l := by
  unfold feetPairs
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨j, hj, hf⟩
    rw [List.mem_cons, List.mem_singleton] at hf
    rcases hf with rfl | rfl <;> exact hj
  · intro hf
    refine ⟨f.1, hf, ?_⟩
    obtain ⟨j, b⟩ := f
    cases b <;> simp

/-- A list of chords whose row of isolated chords has no foot twice has no chord twice. -/
theorem nodup_of_nodup_feetPairs {l : List (Fin d)} (h : (feetPairs l).Nodup) : l.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons j l ih =>
    rw [feetPairs_cons, List.nodup_cons, List.nodup_cons] at h
    refine List.nodup_cons.mpr ⟨fun hj => h.2.1 (mem_feetPairs.mpr hj), ih h.2.2⟩

/-- The rows of isolated chords of two rearrangements of a list of chords are rearrangements of
each other. -/
theorem feetPairs_perm {l l' : List (Fin d)} (h : l.Perm l') :
    (feetPairs l).Perm (feetPairs l') :=
  h.flatMap_right _

/-- Renaming the chords in a row of isolated chords gives the row of the renamed chords. -/
theorem map_feetPairs (π : Equiv.Perm (Fin d)) (l : List (Fin d)) :
    (feetPairs l).map (Equiv.prodCongr π (Equiv.refl Bool)) = feetPairs (l.map π) := by
  unfold feetPairs
  rw [List.map_flatMap, List.flatMap_map]
  rfl

/-- Exchanging two chords that are not in a list of chords does not change the list. -/
theorem map_swap_eq_self {x y : Fin d} {l : List (Fin d)} (hx : x ∉ l) (hy : y ∉ l) :
    l.map (Equiv.swap x y) = l := by
  refine (List.map_congr_left fun j hj => ?_).trans (List.map_id l)
  exact Equiv.swap_apply_of_ne_of_ne (fun h => hx (h ▸ hj)) (fun h => hy (h ▸ hj))

/-- Exchanging two chords does not change a list of feet of other chords. -/
theorem map_prodCongr_swap_eq_self {x y : Fin d} {L : List (Fin d × Bool)}
    (h : ∀ f ∈ L, f.1 ≠ x ∧ f.1 ≠ y) :
    L.map (Equiv.prodCongr (Equiv.swap x y) (Equiv.refl Bool)) = L := by
  refine (List.map_congr_left fun f hf => ?_).trans (List.map_id L)
  exact Prod.ext (Equiv.swap_apply_of_ne_of_ne (h f hf).1 (h f hf).2) rfl

/-- In the word of a chord diagram on one component that begins with a row of isolated chords,
the isolated chords can be listed in another order without changing the class of the
diagram. -/
theorem ofFeet_update_feetPairs_of_perm (κ : Fin n → SiteKind) {l l' : List (Fin d)}
    (h : l.Perm l') :
    ∀ (W : Fin n → List (Fin d × Bool)) (i₀ : Fin n) (pre : List (Fin d))
      (suf : List (Fin d × Bool)), IsFeetCode W → W i₀ = feetPairs (pre ++ l) ++ suf →
      ofFeet κ (Function.update W i₀ (feetPairs (pre ++ l') ++ suf)) = ofFeet κ W := by
  induction h with
  | nil =>
    intro W i₀ pre suf _ hW₀
    rw [← hW₀, Function.update_eq_self]
  | cons x _ ih =>
    intro W i₀ pre suf hW hW₀
    have := ih W i₀ (pre ++ [x]) suf hW (by simpa using hW₀)
    simpa using this
  | swap x y l =>
    intro W i₀ pre suf hW hW₀
    have hnd := hW.1 i₀
    rw [hW₀, List.nodup_append'] at hnd
    obtain ⟨hnd1, -, hdisj⟩ := hnd
    have hlab := nodup_of_nodup_feetPairs hnd1
    rw [List.nodup_append'] at hlab
    obtain ⟨-, hyxl, hpre⟩ := hlab
    rw [List.nodup_cons, List.nodup_cons] at hyxl
    have hxy : x ≠ y := fun e => hyxl.1 (e ▸ List.mem_cons_self)
    have hxpre : x ∉ pre := fun hx => hpre hx (List.mem_cons_of_mem _ List.mem_cons_self)
    have hypre : y ∉ pre := fun hy => hpre hy List.mem_cons_self
    have hxl : x ∉ l := hyxl.2.1
    have hyl : y ∉ l := fun hy => hyxl.1 (List.mem_cons_of_mem _ hy)
    have hxmem : ∀ b, (x, b) ∈ W i₀ := fun b => by
      rw [hW₀]
      exact List.mem_append_left _ (mem_feetPairs.mpr (by simp))
    have hymem : ∀ b, (y, b) ∈ W i₀ := fun b => by
      rw [hW₀]
      exact List.mem_append_left _ (mem_feetPairs.mpr (by simp))
    have hsuf : ∀ f ∈ suf, f.1 ≠ x ∧ f.1 ≠ y := by
      intro f hf
      constructor
      · intro e
        exact hdisj (mem_feetPairs.mpr (by rw [e]; simp)) hf
      · intro e
        exact hdisj (mem_feetPairs.mpr (by rw [e]; simp)) hf
    have hother : ∀ i, i ≠ i₀ → ∀ f ∈ W i, f.1 ≠ x ∧ f.1 ≠ y := by
      intro i hi f hf
      constructor
      · intro e
        exact hW.2.1 i i₀ hi hf (by rw [← Prod.mk.eta (p := f), e]; exact hxmem _)
      · intro e
        exact hW.2.1 i i₀ hi hf (by rw [← Prod.mk.eta (p := f), e]; exact hymem _)
    have hmap : Function.update W i₀ (feetPairs (pre ++ x :: y :: l) ++ suf) =
        fun i => (W i).map (Equiv.prodCongr (Equiv.swap x y) (Equiv.refl Bool)) := by
      funext i
      by_cases hi : i = i₀
      · subst hi
        rw [Function.update_self, hW₀, List.map_append, map_feetPairs,
          map_prodCongr_swap_eq_self hsuf, List.map_append, List.map_cons, List.map_cons,
          Equiv.swap_apply_right, Equiv.swap_apply_left, map_swap_eq_self hxpre hypre,
          map_swap_eq_self hxl hyl]
      · rw [Function.update_of_ne hi, map_prodCongr_swap_eq_self (hother i hi)]
    rw [hmap]
    exact ofFeet_map κ _ (fun f => rfl) W
  | @trans l₁ l₂ l₃ h₁ _ ih₁ ih₂ =>
    intro W i₀ pre suf hW hW₀
    have e₁ := ih₁ W i₀ pre suf hW hW₀
    have hW₂ : IsFeetCode (Function.update W i₀ (feetPairs (pre ++ l₂) ++ suf)) := by
      refine isFeetCode_of_perm hW fun i => ?_
      by_cases hi : i = i₀
      · subst hi
        rw [Function.update_self, hW₀]
        exact (feetPairs_perm (List.Perm.append_left pre h₁.symm)).append_right suf
      · rw [Function.update_of_ne hi]
    have e₂ := ih₂ (Function.update W i₀ (feetPairs (pre ++ l₂) ++ suf)) i₀ pre suf hW₂
      (Function.update_self ..)
    rw [Function.update_idem] at e₂
    rw [e₂, e₁]

/-! ### The deframing and the names of the feet -/

/-- In the words of a chord diagram that begin with rows of isolated chords, the isolated chords
of every component can be listed in another order without changing the class of the diagram. -/
theorem ofFeet_feetPairs_append_of_perm (κ : Fin n → SiteKind) {L L' : Fin n → List (Fin d)}
    {R : Fin n → List (Fin d × Bool)} (hV : IsFeetCode fun i => feetPairs (L i) ++ R i)
    (h : ∀ i, (L i).Perm (L' i)) :
    ofFeet κ (fun i => feetPairs (L' i) ++ R i) = ofFeet κ fun i => feetPairs (L i) ++ R i := by
  classical
  have key : ∀ T : Finset (Fin n),
      ofFeet κ (fun i => feetPairs (if i ∈ T then L' i else L i) ++ R i) =
        ofFeet κ fun i => feetPairs (L i) ++ R i := by
    intro T
    induction T using Finset.induction_on with
    | empty => simp
    | insert i₀ T hi₀ ih =>
      have hcode : IsFeetCode fun i => feetPairs (if i ∈ T then L' i else L i) ++ R i := by
        refine isFeetCode_of_perm hV fun i => ?_
        by_cases hi : i ∈ T
        · rw [if_pos hi]
          exact (feetPairs_perm (h i).symm).append_right _
        · rw [if_neg hi]
      have hupd : (fun i => feetPairs (if i ∈ insert i₀ T then L' i else L i) ++ R i) =
          Function.update (fun i => feetPairs (if i ∈ T then L' i else L i) ++ R i) i₀
            (feetPairs ([] ++ L' i₀) ++ R i₀) := by
        funext i
        by_cases hi : i = i₀
        · subst hi
          simp
        · simp [hi, Finset.mem_insert]
      rw [hupd, ofFeet_update_feetPairs_of_perm κ (h i₀) _ i₀ [] (R i₀) hcode (by simp [hi₀]), ih]
  simpa using key Finset.univ

/-- The chords with both feet on one component do not depend on the names of the two feet of the
chords. -/
theorem selfChords_flipFeet (W : Fin n → List (Fin d × Bool)) :
    selfChords (flipFeet W) = selfChords W := by
  unfold selfChords
  refine Finset.filter_congr fun j _ => exists_congr fun i => ?_
  rw [stringLinkIntegral.mem_flipFeet_iff, stringLinkIntegral.mem_flipFeet_iff]
  exact and_comm

/-- The bijection of the feet that exchanges the names of the two feet of every chord outside
the set `S`. -/
def flipOutside (S : Finset (Fin d)) : Equiv.Perm (Fin d × Bool) :=
  Function.Involutive.toPerm (fun f => (f.1, if f.1 ∈ S then f.2 else !f.2)) fun f => by
    by_cases h : f.1 ∈ S <;> simp [h]

/-- The value of the exchange outside `S` at a foot. -/
theorem flipOutside_apply (S : Finset (Fin d)) (f : Fin d × Bool) :
    flipOutside S f = (f.1, if f.1 ∈ S then f.2 else !f.2) := rfl

/-- Making chords isolated gives diagrams of the same class for a chord diagram and for the
diagram with the names of the two feet of every chord exchanged, on components of any kinds: the
isolated chords come in another order, and the names of the feet of the other chords are
exchanged. -/
theorem ofFeet_isolated_flipFeet (κ : Fin n → SiteKind) {W : Fin n → List (Fin d × Bool)}
    (hW : IsFeetCode W) {S : Finset (Fin d)} (hS : S ⊆ selfChords W) :
    ofFeet κ (isolated (flipFeet W) S) = ofFeet κ (isolated W S) := by
  have e₁ : isolated W S = fun i =>
      feetPairs (((W i).filter fun f => f.1 ∈ S ∧ f.2 = false).map Prod.fst) ++
        (W i).filter fun f => f.1 ∉ S := by
    funext i
    unfold isolated feetPairs
    rw [List.flatMap_map]
    congr 1
    refine List.flatMap_congr fun f hf => ?_
    have h2 : f.2 = false := (of_decide_eq_true (List.mem_filter.mp hf).2).2
    rw [← h2]
  have e₂ : isolated (flipFeet W) S = fun i =>
      feetPairs (((W i).filter fun f => f.1 ∈ S ∧ f.2 = true).map Prod.fst) ++
        ((W i).filter fun f => f.1 ∉ S).map fun f => (f.1, !f.2) := by
    funext i
    unfold isolated flipFeet feetPairs
    rw [List.filter_map, List.filter_map, List.flatMap_map, List.flatMap_map]
    congr 1
    · have hfil : (W i).filter ((fun f : Fin d × Bool => decide (f.1 ∈ S ∧ f.2 = false)) ∘
          fun f => (f.1, !f.2)) = (W i).filter fun f => f.1 ∈ S ∧ f.2 = true := by
        refine List.filter_congr fun f _ => ?_
        obtain ⟨j, b⟩ := f
        cases b <;> simp
      rw [hfil]
      refine List.flatMap_congr fun f hf => ?_
      have h2 : f.2 = true := (of_decide_eq_true (List.mem_filter.mp hf).2).2
      simp [h2]
  have hmemA : ∀ i j, j ∈ ((W i).filter fun f => f.1 ∈ S ∧ f.2 = false).map Prod.fst ↔
      j ∈ S ∧ (j, false) ∈ W i := by
    intro i j
    rw [List.mem_map]
    constructor
    · rintro ⟨f, hf, rfl⟩
      have h := List.mem_filter.mp hf
      have h' := of_decide_eq_true h.2
      exact ⟨h'.1, by rw [← h'.2]; exact h.1⟩
    · rintro ⟨hj, hf⟩
      exact ⟨(j, false), List.mem_filter.mpr ⟨hf, decide_eq_true ⟨hj, rfl⟩⟩, rfl⟩
  have hmemB : ∀ i j, j ∈ ((W i).filter fun f => f.1 ∈ S ∧ f.2 = true).map Prod.fst ↔
      j ∈ S ∧ (j, true) ∈ W i := by
    intro i j
    rw [List.mem_map]
    constructor
    · rintro ⟨f, hf, rfl⟩
      have h := List.mem_filter.mp hf
      have h' := of_decide_eq_true h.2
      exact ⟨h'.1, by rw [← h'.2]; exact h.1⟩
    · rintro ⟨hj, hf⟩
      exact ⟨(j, true), List.mem_filter.mpr ⟨hf, decide_eq_true ⟨hj, rfl⟩⟩, rfl⟩
  have hndA : ∀ i, (((W i).filter fun f => f.1 ∈ S ∧ f.2 = false).map Prod.fst).Nodup := by
    intro i
    refine List.Nodup.map_on (fun f hf g hg hfg => ?_) ((hW.1 i).filter _)
    have h1 : f.2 = false := (of_decide_eq_true (List.mem_filter.mp hf).2).2
    have h2 : g.2 = false := (of_decide_eq_true (List.mem_filter.mp hg).2).2
    exact Prod.ext hfg (h1.trans h2.symm)
  have hndB : ∀ i, (((W i).filter fun f => f.1 ∈ S ∧ f.2 = true).map Prod.fst).Nodup := by
    intro i
    refine List.Nodup.map_on (fun f hf g hg hfg => ?_) ((hW.1 i).filter _)
    have h1 : f.2 = true := (of_decide_eq_true (List.mem_filter.mp hf).2).2
    have h2 : g.2 = true := (of_decide_eq_true (List.mem_filter.mp hg).2).2
    exact Prod.ext hfg (h1.trans h2.symm)
  have hperm : ∀ i, (((W i).filter fun f => f.1 ∈ S ∧ f.2 = false).map Prod.fst).Perm
      (((W i).filter fun f => f.1 ∈ S ∧ f.2 = true).map Prod.fst) := by
    intro i
    refine (List.perm_ext_iff_of_nodup (hndA i) (hndB i)).mpr fun j => ?_
    rw [hmemA, hmemB]
    refine and_congr_right fun hj => ?_
    exact ⟨fun h => stringLinkIntegral.mem_of_mem_selfChords hW (hS hj) h true,
      fun h => stringLinkIntegral.mem_of_mem_selfChords hW (hS hj) h false⟩
  have hflip : (fun i => feetPairs (((W i).filter fun f => f.1 ∈ S ∧ f.2 = false).map Prod.fst) ++
      ((W i).filter fun f => f.1 ∉ S).map fun f => (f.1, !f.2)) =
      fun i => (isolated W S i).map (flipOutside S) := by
    funext i
    rw [e₁, List.map_append]
    congr 1
    · refine ((List.map_congr_left fun f hf => ?_).trans (List.map_id _)).symm
      have hf1 : f.1 ∈ S := ((hmemA i f.1).mp (mem_feetPairs.mp hf)).1
      simp [flipOutside_apply, hf1]
    · refine List.map_congr_left fun f hf => ?_
      have hf1 : f.1 ∉ S := of_decide_eq_true (List.mem_filter.mp hf).2
      simp [flipOutside_apply, hf1]
  have hcode : IsFeetCode fun i =>
      feetPairs (((W i).filter fun f => f.1 ∈ S ∧ f.2 = false).map Prod.fst) ++
        ((W i).filter fun f => f.1 ∉ S).map fun f => (f.1, !f.2) := by
    rw [hflip]
    exact isFeetCode_map _ (stringLinkIntegral.isFeetCode_isolated hW hS)
  rw [e₂, ofFeet_feetPairs_append_of_perm κ hcode hperm, hflip]
  refine ofFeet_map κ (flipOutside S) (fun f => ?_) _
  by_cases h : f.1 ∈ S <;> simp [flipOutside_apply, h]

/-- The deframing of a chord diagram on components of any kinds does not depend on the names of
the two feet of its chords. -/
theorem deframed_flipFeet (κ : Fin n → SiteKind) {W : Fin n → List (Fin d × Bool)}
    (hW : IsFeetCode W) : deframed κ (flipFeet W) = deframed κ W := by
  unfold deframed
  rw [selfChords_flipFeet]
  exact Finset.sum_congr rfl fun S hS => by
    rw [ofFeet_isolated_flipFeet κ hW (Finset.mem_powerset.mp hS)]

variable {a c : ℕ}

/-! ### The regular levels -/

/-- The height along the `i`-th arc of a tangle, as the height along a component. -/
theorem height_castAdd (T : TangleB a c) (i : Fin a) :
    height T (Fin.castAdd c i) = T.arcHeight i := by
  funext s
  simp [height, point, TangleB.arcHeight]

/-- The height along the `j`-th closed component of a tangle, as the height along a
component. -/
theorem height_natAdd (T : TangleB a c) (j : Fin c) :
    height T (Fin.natAdd a j) = T.circleHeight j := by
  funext s
  simp [height, point, TangleB.circleHeight]

/-- The height along a component of a tangle is a smooth function of the parameter. -/
theorem contDiff_height (T : TangleB a c) (i : Fin (a + c)) : ContDiff ℝ ∞ (height T i) := by
  induction i using Fin.addCases with
  | left i => rw [height_castAdd]; exact T.contDiff_arcHeight i
  | right j => rw [height_natAdd]; exact T.contDiff_circleHeight j

/-- A critical value of the height on a component is taken at a critical point with its
parameter in `[0, 1]`, and conversely: on a closed component the parameter `1` gives the point of
parameter `0`. -/
theorem exists_mem_parameters_critical_iff (T : TangleB a c) (i : Fin (a + c)) (t : ℝ) :
    (∃ s ∈ parameters a c i, height T i s = t ∧ deriv (height T i) s = 0) ↔
      ∃ s ∈ Icc (0 : ℝ) 1, height T i s = t ∧ deriv (height T i) s = 0 := by
  induction i using Fin.addCases with
  | left i => simp only [parameters, Fin.append_left]
  | right j =>
    simp only [parameters, Fin.append_right]
    rw [height_natAdd]
    have hper := T.circleHeight_periodic j
    have hder : deriv (T.circleHeight j) 0 = deriv (T.circleHeight j) 1 := by
      have h1 : (fun s => T.circleHeight j (s + 1)) = T.circleHeight j := funext hper
      conv_lhs => rw [← h1]
      rw [deriv_comp_add_const, zero_add]
    constructor
    · rintro ⟨s, hs, h⟩
      exact ⟨s, Ico_subset_Icc_self hs, h⟩
    · rintro ⟨s, hs, ht, hd⟩
      rcases hs.2.lt_or_eq with h1 | rfl
      · exact ⟨s, ⟨hs.1, h1⟩, ht, hd⟩
      · refine ⟨0, ⟨le_rfl, zero_lt_one⟩, ?_, ?_⟩
        · rw [← ht, ← hper 0, zero_add]
        · rw [hder, hd]

/-- The critical values of the height on the components of a tangle form a closed set. -/
theorem isClosed_setOf_criticalValue (T : TangleB a c) :
    IsClosed {t : ℝ | ∃ (i : Fin (a + c)), ∃ s ∈ parameters a c i,
      height T i s = t ∧ deriv (height T i) s = 0} := by
  have h : {t : ℝ | ∃ (i : Fin (a + c)), ∃ s ∈ parameters a c i,
        height T i s = t ∧ deriv (height T i) s = 0} =
      ⋃ i : Fin (a + c), height T i '' (Icc (0 : ℝ) 1 ∩ {s | deriv (height T i) s = 0}) := by
    ext t
    simp only [mem_ofPred_eq, mem_iUnion, mem_image, mem_inter_iff]
    refine exists_congr fun i => ?_
    rw [exists_mem_parameters_critical_iff]
    constructor
    · rintro ⟨s, hs, ht, hd⟩
      exact ⟨s, ⟨hs, hd⟩, ht⟩
    · rintro ⟨s, ⟨hs, hd⟩, ht⟩
      exact ⟨s, hs, ht, hd⟩
  rw [h]
  refine isClosed_iUnion_of_finite fun i => IsCompact.isClosed ?_
  refine IsCompact.image ?_ (contDiff_height T i).continuous
  exact isCompact_Icc.inter_right
    (isClosed_eq ((contDiff_height T i).continuous_deriv (by simp)) continuous_const)

/-- The regular levels of a tangle form an open set. -/
theorem isOpen_setOf_isRegularLevel (T : TangleB a c) :
    IsOpen {t : ℝ | IsRegularLevel T t} := by
  have h : {t : ℝ | IsRegularLevel T t} = Ioo 0 T.height ∩
      {t : ℝ | ∃ (i : Fin (a + c)), ∃ s ∈ parameters a c i,
        height T i s = t ∧ deriv (height T i) s = 0}ᶜ := by
    ext t
    simp only [IsRegularLevel, mem_ofPred_eq, mem_inter_iff, mem_Ioo, mem_compl_iff, not_exists,
      not_and]
    exact ⟨fun h => ⟨⟨h.1, h.2.1⟩, fun i s hs ht => h.2.2 i s hs ht⟩,
      fun h => ⟨h.1.1, h.1.2, fun i s hs ht => h.2 i s hs ht⟩⟩
  rw [h]
  exact isOpen_Ioo.inter (isClosed_setOf_criticalValue T).isOpen_compl

/-- The decreasing sequences of regular levels of a tangle form a measurable set. -/
theorem measurableSet_levels (T : TangleB a c) (d : ℕ) :
    MeasurableSet {τ : Fin d → ℝ | StrictAnti τ ∧ ∀ j, IsRegularLevel T (τ j)} := by
  have h : {τ : Fin d → ℝ | StrictAnti τ ∧ ∀ j, IsRegularLevel T (τ j)} =
      {τ | StrictAnti τ} ∩ ⋂ j, (fun τ : Fin d → ℝ => τ j) ⁻¹' {t | IsRegularLevel T t} := by
    ext τ
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_preimage]
  rw [h]
  exact (Invariance.measurableSet_strictAnti d).inter (MeasurableSet.iInter fun j =>
    measurable_pi_apply j (isOpen_setOf_isRegularLevel T).measurableSet)

/-! ### The sign of a point -/

/-- The coefficient of a chord diagram on the components of a tangle does not change when the
sign of the points is replaced by a function that takes the opposite value at every point of the
tangle that is not critical: the chords of a regular level join non-critical points, and the two
signs of a chord are multiplied. -/
theorem coefficient_eq_of_sign (T : TangleB a c) (d : ℕ)
    (W : Fin (a + c) → List (Fin d × Bool)) (sgn : Fin (a + c) × ℝ → ℂ)
    (h : ∀ p : Fin (a + c) × ℝ, p.2 ∈ parameters a c p.1 → deriv (height T p.1) p.2 ≠ 0 →
      sgn p = -sign T p) :
    ((2 * (Real.pi : ℂ) * Complex.I)⁻¹) ^ d *
      ∫ τ in {τ : Fin d → ℝ | StrictAnti τ ∧ ∀ j, IsRegularLevel T (τ j)},
        ∑ᶠ P ∈ {P : Fin d → (Fin (a + c) × ℝ) × (Fin (a + c) × ℝ) |
            (∀ j, IsChord T (τ j) (P j)) ∧ IsFeetOf P W},
          ∏ j, (sgn (P j).1 * sgn (P j).2 * chordForm T (P j)) = coefficient T d W := by
  unfold coefficient
  congr 1
  refine setIntegral_congr_fun (measurableSet_levels T d) fun τ hτ => ?_
  refine finsum_mem_congr rfl fun P hP => Finset.prod_congr rfl fun j _ => ?_
  obtain ⟨h1, h2, e1, e2, -⟩ := hP.1 j
  rw [h (P j).1 h1 ((hτ.2 j).2.2 _ _ h1 e1), h (P j).2 h2 ((hτ.2 j).2.2 _ _ h2 e2)]
  ring

/-! ### The order of the two points of a chord -/

/-- The form of a chord of a tangle does not depend on the order of its two points. -/
theorem chordForm_swap (T : TangleB a c) (q : (Fin (a + c) × ℝ) × (Fin (a + c) × ℝ)) :
    chordForm T q.swap = chordForm T q := by
  unfold chordForm
  simp only [Prod.fst_swap, Prod.snd_swap]
  rw [← neg_sub (slope T q.1), ← neg_sub (planar T q.1.1 q.1.2), neg_div_neg_eq]

/-- The coefficient formula of a tangle with the two points of every chord listed in the other
order gives the coefficient of the chord diagram with the names of the two feet of every chord
exchanged. -/
theorem coefficient_flipFeet_eq_of_isChord_swap (T : TangleB a c) (d : ℕ)
    (W : Fin (a + c) → List (Fin d × Bool))
    (C : ℝ → (Fin (a + c) × ℝ) × (Fin (a + c) × ℝ) → Prop)
    (hC : ∀ τ q, C τ q ↔ IsChord T τ q.swap) :
    ((2 * (Real.pi : ℂ) * Complex.I)⁻¹) ^ d *
      ∫ τ in {τ : Fin d → ℝ | StrictAnti τ ∧ ∀ j, IsRegularLevel T (τ j)},
        ∑ᶠ P ∈ {P : Fin d → (Fin (a + c) × ℝ) × (Fin (a + c) × ℝ) |
            (∀ j, C (τ j) (P j)) ∧ IsFeetOf P W},
          ∏ j, (sign T (P j).1 * sign T (P j).2 * chordForm T (P j)) =
      coefficient T d (flipFeet W) := by
  unfold coefficient
  congr 1
  refine congrArg _ (funext fun τ => ?_)
  refine finsum_mem_eq_of_bijOn (fun P j => (P j).swap) ⟨fun P hP => ?_, fun P _ Q _ h => ?_,
    fun Q hQ => ⟨fun j => (Q j).swap, ?_, ?_⟩⟩ fun P _ => Finset.prod_congr rfl fun j _ => ?_
  · exact ⟨fun j => (hC _ _).mp (hP.1 j),
      (stringLinkIntegral.isFeetOf_swap_iff _ _).mp (by simpa using hP.2)⟩
  · funext j
    simpa using congrArg Prod.swap (congrFun h j)
  · exact ⟨fun j => (hC _ _).mpr (by simpa using hQ.1 j),
      (stringLinkIntegral.isFeetOf_swap_iff Q W).mpr hQ.2⟩
  · funext j
    simp
  · rw [chordForm_swap]
    simp only [Prod.fst_swap, Prod.snd_swap]
    ring

/-- A family of words that does not list every foot once is the family of the feet of no pairing
of a tangle, so it has no coefficient in the integral. -/
theorem coefficient_eq_zero_of_not_isFeetCode (T : TangleB a c) {d : ℕ}
    {W : Fin (a + c) → List (Fin d × Bool)} (hW : ¬ IsFeetCode W) : coefficient T d W = 0 := by
  unfold coefficient
  have hint : ∀ τ : Fin d → ℝ,
      (∑ᶠ P ∈ {P : Fin d → (Fin (a + c) × ℝ) × (Fin (a + c) × ℝ) |
          (∀ j, IsChord T (τ j) (P j)) ∧ IsFeetOf P W},
        ∏ j, (sign T (P j).1 * sign T (P j).2 * chordForm T (P j))) = 0 := fun τ =>
    finsum_mem_eq_zero_of_forall_eq_zero fun P hP =>
      absurd (stringLinkIntegral.isFeetCode_of_isFeetOf hP.2) hW
  simp only [hint]
  simp

/-- The term of the Kontsevich integral of a tangle without its framing, written with the names
of the two feet of every chord exchanged in the coefficients. -/
theorem finsum_coefficient_flipFeet_smul_deframed (T : TangleB a c) (d : ℕ) :
    ∑ᶠ W : Fin (a + c) → List (Fin d × Bool),
        coefficient T d (flipFeet W) • deframed (kind a c) W = unframedTerm T d := by
  unfold unframedTerm
  have h : ∀ W : Fin (a + c) → List (Fin d × Bool),
      coefficient T d (flipFeet W) • deframed (kind a c) W =
        coefficient T d (flipFeet W) • deframed (kind a c) (flipFeet W) := by
    intro W
    by_cases hW : IsFeetCode W
    · rw [deframed_flipFeet (kind a c) hW]
    · rw [coefficient_eq_zero_of_not_isFeetCode T
        fun h => hW ((stringLinkIntegral.isFeetCode_flipFeet_iff W).mp h), zero_smul, zero_smul]
  rw [finsum_congr h]
  exact finsum_comp_equiv
    (Function.Involutive.toPerm flipFeet stringLinkIntegral.flipFeet_flipFeet)
    (f := fun W => coefficient T d W • deframed (kind a c) W)

end finalFramedTangleIntegral

end Kontsevich
