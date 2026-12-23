/-
Lemmas only: a nonzero signed count of top states gives hat homology in the greatest grading.
-/
import Canon.Lemmas.Grid.TileSurface.Bound
import Canon.Lemmas.Grid.TileSurface.Layer

/-!
# Nonvanishing from layers of tiles

A *top family* (`Grid.Diagram.IsTopFamily`) of an Alexander grading `s` is a set of forbidden
cells with a set of states, reached from the decorations and the states of grading `s` by finitely
many layers of tiles.  If its signed count of states is not zero, the tilde homology is not zero
in grading `s`, so neither is the hat homology in some grading at least `s`.

With the bound of a tiled surface this gives the greatest grading of hat homology: a tiled surface
of `R` tiles with `R - n + 1 = 2 g` and a top family of grading `g` of nonzero count make `g` the
greatest grading of nonzero hat homology, on every diagram of the knot
(`Grid.Diagram.IsTiling.isGreatest_nontrivial_hatHomology`).
-/

open scoped DirectSum Manifold

/-- A direct sum of abelian groups is nontrivial exactly if one of them is. -/
theorem DirectSum.nontrivial_iff_exists {ι : Type*} [DecidableEq ι] (β : ι → Type*)
    [∀ i, AddCommGroup (β i)] : Nontrivial (⨁ i, β i) ↔ ∃ i, Nontrivial (β i) := by
  constructor
  · intro h
    by_contra hc
    push Not at hc
    refine not_subsingleton (⨁ i, β i) ⟨fun a b => DFinsupp.ext fun i => ?_⟩
    exact (hc i).elim _ _
  · rintro ⟨i, hi⟩
    exact (DirectSum.of_injective (β := β) i).nontrivial

namespace Grid.Diagram

variable {n : ℕ} {G : Diagram n}

/-- A set of forbidden cells and a set of states reached from the decorations and the states of
Alexander grading `s` by finitely many layers of tiles. -/
inductive IsTopFamily (G : Diagram n) (s : ℤ) :
    Set (Fin n × Fin n) → Set (Equiv.Perm (Fin n)) → Prop
  /-- The decorations and the states of grading `s`. -/
  | start : IsTopFamily G s G.markCells {x | G.alexander x = fun _ => (s : ℚ)}
  /-- The corners and top states of one more layer. -/
  | layer {Q : Set (Fin n × Fin n)} {C : Set (Equiv.Perm (Fin n))} {r : ℕ} (T : Fin r → RectB n)
      (σ : Fin r → ℤˣ) (a : Fin r → ℤ) (h : IsTopFamily G s Q C) (hL : IsLayer Q T σ a) :
      IsTopFamily G s (Q ∪ cornerCells T) (topStates T σ C)

variable {s : ℤ} {Q : Set (Fin n × Fin n)} {C : Set (Equiv.Perm (Fin n))}

/-- The cells of a top family contain the decorations. -/
theorem IsTopFamily.containsMarks (h : G.IsTopFamily s Q C) : G.ContainsMarks Q := by
  induction h with
  | start => exact G.containsMarks_markCells
  | layer T σ a _ _ ih => exact ih.union _

/-- The states of a top family are closed under the rectangles avoiding its cells. -/
theorem IsTopFamily.isClosedUnder (h : G.IsTopFamily s Q C) : IsClosedUnder Q C := by
  induction h with
  | start =>
    intro r hr
    simp only [Set.mem_ofPred_eq, (G.containsMarks_markCells.grading_tgt r hr).2]
  | layer T σ a _ _ ih => exact isClosedUnder_topStates ih

open Classical in
/-- **A top family of nonzero signed count makes the tilde homology nonzero.** -/
theorem IsTopFamily.exists_nontrivial_gridHomology_univ (hG : ∀ i j, G.comp i = G.comp j)
    (h : G.IsTopFamily s Q C)
    (hcount : ∑ x ∈ Finset.univ.filter (fun x => x ∈ C), ((G.maslov x).negOnePow : ℤ) ≠ 0)
    (k : Type*) [CommRing k] [IsDomain k] {S : EmptyRectB n → ℤˣ} (hS : IsSignFunction k S) :
    ∃ d, Nontrivial (G.gridHomology k S Finset.univ d fun _ => (s : ℚ)) := by
  by_contra hc
  push Not at hc
  suffices hex : ∀ d, G.IsExactAt k S Q C d from
    hcount (sum_negOnePow_eq_zero_of_isExactAt h.containsMarks hS h.isClosedUnder hex)
  clear hcount
  induction h with
  | start =>
    exact fun d => (G.subsingleton_gridHomology_univ_iff hS d _).1 (hc d)
  | layer T σ a h' hL ih =>
    exact fun d => isExactAt_topStates hG h'.containsMarks hS hL h'.isClosedUnder (ih d)

/-- Nonzero tilde homology of a knot diagram gives nonzero hat homology, in gradings raised by
one natural number. -/
theorem exists_nontrivial_gridHomology_singleton (hG : ∀ i j, G.comp i = G.comp j)
    (k : Type*) [CommRing k] {S : EmptyRectB n → ℤˣ} (hS : IsSignFunction k S) (i : Fin n)
    {d : ℤ} (h : Nontrivial (G.gridHomology k S Finset.univ d fun _ => (s : ℚ))) :
    ∃ j : ℕ, Nontrivial (G.gridHomology k S {i} (d + j) fun _ => ((s + j : ℤ) : ℚ)) := by
  classical
  have := G.subsingleton_component_of_forall_comp_eq hG
  obtain ⟨e⟩ := G.nonempty_gridHomology_univ_equiv_pi_subsets_of_isSignFunction k hS (fun _ => i)
    (fun c => Subsingleton.elim _ _) d fun _ => (s : ℚ)
  have himg : Finset.univ.image (fun _ : G.Component => i) = {i} := by
    ext j
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun ⟨_, h⟩ => h.symm, fun h => ⟨G.comp i, h.symm⟩⟩
  rw [himg] at e
  by_contra hc
  push Not at hc
  refine not_subsingleton (G.gridHomology k S Finset.univ d fun _ => (s : ℚ))
    (@Equiv.subsingleton _ _ e.toEquiv ⟨fun a b => funext fun T => ?_⟩)
  have hsum : (fun _ => (s : ℚ)) + ∑ j ∈ T.1, Pi.single (G.comp j) (1 : ℚ) =
      fun _ => ((s + (T.1.card : ℤ) : ℤ) : ℚ) := by
    ext c
    have h1 : ∀ j, (Pi.single (G.comp j) (1 : ℚ) : G.Component → ℚ) c = 1 := fun j => by
      rw [Subsingleton.elim c (G.comp j), Pi.single_eq_same]
    simp [Pi.add_apply, Finset.sum_apply, h1]
  have : Subsingleton (G.gridHomology k S {i} (d + T.1.card)
      ((fun _ => (s : ℚ)) + ∑ j ∈ T.1, Pi.single (G.comp j) 1)) := by
    rw [hsum]
    exact hc T.1.card
  exact Subsingleton.elim _ _

/-- On a knot diagram the hat knot Floer group of the choice `i` is the grid homology with the
variable of column `i` set to zero. -/
theorem nonempty_hatHomology_addEquiv_gridHomology_singleton
    (hG : ∀ i j, G.comp i = G.comp j) (S : SignAssignment n) (i : Fin n) (d s : ℤ) :
    Nonempty (KnotFloer.hatHomology G S ⟨fun _ => i, fun c => by
        obtain ⟨j, rfl⟩ := G.comp_surjective c
        exact hG i j⟩ (d : ℚ) s ≃+
      G.gridHomology ℤ S.sign {i} d fun _ => (s : ℚ)) := by
  classical
  have := G.subsingleton_component_of_forall_comp_eq hG
  have hcard : Fintype.card G.Component = 1 :=
    le_antisymm (Fintype.card_le_one_iff_subsingleton.2 this)
      (Fintype.card_pos_iff.2 ⟨G.comp i⟩)
  set P := {p : ℤ × (G.Component → ℚ) //
    (p.1 : ℚ) + ((Fintype.card G.Component : ℚ) - 1) / 2 = d ∧ ∑ c, p.2 c = (s : ℚ)}
  set p₀ : P := ⟨(d, fun _ => (s : ℚ)), by rw [hcard]; norm_num, by simp [hcard]⟩
  have huniq : ∀ p : P, p = p₀ := by
    rintro ⟨⟨e, b⟩, he, hb⟩
    rw [hcard] at he
    norm_num at he
    refine Subtype.ext (Prod.ext he (funext fun c => ?_))
    rw [Fintype.sum_subsingleton _ c] at hb
    exact hb
  have himg : Finset.univ.image (fun _ : G.Component => i) = {i} := by
    ext j
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun ⟨_, h⟩ => h.symm, fun h => ⟨G.comp i, h.symm⟩⟩
  rw [← himg]
  let β : P → Type _ := fun p => KnotFloer.hatLinkHomology G S ⟨fun _ => i, fun c => by
    obtain ⟨j, rfl⟩ := G.comp_surjective c
    exact hG i j⟩ p.1.1 p.1.2
  change Nonempty ((⨁ p : P, β p) ≃+ β p₀)
  exact ⟨{
    toFun := fun f => f p₀
    invFun := fun a => DirectSum.of β p₀ a
    left_inv := fun f => DFinsupp.ext fun p => by rw [huniq p]; exact DirectSum.of_eq_same p₀ _
    right_inv := fun a => DirectSum.of_eq_same p₀ a
    map_add' := fun f g => DirectSum.add_apply f g p₀ }⟩

variable {ι : Type*} [Fintype ι] {T : ι → RectB n} {σ : ι → ℤˣ}

open Classical in
/-- **The greatest grading of hat homology from tiles.**  If a grid diagram `G` of grid number
`n` of a knot carries a tiled surface of `R` tiles with `R - n + 1 = 2 g` and a top family of
grading `g` of nonzero signed count, then `g` is the greatest Alexander grading in which the hat
knot Floer homology of any diagram of the knot is not zero. -/
theorem IsTiling.isGreatest_nontrivial_hatHomology
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hK : G.Presents K) (hT : G.IsTiling T σ) {g : ℤ}
    (hg : (Fintype.card ι : ℤ) - n + 1 = 2 * g) (htop : G.IsTopFamily g Q C)
    (hcount : ∑ x ∈ Finset.univ.filter (fun x => x ∈ C), ((G.maslov x).negOnePow : ℤ) ≠ 0)
    {m : ℕ} (G' : Diagram m) (hK' : G'.Presents K) (S : SignAssignment m)
    (u : {u : G'.Component → Fin m // ∀ c, G'.comp (u c) = c}) :
    IsGreatest {t : ℤ | Nontrivial (⨁ d : ℤ, KnotFloer.hatHomology G' S u (d : ℚ) t)} g := by
  obtain ⟨start, -⟩ := presents_iff_exists_presentsAt.mp hK
  have : Subsingleton G.Component := Fintype.card_le_one_iff_subsingleton.1 hK.card_eq.le
  have hG : ∀ i j, G.comp i = G.comp j := fun i j => Subsingleton.elim _ _
  have hle : ∀ {l : ℕ} (H : Diagram l) (hH : H.Presents K) (S' : SignAssignment l) u' (d : ℚ)
      (t : ℤ), Nontrivial (KnotFloer.hatHomology H S' u' d t) → t ≤ g := by
    intro l H hH S' u' d t ht
    have := hT.two_mul_le_of_nontrivial hK H hH S' u' d t ht
    omega
  refine ⟨?_, fun t ht => ?_⟩
  · obtain ⟨S₀⟩ := nonempty_signAssignment n
    obtain ⟨d, hd⟩ := htop.exists_nontrivial_gridHomology_univ hG hcount ℤ (S₀.isSignFunction ℤ)
    obtain ⟨j, hj⟩ :=
      exists_nontrivial_gridHomology_singleton hG ℤ (S₀.isSignFunction ℤ) (start 0) hd
    obtain ⟨e⟩ :=
      nonempty_hatHomology_addEquiv_gridHomology_singleton hG S₀ (start 0) (d + j) (g + j)
    have hne := e.toEquiv.nontrivial
    have hjg := hle G hK S₀ _ _ _ hne
    have hj0 : g + j = g := by omega
    rw [hj0] at hne
    obtain ⟨e'⟩ := KnotFloer.nonempty_hatHomology_addEquiv_of_presents K G' G hK' hK S S₀ u
      ⟨fun _ => start 0, fun c => Subsingleton.elim _ _⟩ ((d + j : ℤ) : ℚ) g
    exact (DirectSum.nontrivial_iff_exists _).2 ⟨d + j, e'.toEquiv.nontrivial⟩
  · obtain ⟨d, hd⟩ := (DirectSum.nontrivial_iff_exists _).1 ht
    exact hle G' hK' S u _ t hd

open Classical in
/-- The same with the grid homology in which one column's variable is set to zero. -/
theorem IsTiling.isGreatest_nontrivial_gridHomology
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hK : G.Presents K) (hT : G.IsTiling T σ) {g : ℤ}
    (hg : (Fintype.card ι : ℤ) - n + 1 = 2 * g) (htop : G.IsTopFamily g Q C)
    (hcount : ∑ x ∈ Finset.univ.filter (fun x => x ∈ C), ((G.maslov x).negOnePow : ℤ) ≠ 0)
    {m : ℕ} (G' : Diagram m) (hK' : G'.Presents K) (S : SignAssignment m) (i : Fin m) :
    IsGreatest {t : ℤ | Nontrivial (⨁ d : ℤ, G'.gridHomology ℤ S.sign {i} d fun _ => (t : ℚ))}
      g := by
  have : Subsingleton G'.Component := Fintype.card_le_one_iff_subsingleton.1 hK'.card_eq.le
  have h := hT.isGreatest_nontrivial_hatHomology hK hg htop hcount
    G' hK' S ⟨fun _ => i, fun c => Subsingleton.elim _ _⟩
  convert h using 1
  ext t
  simp only [Set.mem_ofPred_eq, DirectSum.nontrivial_iff_exists]
  refine exists_congr fun d => ?_
  obtain ⟨e⟩ := nonempty_hatHomology_addEquiv_gridHomology_singleton
    (fun a b => Subsingleton.elim (G'.comp a) (G'.comp b)) S i d t
  exact e.toEquiv.nontrivial_congr.symm

end Grid.Diagram
