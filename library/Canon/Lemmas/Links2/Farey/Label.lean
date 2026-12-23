/-
The edges of the Farey triangulation of a quotient, as labels of the pairs of cusps.
-/
import Canon.Lemmas.FareySet.FareyTriangulation
import Canon.Lemmas.FareySet.FareyUnique

/-!
# The labelling of the pairs of cusps by the edges of the Farey triangulation

The ideal triangulations in `FareySet.IdealTriangulation` are recorded on the universal cover: a
pair of cusps is labelled by the edge of the surface on which the geodesic between them lies. For
the Farey triangulation of the quotient of the upper half plane by a subgroup of the modular group,
the label is the orbit of the pair.

## Main definition

* `Published2.Farey.label Γ`: the labelling that belongs to the quotient by `Γ`.

## Main results

* `Published2.Farey.isLabelling_label`: for every subgroup the labelling has the properties of a
  lifted triangulation.
* `Published2.Farey.exists_label_eq`: for a subgroup of finite index without elements of finite
  order it is that of an ideal triangulation.
* `Published2.Farey.exists_equiv_label`: it is determined by the labelled pairs, up to the names of
  the edges.
-/

namespace Published2.Farey

open FareySet FareySet.Modular
open scoped MatrixGroups

variable (Γ : Subgroup SL(2, ℤ))

/-- The labelling of the pairs of cusps that belongs to the Farey triangulation of the quotient of
the upper half plane by `Γ`. Two cusps that span an edge of the Farey tessellation are labelled by
the orbit of the edge under `Γ`, and the other pairs have no label. -/
noncomputable def label : Sym2 Cusp → Option (Edge Γ) :=
  Sym2.lift ⟨orbitLabel Γ, fun x y => by
    by_cases h : |det (vec x) (vec y)| = 1
    · have h' : |det (vec y) (vec x)| = 1 := by rwa [det_swap, abs_neg]
      rw [orbitLabel_of_abs_det Γ h, orbitLabel_of_abs_det Γ h', Option.some_inj, Quotient.eq]
      exact ⟨1, by rw [one_smul, one_smul]; exact Sym2.eq_swap⟩
    · have h' : ¬ |det (vec y) (vec x)| = 1 := by rwa [det_swap, abs_neg]
      rw [orbitLabel, orbitLabel, dif_neg h, dif_neg h']⟩

/-- The labelled pairs are the edges of the Farey tessellation. -/
theorem isSome_label (x y : Cusp) : (label Γ s(x, y)).isSome ↔ |det (vec x) (vec y)| = 1 :=
  orbitLabel_isSome Γ x y

/-- Two edges of the tessellation have the same label exactly when an element of the subgroup
carries the first to the second. -/
theorem label_eq_iff {x y x' y' : Cusp} (h : |det (vec x') (vec y')| = 1) :
    label Γ s(x, y) = label Γ s(x', y') ↔ ∃ g ∈ Γ, s(g • x, g • y) = s(x', y') := by
  change orbitLabel Γ x y = orbitLabel Γ x' y' ↔ _
  rw [orbitLabel_of_abs_det Γ h, orbitLabel_eq_some_iff]
  simp [Subgroup.smul_def]

/-- The elements of the subgroup do not change the label of a pair of cusps. -/
theorem label_smul (g : Γ) (s : Sym2 Cusp) : label Γ (s.map (g • ·)) = label Γ s := by
  induction s using Sym2.ind with
  | _ x y =>
    rw [Sym2.map_mk]
    by_cases h : |det (vec x) (vec y)| = 1
    · rw [label_eq_iff Γ h]
      exact ⟨g⁻¹, inv_mem g.2, by simp [Subgroup.smul_def]⟩
    · have h' : ¬ |det (vec (g • x)) (vec (g • y))| = 1 := by
        rwa [Subgroup.smul_def, Subgroup.smul_def, abs_det_vec_smul]
      rw [← isSome_label Γ, Option.not_isSome_iff_eq_none] at h h'
      rw [h, h']

/-- For every subgroup, the labelled pairs triangulate the cusps: they do not cross, every other
pair of cusps crosses at least one and finitely many of them, and two with the same label are
translates of each other. -/
theorem isLabelling_label : IdealTriangulation.IsLabelling Γ (label Γ) where
  label_smul := label_smul Γ
  exists_smul_eq s t i hs ht := by
    induction s using Sym2.ind with
    | _ x y =>
      induction t using Sym2.ind with
      | _ x' y' =>
        have h : |det (vec x') (vec y')| = 1 := by rw [← isSome_label Γ, ht]; rfl
        obtain ⟨g, hg, h⟩ := (label_eq_iff Γ h).1 (hs.trans ht.symm)
        exact ⟨⟨g, hg⟩, h⟩
  label_eq_none_of_isDiag s hs := by
    induction s using Sym2.ind with
    | _ x y =>
      obtain rfl : x = y := hs
      rw [← Option.not_isSome_iff_eq_none, isSome_label, det_self]
      simp
  not_crosses s t hs ht := by
    rintro ⟨a, b, c, d, rfl, rfl, h⟩
    rw [isSome_label] at hs ht
    exact not_linked_of_abs_det_eq_one hs ht h.1 h.2
  finite_crosses s := by
    induction s using Sym2.ind with
    | _ a b =>
      refine ((finite_linked_abs_det_eq_one a b).image fun p => s(p.1, p.2)).subset ?_
      rintro t ⟨ht, hc⟩
      induction t using Sym2.ind with
      | _ c d =>
        rcases crosses_iff.1 hc with h | h
        · exact ⟨(c, d), ⟨(isSome_label Γ c d).1 ht, h⟩, rfl⟩
        · rw [Sym2.eq_swap] at ht
          exact ⟨(d, c), ⟨(isSome_label Γ d c).1 ht, h⟩, Sym2.eq_swap⟩
  exists_crosses s hs hn := by
    induction s using Sym2.ind with
    | _ a b =>
      rw [← Option.not_isSome_iff_eq_none, isSome_label] at hn
      obtain ⟨c, d, h, h'⟩ := exists_linked_abs_det_eq_one (by simpa using hs) hn
      exact ⟨s(c, d), (isSome_label Γ c d).2 h, a, b, c, d, rfl, rfl, h'⟩
  exists_three := exists_three_cusps

/-- For a subgroup of finite index without elements of finite order, the labelling is that of an
ideal triangulation of the quotient surface. -/
theorem exists_label_eq [Γ.FiniteIndex] (h : ∀ (g : Γ) (n : ℕ), n ≠ 0 → g ^ n = 1 → g = 1) :
    ∃ T : ModelTriangulation Γ Cusp (Edge Γ), T.label = label Γ :=
  have := (isFareyAction_iff Γ).2 h
  ⟨fareyTriangulation Γ, rfl⟩

variable {Γ}

/-- An ideal triangulation whose lifted edges are the edges of the Farey tessellation has the
labelling of the Farey triangulation, up to the names of its edges. -/
theorem exists_equiv_label {S E ι : Type*} [TopologicalSpace S] [TopologicalSpace E]
    [SimplyConnectedSpace E] [MulAction Γ E] {p : E → S} {cusp : Cusp → Filter E}
    (T : IdealTriangulation Γ p cusp ι)
    (h : ∀ x y, T.IsEdge s(x, y) ↔ |det (vec x) (vec y)| = 1) :
    ∃ e : ι ≃ Edge Γ, ∀ s, label Γ s = (T.label s).map e := by
  have hs (s : Sym2 Cusp) : (T.label s).isSome ↔ (label Γ s).isSome := by
    induction s using Sym2.ind with
    | _ x y => rw [isSome_label]; exact h x y
  choose f hf using T.exists_label_eq
  have hf' (i : ι) : (label Γ (f i)).isSome := by rw [← hs, hf]; rfl
  have key (s : Sym2 Cusp) (i : ι) (hi : T.label s = some i) :
      label Γ s = some ((label Γ (f i)).get (hf' i)) := by
    obtain ⟨g, hg⟩ := T.exists_smul_eq s (f i) i hi (hf i)
    rw [Option.some_get, ← hg, label_smul]
  refine ⟨Equiv.ofBijective (fun i => (label Γ (f i)).get (hf' i)) ⟨fun i j hij => ?_,
    fun e => ?_⟩, fun s => ?_⟩
  · obtain ⟨g, hg⟩ := (isLabelling_label Γ).exists_smul_eq (f i) (f j) _
      (Option.some_get (hf' i)).symm ((Option.some_get (hf' j)).symm.trans (congrArg some hij.symm))
    rw [← Option.some_inj, ← hf i, ← hf j, ← hg, T.label_smul]
  · obtain ⟨s, hs'⟩ : ∃ s : Sym2 Cusp, label Γ s = some e := by
      induction e using Quotient.ind with
      | _ p => exact ⟨s(p.1.1, p.1.2), orbitLabel_of_abs_det Γ p.2⟩
    obtain ⟨i, hi⟩ := Option.isSome_iff_exists.1 ((hs s).2 (by rw [hs']; rfl))
    exact ⟨i, Option.some_inj.1 ((key s i hi).symm.trans hs')⟩
  · cases hi : T.label s with
    | none => rw [Option.map_none, ← Option.not_isSome_iff_eq_none, ← hs, hi]; simp
    | some i => exact key s i hi

end Published2.Farey
