/-
What the class of a decorated sphere tells about its members.
-/
import Canon.Lemmas.DefectTQFT.Bord.IsoComp
import Canon.Lemmas.DefectTQFT.TrivialRT.Decorate.EdgePath
import Canon.Lemmas.DefectTQFT.TrivialRT.Decorate.GermTransport
import Canon.Lemmas.DefectTQFT.TrivialRT.Decorate.Models
import Canon.Lemmas.FurtherTheory.RTDefect.HigherData
import Canon.Lemmas.FurtherTheory.RTDefect.SuspendedCircle

/-!
# Members of the class of a decorated sphere

A complex that is isomorphic to a decorated sphere has the same labels, and it is modelled on the
adjacency maps at the points of its lines.

## Main results

* `DefectTQFT.StratifiedComplex.Equivalent.exists_label`
* `DefectTQFT.StratifiedComplex.Equivalent.isModelledAt`
* `FurtherTheory.RTDefect.exists_regions_of_wall`: next to a wall there are both its regions.
* `FurtherTheory.RTDefect.exists_wall_of_edge`: the edges in walls at a point of a line
-/

open CategoryTheory MonoidalCategory TensorCat Finset

noncomputable section

universe v u

namespace DefectTQFT.StratifiedComplex

variable {n c : ℕ} {L : Fin (n + 1) → Type u} {A B : StratifiedComplex L c}

/-- Isomorphic complexes have the same labels. -/
theorem Equivalent.exists_label (h : Equivalent A B) {z : Σ i, L i}
    (hz : ∃ s, A.label s = some z) : ∃ s, B.label s = some z := by
  obtain ⟨Φ⟩ := h
  obtain ⟨s, hs⟩ := hz
  obtain ⟨x, rfl⟩ := exists_support_eq (P := A) (s := s) (mem_faces.2 (by rw [hs]; rfl))
  exact ⟨_, (Φ.labelAt_eq x).trans hs⟩

/-- A complex isomorphic to one that is modelled on adjacency maps is so at its strata of dimension
zero. -/
theorem Equivalent.isModelledAt {adj : ∀ i : Fin n, L i.castSucc → ℤˣ → Class L (i + 1)}
    (h : Equivalent A B) (hB : ∀ v ∈ B.vertices, IsModelledAt adj B v) {v : ℕ} {z : Σ i, L i}
    (hv : A.label {v} = some z) (hz : (z.1 : ℕ) = c) : IsModelledAt adj A v := by
  obtain ⟨Φ⟩ := h
  obtain ⟨x, hx⟩ := exists_support_eq (P := A) (s := {v}) (mem_faces.2 (by rw [hv]; rfl))
  obtain ⟨a, w, hxa, hxw, hla, hlw, ho⟩ := Φ.exists_top_vertex x
    ((congrArg A.label hx).trans hv) hz
  have hxv := eq_single_of_support_subset_singleton x hx.le
  obtain rfl : a = v := by
    by_contra hne
    simpa [hne] using congrFun (hxa.symm.trans hxv) a
  obtain ⟨E, -⟩ := Φ.exists_link_iso_germ hxa hxw
  obtain ⟨z', o, hz', hc, hm⟩ := hB w (mem_faces.2 (by rw [hlw]; rfl))
  obtain rfl := Option.some.inj (hz'.symm.trans hlw)
  have hE : Equivalent (A.link a) (B.link w) := ⟨E⟩
  refine ⟨z', o, hv, hc, ?_⟩
  rw [ho]
  exact hm.imp (fun h => ⟨h.1, h.2.1, equivalence_equivalent.trans hE h.2.2⟩)
    fun ⟨i, y, ε, S, h1, h2, h3, h4, h5, h6⟩ =>
      ⟨i, y, ε, S, h1, h2, h3, h4, h5, equivalence_equivalent.trans hE h6⟩

end DefectTQFT.StratifiedComplex

namespace FurtherTheory.RTDefect

open DefectTQFT DefectTQFT.RTDefect DefectTQFT.StratifiedComplex

/-- A join has the labels of the sphere. -/
theorem exists_label_joinSphere {n c : ℕ} {L : Fin (n + 1) → Type u} {x : Σ i, L i}
    (hc : c ≤ (x.1 : ℕ) + 1) {o : ℤˣ} {S : StratifiedComplex L (x.1 + 1)} {z : Σ i, L i}
    (hz : ∃ s, S.label s = some z) : ∃ s, (joinSphere c x o S).label s = some z := by
  obtain ⟨s, hs⟩ := hz
  have hne : s ≠ ∅ := fun h => by simp [h, S.label_empty] at hs
  refine ⟨s.image (2 * · + 1), label_joinSphere_of (image_eq_empty.not.2 hne) ?_ hc ?_⟩
  · rw [evenPart_image_odd]
    exact empty_ssubset.2 ⟨0, by simp⟩
  · rw [oddPart_image_odd]
    exact Or.inr ⟨hne, hs⟩

variable {k : Type v} [Field k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}
  (P : ∀ i j, FoldedProduct k (θ i) (θ j))
  (E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a))

/-- Next to a wall on a decorated sphere there are both its regions. -/
theorem exists_regions_of_wall {S : StratifiedComplex (rtLabels P E PEmpty.{v + 2}) 1}
    (hS : ∀ v ∈ S.vertices, IsModelledAt (rtAdjacency P E fun x : PEmpty.{v + 2} => x.elim) S v)
    {w : WallLabel P} (hw : ∃ s, S.label s = some ⟨2, w⟩) {r : ι}
    (hr : r = w.source ∨ r = w.target) : ∃ s, S.label s = some ⟨3, r⟩ := by
  obtain ⟨s, hs⟩ := hw
  obtain ⟨v, hv⟩ := nonempty_of_mem_faces (mem_faces.2 (by rw [hs]; rfl) : s ∈ S.faces)
  have hlink {z} (hz : ∃ u, (S.link v).label u = some z) : ∃ u, S.label u = some z := by
    obtain ⟨u, hu⟩ := hz
    simp only [link] at hu
    split_ifs at hu
    exact ⟨_, hu⟩
  obtain ⟨z, o, hz, hc, hm⟩ := hS v (mem_vertices_of_mem (mem_faces.2 (by rw [hs]; rfl)) hv)
  -- the wall is that of `v` or occurs in the link of `v`
  have hw : z = ⟨2, w⟩ ∨ ∃ u, (S.link v).label u = some ⟨2, w⟩ := by
    rcases eq_or_ne s {v} with rfl | h
    · exact Or.inl (Option.some.inj (hz.symm.trans hs))
    · refine Or.inr ⟨s.erase v, (if_neg ?_).trans ((congrArg S.label (insert_erase hv)).trans hs)⟩
      rw [not_or, ← ne_eq, ← nonempty_iff_ne_empty]
      exact ⟨notMem_erase v s, nonempty_iff_ne_empty.2 fun h' => h
        ((insert_erase hv).symm.trans (congrArg (insert v) h'))⟩
  have hT {T : StratifiedComplex (rtLabels P E PEmpty.{v + 2}) 3} {y : WallLabel P}
      (h : ∃ u, T.label u = some ⟨2, y⟩) : False := by
    obtain ⟨u, hu⟩ := h
    have h₁ : u.card + 3 ≤ 3 := T.card_le hu
    have h₂ := card_pos.2 (nonempty_of_mem_faces (mem_faces.2 (by rw [hu]; rfl) : u ∈ T.faces))
    omega
  rcases hm with ⟨hl, -, e⟩ | ⟨i, y, ε, T, rfl, hT', -, hε, -, e⟩
  · exfalso
    obtain ⟨u, hu⟩ := e.exists_label (hw.resolve_left fun h => by simp [h] at hl)
    rcases (label_joinSphere_eq hu).2.2.2 with ⟨-, h⟩ | ⟨-, h⟩
    · simp [h] at hl
    · simp [StratifiedComplex.empty] at h
  · refine hlink ((equivalence_equivalent.symm e).exists_label
      (exists_label_joinSphere (Nat.succ_le_succ hc) ?_))
    match i, y with
    | 0, y => exact y.elim
    | 1, y =>
      obtain rfl := hε one_pos
      have e' : Equivalent T (circleSphere (L := rtLabels P E PEmpty.{v + 2})
          (fun a => ((y.wall a).1, y.sign a)) fun j => y.region (Fin.ofNat _ (j + 1))).reverse :=
        class_mk_eq_mk_iff.1 hT'
      have key (j : ℕ) (hj : j < y.size) :
          ∃ s, T.label s = some ⟨3, y.region (Fin.ofNat _ (j + 1))⟩ := by
        refine (equivalence_equivalent.symm e').exists_label ⟨{3 * j + 1},
          (circleLabel_singleton _ _ (by rw [circleSize]; omega)).trans (congrArg some
            ((circleVertexLabel_region _ _ (by omega)).trans ?_))⟩
        rw [show (3 * j + 1) / 3 = j by omega]
      obtain ⟨u, hu⟩ := e.exists_label (hw.resolve_left fun h => absurd
        (congrArg (fun z : Σ i, rtLabels P E PEmpty.{v + 2} i => (z.1 : ℕ)) h) (by norm_num))
      rcases (label_joinSphere_eq hu).2.2.2 with ⟨-, h⟩ | ⟨-, h⟩
      · exact absurd (congrArg (fun z : Σ i, rtLabels P E PEmpty.{v + 2} i => (z.1 : ℕ)) h)
          (by norm_num)
      obtain ⟨s', hs'⟩ := e'.exists_label ⟨_, h⟩
      obtain ⟨a, -, rfl⟩ := exists_of_circleLabel _ _ hs'
      obtain ⟨h₁, h₂⟩ := regions_wall P E y a
      have k₁ := key ((a + y.size - 1) % y.size) (Nat.mod_lt _ a.pos)
      have k₂ := key a a.isLt
      rw [h₁] at k₁
      rw [h₂] at k₂
      rcases Int.units_eq_one_or (y.sign a) with h | h <;> rw [h] at k₁ k₂ <;>
        rcases hr with rfl | rfl
      exacts [k₁, k₂, k₂, k₁]
    | 2, y =>
      obtain rfl := hε two_pos
      have e' : Equivalent T
          (twoPointSphere (L := rtLabels P E PEmpty.{v + 2}) y.source y.target) :=
        class_mk_eq_mk_iff.1 hT'
      obtain rfl : y = w := by
        rcases hw with h | h
        · exact eq_of_heq (Sigma.mk.inj_iff.1 h).2
        · obtain ⟨u, hu⟩ := e.exists_label h
          rcases (label_joinSphere_eq hu).2.2.2 with ⟨-, h⟩ | ⟨-, h⟩
          · exact eq_of_heq (Sigma.mk.inj_iff.1 h).2
          · exact (hT ⟨_, h⟩).elim
      refine (equivalence_equivalent.symm e').exists_label ?_
      rcases hr with rfl | rfl
      · exact ⟨{0}, if_pos rfl⟩
      · exact ⟨{1}, (if_neg (by decide)).trans (if_pos rfl)⟩

/-- An isomorphism keeps the signs at points of walls on circles. -/
theorem exists_wallPoint {L : Fin 4 → Type u} {A B : StratifiedComplex L 2} (h : Equivalent A B)
    {u : ℕ} {w : L 2} (hu : A.label {u} = some ⟨2, w⟩) :
    ∃ v, B.label {v} = some ⟨2, w⟩ ∧ B.orient {v} = A.orient {u} := by
  obtain ⟨Φ⟩ := h
  obtain ⟨x, hx⟩ := exists_support_eq (P := A) (s := {u}) (mem_faces.2 (by rw [hu]; rfl))
  obtain ⟨a, v, hxa, -, -, hlv, ho⟩ := Φ.exists_top_vertex x
    ((congrArg A.label hx).trans hu) rfl
  have hxu := eq_single_of_support_subset_singleton x hx.le
  obtain rfl : a = u := by
    by_contra hne
    simpa [hne] using congrFun (hxa.symm.trans hxu) a
  exact ⟨v, hlv, ho.symm⟩

/-- An edge in a wall at a point of a line is in one of the walls of the line.  At a positive point
it is directed to the point if the sign of the wall is positive. -/
theorem exists_wall_of_edge {S : StratifiedComplex (rtLabels P E PEmpty.{v + 2}) 1}
    {x : LineLabel P E} {v u : ℕ} {w : WallLabel P} (hv : S.label {v} = some ⟨1, x⟩)
    (hS : IsModelledAt (rtAdjacency P E fun x : PEmpty.{v + 2} => x.elim) S v) (hne : v ≠ u)
    (hw : S.label {v, u} = some ⟨2, w⟩) :
    ∃ i, (x.wall i).1 = w ∧ S.orient {v, u} * shuffleSign {u} {v} = S.orient {v} * x.sign i := by
  obtain ⟨z, o, hz, -, ⟨hl, -⟩ | ⟨j, y, ε, K, rfl, hK, ho, hε, -, e⟩⟩ := hS
  · exact absurd (congrArg (fun y : Σ i, rtLabels P E PEmpty.{v + 2} i => (y.1 : ℕ))
      (Option.some.inj (hz.symm.trans hv))) (by rw [hl]; norm_num)
  obtain ⟨rfl, hy⟩ : j = 1 ∧ HEq y x := by
    obtain ⟨h, h'⟩ := Sigma.mk.inj_iff.1 (Option.some.inj (hz.symm.trans hv))
    exact ⟨Fin.castSucc_injective _ h, h'⟩
  obtain rfl := eq_of_heq hy
  obtain rfl := hε one_pos
  have hu : (S.link v).label {u} = some ⟨2, w⟩ :=
    (if_neg (by simpa using hne)).trans hw
  obtain ⟨b, hb, hbo⟩ := exists_wallPoint e hu
  let Q : StratifiedComplex (rtLabels P E PEmpty.{v + 2}) 2 :=
    circleSphere (fun a => ((y.wall a).1, y.sign a)) fun j => y.region (Fin.ofNat _ (j + 1))
  obtain ⟨c, ho', he', hc⟩ : ∃ c, oddPart {b} = {c} ∧ evenPart {b} = ∅ ∧
      K.label {c} = some ⟨2, w⟩ := by
    rcases (label_joinSphere_eq hb).2.2.2 with ⟨-, h⟩ | ⟨h, h'⟩
    · exact absurd (congrArg (fun y : Σ i, rtLabels P E PEmpty.{v + 2} i => (y.1 : ℕ)) h)
        (by norm_num)
    · have h₁ := card_parts {b}
      have h₂ := card_pos.2 (nonempty_iff_ne_empty.2 h)
      rw [card_singleton] at h₁
      obtain ⟨c, hc⟩ := card_eq_one.1 (by omega : (oddPart {b}).card = 1)
      exact ⟨c, hc, card_eq_zero.1 (by omega), hc ▸ h'⟩
  obtain ⟨a, ha, hao⟩ := exists_wallPoint (class_mk_eq_mk_iff.1 hK : Equivalent K Q.reverse) hc
  have ht : Q.IsTop {a} := ⟨_, ha, rfl⟩
  obtain ⟨i, hi, rfl⟩ := exists_of_circleLabel _ _ ha
  obtain rfl := singleton_injective hi
  have hs : Q.orient {3 * (i : ℕ)} = y.sign i := by
    have hi : 3 * (i : ℕ) < circleSize y.size ∧ 3 * (i : ℕ) / 3 < y.size := by
      have := i.isLt
      rw [circleSize]
      omega
    refine (isTop_circleSphere_wall _ _ hi.1 ⟨hi.2, by omega⟩).trans ?_
    exact congrArg y.sign (Fin.ext (Nat.mul_div_cancel_left _ three_pos))
  have hl : (S.link v).orient {u} = S.orient {v, u} * shuffleSign {u} {v} := if_pos ⟨_, hu, rfl⟩
  refine ⟨i, rfl, ?_⟩
  rw [orient_reverse ht, hs] at hao
  rw [orient_joinSphere ⟨_, hb, rfl⟩, ho', he', if_neg (singleton_ne_empty c), hl, ← hao] at hbo
  rw [← hbo, ← ho rfl]
  simp [shuffleSign]

end FurtherTheory.RTDefect

end
