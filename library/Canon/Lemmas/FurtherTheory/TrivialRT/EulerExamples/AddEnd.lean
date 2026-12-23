import Canon.Lemmas.DefectTQFT.Bord.MapLaws
import Canon.Lemmas.DefectTQFT.TrivialRT.EndPoint

/-!
# Ends of lines on a sphere

## Main definitions and results

* `FurtherTheory.EulerRT.addEnd`: a decorated surface with a further line that leaves at a vertex.
* `FurtherTheory.EulerRT.isDefectSphere_addEnd`: a decorated sphere stays one.
* `FurtherTheory.EulerRT.twoEnds`: a sphere from which two lines with the same label leave.
* `FurtherTheory.EulerRT.twoEnds_map`: a symmetry of this sphere exchanges them.
-/

universe u

open Finset DefectTQFT DefectTQFT.StratifiedComplex DefectTQFT.EndPoint

noncomputable section

namespace FurtherTheory.EulerRT

variable {D : DefectTQFT.DefectData.{u} 3} (K : StratifiedComplex D.Label 1) (v : ℕ) (l : D.Label 1)

/-- The decorated surface `K` with a line `l` that leaves at its vertex `v`. -/
def addEnd : StratifiedComplex D.Label 1 where
  label u := if u = {v} then (K.label {v}).map fun _ => ⟨1, l⟩ else K.label u
  label_empty := (if_neg (by simp [eq_comm (a := (∅ : Finset ℕ))])).trans K.label_empty
  finite_faces := K.finite_faces.subset fun u hu => by
    by_cases h : u = {v} <;> simpa [h] using hu
  isSome_of_subset s t hs hts ht := by
    have hs : (K.label s).isSome := by
      by_cases h : s = {v} <;> simpa [h] using hs
    have ht := K.isSome_of_subset hs hts ht
    by_cases h : t = {v}
    · subst h
      simpa using ht
    · simpa [h] using ht
  card_le s x hx := by
    by_cases hs : s = {v}
    · obtain ⟨-, -, rfl⟩ := Option.map_eq_some_iff.1 ((if_pos hs).symm.trans hx)
      simp [hs]
    · exact K.card_le ((if_neg hs).symm.trans hx)
  orient := topOrient _ 1 fun u => if u = {v} then 1 else K.orient u
  orient_eq_one := topOrient_eq_one _ _ _

variable {K v l}

theorem label_addEnd {u : Finset ℕ} (h : u ≠ {v}) : (addEnd K v l).label u = K.label u :=
  if_neg h

theorem label_addEnd_self (hv : v ∈ K.vertices) : (addEnd K v l).label {v} = some ⟨1, l⟩ := by
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (mem_faces.1 hv)
  exact (if_pos rfl).trans (by rw [hx]; rfl)

theorem orient_addEnd {u : Finset ℕ} (h : u ≠ {v}) : (addEnd K v l).orient u = K.orient u := by
  by_cases ht : (addEnd K v l).IsTop u
  · exact (if_pos ht).trans (if_neg h)
  · rw [StratifiedComplex.orient_eq_one _ u fun x hx hc => ht ⟨x, hx, hc⟩,
      StratifiedComplex.orient_eq_one _ u fun x hx hc => ht ⟨x, (label_addEnd h).trans hx, hc⟩]

theorem orient_addEnd_self : (addEnd K v l).orient {v} = 1 := by
  by_cases ht : (addEnd K v l).IsTop {v}
  · exact (if_pos ht).trans (if_pos rfl)
  · exact StratifiedComplex.orient_eq_one _ _ fun x hx hc => ht ⟨x, hx, hc⟩

theorem link_addEnd (w : ℕ) : (addEnd K v l).link w = K.link w := by
  have hne {u : Finset ℕ} (hu : ¬(w ∈ u ∨ u = ∅)) : insert w u ≠ {v} := fun h => by
    have h := congrArg card h
    rw [card_insert_of_notMem fun hw => hu (.inl hw), card_singleton] at h
    exact hu (.inr (card_eq_zero.1 (by omega)))
  have hl (u) : ((addEnd K v l).link w).label u = (K.link w).label u := by
    by_cases hu : w ∈ u ∨ u = ∅
    · exact (if_pos hu).trans (if_pos hu).symm
    · exact (if_neg hu).trans ((label_addEnd (hne hu)).trans (if_neg hu).symm)
  refine ext_of_isTop hl fun u hu => ?_
  have hu' : (K.link w).IsTop u := hu.imp fun x hx => ⟨(hl u).symm.trans hx.1, hx.2⟩
  rw [orient_link hu, orient_link hu', orient_addEnd]
  refine hne fun h => ?_
  obtain ⟨x, hx, -⟩ := hu'
  exact nomatch hx.symm.trans (if_pos h)

/-- A line whose circle lies in a region can leave a sphere there. -/
theorem isDefectSphere_addEnd (hK : IsDefectSphere D.adjacency (i := 0) K) (hv : v ∈ K.vertices)
    {r : D.Label 3} (hlink : Equivalent (K.link v)
      (joinSphere 2 (⟨3, r⟩ : Σ i, D.Label i) 1 (StratifiedComplex.empty D.Label 4)))
    (wall : Fin 0 → D.Label 2 × ℤˣ)
    (hadj : D.adjacency 1 l 1 = .mk (circleSphere wall fun _ => r)) :
    IsDefectSphere D.adjacency (i := 0) (addEnd K v l) := by
  have hsome (u) : ((addEnd K v l).label u).isSome = (K.label u).isSome := by
    by_cases h : u = {v}
    · rw [h, label_addEnd_self hv, mem_faces.1 hv]
      rfl
    · rw [label_addEnd h]
  refine ⟨fun w hw => ?_, ?_⟩
  · by_cases h : w = v
    · subst h
      refine ⟨⟨1, l⟩, 1, label_addEnd_self hv, le_rfl, .inr ⟨1, l, 1, circleSphere wall fun _ => r,
        rfl, hadj.symm, fun _ => orient_addEnd_self.symm, fun _ => rfl, fun _ => rfl, ?_⟩⟩
      rw [link_addEnd]
      exact hlink.elim fun e => (equivalent_end r l wall).map e.trans
    · have h' : ({w} : Finset ℕ) ≠ {v} := fun h' => h (singleton_injective h')
      obtain ⟨x, o, hx⟩ := hK.1 w ((hsome {w}).symm.trans hw)
      refine ⟨x, o, ?_⟩
      rw [link_addEnd, label_addEnd h', orient_addEnd h']
      exact hx
  · have hu : (addEnd K v l).underlying = K.underlying := by
      have hl (s) : (addEnd K v l).underlying.label s = K.underlying.label s := by
        have hs := hsome s
        change Option.map _ ((addEnd K v l).label s) = Option.map _ _
        revert hs
        cases (addEnd K v l).label s <;> cases K.label s <;> simp
      refine ext_of_isTop hl fun s hs => ?_
      have hs' : K.underlying.IsTop s := hs.imp fun x hx => ⟨(hl s).symm.trans hx.1, hx.2⟩
      refine (if_pos hs).trans (Eq.trans (orient_addEnd fun h => ?_) (if_pos hs').symm)
      obtain ⟨x, hx, hc⟩ := hs'
      obtain ⟨y, -, rfl⟩ := Option.map_eq_some_iff.1 hx
      rw [h] at hc
      simp at hc
    rw [hu]
    exact hK.2

/-- The boundary of a tetrahedron in the region `r`, which two lines `l` leave at `0` and `2`. -/
def twoEnds (r : D.Label 3) (l : D.Label 1) : StratifiedComplex D.Label 1 :=
  addEnd (endSphere r l) 2 l

theorem two_mem_vertices (r : D.Label 3) : 2 ∈ (endSphere r l).vertices := by
  refine (isSome_endLabel r l {2}).trans ?_
  rw [RTDefect.label_tetrahedron]
  exact congrArg Option.isSome (if_pos (by decide))

theorem isDefectSphere_twoEnds {r : D.Label 3} (wall : Fin 0 → D.Label 2 × ℤˣ)
    (hadj : D.adjacency 1 l 1 = .mk (circleSphere wall fun _ => r)) :
    IsDefectSphere D.adjacency (i := 0) (twoEnds r l) := by
  refine isDefectSphere_addEnd (isDefectSphere_endSphere r l wall hadj) (two_mem_vertices r) ?_
    wall hadj
  rw [link_endSphere]
  exact RTDefect.link_tetrahedron r (a := 1) (by norm_num)

/-- The labels of this sphere. -/
theorem label_twoEnds (r : D.Label 3) (u : Finset ℕ) :
    (twoEnds r l).label u = if u = {2} ∨ u = {0} then some ⟨1, l⟩ else
      if u.Nonempty ∧ u ⊂ ({0, 2, 4, 6} : Finset ℕ) then some ⟨3, r⟩ else none := by
  by_cases h₂ : u = {2}
  · rw [if_pos (.inl h₂), h₂]
    exact label_addEnd_self (two_mem_vertices r)
  · by_cases h₀ : u = {0}
    · rw [if_pos (.inr h₀), h₀]
      exact (label_addEnd (by simp)).trans (label_zero r l)
    · rw [if_neg (not_or.2 ⟨h₂, h₀⟩), ← RTDefect.label_tetrahedron]
      exact (label_addEnd h₂).trans (if_neg h₀)

/-- The signs of its triangles. -/
theorem orient_twoEnds (r : D.Label 3) {u : Finset ℕ} (hu : u.card ≠ 1) :
    (twoEnds r l).orient u = (RTDefect.tetrahedronComplex r).orient u :=
  (orient_addEnd fun h => hu (by rw [h, card_singleton])).trans (endSphere_eq r l hu).2

/-- The symmetry that exchanges the two ends. -/
theorem twoEnds_map (r : D.Label 3) : twoEnds r l = (twoEnds r l).map (· ^^^ 2) := by
  have hσ : Function.Injective (· ^^^ 2 : ℕ → ℕ) :=
    Function.Involutive.injective fun v => by simp [Nat.xor_assoc]
  have h₁ : ∀ s ∈ ({0, 2, 4, 6} : Finset ℕ).powerset, ((s.image (· ^^^ 2)).Nonempty ↔ s.Nonempty) ∧
      (s.image (· ^^^ 2) ⊂ ({0, 2, 4, 6} : Finset ℕ) ↔ s ⊂ ({0, 2, 4, 6} : Finset ℕ)) ∧
      (s.image (· ^^^ 2) = {2} ↔ s = {0}) ∧ (s.image (· ^^^ 2) = {0} ↔ s = {2}) := by decide
  have h₂ : ∀ s ∈ ({0, 2, 4, 6} : Finset ℕ).powerset, s.card = 3 →
      (-1 : ℤˣ) ^ ((range 4 \ evenPart (s.image (· ^^^ 2))).sum id) =
        (-1) ^ ((range 4 \ evenPart s).sum id) * relabelSign (· ^^^ 2) s := by decide
  have hs {s : Finset ℕ} (hs : s ∈ (twoEnds r l).faces) :
      s ∈ ({0, 2, 4, 6} : Finset ℕ).powerset := by
    have hs := mem_faces.1 hs
    rw [label_twoEnds] at hs
    split_ifs at hs with h h
    · rcases h with rfl | rfl <;> decide
    · exact mem_powerset.2 h.2.1
    · exact nomatch hs
  have hl (s) (h : s ∈ ({0, 2, 4, 6} : Finset ℕ).powerset) :
      (twoEnds r l).label (s.image (· ^^^ 2)) = (twoEnds r l).label s := by
    obtain ⟨h₀, h₁, h₂, h₃⟩ := h₁ s h
    simp only [label_twoEnds, h₀, h₁, h₂, h₃, or_comm]
  have hi (s : Finset ℕ) : (s.image (· ^^^ 2)).image (· ^^^ 2) = s := by
    simp [image_image, Function.comp_def, Nat.xor_assoc]
  refine eq_map hσ.injOn (fun s h => hl s (hs h)) (fun t h => ⟨t.image (· ^^^ 2), ?_, hi t⟩)
    fun s ⟨x, hx, hc⟩ => ?_
  · rw [mem_faces, hl t (hs h)]
    exact h
  · have hm := hs (mem_faces.2 (Option.isSome_of_eq_some hx))
    rw [label_twoEnds] at hx
    split_ifs at hx with h h
    · have h₀ : (twoEnds r l).orient {0} = 1 := (orient_addEnd (by simp)).trans (orient_zero r l)
      have h₂ : (twoEnds r l).orient {2} = 1 := orient_addEnd_self
      rcases h with rfl | rfl
      · exact h₀.trans ((congrArg (· * relabelSign (· ^^^ 2) {2}) h₂).trans (by decide)).symm
      · exact h₂.trans ((congrArg (· * relabelSign (· ^^^ 2) {0}) h₀).trans (by decide)).symm
    · obtain rfl := Option.some_inj.1 hx
      have h₃ : s.card = 3 := by simpa using hc
      have h₃' : (s.image (· ^^^ 2)).card = 3 := (card_image_of_injective _ hσ).trans h₃
      rw [orient_twoEnds r (by omega), orient_twoEnds r (by omega)]
      have h' := h₁ s hm
      exact (RTDefect.orient_joinSphere_empty r (c := 1) (by norm_num)
        ⟨h'.1.2 h.1, h'.2.1.2 h.2⟩ (by omega)).trans ((h₂ s hm h₃).trans (congrArg (· * _)
          (RTDefect.orient_joinSphere_empty r (c := 1) (by norm_num) h (by omega)).symm))

end FurtherTheory.EulerRT
