import Canon.Lemmas.DefectTQFT.TrivialRT.Decorate.Existence
import Canon.Lemmas.DefectTQFT.TrivialRT.Decorate.SphereMarking
import Canon.Lemmas.FurtherNotions.OrbifoldDatum.Transport

/-!
# The numbering of the sphere around a point of a spherical category

The sphere around a point dual to a tetrahedron has one and only one numbering of its arcs by the
edges and of its points by the faces of the tetrahedron that fits the sheets of the line label.  So
has every sphere with the same class.
-/

open CategoryTheory Finset DefectTQFT DefectTQFT.StratifiedComplex

noncomputable section

universe u v₁ u₁

namespace FurtherNotions.OrbifoldDatum

open DatumSphere

variable {k : Type u} [Field k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  [Preadditive C] [Linear k C] {n : ℕ} {S : Fin n → C} {ψ : Fin n → kˣ} {φ : kˣ}

section Tetrahedron

/-- The edge of the tetrahedron whose barycentre is the least vertex of a simplex. -/
def edgeNumber (s : Finset ℕ) : Fin 6 :=
  if h : s.Nonempty then letterOf (s.min' h) else 0

/-- The face of the tetrahedron whose barycentre is the vertex of a simplex. -/
def faceNumber (s : Finset ℕ) : Fin 4 :=
  if 14 ∈ s then 0 else if 13 ∈ s then 1 else if 11 ∈ s then 2 else 3

theorem faceNumber_oppositeFace : ∀ i, faceNumber {oppositeFace i} = i := by decide

theorem oppositeFace_mem : ∀ i, oppositeFace i ∈ faces₃ := by unfold faces₃; decide

/-- The barycentre of the edge with a letter. -/
def edgeOf : Fin 6 → ℕ := ![3, 5, 6, 12, 10, 9]

theorem edgeOf_table : ∀ i j, edgeOf (letters i j) ≠ oppositeFace i ∧
    edgeSlot (oppositeFace i) (edgeOf (letters i j)) = j ∧
    ∀ u ∈ ({{edgeOf (letters i j)}, {oppositeFace i, edgeOf (letters i j)}} : Finset (Finset ℕ)),
      ∃ h : IsFaceChain u, (faceVertices (u.min' h.1)).card = 2 := by
  decide +kernel

theorem exists_letters_table : ∀ e ∈ edges₆, ∃ i j, edgeOf (letters i j) = e ∧
    letters i j = letterOf e := by
  unfold edges₆; decide +kernel

/-- No other numbering of the faces fits the letters. -/
theorem eq_id_table : ∀ g : Fin 4 → Fin 4, (∀ i j i' j', letters i j = letters i' j' →
    letters (g i) j = letters (g i') j') → ∀ i, g i = i := by
  decide +kernel

variable {K : StratifiedComplex (trivialRTLabel k) 1}
  (hK : ∀ s, K.label s = tetrahedronLabel (L := trivialRTLabel k) (ULift.up φ)
    (sphericalSurface ψ φ) (sphericalLine S ψ φ) s)

include hK

theorem hasLabels_tetrahedron : HasLabels S ψ φ K := by
  intro s x hs
  rw [hK] at hs
  unfold tetrahedronLabel at hs
  split_ifs at hs <;> obtain rfl := Option.some.inj hs
  exacts [.inl rfl, .inr (.inl rfl), .inr (.inr rfl)]

theorem exists_edge_of_label {s : Finset ℕ} {σ : SurfaceLabel k} (hs : K.label s = some ⟨2, σ⟩) :
    σ = sphericalSurface ψ φ ∧ ∃ e ∈ edges₆, e ∈ s ∧ edgeNumber s = letterOf e ∧
      (∀ e' ∈ edges₆, e' ∈ s → e' = e) ∧ ∀ f ∈ faces₃, f ∈ s → s = {f, e} ∧ IsEdgeOf f e := by
  rw [hK] at hs
  unfold tetrahedronLabel at hs
  split_ifs at hs with h h1 h2
  · exact absurd (congrArg (fun z => (z.1 : Fin 4)) (Option.some.inj hs)) (by simp)
  · refine ⟨(eq_of_heq (Sigma.mk.inj_iff.1 (Option.some.inj hs)).2).symm, ?_⟩
    have hc := h.card_add_card_le
    have hp := h.1.card_pos
    obtain ⟨e, he, hes, huniq, hf⟩ := surface_table s (by
      have hr : s ⊆ range 15 := fun m hm => mem_range.2 (by have := h.2 m hm; omega)
      obtain h3 | h3 : s.card = 1 ∨ s.card = 2 := by omega
      · exact mem_union_left _ (mem_powersetCard.2 ⟨hr, h3⟩)
      · exact mem_union_right _ (mem_powersetCard.2 ⟨hr, h3⟩)) h h2
    refine ⟨e, he, hes, ?_, huniq, hf⟩
    rw [edgeNumber, dif_pos h.1]
    refine congrArg _ (huniq _ ?_ (s.min'_mem h.1))
    have key : ∀ m < 15, (faceVertices m).card = 2 → m ∈ edges₆ := by
      unfold edges₆; decide +kernel
    exact key _ (by have := h.2 _ (s.min'_mem h.1); omega) h2
  · exact absurd (congrArg (fun z => (z.1 : Fin 4)) (Option.some.inj hs)) (by simp)

theorem exists_face_of_label {s : Finset ℕ} {l : LineMultimodule k} (hs : K.label s = some ⟨1, l⟩) :
    l = sphericalLine S ψ φ ∧ ∃ i, s = {oppositeFace i} := by
  rw [hK] at hs
  unfold tetrahedronLabel at hs
  split_ifs at hs with h h1 h2
  · exact absurd (congrArg (fun z => (z.1 : Fin 4)) (Option.some.inj hs)) (by simp)
  · exact absurd (congrArg (fun z => (z.1 : Fin 4)) (Option.some.inj hs)) (by simp)
  · refine ⟨(eq_of_heq (Sigma.mk.inj_iff.1 (Option.some.inj hs)).2).symm, ?_⟩
    have hc := h.card_add_card_le
    have hp := h.1.card_pos
    have hm := h.2 _ (s.min'_mem h.1)
    have h0 : ∀ g < 15, 1 ≤ g → 1 ≤ (faceVertices g).card := by decide +kernel
    have := h0 _ (by omega) hm.1
    obtain ⟨f, rfl⟩ := card_eq_one.1 (show s.card = 1 by omega)
    rw [min'_singleton] at *
    have key : ∀ m < 15, 1 ≤ m → (faceVertices m).card ≠ 1 → (faceVertices m).card ≠ 2 →
        ∃ i, m = oppositeFace i := by decide +kernel
    obtain ⟨i, hi⟩ := key f (by omega) hm.1 h1 h2
    exact ⟨i, congrArg _ hi⟩

theorem label_edge {u : Finset ℕ} (h : ∃ h : IsFaceChain u, (faceVertices (u.min' h.1)).card = 2) :
    K.label u = some ⟨2, sphericalSurface ψ φ⟩ := by
  obtain ⟨h, h2⟩ := h
  rw [hK]
  unfold tetrahedronLabel
  rw [dif_pos h, if_neg (by omega), if_pos h2]

theorem label_face (i : Fin 4) : K.label {oppositeFace i} = some ⟨1, sphericalLine S ψ φ⟩ := by
  have key : ∀ i, ∃ h : IsFaceChain {oppositeFace i},
      (faceVertices (({oppositeFace i} : Finset ℕ).min' h.1)).card = 3 := by decide +kernel
  obtain ⟨h, h2⟩ := key i
  rw [hK]
  unfold tetrahedronLabel
  rw [dif_pos h, if_neg (by omega), if_neg (by omega)]

variable {μ : ObjectMarking K} (hμ : ∀ p t, ∀ f ∈ p.cell, ∀ e ∈ t.1.cell, e ≠ f →
  ((μ p).number t : ℕ) = edgeSlot f e)

include hμ

/-- The numbers of the edges and faces fit the sheets. -/
theorem isSystem_number : IsSystem S ψ φ letters K μ edgeNumber faceNumber where
  surface s t hst hs ht := by
    obtain ⟨-, e, he, hes, hn, -⟩ := exists_edge_of_label hK hs
    obtain ⟨-, e', -, -, hn', huniq, -⟩ := exists_edge_of_label hK ht
    rw [hn, hn', huniq e he (hst hes)]
  line s t hst hs ht := by
    obtain ⟨-, i, rfl⟩ := exists_face_of_label hK hs
    obtain ⟨-, j, rfl⟩ := exists_face_of_label hK ht
    rw [singleton_subset_singleton.1 hst]
  apply_eq p t := by
    obtain ⟨-, i, hp⟩ := exists_face_of_label hK p.label_eq
    obtain ⟨-, e, he, hes, hn, -, hf⟩ := exists_edge_of_label hK t.1.label_eq
    have hi : oppositeFace i ∈ p.cell := hp ▸ mem_singleton_self _
    obtain ⟨ht, hE⟩ := hf _ (oppositeFace_mem i) (t.2 hi)
    have key : ∀ e ∈ edges₆, e < 15 ∧ ∀ i, e ≠ oppositeFace i := by unfold edges₆; decide
    have hlt := (sheets_table _ (oppositeFace_mem i) e (mem_range.2 (key e he).1) hE).1
    have hG : faceNumber p.cell = i := (congrArg faceNumber hp).trans (faceNumber_oppositeFace i)
    rw [hn, hG]
    refine (letters_table i e (mem_range.2 (key e he).1) hE _ ?_).symm
    rw [hμ p t _ hi e hes ((key e he).2 i)]
    exact Nat.mod_eq_of_lt hlt

/-- There are no other numbers that fit. -/
theorem hasUniqueSystem_number : HasUniqueSystem S ψ φ letters K μ := by
  suffices ∀ F G, IsSystem S ψ φ letters K μ F G →
      (∀ s, K.label s = some ⟨2, sphericalSurface ψ φ⟩ → F s = edgeNumber s) ∧
        ∀ s, K.label s = some ⟨1, sphericalLine S ψ φ⟩ → G s = faceNumber s from
    fun F G F' G' h h' => ⟨fun s hs => ((this F G h).1 s hs).trans ((this F' G' h').1 s hs).symm,
      fun s hs => ((this F G h).2 s hs).trans ((this F' G' h').2 s hs).symm⟩
  intro F G h
  have key (i : Fin 4) (j : Fin 3) :
      F {edgeOf (letters i j)} = letters (G {oppositeFace i}) j := by
    obtain ⟨hne, hj, hu⟩ := edgeOf_table i j
    have h1 := label_edge hK (hu _ (mem_insert_of_mem (mem_singleton_self _)))
    have h2 := label_edge hK (hu _ (mem_insert_self _ _))
    let p : LineCell K := .mk _ _ (label_face hK i) rfl
    let t : SurfaceCell K := .mk _ _ h1 (by rw [card_pair hne.symm])
    have hpt : p.cell ⊆ t.cell := singleton_subset_iff.2 (mem_insert_self _ _)
    refine (h.surface (singleton_subset_iff.2 (by simp)) h2 h1).trans
      ((h.apply_eq p ⟨t, hpt⟩).trans (congrArg (letters _) (Fin.ext ?_)))
    have := hμ p ⟨t, hpt⟩ _ (mem_singleton_self _) _ (by simp [t]) hne
    rw [hj] at this
    exact (Nat.mod_eq_of_lt (this.trans_lt j.2)).trans this
  have hG := eq_id_table (fun i => G {oppositeFace i}) fun i j i' j' hij => by
    rw [← key, ← key, hij]
  refine ⟨fun s hs => ?_, fun s hs => ?_⟩
  · obtain ⟨-, e, he, hes, hn, -⟩ := exists_edge_of_label hK hs
    obtain ⟨i, j, rfl, hij⟩ := exists_letters_table e he
    rw [hn, ← hij, ← h.surface (singleton_subset_iff.2 hes)
      (label_edge hK ((edgeOf_table i j).2.2 _ (mem_insert_self _ _))) hs, key, hG]
  · obtain ⟨-, i, rfl⟩ := exists_face_of_label hK hs
    rw [hG, faceNumber_oppositeFace]

end Tetrahedron

/-- All markings of a line with the label of a spherical category have the same numbers. -/
theorem number_eq {M : DefectObj (_root_.trivialRTData k)} {p : LineCell M.complex}
    (hp : p.label = sphericalLine S ψ φ) (m m' : Marking p) : m.number = m'.number := by
  obtain ⟨a, ha⟩ := card_eq_one.1 (show p.cell.card = 1 by simpa using p.card_eq)
  obtain ⟨r, hr, h⟩ := Marking.exists_eq_rotate
    (fun t ht => p.exists_isNextSheet ha (M.equivalent_lineChart p ha) t ht) m' m
  exact Equiv.ext fun t => (h t).trans (rotation_eq hp hr _)

section Object

variable [RightRigidCategory C] [PivotalCategoryB C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [IsAdditiveSpherical k C] {hS : ∀ i, IsSimpleObject k (S i)} {ε δ : ℤˣ} {x : PointLabel k}
  (hx : IsSphericalPointLabel S hS ψ φ ε x) {M : DefectObj (_root_.trivialRTData k)}
  (hM : M.complex = x.linkModel δ)

include hx hM

theorem label_linkModel (s : Finset ℕ) : M.complex.label s =
    tetrahedronLabel (L := trivialRTLabel k) (ULift.up φ) (sphericalSurface ψ φ)
      (sphericalLine S ψ φ) s := by
  rw [hM, PointLabel.label_linkModel, hx.1]
  change Option.map _ (tetrahedronLabel _ _ _ s) = _
  unfold tetrahedronLabel
  split_ifs <;> rfl

/-- The numbers of the sheets are those of the line label. -/
theorem number_eq_edgeSlot (μ : ObjectMarking M.complex) (p t) : ∀ f ∈ p.cell, ∀ e ∈ t.1.cell,
    e ≠ f → ((μ p).number t : ℕ) = edgeSlot f e := by
  intro f hf e he hne
  have hl := (exists_face_of_label (label_linkModel hx hM) p.label_eq).1
  obtain ⟨K, hK⟩ := M
  obtain rfl : K = x.linkModel δ := hM
  let p₀ : LineCell x.sphere := .mk p.cell p.label
    (x.label_eq_of_linkModel δ (i := 1) (y := p.label) p.label_eq) p.card_eq
  let t₀ : SurfaceCell x.sphere := .mk t.1.cell t.1.label
    (x.label_eq_of_linkModel δ (i := 2) (y := t.1.label) t.1.label_eq) t.1.card_eq
  obtain ⟨q, hq, -, m, hm⟩ := x.exists_marking_linkModel δ p₀ (x.marking p₀)
  obtain rfl : q = p := LineCell.ext_cell hq
  rw [number_eq (M := ⟨_, hK⟩) hl (μ q) m, hm t ⟨t₀, t.2⟩ rfl]
  exact hx.2.1 p₀ ⟨t₀, t.2⟩ f hf e he hne

end Object

end FurtherNotions.OrbifoldDatum
