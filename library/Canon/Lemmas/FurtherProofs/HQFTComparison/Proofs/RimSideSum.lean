/-
The sum by names around the side of a pattern.
-/
import Canon.Lemmas.FurtherProofs.HQFTComparison.Proofs.RimValue
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Labels.PatternChain
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Comparison.SystemExchange

/-!
# The sum by names around a side

The facets of a side of a pattern on five named vertices are the only tetrahedra at the face that
the side shares.  The sum by names is a sum over the values off the inner edges and triangles of
the side, with the sum of the side as a factor.

## Main definitions

* `FieldTheoryResults.HQFTComparison.IsSide`: the facets on five names make a side.

## Main results

* `FieldTheoryResults.HQFTComparison.nameSum_eq_sum_sideSum`: the sum around a side.
-/

open Function Set StateSum
open FieldTheoryResults.RimSystem (IsRimFunctional edgePoint trianglePoint)

noncomputable section

namespace FieldTheoryResults.HQFTComparison

/-- The edge of two of five named vertices. -/
def namePair (v : Fin 5 ↪ ℕ) (x : Fin 5 × Fin 5) : ℕ × ℕ :=
  (v x.1, v x.2)

/-- The triangle that misses two of five named vertices. -/
def nameTriple (v : Fin 5 ↪ ℕ) (x : Fin 5 × Fin 5) : ℕ × ℕ × ℕ :=
  (v (triangleVertex x 0), v (triangleVertex x 1), v (triangleVertex x 2))

theorem injective_namePair (v : Fin 5 ↪ ℕ) : Injective (namePair v) := fun _ _ h =>
  Prod.ext (v.injective (congrArg Prod.fst h)) (v.injective (congrArg Prod.snd h))

/-- The triangle that misses two vertices has the others as vertices. -/
theorem image_triangleVertex {x : Fin 5 × Fin 5} (h : x.1 < x.2) :
    Finset.univ.image (triangleVertex x) = ({x.1, x.2} : Finset (Fin 5))ᶜ := by
  obtain ⟨p, q⟩ := x
  simp only at h
  ext i
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_compl, Finset.mem_insert,
    Finset.mem_singleton]
  revert h i
  revert p q
  decide

/-- Increasing triples of five are the triangles that miss two vertices. -/
theorem exists_triangleVertex_eq {a b e : Fin 5} (hab : a < b) (hbe : b < e) :
    ∃ x : Fin 5 × Fin 5, x.1 < x.2 ∧ triangleVertex x 0 = a ∧ triangleVertex x 1 = b ∧
      triangleVertex x 2 = e := by
  revert hab hbe
  revert a b e
  decide

/-- The triangle that misses two vertices lists the others in order. -/
theorem triangleVertex_lt {x : Fin 5 × Fin 5} (h : x.1 < x.2) :
    triangleVertex x 0 < triangleVertex x 1 ∧ triangleVertex x 1 < triangleVertex x 2 := by
  obtain ⟨p, q⟩ := x
  simp only at h
  revert h
  revert p q
  decide

/-- Increasing quadruples of five miss one vertex. -/
theorem exists_succAbove_eq_quad {a b e f : Fin 5} (hab : a < b) (hbe : b < e) (hef : e < f) :
    ∃ p : Fin 5, p.succAbove 0 = a ∧ p.succAbove 1 = b ∧ p.succAbove 2 = e ∧ p.succAbove 3 = f := by
  have key : ∀ a b e f : Fin 5, a < b ∧ b < e ∧ e < f →
      ∃ p : Fin 5, [p.succAbove 0, p.succAbove 1, p.succAbove 2, p.succAbove 3] = [a, b, e, f] := by
    decide
  simpa using key a b e f ⟨hab, hbe, hef⟩

/-- A face of a facet misses the vertex of the facet and one of its own. -/
theorem triangleVertex_min_max (p : Fin 5) (i : Fin 4) (m : Fin 3) :
    triangleVertex (min p (p.succAbove i), max p (p.succAbove i)) m =
      p.succAbove (i.succAbove m) := by
  revert p i m
  decide

theorem injOn_nameTriple (v : Fin 5 ↪ ℕ) : InjOn (nameTriple v) {x | x.1 < x.2} := by
  intro x hx y hy e
  have e₀ := v.injective (congrArg Prod.fst e)
  have e₁ := v.injective (congrArg (fun z => z.2.1) e)
  have e₂ := v.injective (congrArg (fun z => z.2.2) e)
  have h : ({x.1, x.2} : Finset (Fin 5)) = {y.1, y.2} := by
    rw [← compl_inj_iff, ← image_triangleVertex hx, ← image_triangleVertex hy]
    exact Finset.image_congr fun i _ => by fin_cases i <;> assumption
  obtain ⟨a, b⟩ := x
  obtain ⟨a', b'⟩ := y
  simp only [Set.mem_ofPred_eq] at hx hy
  revert hx hy h
  clear * -
  revert a b a' b'
  decide

open scoped Classical

/-- Disjoint sets in turn, for any decision of equality. -/
theorem assignSum_union' {κ J' M : Type*} [DecidableEq κ] [AddCommMonoid M] {f : κ → Finset J'}
    {A B : Finset κ} (hAB : Disjoint A B) (b : κ → J') (F : (κ → J') → M) :
    assignSum f (A ∪ B) b F = assignSum f A b fun χ => assignSum f B χ F := by
  convert assignSum_union hAB b F

/-- Points named by indices, for any decision of equality. -/
theorem assignSum_image' {κ J' M ι : Type*} [DecidableEq κ] [AddCommMonoid M] [Fintype ι]
    [DecidableEq ι] {f : κ → Finset J'} {S : Finset ι} {e : ι → κ} (he : Set.InjOn e S)
    (f' : ι → Finset J') (hf : ∀ i ∈ S, f (e i) = f' i) (ℓ : ι → J') {b : κ → J'}
    {F : (κ → J') → M} {H : (ι → J') → M}
    (hFH : ∀ χ, (∀ x ∈ S.image e, χ x ∈ f x) → (∀ x ∉ S.image e, χ x = b x) →
      F χ = H fun i => if i ∈ S then χ (e i) else ℓ i) :
    assignSum f (S.image e) b F =
      ∑ l ∈ Fintype.piFinset (fun i => if i ∈ S then f' i else {ℓ i}), H l :=
  assignSum_image he (by convert rfl) f' hf ℓ hFH

variable {G : Type*} {k : Type*} [Field k] {J I₀ : Type*} (gp gn : TetWeights k J I₀)
  (col : G → Finset J) (st : J → J → J → Finset I₀) (d : J → k) (c : k)

omit [Field k] in
/-- A facet sees the states of the increasing pairs only. -/
theorem facetWeight_congr {σ : Bool} {p : Fin 5} (ℓ : Fin 5 × Fin 5 → J)
    {s s' : Fin 5 × Fin 5 → I₀} (h : ∀ x : Fin 5 × Fin 5, x.1 < x.2 → s x = s' x) :
    facetWeight gp gn σ p ℓ s = facetWeight gp gn σ p ℓ s' := by
  have : ∀ i : Fin 4, s (min p (p.succAbove i), max p (p.succAbove i)) =
      s' (min p (p.succAbove i), max p (p.succAbove i)) := fun i =>
    h _ (min_lt_max.2 (Fin.succAbove_ne p i).symm)
  simp only [facetWeight, this]

/-- **A sum with the facets of a side as factors.** -/
theorem assignSum_eq_sideSum (v : Fin 5 ↪ ℕ) (P : Finset (Fin 5)) (σ : Bool)
    (g : Fin 5 → Fin 5 → G) {D : ℕ → ℕ → G}
    (hg : ∀ x ∈ sideEdges P, D (v x.1) (v x.2) = g x.1 x.2) {Eo : Finset (ℕ × ℕ)}
    (hEo : Disjoint Eo ((sideEdges P).image (namePair v))) {Fo : Finset (ℕ × ℕ × ℕ)}
    (hFo : Disjoint Fo ((sideTriangles P).image (nameTriple v)))
    (hFE : ∀ z ∈ Fo, ∀ x ∈ ({(z.2.1, z.2.2), (z.1, z.2.2), (z.1, z.2.1)} : Finset (ℕ × ℕ)),
      x ∉ (sideEdges P).image (namePair v))
    (R : (ℕ × ℕ → J) → (ℕ × ℕ × ℕ → I₀) → k)
    (hR : ∀ χ χ' s s', (∀ x ∉ (sideEdges P).image (namePair v), χ x = χ' x) →
      (∀ x ∉ (sideTriangles P).image (nameTriple v), s x = s' x) → R χ s = R χ' s')
    (bE : ℕ × ℕ → J) (bF : ℕ × ℕ × ℕ → I₀) :
    (if P.card = 4 then c⁻¹ else 1) *
        assignSum (fun x => col (D x.1 x.2)) (Eo ∪ (sideEdges P).image (namePair v)) bE (fun χ =>
          (∏ x ∈ Eo ∪ (sideEdges P).image (namePair v), d (χ x)) *
            assignSum (nameStates st χ) (Fo ∪ (sideTriangles P).image (nameTriple v)) bF fun s =>
              R χ s * ∏ p ∈ P, facetWeight gp gn σ p (χ ∘ namePair v) (s ∘ nameTriple v)) =
      assignSum (fun x => col (D x.1 x.2)) Eo bE fun χ => (∏ x ∈ Eo, d (χ x)) *
        assignSum (nameStates st χ) Fo bF fun s =>
          R χ s * sideSum gp gn col st d c σ g P (χ ∘ namePair v) (s ∘ nameTriple v) := by
  rw [assignSum_union' hEo, mul_assignSum]
  refine assignSum_congr fun χ _ _ => ?_
  have key : ∀ χ' : ℕ × ℕ → J,
      (∀ x ∈ (sideEdges P).image (namePair v), χ' x ∈ col (D x.1 x.2)) →
      (∀ x ∉ (sideEdges P).image (namePair v), χ' x = χ x) →
      (if P.card = 4 then c⁻¹ else 1) *
          ((∏ x ∈ Eo ∪ (sideEdges P).image (namePair v), d (χ' x)) *
            assignSum (nameStates st χ') (Fo ∪ (sideTriangles P).image (nameTriple v)) bF fun s =>
              R χ' s * ∏ p ∈ P, facetWeight gp gn σ p (χ' ∘ namePair v) (s ∘ nameTriple v)) =
        (∏ x ∈ Eo, d (χ x)) * assignSum (nameStates st χ) Fo bF fun s =>
          R χ s * ((if P.card = 4 then c⁻¹ else 1) *
            ((∏ x ∈ (sideEdges P).image (namePair v), d (χ' x)) *
              assignSum (nameStates st χ') ((sideTriangles P).image (nameTriple v)) s fun s' =>
                ∏ p ∈ P, facetWeight gp gn σ p (χ' ∘ namePair v) (s' ∘ nameTriple v))) := by
    intro χ' _ hχ'
    have hd : ∏ x ∈ Eo, d (χ' x) = ∏ x ∈ Eo, d (χ x) := Finset.prod_congr rfl fun x hx => by
      rw [hχ' x (Finset.disjoint_left.1 hEo hx)]
    rw [Finset.prod_union hEo, hd, assignSum_union' hFo,
      assignSum_congr_col (col' := nameStates st χ) fun z hz => by
        simp only [nameStates]
        rw [hχ' _ (hFE z hz _ (by simp)), hχ' _ (hFE z hz _ (by simp)),
          hχ' _ (hFE z hz _ (by simp))]]
    simp only [mul_assignSum]
    exact assignSum_congr fun s _ _ => assignSum_congr fun s' _ hs' => by
      rw [hR χ' χ s' s hχ' hs']
      ring
  rw [mul_assignSum, assignSum_congr key, ← mul_assignSum, assignSum_comm]
  refine congrArg _ (assignSum_congr fun s _ _ => ?_)
  rw [← mul_assignSum]
  refine congrArg _ ?_
  rw [sideSum, ← mul_assignSum]
  refine congrArg _ ?_
  refine assignSum_image' (injective_namePair v).injOn (fun x => col (g x.1 x.2))
    (fun x hx => congrArg col (hg x hx)) (χ ∘ namePair v) fun χ' _ hχ' => ?_
  generalize hl : (fun x => if x ∈ sideEdges P then χ' (namePair v x)
    else (χ ∘ namePair v) x) = l
  have hl' : χ' ∘ namePair v = l := by
    rw [← hl]
    funext x
    by_cases hx : x ∈ sideEdges P
    · rw [if_pos hx, comp_apply]
    · rw [if_neg hx, comp_apply, comp_apply]
      refine hχ' _ fun hm => hx ?_
      obtain ⟨y, hy, e⟩ := Finset.mem_image.1 hm
      exact injective_namePair v e ▸ hy
  rw [Finset.prod_image (injective_namePair v).injOn, ← hl']
  refine congrArg₂ (· * ·) rfl (assignSum_image' (fun x hx y hy e => injOn_nameTriple v
    (Finset.mem_filter.1 hx).2.1 (Finset.mem_filter.1 hy).2.1 e) _ (fun x _ => rfl)
    (s ∘ nameTriple v) fun s' _ hs' => ?_)
  refine Finset.prod_congr rfl fun p _ => facetWeight_congr gp gn _ fun x hx => ?_
  split_ifs with hin
  · rfl
  refine hs' _ fun hm => hin ?_
  obtain ⟨y, hy, e⟩ := Finset.mem_image.1 hm
  exact injOn_nameTriple v (Finset.mem_filter.1 hy).2.1 hx e ▸ hy

variable {W : Type} [TopologicalSpace W]

/-- **The facets on five names make a side**: they span faces exactly off the face of the other
side and hold every face at their common face. -/
structure IsSide (p : NamedTriangulation W ℕ) (v : Fin 5 ↪ ℕ) (P : Finset (Fin 5)) : Prop where
  /-- The names are in order. -/
  sorted : ∀ i j a b, p.name i = v a → p.name j = v b → a < b → i < j
  /-- The faces on the five names. -/
  mem_iff : ∀ t ⊆ Finset.univ.map v, t ∈ p.faces ↔ ¬P.map v ⊆ t
  /-- The faces at the common face lie on the five names. -/
  subset_of_mem : ∀ t ∈ p.faces, Pᶜ.map v ⊆ t → t ⊆ Finset.univ.map v
  /-- The side has a facet. -/
  nonempty : P.Nonempty
  /-- So has the other one. -/
  compl_nonempty : Pᶜ.Nonempty

variable {p : NamedTriangulation W ℕ} {v : Fin 5 ↪ ℕ} {P : Finset (Fin 5)}

/-- The vertices of the faces have names. -/
private theorem exists_name_eq {x : ℕ} (hx : {x} ∈ p.faces) : ∃ i, p.name i = x := by
  exact DefectTQFT.NamedTriangulation.singleton_mem_faces_iff.1
    (show ({x} : Finset ℕ) ∈ ({ p with } : DefectTQFT.NamedTriangulation W ℕ).faces from hx)

/-- The names are in the order of the vertices. -/
private theorem before_name_iff (i j : Fin p.T.numVertices) :
    p.Before (p.name i) (p.name j) ↔ i < j := by
  simp [NamedTriangulation.Before]

/-- Parts of faces on the five names are faces. -/
private theorem IsSide.mem_of_subset (h : IsSide p v P) {s t : Finset ℕ}
    (ht : t ⊆ Finset.univ.map v) (hm : t ∈ p.faces) (hst : s ⊆ t) : s ∈ p.faces :=
  (h.mem_iff s (hst.trans ht)).2 fun hP => (h.mem_iff t ht).1 hm (hP.trans hst)

theorem IsSide.before_iff (h : IsSide p v P) {a b : Fin 5} (ha : {v a} ∈ p.faces)
    (hb : {v b} ∈ p.faces) : p.Before (v a) (v b) ↔ a < b := by
  obtain ⟨i, hi⟩ := exists_name_eq ha
  obtain ⟨j, hj⟩ := exists_name_eq hb
  rw [← hi, ← hj, before_name_iff]
  refine ⟨fun hij => ?_, h.sorted i j a b hi hj⟩
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · exact hlt
  · exact absurd (p.name.injective (hi.trans hj.symm)) hij.ne
  · exact absurd (h.sorted j i b a hj hi hgt) hij.not_gt

theorem IsSide.image_mem_faces_iff (h : IsSide p v P) (s : Finset (Fin 5)) :
    s.map v ∈ p.faces ↔ ¬P ⊆ s := by
  rw [h.mem_iff _ (Finset.map_subset_map.2 (Finset.subset_univ s)), Finset.map_subset_map]

theorem IsSide.singleton_mem_faces (h : IsSide p v P) {s : Finset (Fin 5)} (hs : ¬P ⊆ s)
    {a : Fin 5} (ha : a ∈ s) : {v a} ∈ p.faces :=
  h.mem_of_subset (Finset.map_subset_map.2 (Finset.subset_univ s)) ((h.image_mem_faces_iff s).2 hs)
    (Finset.singleton_subset_iff.2 (Finset.mem_map_of_mem v ha))

/-- The names of the inner edges of a side. -/
theorem IsSide.filter_edgeKeys (h : IsSide p v P) :
    (edgeKeys p).filter (fun x => Pᶜ.map v ⊆ {x.1, x.2}) = (sideEdges P).image (namePair v) := by
  ext ⟨x, y⟩
  simp only [Finset.mem_filter, Finset.mem_image, mem_edgeKeys, sideEdges, Finset.mem_univ,
    true_and]
  constructor
  · rintro ⟨⟨hb, hm⟩, hs⟩
    have hsub := h.subset_of_mem _ hm hs
    obtain ⟨a, -, rfl⟩ := Finset.mem_map.1 (hsub (Finset.mem_insert_self x _))
    obtain ⟨b, -, rfl⟩ := Finset.mem_map.1
      (hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self y)))
    have hf : ∀ z ∈ ({v a, v b} : Finset ℕ), {z} ∈ p.faces := fun z hz =>
      h.mem_of_subset hsub hm (Finset.singleton_subset_iff.2 hz)
    refine ⟨(a, b), ⟨(h.before_iff (hf _ (by simp)) (hf _ (by simp))).1 hb, ?_⟩, rfl⟩
    rwa [← Finset.map_subset_map (f := v), Finset.map_insert, Finset.map_singleton]
  · rintro ⟨⟨a, b⟩, ⟨hab, hs⟩, e⟩
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 e
    have hP : ¬P ⊆ ({a, b} : Finset (Fin 5)) := fun hP => by
      have := Finset.card_le_card (Finset.union_subset hP hs)
      rw [Finset.union_compl, Finset.card_univ, Fintype.card_fin] at this
      exact absurd (this.trans Finset.card_le_two) (by norm_num)
    have hm := (h.image_mem_faces_iff {a, b}).2 hP
    rw [Finset.map_insert, Finset.map_singleton] at hm
    refine ⟨⟨(h.before_iff (h.singleton_mem_faces hP (by simp))
      (h.singleton_mem_faces hP (by simp))).2 hab, hm⟩, ?_⟩
    have := Finset.map_subset_map (f := v).2 hs
    rwa [Finset.map_insert, Finset.map_singleton] at this

/-- The names of the inner triangles of a side. -/
theorem IsSide.filter_triangleKeys (h : IsSide p v P) :
    (triangleKeys p).filter (fun x => Pᶜ.map v ⊆ {x.1, x.2.1, x.2.2}) =
      (sideTriangles P).image (nameTriple v) := by
  have hmap : ∀ x : Fin 5 × Fin 5, x.1 < x.2 → ({x.1, x.2} : Finset (Fin 5))ᶜ.map v =
      {(nameTriple v x).1, (nameTriple v x).2.1, (nameTriple v x).2.2} := fun x hx => by
    rw [← image_triangleVertex hx]
    ext z
    simp [nameTriple, Fin.exists_fin_succ, eq_comm]
  have hcomp : ∀ x : Fin 5 × Fin 5, Pᶜ ⊆ ({x.1, x.2} : Finset (Fin 5))ᶜ ↔ x.1 ∈ P ∧ x.2 ∈ P :=
    fun x => by
      rw [Finset.compl_subset_compl, Finset.insert_subset_iff, Finset.singleton_subset_iff]
  ext ⟨x, y, z⟩
  simp only [Finset.mem_filter, Finset.mem_image, mem_triangleKeys, sideTriangles, Finset.mem_univ,
    true_and]
  constructor
  · rintro ⟨⟨hxy, hyz, hm⟩, hs⟩
    have hsub := h.subset_of_mem _ hm hs
    obtain ⟨a, -, rfl⟩ := Finset.mem_map.1 (hsub (show x ∈ _ by simp))
    obtain ⟨b, -, rfl⟩ := Finset.mem_map.1 (hsub (show y ∈ _ by simp))
    obtain ⟨e, -, rfl⟩ := Finset.mem_map.1 (hsub (show z ∈ _ by simp))
    have hf : ∀ w ∈ ({v a, v b, v e} : Finset ℕ), {w} ∈ p.faces := fun w hw =>
      h.mem_of_subset hsub hm (Finset.singleton_subset_iff.2 hw)
    obtain ⟨w, hw, h₀, h₁, h₂⟩ := exists_triangleVertex_eq
      ((h.before_iff (hf _ (by simp)) (hf _ (by simp))).1 hxy)
      ((h.before_iff (hf _ (by simp)) (hf _ (by simp))).1 hyz)
    refine ⟨w, ⟨hw, (hcomp w).1 ?_⟩, by simp [nameTriple, h₀, h₁, h₂]⟩
    rw [← Finset.map_subset_map (f := v), hmap w hw]
    simpa [nameTriple, h₀, h₁, h₂] using hs
  · rintro ⟨w, ⟨hw, hw'⟩, e⟩
    obtain ⟨h₀, h₁⟩ := triangleVertex_lt hw
    have hs : Pᶜ.map v ⊆ ({x, y, z} : Finset ℕ) := by
      have := Finset.map_subset_map (f := v).2 ((hcomp w).2 hw')
      rw [hmap w hw, e] at this
      exact this
    have hP : ¬P ⊆ ({w.1, w.2} : Finset (Fin 5))ᶜ := fun hP =>
      Finset.mem_compl.1 (hP hw'.1) (Finset.mem_insert_self _ _)
    have hin : ∀ i, triangleVertex w i ∈ ({w.1, w.2} : Finset (Fin 5))ᶜ := fun i =>
      image_triangleVertex hw ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)
    have hm := (h.image_mem_faces_iff _).2 hP
    rw [hmap w hw, e] at hm
    simp only [nameTriple, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, rfl⟩ := e
    exact ⟨⟨(h.before_iff (h.singleton_mem_faces hP (hin 0))
      (h.singleton_mem_faces hP (hin 1))).2 h₀, (h.before_iff (h.singleton_mem_faces hP (hin 1))
      (h.singleton_mem_faces hP (hin 2))).2 h₁, hm⟩, hs⟩

/-- The names of the facets of a side. -/
theorem IsSide.filter_tetKeys (h : IsSide p v P) :
    (tetKeys p).filter (fun g => Pᶜ.map v ⊆ Finset.univ.image g) =
      P.image fun a : Fin 5 => ⇑v ∘ a.succAbove := by
  have hmap : ∀ a : Fin 5, Finset.univ.image (⇑v ∘ a.succAbove) = ({a} : Finset (Fin 5))ᶜ.map v :=
    fun a => by
      rw [← Fin.image_succAbove_univ, Finset.map_eq_image, Finset.image_image]
  have hcomp : ∀ a : Fin 5, Pᶜ ⊆ ({a} : Finset (Fin 5))ᶜ ↔ a ∈ P := fun a => by
    rw [Finset.compl_subset_compl, Finset.singleton_subset_iff]
  ext g
  simp only [Finset.mem_filter, Finset.mem_image, mem_tetKeys]
  constructor
  · rintro ⟨⟨hord, hm⟩, hs⟩
    have hsub := h.subset_of_mem _ hm hs
    have hex : ∀ i, ∃ a, v a = g i := fun i => by
      obtain ⟨a, -, ha⟩ := Finset.mem_map.1 (hsub (Finset.mem_image_of_mem g (Finset.mem_univ i)))
      exact ⟨a, ha⟩
    choose r hr using hex
    have hlt : ∀ i j, i < j → r i < r j := fun i j hij => by
      refine (h.before_iff ?_ ?_).1 (by rw [hr, hr]; exact hord i j hij) <;>
        refine h.mem_of_subset hsub hm (Finset.singleton_subset_iff.2 ?_) <;>
        rw [hr] <;> exact Finset.mem_image_of_mem g (Finset.mem_univ _)
    obtain ⟨a, h₀, h₁, h₂, h₃⟩ := exists_succAbove_eq_quad (hlt 0 1 (by decide))
      (hlt 1 2 (by decide)) (hlt 2 3 (by decide))
    have hg : ⇑v ∘ a.succAbove = g := funext fun i => by
      fin_cases i <;> simp [h₀, h₁, h₂, h₃, hr]
    refine ⟨a, (hcomp a).1 ?_, hg⟩
    rwa [← Finset.map_subset_map (f := v), ← hmap, hg]
  · rintro ⟨a, ha, rfl⟩
    have hP : ¬P ⊆ ({a} : Finset (Fin 5))ᶜ := fun hP =>
      Finset.mem_compl.1 (hP ha) (Finset.mem_singleton_self _)
    refine ⟨⟨fun i j hij => (h.before_iff (h.singleton_mem_faces hP ?_)
      (h.singleton_mem_faces hP ?_)).2 (Fin.strictMono_succAbove a hij), ?_⟩, ?_⟩
    · simp [Fin.succAbove_ne]
    · simp [Fin.succAbove_ne]
    · rw [hmap]
      exact (h.image_mem_faces_iff _).2 hP
    · rw [hmap, Finset.map_subset_map]
      exact (hcomp a).2 ha

/-- The vertices are those off the common face and the vertex inside, if there is one. -/
theorem IsSide.numVertices_eq (h : IsSide p v P) :
    p.T.numVertices = ((Finset.univ.map p.name).filter fun x => ¬Pᶜ.map v ⊆ {x}).card +
      if P.card = 4 then 1 else 0 := by
  refine ((Fintype.card_fin _).symm.trans ((Finset.card_map p.name).symm.trans
    (Finset.card_filter_add_card_filter_not (fun x => Pᶜ.map v ⊆ {x})).symm)).trans ?_
  rw [add_comm]
  congr 1
  have hc : P.card + Pᶜ.card = 5 := by
    rw [Finset.card_add_card_compl, Fintype.card_fin]
  have h0 := h.compl_nonempty.card_pos
  split_ifs with h4
  · obtain ⟨a, ha⟩ := Finset.card_eq_one.1 (show Pᶜ.card = 1 by omega)
    refine Finset.card_eq_one.2 ⟨v a, ?_⟩
    ext x
    simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_univ, true_and, ha,
      Finset.map_singleton, Finset.singleton_subset_iff, Finset.mem_singleton]
    refine ⟨fun hx => hx.2.symm, ?_⟩
    rintro rfl
    refine ⟨exists_name_eq
      (h.singleton_mem_faces (s := Pᶜ) (fun hP => ?_) (ha ▸ Finset.mem_singleton_self a)), rfl⟩
    obtain ⟨b, hb⟩ := h.nonempty
    exact Finset.mem_compl.1 (hP hb) hb
  · refine Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun x _ hs => h4 ?_)
    have := Finset.card_le_card hs
    rw [Finset.card_map, Finset.card_singleton] at this
    omega

omit [TopologicalSpace W] [Field k] in
/-- The facets weigh as in the sum of a side when their signs alternate. -/
theorem nameWeight_succAbove {ω : (Fin 4 → ℕ) → ℤ} {σ : Bool} {a : Fin 5}
    (hω : (ω (⇑v ∘ a.succAbove) == -1) = xor σ (decide (Even (a : ℕ)))) (χ : ℕ × ℕ → J)
    (s : ℕ × ℕ × ℕ → I₀) :
    nameWeight gp gn ω χ s (⇑v ∘ a.succAbove) =
      facetWeight gp gn σ a (χ ∘ namePair v) (s ∘ nameTriple v) := by
  have hs : ∀ i : Fin 4, nameTriple v (min a (a.succAbove i), max a (a.succAbove i)) =
      (v (a.succAbove (i.succAbove 0)), v (a.succAbove (i.succAbove 1)),
        v (a.succAbove (i.succAbove 2))) := fun i => by
    simp only [nameTriple, triangleVertex_min_max]
  simp only [nameWeight, facetWeight, ← hω, beq_iff_eq, comp_apply, hs]
  rfl

variable [Nonempty J] [Nonempty I₀] {B : Set W} {Φ : (W → J) → (W → I₀) → k}

/-- What the functional and the tetrahedra outside a side see. -/
def outerTerm (p : NamedTriangulation W ℕ) (A : Finset ℕ) (Φ : (W → J) → (W → I₀) → k)
    (ω : (Fin 4 → ℕ) → ℤ) (χ : ℕ × ℕ → J) (s : ℕ × ℕ × ℕ → I₀) : k :=
  Φ (labelPoints p χ) (statePoints p s) *
    ∏ g ∈ (tetKeys p).filter (fun g => ¬A ⊆ Finset.univ.image g), nameWeight gp gn ω χ s g

/-- **The sum by names around a side.** -/
theorem nameSum_eq_sum_sideSum (hΦ : IsRimFunctional B Φ) (h : IsSide p v P)
    (hE : ∀ e, Pᶜ.map v ⊆ {(edgeKey p e).1, (edgeKey p e).2} → edgePoint p.T e ∉ B)
    (hF : ∀ f, Pᶜ.map v ⊆ {(triangleKey p f).1, (triangleKey p f).2.1, (triangleKey p f).2.2} →
      trianglePoint p.T f ∉ B)
    {ω : (Fin 4 → ℕ) → ℤ} {σ : Bool}
    (hω : ∀ a ∈ P, (ω (⇑v ∘ a.succAbove) == -1) = xor σ (decide (Even (a : ℕ))))
    {D : ℕ → ℕ → G} {g : Fin 5 → Fin 5 → G} (hg : ∀ x ∈ sideEdges P, D (v x.1) (v x.2) = g x.1 x.2)
    (bE : ℕ × ℕ → J) (bF : ℕ × ℕ × ℕ → I₀) :
    nameSum gp gn col st d c p Φ ω D bE bF =
      c⁻¹ ^ ((Finset.univ.map p.name).filter fun x => ¬Pᶜ.map v ⊆ {x}).card *
        assignSum (fun x => col (D x.1 x.2))
          ((edgeKeys p).filter fun x => ¬Pᶜ.map v ⊆ {x.1, x.2}) bE fun χ =>
          (∏ x ∈ (edgeKeys p).filter (fun x => ¬Pᶜ.map v ⊆ {x.1, x.2}), d (χ x)) *
            assignSum (nameStates st χ)
              ((triangleKeys p).filter fun x => ¬Pᶜ.map v ⊆ {x.1, x.2.1, x.2.2}) bF fun s =>
              outerTerm gp gn p (Pᶜ.map v) Φ ω χ s *
                sideSum gp gn col st d c σ g P (χ ∘ namePair v) (s ∘ nameTriple v) := by
  have hEi := h.filter_edgeKeys
  have hFi := h.filter_triangleKeys
  have hin₂ : ∀ x : ℕ × ℕ, x ∈ (sideEdges P).image (namePair v) →
      Pᶜ.map v ⊆ ({x.1, x.2} : Finset ℕ) := fun x hx => by
    rw [← hEi] at hx
    exact (Finset.mem_filter.1 hx).2
  have hin₃ : ∀ x : ℕ × ℕ × ℕ, x ∈ (sideTriangles P).image (nameTriple v) →
      Pᶜ.map v ⊆ ({x.1, x.2.1, x.2.2} : Finset ℕ) := fun x hx => by
    rw [← hFi] at hx
    exact (Finset.mem_filter.1 hx).2
  have hsplitE : edgeKeys p = ((edgeKeys p).filter fun x => ¬Pᶜ.map v ⊆ {x.1, x.2}) ∪
      (sideEdges P).image (namePair v) := by
    rw [← hEi, Finset.union_comm, Finset.filter_union_filter_not_eq]
  have hsplitF : triangleKeys p =
      ((triangleKeys p).filter fun x => ¬Pᶜ.map v ⊆ {x.1, x.2.1, x.2.2}) ∪
        (sideTriangles P).image (nameTriple v) := by
    rw [← hFi, Finset.union_comm, Finset.filter_union_filter_not_eq]
  have hinj : InjOn (fun a : Fin 5 => ⇑v ∘ a.succAbove) ↑P := fun a _ b _ e =>
    Fin.succAbove_left_injective (funext fun i => v.injective (congrFun e i))
  have hweights : ∀ χ s, Φ (labelPoints p χ) (statePoints p s) *
      ∏ x ∈ tetKeys p, nameWeight gp gn ω χ s x = outerTerm gp gn p (Pᶜ.map v) Φ ω χ s *
        ∏ a ∈ P, facetWeight gp gn σ a (χ ∘ namePair v) (s ∘ nameTriple v) := by
    intro χ s
    rw [outerTerm, mul_assoc]
    refine congrArg _ ?_
    rw [← Finset.prod_filter_not_mul_prod_filter (tetKeys p)
      (fun x => Pᶜ.map v ⊆ Finset.univ.image x), h.filter_tetKeys, Finset.prod_image hinj]
    exact congrArg _ (Finset.prod_congr rfl fun a ha =>
      nameWeight_succAbove gp gn (hω a ha) χ s)
  rw [nameSum, (congrArg (c⁻¹ ^ ·) h.numVertices_eq :), pow_add, mul_assoc, pow_ite, pow_one,
    pow_zero]
  refine congrArg _ ?_
  simp only [hweights]
  conv_lhs => rw [hsplitE, hsplitF]
  refine assignSum_eq_sideSum gp gn col st d c v P σ g hg ?_ ?_ (fun z hz x hx hm => ?_) _
    (fun χ χ' s s' hχ hs => ?_) bE bF
  · exact Finset.disjoint_left.2 fun x hx hm => (Finset.mem_filter.1 hx).2 (hin₂ x hm)
  · exact Finset.disjoint_left.2 fun x hx hm => (Finset.mem_filter.1 hx).2 (hin₃ x hm)
  · refine (Finset.mem_filter.1 hz).2 ((hin₂ x hm).trans ?_)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> simp [Finset.insert_subset_iff]
  · refine congrArg₂ (· * ·) (hΦ ?_ ?_) (Finset.prod_congr rfl fun x hx => ?_)
    · intro w hw
      simp only [labelPoints, extend_def]
      split_ifs with he
      · exact hχ _ fun hm => hE he.choose (hin₂ _ hm) (by rwa [he.choose_spec])
      · rfl
    · intro w hw
      simp only [statePoints, extend_def]
      split_ifs with he
      · exact hs _ fun hm => hF he.choose (hin₃ _ hm) (by rwa [he.choose_spec])
      · rfl
    · have he : ∀ i j, χ (x i, x j) = χ' (x i, x j) := fun i j => hχ _ fun hm =>
        (Finset.mem_filter.1 hx).2 ((hin₂ _ hm).trans (by simp [Finset.insert_subset_iff]))
      have hf : ∀ i j l, s (x i, x j, x l) = s' (x i, x j, x l) := fun i j l => hs _ fun hm =>
        (Finset.mem_filter.1 hx).2 ((hin₃ _ hm).trans (by simp [Finset.insert_subset_iff]))
      simp only [nameWeight, he, hf]

end FieldTheoryResults.HQFTComparison

end
