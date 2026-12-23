import Canon.Lemmas.FurtherTheory.DefectTQFT.StateSumBases
import Canon.Lemmas.FurtherTheory.TuraevViro.Cofaces
import Canon.Lemmas.FurtherTheory.TuraevViro.EndCycle
import Canon.Lemmas.Triangulation.Purity

/-!
# The triangles of a triangulated bordism

With the signs of its orientation a triangulated three-dimensional bordism is an oriented complex
with two ends: an inner triangle is once an input and once an output of a tetrahedron, and a
triangle of an end is one of the two, as its sign decides.

* `FurtherTheory.isOrientedWithEnds`
* `FurtherTheory.exists_isInput_out`, `FurtherTheory.exists_isInput_in`: the triangles of the ends.
-/

open AlgebraicTopology DefectTQFT PreAbstractSimplicialComplex
open FurtherTheory.StateSumBases
open scoped Manifold

noncomputable section

namespace FurtherTheory

section Triangles

variable {Z : Type} [TopologicalSpace Z] {T : TriangulationB Z}

/-- An ordered triangle as a simplex. -/
def triangleSimplex (t : T.complex.toPreAbstractSimplicialComplex.OrdTriangle) : T.Simplex 2 :=
  ⟨t.verts, t.verts_mem, t.card_verts⟩

theorem triangleSimplex_injective : Function.Injective (triangleSimplex (T := T)) := fun _ _ h =>
  OrdTriangle.verts_injective (congrArg Subtype.val h)

theorem triangleSimplex_surjective : Function.Surjective (triangleSimplex (T := T)) := fun s => by
  have h : ({s.vertex 0, s.vertex 1, s.vertex 2} : Finset (Fin T.numVertices)) = s.1 := by
    have h := Finset.map_orderEmbOfFin_univ s.1 s.2.2
    rw [show (Finset.univ : Finset (Fin (2 + 1))) = {0, 1, 2} from rfl, Finset.map_insert,
      Finset.map_insert, Finset.map_singleton] at h
    exact h
  exact ⟨⟨(s.vertex 0, s.vertex 1, s.vertex 2), s.vertex.strictMono (by decide),
    s.vertex.strictMono (by decide), h ▸ s.2.1⟩, Subtype.ext h⟩

/-- The faces of an ordered tetrahedron. -/
theorem triangleSimplex_face (σ : T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron)
    (i : Fin 4) : triangleSimplex (Lines.face σ i) = (T.ordTetrahedronEquiv σ).face i := by
  refine Subtype.ext ?_
  change (Lines.face σ i).verts =
    (T.ordTetrahedronEquiv σ).1.erase ((T.ordTetrahedronEquiv σ).vertex i)
  rw [T.vertex_ordTetrahedronEquiv]
  change _ = σ.verts.erase (σ.toFun i)
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := σ.ne_of_verts
  ext v
  fin_cases i <;>
    simp [Lines.face, OrdTriangle.verts, OrdTetrahedron.verts, OrdTetrahedron.toFun,
      OrdTetrahedron.face0, OrdTetrahedron.face1, OrdTetrahedron.face2, OrdTetrahedron.face3] <;>
    grind

variable {S : Type} [TopologicalSpace S] {T₀ : TriangulationB S} {j : C(S, Z)}
  {ι : Fin T₀.numVertices → Fin T.numVertices}

/-- A triangulated subspace is an end of the complex. -/
theorem IsSubtriangulation.isEnd (h : IsSubtriangulation T₀ T j ι) :
    Lines.IsEnd ι T.complex.toPreAbstractSimplicialComplex
      T₀.complex.toPreAbstractSimplicialComplex :=
  ⟨h.strictMono.injective, fun _ _ hab _ => h.strictMono hab, h.image_mem⟩

/-- The triangles of a triangulated subspace. -/
theorem triangleSimplex_triangle (h : IsSubtriangulation T₀ T j ι)
    (r : T₀.complex.toPreAbstractSimplicialComplex.OrdTriangle) :
    triangleSimplex (h.isEnd.triangle r) = h.simplex (triangleSimplex r) :=
  Subtype.ext (by
    simp [triangleSimplex, OrdTriangle.verts, Lines.IsEnd.triangle, IsSubtriangulation.simplex,
      Finset.image_insert, Finset.image_singleton])

variable (ε : T.Simplex 3 → ℤˣ)

/-- The positive orderings for the opposite signs are the increasing ones of the negative
tetrahedra. -/
theorem toFun_mem_signedOrderings_neg
    (σ : T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron) :
    σ.toFun ∈ T.signedOrderings (fun s => -ε s) ↔ ε (T.ordTetrahedronEquiv σ) = -1 := by
  have h := TriangulationB.vertex_comp_mem_signedOrderings_iff (fun s => -ε s)
    (T.ordTetrahedronEquiv σ) 1
  rw [Equiv.Perm.sign_one, Equiv.Perm.coe_one, Function.comp_id,
    T.coe_vertex_ordTetrahedronEquiv] at h
  rw [h, eq_comm, neg_eq_iff_eq_neg]

open Classical in
/-- A tetrahedron takes a vector from the faces that it induces positively. -/
theorem isInput_iff (σ : T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron)
    (t : T.complex.toPreAbstractSimplicialComplex.OrdTriangle) :
    IsInput (T.signedOrderings fun s => -ε s) σ t ↔ ∃ i,
      (T.ordTetrahedronEquiv σ).face i = triangleSimplex t ∧
        (-1) ^ (i : ℕ) * ε (T.ordTetrahedronEquiv σ) = 1 := by
  have h : ∀ i, (T.ordTetrahedronEquiv σ).face i = triangleSimplex t ↔ t = Lines.face σ i :=
    fun i => by rw [← triangleSimplex_face, triangleSimplex_injective.eq_iff, eq_comm]
  simp only [h]
  refine (if_congr (toFun_mem_signedOrderings_neg ε σ) rfl rfl).to_iff.trans ?_
  rcases Int.units_eq_one_or (ε (T.ordTetrahedronEquiv σ)) with hε | hε <;>
    simp [hε, Fin.exists_fin_succ, Lines.face, show (-1 : ℤˣ) ^ 3 = -1 by decide]

open Classical in
/-- A tetrahedron has a value at the faces that it induces negatively. -/
theorem isOutput_iff (σ : T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron)
    (t : T.complex.toPreAbstractSimplicialComplex.OrdTriangle) :
    IsOutput (T.signedOrderings fun s => -ε s) σ t ↔ ∃ i,
      (T.ordTetrahedronEquiv σ).face i = triangleSimplex t ∧
        (-1) ^ (i : ℕ) * ε (T.ordTetrahedronEquiv σ) = -1 := by
  have h : ∀ i, (T.ordTetrahedronEquiv σ).face i = triangleSimplex t ↔ t = Lines.face σ i :=
    fun i => by rw [← triangleSimplex_face, triangleSimplex_injective.eq_iff, eq_comm]
  simp only [h]
  refine (if_congr (toFun_mem_signedOrderings_neg ε σ) rfl rfl).to_iff.trans ?_
  rcases Int.units_eq_one_or (ε (T.ordTetrahedronEquiv σ)) with hε | hε <;>
    simp [hε, Fin.exists_fin_succ, Lines.face, show (-1 : ℤˣ) ^ 3 = -1 by decide,
      show (1 : ℤˣ) ≠ -1 by decide]

end Triangles

/-- At most two signs whose sum is `0`, `1` or `-1` are different. -/
theorem signs_of_card_le_two {β : Type*} {A : Finset β} {f : β → ℤˣ} (hA : A.card ≤ 2)
    (hne : A.Nonempty) (h : ∑ p ∈ A, (f p : ℤ) = 0 ∨ ∃ u : ℤˣ, ∑ p ∈ A, (f p : ℤ) = u) :
    (∀ p ∈ A, ∀ q ∈ A, f p = f q → p = q) ∧
      ∀ u : ℤˣ, (∃ p ∈ A, f p = u) ↔ ∑ p ∈ A, (f p : ℤ) ≠ -u := by
  classical
  have hcases : A.card = 1 ∨ A.card = 2 := by
    have := hne.card_pos
    omega
  rcases hcases with hc | hc
  · obtain ⟨p, rfl⟩ := Finset.card_eq_one.1 hc
    refine ⟨by simp, fun u => ?_⟩
    rcases Int.units_eq_one_or (f p) with hp | hp <;>
      rcases Int.units_eq_one_or u with rfl | rfl <;>
      simp [hp, show (1 : ℤˣ) ≠ -1 by decide, show (-1 : ℤˣ) ≠ 1 by decide]
  · obtain ⟨p, q, hpq, rfl⟩ := Finset.card_eq_two.1 hc
    rw [Finset.sum_pair hpq] at h ⊢
    have hu : ∀ u : ℤˣ, (u : ℤ) = 1 ∨ (u : ℤ) = -1 := fun u => by
      rcases Int.units_eq_one_or u with rfl | rfl <;> simp
    have hne : f p ≠ f q := fun e => by
      have h1 := hu (f q)
      rw [e] at h
      rcases h with h | ⟨u, h⟩
      · omega
      · have := hu u
        omega
    have hsum : (f p : ℤ) + f q = 0 := by
      have h1 := hu (f p)
      have h2 := hu (f q)
      have h3 : (f p : ℤ) ≠ f q := fun e => hne (Units.ext e)
      omega
    refine ⟨by simp [hne, hne.symm], fun u => ⟨fun _ => by rw [hsum]; simp, fun _ => ?_⟩⟩
    rcases Int.units_eq_one_or (f p) with hp | hp <;>
      rcases Int.units_eq_one_or (f q) with hq | hq <;>
      rcases Int.units_eq_one_or u with rfl | rfl <;> simp_all

section Bordism

variable {X Y : BordismB.ClosedOrientedManifold 2} {W : BordismB X Y}
  {τ₁ : OrderedTriangulation X} {τ₂ : OrderedTriangulation Y} (t : BordismTriangulation W τ₁ τ₂)

/-- **The tetrahedra on a triangle** of a triangulated bordism induce different signs on it, and the
sign `u` occurs unless the coefficient of the triangle in the boundary is `-u`. -/
theorem signs_on_triangle (s : t.toTriangulation.Simplex 2) :
    (∀ (σ σ' : t.toTriangulation.Simplex 3) (i i' : Fin 4), σ.face i = s → σ'.face i' = s →
      (-1) ^ (i : ℕ) * t.sign σ = (-1) ^ (i' : ℕ) * t.sign σ' → σ = σ') ∧
    ∀ u : ℤˣ, (∃ (σ : t.toTriangulation.Simplex 3) (i : Fin 4), σ.face i = s ∧
      (-1) ^ (i : ℕ) * t.sign σ = u) ↔ incidence t.sign s ≠ -u := by
  classical
  have : T2Space W.carrier := t.toTriangulation.toHomeomorph.t2Space
  let A : Finset (t.toTriangulation.Simplex 3 × Fin 4) :=
    Finset.univ.filter fun p => p.1.face p.2 = s
  have hmem : ∀ p, p ∈ A ↔ p.1.face p.2 = s := fun p => by simp [A]
  have hsum : ∑ p ∈ A, (((-1) ^ (p.2 : ℕ) * t.sign p.1 : ℤˣ) : ℤ) = incidence t.sign s := by
    rw [Finset.sum_filter, Fintype.sum_prod_type, incidence]
    refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun i _ => ?_
    exact if_congr Subtype.ext_iff (by push_cast; rfl) rfl
  have hcard : A.card ≤ 2 := by
    by_contra! h
    obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.1 h
    rw [hmem] at ha hb hc
    have hinj : ∀ p q : t.toTriangulation.Simplex 3 × Fin 4, p.1.face p.2 = s → q.1.face q.2 = s →
        p.1 = q.1 → p = q := by
      rintro ⟨p, i⟩ ⟨q, j⟩ hp hq rfl
      exact congrArg (Prod.mk p) (p.face_injective (hp.trans hq.symm))
    rcases eq_or_eq_or_eq_of_face t.isOfClass t.isFundamentalCycle (ha.trans hb.symm)
      (ha.trans hc.symm) with e | e | e
    exacts [hab (hinj _ _ ha hb e), hac (hinj _ _ ha hc e), hbc (hinj _ _ hb hc e)]
  have hne : A.Nonempty := by
    obtain ⟨σ, hσ, hc, hs⟩ := t.isOfClass.exists_top_containing s.2.1
    let σ' : t.toTriangulation.Simplex 3 :=
      ⟨σ, hσ, hc.trans (congrArg (· + 1) t.isFundamentalCycle.1)⟩
    obtain ⟨i, hi⟩ := TriangulationB.Simplex.exists_face_eq (s := σ') hs
    exact ⟨(σ', i), (hmem _).2 hi⟩
  have hval : incidence t.sign s = 0 ∨ ∃ u : ℤˣ, incidence t.sign s = u := by
    by_cases h₁ : ∃ r, (isSubtriangulation_in t).simplex r = s
    · obtain ⟨r, rfl⟩ := h₁
      exact Or.inr ⟨-τ₁.sign r, (incidence_in t r).trans (Units.val_neg _).symm⟩
    by_cases h₂ : ∃ r, (isSubtriangulation_out t).simplex r = s
    · obtain ⟨r, rfl⟩ := h₂
      exact Or.inr ⟨τ₂.sign r, incidence_out t r⟩
    exact Or.inl (incidence_eq_zero t s (not_exists.1 h₁) (not_exists.1 h₂))
  obtain ⟨h1, h2⟩ := signs_of_card_le_two hcard hne (hsum ▸ hval)
  refine ⟨fun σ σ' i i' h h' e => congrArg Prod.fst (h1 (σ, i) ((hmem _).2 h) (σ', i')
    ((hmem _).2 h') e), fun u => ?_⟩
  rw [← hsum, ← h2]
  simp [hmem]

variable {t}

/-- A triangle is an input of some tetrahedron unless its coefficient in the boundary is `-1`. -/
theorem exists_isInput_iff
    (s : t.toTriangulation.complex.toPreAbstractSimplicialComplex.OrdTriangle) :
    (∃ σ, IsInput (t.toTriangulation.signedOrderings fun s => -t.sign s) σ s) ↔
      incidence t.sign (triangleSimplex s) ≠ -1 := by
  simp only [isInput_iff]
  have h := (signs_on_triangle t (triangleSimplex s)).2 1
  rw [Units.val_one] at h
  rw [← h, t.toTriangulation.ordTetrahedronEquiv.exists_congr_left]
  simp

/-- A triangle is an output of some tetrahedron unless its coefficient in the boundary is `1`. -/
theorem exists_isOutput_iff
    (s : t.toTriangulation.complex.toPreAbstractSimplicialComplex.OrdTriangle) :
    (∃ σ, IsOutput (t.toTriangulation.signedOrderings fun s => -t.sign s) σ s) ↔
      incidence t.sign (triangleSimplex s) ≠ 1 := by
  simp only [isOutput_iff]
  have h := (signs_on_triangle t (triangleSimplex s)).2 (-1)
  rw [Units.val_neg, neg_neg, Units.val_one] at h
  rw [← h, t.toTriangulation.ordTetrahedronEquiv.exists_congr_left]
  simp

/-- **A triangulated bordism is an oriented complex with two ends.** -/
theorem isOrientedWithEnds :
    IsOrientedWithEnds (t.toTriangulation.signedOrderings fun s => -t.sign s)
      (isSubtriangulation_in t).isEnd (isSubtriangulation_out t).isEnd where
  disjoint a b hab := by
    have h := (isSubtriangulation_in t).vertex_eq a
    rw [hab, (isSubtriangulation_out t).vertex_eq] at h
    exact inEnd_ne_outEnd W _ _ h.symm
  input_unique s σ σ' h h' := by
    obtain ⟨i, hi, hi'⟩ := (isInput_iff _ _ _).1 h
    obtain ⟨j, hj, hj'⟩ := (isInput_iff _ _ _).1 h'
    exact t.toTriangulation.ordTetrahedronEquiv.injective
      ((signs_on_triangle t _).1 _ _ i j hi hj (hi'.trans hj'.symm))
  output_unique s σ σ' h h' := by
    obtain ⟨i, hi, hi'⟩ := (isOutput_iff _ _ _).1 h
    obtain ⟨j, hj, hj'⟩ := (isOutput_iff _ _ _).1 h'
    exact t.toTriangulation.ordTetrahedronEquiv.injective
      ((signs_on_triangle t _).1 _ _ i j hi hj (hi'.trans hj'.symm))
  inner s h₀ h₁ := by
    have h : incidence t.sign (triangleSimplex s) = 0 := by
      refine incidence_eq_zero t _ (fun r hr => ?_) fun r hr => ?_
      · obtain ⟨r, rfl⟩ := triangleSimplex_surjective r
        exact h₀ r (triangleSimplex_injective
          ((triangleSimplex_triangle (isSubtriangulation_in t) r).trans hr))
      · obtain ⟨r, rfl⟩ := triangleSimplex_surjective r
        exact h₁ r (triangleSimplex_injective
          ((triangleSimplex_triangle (isSubtriangulation_out t) r).trans hr))
    rw [exists_isInput_iff, exists_isOutput_iff, h]
    simp
  incoming s := by
    rw [exists_isInput_iff, exists_isOutput_iff,
      triangleSimplex_triangle (isSubtriangulation_in t), incidence_in]
    rcases Int.units_eq_one_or (τ₁.sign (triangleSimplex s)) with h | h <;> simp [h]
  outgoing s := by
    rw [exists_isInput_iff, exists_isOutput_iff,
      triangleSimplex_triangle (isSubtriangulation_out t), incidence_out]
    rcases Int.units_eq_one_or (τ₂.sign (triangleSimplex s)) with h | h <;> simp [h]

/-- The positive triangles of the target are inputs. -/
theorem exists_isInput_out
    (s : τ₂.toTriangulation.complex.toPreAbstractSimplicialComplex.OrdTriangle) :
    (∃ σ, IsInput (t.toTriangulation.signedOrderings fun s => -t.sign s) σ
      ((isSubtriangulation_out t).isEnd.triangle s)) ↔ τ₂.sign (triangleSimplex s) = 1 := by
  rw [exists_isInput_iff, triangleSimplex_triangle (isSubtriangulation_out t), incidence_out]
  rcases Int.units_eq_one_or (τ₂.sign (triangleSimplex s)) with h | h <;> simp [h]

/-- The negative triangles of the source are inputs. -/
theorem exists_isInput_in
    (s : τ₁.toTriangulation.complex.toPreAbstractSimplicialComplex.OrdTriangle) :
    (∃ σ, IsInput (t.toTriangulation.signedOrderings fun s => -t.sign s) σ
      ((isSubtriangulation_in t).isEnd.triangle s)) ↔ ¬ τ₁.sign (triangleSimplex s) = 1 := by
  rw [exists_isInput_iff, triangleSimplex_triangle (isSubtriangulation_in t), incidence_in]
  rcases Int.units_eq_one_or (τ₁.sign (triangleSimplex s)) with h | h <;> simp [h]

end Bordism

end FurtherTheory

end
