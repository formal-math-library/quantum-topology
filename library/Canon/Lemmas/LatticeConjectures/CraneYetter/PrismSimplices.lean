/-
The tetrahedra and four-simplices of the prism over a triangulation.
-/
import Canon.CraneYetter.StateSpace
import Canon.Lemmas.CraneYetter.Balance
import Canon.Lemmas.Triangulation.OrdSimplex
import Canon.Lemmas.Triangulation.PrismSimplex

/-!
# The tetrahedra and four-simplices of the prism

For a natural number `k` the lift `a ↦ a⁰` for `a < k`, `a ↦ a¹` for `k ≤ a` embeds the
triangulation `T` as a section of its prism. The sections at `0` and at the number of vertices are
the two ends, and consecutive sections differ at one vertex. A tetrahedron of the prism is a lift
of a tetrahedron, with zero to four bottom vertices, or stands over a triangle with both copies of
one of its vertices. A four-simplex stands over a tetrahedron with both copies of one vertex: two
of its faces are the lifts before and after that vertex, the three others stand over the faces of
the tetrahedron at that vertex.

## Main definitions and results

* `LatticeConjectures.sectionEmb`: the sections of the prism.
* `LatticeConjectures.prismTetrahedron`, `LatticeConjectures.exists_prismTetrahedron_eq`: the
  tetrahedra of the prism.
* `LatticeConjectures.prismFourSimplex`, `LatticeConjectures.prismFourSimplex_surjective`: its
  four-simplices.
* `LatticeConjectures.exists_sign_prismFourSimplex_iff`: their signs.
-/

open PreAbstractSimplicialComplex TriangulationB CraneYetter

namespace LatticeConjectures

variable {X : Type*} [TopologicalSpace X] (T : TriangulationB X)

section Sections

/-- The section of the prism at `k`: bottom copies of the vertices below `k`, top copies of the
others. -/
def sectionEmb (k : ℕ) : Fin T.numVertices ↪o Fin (T.numVertices + T.numVertices) :=
  OrderEmbedding.ofStrictMono
    (fun a => if (a : ℕ) < k then Fin.castAdd _ a else Fin.natAdd _ a) fun a b hab => by
      have h : (a : ℕ) < b := hab
      have hb := b.isLt
      dsimp only
      rw [Fin.lt_def]
      split_ifs <;> simp only [Fin.val_castAdd, Fin.val_natAdd] <;> omega

/-- The value of a section at a vertex. -/
theorem sectionEmb_apply (k : ℕ) (a : Fin T.numVertices) :
    sectionEmb T k a = if (a : ℕ) < k then Fin.castAdd _ a else Fin.natAdd _ a :=
  rfl

/-- A section takes the bottom copy below its cut. -/
theorem sectionEmb_of_lt {k : ℕ} {a : Fin T.numVertices} (h : (a : ℕ) < k) :
    sectionEmb T k a = Fin.castAdd _ a :=
  if_pos h

/-- A section takes the top copy from its cut on. -/
theorem sectionEmb_of_le {k : ℕ} {a : Fin T.numVertices} (h : k ≤ (a : ℕ)) :
    sectionEmb T k a = Fin.natAdd _ a :=
  if_neg h.not_gt

/-- The section at zero is the top end. -/
theorem sectionEmb_zero : sectionEmb T 0 = T.prism.top :=
  RelEmbedding.ext fun _ => sectionEmb_of_le T (Nat.zero_le _)

/-- The section at the number of vertices is the bottom end. -/
theorem sectionEmb_numVertices : sectionEmb T T.numVertices = T.prism.bottom :=
  RelEmbedding.ext fun a => sectionEmb_of_lt T a.isLt

/-- A section maps simplices to simplices of the prism. -/
theorem map_sectionEmb_mem (k : ℕ) {s : Finset (Fin T.numVertices)} (hs : s ∈ T.faces) :
    s.map (sectionEmb T k).toEmbedding ∈ T.prism.toTriangulationB.faces := by
  have hproj : ∀ a, prismProj T.numVertices (sectionEmb T k a) = a := fun a => by
    rw [sectionEmb_apply]
    split_ifs
    · exact prismProj_castAdd _ a
    · exact prismProj_natAdd _ a
  refine T.mem_prism_faces_iff.2 ⟨?_, fun a b ha hb => ?_⟩
  · rw [Finset.map_eq_image, Finset.image_image]
    simpa [Function.comp_def, hproj] using hs
  · obtain ⟨a', -, ha'⟩ := Finset.mem_map.1 ha
    obtain ⟨b', -, hb'⟩ := Finset.mem_map.1 hb
    have h1 := congrArg Fin.val ha'
    have h2 := congrArg Fin.val hb'
    simp only [RelEmbedding.coe_toEmbedding, sectionEmb_apply] at h1 h2
    have := a.isLt
    have := b.isLt
    have := a'.isLt
    have := b'.isLt
    rw [Fin.le_def]
    split_ifs at h1 h2 <;> simp only [Fin.val_castAdd, Fin.val_natAdd] at h1 h2 <;> omega

end Sections

section Tetrahedra

/-- The least cut with a given number of vertices of a tetrahedron below it. -/
def tetrahedronCut (τ : T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron) : Fin 5 → ℕ :=
  ![0, (τ.1.1 : ℕ) + 1, (τ.1.2.1 : ℕ) + 1, (τ.1.2.2.1 : ℕ) + 1, (τ.1.2.2.2 : ℕ) + 1]

/-- The vertices of a tetrahedron over a triangle with both copies of one vertex. -/
def uprightTetrahedronVerts (t : T.complex.toPreAbstractSimplicialComplex.OrdTriangle) :
    Fin 3 → Fin (T.numVertices + T.numVertices) × Fin (T.numVertices + T.numVertices) ×
      Fin (T.numVertices + T.numVertices) × Fin (T.numVertices + T.numVertices) :=
  ![(Fin.castAdd _ t.1.1, Fin.natAdd _ t.1.1, Fin.natAdd _ t.1.2.1, Fin.natAdd _ t.1.2.2),
    (Fin.castAdd _ t.1.1, Fin.castAdd _ t.1.2.1, Fin.natAdd _ t.1.2.1, Fin.natAdd _ t.1.2.2),
    (Fin.castAdd _ t.1.1, Fin.castAdd _ t.1.2.1, Fin.castAdd _ t.1.2.2, Fin.natAdd _ t.1.2.2)]

/-- These vertices increase and span a simplex of the prism. -/
theorem uprightTetrahedronVerts_spec (t : T.complex.toPreAbstractSimplicialComplex.OrdTriangle)
    (i : Fin 3) :
    let p := uprightTetrahedronVerts T t i
    p.1 < p.2.1 ∧ p.2.1 < p.2.2.1 ∧ p.2.2.1 < p.2.2.2 ∧
      ({p.1, p.2.1, p.2.2.1, p.2.2.2} : Finset _) ∈ T.prism.toTriangulationB.faces := by
  obtain ⟨⟨a, b, c⟩, hab, hbc, h⟩ := t
  have hab' : (a : ℕ) < b := hab
  have hbc' : (b : ℕ) < c := hbc
  have hc := c.isLt
  intro p
  refine ⟨?_, ?_, ?_, T.mem_prism_faces_iff.2 ⟨?_, fun x y hx hy => ?_⟩⟩
  · rw [Fin.lt_def]; fin_cases i <;> simp [p, uprightTetrahedronVerts] <;> omega
  · rw [Fin.lt_def]; fin_cases i <;> simp [p, uprightTetrahedronVerts] <;> omega
  · rw [Fin.lt_def]; fin_cases i <;> simp [p, uprightTetrahedronVerts] <;> omega
  · convert h using 1
    fin_cases i <;>
      simp [p, uprightTetrahedronVerts, prismProj_castAdd, prismProj_natAdd,
        -Fin.natAdd_eq_addNat]
  · have hx' := x.isLt
    have hy' := y.isLt
    rw [Fin.le_def]
    fin_cases i <;>
      simp [p, uprightTetrahedronVerts, Fin.ext_iff] at hx hy <;> omega

/-- The tetrahedron of the prism over a triangle with both copies of its `i`-th vertex. -/
noncomputable def uprightTetrahedron (t : T.complex.toPreAbstractSimplicialComplex.OrdTriangle)
    (i : Fin 3) :
    T.prism.toTriangulationB.complex.toPreAbstractSimplicialComplex.OrdTetrahedron :=
  ⟨uprightTetrahedronVerts T t i, uprightTetrahedronVerts_spec T t i⟩

/-- The tetrahedra of the prism: five lifts of each tetrahedron, three over each triangle. -/
noncomputable def prismTetrahedron :
    T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron × Fin 5 ⊕
      T.complex.toPreAbstractSimplicialComplex.OrdTriangle × Fin 3 →
    T.prism.toTriangulationB.complex.toPreAbstractSimplicialComplex.OrdTetrahedron
  | .inl (τ, j) => mapTetrahedron (sectionEmb T (tetrahedronCut T τ j))
      (fun _ hs => map_sectionEmb_mem T _ hs) τ
  | .inr (t, i) => uprightTetrahedron T t i

/-- The vertices of a tetrahedron of the prism with a given index. -/
def prismTetrahedronVerts :
    T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron × Fin 5 ⊕
      T.complex.toPreAbstractSimplicialComplex.OrdTriangle × Fin 3 →
    Fin (T.numVertices + T.numVertices) × Fin (T.numVertices + T.numVertices) ×
      Fin (T.numVertices + T.numVertices) × Fin (T.numVertices + T.numVertices)
  | .inl (τ, j) => ![(Fin.natAdd _ τ.1.1, Fin.natAdd _ τ.1.2.1, Fin.natAdd _ τ.1.2.2.1,
        Fin.natAdd _ τ.1.2.2.2),
      (Fin.castAdd _ τ.1.1, Fin.natAdd _ τ.1.2.1, Fin.natAdd _ τ.1.2.2.1,
        Fin.natAdd _ τ.1.2.2.2),
      (Fin.castAdd _ τ.1.1, Fin.castAdd _ τ.1.2.1, Fin.natAdd _ τ.1.2.2.1,
        Fin.natAdd _ τ.1.2.2.2),
      (Fin.castAdd _ τ.1.1, Fin.castAdd _ τ.1.2.1, Fin.castAdd _ τ.1.2.2.1,
        Fin.natAdd _ τ.1.2.2.2),
      (Fin.castAdd _ τ.1.1, Fin.castAdd _ τ.1.2.1, Fin.castAdd _ τ.1.2.2.1,
        Fin.castAdd _ τ.1.2.2.2)] j
  | .inr (t, i) => uprightTetrahedronVerts T t i

/-- The vertices of the tetrahedra of the prism. -/
theorem prismTetrahedron_val (p) : (prismTetrahedron T p).1 = prismTetrahedronVerts T p := by
  obtain ⟨τ, j⟩ | ⟨t, i⟩ := p
  · have hab' : (τ.1.1 : ℕ) < τ.1.2.1 := τ.2.1
    have hbc' : (τ.1.2.1 : ℕ) < τ.1.2.2.1 := τ.2.2.1
    have hcd' : (τ.1.2.2.1 : ℕ) < τ.1.2.2.2 := τ.2.2.2.1
    fin_cases j <;> refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;>
      first
      | exact sectionEmb_of_lt T (by simp [tetrahedronCut]; omega)
      | exact sectionEmb_of_le T (by simp [tetrahedronCut]; omega)
      | exact sectionEmb_of_lt T (by simp [tetrahedronCut])
      | exact sectionEmb_of_le T (by simp [tetrahedronCut])
  · rfl

/-- Different indices give different tetrahedra of the prism. -/
theorem prismTetrahedron_injective : Function.Injective (prismTetrahedron T) := by
  intro p q h
  have heq : prismTetrahedronVerts T p = prismTetrahedronVerts T q := by
    rw [← prismTetrahedron_val, h, prismTetrahedron_val]
  clear h
  obtain ⟨⟨⟨a, b, c, d⟩, hab, hbc, hcd, h⟩, i⟩ | ⟨⟨⟨a, b, c⟩, hab, hbc, h⟩, i⟩ := p <;>
    obtain ⟨⟨⟨a', b', c', d'⟩, hab', hbc', hcd', h'⟩, j⟩ |
      ⟨⟨⟨a', b', c'⟩, hab', hbc', h'⟩, j⟩ := q <;>
    have ha := a.isLt <;> have hb := b.isLt <;> have hc := c.isLt <;> have ha' := a'.isLt <;>
    have hb' := b'.isLt <;> have hc' := c'.isLt <;> (try have hd := d.isLt) <;>
    (try have hd' := d'.isLt) <;>
    have hab1 : (a : ℕ) < b := hab <;> have hab2 : (a' : ℕ) < b' := hab' <;>
    have hbc1 : (b : ℕ) < c := hbc <;> have hbc2 : (b' : ℕ) < c' := hbc' <;>
    (try have hcd1 : (c : ℕ) < d := hcd) <;> (try have hcd2 : (c' : ℕ) < d' := hcd') <;>
    fin_cases i <;> fin_cases j <;>
    simp [prismTetrahedronVerts, uprightTetrahedronVerts, Prod.ext_iff, Fin.ext_iff] at heq <;>
    first
    | omega
    | (obtain rfl : a = a' := Fin.ext (by omega)
       obtain rfl : b = b' := Fin.ext (by omega)
       obtain rfl : c = c' := Fin.ext (by omega)
       first | rfl | (obtain rfl : d = d' := Fin.ext (by omega); rfl))

/-- Every increasing quadruple that spans a simplex of the prism is one of these tetrahedra. -/
theorem exists_prismTetrahedron_eq {x y z w : Fin (T.numVertices + T.numVertices)} (hxy : x < y)
    (hyz : y < z) (hzw : z < w) (hm : ({x, y, z, w} : Finset _) ∈ T.prismFaces) :
    ∃ p, (prismTetrahedron T p).1 = (x, y, z, w) := by
  simp only [prismTetrahedron_val]
  obtain ⟨himg, hord⟩ := hm
  rw [Finset.image_insert, Finset.image_insert, Finset.image_insert, Finset.image_singleton]
    at himg
  have h1 : (x : ℕ) < y := hxy
  have h2 : (y : ℕ) < z := hyz
  have h3 : (z : ℕ) < w := hzw
  induction x using Fin.addCases with
  | left a =>
    induction y using Fin.addCases with
    | left b =>
      induction z using Fin.addCases with
      | left c =>
        induction w using Fin.addCases with
        | left d =>
          simp only [prismProj_castAdd, Fin.val_castAdd] at himg h1 h2 h3
          refine ⟨.inl (⟨(a, b, c, d), h1, h2, h3, himg⟩, 4), ?_⟩
          rfl
        | right d =>
          simp only [prismProj_castAdd, prismProj_natAdd, Fin.val_castAdd] at himg h1 h2
          rcases (hord d c (by simp) (by simp)).lt_or_eq with h | h
          · refine ⟨.inl (⟨(a, b, c, d), h1, h2, h, himg⟩, 3), ?_⟩
            rfl
          · subst h
            rw [Finset.insert_eq_of_mem (Finset.mem_singleton_self _)] at himg
            exact ⟨.inr (⟨(a, b, c), h1, h2, himg⟩, 2), rfl⟩
      | right c =>
        induction w using Fin.addCases with
        | left d => exact absurd h3 (by simp; omega)
        | right d =>
          simp only [prismProj_castAdd, prismProj_natAdd, Fin.val_castAdd, Fin.val_natAdd]
            at himg h1 h3
          have hcd : (c : ℕ) < d := by omega
          rcases (hord c b (by simp) (by simp)).lt_or_eq with h | h
          · refine ⟨.inl (⟨(a, b, c, d), h1, h, hcd, himg⟩, 2), ?_⟩
            rfl
          · subst h
            rw [Finset.insert_eq_of_mem (Finset.mem_insert_self _ _)] at himg
            exact ⟨.inr (⟨(a, b, d), h1, hcd, himg⟩, 1), rfl⟩
    | right b =>
      induction z using Fin.addCases with
      | left c => exact absurd h2 (by simp; omega)
      | right c =>
        induction w using Fin.addCases with
        | left d => exact absurd h3 (by simp; omega)
        | right d =>
          simp only [prismProj_castAdd, prismProj_natAdd, Fin.val_natAdd] at himg h2 h3
          have hbc : (b : ℕ) < c := by omega
          have hcd : (c : ℕ) < d := by omega
          rcases (hord b a (by simp) (by simp)).lt_or_eq with h | h
          · refine ⟨.inl (⟨(a, b, c, d), h, hbc, hcd, himg⟩, 1), ?_⟩
            rfl
          · subst h
            rw [Finset.insert_eq_of_mem (Finset.mem_insert_self _ _)] at himg
            exact ⟨.inr (⟨(a, c, d), hbc, hcd, himg⟩, 0), rfl⟩
  | right a =>
    induction y using Fin.addCases with
    | left b => exact absurd h1 (by simp; omega)
    | right b =>
      induction z using Fin.addCases with
      | left c => exact absurd h2 (by simp; omega)
      | right c =>
        induction w using Fin.addCases with
        | left d => exact absurd h3 (by simp; omega)
        | right d =>
          simp only [prismProj_natAdd, Fin.val_natAdd] at himg h1 h2 h3
          refine ⟨.inl (⟨(a, b, c, d), (show (a : ℕ) < b by omega),
            (show (b : ℕ) < c by omega), (show (c : ℕ) < d by omega), himg⟩, 0), ?_⟩
          rfl

end Tetrahedra

section FourSimplices

/-- The vertices of a four-simplex over a tetrahedron with both copies of one vertex. -/
def prismFourSimplexVerts (τ : T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron) :
    Fin 4 → Fin (T.numVertices + T.numVertices) × Fin (T.numVertices + T.numVertices) ×
      Fin (T.numVertices + T.numVertices) × Fin (T.numVertices + T.numVertices) ×
      Fin (T.numVertices + T.numVertices) :=
  ![(Fin.castAdd _ τ.1.1, Fin.natAdd _ τ.1.1, Fin.natAdd _ τ.1.2.1, Fin.natAdd _ τ.1.2.2.1,
      Fin.natAdd _ τ.1.2.2.2),
    (Fin.castAdd _ τ.1.1, Fin.castAdd _ τ.1.2.1, Fin.natAdd _ τ.1.2.1, Fin.natAdd _ τ.1.2.2.1,
      Fin.natAdd _ τ.1.2.2.2),
    (Fin.castAdd _ τ.1.1, Fin.castAdd _ τ.1.2.1, Fin.castAdd _ τ.1.2.2.1,
      Fin.natAdd _ τ.1.2.2.1, Fin.natAdd _ τ.1.2.2.2),
    (Fin.castAdd _ τ.1.1, Fin.castAdd _ τ.1.2.1, Fin.castAdd _ τ.1.2.2.1,
      Fin.castAdd _ τ.1.2.2.2, Fin.natAdd _ τ.1.2.2.2)]

/-- These vertices increase and span a simplex of the prism. -/
theorem prismFourSimplexVerts_spec
    (τ : T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron) (i : Fin 4) :
    let p := prismFourSimplexVerts T τ i
    p.1 < p.2.1 ∧ p.2.1 < p.2.2.1 ∧ p.2.2.1 < p.2.2.2.1 ∧ p.2.2.2.1 < p.2.2.2.2 ∧
      ({p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2} : Finset _) ∈
        T.prism.toTriangulationB.faces := by
  obtain ⟨⟨a, b, c, d⟩, hab, hbc, hcd, h⟩ := τ
  have hab' : (a : ℕ) < b := hab
  have hbc' : (b : ℕ) < c := hbc
  have hcd' : (c : ℕ) < d := hcd
  have hd := d.isLt
  intro p
  refine ⟨?_, ?_, ?_, ?_, T.mem_prism_faces_iff.2 ⟨?_, fun x y hx hy => ?_⟩⟩
  · rw [Fin.lt_def]; fin_cases i <;> simp [p, prismFourSimplexVerts] <;> omega
  · rw [Fin.lt_def]; fin_cases i <;> simp [p, prismFourSimplexVerts] <;> omega
  · rw [Fin.lt_def]; fin_cases i <;> simp [p, prismFourSimplexVerts] <;> omega
  · rw [Fin.lt_def]; fin_cases i <;> simp [p, prismFourSimplexVerts] <;> omega
  · convert h using 1
    fin_cases i <;>
      simp [p, prismFourSimplexVerts, prismProj_castAdd, prismProj_natAdd, -Fin.natAdd_eq_addNat]
  · have hx' := x.isLt
    have hy' := y.isLt
    rw [Fin.le_def]
    fin_cases i <;> simp [p, prismFourSimplexVerts, Fin.ext_iff] at hx hy <;> omega

/-- The four-simplex of the prism over a tetrahedron with both copies of its `i`-th vertex. -/
noncomputable def prismFourSimplex (τ : T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron)
    (i : Fin 4) :
    T.prism.toTriangulationB.complex.toPreAbstractSimplicialComplex.OrdFourSimplex :=
  ⟨prismFourSimplexVerts T τ i, prismFourSimplexVerts_spec T τ i⟩

/-- The vertices of this four-simplex are those of the simplex of the prism operator. -/
theorem toFun_prismFourSimplex (τ : T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron)
    (i : Fin 4) (m : Fin 5) :
    (T.prismSimplex (T.ordTetrahedronEquiv τ) i).vertex m = (prismFourSimplex T τ i).toFun m := by
  have hs := (prismFourSimplexVerts_spec T τ i)
  refine Simplex.vertex_eq_of_strictMono _ _ ?_ (fun m => ?_) m
  · obtain ⟨h1, h2, h3, h4, -⟩ := hs
    exact Fin.strictMono_iff_lt_succ.2 fun m => by fin_cases m <;> assumption
  · change _ ∈ T.prismSimplexSet _ _
    have hB : ∀ a ∈ (T.ordTetrahedronEquiv τ).1, a ≤ τ.toFun i →
        Fin.castAdd T.numVertices a ∈ T.prismSimplexSet (T.ordTetrahedronEquiv τ) i :=
      fun a ha hle => mem_prismBottom.1 (by
        rw [prismBottom_prismSimplexSet, vertex_ordTetrahedronEquiv]
        exact Finset.mem_filter.2 ⟨ha, hle⟩)
    have hT : ∀ a ∈ (T.ordTetrahedronEquiv τ).1, τ.toFun i ≤ a →
        Fin.natAdd T.numVertices a ∈ T.prismSimplexSet (T.ordTetrahedronEquiv τ) i :=
      fun a ha hle => mem_prismTop.1 (by
        rw [prismTop_prismSimplexSet, vertex_ordTetrahedronEquiv]
        exact Finset.mem_filter.2 ⟨ha, hle⟩)
    have hmem : ∀ a, a ∈ ({τ.1.1, τ.1.2.1, τ.1.2.2.1, τ.1.2.2.2} :
        Finset (Fin T.numVertices)) → a ∈ (T.ordTetrahedronEquiv τ).1 := fun _ h => h
    have hab := τ.2.1.le
    have hbc := τ.2.2.1.le
    have hcd := τ.2.2.2.1.le
    fin_cases i <;> fin_cases m <;>
      first
      | exact hB _ (hmem _ (by simp)) (by
          simp [OrdTetrahedron.toFun, hab, hbc, hcd, hab.trans hbc, hbc.trans hcd,
            hab.trans (hbc.trans hcd)])
      | exact hT _ (hmem _ (by simp)) (by
          simp [OrdTetrahedron.toFun, hab, hbc, hcd, hab.trans hbc, hbc.trans hcd,
            hab.trans (hbc.trans hcd)])

variable {T}

/-- Different indices give different four-simplices of the prism. -/
theorem prismFourSimplex_injective :
    Function.Injective fun p : T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron × Fin 4 =>
      prismFourSimplex T p.1 p.2 := by
  rintro ⟨τ, i⟩ ⟨τ', i'⟩ h
  have h' : T.prismSimplex (T.ordTetrahedronEquiv τ) i =
      T.prismSimplex (T.ordTetrahedronEquiv τ') i' :=
    simplex_eq_of_vertex_eq fun m => by
      rw [toFun_prismFourSimplex, toFun_prismFourSimplex]
      exact congrArg (OrdFourSimplex.toFun · m) h
  have h'' := prismSimplex_injective (T := T) (d := 3) (a₁ := (_, i)) (a₂ := (_, i')) h'
  exact Prod.ext (T.ordTetrahedronEquiv.injective (Prod.mk.inj h'').1) (Prod.mk.inj h'').2

/-- Every four-simplex of the prism over a triangulation without four-simplices is one of them. -/
theorem prismFourSimplex_surjective (hT : ∀ s ∈ T.faces, s.card ≤ 4) :
    Function.Surjective fun p : T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron × Fin 4 =>
      prismFourSimplex T p.1 p.2 := by
  intro ξ
  obtain ⟨⟨x₀, x₁, x₂, x₃, x₄⟩, h1, h2, h3, h4, hm⟩ := ξ
  have hmono : StrictMono ![x₀, x₁, x₂, x₃, x₄] :=
    Fin.strictMono_iff_lt_succ.2 fun m => by fin_cases m <;> assumption
  have hcard : ({x₀, x₁, x₂, x₃, x₄} : Finset _).card = 4 + 1 := by
    have h := Finset.card_image_of_injective Finset.univ hmono.injective
    rw [Finset.card_univ, Fintype.card_fin] at h
    refine Eq.trans ?_ h
    congr 1
    ext u
    simp [Fin.exists_fin_succ, eq_comm]
  let Δ : T.prism.toTriangulationB.Simplex 4 := ⟨_, hm, hcard⟩
  obtain ⟨s, j, hs⟩ := exists_eq_prismSimplex hT Δ
  refine ⟨(T.ordTetrahedronEquiv.symm s, j), Subtype.ext ?_⟩
  have hv : ∀ m, (prismFourSimplex T (T.ordTetrahedronEquiv.symm s) j).toFun m =
      ![x₀, x₁, x₂, x₃, x₄] m := fun m => by
    rw [← toFun_prismFourSimplex, Equiv.apply_symm_apply, ← hs]
    refine Simplex.vertex_eq_of_strictMono Δ _ hmono (fun m => ?_) m
    change _ ∈ ({x₀, x₁, x₂, x₃, x₄} : Finset _)
    fin_cases m <;> simp
  exact Prod.ext (hv 0) (Prod.ext (hv 1) (Prod.ext (hv 2) (Prod.ext (hv 3) (hv 4))))

/-- The four-simplex at the `i`-th vertex of a tetrahedron is positive exactly when
`(-1) ^ i` times the sign of the tetrahedron is `1`. -/
theorem exists_sign_prismFourSimplex_iff {o : T.Orientation 3} (ε : T.prism.Orientation o)
    (hT : ∀ s ∈ T.faces, s.card ≤ 4)
    (τ : T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron) (i : Fin 4) :
    (∃ t : T.prism.toTriangulationB.Simplex 4,
      (∀ m, t.vertex m = (prismFourSimplex T τ i).toFun m) ∧ ε.sign t = 1) ↔
    (-1) ^ (i : ℕ) * o.sign (T.ordTetrahedronEquiv τ) = 1 := by
  rw [← ε.sign_prismSimplex hT]
  constructor
  · rintro ⟨t, ht, h⟩
    rwa [← show t = T.prismSimplex (T.ordTetrahedronEquiv τ) i from
      simplex_eq_of_vertex_eq fun m => (ht m).trans (toFun_prismFourSimplex T τ i m).symm]
  · exact fun h => ⟨_, toFun_prismFourSimplex T τ i, h⟩

end FourSimplices

end LatticeConjectures
