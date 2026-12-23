/-
Products of the highest classes over the triangles of a multi-diagram.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.TopProduct.Proofs.RegularProducts
import Canon.Lemmas.FloerAnalysis.Diagram.Face
import Canon.Lemmas.FloerAnalysis.Diagram.ReparamFamilies
import Canon.Lemmas.FloerAnalysis.ISO.BandTops
import Canon.Lemmas.FloerAnalysis.MINUS.Triangle.Proofs.ClassParity
import Canon.Lemmas.FloerAnalysis.MOV.Systems
import Canon.Lemmas.FurtherProofs.FloerNaturality.TopConstant.Algebra

/-!
# Triples with a unital product

Let all families of an admissible multi-diagram with one basepoint be joined by isotopies and
handleslides, and let chains be marked in every diagram so that the marked cycles of a pair that are
no boundaries form one class.  A triple of families is unital, for regular paths at its vertices,
when the hat triangle map takes these classes to such a class.  This does not depend on the family
over the triangle, and the four triples of a quadruple are related.

## Main definitions

* `FurtherProofs.FloerNaturality.IsBlock D`: joined families.
* `FurtherProofs.FloerNaturality.IsTopChoice T`: what is asked of marked chains.
* `FurtherProofs.FloerNaturality.HasUnit`: unital triples.

## Main results

* `FurtherProofs.FloerNaturality.IsBlock.isUnitalFamily_iff_hasUnit`: any family over the
  triangle.
* `FurtherProofs.FloerNaturality.IsBlock.hasUnit_and_iff`: quadruples.
-/

open Set Function HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
open FloerAnalysis.Isotopy (IsBandFamily bandCurve topPoint)
open scoped Manifold ENNReal TensorProduct

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {N n : ℕ}

/-- The multi-diagram has one basepoint, is admissible, and its families are joined by isotopies and
handleslides. -/
structure IsBlock (D : MultiDiagram N) : Prop where
  /-- There is one basepoint. -/
  k_eq : D.k = 1
  /-- The multi-diagram is admissible. -/
  isAdmissible : D.IsAdmissible
  /-- The families are joined. -/
  joined : ∀ i j, MOV.SystemsJoined (range D.w) (D.curve i) (D.curve j)

/-- Faces of an admissible multi-diagram are admissible. -/
theorem isAdmissible_face {D : MultiDiagram N} (h : D.IsAdmissible) {e : Fin n → Fin N}
    (he : Injective e) (hn : 2 ≤ n) : (D.face e he hn).IsAdmissible := by
  have := h.reparam hn he (fun _ _ => 0) fun _ _ => false
  simpa only [MultiDiagram.IsAdmissible, MultiDiagram.IsMultiPeriodicDomain, range_turnCircle]
    using this

/-- Faces of a block are blocks. -/
theorem IsBlock.face {D : MultiDiagram N} (h : IsBlock D) {e : Fin n → Fin N} (he : Injective e)
    (hn : 2 ≤ n) : IsBlock (D.face e he hn) :=
  ⟨h.k_eq, isAdmissible_face h.isAdmissible he hn, fun i j => h.joined (e i) (e j)⟩

/-- The indices of three families. -/
theorem injective_vec₃ {i j l : Fin N} (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l) :
    Injective ![i, j, l] := by
  intro a b h
  fin_cases a <;> fin_cases b <;> simp_all [eq_comm]

/-- The indices of four families. -/
theorem injective_vec₄ {i j l o : Fin N} (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l) (hio : i ≠ o)
    (hjo : j ≠ o) (hlo : l ≠ o) : Injective ![i, j, l, o] := by
  intro a b h
  fin_cases a <;> fin_cases b <;> simp_all [eq_comm]

variable [Fact (1 ≤ (3 : ℝ≥0∞))]

/-- The marked cycles of a pair of joined families that are no boundaries form one class, and marked
chains are closed under the triangle maps of joined families. -/
structure IsTopChoice
    (T : ∀ E : PointedDiagram, Submodule (ZMod 2) (E.Generator →₀ ZMod 2)) : Prop where
  /-- There is one class. -/
  hasOneTop : ∀ {E : PointedDiagram} (A : AnalyticData E)
    {P : ℝ → ∀ x : SymmetricProductSpace E.Surface E.d,
      TangentSpace 𝓘(ℝ, Fin E.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin E.d → ℂ) x},
    E.k = 1 → E.IsAdmissible → MOV.SystemsJoined (range E.w) E.lower E.upper → A.IsPath P →
      E.IsMinusRegular 3 P → HasOneTop (E.hatDifferential P) (T E)
  /-- Products of marked chains are marked. -/
  triangleMap_mem : ∀ {D : MultiDiagram 3} (K : D.FamilyOn) (s : D.Generator 0 1 →₀ ZMod 2)
    (t : D.Generator 1 2 →₀ ZMod 2), IsBlock D → s ∈ T (D.pair 0 1 (by decide)) →
      t ∈ T (D.pair 1 2 (by decide)) →
      triangleMap (range ∘ D.curve 0) (range ∘ D.curve 1) (range ∘ D.curve 2) D.w K (s ⊗ₜ t) ∈
        T (D.pair 0 2 (by decide))
  /-- For a family of circles and a small translate of it only the top is marked. -/
  waves : ∀ {E : PointedDiagram} {G : Fin E.d → ℝ × ℝ → E.Surface} {v v' : ℝ × ℝ}, E.k = 1 →
    IsBandFamily (range E.w) G → |v.1| + |v.2| < 1 → |v'.1| + |v'.2| < 1 → v ≠ v' →
      E.lower = bandCurve G v → E.upper = bandCurve G v' →
      T E ≤ Finsupp.supported (ZMod 2) (ZMod 2)
        {θ | θ.1 = SymmetricProductSpace.mk (topPoint G v v')}

variable {T : ∀ E : PointedDiagram, Submodule (ZMod 2) (E.Generator →₀ ZMod 2)}
  {D : MultiDiagram N}

/-- A family over the triangle of the families `i`, `j`, `l` with the paths `P`, `Q`, `R` at its
vertices, whose triangles are regular. -/
def IsFamilyOver (Δ : MultiAnalyticData D) (i j l : Fin N) (P Q R : D.PathOn) (K : D.FamilyOn) :
    Prop :=
  HasRegularTriangles (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) 3 K ∧
    ∃ T, 1 ≤ T ∧ IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
      Δ.marked Δ.nearDiagonal Δ.metric P Q R T K

/-- The triangle map of the family `K` takes the classes of marked cycles to such a class. -/
def IsUnitalFamily (T : ∀ E : PointedDiagram, Submodule (ZMod 2) (E.Generator →₀ ZMod 2))
    {i j l : Fin N} (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l) (P Q R : D.PathOn)
    (K : D.FamilyOn) : Prop :=
  IsUnital ((D.pair i j hij).hatDifferential P) (T (D.pair i j hij))
    ((D.pair j l hjl).hatDifferential Q) (T (D.pair j l hjl))
    ((D.pair i l hil).hatDifferential R) (T (D.pair i l hil))
    (triangleMap (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) D.w K)

/-- The triple `i`, `j`, `l` is *unital* for the paths `P`, `Q`, `R` at its vertices: some regular
family over the triangle takes the classes of marked cycles to such a class. -/
def HasUnit (T : ∀ E : PointedDiagram, Submodule (ZMod 2) (E.Generator →₀ ZMod 2))
    (Δ : MultiAnalyticData D) {i j l : Fin N} (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
    (P Q R : D.PathOn) : Prop :=
  ∃ K, IsFamilyOver Δ i j l P Q R K ∧ IsUnitalFamily T hij hjl hil P Q R K

/-- A path that is regular for two families of a face is so for them in the multi-diagram, and
conversely. -/
theorem isRegularPath_face {Δ : MultiAnalyticData D} {e : Fin n → Fin N} (he : Injective e)
    (hn : 2 ≤ n) {a b : Fin n} (hab : a ≠ b) {P : D.PathOn} :
    (Δ.face e he hn).IsRegularPath 3 a b hab P ↔
      Δ.IsRegularPath 3 (e a) (e b) (he.ne hab) P :=
  ⟨fun h => ⟨h.path, h.regular, h.regular_reverse⟩,
    fun h => ⟨h.path, h.regular, h.regular_reverse⟩⟩

/-- Three paths at the vertices of a triangle. -/
def cornerPaths (P Q R : D.PathOn) : Fin 3 → Fin 3 → D.PathOn :=
  ![![P, P, R], ![P, P, Q], ![P, P, P]]

/-- Regular paths at the vertices of a triangle are regular for the face. -/
theorem isRegularPath_cornerPaths (Δ : MultiAnalyticData D) {i j l : Fin N} (hij : i ≠ j)
    (hjl : j ≠ l) (hil : i ≠ l) {P Q R : D.PathOn} (hP : Δ.IsRegularPath 3 i j hij P)
    (hQ : Δ.IsRegularPath 3 j l hjl Q) (hR : Δ.IsRegularPath 3 i l hil R) (a b : Fin 3)
    (hab : a < b) : (Δ.face _ (injective_vec₃ hij hjl hil) (by norm_num)).IsRegularPath 3 a b hab.ne
      (cornerPaths P Q R a b) := by
  rw [isRegularPath_face]
  fin_cases a <;> fin_cases b <;> first | exact absurd hab (by decide) | skip
  exacts [hP, hR, hQ]

namespace IsBlock

variable (h : IsBlock D) (hT : IsTopChoice T) (Δ : MultiAnalyticData D) {i j l o : Fin N}
  (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l) {P Q R P' Q' R' : D.PathOn}

include h hT in
/-- The classes of a pair of a block. -/
theorem hasOneTop (hP : Δ.IsRegularPath 3 i j hij P) :
    HasOneTop ((D.pair i j hij).hatDifferential P) (T (D.pair i j hij)) :=
  hT.hasOneTop (Δ.pairData i j hij) h.k_eq (h.isAdmissible.pair hij) (h.joined i j) hP.path
    hP.isMinusRegular

variable (hP : Δ.IsRegularPath 3 i j hij P) (hQ : Δ.IsRegularPath 3 j l hjl Q)
  (hR : Δ.IsRegularPath 3 i l hil R)

omit h hT in
include hP hQ hR in
/-- There are regular families. -/
theorem exists_isFamilyOver : ∃ K, IsFamilyOver Δ i j l P Q R K := by
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  have hp' : (3 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  obtain ⟨⟨K₀, hK₀⟩, G, -, hd, hG⟩ := Δ.holdsForGenericTriangleFamily_hasRegularTriangles hij hjl
    hil hP.path hQ.path hR.path hp hp' (fun T _ => Δ.hasTriangleCoefficients hij hjl _ _ _ T)
    (fun T _ => Δ.hasTriangleFredholm hij hjl hil hP.path hQ.path hR.path hp hp' T) 1 le_rfl
  obtain ⟨K, hK, -⟩ := hd.exists_mem_open isOpen_univ ⟨⟨K₀, hK₀⟩, mem_univ _⟩
  exact ⟨K.1, hG K hK, 1, le_rfl, K.2⟩

include h hT hP hQ hR in
/-- The triangle map of a regular family is a product on classes. -/
theorem isTopProduct {K : D.FamilyOn} (hK : IsFamilyOver Δ i j l P Q R K) :
    IsTopProduct ((D.pair i j hij).hatDifferential P) (T (D.pair i j hij))
      ((D.pair j l hjl).hatDifferential Q) (T (D.pair j l hjl))
      ((D.pair i l hil).hatDifferential R) (T (D.pair i l hil))
      (triangleMap (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) D.w K) := by
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  have hp' : (3 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  have he := injective_vec₃ hij hjl hil
  have hF := h.face he (by norm_num)
  have hJ := isRegularPath_cornerPaths Δ hij hjl hil hP hQ hR
  exact ⟨fun s t => hatDifferential_triangleMap (Δ.face _ he (by norm_num)) hp hp' hF.isAdmissible
      hJ (i := 0) (j := 1) (l := 2) (by decide) (by decide) hK s t,
    fun s hs t ht => hT.triangleMap_mem (D := D.face _ he (by norm_num)) K s t hF hs ht⟩

include h hT hP hQ hR in
/-- **Any regular family decides** whether a triple is unital. -/
theorem isUnitalFamily_iff_hasUnit {K : D.FamilyOn} (hK : IsFamilyOver Δ i j l P Q R K) :
    IsUnitalFamily T hij hjl hil P Q R K ↔ HasUnit T Δ hij hjl hil P Q R := by
  refine ⟨fun hu => ⟨K, hK, hu⟩, fun ⟨K', hK', hu⟩ => ?_⟩
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  have hp' : (3 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  have he := injective_vec₃ hij hjl hil
  have hF := h.face he (by norm_num)
  have hJ := isRegularPath_cornerPaths Δ hij hjl hil hP hQ hR
  exact (h.isTopProduct hT Δ hij hjl hil hP hQ hR hK).isUnital_of_sub_mem_range hu
    fun s t hs ht => triangleMap_sub_mem_range (Δ.face _ he (by norm_num)) hp hp' hF.isAdmissible hJ
      (i := 0) (j := 1) (l := 2) (by decide) (by decide) hK hK' hs ht

variable {hio : i ≠ o} {hjo : j ≠ o} {hlo : l ≠ o} {A B C : D.PathOn}
  (hA : Δ.IsRegularPath 3 i o hio A) (hB : Δ.IsRegularPath 3 j o hjo B)
  (hC : Δ.IsRegularPath 3 l o hlo C)

include h hT hP hQ hR hA hB hC in
/-- **The four triples of a quadruple.**  The two triples with the edge from the first to the third
family are unital exactly when the two with the edge from the second to the fourth are. -/
theorem hasUnit_and_iff :
    HasUnit T Δ hij hjl hil P Q R ∧ HasUnit T Δ hil hlo hio R C A ↔
      HasUnit T Δ hjl hlo hjo Q C B ∧ HasUnit T Δ hij hjo hio P B A := by
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  have hp' : (3 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  have he := injective_vec₄ hij hjl hil hio hjo hlo
  have hF := h.face he (by norm_num)
  let J : Fin 4 → Fin 4 → D.PathOn := ![![P, P, R, A], ![P, P, Q, B], ![P, P, P, C], ![P, P, P, P]]
  have hJ : ∀ a b (hab : a < b),
      (Δ.face _ he (by norm_num)).IsRegularPath 3 a b hab.ne (J a b) := by
    intro a b hab
    rw [isRegularPath_face]
    fin_cases a <;> fin_cases b <;> first | exact absurd hab (by decide) | skip
    exacts [hP, hR, hA, hQ, hB, hC]
  obtain ⟨K₁, hK₁⟩ := exists_isFamilyOver Δ hij hjl hil hP hQ hR
  obtain ⟨K₂, hK₂⟩ := exists_isFamilyOver Δ hil hlo hio hR hC hA
  obtain ⟨K₃, hK₃⟩ := exists_isFamilyOver Δ hjl hlo hjo hQ hC hB
  obtain ⟨K₄, hK₄⟩ := exists_isFamilyOver Δ hij hjo hio hP hB hA
  rw [← h.isUnitalFamily_iff_hasUnit hT Δ hij hjl hil hP hQ hR hK₁,
    ← h.isUnitalFamily_iff_hasUnit hT Δ hil hlo hio hR hC hA hK₂,
    ← h.isUnitalFamily_iff_hasUnit hT Δ hjl hlo hjo hQ hC hB hK₃,
    ← h.isUnitalFamily_iff_hasUnit hT Δ hij hjo hio hP hB hA hK₄]
  exact isUnital_and_isUnital_iff (h.hasOneTop hT Δ hij hP) (h.hasOneTop hT Δ hjl hQ)
    (h.hasOneTop hT Δ hlo hC) (h.hasOneTop hT Δ hil hR) (h.hasOneTop hT Δ hjo hB)
    (h.isTopProduct hT Δ hij hjl hil hP hQ hR hK₁) (h.isTopProduct hT Δ hil hlo hio hR hC hA hK₂)
    (h.isTopProduct hT Δ hjl hlo hjo hQ hC hB hK₃) (h.isTopProduct hT Δ hij hjo hio hP hB hA hK₄)
    fun s t r hs ht hr => triangleMap_assoc_mem_range (Δ.face _ he (by norm_num)) hp hp'
      hF.isAdmissible hJ (i := 0) (j := 1) (l := 2) (o := 3) (by decide) (by decide) (by decide) hK₁
      hK₂ hK₃ hK₄ hs ht hr

end IsBlock

end FurtherProofs.FloerNaturality

end
