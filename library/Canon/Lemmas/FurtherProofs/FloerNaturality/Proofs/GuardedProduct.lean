/-
Lemmas only: products of two cycles in the corner for equivalent families of circles.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.Edges.Proofs.Quadruples
import Canon.Lemmas.FurtherTheory.FloerNaturality.TopClass.TorsionTriangle
import Canon.Lemmas.FurtherTheory.TriangleLevels.Proofs.StepSupport
import Canon.Lemmas.FurtherProofs.FloerNaturality.Proofs.MiddleFamily
import Canon.Lemmas.FurtherProofs.FloerNaturality.Proofs.MiddleFamilyLeft

/-!
# Products in the corner for equivalent families

Let three families of a multi-diagram with one basepoint span the same windings, with guards at the
generators of the outer pairs.  Then all sums over rectangles and triangles with torsion corners
between these families are finite.  So for two cycles `t` and `u` of torsion generators the maps
`x ↦ x · (t · u)` and `x ↦ (x · t) · u` are homotopic, for all regular paths and families, and so
are `z ↦ (t · u) · z` and `z ↦ t · (u · z)` (Ozsváth and Szabó, *Holomorphic disks and topological
invariants for closed three-manifolds*, Theorem 8.16).

## Main definitions

* `FurtherProofs.FloerNaturality.torsionGenerators`: the torsion generators of a pair.

## Main results

* `FurtherProofs.FloerNaturality.finite_setOf_triangles_ne_zero`: triangles with torsion corners.
* `FurtherProofs.FloerNaturality.areHomotopicCoefficients_right`: a product in the last corner.
* `FurtherProofs.FloerNaturality.areHomotopicCoefficients_left`: a product in the first corner.
-/

open Set Function HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis FloerTheory.TriangleEdges
  FurtherTheory.TriangleEdges
open FurtherTheory.FloerNaturality FurtherTheory.FloerNaturality.Associativity
open FloerAnalysis.FlavourLevels (convolve restrictCoeff RespectsBlock IsClassClosed)
open scoped Manifold ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

/-- Sums over a chain in a corner have finitely many multiplicities when those of its generators
have. -/
theorem finite_setOf_cornerSum_ne_zero {R A B V : Type*} [CommRing R] {t : A → B → V → ℤ → R}
    (θ : B × ↥(Iic (0 : ℤ)) →₀ R) (ht : ∀ x q v n, n < 0 → t x q v n = 0) {x : A} {v : V}
    (h : ∀ q ∈ θ.support, {n | t x q.1 v n ≠ 0}.Finite) : {n | cornerSum t θ x v n ≠ 0}.Finite :=
  (HasFlavour.cornerSum (f := .minus) (t := fun (_ : Unit) q (_ : Unit) => t x q v) θ
    (fun _ q _ n => ht x q v n) fun _ _ _ q hq => h q hq).finite (by simp [Flavour.minus]) () ()

variable {N : ℕ} {D : MultiDiagram N} {i j l o : Fin N} {T : Set (Fin N)} {W : Set D.Surface}

/-- The torsion generators of a pair of families. -/
abbrev torsionGenerators (D : MultiDiagram N) (m : Fin D.k) (i j : Fin N) :
    Set (D.Generator i j) :=
  {x | IsTorsionGenerator (range ∘ D.curve i) (range ∘ D.curve j) (D.w m) x}

/-- The counts of discs respect closed sets of generators. -/
theorem respectsBlock_discs (hij : i ≠ j) {S : Set (D.Generator i j)}
    (hS : IsClassClosed (D.pair i j hij) S) (m : Fin D.k) (P : D.PathOn) :
    RespectsBlock (discs (i := i) (j := j) m P) S S := fun x y _ hne =>
  hS x y (FlavourLevels.nonempty_cls_of_count_ne_zero (D := D.pair i j hij) hne)

section Block

variable (hk : D.k = 1) (m : Fin D.k) (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
  (hT : IsBlock D T) (hj : j ∈ T) (hl : l ∈ T)

include hk hij hjl hil hT hj hl

/-- Torsion passes along triangles with a torsion corner between families of a block. -/
theorem mem_torsionGenerators_iff {x : D.Generator i j} {y : D.Generator j l} {v : D.Generator i l}
    (hy : y ∈ torsionGenerators D m j l) (ψ : D.TriClass x y v) :
    x ∈ torsionGenerators D m i j ↔ v ∈ torsionGenerators D m i l :=
  isTorsionGenerator_iff_of_triangle D.isOfType
    (by have := D.d_add_one; have := D.d_pos; omega) (D.isCurveFamily_curve i)
    (D.isCurveFamily_curve j) (D.isCurveFamily_curve l) (D.transverse i j hij)
    (D.transverse j l hjl) (D.transverse i l hil)
    (fun k => (D.curve_isSmoothEmbedding j k).isEmbedding)
    (fun k => (D.curve_isSmoothEmbedding l k).isEmbedding) (hT j hj l hl)
    (D.w_notMem_circle' m i) (D.w_notMem_circle' m j) (D.w_notMem_circle' m l) hy ψ

/-- Triangles with two torsion corners have finitely many multiplicities. -/
theorem finite_setOf_triangles_ne_zero {Δ : MultiAnalyticData D} [Fact (1 ≤ (3 : ℝ≥0∞))]
    {J : Fin N → Fin N → D.PathOn} {K : D.FamilyOn} (hK : Δ.IsRegularFamily 3 J i j l K)
    (hS : HasBlockGuard D T ∅ (torsionGenerators D m i l)) {x : D.Generator i j}
    (hx : x ∈ torsionGenerators D m i j) {y : D.Generator j l}
    (hy : y ∈ torsionGenerators D m j l) (v : D.Generator i l) :
    {n | triangles m K x y v n ≠ 0}.Finite := by
  obtain ⟨-, T₀, -, hfam⟩ := hK
  by_cases hv : v ∈ torsionGenerators D m i l
  · exact finite_setOf_triangleLevelCount_ne_zero Δ hij hjl hil hfam m
      fun ψ ψ' n n' hμ hμ' hn hn' hle => HasBlockGuard.triangle_multiplicity_eq hk m hij hjl hil hT
        hj hl hy hS hv ψ ψ' n n' hμ hμ' hn hn' hle
  · refine Set.finite_empty.subset fun n hn => hv ?_
    obtain ⟨ψ, -⟩ := MinusTriangle.exists_class_of_triangleLevelCount_ne_zero hn
    exact (mem_torsionGenerators_iff hk m hij hjl hil hT hj hl hy ψ).1 hx

end Block

section Product

variable (hk : D.k = 1) (m : Fin D.k) (hij : i ≠ j) (hjl : j ≠ l) (hlo : l ≠ o) (hil : i ≠ l)
  (hjo : j ≠ o) (hio : i ≠ o)
  {Δ : MultiAnalyticData D} [Fact (1 ≤ (3 : ℝ≥0∞))] {J : Fin N → Fin N → D.PathOn}
  (pij : Δ.IsRegularPath 3 i j hij (J i j)) (pil : Δ.IsRegularPath 3 i l hil (J i l))
  (pio : Δ.IsRegularPath 3 i o hio (J i o)) (pjl : Δ.IsRegularPath 3 j l hjl (J j l))
  (pjo : Δ.IsRegularPath 3 j o hjo (J j o)) (plo : Δ.IsRegularPath 3 l o hlo (J l o))
  {K₁ K₂ K₃ K₄ : D.FamilyOn} (hK₁ : Δ.IsRegularFamily 3 J i j l K₁)
  (hK₂ : Δ.IsRegularFamily 3 J i l o K₂) (hK₃ : Δ.IsRegularFamily 3 J j l o K₃)
  (hK₄ : Δ.IsRegularFamily 3 J i j o K₄) {f : Flavour} {S' : Set (D.Generator i o)}

omit [Fact (1 ≤ (3 : ℝ≥0∞))] in
/-- Four different families are the families of a face. -/
theorem injective_vec (hij : i ≠ j) (hjl : j ≠ l) (hlo : l ≠ o) (hil : i ≠ l) (hjo : j ≠ o)
    (hio : i ≠ o) : Injective ![i, j, l, o] := by
  intro a b h
  fin_cases a <;> fin_cases b <;>
    first | rfl | exact absurd h (by assumption) | exact absurd h.symm (by assumption)

include hk pij pil pio pjl pjo plo hK₁ hK₂ hK₃ hK₄

/-- The four products of regular families are associative up to homotopy. -/
theorem exists_isAssociator_face :
    ∃ H, IsAssociator (D := D.face _ (injective_vec hij hjl hlo hil hjo hio) (by norm_num))
      (i := 0) (j := 1) (l := 2) (o := 3) m
      (fun a b => J (![i, j, l, o] a) (![i, j, l, o] b)) K₁ K₂ K₃ K₄ H :=
  exists_isAssociator (Δ.face _ (injective_vec hij hjl hlo hil hjo hio) (by norm_num)) (p := 3)
    (by norm_num) (by norm_num) hk m (fun a b h => by
      fin_cases a <;> fin_cases b <;> first
        | exact absurd h (by decide)
        | exact ⟨pij.path, pij.regular, pij.regular_reverse⟩
        | exact ⟨pil.path, pil.regular, pil.regular_reverse⟩
        | exact ⟨pio.path, pio.regular, pio.regular_reverse⟩
        | exact ⟨pjl.path, pjl.regular, pjl.regular_reverse⟩
        | exact ⟨pjo.path, pjo.regular, pjo.regular_reverse⟩
        | exact ⟨plo.path, plo.regular, plo.regular_reverse⟩)
    (by decide) (by decide) (by decide) hK₁ hK₂ hK₃ hK₄

/-- **A product of two cycles in the last corner**, between three equivalent families, gives the
composite of the maps of the two, up to homotopy. -/
theorem areHomotopicCoefficients_right (hT : IsBlock D {j, l, o}) {S : Set (D.Generator i j)}
    (hS : IsClassClosed (D.pair i j hij) S)
    (hS' : IsClassClosed (D.pair i o hio) S') (hguard : HasBlockGuard D {j, l, o} (range D.w) S')
    (hguard' : (-1 : ℤ) ∈ f.levels → HasBlockGuard D {j, l, o} ∅ S')
    (hjoin : HasBlockGuard D {j, l, o} ∅ (torsionGenerators D m j o))
    (t : D.Generator j l × ↥(Iic (0 : ℤ)) →₀ ZMod 2)
    (u : D.Generator l o × ↥(Iic (0 : ℤ)) →₀ ZMod 2)
    (ht : ∀ y ∈ t.support, y.1 ∈ torsionGenerators D m j l)
    (hu : ∀ z ∈ u.support, z.1 ∈ torsionGenerators D m l o)
    (ht₀ : ∀ y' (k : ℤ), k ≤ 0 → t.sum (fun y r => r * discs m (J j l) y.1 y' ((y.2 : ℤ) - k)) = 0)
    (hu₀ : ∀ z' (k : ℤ), k ≤ 0 →
      u.sum (fun z r => r * discs m (J l o) z.1 z' ((z.2 : ℤ) - k)) = 0) :
    AreHomotopicCoefficients f (restrictCoeff (discs m (J i j)) S S)
      (restrictCoeff (discs m (J i o)) S' S')
      (restrictCoeff (rightProduct m K₄ (levelMap (rightProduct m K₃ u) (Iic 0) t)) S S')
      (restrictCoeff (convolve (rightProduct m K₁ t) (rightProduct m K₂ u)) S S') := by
  have he := injective_vec hij hjl hlo hil hjo hio
  have h01 : (0 : Fin 4) ≠ 1 := by decide
  have h12 : (1 : Fin 4) ≠ 2 := by decide
  have h23 : (2 : Fin 4) ≠ 3 := by decide
  have h02 : (0 : Fin 4) ≠ 2 := by decide
  have h13 : (1 : Fin 4) ≠ 3 := by decide
  have h03 : (0 : Fin 4) ≠ 3 := by decide
  have him : ![i, j, l, o] '' {1, 2, 3} = {j, l, o} := by simp [image_insert_eq]
  have hTE : IsBlock (D.face _ he (by norm_num)) {1, 2, 3} :=
    IsBlock.face he (by norm_num) hT him.subset
  obtain ⟨H, hH⟩ := exists_isAssociator_face hk m hij hjl hlo hil hjo hio pij pil pio pjl pjo plo
    hK₁ hK₂ hK₃ hK₄
  have hloop : ∀ (x : D.Generator i j) (v : D.Generator i o), ∀ y ∈ t.support, ∀ z ∈ u.support,
      DifferByLoops (D := D.face _ he (by norm_num)) (i := 0) (j := 1) (l := 2) (o := 3)
        (blockDomains (D.face _ he (by norm_num)) {1, 2, 3}) x y.1 z.1 v := fun x v y hy z hz =>
    differByLoops_upper (D := D.face _ he (by norm_num)) hk m h01 h12 h23 h03 h02 h13 hTE (by simp)
      (by simp) (by simp) (ht y hy) (hu z hz)
  have hface : ∀ {W : Set D.Surface}, HasBlockGuard D {j, l, o} W S' →
      HasBlockGuard (i := 0) (j := 3) (D.face _ he (by norm_num)) {1, 2, 3} W S' := fun h =>
    HasBlockGuard.face he (by norm_num) (i := 0) (j := 3) (him.symm ▸ h)
  exact areHomotopicCoefficients_product (D := D.face _ he (by norm_num))
    (Δ := Δ.face _ he (by norm_num)) (i := 0) (j := 1) (l := 2) (o := 3) h01 h12 h23 h02 h13 h03 hH
    hK₁ hK₂ hK₃ hK₄ (respectsBlock_discs hij hS m (J i j)) (respectsBlock_discs hio hS' m (J i o)) t
    u ht₀ hu₀
    (fun y hy q => finite_setOf_cornerSum_ne_zero u (fun y z q n => triangles_of_neg hK₃ m y z q)
      fun z hz => finite_setOf_triangles_ne_zero hk m hjl hlo hjo hT (by simp) (by simp) hK₃ hjoin
        (ht y hy) (hu z hz) q)
    (fun x _ y hy z hz v hv => HasDomainGuard.hasRectangleAntichain hv (hloop x v y hy z hz)
      (hface hguard))
    fun hf x _ y hy z hz v hv => hH.finite_setOf_ne_zero (Δ.face _ he (by norm_num)) h01 h12 h23 h03
      fun R R' n n' hμ hμ' hn hn' hle => HasDomainGuard.rectangle_winding_eq
        (D := D.face _ he (by norm_num)) (i := 0) (j := 1) (l := 2) (o := 3) hv
        (hloop x v y hy z hz) hμ hμ' (hface (hguard' hf)) m hle hn hn'

/-- **A product of two cycles in the first corner**, between three equivalent families, gives the
composite of the maps of the two, up to homotopy. -/
theorem areHomotopicCoefficients_left (hT : IsBlock D {i, j, l}) {S : Set (D.Generator l o)}
    (hS : IsClassClosed (D.pair l o hlo) S)
    (hS' : IsClassClosed (D.pair i o hio) S') (hguard : HasBlockGuard D {i, j, l} (range D.w) S')
    (hguard' : (-1 : ℤ) ∈ f.levels → HasBlockGuard D {i, j, l} ∅ S')
    (hjoin : HasBlockGuard D {i, j, l} ∅ (torsionGenerators D m i l))
    (t : D.Generator i j × ↥(Iic (0 : ℤ)) →₀ ZMod 2)
    (u : D.Generator j l × ↥(Iic (0 : ℤ)) →₀ ZMod 2)
    (ht : ∀ x ∈ t.support, x.1 ∈ torsionGenerators D m i j)
    (hu : ∀ y ∈ u.support, y.1 ∈ torsionGenerators D m j l)
    (ht₀ : ∀ x' (k : ℤ), k ≤ 0 → t.sum (fun x r => r * discs m (J i j) x.1 x' ((x.2 : ℤ) - k)) = 0)
    (hu₀ : ∀ y' (k : ℤ), k ≤ 0 →
      u.sum (fun y r => r * discs m (J j l) y.1 y' ((y.2 : ℤ) - k)) = 0) :
    AreHomotopicCoefficients f (restrictCoeff (discs m (J l o)) S S)
      (restrictCoeff (discs m (J i o)) S' S')
      (restrictCoeff (leftProduct m K₂ (levelMap (leftProduct m K₁ t) (Iic 0) u)) S S')
      (restrictCoeff (convolve (leftProduct m K₃ u) (leftProduct m K₄ t)) S S') := by
  have he := injective_vec hij hjl hlo hil hjo hio
  have h01 : (0 : Fin 4) ≠ 1 := by decide
  have h12 : (1 : Fin 4) ≠ 2 := by decide
  have h23 : (2 : Fin 4) ≠ 3 := by decide
  have h02 : (0 : Fin 4) ≠ 2 := by decide
  have h13 : (1 : Fin 4) ≠ 3 := by decide
  have h03 : (0 : Fin 4) ≠ 3 := by decide
  have him : ![i, j, l, o] '' {0, 1, 2} = {i, j, l} := by simp [image_insert_eq]
  have hTE : IsBlock (D.face _ he (by norm_num)) {0, 1, 2} :=
    IsBlock.face he (by norm_num) hT him.subset
  obtain ⟨H, hH⟩ := exists_isAssociator_face hk m hij hjl hlo hil hjo hio pij pil pio pjl pjo plo
    hK₁ hK₂ hK₃ hK₄
  have hloop : ∀ (z : D.Generator l o) (v : D.Generator i o), ∀ x ∈ t.support, ∀ y ∈ u.support,
      DifferByLoops (D := D.face _ he (by norm_num)) (i := 0) (j := 1) (l := 2) (o := 3)
        (blockDomains (D.face _ he (by norm_num)) {0, 1, 2}) x.1 y.1 z v := fun z v x hx y hy =>
    differByLoops_lower (D := D.face _ he (by norm_num)) hk m h01 h12 h23 h03 h02 h13 hTE (by simp)
      (by simp) (by simp) (ht x hx) (hu y hy)
  have hface : ∀ {W : Set D.Surface}, HasBlockGuard D {i, j, l} W S' →
      HasBlockGuard (i := 0) (j := 3) (D.face _ he (by norm_num)) {0, 1, 2} W S' := fun h =>
    HasBlockGuard.face he (by norm_num) (i := 0) (j := 3) (him.symm ▸ h)
  exact areHomotopicCoefficients_product_left (D := D.face _ he (by norm_num))
    (Δ := Δ.face _ he (by norm_num)) (i := 0) (j := 1) (l := 2) (o := 3) h01 h12 h23 h02 h13 h03 hH
    hK₁ hK₂ hK₃ hK₄ (respectsBlock_discs hlo hS m (J l o)) (respectsBlock_discs hio hS' m (J i o)) t
    u ht₀ hu₀
    (fun y hy q => finite_setOf_cornerSum_ne_zero t (fun y x q n => triangles_of_neg hK₁ m x y q)
      fun x hx => finite_setOf_triangles_ne_zero hk m hij hjl hil hT (by simp) (by simp) hK₁ hjoin
        (ht x hx) (hu y hy) q)
    (fun z _ x hx y hy v hv => HasDomainGuard.hasRectangleAntichain hv (hloop z v x hx y hy)
      (hface hguard))
    fun hf z _ x hx y hy v hv => hH.finite_setOf_ne_zero (Δ.face _ he (by norm_num)) h01 h12 h23 h03
      fun R R' n n' hμ hμ' hn hn' hle => HasDomainGuard.rectangle_winding_eq
        (D := D.face _ he (by norm_num)) (i := 0) (j := 1) (l := 2) (o := 3) hv
        (hloop z v x hx y hy) hμ hμ' (hface (hguard' hf)) m hle hn hn'

end Product

end FurtherProofs.FloerNaturality

end
