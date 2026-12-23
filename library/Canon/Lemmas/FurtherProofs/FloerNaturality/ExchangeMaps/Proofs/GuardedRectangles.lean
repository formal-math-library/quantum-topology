/-
Lemmas only: products of cycles in the corners for families with different spans.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.ExchangeMaps.Proofs.GuardedTriangles
import Canon.Lemmas.FurtherProofs.FloerNaturality.TopMaps.Proofs.Commutation

/-!
# Products in the corners for families with different spans

Let two corners of the rectangles of four families be torsion generators, and let the windings along
the inner families that come from the others be windings along the other family of such a corner.
With guards at the last corner the products of two cycles in these corners are associative up to
homotopy (Ozsváth and Szabó, *Holomorphic disks and topological invariants for closed
three-manifolds*, Theorem 8.16).

## Main results

* `FurtherProofs.FloerNaturality.areHomotopicCoefficients_right_of_span`,
  `FurtherProofs.FloerNaturality.areHomotopicCoefficients_left_of_span`,
  `FurtherProofs.FloerNaturality.areHomotopicCoefficients_outer_of_span`: the three cases.
-/

open Set HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis FurtherTheory.FloerNaturality
open FurtherTheory.FloerNaturality.Associativity
open FloerTheory.TriangleEdges
open FloerAnalysis.FlavourLevels (convolve restrictCoeff RespectsBlock IsClassClosed)
open scoped ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {N : ℕ} {D : MultiDiagram N} {i j l o : Fin N} {f : Flavour}

/-- Triangles between sets with antichains of domains have finitely many multiplicities when their
last corner lies in the last set. -/
theorem finite_triangles_of_isProductSetting {Δ : MultiAnalyticData D} [Fact (1 ≤ (3 : ℝ≥0∞))]
    {m : Fin D.k} {f₁ f₂ : Flavour} {S₁ : Set (D.Generator i j)} {S₂ : Set (D.Generator j l)}
    {S₃ : Set (D.Generator i l)} (H : IsProductSetting D m f₁ f₂ f S₁ S₂ S₃)
    (hf : (-1 : ℤ) ∈ f.levels) {J : Fin N → Fin N → D.PathOn} {K : D.FamilyOn}
    (hK : Δ.IsRegularFamily 3 J i j l K) {x : D.Generator i j} {y : D.Generator j l} (hx : x ∈ S₁)
    (hy : y ∈ S₂) (hS : ∀ v, Nonempty (D.TriClass x y v) → v ∈ S₃) (v : D.Generator i l) :
    {n | triangles m K x y v n ≠ 0}.Finite := by
  obtain ⟨-, T, -, hT⟩ := hK
  by_cases hv : v ∈ S₃
  · exact (H.finite hf 0 x hx y hy v hv).subset fun n hn => exists_class_of_triangles_ne_zero hT hn
  · refine Set.finite_empty.subset fun n hn => hv ?_
    obtain ⟨ψ, -⟩ := MinusTriangle.exists_class_of_triangleLevelCount_ne_zero hn
    exact hS v ⟨ψ⟩

variable (hk : D.k = 1) (m : Fin D.k) (hij : i ≠ j) (hjl : j ≠ l) (hlo : l ≠ o) (hil : i ≠ l)
  (hjo : j ≠ o) (hio : i ≠ o)
  {Δ : MultiAnalyticData D} [Fact (1 ≤ (3 : ℝ≥0∞))] {J : Fin N → Fin N → D.PathOn}
  (pij : Δ.IsRegularPath 3 i j hij (J i j)) (pil : Δ.IsRegularPath 3 i l hil (J i l))
  (pio : Δ.IsRegularPath 3 i o hio (J i o)) (pjl : Δ.IsRegularPath 3 j l hjl (J j l))
  (pjo : Δ.IsRegularPath 3 j o hjo (J j o)) (plo : Δ.IsRegularPath 3 l o hlo (J l o))
  {K₁ K₂ K₃ K₄ : D.FamilyOn} (hK₁ : Δ.IsRegularFamily 3 J i j l K₁)
  (hK₂ : Δ.IsRegularFamily 3 J i l o K₂) (hK₃ : Δ.IsRegularFamily 3 J j l o K₃)
  (hK₄ : Δ.IsRegularFamily 3 J i j o K₄) {S' : Set (D.Generator i o)}

include hk pij pil pio pjl pjo plo hK₁ hK₂ hK₃ hK₄

/-- **Two cycles in the last corners.** -/
theorem areHomotopicCoefficients_right_of_span
    (h₁ : familySpan D j ⊓ (familySpan D l ⊔ (familySpan D i ⊔ familySpan D o)) ≤ familySpan D l)
    (h₂ : familySpan D l ⊓ (familySpan D i ⊔ familySpan D o) ≤ familySpan D o)
    {S : Set (D.Generator i j)} (hS : IsClassClosed (D.pair i j hij) S)
    (hS' : IsClassClosed (D.pair i o hio) S')
    (hguard : HasDomainGuard D (blockDomains D {j, l} ⊔ blockDomains D {l, o}) (range D.w) S')
    (hguard' : (-1 : ℤ) ∈ f.levels →
      HasDomainGuard D (blockDomains D {j, l} ⊔ blockDomains D {l, o}) ∅ S')
    (hfin : ∀ y ∈ torsionGenerators D m j l, ∀ z ∈ torsionGenerators D m l o, ∀ q,
      {n | triangles m K₃ y z q n ≠ 0}.Finite)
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
  have hT₁ : ∀ a ∈ ({1, 2} : Set (Fin 4)), ![i, j, l, o] a ∈ ({j, l} : Set (Fin N)) := by
    rintro a (rfl | rfl) <;> simp
  have hT₂ : ∀ a ∈ ({2, 3} : Set (Fin 4)), ![i, j, l, o] a ∈ ({l, o} : Set (Fin N)) := by
    rintro a (rfl | rfl) <;> simp
  obtain ⟨H, hH⟩ := exists_isAssociator_face hk m hij hjl hlo hil hjo hio pij pil pio pjl pjo plo
    hK₁ hK₂ hK₃ hK₄
  have hloop : ∀ (x : D.Generator i j) (v : D.Generator i o), ∀ y ∈ t.support, ∀ z ∈ u.support,
      DifferByLoops (D := D.face _ he (by norm_num)) (i := 0) (j := 1) (l := 2) (o := 3)
        (blockDomains (D.face _ he (by norm_num)) {1, 2} ⊔
          blockDomains (D.face _ he (by norm_num)) {2, 3}) x y.1 z.1 v := fun x v y hy z hz =>
    differByLoops_of_span_upper (D := D.face _ he (by norm_num)) hk m h01 h12 h23 h03 h02 h13
      le_sup_left le_sup_right (ht y hy) (hu z hz) h₁ h₂
  exact areHomotopicCoefficients_product (D := D.face _ he (by norm_num))
    (Δ := Δ.face _ he (by norm_num)) (i := 0) (j := 1) (l := 2) (o := 3) h01 h12 h23 h02 h13 h03 hH
    hK₁ hK₂ hK₃ hK₄ (respectsBlock_discs hij hS m (J i j)) (respectsBlock_discs hio hS' m (J i o)) t
    u ht₀ hu₀
    (fun y hy q => finite_setOf_cornerSum_ne_zero u (fun y z q n => triangles_of_neg hK₃ m y z q)
      fun z hz => hfin _ (ht y hy) _ (hu z hz) q)
    (fun x _ y hy z hz v hv => HasDomainGuard.hasRectangleAntichain hv (hloop x v y hy z hz)
      (hasDomainGuard_face he (by norm_num) hT₁ hT₂ (i := 0) (j := 3) hguard))
    fun hf x _ y hy z hz v hv => hH.finite_setOf_ne_zero (Δ.face _ he (by norm_num)) h01 h12 h23 h03
      fun R R' n n' hμ hμ' hn hn' hle => HasDomainGuard.rectangle_winding_eq
        (D := D.face _ he (by norm_num)) (i := 0) (j := 1) (l := 2) (o := 3) hv
        (hloop x v y hy z hz) hμ hμ'
        (hasDomainGuard_face he (by norm_num) hT₁ hT₂ (i := 0) (j := 3) (hguard' hf)) m hle hn hn'

/-- **Two cycles in the first corners.** -/
theorem areHomotopicCoefficients_left_of_span
    (h₁ : familySpan D l ⊓ (familySpan D j ⊔ (familySpan D i ⊔ familySpan D o)) ≤ familySpan D j)
    (h₂ : familySpan D j ⊓ (familySpan D i ⊔ familySpan D o) ≤ familySpan D i)
    {S : Set (D.Generator l o)} (hS : IsClassClosed (D.pair l o hlo) S)
    (hS' : IsClassClosed (D.pair i o hio) S')
    (hguard : HasDomainGuard D (blockDomains D {i, j} ⊔ blockDomains D {j, l}) (range D.w) S')
    (hguard' : (-1 : ℤ) ∈ f.levels →
      HasDomainGuard D (blockDomains D {i, j} ⊔ blockDomains D {j, l}) ∅ S')
    (hfin : ∀ x ∈ torsionGenerators D m i j, ∀ y ∈ torsionGenerators D m j l, ∀ q,
      {n | triangles m K₁ x y q n ≠ 0}.Finite)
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
  have hT₁ : ∀ a ∈ ({0, 1} : Set (Fin 4)), ![i, j, l, o] a ∈ ({i, j} : Set (Fin N)) := by
    rintro a (rfl | rfl) <;> simp
  have hT₂ : ∀ a ∈ ({1, 2} : Set (Fin 4)), ![i, j, l, o] a ∈ ({j, l} : Set (Fin N)) := by
    rintro a (rfl | rfl) <;> simp
  obtain ⟨H, hH⟩ := exists_isAssociator_face hk m hij hjl hlo hil hjo hio pij pil pio pjl pjo plo
    hK₁ hK₂ hK₃ hK₄
  have hloop : ∀ (z : D.Generator l o) (v : D.Generator i o), ∀ x ∈ t.support, ∀ y ∈ u.support,
      DifferByLoops (D := D.face _ he (by norm_num)) (i := 0) (j := 1) (l := 2) (o := 3)
        (blockDomains (D.face _ he (by norm_num)) {0, 1} ⊔
          blockDomains (D.face _ he (by norm_num)) {1, 2}) x.1 y.1 z v := fun z v x hx y hy =>
    differByLoops_of_span_lower (D := D.face _ he (by norm_num)) hk m h01 h12 h23 h03 h02 h13
      le_sup_left le_sup_right (ht x hx) (hu y hy) h₁ h₂
  exact areHomotopicCoefficients_product_left (D := D.face _ he (by norm_num))
    (Δ := Δ.face _ he (by norm_num)) (i := 0) (j := 1) (l := 2) (o := 3) h01 h12 h23 h02 h13 h03 hH
    hK₁ hK₂ hK₃ hK₄ (respectsBlock_discs hlo hS m (J l o)) (respectsBlock_discs hio hS' m (J i o)) t
    u ht₀ hu₀
    (fun y hy q => finite_setOf_cornerSum_ne_zero t (fun y x q n => triangles_of_neg hK₁ m x y q)
      fun x hx => hfin _ (ht x hx) _ (hu y hy) q)
    (fun z _ x hx y hy v hv => HasDomainGuard.hasRectangleAntichain hv (hloop z v x hx y hy)
      (hasDomainGuard_face he (by norm_num) hT₁ hT₂ (i := 0) (j := 3) hguard))
    fun hf z _ x hx y hy v hv => hH.finite_setOf_ne_zero (Δ.face _ he (by norm_num)) h01 h12 h23 h03
      fun R R' n n' hμ hμ' hn hn' hle => HasDomainGuard.rectangle_winding_eq
        (D := D.face _ he (by norm_num)) (i := 0) (j := 1) (l := 2) (o := 3) hv
        (hloop z v x hx y hy) hμ hμ'
        (hasDomainGuard_face he (by norm_num) hT₁ hT₂ (i := 0) (j := 3) (hguard' hf)) m hle hn hn'

/-- **Cycles in the first and in the last corner.** -/
theorem areHomotopicCoefficients_outer_of_span
    (h₁ : familySpan D j ⊓ (familySpan D l ⊔ (familySpan D i ⊔ familySpan D o)) ≤ familySpan D i)
    (h₂ : familySpan D l ⊓ (familySpan D i ⊔ familySpan D o) ≤ familySpan D o)
    {S : Set (D.Generator j l)} (hS : IsClassClosed (D.pair j l hjl) S)
    (hS' : IsClassClosed (D.pair i o hio) S')
    (hguard : HasDomainGuard D (blockDomains D {i, j} ⊔ blockDomains D {l, o}) (range D.w) S')
    (hguard' : (-1 : ℤ) ∈ f.levels →
      HasDomainGuard D (blockDomains D {i, j} ⊔ blockDomains D {l, o}) ∅ S')
    (t : D.Generator i j × ↥(Iic (0 : ℤ)) →₀ ZMod 2)
    (u : D.Generator l o × ↥(Iic (0 : ℤ)) →₀ ZMod 2)
    (ht : ∀ x ∈ t.support, x.1 ∈ torsionGenerators D m i j)
    (hu : ∀ z ∈ u.support, z.1 ∈ torsionGenerators D m l o)
    (ht₀ : ∀ x' (k : ℤ), k ≤ 0 → t.sum (fun x r => r * discs m (J i j) x.1 x' ((x.2 : ℤ) - k)) = 0)
    (hu₀ : ∀ z' (k : ℤ), k ≤ 0 →
      u.sum (fun z r => r * discs m (J l o) z.1 z' ((z.2 : ℤ) - k)) = 0) :
    AreHomotopicCoefficients f (restrictCoeff (discs m (J j l)) S S)
      (restrictCoeff (discs m (J i o)) S' S')
      (restrictCoeff (convolve (leftProduct m K₁ t) (rightProduct m K₂ u)) S S')
      (restrictCoeff (convolve (rightProduct m K₃ u) (leftProduct m K₄ t)) S S') := by
  have he := injective_vec hij hjl hlo hil hjo hio
  have h01 : (0 : Fin 4) ≠ 1 := by decide
  have h12 : (1 : Fin 4) ≠ 2 := by decide
  have h23 : (2 : Fin 4) ≠ 3 := by decide
  have h02 : (0 : Fin 4) ≠ 2 := by decide
  have h13 : (1 : Fin 4) ≠ 3 := by decide
  have h03 : (0 : Fin 4) ≠ 3 := by decide
  have hT₁ : ∀ a ∈ ({0, 1} : Set (Fin 4)), ![i, j, l, o] a ∈ ({i, j} : Set (Fin N)) := by
    rintro a (rfl | rfl) <;> simp
  have hT₂ : ∀ a ∈ ({2, 3} : Set (Fin 4)), ![i, j, l, o] a ∈ ({l, o} : Set (Fin N)) := by
    rintro a (rfl | rfl) <;> simp
  obtain ⟨H, hH⟩ := exists_isAssociator_face hk m hij hjl hlo hil hjo hio pij pil pio pjl pjo plo
    hK₁ hK₂ hK₃ hK₄
  have hloop : ∀ (y : D.Generator j l) (v : D.Generator i o), ∀ x ∈ t.support, ∀ z ∈ u.support,
      DifferByLoops (D := D.face _ he (by norm_num)) (i := 0) (j := 1) (l := 2) (o := 3)
        (blockDomains (D.face _ he (by norm_num)) {0, 1} ⊔
          blockDomains (D.face _ he (by norm_num)) {2, 3}) x.1 y z.1 v := fun y v x hx z hz =>
    differByLoops_of_span_outer (D := D.face _ he (by norm_num)) hk m h01 h12 h23 h03 h02 h13
      le_sup_left le_sup_right (ht x hx) (hu z hz) h₁ h₂
  exact areHomotopicCoefficients_outer (D := D.face _ he (by norm_num))
    (Δ := Δ.face _ he (by norm_num)) (i := 0) (j := 1) (l := 2) (o := 3) h01 h12 h23 h02 h13 h03
    hH hK₁ hK₂ hK₃ hK₄ (respectsBlock_discs hjl hS m (J j l))
    (respectsBlock_discs hio hS' m (J i o)) t u ht₀ hu₀
    (fun y _ x hx z hz v hv => HasDomainGuard.hasRectangleAntichain hv (hloop y v x hx z hz)
      (hasDomainGuard_face he (by norm_num) hT₁ hT₂ (i := 0) (j := 3) hguard))
    fun hf y _ x hx z hz v hv => hH.finite_setOf_ne_zero (Δ.face _ he (by norm_num)) h01 h12 h23 h03
      fun R R' n n' hμ hμ' hn hn' hle => HasDomainGuard.rectangle_winding_eq
        (D := D.face _ he (by norm_num)) (i := 0) (j := 1) (l := 2) (o := 3) hv
        (hloop y v x hx z hz) hμ hμ'
        (hasDomainGuard_face he (by norm_num) hT₁ hT₂ (i := 0) (j := 3) (hguard' hf)) m hle hn hn'

end FurtherProofs.FloerNaturality
