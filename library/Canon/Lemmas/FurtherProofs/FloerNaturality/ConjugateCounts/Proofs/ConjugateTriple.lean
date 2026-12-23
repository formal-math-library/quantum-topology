/-
Lemmas only: the conjugates of the triangles of a regular family are counted by regular families.
-/
import Canon.Lemmas.FloerTheory.TriangleEdges.StepTriple
import Canon.Lemmas.HeegaardFloer.Conjugation.TriangleStep
import Canon.Lemmas.FurtherProofs.FloerNaturality.ConjugateCounts.Proofs.TurnedBound
import Canon.Lemmas.FurtherProofs.FloerNaturality.CyclicSymmetry.Reflection

/-!
# Conjugate triangles of a triple diagram

The conjugate of a family over the triangle agrees with the conjugate paths at the vertices only in
the limit.  Up to each bound on the multiplicity its triangles are nevertheless counted by regular
families with exactly these paths: the triangles of the given family are those of generic families
with the vertices permuted, and reflection carries these to families for the conjugate triple.

## Main results

* `FurtherProofs.FloerNaturality.isTriangleCount_conjTriangleFamily`: the counts.
-/

open Function Metric Set HeegaardFloer HeegaardFloer.Conjugation FloerAnalysis
open FloerTheory.TriangleEdges FurtherTheory.FloerNaturality
open FurtherTheory.FloerNaturality.Associativity (triangles)
open FurtherTheory.TriangleLevels (HasTriangleAntichain)
open FloerAnalysis.FlavourLevels (IsClassClosed)
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

/-- The number of triangles depends on the structures over the open disc. -/
theorem triangleLevelCount_congr {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] {d : ℕ} {a b c : Fin d → Set S}
    {K K' : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
    (h : ∀ z ∈ ball (0 : ℂ) 1, K z = K' z) (q : S) (x y v : SymmetricProductSpace S d) (n : ℤ) :
    triangleLevelCount a b c q K x y v n = triangleLevelCount a b c q K' x y v n := by
  simp only [triangleLevelCount, triangleModuli_congr h]

/-- The structures of a family over the triangle have square `-1` over the open disc. -/
theorem sq_eq_neg_of_isTriangleFamily {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] {d : ℕ} {a b c : Fin d → Set S} {B : Set S}
    {V : Set (SymmetricProductSpace S d)}
    {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}
    {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)} {T : ℝ}
    {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
    (hK : IsTriangleFamily a b c B V g Jab Jbc Jac T K) :
    ∀ z ∈ ball (0 : ℂ) 1, ∀ q w, K z q (K z q w) = -w := fun z hz =>
  (hK.2.1 z (mem_puncturedTriangle_of_mem_ball hz)).1.2.1.1 0 (left_mem_Icc.2 zero_le_one)

section Reflection

variable {S S' : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S'] [Nonempty S'] {d : ℕ} {h : S ≃ₜ S'}

/-- The conjugate family of one of square `-1` has square `-1`. -/
theorem conjTriangleFamily_sq (hh : IsAntiBiholomorphic h)
    {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
    (hK : ∀ z ∈ ball (0 : ℂ) 1, ∀ q w, K z q (K z q w) = -w) :
    ∀ z ∈ ball (0 : ℂ) 1, ∀ q w,
      conjTriangleFamily hh K z q (conjTriangleFamily hh K z q w) = -w := fun z hz =>
  conjField_sq hh (hK _ (mem_ball_zero_iff.2
    (norm_vertexShiftFun_lt (by simpa using mem_ball_zero_iff.1 hz))))

/-- **The triangles of the reflected family** are as many as those of the family. -/
theorem triangleLevelCount_reflectFamily {a b c : Fin d → Set S} {a' b' c' : Fin d → Circle → S'}
    (H : IsConjugateTriangleCurves h a b c (range ∘ c') (range ∘ b') (range ∘ a'))
    (ha : CurveFamily.IsCurveFamily a') (hb : CurveFamily.IsCurveFamily b')
    (hc : CurveFamily.IsCurveFamily c') (hcb : CurveFamily.Crosses c' b')
    (hca : CurveFamily.Crosses c' a') (hba : CurveFamily.Crosses b' a') (z : S)
    {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
    (hK : ∀ w ∈ ball (0 : ℂ) 1, ∀ q e, K w q (K w q e) = -e) (x y v : SymmetricProductSpace S d)
    (n : ℤ) :
    triangleLevelCount (range ∘ a') (range ∘ c') (range ∘ b') (h z) (reflectFamily H.anti K)
        (symHomeomorph h d v) (symHomeomorph h d y) (symHomeomorph h d x) n =
      triangleLevelCount a b c z K x y v n :=
  (triangleLevelCount_congr (fun _ hw =>
    (rotateFamily_conjTriangleFamily H.anti K (mem_ball_zero_iff.1 hw).le).symm) _ _ _ _ _).trans
    ((triangleLevelCount_rotateFamily hc hb ha hcb hca hba (conjTriangleFamily_sq H.anti hK) _
      n).trans (triangleLevelCount_eq H z hK x y v n))

end Reflection

variable {X : BasedThreeManifold} {D : AnalyticDiagram X.orientation} (τ : TripleData D)
  (hd : 0 < D.genus + 1 - 1) {i j l i' j' l' : Fin 3}
  (h₁ : ∀ k : Fin (D.genus + 1 - 1), range ((triple τ.conjugate hd).curve i' k) =
    conjugateHomeomorph D '' range ((triple τ hd).curve l k))
  (h₂ : ∀ k : Fin (D.genus + 1 - 1), range ((triple τ.conjugate hd).curve j' k) =
    conjugateHomeomorph D '' range ((triple τ hd).curve j k))
  (h₃ : ∀ k : Fin (D.genus + 1 - 1), range ((triple τ.conjugate hd).curve l' k) =
    conjugateHomeomorph D '' range ((triple τ hd).curve i k))

include h₁ h₂ h₃ in
/-- The families of a triple and of its conjugate in the opposite order. -/
theorem isConjugateTriangleCurves_triple :
    IsConjugateTriangleCurves (conjugateHomeomorph D) (range ∘ (triple τ hd).curve i)
      (range ∘ (triple τ hd).curve j) (range ∘ (triple τ hd).curve l)
      (range ∘ (triple τ.conjugate hd).curve i') (range ∘ (triple τ.conjugate hd).curve j')
      (range ∘ (triple τ.conjugate hd).curve l') where
  anti := isAntiBiholomorphic_conjugateHomeomorph D
  first := ⟨Equiv.refl _, h₁⟩
  second := ⟨Equiv.refl _, h₂⟩
  third := ⟨Equiv.refl _, h₃⟩
  isClosed_first k := ((triple τ hd).isCurveFamily_curve i).isClosed_range k
  isClosed_second k := ((triple τ hd).isCurveFamily_curve j).isClosed_range k
  isClosed_third k := ((triple τ hd).isCurveFamily_curve l).isClosed_range k
  disjoint_first := ((triple τ hd).isCurveFamily_curve i).disjoint
  disjoint_second := ((triple τ hd).isCurveFamily_curve j).disjoint
  disjoint_third := ((triple τ hd).isCurveFamily_curve l).disjoint

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤) (hij : i ≠ j) (hjl : j ≠ l)
  (hil : i ≠ l) (hij' : i' ≠ j') (hjl' : j' ≠ l') (hil' : i' ≠ l')
  {J : Fin 3 → Fin 3 → (triple τ hd).PathOn}
  (hJij : (tripleData τ hd).IsRegularPath p i j hij (J i j))
  (hJjl : (tripleData τ hd).IsRegularPath p j l hjl (J j l))
  (hJil : (tripleData τ hd).IsRegularPath p i l hil (J i l))
  {J' : Fin 3 → Fin 3 → (triple τ.conjugate hd).PathOn}
  (e₁ : J' i' j' = conjPath (isAntiBiholomorphic_conjugateHomeomorph D) (J j l))
  (e₂ : J' j' l' = conjPath (isAntiBiholomorphic_conjugateHomeomorph D) (J i j))
  (e₃ : J' i' l' = conjPath (isAntiBiholomorphic_conjugateHomeomorph D) (J i l))
  {G₁ : Set ((triple τ hd).Generator i j)} {G₂ : Set ((triple τ hd).Generator j l)}
  {G₃ : Set ((triple τ hd).Generator i l)}
  (hanti : ∀ x ∈ G₁, ∀ y ∈ G₂, ∀ v ∈ G₃, HasTriangleAntichain ∅ x y v)
  (hG₁ : IsClassClosed ((triple τ hd).pair i j hij) G₁)
  (hG₂ : IsClassClosed ((triple τ hd).pair j l hjl) G₂)
  (hG₃ : IsClassClosed ((triple τ hd).pair i l hil) G₃)
  {K : (triple τ hd).FamilyOn} (hK : (tripleData τ hd).IsRegularFamily p J i j l K)
  {G₁' : Set ((triple τ.conjugate hd).Generator i' j')}
  {G₂' : Set ((triple τ.conjugate hd).Generator j' l')}
  {G₃' : Set ((triple τ.conjugate hd).Generator i' l')}
  (k₁ : ∀ y : (triple τ hd).Generator j l, ∀ y' ∈ G₁',
    symHomeomorph (conjugateHomeomorph D) (D.genus + 1 - 1) y.1 = y'.1 → y ∈ G₂)
  (k₂ : ∀ x : (triple τ hd).Generator i j, ∀ x' ∈ G₂',
    symHomeomorph (conjugateHomeomorph D) (D.genus + 1 - 1) x.1 = x'.1 → x ∈ G₁)
  (k₃ : ∀ v : (triple τ hd).Generator i l, ∀ v' ∈ G₃',
    symHomeomorph (conjugateHomeomorph D) (D.genus + 1 - 1) v.1 = v'.1 → v ∈ G₃)

include h₁ h₂ h₃ hp hp' hij hjl hil hij' hjl' hil' hJij hJjl hJil e₁ e₂ e₃ hanti hG₁ hG₂ hG₃ hK k₁
  k₂ k₃

/-- **The conjugates of the triangles of a regular family** are, up to each multiplicity, counted by
regular families for the conjugate triple with the conjugate paths at the vertices. -/
theorem isTriangleCount_conjTriangleFamily :
    IsTriangleCount (tripleData τ.conjugate hd) p 0 J' G₁' G₂' G₃'
      (triangles 0 (conjTriangleFamily (isAntiBiholomorphic_conjugateHomeomorph D) K)) := by
  intro b
  have hh := isAntiBiholomorphic_conjugateHomeomorph D
  set H := τ.isConjugateTriple_image D.lower D.upper with hH
  have hpath : ∀ {P : (triple τ hd).PathOn}, IsNearlySymmetricPathFor SymmetricProductSpace.mk
      (tripleData τ hd).nearDiagonal (tripleData τ hd).metric P →
      IsNearlySymmetricPathFor SymmetricProductSpace.mk (tripleData τ.conjugate hd).nearDiagonal
        (tripleData τ.conjugate hd).metric (conjPath hh P) := fun hP =>
    H.isNearlySymmetricPathFor_conjPath hP
  -- regular families for the conjugate triple are generic
  have hreg : HoldsForGenericTriangleFamily (range ∘ (triple τ.conjugate hd).curve i')
      (range ∘ (triple τ.conjugate hd).curve j') (range ∘ (triple τ.conjugate hd).curve l')
      (tripleData τ.conjugate hd).marked (tripleData τ.conjugate hd).nearDiagonal
      (tripleData τ.conjugate hd).metric (J' i' j') (J' j' l') (J' i' l')
      ((tripleData τ.conjugate hd).IsRegularFamily p J' i' j' l') :=
    holdsForGeneric_isRegularFamily _ hp hp' hij' hjl' hil' (e₁ ▸ hpath hJjl.path)
      (e₂ ▸ hpath hJij.path) (e₃ ▸ hpath hJil.path)
  -- their reflections are generic for the triple with the vertices permuted
  obtain ⟨F, hF⟩ := (tripleData τ hd).exists_isNearlySymmetric
  obtain ⟨F', hF'⟩ := (tripleData τ.conjugate hd).exists_isNearlySymmetric
  have hrefl := holdsForGenericTriangleFamily_reflectFamily H.symm
    (a' := range ∘ (triple τ hd).curve l) (b' := range ∘ (triple τ hd).curve j)
    (c' := range ∘ (triple τ hd).curve i) ⟨F, hF l i⟩ ⟨F, hF i j⟩ ⟨F', hF' i' j'⟩ ⟨F', hF' j' l'⟩
    (P' := fun L => (tripleData τ.conjugate hd).IsRegularFamily p J' i' j' l' (reflectFamily hh L))
    (fun K' hK' => (reflectFamily_symm_reflectFamily hh.symm K').symm ▸ hK') hreg
  rw [e₁, e₂, e₃] at hrefl
  have hsymm : ∀ P : (triple τ hd).PathOn, conjPath H.symm.anti (conjPath hh P) = P := fun P =>
    conjPath_symm_conjPath hh P
  rw [hsymm, hsymm, hsymm] at hrefl
  obtain ⟨L, hL, hLK⟩ := exists_turnedFamily (tripleData τ hd) rfl 0 hij hjl hil hanti hp hp' hJij
    hJjl hJil hG₁ hG₂ hG₃ hK b hrefl
  refine ⟨_, hL, fun y' hy' x' hx' v' hv' n hn => ?_⟩
  -- the corners are images of corners
  have C := isConjugateTriangleCurves_triple τ hd h₁ h₂ h₃
  obtain ⟨t₁, t₂, t₃⟩ := C.image_torus_eq
  set e := symHomeomorph (conjugateHomeomorph D) (D.genus + 1 - 1)
  have hpre : ∀ {A : Set D.SymProduct} {A' : Set (conjugateDiagram D).SymProduct}
      {q : (conjugateDiagram D).SymProduct}, e '' A = A' → q ∈ A' → e.symm q ∈ A := by
    rintro A _ _ rfl ⟨q, hq, rfl⟩
    rwa [e.symm_apply_apply]
  obtain ⟨y, hy⟩ : ∃ y : (triple τ hd).Generator j l, e y.1 = y'.1 :=
    ⟨⟨e.symm y'.1, hpre t₂ y'.2.2, hpre t₁ y'.2.1⟩, e.apply_symm_apply _⟩
  obtain ⟨x, hx⟩ : ∃ x : (triple τ hd).Generator i j, e x.1 = x'.1 :=
    ⟨⟨e.symm x'.1, hpre t₃ x'.2.2, hpre t₂ x'.2.1⟩, e.apply_symm_apply _⟩
  obtain ⟨v, hv⟩ : ∃ v : (triple τ hd).Generator i l, e v.1 = v'.1 :=
    ⟨⟨e.symm v'.1, hpre t₃ v'.2.2, hpre t₁ v'.2.1⟩, e.apply_symm_apply _⟩
  have hcount := hLK x (k₂ x x' hx' hx) y (k₁ y y' hy' hy) v (k₃ v v' hv' hv) n hn
  have C' : IsConjugateTriangleCurves (conjugateHomeomorph D) (range ∘ (triple τ hd).curve l)
      (range ∘ (triple τ hd).curve i) (range ∘ (triple τ hd).curve j)
      (range ∘ (triple τ.conjugate hd).curve j') (range ∘ (triple τ.conjugate hd).curve l')
      (range ∘ (triple τ.conjugate hd).curve i') :=
    isConjugateTriangleCurves_triple τ hd h₂ h₃ h₁
  have hLsq : ∀ z ∈ ball (0 : ℂ) 1, ∀ q w, L z q (L z q w) = -w := fun z hz => by
    obtain ⟨-, T, -, hfam⟩ := hL
    rw [← reflectFamily_symm_reflectFamily hh L]
    exact conjField_sq hh.symm (sq_eq_neg_of_isTriangleFamily hfam _ (by simpa using hz))
  have r₁ := triangleLevelCount_eq C D.basepoint (sq_eq_neg_of_isTriangleFamily hK.2.choose_spec.2)
    x.1 y.1 v.1 n
  have r₂ := triangleLevelCount_reflectFamily C' ((triple τ.conjugate hd).isCurveFamily_curve i')
    ((triple τ.conjugate hd).isCurveFamily_curve l')
    ((triple τ.conjugate hd).isCurveFamily_curve j') ((triple τ.conjugate hd).transverse j' l' hjl')
    ((triple τ.conjugate hd).transverse j' i' hij'.symm)
    ((triple τ.conjugate hd).transverse l' i' hil'.symm) D.basepoint hLsq v.1 x.1 y.1 n
  have r₃ := r₂.trans (hcount.trans r₁.symm)
  rw [show symHomeomorph (conjugateHomeomorph D) (D.genus + 1 - 1) y.1 = y'.1 from hy,
    show symHomeomorph (conjugateHomeomorph D) (D.genus + 1 - 1) x.1 = x'.1 from hx,
    show symHomeomorph (conjugateHomeomorph D) (D.genus + 1 - 1) v.1 = v'.1 from hv] at r₃
  exact r₃

end FurtherProofs.FloerNaturality

end
