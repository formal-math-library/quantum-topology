/-
Lemmas only: cycles with a homogeneous image, and changes of the last family.
-/
import Canon.Lemmas.FloerTheory.ConjugationDegree.Triangle
import Canon.Lemmas.FurtherProofs.Refutations.OpenBook.Proofs.HatComposites
import Canon.Lemmas.FurtherProofs.Refutations.OpenBook.Proofs.HomogeneousImages

/-!
# Homogeneous images and related families

Triangles with a corner of two related families keep the differences of degrees, so a change to
related circles keeps homogeneous chains.  Hence a cycle whose image under the change from the
middle to the last of three families is homogeneous has a homogeneous image for every last family
that is related to the given one.

## Main results

* `FurtherProofs.OpenBook.hasDegreeDifference_of_triClass`: the degrees along two triangles.
* `FurtherProofs.OpenBook.HasHomogeneousImage.change_last`: a change of the last family.
-/

open Set HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality FurtherProofs.FloerNaturality
open FurtherProofs.ContactClass FloerTheory
open FurtherTheory.FloerNaturality.Associativity (triangles rightProduct triangles_of_neg)
open FloerAnalysis.FlavourLevels (IsClassClosed restrictCoeff)
open scoped ENNReal

noncomputable section

namespace FurtherProofs.OpenBook

variable {N : ℕ} {D : MultiDiagram N} {m : Fin D.k} {i j l o : Fin N}

/-- The generators of two related families have loops with all jumps across the first one. -/
theorem exists_loop (hk : D.k = 1)
    (h : AreEquivalentFamilies (D.w m) (D.curve j) (D.curve l)) (q : D.Generator j l)
    (p : Fin D.d → ℤ) : ∃ π : D.DiscClass q q, ∀ f,
      IsDomain (range ∘ D.curve j) (range ∘ D.curve l) π f → ∀ k t,
        (∀ i, D.curve j k (Circle.exp t) ∉ range (D.curve l i)) →
          HasJump f (D.curve j k) t (p k) := by
  have := D.isOfType.compactSpace
  have := D.d_add_one
  have := D.d_pos
  have hc := fun a => (D.isCurveFamily_curve a).continuous
  have he := fun a k => ((hc a k).isClosedEmbedding ((D.isCurveFamily_curve a).injective k)
    ).isEmbedding
  obtain ⟨r, hr⟩ := TriangleEdges.exists_combination_of_windingSpan_le
    (a := fun k => ⟨D.curve j k, hc j k⟩) (b := fun k => ⟨D.curve l k, hc l k⟩) (he j) (he l)
    (TriangleEdges.windingSpan_eq_of_areEquivalentFamilies h).le p
  obtain ⟨π, hπ⟩ := TriangleEdges.exists_loop_of_combination D.isOfType (by omega)
    (D.isCurveFamily_curve j) (D.isCurveFamily_curve l) q.2 hr
  exact ⟨π, fun g hg => (hπ g hg).1⟩

/-- **The degrees along two triangles** of index zero with torsion corners of related families. -/
theorem hasDegreeDifference_of_triClass (hk : D.k = 1) {hij : i ≠ j} {hjl : j ≠ l} {hil : i ≠ l}
    (h : AreEquivalentFamilies (D.w m) (D.curve j) (D.curve l)) {x x' : D.Generator i j}
    {y y' : D.Generator j l} {v v' : D.Generator i l} {ψ : D.TriClass x y v}
    {ψ' : D.TriClass x' y' v'} {n n' d e : ℤ}
    (hψ : IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ 0)
    (hn : IsTriangleMultiplicity (D.w m) ψ n)
    (hψ' : IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ' 0)
    (hn' : IsTriangleMultiplicity (D.w m) ψ' n') (hy : y ∈ torsionGenerators D m j l)
    (hd : (D.pair i j hij).HasDegreeDifference x x' d)
    (he : (D.pair j l hjl).HasDegreeDifference y y' e) :
    (D.pair i l hil).HasDegreeDifference v v' (d + e + 2 * (n - n')) := by
  have : Subsingleton (Fin D.k) := by rw [hk]; infer_instance
  have hsum : ∀ (μ : ℤ) (f : Fin D.k → ℤ), maslovDifference μ f = μ - 2 * f m := fun μ f => by
    rw [maslovDifference, Finset.sum_eq_single m (fun b _ hb => absurd (Subsingleton.elim b m) hb)
      fun h => absurd (Finset.mem_univ m) h]
  obtain ⟨φ, μ, w, hμ, hw, rfl⟩ := hd
  obtain ⟨π, ν, w', hν, hw', rfl⟩ := he
  have hoff := fun a k => D.w_notMem_circle' m a k
  obtain ⟨χ, μ', k, hμ', hk', e⟩ := ConjugationDegree.exists_class_third_of_torsion_second
    (D.isCurveFamily_curve i) (D.isCurveFamily_curve j) (D.isCurveFamily_curve l)
    (D.transverse i j hij) (D.transverse j l hjl) (D.transverse i l hil) (hoff i) (hoff j) (hoff l)
    x.2 y.2 v.2 v'.2 hμ (hw m) hν (hw' m) hψ hn hψ' hn' hy (exists_loop hk h y)
  have := hasDegreeDifference_of_discClass hk m hil hμ' hk'
  rw [hsum, hsum]
  rwa [e] at this

/-- Two generators of a top generator, with the difference of their degrees. -/
theorem hasDegreeDifference_of_isTopGenerator (hk : D.k = 1) (hjl : j ≠ l) {Q : D.PathOn}
    {θ : D.Generator j l × ↥(Iic (0 : ℤ)) →₀ ZMod 2}
    (hθ : IsTopGenerator (range ∘ D.curve j) (range ∘ D.curve l) (D.w m) Q θ)
    {p q : D.Generator j l × ↥(Iic (0 : ℤ))} (hp : p ∈ θ.support) (hq : q ∈ θ.support) :
    (D.pair j l hjl).HasDegreeDifference p.1 q.1 (2 * ((q.2 : ℤ) - p.2)) := by
  obtain ⟨h, M, e, hM, hh, -⟩ := hθ
  obtain ⟨hp, ep⟩ := hh p hp
  obtain ⟨hq, eq⟩ := hh q hq
  obtain ⟨φ, μ, n, hμ, hn⟩ := h p.1 q.1 hp hq
  have := hasDegreeDifference_of_discClass hk m hjl hμ hn
  have e' := hM _ _ hp hq φ μ n hμ hn
  rwa [show μ - 2 * n = 2 * ((q.2 : ℤ) - p.2) by omega] at this

/-- **The product with a top generator** of related families keeps the differences of degrees. -/
theorem hasDegreeDifference_of_rightProduct (hk : D.k = 1) {hij : i ≠ j} {hjl : j ≠ l}
    {hil : i ≠ l} (h : AreEquivalentFamilies (D.w m) (D.curve j) (D.curve l)) {K : D.FamilyOn}
    {Q : D.PathOn} {θ : D.Generator j l × ↥(Iic (0 : ℤ)) →₀ ZMod 2}
    (hθ : IsTopGenerator (range ∘ D.curve j) (range ∘ D.curve l) (D.w m) Q θ)
    {x x' : D.Generator i j} {v v' : D.Generator i l} (hv : rightProduct m K θ x v 0 ≠ 0)
    (hv' : rightProduct m K θ x' v' 0 ≠ 0) {d : ℤ}
    (hd : (D.pair i j hij).HasDegreeDifference x x' d) :
    (D.pair i l hil).HasDegreeDifference v v' d := by
  obtain ⟨p, hp, hpv⟩ := Finset.exists_ne_zero_of_sum_ne_zero hv
  obtain ⟨q, hq, hqv⟩ := Finset.exists_ne_zero_of_sum_ne_zero hv'
  obtain ⟨ψ, hψ, hn⟩ :=
    MinusTriangle.exists_class_of_triangleLevelCount_ne_zero (right_ne_zero_of_mul hpv)
  obtain ⟨ψ', hψ', hn'⟩ :=
    MinusTriangle.exists_class_of_triangleLevelCount_ne_zero (right_ne_zero_of_mul hqv)
  have := hasDegreeDifference_of_triClass (hil := hil) hk h hψ hn hψ' hn'
    (mem_torsionGenerators_of_isTopGenerator hθ p hp) hd
    (hasDegreeDifference_of_isTopGenerator hk hjl hθ hp hq)
  rwa [show d + 2 * ((q.2 : ℤ) - p.2) + 2 * (0 + (p.2 : ℤ) - (0 + (q.2 : ℤ))) = d by ring] at this

variable [Fact (1 ≤ (3 : ℝ≥0∞))] {n : ℕ} {S : Set (D.Generator i j)}

variable (D m i j l n S) in
/-- For some data and regular paths a triangle map of three families has a homogeneous image. -/
def HasHomogeneousTriple : Prop :=
  ∃ (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l) (Δ : MultiAnalyticData D) (P R : D.PathOn)
    (φ : (S × Flavour.hat.levels →₀ ZMod 2) →ₗ[ZMod 2]
      (↥(univ : Set (D.Generator i l)) × Flavour.hat.levels →₀ ZMod 2)),
    Δ.IsRegularPath 3 i j hij P ∧ Δ.IsRegularPath 3 i l hil R ∧ IsUpperMap Δ m .hat hjl P R φ ∧
      HasHomogeneousImage hij hil m n P R φ

/-- **A change of the last family** to a related one. -/
theorem HasHomogeneousTriple.change_last (h : HasHomogeneousTriple D m i j l n S) (hk : D.k = 1)
    (hD : D.IsAdmissible) (hS : ∀ hij : i ≠ j, IsClassClosed (D.pair i j hij) S) (hio : i ≠ o)
    (hjo : j ≠ o) (hlo : l ≠ o) (hlo' : AreEquivalentFamilies (D.w m) (D.curve l) (D.curve o))
    (hone : HasOneTorsionClass D m j o) : HasHomogeneousTriple D m i j o n S := by
  obtain ⟨hij, hjl, hil, Δ, P, R, φ, hP, hR, hφ, x, v, hx, hv, w, hw⟩ := h
  have H : IsSideSetting D m .minus {j} {l, o} (torsionGenerators D m) :=
    isSideSetting_torsionGenerators hk hD
      (by rintro _ rfl _ (rfl | rfl); exacts [hjl, hjo])
      (by rintro _ rfl _ rfl; exact .refl)
      (by
        rintro _ (rfl | rfl) _ (rfl | rfl)
        exacts [.refl, hlo', areEquivalentFamilies_curve_symm hlo', .refl])
  have hl : l ∈ ({l, o} : Set (Fin N)) := .inl rfl
  have ho : o ∈ ({l, o} : Set (Fin N)) := .inr rfl
  obtain ⟨V, hV⟩ := exists_regularPath Δ hio
  obtain ⟨C, hC⟩ := exists_regularPath Δ hlo
  obtain ⟨u, hu⟩ := H.upper.exists_isTopGenerator hk hlo hl ho hC
  obtain ⟨K, hK⟩ := exists_trianglePaths hR hC hV
  obtain ⟨Q, θ, -, hQ, hθ, -⟩ := id hφ
  obtain ⟨_, _, B, _, _, _, -, -, hB, -, -, -, ht⟩ :=
    (H.halfUpper rfl).hasTopProduct_upper hl ho hjl hlo hjo hone hQ hθ
  obtain ⟨L, hL⟩ := exists_trianglePaths hP hB hV
  have h₁ := isUpperMap_rightProduct (m := m) (f := .hat) (S₁ := (univ : Set (D.Generator i l)))
    (S₃ := (univ : Set (D.Generator i o))) hil hlo hK
    (by rwa [trianglePaths_snd _ _ _ hil]) (by rwa [trianglePaths_snd _ _ _ hil])
  rw [trianglePaths_fst _ _ _ hlo, trianglePaths_top] at h₁
  have h₂ := isUpperMap_rightProduct (m := m) (f := .hat) (S₁ := S)
    (S₃ := (univ : Set (D.Generator i o))) hij hjo hL
    (by rwa [trianglePaths_snd _ _ _ hij]) (by rwa [trianglePaths_snd _ _ _ hij])
  rw [trianglePaths_fst _ _ _ hjo, trianglePaths_top] at h₂
  have hf : (-1 : ℤ) ∉ Flavour.hat.levels := fun h =>
    absurd (show (-1 : ℤ) = 0 from h) (by norm_num)
  have hU : IsClassClosed (D.pair i l hil) univ := fun _ _ _ => iff_of_true trivial trivial
  obtain ⟨h₃, -⟩ :=
    h₁.areHomotopicAt (isProductSetting_of_isAdmissible hk hD m hil hlo hio hU hf) hR hV h₁
  generalize hF : levelMap (restrictCoeff (rightProduct m K u) (univ : Set (D.Generator i l))
    (univ : Set (D.Generator i o))) Flavour.hat.levels = F at h₁ h₃
  have hc : IsHomogeneousChain (D.pair i o hio) n (F v) := hF ▸ hv.levelMap
    fun y z y' z' hy hy' d hd =>
      hasDegreeDifference_of_rightProduct (hjl := hlo) hk hlo' hu hy hy' hd
  exact ⟨hij, hjo, hio, Δ, P, V, _, hP, hV, h₂, .of_areHomotopicAt ⟨x, F v, hx, hc, F w,
    (LinearMap.congr_fun h₃.2 w).symm.trans ((congrArg F hw).trans (map_sub F _ _))⟩
    (comp_upper_of_isAdmissible hf hk hD (hS hij) hlo' hone hP hR hV hφ h₁ h₂)⟩

end FurtherProofs.OpenBook

end

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
