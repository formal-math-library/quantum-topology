/-
Products of cycles over the triangles of regular families.
-/
import Canon.Lemmas.FloerAnalysis.HAT.FiniteClasses
import Canon.Lemmas.FloerAnalysis.TRI.Proofs.HomotopyEndsRegular
import Canon.Lemmas.FloerAnalysis.TRI.Proofs.RectangleEndsAssembly

/-!
# Products over regular families

On an admissible multi-diagram the hat triangle map of every regular family, for any regular paths
at the vertices, obeys the rule of Leibniz.  On cycles it does not depend on the family and is
associative, up to boundaries (Ozsváth and Szabó, *Holomorphic disks and topological invariants for
closed three-manifolds*, Theorem 8.12, Proposition 8.13 and Theorem 8.16).  Theorems for generic
paths and families are stated elsewhere; here no choice is generic.

## Main results

* `FurtherTheory.FloerNaturality.isGoodPath_of_isRegularPath`: regular paths are good.
* `FurtherTheory.FloerNaturality.hatDifferential_triangleMap`: the rule of Leibniz.
* `FurtherTheory.FloerNaturality.triangleMap_sub_mem_range`: independence of the family.
* `FurtherTheory.FloerNaturality.triangleMap_assoc_mem_range`: associativity.
-/

open Set HeegaardFloer FloerAnalysis
open scoped Manifold ENNReal TensorProduct

noncomputable section

namespace FurtherTheory.FloerNaturality

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {p : ℝ≥0∞} [Fact (1 ≤ p)]

omit Δ in
/-- Without points zero levels are compatible. -/
theorem isLevelSystem_empty (D : MultiDiagram N) : D.IsLevelSystem ∅ fun _ _ _ => 0 :=
  ⟨fun i j _ x y φ _ m _ => by simp, fun i j l _ _ x y v ψ _ m _ => by simp⟩

/-- **Regular paths are good** at the vertices of an admissible pair. -/
theorem isGoodPath_of_isRegularPath (hp : 2 < p) (hp' : p ≠ ⊤) {i j : Fin N} (hij : i ≠ j)
    (hadm : (D.pair i j hij).IsAdmissible) {P : D.PathOn} (h : Δ.IsRegularPath p i j hij P) :
    Δ.IsGoodPath p i j hij P := by
  set A := Δ.pairData i j hij
  have hJ : A.IsPath P := h.path
  have hT := TR.moduli_of_regular hp hp' (TR.hasDiscIndex_of_smooth hp hp' (TR.hasSmoothDiscs A))
    (TR.hasSmoothDiscs A) (J := ⟨P, hJ⟩) (h.regular hJ)
  refine ⟨h, MultiDiagram.hasPositiveDiscs_of_transversality fun p q φ => ?_, fun p q => ?_⟩
  · obtain ⟨μ, hμ, hem, -⟩ := hT p q φ
    exact ⟨μ, (hμ μ).2 rfl, hem⟩
  · let T := {φ : D.DiscClass p q | IsWFree (range ∘ D.curve i) (range ∘ D.curve j) D.w φ ∧
      IsMaslovIndex (range ∘ D.curve i) (range ∘ D.curve j) φ 1 ∧
      (unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) P (torus (range ∘ D.curve i))
        (torus (range ∘ D.curve j)) p.1 q.1 φ).Nonempty}
    have : Finite T := (finite_classes_with_disc A.toNearlySymmetricData hJ hadm (x := p.1)
      (y := q.1) 1 fun M => finite_bounded_classes A hJ p q 1 M).to_subtype
    have : ∀ φ : T, Finite ↥(unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) P
        (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j)) p.1 q.1 φ.1) :=
      fun φ => (A.finite_unparametrizedModuli_of_transversality hJ
        (fun x y ψ _ => hT x y ψ) φ.2.1 φ.2.2.1).to_subtype
    refine Finite.of_injective (β := Σ φ : T, ↥(unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) P
        (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j)) p.1 q.1 φ.1))
      (fun r => ⟨⟨r.1.1, r.1.2.1, r.1.2.2, r.2.1, r.2.2⟩, r.2⟩) ?_
    rintro ⟨⟨φ, hφ⟩, u⟩ ⟨⟨φ', hφ'⟩, u'⟩ h
    obtain ⟨h₁, h₂⟩ := Sigma.mk.inj_iff.1 h
    obtain rfl : φ = φ' := congrArg Subtype.val h₁
    exact congrArg _ (eq_of_heq h₂)

variable (hp : 2 < p) (hp' : p ≠ ⊤) (hadm : D.IsAdmissible) {J : Fin N → Fin N → D.PathOn}
  (hJ : ∀ i j (h : i < j), Δ.IsRegularPath p i j h.ne (J i j)) {i j l o : Fin N} (hij : i < j)
  (hjl : j < l) (hlo : l < o) {K K' K₂ K₃ K₄ : D.FamilyOn} (hK : Δ.IsRegularFamily p J i j l K)
  (hK' : Δ.IsRegularFamily p J i j l K') (hK₂ : Δ.IsRegularFamily p J i l o K₂)
  (hK₃ : Δ.IsRegularFamily p J j l o K₃) (hK₄ : Δ.IsRegularFamily p J i j o K₄)

include hp hp' hadm hJ

/-- Counted discs of a regular path are finitely many. -/
theorem finite_discPoints_of_isRegularPath (h : i < j) (x y : D.Generator i j) :
    Finite (D.DiscPoints (J i j) (i := i) (j := j) x y) :=
  (isGoodPath_of_isRegularPath Δ hp hp' h.ne (hadm.pair h.ne) (hJ i j h)).finite x y

include hij hjl hK

/-- The breakings of a regular family are evenly many. -/
theorem hasEvenBreakings_of_isRegularFamily : MultiAnalyticData.HasEvenBreakings J i j l K := by
  have hil := hij.trans hjl
  have hg : ∀ a b (h : a < b), Δ.IsGoodPath p a b h.ne (J a b) := fun a b h =>
    isGoodPath_of_isRegularPath Δ hp hp' h.ne (hadm.pair h.ne) (hJ a b h)
  exact Δ.hasEvenBreakings_of_regular hij.ne hjl.ne hil.ne hp hp'
    (fun T _ => Δ.hasTriangleFredholm hij.ne hjl.ne hil.ne (hJ i j hij).path (hJ j l hjl).path
      (hJ i l hil).path hp hp' T)
    (fun T _ => Δ.hasTriangleFredholmIndex hij.ne hjl.ne hil.ne (hJ i j hij).path (hJ j l hjl).path
      (hJ i l hil).path hp hp' T) hK (hg i j hij) (hg j l hjl) (hg i l hil)

/-- Counted triangles of a regular family are finitely many. -/
theorem finite_trianglePoints_of_isRegularFamily (x : D.Generator i j) (y : D.Generator j l)
    (v : D.Generator i l) :
    Finite (D.TrianglePoints (fun _ _ _ _ => True) 0 (D.ModuliPoints K) x y v) := by
  obtain ⟨-, T, -, hfam⟩ := id hK
  exact MultiAnalyticData.finite_moduliPoints hadm hij.ne hjl.ne (hij.trans hjl).ne (hJ i j hij).path
    (hJ j l hjl).path (hJ i l (hij.trans hjl)).path hfam
    (hasEvenBreakings_of_isRegularFamily Δ hp hp' hadm hJ hij hjl hK) x y v

/-- **The rule of Leibniz.** -/
theorem hatDifferential_triangleMap (s : D.Generator i j →₀ ZMod 2)
    (t : D.Generator j l →₀ ZMod 2) :
    (D.pair i l (hij.trans hjl).ne).hatDifferential (J i l)
        (triangleMap (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) D.w K (s ⊗ₜ t)) =
      triangleMap (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) D.w K
          ((D.pair i j hij.ne).hatDifferential (J i j) s ⊗ₜ t) +
        triangleMap (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) D.w K
          (s ⊗ₜ (D.pair j l hjl.ne).hatDifferential (J j l) t) := by
  have := finite_trianglePoints_of_isRegularFamily Δ hp hp' hadm hJ hij hjl hK
  have := finite_discPoints_of_isRegularPath Δ hp hp' hadm hJ hij
  have := finite_discPoints_of_isRegularPath Δ hp hp' hadm hJ hjl
  have := finite_discPoints_of_isRegularPath Δ hp hp' hadm hJ (hij.trans hjl)
  have h := LinearMap.congr_fun (D.chainMap_of_ends hij.ne hjl.ne (hij.trans hjl).ne
    D.isSpliceInvariant_true (Jij := J i j) (Jjl := J j l) (Jil := J i l)
    (D.triangleMap_eq_natCard K hij.ne hjl.ne (hij.trans hjl).ne) fun x y v k hw hμ _ =>
      (hasEvenBreakings_of_isRegularFamily Δ hp hp' hadm hJ hij hjl hK).2 x y v k hw hμ) (s ⊗ₜ t)
  simpa [tensorDifferential] using h

include hK' in
/-- **Independence of the family**, on cycles. -/
theorem triangleMap_sub_mem_range {s : D.Generator i j →₀ ZMod 2} {t : D.Generator j l →₀ ZMod 2}
    (hs : (D.pair i j hij.ne).hatDifferential (J i j) s = 0)
    (ht : (D.pair j l hjl.ne).hatDifferential (J j l) t = 0) :
    triangleMap (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) D.w K (s ⊗ₜ t) -
        triangleMap (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) D.w K' (s ⊗ₜ t) ∈
      LinearMap.range ((D.pair i l (hij.trans hjl).ne).hatDifferential (J i l)) := by
  have hil := hij.trans hjl
  have hg : ∀ a b (h : a < b), Δ.IsGoodPath p a b h.ne (J a b) := fun a b h =>
    isGoodPath_of_isRegularPath Δ hp hp' h.ne (hadm.pair h.ne) (hJ a b h)
  have := finite_trianglePoints_of_isRegularFamily Δ hp hp' hadm hJ hij hjl hK
  have := finite_trianglePoints_of_isRegularFamily Δ hp hp' hadm hJ hij hjl hK'
  have := finite_discPoints_of_isRegularPath Δ hp hp' hadm hJ hij
  have := finite_discPoints_of_isRegularPath Δ hp hp' hadm hJ hjl
  have := finite_discPoints_of_isRegularPath Δ hp hp' hadm hJ hil
  obtain ⟨M, hM, hpos, heven⟩ := Δ.hasEvenHomotopyEnds_of_regular hij.ne hjl.ne hil.ne hp hp'
    (hg i j hij) (hg j l hjl) (hg i l hil)
    (fun T _ => Δ.hasTriangleFredholm hij.ne hjl.ne hil.ne (hJ i j hij).path (hJ j l hjl).path
      (hJ i l hil).path hp hp' T)
    (fun T _ => Δ.hasTriangleFredholmIndex hij.ne hjl.ne hil.ne (hJ i j hij).path (hJ j l hjl).path
      (hJ i l hil).path hp hp' T) hK hK' hadm
  obtain ⟨h, -, he⟩ := Δ.areFilteredHomotopic_of_homotopyEnds (z := ∅) (by simp)
    (isLevelSystem_empty D) hij hjl D.isSpliceInvariant_true
    (D.triangleMap_eq_natCard K hij.ne hjl.ne hil.ne)
    (D.triangleMap_eq_natCard K' hij.ne hjl.ne hil.ne) (fun x y v ψ hψ => hpos x y v ψ hψ)
    fun x y v k hw hμ _ => heven x y v k hw hμ
  refine ⟨h (s ⊗ₜ t), ?_⟩
  have := LinearMap.congr_fun he (s ⊗ₜ t)
  simpa [tensorDifferential, hs, ht] using this.symm

omit hK

include hlo hK hK₂ hK₃ hK₄ in
/-- **Associativity**, on cycles. -/
theorem triangleMap_assoc_mem_range {s : D.Generator i j →₀ ZMod 2}
    {t : D.Generator j l →₀ ZMod 2} {r : D.Generator l o →₀ ZMod 2}
    (hs : (D.pair i j hij.ne).hatDifferential (J i j) s = 0)
    (ht : (D.pair j l hjl.ne).hatDifferential (J j l) t = 0)
    (hr : (D.pair l o hlo.ne).hatDifferential (J l o) r = 0) :
    triangleMap (range ∘ D.curve i) (range ∘ D.curve l) (range ∘ D.curve o) D.w K₂
          (triangleMap (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) D.w K (s ⊗ₜ t)
            ⊗ₜ r) -
        triangleMap (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve o) D.w K₄
          (s ⊗ₜ triangleMap (range ∘ D.curve j) (range ∘ D.curve l) (range ∘ D.curve o) D.w K₃
            (t ⊗ₜ r)) ∈
      LinearMap.range
        ((D.pair i o ((hij.trans hjl).trans hlo).ne).hatDifferential (J i o)) := by
  have hil := hij.trans hjl
  have hjo := hjl.trans hlo
  have hio := hil.trans hlo
  have hg : ∀ a b (h : a < b), Δ.IsGoodPath p a b h.ne (J a b) := fun a b h =>
    isGoodPath_of_isRegularPath Δ hp hp' h.ne (hadm.pair h.ne) (hJ a b h)
  have := finite_trianglePoints_of_isRegularFamily Δ hp hp' hadm hJ hij hjl hK
  have := finite_trianglePoints_of_isRegularFamily Δ hp hp' hadm hJ hil hlo hK₂
  have := finite_trianglePoints_of_isRegularFamily Δ hp hp' hadm hJ hjl hlo hK₃
  have := finite_trianglePoints_of_isRegularFamily Δ hp hp' hadm hJ hij hjo hK₄
  have := finite_discPoints_of_isRegularPath Δ hp hp' hadm hJ hij
  have := finite_discPoints_of_isRegularPath Δ hp hp' hadm hJ hjl
  have := finite_discPoints_of_isRegularPath Δ hp hp' hadm hJ hlo
  have := finite_discPoints_of_isRegularPath Δ hp hp' hadm hJ hio
  obtain ⟨m, e, he⟩ := Δ.exists_isStripTarget
  obtain ⟨M, hM, hpos, heven⟩ := Δ.hasEvenAssociativityEnds_of_regular hadm (Z := ∅) (by simp)
    hp hp' hg (isLevelSystem_empty D) hij hjl hlo hK hK₂ hK₃ hK₄ he
  obtain ⟨h, -, he⟩ := Δ.areFilteredHomotopic_of_ends (Z := ∅) (by simp) (isLevelSystem_empty D)
    hij hjl hlo (D.triangleMap_eq_natCard K hij.ne hjl.ne hil.ne)
    (D.triangleMap_eq_natCard K₂ hil.ne hlo.ne hio.ne)
    (D.triangleMap_eq_natCard K₃ hjl.ne hlo.ne hjo.ne)
    (D.triangleMap_eq_natCard K₄ hij.ne hjo.ne hio.ne) hpos heven
  refine ⟨h ((s ⊗ₜ t) ⊗ₜ r), ?_⟩
  have := LinearMap.congr_fun he ((s ⊗ₜ t) ⊗ₜ r)
  simpa [tensorDifferential, hs, ht, hr] using this.symm

end FurtherTheory.FloerNaturality

end
