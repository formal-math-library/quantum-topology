/-
The models of short steps and of handleslides make unital triples.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Moves.TopDegree
import Canon.Lemmas.FurtherProofs.FloerNaturality.TopConstant.Proofs.ChangedData

/-!
# Unital triples of models

In the model of a short step or of a handleslide the product of the first two top corners is the
third, whose triangles are bijective.  As products are associative, the product with the first top
corner keeps cycles that are no boundaries.  So the triple of the first family, the old and the new
circles is unital when this corner has the highest degree, which it has when the triangles through
it keep the degree.

## Main results

* `FurtherProofs.FloerNaturality.exists_forall_product_notMem_range`: products with the corner.
* `FurtherProofs.FloerNaturality.IsBlock.exists_hasUnit_of_quadrupleModel`: the unital triple.
* `FurtherProofs.FloerNaturality.IsBlock.degree_corner_of_quadrupleModel`: the degree.
-/

open Set Function Filter Topology HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
open FloerTheory.AbsoluteGrading
open scoped Manifold ENNReal TensorProduct

noncomputable section

namespace FurtherProofs.FloerNaturality

variable [Fact (1 ≤ (3 : ℝ≥0∞))] {N : ℕ}

/-- A generic family over a triangle is regular. -/
theorem holdsForGenericTriangleFamily_isFamilyOver {D : MultiDiagram N} (Δ : MultiAnalyticData D)
    {i j l : Fin N} (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l) {P Q R : D.PathOn}
    (hP : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric P)
    (hQ : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Q)
    (hR : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric R) :
    HoldsForGenericTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
      Δ.marked Δ.nearDiagonal Δ.metric P Q R (IsFamilyOver Δ i j l P Q R) := by
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  have hp' : (3 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  intro T hT
  obtain ⟨h, G, hG, hd, hP⟩ := Δ.holdsForGenericTriangleFamily_hasRegularTriangles hij hjl hil hP hQ
    hR hp hp' (fun T _ => Δ.hasTriangleCoefficients hij hjl _ _ _ T)
    (fun T _ => Δ.hasTriangleFredholm hij hjl hil hP hQ hR hp hp' T) T hT
  exact ⟨h, G, hG, hd, fun K hK => ⟨hP K hK, T, hT, K.2⟩⟩

/-- **The first top corner of the model of a slide**: at some regular paths its product with a cycle
that is no boundary is no boundary. -/
theorem exists_forall_product_notMem_range {Q : MultiDiagram 4} (hQ : Q.IsAdmissible)
    {Δ : MultiAnalyticData Q} {u : Finset Q.Surface}
    {O : Set (EndomorphismPath 𝓘(ℝ, Fin Q.d → ℂ) (SymmetricProductSpace Q.Surface Q.d))}
    {θ : Q.Generator 1 2} {θ' : Q.Generator 2 3} {θ'' : Q.Generator 1 3}
    (M : HS.QuadrupleModel Δ u O θ θ' θ'') :
    ∃ P₁ P₂ P₃ K, Δ.IsRegularPath 3 0 1 (by decide) P₁ ∧ Δ.IsRegularPath 3 1 2 (by decide) P₂ ∧
      Δ.IsRegularPath 3 0 2 (by decide) P₃ ∧ IsFamilyOver Δ 0 1 2 P₁ P₂ P₃ K ∧
      (Q.pair 1 2 (by decide)).hatDifferential P₂ (Finsupp.single θ 1) = 0 ∧
      ∀ s : Q.Generator 0 1 →₀ ZMod 2, (Q.pair 0 1 (by decide)).hatDifferential P₁ s = 0 →
        s ∉ LinearMap.range ((Q.pair 0 1 (by decide)).hatDifferential P₁) →
        triangleMap (range ∘ Q.curve 0) (range ∘ Q.curve 1) (range ∘ Q.curve 2) Q.w K
          (s ⊗ₜ Finsupp.single θ 1) ∉
            LinearMap.range ((Q.pair 0 2 (by decide)).hatDifferential P₃) := by
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  have hp' : (3 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  let C : Fin 2 → ∀ i j : Fin 4, i < j → Q.PathOn → Prop :=
    ![fun i j h J => Δ.IsRegularPath 3 i j h.ne J,
      fun i j _ J => (∀ (_ : i = 1) (_ : j = 2),
          (Q.pair 1 2 (by decide)).hatDifferential J (Finsupp.single θ 1) = 0) ∧
        ∀ (_ : i = 2) (_ : j = 3),
          (Q.pair 2 3 (by decide)).hatDifferential J (Finsupp.single θ' 1) = 0]
  have hC : ∀ a i j (h : i < j), (Δ.pairData i j h.ne).HoldsForGenericPath (C a i j h) := by
    intro a i j h
    fin_cases a
    · exact Δ.holdsForGenericPath_isRegularPath hp hp' h.ne
    · show (Δ.pairData i j h.ne).HoldsForGenericPath fun J => _ ∧ _
      by_cases e₁ : i = 1 ∧ j = 2
      · obtain ⟨rfl, rfl⟩ := e₁
        obtain ⟨G, hG, hd, hP⟩ := M.cycle₁₂
        exact ⟨G, hG, hd, fun J hJ => ⟨fun _ _ => hP J hJ, fun e => absurd e (by decide)⟩⟩
      by_cases e₂ : i = 2 ∧ j = 3
      · obtain ⟨rfl, rfl⟩ := e₂
        obtain ⟨G, hG, hd, hP⟩ := M.cycle₂₃
        exact ⟨G, hG, hd, fun J hJ => ⟨fun e => absurd e (by decide), fun _ _ => hP J hJ⟩⟩
      exact HS.holdsForGenericPath_of_forall _ fun J =>
        ⟨fun a b => absurd ⟨a, b⟩ e₁, fun a b => absurd ⟨a, b⟩ e₂⟩
  obtain ⟨J, hJ⟩ := HS.exists_paths Δ M.nhds C hC
  · have hreg : ∀ i j (h : i < j), Δ.IsRegularPath 3 i j h.ne (J i j) := fun i j h =>
      (hJ i j h).2.2 0
    have h01 := hreg 0 1 (by decide)
    have h12 := hreg 1 2 (by decide)
    have h02 := hreg 0 2 (by decide)
    have h23 := hreg 2 3 (by decide)
    have h13 := hreg 1 3 (by decide)
    have h03 := hreg 0 3 (by decide)
    have hθ : (Q.pair 1 2 (by decide)).hatDifferential (J 1 2) (Finsupp.single θ 1) = 0 :=
      ((hJ 1 2 (by decide)).2.2 1).1 rfl rfl
    have hθ' : (Q.pair 2 3 (by decide)).hatDifferential (J 2 3) (Finsupp.single θ' 1) = 0 :=
      ((hJ 2 3 (by decide)).2.2 1).2 rfl rfl
    obtain ⟨K, hK⟩ := IsBlock.exists_isFamilyOver Δ (by decide) (by decide) (by decide) h01 h12 h02
    obtain ⟨K₂, hK₂⟩ := IsBlock.exists_isFamilyOver Δ (by decide) (by decide) (by decide)
      h02 h23 h03
    obtain ⟨K₃, hK₃, hprod⟩ := M.product _ (hJ 1 2 (by decide)).1 _ (hJ 2 3 (by decide)).1 _
      (hJ 1 3 (by decide)).1 h12.path h23.path h13.path _
      (holdsForGenericTriangleFamily_isFamilyOver Δ (by decide) (by decide) (by decide) h12.path
        h23.path h13.path)
    obtain ⟨K₄, hK₄, hsmall⟩ := M.small _ (hJ 0 1 (by decide)).1 _ (hJ 1 3 (by decide)).1 _
      (hJ 0 3 (by decide)).1 h01.path h13.path h03.path _
      (holdsForGenericTriangleFamily_isFamilyOver Δ (by decide) (by decide) (by decide) h01.path
        h13.path h03.path)
    have hb : Bijective (HS.slot (triangleMap (range ∘ Q.curve 0) (range ∘ Q.curve 1)
        (range ∘ Q.curve 3) Q.w K₄) θ'') := by
      have := hsmall ∅ (Finset.empty_subset _) _ (HS.isLevelSystem_zero Q)
      rwa [HS.sameLevel, HS.projEntries_eq_self fun _ _ _ => by simp] at this
    refine ⟨J 0 1, J 1 2, J 0 2, K, h01, h12, h02, hK, hθ, fun s hs hsr ⟨a, ha⟩ => hsr ?_⟩
    -- the product is a boundary, so the product with the third top corner is one
    have hassoc := triangleMap_assoc_mem_range Δ hp hp' hQ hreg (i := 0) (j := 1) (l := 2) (o := 3)
      (by decide) (by decide) (by decide) hK hK₂ hK₃ hK₄ hs hθ hθ'
    have h₂ := hatDifferential_triangleMap Δ hp hp' hQ hreg (i := 0) (j := 2) (l := 3)
      (by decide) (by decide) hK₂ a (Finsupp.single θ' 1)
    have h₃ := hatDifferential_triangleMap Δ hp hp' hQ hreg (i := 1) (j := 2) (l := 3)
      (by decide) (by decide) hK₃ (Finsupp.single θ 1) (Finsupp.single θ' 1)
    rw [hprod, hθ, hθ', TensorProduct.zero_tmul, TensorProduct.tmul_zero, map_zero, add_zero] at h₃
    rw [ha, hθ', TensorProduct.tmul_zero, map_zero, add_zero] at h₂
    rw [hprod, ← h₂] at hassoc
    obtain ⟨b, hb'⟩ := (Submodule.sub_mem_iff_right _ (LinearMap.mem_range_self _ _)).1 hassoc
    obtain ⟨c, rfl⟩ := hb.2 b
    refine ⟨c, hb.1 (Eq.trans ?_ hb')⟩
    rw [HS.slot_apply, HS.slot_apply, hatDifferential_triangleMap Δ hp hp' hQ hreg (i := 0) (j := 1)
      (l := 3) (by decide) (by decide) hK₄, h₃, TensorProduct.tmul_zero, map_zero, add_zero]

omit [Fact (1 ≤ (3 : ℝ≥0∞))] in
/-- A generator that a class joins to one with torsion has torsion. -/
theorem isTorsionAt_of_hasDegreeDifference {E : PointedDiagram} {x y : E.Generator} {m : ℤ}
    (hy : IsTorsionAt E y) (h : E.HasDegreeDifference x y m) : IsTorsionAt E x := fun n hn => by
  have := hy _ ((h.symm.trans hn).trans h)
  omega

section Unital

variable {δ : PointedDegree} (hδ : IsMoveDegree δ) (hδ' : HasProductDegree δ) {Q : MultiDiagram 4}
  (hQ : IsBlock Q) {Δ : MultiAnalyticData Q} {u : Finset Q.Surface}
  {O : Set (EndomorphismPath 𝓘(ℝ, Fin Q.d → ℂ) (SymmetricProductSpace Q.Surface Q.d))}
  {θ : Q.Generator 1 2} {θ' : Q.Generator 2 3} {θ'' : Q.Generator 1 3}
  (M : HS.QuadrupleModel Δ u O θ θ' θ'')

include hδ hδ' hQ M

/-- **The model of a move makes a unital triple** at some regular paths when its first top corner
has the highest degree. -/
theorem IsBlock.exists_hasUnit_of_quadrupleModel (hθt : IsTorsionAt (Q.pair 1 2 (by decide)) θ)
    (hθd : δ (Q.pair 1 2 (by decide)) θ = (Q.d : ℚ) / 2) :
    ∃ P₁ P₂ P₃, Δ.IsRegularPath 3 0 1 (by decide) P₁ ∧ Δ.IsRegularPath 3 1 2 (by decide) P₂ ∧
      Δ.IsRegularPath 3 0 2 (by decide) P₃ ∧
      HasUnit (topChains δ) Δ (i := 0) (j := 1) (l := 2) (by decide) (by decide) (by decide)
        P₁ P₂ P₃ := by
  have hT := isTopChoice_topChains hδ hδ'
  obtain ⟨P₁, P₂, P₃, K, hP₁, hP₂, hP₃, hK, hθ, hprod⟩ :=
    exists_forall_product_notMem_range hQ.isAdmissible M
  refine ⟨P₁, P₂, P₃, hP₁, hP₂, hP₃, K, hK, ?_⟩
  have hmul := hQ.isTopProduct hT Δ _ _ (by decide) hP₁ hP₂ hP₃ hK
  have h₁ := hQ.hasOneTop hT Δ _ hP₁
  obtain ⟨s, hs⟩ := h₁.exists_isTopIn
  have hst := hprod s hs.map_eq_zero hs.notMem_range
  refine hmul.isUnital_of_top h₁ (hQ.hasOneTop hT Δ _ hP₂) hs
    ⟨Finsupp.single_mem_supported _ _ ⟨hθt, hθd⟩, hθ, ?_⟩ hst
  rintro ⟨b, hb⟩
  exact hst (hb ▸ hmul.right_mem_range hs.map_eq_zero b)

/-- **The first top corner has the highest degree** when classes of index at least zero lead from it
to every generator and the triangles through it keep the degree. -/
theorem IsBlock.degree_corner_of_quadrupleModel (htop : MinusMoves.IsTopOfDegree Q θ)
    (hlaw : ∀ (x : Q.Generator 0 1) (y : Q.Generator 0 2),
      IsTorsionAt (Q.pair 0 1 (by decide)) x →
      HasTriangle (Q.pair 0 1 (by decide)) (Q.curve 0) (Q.curve 1) (Q.curve 2) x.1 θ.1 y.1 0 0 →
        δ (Q.pair 0 2 (by decide)) y = δ (Q.pair 0 1 (by decide)) x) :
    IsTorsionAt (Q.pair 1 2 (by decide)) θ ∧ δ (Q.pair 1 2 (by decide)) θ = (Q.d : ℚ) / 2 := by
  have hT := isTopChoice_topChains hδ hδ'
  have h01 : (0 : Fin 4) ≠ 1 := by decide
  have h12 : (1 : Fin 4) ≠ 2 := by decide
  have h02 : (0 : Fin 4) ≠ 2 := by decide
  obtain ⟨P₁, P₂, P₃, K, hP₁, hP₂, -, -, -, hprod⟩ :=
    exists_forall_product_notMem_range hQ.isAdmissible M
  obtain ⟨s, hs⟩ := (hQ.hasOneTop hT Δ h01 hP₁).exists_isTopIn
  obtain ⟨t, ht⟩ := (hQ.hasOneTop hT Δ h12 hP₂).exists_isTopIn
  -- the corner has torsion
  obtain ⟨y, hy⟩ : ∃ y, t y ≠ 0 := by
    by_contra hall
    push Not at hall
    exact ht.notMem_range ((Finsupp.ext hall : t = 0) ▸ zero_mem _)
  have hθt : IsTorsionAt (Q.pair 1 2 h12) θ := by
    obtain ⟨φ, μ, hμ, hw, -⟩ := htop y
    exact isTorsionAt_of_hasDegreeDifference ((Finsupp.mem_supported _ _).1 ht.mem
      (Finsupp.mem_support_iff.2 hy)).1 ⟨φ, μ, fun _ => 0, hμ, fun i => (hw i 0).2 rfl, rfl⟩
  -- a triangle through the corner
  obtain ⟨x, hx, v, hv⟩ : ∃ x, s x ≠ 0 ∧ ∃ v, HS.slot (triangleMap (range ∘ Q.curve 0)
      (range ∘ Q.curve 1) (range ∘ Q.curve 2) Q.w K) θ (Finsupp.single x 1) v ≠ 0 := by
    by_contra hall
    push Not at hall
    refine hprod s hs.map_eq_zero hs.notMem_range ?_
    rw [← HS.slot_apply, ← Finsupp.sum_single s, map_finsuppSum]
    refine Submodule.sum_mem _ fun x hx => ?_
    dsimp only
    rw [← Finsupp.smul_single_one, map_smul, show HS.slot _ θ (Finsupp.single x 1) = 0 from
      Finsupp.ext (hall x (Finsupp.mem_support_iff.1 hx)), smul_zero]
    exact zero_mem _
  have := (Q.pair 0 2 h02).finite_generator
  have hxt := ((Finsupp.mem_supported _ _).1 hs.mem (Finsupp.mem_support_iff.2 hx)).1
  obtain ⟨-, ψ, hw, hμ, -⟩ := nonempty_of_ncard_ne_zero (s := rigidTriangles (range ∘ Q.curve 0)
    (range ∘ Q.curve 1) (range ∘ Q.curve 2) Q.w K x.1 θ.1 v.1) fun h0 => hv (by
      rw [HS.slot_apply, triangleMap_single_tmul_single_apply, h0, Nat.cast_zero])
  obtain ⟨-, hvd⟩ := hδ' (Q.pair 0 1 h01) (isDiagramFamily_curve Q h01 0)
    (isDiagramFamily_curve Q h01 1) (isDiagramFamily_curve Q h01 2) (Q.transverse 0 1 h01)
    (Q.transverse 1 2 h12) (Q.transverse 0 2 h02)
    (⟨0, by rw [hQ.k_eq]; exact one_pos⟩ : Fin Q.k) x θ v ψ 0 0 hQ.k_eq
    (Q.no_triple_point 0 1 2 h01 h12 h02) (windingSpan_eq_of_systemsJoined (hQ.joined 1 2))
    hxt hθt ((hμ 0).2 rfl) ((hw _ 0).2 rfl)
  have e : δ (Q.pair 0 2 h02) v - δ (Q.pair 0 1 h01) x =
    δ (Q.pair 1 2 h12) θ - (Q.d : ℚ) / 2 - ((0 - 2 * 0 : ℤ) : ℚ) := hvd
  rw [hlaw x v hxt ⟨ψ, (hμ 0).2 rfl, fun i => (hw i 0).2 rfl⟩] at e
  push_cast at e
  exact ⟨hθt, by linarith⟩

end Unital

end FurtherProofs.FloerNaturality
