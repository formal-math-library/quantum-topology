/-
Torsion passes through triangles when the periodic domains of the last pair come from the others.
-/
import Canon.Lemmas.FurtherProofs.InvolutiveCobordism.Proofs.PairRelations

/-!
# Torsion at the third vertex of a triangle

Let the discs at the first two vertices of a class of triangles have index twice their multiplicity
at the basepoint, and let every class of curves that both the first and the last system span be
spanned by the middle one too.  Then the discs at the third vertex have this property.  So the map
of a two-handle that lowers the first Betti number carries structures with torsion Chern class to
such structures.

## Main results

* `FurtherProofs.InvolutiveCobordism.eq_two_mul_of_le`: the discs at the third vertex.
* `FurtherProofs.InvolutiveCobordism.isTorsionAt_of_le`: torsion at the third vertex.
-/

open Set HeegaardFloer FloerAnalysis Bruschlinsky
open FloerTheory.AbsoluteGrading FloerTheory.NegativeDefinite
open FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading
open FloerAnalysis.Isotopy (IsDiagramFamily withCircles)
open scoped Manifold ContDiff
open FurtherProofs.GradingAgreement

noncomputable section

namespace FurtherProofs.InvolutiveCobordism

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}
  {a b c : Fin d → Circle → S} {z : S} [Nonempty S] {x θ y : SymmetricProductSpace S d}

/-- **The discs at the third vertex** have index twice their multiplicity when those at the first
two do and the middle system spans what the other two have in common. -/
theorem eq_two_mul_of_le (hT : IsPointedTriple a b c z) (hd : 0 < d)
    (hle : systemSpan ℚ hT.2.1 ⊓ systemSpan ℚ hT.2.2.2.1 ≤ systemSpan ℚ hT.2.2.1)
    (hx : x ∈ torus (range ∘ a) ∩ torus (range ∘ b))
    (hθ : θ ∈ torus (range ∘ b) ∩ torus (range ∘ c))
    (hx0 : ∀ (γ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x x) (μ n : ℤ),
      IsMaslovIndex (range ∘ a) (range ∘ b) γ μ →
      HasClassMultiplicity SymmetricProductSpace.mk (range ∘ a) (range ∘ b) z γ n → μ = 2 * n)
    (hθ0 : ∀ (γ : WhitneyClass (torus (range ∘ b)) (torus (range ∘ c)) θ θ) (μ n : ℤ),
      IsMaslovIndex (range ∘ b) (range ∘ c) γ μ →
      HasClassMultiplicity SymmetricProductSpace.mk (range ∘ b) (range ∘ c) z γ n → μ = 2 * n)
    (ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x θ y)
    (φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ c)) y y) {μ m : ℤ}
    (hμ : IsMaslovIndex (range ∘ a) (range ∘ c) φ μ)
    (hm : IsClassMultiplicity (range ∘ a) (range ∘ c) z φ m) : μ = 2 * m := by
  have := hT.1.compactSpace
  have ha := hT.2.1.isCurveFamily
  have hb := hT.2.2.1.isCurveFamily
  have hc := hT.2.2.2.1.isCurveFamily
  have hzT : z ∈ offTriple a b c := by
    rintro ((h | h) | h)
    exacts [hT.2.1.2.2.2 h, hT.2.2.1.2.2.2 h, hT.2.2.2.1.2.2.2 h]
  obtain ⟨hza, hzb, hzc⟩ := notMem_of_mem_offTriple hzT
  obtain ⟨f, hf⟩ := exists_isDomain φ
  have hoff : ∀ {p}, p ∈ offTriple a b c → p ∈ offCurves (range ∘ a) (range ∘ c) :=
    fun hp hm' => hm'.elim (fun e => hp (Or.inl (Or.inl e))) fun e => hp (Or.inr e)
  -- the disc moves `ψ` by a domain without boundary on the middle family
  obtain ⟨R, ⟨ja, jb, jc, hR⟩, k, hk⟩ :=
    exists_isTranslatedBy_of_vertices ha hb hc z ψ (spliceThird ψ φ)
  have key : ∀ p ∈ offTriple a b c, R p + k = f p := fun p hp => by
    obtain ⟨l, hl, hl'⟩ := hk p hp
    obtain ⟨hpa, hpb, hpc⟩ := notMem_of_mem_offTriple hp
    have e := (existsUnique_isTriangleMultiplicity hpa hpb hpc (spliceThird ψ φ)).unique hl'
      (isTriangleMultiplicity_spliceThird hpa hpb hpc hl ((hf p (hoff hp) _).2 rfl))
    linarith
  have hswap : offTriple b a c = offTriple a b c := by
    simp only [offTriple, union_comm (Manifold3.circleSet b) (Manifold3.circleSet a)]
  obtain rfl : jb = 0 := funext fun i => eq_zero_of_hasCircleJump_first (isPointedTriple_comm₁₂ hT)
    (fun p hp q hq => hf.eq_of_mem_connectedComponentIn ha.isClosed_range hc.isClosed_range hp hq)
    (fun p hp => key p (hswap ▸ hp)) (hR.2.2.2.1 i)
  have hQ : HasQuadraticIndex a b c z x θ y := hasQuadraticIndex_of_pos hd hT
  obtain ⟨F, hF⟩ := hQ.exists_index ψ
  have hRt : IsTriplyPeriodicDomain a b c z R := ⟨_, _, _, hR⟩
  have hRn : HasPeriodicBoundary a b c z (-R) (-ja) 0 (-jc) := by
    simpa using hR.combination (-1) 0 hR
  have hchern : HasTriangleChernPairing z ψ R (μ - 2 * m) := by
    obtain ⟨L, hadd, -, hL⟩ := hQ.quadratic ψ
    have hF' : HasShiftedIndex z (spliceThird ψ φ) (F + (μ - 2 * m)) := by
      obtain ⟨ν, l, hν, hl, rfl⟩ := hF
      exact ⟨ν + μ, l + m, Polygon.isTriangleIndex_spliceThird ha hb hc hT.2.2.2.2.1.crosses
        hT.2.2.2.2.2.2.1.crosses hT.2.2.2.2.2.1.crosses hν hμ,
        isTriangleMultiplicity_spliceThird hza hzb hzc hl hm, by ring⟩
    obtain ⟨ψ', ht⟩ := hQ.exists_translate ψ _ hRt.neg
    obtain ⟨G, hG⟩ := hQ.exists_index ψ'
    refine ⟨_, ψ', _, G, ⟨k, hk⟩, ht, hF', hG, ?_⟩
    have e₁ := hL _ R 0 F _ hRt ⟨k, hk⟩ ⟨_, _, _, _, _, _, hR, hR, by simp⟩ hF hF'
    have e₂ := hL _ (-R) 0 F _ hRt.neg ht ⟨_, _, _, _, _, _, hRn, hRn, by simp⟩ hF hG
    have h0 : IsTriplyPeriodicDomain a b c z 0 := by simpa using hRt.combination 0 0 hRt
    have e₃ := hadd R (-R) hRt hRt.neg
    have e₄ := hadd 0 0 h0 h0
    rw [add_neg_cancel] at e₃
    rw [add_zero] at e₄
    linarith
  -- the domain is rationally a sum of domains of the first two pairs
  have h := sum_circleClass_periodicBoundary hT hR
  set A := ∑ i, (ja i : ℚ) • circleClass ℚ (circleMap (hT.2.1.1 i)) with hA
  set C := ∑ i, (jc i : ℚ) • circleClass ℚ (circleMap (hT.2.2.2.1.1 i)) with hC
  replace h : A + C = 0 := by simpa using h
  have hAa : A ∈ systemSpan ℚ hT.2.1 := sum_mem_systemSpan _ _
  have hAc : A ∈ systemSpan ℚ hT.2.2.2.1 :=
    eq_neg_of_add_eq_zero_left h ▸ Submodule.neg_mem _ (sum_mem_systemSpan _ _)
  have hAb := hle ⟨hAa, hAc⟩
  obtain ⟨m₁, a₁, b₁, c₁, P₁, hm₁, ea₁, eb₁, ec₁, hP₁, -⟩ :=
    exists_periodicBoundary_of_sum_eq_zero hT hd ψ (A := A) (B := -A) (C := 0)
      hAa (Submodule.neg_mem _ hAb) (zero_mem _) (by simp)
  obtain ⟨m₂, a₂, b₂, c₂, P₂, hm₂, ea₂, eb₂, ec₂, hP₂, -⟩ :=
    exists_periodicBoundary_of_sum_eq_zero hT hd ψ (A := 0) (B := A) (C := -A)
      (zero_mem _) hAb (Submodule.neg_mem _ hAc) (by simp)
  have hzero : ∀ {g : Fin d → Circle → S} (hg : IsAttachingFamily g z) {r : ℤ} {j : Fin d → ℤ},
      (r : ℚ) • (0 : H1 S →ₗ[ℤ] ℚ) = ∑ i, (j i : ℚ) • circleClass ℚ (circleMap (hg.1 i)) →
        j = 0 := fun hg r j hj => eq_of_sum_circleClass_eq hT.1 hg (by simpa using hj.symm)
  obtain rfl := hzero hT.2.2.2.1 ec₁
  obtain rfl := hzero hT.2.1 ea₂
  have hsum : ∀ {g : Fin d → Circle → S} (hg : IsAttachingFamily g z) {j j₁ j₂ : Fin d → ℤ}
      {E E₁ E₂ : H1 S →ₗ[ℤ] ℚ}, ∑ i, (j i : ℚ) • circleClass ℚ (circleMap (hg.1 i)) = E →
      (m₁ : ℚ) • E₁ = ∑ i, (j₁ i : ℚ) • circleClass ℚ (circleMap (hg.1 i)) →
      (m₂ : ℚ) • E₂ = ∑ i, (j₂ i : ℚ) • circleClass ℚ (circleMap (hg.1 i)) → E = E₁ + E₂ →
      (m₁ * m₂) • j + (-1 : ℤ) • (m₂ • j₁ + m₁ • j₂) = 0 := by
    intro g hg j j₁ j₂ E E₁ E₂ hE h₁ h₂ hEE
    have e : ∑ i, (((m₁ * m₂) • j) i : ℚ) • circleClass ℚ (circleMap (hg.1 i)) =
        ∑ i, ((m₂ • j₁ + m₁ • j₂) i : ℚ) • circleClass ℚ (circleMap (hg.1 i)) := by
      have hl : ∑ i, (((m₁ * m₂) • j) i : ℚ) • circleClass ℚ (circleMap (hg.1 i)) =
          ((m₁ * m₂ : ℤ) : ℚ) • E := by simp [← hE, Finset.smul_sum, smul_smul]
      have hr : ∑ i, ((m₂ • j₁ + m₁ • j₂) i : ℚ) • circleClass ℚ (circleMap (hg.1 i)) =
          (m₂ : ℚ) • (m₁ : ℚ) • E₁ + (m₁ : ℚ) • (m₂ : ℚ) • E₂ := by
        simp [h₁, h₂, Finset.smul_sum, smul_smul, add_smul, Finset.sum_add_distrib]
      rw [hl, hr, hEE]
      push_cast
      module
    rw [eq_of_sum_circleClass_eq hT.1 hg e, neg_one_zsmul, add_neg_cancel]
  have hD := hR.combination (m₁ * m₂) (-1) (hP₁.combination m₂ m₁ hP₂)
  rw [hsum hT.2.1 hA.symm ea₁ ea₂ (by simp), hsum hT.2.2.1 (E := 0) (by simp) eb₁ eb₂ (by simp),
    hsum hT.2.2.2.1 hC.symm ec₁ ec₂ (by simpa using eq_neg_of_add_eq_zero_right h)] at hD
  have hzeroD := hT.eq_zero_of_boundary_zero hD
  obtain ⟨L, hadd, hcongr, hL⟩ := hQ.exists_pairing ψ
  have l₁ : L P₁ = 0 := ((hL P₁ ⟨_, _, _, hP₁⟩ 0).1
    (hasTriangleChernPairing_zero_of_no_last_jump hT hd hx hx0 ψ hP₁)).symm
  have l₂ : L P₂ = 0 := ((hL P₂ ⟨_, _, _, hP₂⟩ 0).1
    (hasTriangleChernPairing_zero_of_no_first_jump hT hd hθ hθ0 ψ hP₂)).symm
  let V : AddSubgroup (S → ℤ) :=
    { carrier := {T | IsTriplyPeriodicDomain a b c z T}
      add_mem' := fun h h' => h.add h'
      zero_mem' := by simpa using hRt.combination 0 0 hRt
      neg_mem' := fun h => h.neg }
  let Λ : V →+ ℤ := AddMonoidHom.mk' (fun T => L T) fun T T' => hadd _ _ T.2 T'.2
  let Q : V := ⟨R, hRt⟩
  let Q₁ : V := ⟨P₁, _, _, _, hP₁⟩
  let Q₂ : V := ⟨P₂, _, _, _, hP₂⟩
  have hΛ : Λ ((m₁ * m₂) • Q) = Λ (m₂ • Q₁ + m₁ • Q₂) :=
    hcongr _ _ ((m₁ * m₂) • Q).2 (m₂ • Q₁ + m₁ • Q₂).2 fun p hp => by
      have := hzeroD p hp
      simp [Q, Q₁, Q₂] at this ⊢
      linarith
  simp only [map_add, map_zsmul] at hΛ
  rw [show Λ Q₁ = 0 from l₁, show Λ Q₂ = 0 from l₂,
    show Λ Q = μ - 2 * m from ((hL R hRt _).1 hchern).symm] at hΛ
  have h₀ : m₁ * m₂ * (μ - 2 * m) = 0 := by simpa using hΛ
  exact sub_eq_zero.1 ((mul_eq_zero.1 h₀).resolve_left (mul_ne_zero hm₁ hm₂))

/-- **Torsion at the third vertex.** -/
theorem isTorsionAt_of_le {D : PointedDiagram} (hk : D.k = 1)
    {a b c : Fin D.d → Circle → D.Surface} (ha : IsDiagramFamily D a)
    (hb : IsDiagramFamily D b) (hc : IsDiagramFamily D c) (hab : CurveFamily.Crosses a b)
    (hbc : CurveFamily.Crosses b c) (hac : CurveFamily.Crosses a c) (m : Fin D.k)
    (hT : IsPointedTriple a b c (D.w m))
    (hle : systemSpan ℚ hT.2.1 ⊓ systemSpan ℚ hT.2.2.2.1 ≤ systemSpan ℚ hT.2.2.1)
    {x : (withCircles ha hb hab).Generator} {θ : (withCircles hb hc hbc).Generator}
    {y : (withCircles ha hc hac).Generator} (hx : IsTorsionAt _ x) (hθ : IsTorsionAt _ θ)
    (ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x.1 θ.1 y.1) :
    IsTorsionAt (withCircles ha hc hac) y := by
  have : Subsingleton (Fin D.k) := hk ▸ inferInstance
  rintro e ⟨φ, μ, n, hμ, hn, rfl⟩
  have he := eq_two_mul_of_le hT D.d_pos hle x.2 θ.2
    (eq_two_mul_of_isTorsionAt (E := withCircles ha hb hab) hk m hx)
    (eq_two_mul_of_isTorsionAt (E := withCircles hb hc hbc) hk m hθ) ψ φ hμ (hn m)
  rw [maslovDifference, Fintype.sum_subsingleton _ m, he, sub_self]

omit [Nonempty S] in
/-- **A Lagrangian spanned by its intersections with two others** contains what these have in
common. -/
theorem inf_le_of_le_sup [CompactSpace S] (hS : Surface.IsOfType S d 0 0)
    (ha : IsAttachingFamily a z) (hb : IsAttachingFamily b z) (hc : IsAttachingFamily c z)
    (h : systemSpan ℚ hb ≤ systemSpan ℚ ha ⊓ systemSpan ℚ hb ⊔ systemSpan ℚ hb ⊓ systemSpan ℚ hc) :
    systemSpan ℚ ha ⊓ systemSpan ℚ hc ≤ systemSpan ℚ hb := by
  obtain ⟨δ, hδ, hd⟩ := exists_dual_system hS hb
  obtain ⟨Q, hQ, -, hn, hfin, hdim⟩ := exists_intersectionForm ℚ hS hd hb hδ
  rw [← hQ.orthogonal_span_eq hn hdim hd hb hδ]
  intro φ hφ ψ hψ
  obtain ⟨e, he, f, hf, rfl⟩ := Submodule.mem_sup.1 (h hψ)
  change Q (e + f) φ = 0
  rw [map_add, LinearMap.add_apply, hQ.systemSpan_isotropic ha _ he.1 _ hφ.1,
    hQ.systemSpan_isotropic hc _ hf.2 _ hφ.2, add_zero]

end FurtherProofs.InvolutiveCobordism
