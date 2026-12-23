import Canon.KhovanovRozansky.CobordismMap
import Canon.Lemmas.KhovanovRozansky.ShiftZero
import Canon.Lemmas.KhovanovRozansky.FactorCoordinates
import Canon.Lemmas.KhovanovRozansky.ChainClasses

/-!
# Elementary facts about maps between matched diagrams

Zero maps, rational multiples, exchanges of one factor on a basis element and homogeneity checked
on monomials, for the maps between two marked diagrams that agree outside a disc.

## Main results

* `KhovanovRozansky.isChainMap_smul`: a rational multiple of a morphism is one.
* `KhovanovRozansky.isHomogeneous_of_monomials`: homogeneity is checked on monomials.
-/

noncomputable section

namespace KhovanovRozansky

open CategoryTheory MatrixFactorization MvPolynomial
open scoped DirectSum

variable (n : ℕ)

/-- The zero map is linear over every outside. -/
theorem isOutsideLinear_zero {X Y : Σ P : Diagram.PD, P.Orientation} (L : DiscMatching X Y)
    (p : ZMod 2) (h : ℤ) : L.IsOutsideLinear n p h 0 :=
  ⟨fun _ _ _ _ => by simp, fun _ _ _ _ _ _ _ => by simp⟩

/-- The zero map is homogeneous of every degree. -/
theorem isHomogeneous_zero {X Y : Σ P : Diagram.PD, P.Orientation} (L : DiscMatching X Y)
    (p : ZMod 2) (h q : ℤ) : L.IsHomogeneous n p h q 0 :=
  fun _ _ _ _ _ γ a ha => by simp at ha

/-- With everything inside the disc every map is linear over the outside. -/
theorem isOutsideLinear_of_allInside {X Y : Σ P : Diagram.PD, P.Orientation}
    {L : DiscMatching X Y} (hr : ∀ r, L.positions r = none) (hx : ∀ x, L.marks x = none)
    (p : ZMod 2) (h : ℤ) (f : L.marking.Chain n →ₗ[ℚ] L.marking'.Chain n) :
    L.IsOutsideLinear n p h f :=
  ⟨fun x x' hxx => absurd hxx (by simp [hx x]),
    fun r r' hrr => absurd hrr (by simp [hr r])⟩

/-- The internal degree and parity of a chain bound also its rational multiples. -/
theorem hasTridegree_rat_smul {X : Σ P : Diagram.PD, P.Orientation} {m : LinkMarking X}
    {ε : ZMod 2} {i j : ℤ} {v : m.Chain n} (h : m.HasTridegree n ε i j v) (r : ℚ) :
    m.HasTridegree n ε i j (r • v) := fun γ a ha => by
  refine h γ a (MvPolynomial.mem_support_iff.2 fun h0 => MvPolynomial.mem_support_iff.1 ha ?_)
  rw [Finsupp.smul_apply, MvPolynomial.coeff_smul, h0, smul_zero]

/-- A rational multiple of a morphism is one. -/
theorem isChainMap_smul {X Y : Σ P : Diagram.PD, P.Orientation} {m : LinkMarking X}
    {m' : LinkMarking Y} {p : ZMod 2} {q : ℤ} {g : m.Chain n →ₗ[ℚ] m'.Chain n}
    (h : m.IsChainMap n m' p 0 q g) (r : ℚ) : m.IsChainMap n m' p 0 q (r • g) := by
  obtain ⟨hh, hd, K, hKh, hK⟩ := LinkMarking.isChainMap_zero_iff.1 h
  refine LinkMarking.isChainMap_zero_iff.2
    ⟨fun ε i j v hv => hasTridegree_rat_smul n (hh ε i j v hv) r, fun v => ?_, r • K,
      fun ε i j v hv => hasTridegree_rat_smul n (hKh ε i j v hv) r, fun v => ?_⟩
  · rw [LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.map_smul_of_tower, hd, smul_comm]
  · simp only [LinearMap.smul_apply, LinearMap.map_smul_of_tower]
    rw [← smul_sub, hK, smul_add, smul_comm r (MatrixFactorization.paritySign p)]

/-- An exchange on a basis element. -/
theorem replaceGen_single {X : Σ P : Diagram.PD, P.Orientation} (m : LinkMarking X) (γ : m.Index n)
    (r : m.Position) (a b : FactorGen n (m.kind r)) (p : MvPolynomial m.MarkVar ℚ)
    [Decidable (γ r = a)] :
    m.replaceGen n r a b (Finsupp.single γ p) =
      if γ r = a then
        m.passSign n r γ (LinkMarking.genParity n (m.kind r) a +
            LinkMarking.genParity n (m.kind r) b)
            (LinkMarking.genHeight n (m.kind r) b - LinkMarking.genHeight n (m.kind r) a) •
          Finsupp.single (Function.update γ r b) p
      else 0 := by
  classical
  rw [LinkMarking.replaceGen, Finsupp.linearCombination_single]
  by_cases h : γ r = a
  · rw [if_pos h, if_pos h, smul_comm, Finsupp.smul_single, smul_eq_mul, mul_one]
  · rw [if_neg h, if_neg h, smul_zero]

/-- A map is homogeneous if it is on monomials times basis elements. -/
theorem isHomogeneous_of_monomials {X Y : Σ P : Diagram.PD, P.Orientation} (L : DiscMatching X Y)
    {p : ZMod 2} {h q : ℤ} {f : L.marking.Chain n →ₗ[ℚ] L.marking'.Chain n}
    (H : ∀ γ d ε i j, L.marking.HasTridegree n ε i j (Finsupp.single γ (monomial d 1)) →
      L.marking'.HasTridegree n (ε + p) (i + h) (j + q) (f (Finsupp.single γ (monomial d 1)))) :
    L.IsHomogeneous n p h q f := by
  classical
  intro ε i j v hv γ' a ha
  rw [← v.sum_single, Finsupp.sum, map_sum, Finsupp.finsetSum_apply] at ha
  obtain ⟨γ, -, ha⟩ := Finset.mem_biUnion.1 (MvPolynomial.support_sum ha)
  rw [(v γ).as_sum, ← Finsupp.singleAddHom_apply, map_sum, map_sum,
    Finsupp.finsetSum_apply] at ha
  obtain ⟨d, hd, ha⟩ := Finset.mem_biUnion.1 (MvPolynomial.support_sum ha)
  have hs : (Finsupp.singleAddHom γ (monomial d (coeff d (v γ))) : L.marking.Chain n) =
      coeff d (v γ) • Finsupp.single γ (monomial d (1 : ℚ)) := by
    rw [Finsupp.singleAddHom_apply, Finsupp.smul_single, smul_monomial, smul_eq_mul, mul_one]
  rw [hs, map_smul, Finsupp.smul_apply] at ha
  refine H γ d ε i j (fun γ₁ a₁ ha₁ => ?_) γ' a (MvPolynomial.support_smul ha)
  rw [Finsupp.single_apply] at ha₁
  split_ifs at ha₁ with e
  · subst e
    rw [support_monomial, if_neg one_ne_zero, Finset.mem_singleton] at ha₁
    subst ha₁
    exact hv γ a₁ hd
  · simp at ha₁

/-- A diagram without crossings has no differential of the complex. -/
theorem edgeDifferential_crossingless {X : Σ P : Diagram.PD, P.Orientation} [IsEmpty X.1.Crossing]
    (m : LinkMarking X) (v : m.Chain n) : m.edgeDifferential n v = 0 := by
  induction v using Finsupp.induction_linear with
  | zero => exact map_zero _
  | add v w hv hw => rw [map_add, hv, hw, add_zero]
  | single γ p =>
    rw [← mul_one p, ← smul_eq_mul, ← Finsupp.smul_single, map_smul,
      LinkMarking.edgeDifferential_single]
    rw [Finset.sum_eq_zero, smul_zero]
    rintro (c | r) -
    · exact isEmptyElim c
    · simp [LinkMarking.eEntry]

/-- The homotopy of a morphism of complexes, on the two markings. -/
theorem exists_homotopy_of_isInsideMap {n : ℕ} {X Y : Σ P : Diagram.PD, P.Orientation}
    (m : LinkMarking X)
    (m' : LinkMarking Y) (P : m.Position ≃. m'.Position) (M : m.MarkVar ≃. m'.MarkVar) {p : ZMod 2}
    {q : ℤ} {f : m.Chain n →ₗ[ℚ] m'.Chain n}
    (h : DiscMatching.IsInsideMap (X := X) (Y := Y) ⟨m, m', P, M⟩ n p 0 q f) :
    ∃ K : m.Chain n →ₗ[ℚ] m'.Chain n, ∀ v,
      m'.edgeDifferential n (f v) - f (m.edgeDifferential n v) =
        m'.factorDifferential n (K v) + paritySign p • K (m.factorDifferential n v) :=
  (DiscMatching.isInsideMap_zero_iff.1 h).2.2.2.imp fun _ hK => hK.2.2

/-- A chain in one cohomological degree has no coordinates in another. -/
theorem linkCoordinates_eq_zero {X : Σ P : Diagram.PD, P.Orientation} {i k : ℤ}
    {v : (minimalMarking X).Chain n} (hv : (minimalMarking X).IsInDegree n k v) (h : k ≠ i) :
    linkCoordinates n X i v = 0 := by
  have e : (minimalMarking X).element n i v = (minimalMarking X).element n i 0 := by
    rw [hv.element_eq_zero _ _ h.symm, LinkMarking.element_zero]
  have := linkCoordinates_zero n X i
  unfold linkCoordinates at this ⊢
  rwa [e]

/-- A composite of homogeneous maps has the sum of their degrees. -/
theorem hasDegree_comp {X Y Z : Σ P : Diagram.PD, P.Orientation}
    {φ : homologyObject n X ⟶ homologyObject n Y} {ψ : homologyObject n Y ⟶ homologyObject n Z}
    {d e : ℤ × ℤ} (hφ : GradedModule.ProjCat.HasDegree φ d)
    (hψ : GradedModule.ProjCat.HasDegree ψ e) :
    GradedModule.ProjCat.HasDegree (φ ≫ ψ) (d + e) := by
  obtain ⟨f, hf, rfl⟩ := hφ
  obtain ⟨g, hg, rfl⟩ := hψ
  have h : GradedModule.IsHomogeneous (g.1 ∘ₗ f.1) (d + e) := fun i x => by
    obtain ⟨y, hy⟩ := hf i x
    obtain ⟨y', hy'⟩ := hg _ y
    rw [← add_assoc]
    exact ⟨y', by rw [LinearMap.comp_apply, hy, hy']⟩
  exact ⟨⟨_, _, h⟩, h, rfl⟩

/-- Between crossingless diagrams a step is told by its kind and its relation of the loops. -/
theorem step_eq {X Y : Σ P : Diagram.PD, P.Orientation} [IsEmpty X.1.Dart] [IsEmpty Y.1.Dart]
    (s s' : Knot.MovieStep X Y) (hk : s.kind = s'.kind) (hl : ∀ j j', s.loop j j' ↔ s'.loop j j') :
    s = s' := by
  obtain ⟨k, a, b, c, d⟩ := s
  obtain ⟨k', a', b', c', d'⟩ := s'
  obtain rfl : k = k' := hk
  obtain rfl : b = b' := funext fun j => funext fun j' => propext (hl j j')
  obtain rfl : a = a' := funext fun x => isEmptyElim x
  obtain rfl : c = c' := funext fun j => funext fun x => isEmptyElim x
  obtain rfl : d = d' := funext fun x => isEmptyElim x
  rfl

/-- A linear map with a prescribed value at a nonzero vector. -/
theorem exists_linearMap_eq {V W : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup W]
    [Module ℚ W] {x : V} (hx : x ≠ 0) (y : W) : ∃ f : V →ₗ[ℚ] W, f x = y := by
  obtain ⟨f, hf⟩ := LinearMap.exists_extend
    (LinearMap.toSpanSingleton ℚ W y ∘ₗ (LinearEquiv.toSpanNonzeroSingleton ℚ V x
        hx).symm.toLinearMap)
  refine ⟨f, ?_⟩
  have h := LinearMap.congr_fun hf (LinearEquiv.toSpanNonzeroSingleton ℚ V x hx 1)
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply, LinearMap.toSpanSingleton_apply, one_smul] at h
  simpa using h

end KhovanovRozansky

end
