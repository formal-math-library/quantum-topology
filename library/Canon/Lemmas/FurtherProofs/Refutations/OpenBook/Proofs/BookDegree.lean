/-
The class of an open book over the integers is homogeneous modulo twice the genus less two.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.PlainNeck.CarriedClasses
import Canon.Lemmas.HeegaardFloer.TorsionChernClass
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Proofs.FibredPlusGroup
import Canon.Lemmas.FurtherProofs.Refutations.OpenBook.Proofs.FibreLoops
import Canon.Lemmas.FurtherProofs.Refutations.OpenBook.Proofs.SignedSteps
import Canon.Lemmas.FurtherProofs.Refutations.OpenBook.Proofs.TriangleLabels
import Canon.Lemmas.FurtherProofs.Refutations.OpenBook.Proofs.TurnedHandle

/-!
# The degree of the class of an open book

The class of an open book is the image of a homogeneous class of the fibred manifold under the map
of the turned two-handle.  The degrees of the fibred manifold, and the shift of the degree by the
triangles, are defined modulo `2 g - 2` only, for the genus `g` of the fibre.  So in an integral
homology sphere the class of the book is homogeneous modulo `2 g - 2`.

## Main results

* `FurtherProofs.OpenBook.isHomogeneousModulo_genus`: the statement above.
-/

open scoped Manifold ContDiff Topology Real Polynomial ENNReal
open Set Function HeegaardFloer HeegaardFloer.CurveFamily Manifold3 FloerAnalysis
  FloerTheory.AbsoluteGrading
open FarFloer.ContactIndependence (IsIntegralTopGenerator TriangleOrientation middleCoefficient
  nearlySymmetricFor)

noncomputable section

namespace FurtherProofs.OpenBook

section Coefficients

variable {S S' : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  [TopologicalSpace S'] {d d' : ℕ} {a b c : Fin d → Circle → S}
  {𝒥ab 𝒥bc 𝒥ac : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))}
  {oab : CoherentOrientation 𝒥ab (torus (range ∘ a)) (torus (range ∘ b))}
  {obc : CoherentOrientation 𝒥bc (torus (range ∘ b)) (torus (range ∘ c))}
  {oac : CoherentOrientation 𝒥ac (torus (range ∘ a)) (torus (range ∘ c))}
  {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
  {𝒦 : Set (EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))}
  {G : Set ↥(torus (range ∘ a) ∩ torus (range ∘ b))}

/-- A non-zero coefficient of the map with a chain in the middle corner comes from a class of
triangles. -/
theorem exists_class_of_middleCoefficient (τ : TriangleOrientation oab obc oac Jab Jbc Jac 𝒦 G)
    {z : S} {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)} {h : S → S'}
    {θ : ↥(torus (range ∘ b) ∩ torus (range ∘ c)) × ↥(Iic (0 : ℤ)) →₀ ℤ}
    {ε : ↥(torus (range ∘ a) ∩ torus (range ∘ c)) → ℤˣ}
    {x : ↥(torus (range ∘ a) ∩ torus (range ∘ b))} {y : SymmetricProductSpace S' d'} {n : ℤ}
    (hne : middleCoefficient τ z K h θ ε x y n ≠ 0) :
    ∃ v : ↥(torus (range ∘ a) ∩ torus (range ∘ c)), Carries h v.1 y ∧ ∃ q ∈ θ.support,
      ∃ ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c))
          (x : SymmetricProductSpace S d) q.1 v, HasShiftedIndex z ψ (-2 * (n + q.2)) := by
  obtain ⟨v, hv⟩ := not_forall.1 (mt finsum_eq_zero_of_forall_eq_zero hne)
  split_ifs at hv with hcv
  · obtain ⟨q, hq, hne⟩ := exists_mem_support_of_sum_ne_zero (right_ne_zero_of_mul hv)
    obtain ⟨ψ, hψ, hn⟩ := exists_class_of_levelCount τ hne
    exact ⟨v, hcv, q, hq, ψ, 0, _, hψ, hn, by ring⟩
  · exact absurd rfl hv

end Coefficients

section Carried

variable {S S' : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S'] [Nonempty S'] {n n' : ℕ}
  {a b : Fin n → Circle → S} {a' b' : Fin n' → Circle → S'} (ha : IsCurveFamily a)
  (hb : IsCurveFamily b) (ha' : IsCurveFamily a') (hb' : IsCurveFamily b') {h : S ≃ₜ S'}
  (hh : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) h) (hh' : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) h.symm)
  {J : EndomorphismPath 𝓘(ℝ, Fin n → ℂ) (SymmetricProductSpace S n)}
  {J' : EndomorphismPath 𝓘(ℝ, Fin n' → ℂ) (SymmetricProductSpace S' n')}
  (hJ : IntertwinesPaths h J J') (hl : (range fun i => range (h ∘ a i)) = range (range ∘ a'))
  (hu : (range fun i => range (h ∘ b i)) = range (range ∘ b'))
  {x y : SymmetricProductSpace S n} {x' y' : SymmetricProductSpace S' n'} (hx : Carries h x x')
  (hy : Carries h y y')
include ha hb ha' hb' hh hh' hJ hl hu hx hy

/-- **Classes of discs** correspond under a biholomorphism of surfaces that identifies the circles,
with their indices and multiplicities. -/
theorem exists_equiv_of_carries : ∃ Ψ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x y ≃
      WhitneyClass (torus (range ∘ a')) (torus (range ∘ b')) x' y', ∀ φ,
    (∀ μ, IsMaslovIndex (range ∘ a') (range ∘ b') (Ψ φ) μ ↔
      IsMaslovIndex (range ∘ a) (range ∘ b) φ μ) ∧
    ∀ z m, IsClassMultiplicity (range ∘ a') (range ∘ b') (h z) (Ψ φ) m ↔
      IsClassMultiplicity (range ∘ a) (range ∘ b) z φ m := by
  have hequiv {f : Fin n → Circle → S} {f' : Fin n' → Circle → S'} (hf : IsCurveFamily f)
      (hf' : IsCurveFamily f') (he : (range fun i => range (h ∘ f i)) = range (range ∘ f')) :
      ∃ τ : Fin n' ≃ Fin n, ∀ i, (range ∘ f') i = h '' (range ∘ f) (τ i) := by
    obtain ⟨τ, hτ⟩ := exists_equiv_of_range_eq (fun i j hij => by
      simp only [Function.onFun, range_comp]
      exact (hf.disjoint hij).image (injOn_of_injective h.injective) (subset_univ _)
        (subset_univ _)) hf'.disjoint (fun i => range_nonempty _) (fun i => range_nonempty _) he
    exact ⟨τ, fun i => (hτ i).symm.trans (range_comp _ _)⟩
  obtain ⟨τ₁, hτ₁⟩ := hequiv ha ha' hl
  obtain ⟨τ₂, hτ₂⟩ := hequiv hb hb' hu
  have : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
  obtain ⟨Ψ, hΨ⟩ := FurtherTheory.FloerNaturality.exists_equiv_isCarriedClass
    (Fin.equiv_iff_eq.1 ⟨τ₁⟩) hh hh' hJ hτ₁ hτ₂ hx hy (p := 3) (by norm_num) (by norm_num)
  exact ⟨Ψ, fun φ => ⟨(hΨ φ).isMaslovIndex_iff, (hΨ φ).isClassMultiplicity_iff⟩⟩

/-- **Classes of discs** go back along a biholomorphism of surfaces that identifies the circles. -/
theorem exists_class_of_carries
    (φ' : WhitneyClass (torus (range ∘ a')) (torus (range ∘ b')) x' y') {μ m : ℤ} {z : S}
    (hμ : IsMaslovIndex (range ∘ a') (range ∘ b') φ' μ)
    (hm : IsClassMultiplicity (range ∘ a') (range ∘ b') (h z) φ' m) :
    ∃ φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x y,
      IsMaslovIndex (range ∘ a) (range ∘ b) φ μ ∧
        IsClassMultiplicity (range ∘ a) (range ∘ b) z φ m := by
  obtain ⟨Ψ, hΨ⟩ := exists_equiv_of_carries ha hb ha' hb' hh hh' hJ hl hu hx hy
  obtain ⟨φ, rfl⟩ := Ψ.surjective φ'
  exact ⟨φ, ((hΨ φ).1 μ).1 hμ, ((hΨ φ).2 z m).1 hm⟩

end Carried

variable {X X₀ : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1} {W : BasedCobordism X X₀}
  {T : Knot.Tube K} {c : X.carrier × unitInterval → W.bordism.carrier} {h : W.IsTwoHandle T c}
  {D₀ : AnalyticDiagram (-X₀.orientation)} {J₀ : D₀.StructurePath}
  {D : AnalyticDiagram (-X.orientation)} {J : D.StructurePath}

/-- **The degrees of the third corners** of two classes of triangles of a turned two-handle. -/
theorem exists_sub_eq_of_triangles (σ : TurnedTwoHandleTriple h D₀ J₀ D J)
    {i₀ : Fin (D₀.genus + 1 - 1)}
    (hH : IsHandleTriple D₀.lower D₀.upper σ.third D₀.basepoint i₀) {P : D₀.Surface → ℤ}
    (hP : IsPeriodicDomain univ (circleSet D₀.lower) (circleSet D₀.upper) {D₀.basepoint} P)
    (hne : ∃ p ∉ circleSet D₀.lower ∪ circleSet D₀.upper, P p ≠ 0)
    {s : Manifold.VectorFieldClass (𝓡 3) X.carrier} (ht : HasTorsionChernClass (-X.orientation) s)
    {M : D.Generator → ℤ} (hM : D.IsRelativeGrading (D.spinGenerators s) M) {w : ℤ}
    {x x' : D₀.Generator} (hx : HasLoopIndex D₀.lower D₀.upper D₀.basepoint i₀ w x.1)
    {φ : WhitneyClass (torus (range ∘ D₀.lower)) (torus (range ∘ D₀.upper)) x.1 x'.1} {μ n : ℤ}
    (hμ : IsMaslovIndex (range ∘ D₀.lower) (range ∘ D₀.upper) φ μ)
    (hn : IsClassMultiplicity (range ∘ D₀.lower) (range ∘ D₀.upper) D₀.basepoint φ n)
    {q q' : ↥(torus (range ∘ D₀.upper) ∩ torus (range ∘ σ.third))}
    (htor : IsTorsionGenerator (range ∘ D₀.upper) (range ∘ σ.third) D₀.basepoint q)
    {χ : WhitneyClass (torus (range ∘ D₀.upper)) (torus (range ∘ σ.third)) q.1 q'.1} {ν m : ℤ}
    (hν : IsMaslovIndex (range ∘ D₀.upper) (range ∘ σ.third) χ ν)
    (hm : IsClassMultiplicity (range ∘ D₀.upper) (range ∘ σ.third) D₀.basepoint χ m)
    {v v' : ↥(torus (range ∘ D₀.lower) ∩ torus (range ∘ σ.third))} {y y' : D.Generator}
    (hy : y ∈ D.spinGenerators s) (hy' : y' ∈ D.spinGenerators s)
    (hv : Carries σ.surfaceEquiv.1 v.1 y.1) (hv' : Carries σ.surfaceEquiv.1 v'.1 y'.1)
    {ψ : TriangleClass (torus (range ∘ D₀.lower)) (torus (range ∘ D₀.upper))
      (torus (range ∘ σ.third)) x.1 q.1 v.1}
    {ψ' : TriangleClass (torus (range ∘ D₀.lower)) (torus (range ∘ D₀.upper))
      (torus (range ∘ σ.third)) x'.1 q'.1 v'.1} {F F' : ℤ}
    (hF : HasShiftedIndex D₀.basepoint ψ F) (hF' : HasShiftedIndex D₀.basepoint ψ' F') :
    ∃ j : ℤ, μ - 2 * n + (ν - 2 * m) + (M y' - M y) + F' = F + w * j := by
  obtain ⟨-, ha, -, hc, -⟩ := id hH.isPointed
  obtain ⟨hD, hD', -⟩ := RationalGrading.crossing_families D
  obtain ⟨hl, hu, -, hz, -, hh, hh'⟩ := σ.surfaceEquiv.2.1
  obtain ⟨ξ, κ, r, hκ, hr⟩ := FloerTheory.ConjugationDegree.exists_class hy' hy
  rw [← hz] at hr
  obtain ⟨η, hκ', hr'⟩ := exists_class_of_carries ha.isCurveFamily hc.isCurveFamily hD hD' hh hh'
    σ.intertwines hl hu hv' hv ξ hκ hr
  obtain ⟨-, -, jb, -, -, -, e⟩ := hH.exists_shiftedIndex_eq hP hne x.2 q.2 hx (fun γ => htor γ)
    hμ hν hκ' hn hm hr' hF hF'
  rw [hz] at hr
  rw [FloerTheory.ConjugationDegree.sub_eq_shiftedIndex ht hM hy' hy ξ hκ hr]
  exact ⟨jb i₀, e⟩

/-- **The degree of the class of an open book** in an integral homology sphere, modulo twice the
genus of the fibre less two, for one choice of the data of the triangles. -/
theorem isHomogeneousModulo_genus {ρ : X.carrier → ℂ} {S : BindingSurgery X K ρ}
    {D₀ : AnalyticDiagram (-S.result.orientation)} {J₀ : D₀.StructurePath}
    (σ : TurnedTwoHandleTriple S.isTwoHandle D₀ J₀ D J)
    (hX : firstHomologyOrder X.carrier = 1) {g : ℕ} (hg : 2 ≤ g)
    (hS : _root_.Surface.IsOfType ↥{q | S.fibration q = 1} g 0 0) {o₀ : D₀.Orientations}
    {o : D.Orientations} {Q : D₀.StructurePath}
    {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin (D₀.genus + 1 - 1) → ℂ) D₀.SymProduct)}
    {oβ : CoherentOrientation (nearlySymmetricFor σ.nearDiagonal σ.metric)
      (torus (range ∘ D₀.upper)) (torus (range ∘ σ.third))}
    {oγ : CoherentOrientation 𝒥 (torus (range ∘ D₀.lower)) (torus (range ∘ σ.third))}
    {θ : ↥(torus (range ∘ D₀.upper) ∩ torus (range ∘ σ.third)) × ↥(Iic (0 : ℤ)) →₀ ℤ}
    (hθ : IsIntegralTopGenerator (range ∘ D₀.upper) (range ∘ σ.third) D₀.basepoint σ.marked oβ Q θ)
    {L : EndomorphismFamily 𝓘(ℝ, Fin (D₀.genus + 1 - 1) → ℂ) D₀.SymProduct}
    {𝒦 : Set (EndomorphismFamily 𝓘(ℝ, Fin (D₀.genus + 1 - 1) → ℂ) D₀.SymProduct)}
    (τ : TriangleOrientation o₀ oβ oγ J₀ Q σ.output 𝒦 ∅) {G : Set D.Generator}
    {f : D₀.integralHomology o₀ J₀ Flavour.hat (D₀.spinGenerators S.canonicalClass) →ₗ[ℤ[X]]
      D.integralHomology o J Flavour.hat G}
    (hf : InducesOnHomology (levelMap (fun (x : D₀.spinGenerators S.canonicalClass) (y : G) =>
      middleCoefficient τ D₀.basepoint L σ.surfaceEquiv.1 θ 1 x.1 y.1.1) Flavour.hat.levels) f)
    {a : D₀.integralHomology o₀ J₀ Flavour.hat (D₀.spinGenerators S.canonicalClass)}
    (ha : D₀.IsHomogeneousGenerator o₀ J₀ (D₀.spinGenerators S.canonicalClass) a)
    {s : Manifold.VectorFieldClass (𝓡 3) X.carrier} (hG : G ⊆ D.spinGenerators s)
    {M : D.Generator → ℤ} (hM : D.IsRelativeGrading (D.spinGenerators s) M) :
    IsHomogeneousModulo (c := diskCoefficient (X := TurnedTwoHandleTriple.reversed X) o J G)
      (fun x : G => M x) (2 * g - 2) (f a) := by
  have : Finite (((AlgebraicTopology.singularHomologyFunctor (ModuleCat ℤ) 1).obj
      (ModuleCat.of ℤ (ULift ℤ))).obj (TopCat.of X.carrier)) :=
    Nat.finite_of_card_ne_zero (hX.trans_ne one_ne_zero)
  have ht : HasTorsionChernClass (-X.orientation) s :=
    hasTorsionChernClass_of_isRationalHomologySphere _ ⟨by simp, inferInstance, inferInstance,
      inferInstance, D.isDiagram.isPointed.isHeegaardSplitting.connectedSpace, this⟩ s
  obtain ⟨k₀, i₀, h1⟩ := exists_ncard_eq_one σ
  have hH := isHandleTriple_turned σ hX h1
  obtain ⟨u, hu, hus, hpos, hk⟩ := ContactClass.exists_smooth_normal S
  obtain ⟨⟨P, hP, hne⟩, ε', hε', hloop⟩ := exists_index_loop D₀ hH S.isExtended.1 S.isExtended.2.1
    hus hpos hu hg hS
  rw [← hk] at hloop
  obtain ⟨⟨v, hv⟩, -, rfl, -, hhom, -⟩ := ha
  obtain ⟨-, hone, M₂, d, hM₂, hθM, -⟩ := hθ
  obtain ⟨v, rfl⟩ := (Module.AEval'.of _).surjective v
  refine isHomogeneousModulo_apply hf hv fun r hr r' hr' p p' hc hc' => ?_
  obtain ⟨y, hy, q, hq, ψ, hψ⟩ := exists_class_of_middleCoefficient τ hc
  obtain ⟨y', hy', q', hq', ψ', hψ'⟩ := exists_class_of_middleCoefficient τ hc'
  obtain ⟨φ, n, hn, hμ⟩ := hhom r hr r' hr'
  obtain ⟨χ, ν, m, hν, hm⟩ := hone q.1 q'.1 (hθM q hq).1 (hθM q' hq').1
  obtain ⟨j, hj⟩ := exists_sub_eq_of_triangles σ hH hP hne ht hM (hloop _ r.1.2) hμ hn
    (hθM q hq).1 hν hm (hG p.1.2) (hG p'.1.2) hy hy' hψ hψ'
  have h₁ := hM₂ q.1 q'.1 (hθM q hq).1 (hθM q' hq').1 χ ν m hν hm
  have h₂ := (hθM q hq).2
  have h₃ := (hθM q' hq').2
  have h0 : ∀ i : Flavour.hat.levels, (i : ℤ) = 0 := fun i => i.2
  have hN : ((2 * g - 2 : ℕ) : ℤ) = 2 * g - 2 := by omega
  simp only [h0] at hj
  rw [Int.modEq_iff_dvd, hN, levelDegree, levelDegree, h0, h0]
  exact ⟨-ε' * j, by linear_combination hj + h₁ - h₂ + h₃⟩

end FurtherProofs.OpenBook

end

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
