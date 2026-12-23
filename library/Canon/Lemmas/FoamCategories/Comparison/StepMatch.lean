/-
The map of a foam between the words of neighbouring states is the differential of the crossing.
-/
import Canon.FoamCategories.ColouredHomology
import Canon.Lemmas.FoamCategories.Comparison.CrossingUnique
import Canon.Lemmas.FoamCategories.Comparison.GradedBimodules

/-!
# The foam step of a crossing against the differential

Words read as two neighbouring resolutions of a crossing carry the map of a foam between them to
a map of the modules of the resolutions.  When its degree is `1` it lifts to a morphism that does
not lower sizes, and when it is non-zero for colours at most `N` this morphism is a non-zero
multiple of the map of rings of the differential of the crossing.

* `FoamCat.crossingStabilisation`: the factorization of a resolution over the ring of the corners.
* `FoamCat.exists_transportedQuotMap`: the map of a foam carried to two other webs.
* `FoamCat.exists_unit_stepValue`: **a non-zero map of degree `1` is the differential**.
-/

noncomputable section

namespace FoamCat

open MvPolynomial PresentedBicategory

variable {k : Type} [Field k] [CharZero k] {a b N : ℕ}

/-- The factorization of a resolution of a crossing over the ring of its corners. -/
def crossingStabilisation (k : Type) [Field k] [CharZero k] (N : ℕ) (t : CrossingState a b) :
    Koszul.Stabilisation (cornerPotential a b k N) :=
  (crossingWeb a b t).stabilisation N (cornerPotential a b k N) (isExact_crossingWeb t)
    (sum_rowLeft_mul_rowRight_crossingWeb N t)

variable {t t' : CrossingState a b}

/-- **A non-zero map of degree `1` between neighbouring resolutions** of colours at most `N` is a
multiple by a unit of the map of rings of the differential of the crossing. -/
theorem exists_unit_stepValue {positive : Bool} (hs : CrossingStep positive t t')
    (hN : a + t.1 ≤ N) (hN' : a + t'.1 ≤ N)
    (φ : (crossingStabilisation k N t).Quot →ₗ[MvPolynomial (crossingWeb a b t).BoundaryVar k]
      (crossingStabilisation k N t').Quot)
    (hφ : ∀ (P : MvPolynomial (crossingWeb a b t).Var k) (j : ℤ),
      IsWeightedHomogeneous MarkedWeb.varDegree P (j - (crossingWeb a b t).shift) →
        ∃ Q : MvPolynomial (crossingWeb a b t').Var k,
          IsWeightedHomogeneous MarkedWeb.varDegree Q (j + 1 - (crossingWeb a b t').shift) ∧
            φ (Submodule.Quotient.mk (show (crossingStabilisation k N t).P from P)) =
              Submodule.Quotient.mk (show (crossingStabilisation k N t').P from Q))
    (hne : φ ≠ 0) :
    ∃ c : kˣ, ∀ P : MvPolynomial (crossingWeb a b t).Var k,
      φ (Submodule.Quotient.mk (show (crossingStabilisation k N t).P from P)) =
        Submodule.Quotient.mk (show (crossingStabilisation k N t').P from
          (c : k) • ColouredKR.crossingDifferential k N a b positive t t' (Finsupp.single ∅ P) ∅) := by
  obtain ⟨f, F, hf, hF, hFf⟩ := MarkedWeb.exists_isLift_isMorphism φ 1 hφ
  have hat : ∀ i x, Koszul.InCard i x → Koszul.AtLeast i (f x) := fun i x hx S hS =>
    (DFunLike.congr_fun (hFf x) S).symm.trans (hF.atLeast i x hx S hS)
  have hval : ∀ P : MvPolynomial (crossingWeb a b t).Var k,
      φ (Submodule.Quotient.mk (show (crossingStabilisation k N t).P from P)) =
        Submodule.Quotient.mk (show (crossingStabilisation k N t').P from
          f (Finsupp.single ∅ P) ∅) := fun P => by
    have e := hF.value_apply (Finsupp.single ∅ P)
    simp only [Koszul.Stabilisation.value, LinearMap.comp_apply, Submodule.mkQ_apply,
      Finsupp.lapply_apply] at e
    refine (congrArg (fun r => φ (Submodule.Quotient.mk r)) Finsupp.single_eq_same.symm).trans
      (e.symm.trans ?_)
    rw [hFf]
    rfl
  have hD := (ColouredKR.isCrossingDifferential_crossingDifferential k N a b positive).1 t t' hs
  obtain ⟨c, hc⟩ := exists_sub_smul_value_mem hs hf hat hD.1
    (fun _ _ hx => ColouredKR.crossingDifferential_atLeast k hs hx) (hD.2 hN hN')
  have hc0 : c ≠ 0 := by
    rintro rfl
    obtain ⟨P, hP⟩ : ∃ P : MvPolynomial (crossingWeb a b t).Var k,
        φ (Submodule.Quotient.mk (show (crossingStabilisation k N t).P from P)) ≠ 0 := by
      by_contra! hall
      exact hne (LinearMap.ext fun q => by
        obtain ⟨P, rfl⟩ := Submodule.Quotient.mk_surjective _ q
        exact hall P)
    have h0 : f (Finsupp.single ∅ P) ∅ ∈
        Ideal.span (Set.range ((crossingWeb a b t').rowRight k)) := by simpa using hc P
    exact hP ((hval P).trans ((Submodule.Quotient.mk_eq_zero _).2 h0))
  refine ⟨Units.mk0 c hc0, fun P => (hval P).trans ((Submodule.Quotient.eq _).2 ?_)⟩
  exact hc P

variable {n : ℕ} {w w' : List WebStep} {l l' : List ℕ} {K : Type} [Field K] [Algebra k K]
  {x : Fin n → K} {m : FoamCell k} {B : Type} {col : B → ℕ}

/-- **The map of a foam carried to two other webs** along maps of polynomials that keep the rows
and are linear over the boundary, renamed alike. -/
theorem exists_transportedQuotMap (h : wordAct (webAct n) w (some l) = some l')
    (h' : wordAct (webAct n) w' (some l) = some l') {hx : AlgebraicIndependent k x}
    {hl : l.sum ≤ n} (hm : m ∈ cells k (webAct n) FoamGen.reg FoamGen.dom FoamGen.cod (some l) w w')
    {W W' : MarkedWeb B col} {pot : MvPolynomial (Σ b, Fin (col b)) k}
    {hexact : Koszul.IsExact (W.rowRight k)}
    {hW : ∑ r, W.rowLeft k N r * W.rowRight k r = W.boundaryInclusion k pot}
    {hexact' : Koszul.IsExact (W'.rowRight k)}
    {hW' : ∑ r, W'.rowLeft k N r * W'.rowRight k r = W'.boundaryInclusion k pot}
    (ρ : MvPolynomial W.BoundaryVar k →ₐ[k] MvPolynomial (Σ b, Fin (endColour l l' b)) k)
    (σ : MvPolynomial W.Var k →ₐ[k] MvPolynomial (wordWeb h).Var k)
    (π : MvPolynomial (wordWeb h').Var k →ₗ[k] MvPolynomial W'.Var k)
    (hσ : ∀ r, σ (W.boundaryInclusion k r) = (wordWeb h).boundaryInclusion k (ρ r))
    (hπ : ∀ r Q, π ((wordWeb h').boundaryInclusion k (ρ r) * Q) =
      W'.boundaryInclusion k r * π Q)
    (hσI : ∀ P ∈ Ideal.span (Set.range (W.rowRight k)),
      σ P ∈ Ideal.span (Set.range ((wordWeb h).rowRight k)))
    (hπI : ∀ Q ∈ Ideal.span (Set.range ((wordWeb h').rowRight k)),
      π Q ∈ Ideal.span (Set.range (W'.rowRight k))) :
    ∃ φ : (W.stabilisation N pot hexact hW).Quot →ₗ[MvPolynomial W.BoundaryVar k]
        (W'.stabilisation N pot hexact' hW').Quot,
      ∀ P Q, foamQuotMap h h' hx hl N m hm (bimoduleClass h N (σ P)) = bimoduleClass h' N Q →
        φ (Submodule.Quotient.mk (show (W.stabilisation N pot hexact hW).P from P)) =
          Submodule.Quotient.mk (show (W'.stabilisation N pot hexact' hW').P from π Q) := by
  let cls : MvPolynomial W'.Var k → (W'.stabilisation N pot hexact' hW').Quot := fun Q =>
    Submodule.Quotient.mk (show (W'.stabilisation N pot hexact' hW').P from Q)
  have hwd : ∀ Q Q' : MvPolynomial (wordWeb h').Var k,
      bimoduleClass h' N Q = bimoduleClass h' N Q' → cls (π Q) = cls (π Q') :=
    fun Q Q' e => (Submodule.Quotient.eq _).2 (by
      have := hπI _ ((Submodule.Quotient.eq _).1 e)
      rw [map_sub] at this
      exact this)
  choose g hg using fun P : MvPolynomial W.Var k =>
    (show ∃ Q : MvPolynomial (wordWeb h').Var k, bimoduleClass h' N Q =
        foamQuotMap h h' hx hl N m hm (bimoduleClass h N (σ P)) from
      match Submodule.Quotient.mk_surjective _
        (foamQuotMap h h' hx hl N m hm (bimoduleClass h N (σ P))) with
      | ⟨Q, hQ⟩ => ⟨Q, hQ⟩)
  let L : (W.stabilisation N pot hexact hW).P →ₗ[MvPolynomial W.BoundaryVar k]
      (W'.stabilisation N pot hexact' hW').Quot :=
    { toFun := fun P => cls (π (g P))
      map_add' := fun P P' => by
        refine (hwd _ (g P + g P') ?_).trans (congrArg cls (map_add π (g P) (g P')))
        exact (hg (P + P')).trans ((congrArg (fun R =>
            foamQuotMap h h' hx hl N m hm (bimoduleClass h N R))
          (map_add σ (show MvPolynomial W.Var k from P) P')).trans ((map_add (foamQuotMap h h' hx hl
            N m hm) _ _).trans (congrArg₂ (· + ·) (hg P).symm (hg P').symm)))
      map_smul' := fun r P => by
        refine (hwd _ ((wordWeb h').boundaryInclusion k (ρ r) * g P) ?_).trans ?_
        · refine (hg _).trans ?_
          rw [bimoduleClass_boundaryInclusion_mul]
          refine Eq.trans (congrArg (fun Q => foamQuotMap h h' hx hl N m hm (bimoduleClass h N Q))
            ((map_mul σ (W.boundaryInclusion k r) P).trans (congrArg (· * σ P) (hσ r)))) ?_
          rw [bimoduleClass_boundaryInclusion_mul, map_smul]
          exact congrArg (ρ r • ·) (hg P).symm
        · exact congrArg cls (hπ r (g P)) }
  refine ⟨Submodule.liftQ _ L fun P hP => LinearMap.mem_ker.2 ?_, fun P Q e => ?_⟩
  · refine (hwd _ 0 ((hg P).trans ?_)).trans (congrArg cls (map_zero π))
    rw [show bimoduleClass h N (σ P) = 0 from (Submodule.Quotient.mk_eq_zero _).2 (hσI P hP),
      map_zero]
    rfl
  · exact hwd _ Q ((hg P).trans e)

end FoamCat

end
