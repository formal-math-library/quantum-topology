/-
The Crane–Yetter state sum of graded lines as a sum over the second cohomology.
-/
import Canon.Lemmas.AlgebraicTopology.CohomologyRing
import Canon.Lemmas.FurtherTheory.CraneYetter.LineStateSum
import Canon.Lemmas.FurtherTheory.CraneYetter.SimplicialCocycles

/-!
# The state sum of graded lines and cup squares

For the graded vector spaces of a finite abelian group `A` whose braiding is a bicharacter `c`,
the state sum of a triangulated oriented space `X` is `|H⁰(X; A)| / |H¹(X; A)|` times the sum over
the classes `x` of `H²(X; A)` of the value of the square `x ∪ x`, read through `c`, on the
fundamental cycle.  So it depends on neither the triangulation nor the numbering of its vertices.

## Main results

* `FurtherTheory.LineStateSum.stateSum_eq_finsum_cohomology`: the formula.
-/

universe u v

open CategoryTheory MonoidalCategory Module groupCohomology groupCohomology.mulAbelianCocycles₃
open TensorCat TensorCat.VecG AlgebraicTopology CraneYetter

namespace FurtherTheory.LineStateSum

open SimplicialCochain

section Sum

variable {A : Type v} [AddCommGroup A] {X : Type} [TopologicalSpace X] {T : TriangulationB X}

/-- In an abelian group the alternating sum of four elements vanishes exactly when the sum of the
even ones is the sum of the odd ones. -/
theorem coboundary_two_eq_zero_iff (f : T.Simplex 2 → A) :
    coboundary T A 2 f = 0 ↔
      ∀ τ : T.Simplex 3, f (τ.face 0) + f (τ.face 2) = f (τ.face 1) + f (τ.face 3) := by
  rw [funext_iff]
  refine forall_congr' fun τ => ?_
  rw [coboundary_apply, Fin.sum_univ_four, Pi.zero_apply, ← sub_eq_zero (b := _ + f (τ.face 3))]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, one_smul, neg_smul,
    show (-1 : ℤ) ^ 2 = 1 from rfl, show ((3 : Fin 4) : ℕ) = 3 from rfl,
    show (-1 : ℤ) ^ 3 = -1 from rfl]
  refine Eq.congr_left ?_
  abel

/-- The 2-cocycles in the multiplicative notation. -/
def cocycleEquivKer : Cocycle T (Multiplicative A) ≃ (coboundary T A 2).ker :=
  (Equiv.arrowCongr (Equiv.refl _) Multiplicative.toAdd).subtypeEquiv fun f => by
    rw [AddMonoidHom.mem_ker, coboundary_two_eq_zero_iff]
    exact Iff.rfl

end Sum

section Square

variable {R : Type*} [CommRing R] {A : Type*} [AddCommGroup A] [Module R A] {C : Type*}
  [AddCommGroup C] [Module R C] (m : A →ₗ[R] A →ₗ[R] C) {X : Type} [TopologicalSpace X]
  {z z' : singularChain X 4}

/-- The square of a cocycle takes the same value on homologous chains. -/
theorem square_eq_of_boundary (φ : singularCocyclesB R X A 2) {w : singularChain X 5}
    (hw : singularChainBoundary X 5 w = z' - z) :
    Finsupp.linearCombination ℤ (cochainCup m 2 2 φ.1 φ.1) z' =
      Finsupp.linearCombination ℤ (cochainCup m 2 2 φ.1 φ.1) z := by
  have h := LinearMap.congr_fun (linearCombination_comp_singularBoundarySucc R
    (cochainCup m 2 2 φ.1 φ.1 : singularCochain X C 4)) w
  have h0 : singularCoboundary R X C 4 (cochainCup m 2 2 φ.1 φ.1) = 0 :=
    mem_singularCocycles_iff.1 (cochainCup_mem_singularCocycles m φ.2 φ.2)
  rw [h0, LinearMap.comp_apply] at h
  change Finsupp.linearCombination ℤ _ (singularChainBoundary X 5 w) = _ at h
  rw [hw, map_sub, Finsupp.linearCombination_zero_apply] at h
  exact sub_eq_zero.1 h

/-- The squares of two cocycles of one class take the same value on a cycle. -/
theorem square_eq_of_mk_eq (hz : singularChainBoundary X 4 z = 0)
    {φ ψ : singularCocyclesB R X A 2}
    (h : (Submodule.Quotient.mk φ : singularCohomologyB R X A 2) = Submodule.Quotient.mk ψ) :
    Finsupp.linearCombination ℤ (cochainCup m 2 2 φ.1 φ.1) z =
      Finsupp.linearCombination ℤ (cochainCup m 2 2 ψ.1 ψ.1) z := by
  have h' := congrArg (fun x => cupProductB m x x) h
  rw [cupProductB_mk_mk, cupProductB_mk_mk] at h'
  obtain ⟨η, hη⟩ := mem_singularCoboundaries_succ_iff.1 (singularCohomologyB.mk_eq_mk_iff.1 h')
  have key := LinearMap.congr_fun (linearCombination_comp_singularBoundarySucc R η) z
  rw [hη, LinearMap.comp_apply] at key
  change Finsupp.linearCombination ℤ _ (singularChainBoundary X 4 z) = _ at key
  rw [hz, map_zero] at key
  have hsub : ∀ {ι : Type} (f g : ι → C) (y : ι →₀ ℤ), Finsupp.linearCombination ℤ (f - g) y =
      Finsupp.linearCombination ℤ f y - Finsupp.linearCombination ℤ g y := fun f g y => by
    simp only [Finsupp.linearCombination_apply, Finsupp.sum, Pi.sub_apply, smul_sub,
      Finset.sum_sub_distrib]
  exact sub_eq_zero.1 ((hsub _ _ z).symm.trans key.symm)

end Square

section StateSum

variable {k : Type u} [Field k] {A : Type} [AddCommGroup A]
  {ζ : mulAbelianCocycles₃ (Multiplicative A) kˣ}

/-- The braiding of graded lines with trivial associator as a bilinear pairing of the degrees. -/
def braidPairing (hζ : ∀ a b c, ζ.1.1 a b c = 1) : A →ₗ[ℤ] A →ₗ[ℤ] Additive kˣ :=
  (AddMonoidHom.mk' (fun a => (AddMonoidHom.mk' (fun b => Additive.ofMul
      (ζ.1.2 (Multiplicative.ofAdd a) (Multiplicative.ofAdd b)))
    (braid_mul_right hζ _)).toIntLinearMap) fun _ _ => LinearMap.ext fun _ =>
      braid_mul_left hζ _ _ _).toIntLinearMap

/-- The value of the pairing. -/
theorem braidPairing_apply (hζ : ∀ a b c, ζ.1.1 a b c = 1) (a b : A) :
    braidPairing hζ a b =
      Additive.ofMul (ζ.1.2 (Multiplicative.ofAdd a) (Multiplicative.ofAdd b)) :=
  rfl

variable {X : Type} [TopologicalSpace X] {T : TriangulationB X}

/-- The first three vertices of a 4-simplex span its face opposite to the last two. -/
theorem map_frontFace_toSSet (s : T.Simplex 4) :
    (TopCat.toSSet.obj (TopCat.of X)).map (frontFace 2 4).op s.toSSet =
      ((s.face 4).face 3).toSSet := by
  have h : frontFace 2 4 = SimplexCategory.δ (3 : Fin 4) ≫ SimplexCategory.δ (4 : Fin 5) := by
    ext i
    fin_cases i <;> rfl
  rw [← TriangulationB.Simplex.toSSet_δ, ← TriangulationB.Simplex.toSSet_δ, h, op_comp,
    Functor.map_comp]
  rfl

/-- The last three vertices of a 4-simplex span its face opposite to the first two. -/
theorem map_backFace_toSSet (s : T.Simplex 4) :
    (TopCat.toSSet.obj (TopCat.of X)).map (backFace 2 4).op s.toSSet =
      ((s.face 0).face 0).toSSet := by
  have h : backFace 2 4 = SimplexCategory.δ (0 : Fin 4) ≫ SimplexCategory.δ (0 : Fin 5) := by
    ext i
    fin_cases i <;> rfl
  rw [← TriangulationB.Simplex.toSSet_δ, ← TriangulationB.Simplex.toSSet_δ, h, op_comp,
    Functor.map_comp]
  rfl

/-- The cup square of a singular cochain on the fundamental chain of an oriented triangulation. -/
theorem linearCombination_cochainCup_singularChain {R : Type*} [CommRing R] {A C : Type*}
    [AddCommGroup A] [Module R A] [AddCommGroup C] [Module R C] (m : A →ₗ[R] A →ₗ[R] C)
    (oT : T.Orientation 4) (φ : singularCochain X A 2) :
    Finsupp.linearCombination ℤ (cochainCup m 2 2 φ φ) oT.singularChain =
      ∑ s : T.Simplex 4, ((oT.sign s : ℤˣ) : ℤ) •
        m (φ ((s.face 4).face 3).toSSet) (φ ((s.face 0).face 0).toSSet) := by
  rw [TriangulationB.Orientation.singularChain, map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finsupp.linearCombination_single, ← map_frontFace_toSSet, ← map_backFace_toSSet]
  rfl

/-- The value of a 2-cocycle on the triangles that restricts a singular cocycle. -/
theorem ofMul_cupValue (hζ : ∀ a b c, ζ.1.1 a b c = 1) (oT : T.Orientation 4)
    (φ : singularCochain X A 2) (g : Cocycle T (Multiplicative A))
    (hg : ∀ s, g.1 s = Multiplicative.ofAdd (φ s.toSSet)) :
    Additive.ofMul (cupValue ζ oT g) =
      Finsupp.linearCombination ℤ (cochainCup (braidPairing hζ) 2 2 φ φ) oT.singularChain := by
  rw [linearCombination_cochainCup_singularChain, cupValue, ofMul_prod]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [hg, hg, braidPairing_apply]
  rfl

open Classical in
/-- **The state sum of graded lines is a sum over the second cohomology.**  For a finite abelian
group `A` with a bicharacter as braiding the state sum of a triangulated oriented space is
`|H⁰| / |H¹|` times the sum of the values `Q x` of the squares of the classes `x` of degree two on
the fundamental chain. -/
theorem stateSum_eq_finsum_cohomology [Finite A] {R : Type*} [CommRing R] [Module R A]
    (hζ : ∀ a b c, ζ.1.1 a b c = 1)
    (S : SimpleClass (VecG k (toCocycle ζ)) → VecG k (toCocycle ζ))
    (B : ∀ a b c, Basis (Fin (finrank k (S a ⊗ S b ⟶ S c))) k (S a ⊗ S b ⟶ S c))
    (hS : ∀ a, ∃ _ : Simple (S a), SimpleClass.mk (S a) = a) (hA : (Nat.card A : k) ≠ 0)
    (oT : T.Orientation 4) {Q : singularCohomologyB R X A 2 → kˣ}
    (hQ : ∀ φ : singularCocyclesB R X A 2, Additive.ofMul (Q (Submodule.Quotient.mk φ)) =
      Finsupp.linearCombination ℤ (cochainCup (braidPairing hζ) 2 2 φ.1 φ.1) oT.singularChain) :
    IsStateSum.stateSum k (twist ζ) S B oT =
      (Nat.card (singularCohomologyB R X A 0) : k) / Nat.card (singularCohomologyB R X A 1) *
        ∑ᶠ x, (Q x : k) := by
  have : T2Space X := T.toHomeomorph.t2Space
  let r : singularCohomologyB R X A 2 → singularCocyclesB R X A 2 :=
    Function.surjInv (Submodule.Quotient.mk_surjective _)
  have hr : ∀ x, Submodule.Quotient.mk (r x) = x :=
    Function.surjInv_eq (Submodule.Quotient.mk_surjective _)
  let e : singularCohomologyB R X A 2 × (coboundary T A 1).range ≃ Cocycle T (Multiplicative A) :=
    (Equiv.ofBijective _ (bijective_restrict_add R (T := T) hr)).trans cocycleEquivKer.symm
  have he : ∀ p, cupValue ζ oT (e p) = Q p.1 := by
    rintro ⟨x, -, η, rfl⟩
    obtain ⟨η, rfl⟩ := restrict_surjective 1 η
    let φ : singularCocyclesB R X A 2 := r x + ⟨singularCoboundary R X A 1 η,
      mem_singularCocycles_of_mem_singularCoboundaries R X A _
        (mem_singularCoboundaries_succ_iff.2 ⟨η, rfl⟩)⟩
    have hφ : (Submodule.Quotient.mk φ : singularCohomologyB R X A 2) = x := by
      refine Eq.trans (singularCohomologyB.mk_eq_mk_iff.2 ?_) (hr x)
      exact mem_singularCoboundaries_succ_iff.2 ⟨η, (add_sub_cancel_left _ _).symm⟩
    have h := hQ φ
    rw [hφ, ← ofMul_cupValue hζ oT φ.1 (e (x, ⟨_, _, rfl⟩)) fun s => ?_] at h
    · exact (Additive.ofMul.injective h).symm
    · exact congrArg (fun f => Multiplicative.ofAdd (restrict T A 2 (r x).1 s + f s))
        (restrict_singularCoboundary R η).symm
  have hfin : Finite (Cocycle T (Multiplicative A)) :=
    inferInstanceAs (Finite {g : T.Simplex 2 → Multiplicative A // _})
  have hfin' : Finite (singularCohomologyB R X A 2) := by
    have := Finite.of_equiv _ e.symm
    exact Finite.of_surjective (Prod.fst : _ × (coboundary T A 1).range → _) Prod.fst_surjective
  have hsum : ∑ᶠ g : Cocycle T (Multiplicative A), (cupValue ζ oT g : k) =
      Nat.card (coboundary T A 1).range * ∑ᶠ x, (Q x : k) := by
    have := Fintype.ofFinite (singularCohomologyB R X A 2)
    have := Fintype.ofFinite (coboundary T A 1).range
    rw [← finsum_comp_equiv e, finsum_eq_sum_of_fintype, Fintype.sum_prod_type,
      finsum_eq_sum_of_fintype, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [he, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card]
  have hcount := congrArg (Nat.cast : ℕ → k) (natCard_range_coboundary_one (T := T) (A := A) R)
  push_cast at hcount
  have h1 : (Nat.card (singularCohomologyB R X A 1) : k) ≠ 0 := by
    intro h0
    have h := natCard_ker_mul_natCard_range (T := T) (A := A) 1
    rw [natCard_ker_coboundary_succ R 0] at h
    have h' := congrArg (Nat.cast : ℕ → k) h
    push_cast at h'
    rw [h0, zero_mul, zero_mul] at h'
    exact pow_ne_zero _ hA h'.symm
  rw [stateSum_line hζ S B hS oT, hsum, Nat.card_congr Multiplicative.toAdd, ← mul_assoc]
  congr 1
  rw [eq_div_iff h1, zpow_sub₀ hA, zpow_natCast, zpow_natCast, div_mul_eq_mul_div,
    div_mul_eq_mul_div, div_eq_iff (pow_ne_zero _ hA)]
  linear_combination hcount

end StateSum

end FurtherTheory.LineStateSum
