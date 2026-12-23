/-
Velocities of holonomies along families in the level set.
-/
import Canon.Geometry.Manifold.QuasiHamiltonian.FusionProduct
import Canon.Lemmas.Geometry.Manifold.QuasiHamiltonian.FusedWord
import Canon.Lemmas.Geometry.Manifold.QuasiHamiltonian.HolonomyVelocity
import Canon.Lemmas.Geometry.Manifold.QuasiHamiltonian.ModuliSpace
import Canon.Lemmas.Goldman.Parabolic.RelativeFundamentalClass
import Canon.Lemmas.Surface.TypeCompact
import Canon.Surface.CompactOriented

/-!
# Holonomy velocities and parabolic cohomology

For a family in the level set of `∏ ⁅aᵢ, bᵢ⁆ ∏ cⱼ` in the product of handles and classes that
is transverse to the orbits and spans, with them, the tangent spaces of the level set, the
velocities of the holonomies give all classes of parabolic cocycles, each once, and the pullback
of the fusion product form is the cup pairing on the relative fundamental class.

## Main results

* `LieGroup.fusionProductForm_eq_fusedForm`.
* `LieGroup.moduli_cohomology_clauses`.
-/

open Set Function QuasiHamiltonian
open scoped Manifold ContDiff commutatorElement

universe u v w

noncomputable section

namespace LieGroup

variable {E H G : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]

omit [LieGroup I ∞ G] in
/-- The fusion product form is the iterated fusion. -/
theorem fusionProductForm_eq_fusedForm {F K : Type w} {M : Type v} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [TopologicalSpace K] (J : ModelWithCorners ℝ F K) [TopologicalSpace M]
    [ChartedSpace K M] [IsManifold J ∞ M] (m : OrthogonalStructure I G)
    (T : List (((x : M) → TangentSpace J x [⋀^Fin 2]→L[ℝ] ℝ) × (M → G))) :
    m.fusionProductForm J T = m.fusedForm J T := by
  induction T with
  | nil => rfl
  | cons q T ih => simp only [OrthogonalStructure.fusionProductForm,
      OrthogonalStructure.fusedForm, ih]

variable (m : OrthogonalStructure I G) {g r : ℕ}
  {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {k : ℕ} {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin k)) M] [IsManifold (𝓡 k) ∞ M] [MulAction G M]
  [ContMDiffSMul I (𝓡 k) ∞ G M] {ab : Fin g → M → G × G} {c : Fin r → M → G}
  {τ : Fin r → (p : M) → TangentSpace (𝓡 k) p [⋀^Fin 2]→L[ℝ] ℝ}

/-- The clauses on cohomology of a family in the level set, at one parameter. -/
theorem moduli_cohomology_clauses
    (hab : ∀ i, ContMDiff (𝓡 k) (I.prod I) ∞ (ab i))
    (hc : ∀ j, ContMDiff (𝓡 k) I ∞ (c j))
    (himm : ∀ p (v : TangentSpace (𝓡 k) p),
      (∀ i, mfderiv (𝓡 k) (I.prod I) (ab i) p v = 0) →
      (∀ j, mfderiv (𝓡 k) I (c j) p v = 0) → v = 0)
    (hsur : ∀ (p : M) (X : Fin g → E × E) (ξ : Fin r → E), ∃ v : TangentSpace (𝓡 k) p,
      (∀ i, mfderiv (𝓡 k) (I.prod I) (ab i) p v = X i) ∧
      ∀ j, mfderiv (𝓡 k) I (c j) p v =
        mfderiv I I (fun h : G => h * c j p * h⁻¹) 1 (ξ j))
    (hrange : ∀ (p : M) (v : TangentSpace (𝓡 k) p) j, ∃ ξ : E,
      mfderiv (𝓡 k) I (c j) p v =
        mfderiv I I (fun h : G => h * c j p * h⁻¹) 1 ξ)
    (hτ : ∀ j, m.IsConjugacyClassForm (𝓡 k) (c j) (τ j))
    (heqab : ∀ (h : G) p i,
      ab i (h • p) = (h * (ab i p).1 * h⁻¹, h * (ab i p).2 * h⁻¹))
    (heqc : ∀ (h : G) p j, c j (h • p) = h * c j p * h⁻¹)
    (σ : Surface.CompactOriented S g r) {x : S} {a b : Fin g → FundamentalGroup.Concat S x}
    {ℓ : Fin r → FundamentalGroup.Concat S x}
    (hgen : Surface.IsStandardGeneratorSystem σ.orientation x a b ℓ)
    {n : ℕ} {B : Type*} [TopologicalSpace B] [ChartedSpace (EuclideanSpace ℝ (Fin n)) B]
    {f : B → {p : M //
      (List.ofFn fun i => ⁅(ab i p).1, (ab i p).2⁆).prod * (List.ofFn fun j => c j p).prod = 1}}
    {φ : B → FundamentalGroup.Concat S x →* G} {w : B}
    (hf : MDifferentiableAt (𝓡 n) (𝓡 k) (fun w => (f w).1) w)
    (hφ₁ : ∀ w i, φ w (a i) = (ab i (f w).1).1 ∧ φ w (b i) = (ab i (f w).1).2)
    (hφ₂ : ∀ w j, φ w (ℓ j) = c j (f w).1)
    (htrans : ∀ (v : TangentSpace (𝓡 n) w) (ξ : E), mfderiv (𝓡 n) (𝓡 k) (fun w => (f w).1) w v =
        infinitesimalAt (G := G) I (𝓡 k) (f w).1 ξ → v = 0)
    (hspan : ∀ y : TangentSpace (𝓡 k) (f w).1, mfderiv (𝓡 k) I (fun p =>
      (List.ofFn fun i => ⁅(ab i p).1, (ab i p).2⁆).prod * (List.ofFn fun j => c j p).prod)
        (f w).1 y = 0 →
        ∃ (v : TangentSpace (𝓡 n) w) (ξ : E), y = mfderiv (𝓡 n) (𝓡 k) (fun w => (f w).1) w v +
          infinitesimalAt (G := G) I (𝓡 k) (f w).1 ξ) :
    let Ad := fun γ => LieGroup.adRepresentation I G (φ w γ)
    let u : TangentSpace (𝓡 n) w → FundamentalGroup.Concat S x → GroupLieAlgebra I G :=
      fun v γ => Manifold.pullback (𝓡 n) I (fun w' => φ w' γ) (rightMaurerCartan I) w ![v]
    (∀ v, (∃ z, ∀ γ, u v γ = z - Ad γ z) → v = 0) ∧
    (∀ U : FundamentalGroup.Concat S x → GroupLieAlgebra I G,
      (∀ γ δ, U (γ * δ) = U γ + Ad γ (U δ)) →
      (∀ j, ∃ ξ, U (ℓ j) = ξ - Ad (ℓ j) ξ) →
      ∃ v z, ∀ γ, U γ = u v γ + (z - Ad γ z)) ∧
    ∀ v v',
      (∀ γ δ, u v (γ * δ) = u v γ + Ad γ (u v δ)) ∧
      (∀ j, ∃ ξ, u v (ℓ j) = ξ - Ad (ℓ j) ξ) ∧
      ∀ z ξ, Goldman.IsRelativeFundamentalGroupCycle σ.orientation x ℓ z →
        (∀ j, u v (ℓ j) = ξ j - Ad (ℓ j) (ξ j)) →
        Manifold.pullback (𝓡 n) (𝓡 k) (fun w => (f w).1) (m.fusionProductForm (𝓡 k)
          ((List.ofFn fun i => (Manifold.pullback (𝓡 k) (I.prod I) (ab i)
              m.fusedDoubleForm, fun p : M => ⁅(ab i p).1, (ab i p).2⁆)) ++
            List.ofFn fun j => (τ j, c j))) w ![v, v'] =
          Goldman.parabolicCupPairing I m.form (φ w) z ℓ ξ (u v) (u v') := by
  intro Ad u
  set p := (f w).1 with hp
  let A : Fin g → M → G := fun i q => (ab i q).1
  let B' : Fin g → M → G := fun i q => (ab i q).2
  let C : Fin r → M → G := c
  let R := fun (Φ : M → G) (y : TangentSpace (𝓡 k) p) => rightMomentDeriv I (𝓡 k) Φ p y
  have hab' := fun i => (hab i).mdifferentiable (n := ∞) (by simp) p
  have hA : ∀ i, MDifferentiableAt (𝓡 k) I (A i) p := fun i => (hab' i).fst
  have hB : ∀ i, MDifferentiableAt (𝓡 k) I (B' i) p := fun i => (hab' i).snd
  have hC : ∀ j, MDifferentiableAt (𝓡 k) I (C j) p := fun j =>
    (hc j).mdifferentiable (by simp) p
  let s := Sum.elim (Sum.elim a b) ℓ
  have hs : Surjective (FreeGroup.lift s) := hgen.isPresentedBySurfaceRelation.1
  have hgens : ∀ (V : FundamentalGroup.Concat S x → E) (V' : _ → E),
      (∀ i, V (a i) = V' (a i)) → (∀ i, V (b i) = V' (b i)) → (∀ j, V (ℓ j) = V' (ℓ j)) →
      ∀ i, V (s i) = V' (s i) := fun V V' h₁ h₂ h₃ i => by
    rcases i with (i | i) | j
    exacts [h₁ i, h₂ i, h₃ j]
  let u' : TangentSpace (𝓡 n) w → FundamentalGroup.Concat S x → E := u
  -- the velocities of the holonomies
  have hval : ∀ (Φ : M → G) γ, MDifferentiableAt (𝓡 k) I Φ p → (∀ z, φ z γ = Φ (f z).1) →
      MDifferentiableAt (𝓡 n) I (fun z => φ z γ) w ∧
        ∀ v, u' v γ = R Φ (mfderiv (𝓡 n) (𝓡 k) (fun w => (f w).1) w v) := fun Φ γ hΦ he => by
    have e : (fun z => φ z γ) = Φ ∘ fun w => (f w).1 := funext he
    refine ⟨e ▸ hΦ.comp w hf, fun v => ?_⟩
    show Manifold.pullback (𝓡 n) I (fun z => φ z γ) (rightMaurerCartan I) w ![v] = _
    rw [pullback_rightMaurerCartan_eq_adjointEquiv]
    show rightMomentDeriv I (𝓡 n) (fun z => φ z γ) w v = _
    rw [e]
    exact rightMomentDeriv_comp hΦ hf v
  have ha' := fun i => hval (A i) (a i) (hA i) fun z => (hφ₁ z i).1
  have hb' := fun i => hval (B' i) (b i) (hB i) fun z => (hφ₁ z i).2
  have hℓ' := fun j => hval (C j) (ℓ j) (hC j) fun z => hφ₂ z j
  have hdiff : ∀ γ, MDifferentiableAt (𝓡 n) I (fun z => φ z γ) w :=
    mdifferentiableAt_hom_apply hs fun i => by
      rcases i with (i | i) | j
      exacts [(ha' i).1, (hb' i).1, (hℓ' j).1]
  have hu : ∀ v γ, u' v γ = rightMomentDeriv I (𝓡 n) (fun z => φ z γ) w v := fun v γ =>
    pullback_rightMaurerCartan_eq_adjointEquiv _ w v
  have hcoc : ∀ v γ δ, u' v (γ * δ) = u' v γ + adjointEquiv I (φ w γ) (u' v δ) := fun v γ δ => by
    rw [hu, hu, hu]
    exact rightMomentDeriv_hom_mul hdiff v γ δ
  have hcob : ∀ (z : E) γ δ, z - adjointEquiv I (φ w (γ * δ)) z =
      (z - adjointEquiv I (φ w γ) z) +
        adjointEquiv I (φ w γ) (z - adjointEquiv I (φ w δ) z) := fun z γ δ => by
    have e : ∀ c d : G, adjointEquiv I (c * d) z = adjointEquiv I c (adjointEquiv I d z) :=
      fun c d => adjointRep_mul c d z
    rw [map_mul, map_sub, e]
    abel
  -- generating fields
  have hR : ∀ (Φ : M → G), MDifferentiableAt (𝓡 k) I Φ p →
      (∀ h : G, Φ (h • p) = h * Φ p * h⁻¹) → ∀ ξ : E,
      R Φ (infinitesimalAt (G := G) I (𝓡 k) p ξ) = ξ - adjointEquiv I (Φ p) ξ :=
    fun Φ hΦ he ξ => rightMomentDeriv_infinitesimalAt hΦ he ξ
  have hRA := fun i => hR (A i) (hA i) fun h => congrArg Prod.fst (heqab h p i)
  have hRB := fun i => hR (B' i) (hB i) fun h => congrArg Prod.snd (heqab h p i)
  have hRC := fun j => hR (C j) (hC j) fun h => heqc h p j
  have hφp : ∀ i, φ w (a i) = A i p ∧ φ w (b i) = B' i p := hφ₁ w
  have hφℓ : ∀ j, φ w (ℓ j) = C j p := hφ₂ w
  -- a tangent vector is fixed by its right logarithmic derivatives
  have hzero : ∀ y : TangentSpace (𝓡 k) p, (∀ i, R (A i) y = 0) → (∀ i, R (B' i) y = 0) →
      (∀ j, R (C j) y = 0) → y = 0 := fun y h₁ h₂ h₃ => by
    refine himm p y (fun i => ?_) fun j => (rightMomentDeriv_eq_zero_iff _ _ _).1 (h₃ j)
    have e₁ := (rightMomentDeriv_eq_zero_iff _ _ _).1 (h₁ i)
    have e₂ := (rightMomentDeriv_eq_zero_iff _ _ _).1 (h₂ i)
    have c₁ := mfderiv_comp_apply (I'' := I) (g := Prod.fst) (f := (ab i)) p
      mdifferentiableAt_fst (hab' i) y
    have c₂ := mfderiv_comp_apply (I'' := I) (g := Prod.snd) (f := (ab i)) p
      mdifferentiableAt_snd (hab' i) y
    rw [mfderiv_fst] at c₁
    rw [mfderiv_snd] at c₂
    exact Prod.ext (c₁.symm.trans e₁) (c₂.symm.trans e₂)
  refine ⟨?_, ?_, ?_⟩
  · rintro v ⟨z, hz⟩
    refine htrans v z (sub_eq_zero.1 (hzero _ (fun i => ?_) (fun i => ?_) fun j => ?_))
    · show R (A i) _ = 0
      simp only [R, map_sub]
      rw [sub_eq_zero]
      refine ((ha' i).2 v).symm.trans ((hz (a i)).trans ?_)
      refine Eq.trans ?_ (hRA i z).symm
      rw [← (hφp i).1]
      rfl
    · show R (B' i) _ = 0
      simp only [R, map_sub]
      rw [sub_eq_zero]
      refine ((hb' i).2 v).symm.trans ((hz (b i)).trans ?_)
      refine Eq.trans ?_ (hRB i z).symm
      rw [← (hφp i).2]
      rfl
    · show R (C j) _ = 0
      simp only [R, map_sub]
      rw [sub_eq_zero]
      refine ((hℓ' j).2 v).symm.trans ((hz (ℓ j)).trans ?_)
      refine Eq.trans ?_ (hRC j z).symm
      rw [← hφℓ j]
      rfl
  · intro U₀ hU hUℓ
    let U : FundamentalGroup.Concat S x → E := U₀
    have hU' : ∀ γ δ, U (γ * δ) = U γ + adjointEquiv I (φ w γ) (U δ) := hU
    choose ξ hξ using hUℓ
    obtain ⟨y, hy₁, hy₂⟩ := hsur p (fun i =>
      (mfderiv I I (fun h : G => h * A i p) 1 (U (a i)),
        mfderiv I I (fun h : G => h * B' i p) 1 (U (b i)))) ξ
    have hinv : ∀ (c : G) (z : E), rightMomentDeriv I I (id : G → G) c
        (mfderiv I I (fun h : G => h * c) 1 z) = z := fun c z => by
      have e := rightMomentDeriv_mul (I := I) (J := I) (Φ := (id : G → G)) (Ψ := fun _ => c)
        (x := 1) mdifferentiableAt_id mdifferentiableAt_const z
      have e' := rightMomentDeriv_comp (I := I) (J := I) (J' := I) (Φ := (id : G → G))
        (f := fun h : G => h * c) (x := 1) mdifferentiableAt_id (mdifferentiableAt_mul_const c 1) z
      rw [one_mul] at e'
      have e₁ : rightMomentDeriv I I (id : G → G) (1 : G) z = z := by
        show adjointEquiv I (1 : G) (momentDeriv I I (id : G → G) 1 z) = z
        refine (congrArg (adjointEquiv I (1 : G))
          (momentDeriv_eq_mfderiv (Φ := (id : G → G)) mdifferentiableAt_id z)).trans ?_
        rw [show (fun y : G => ((id : G → G) 1)⁻¹ * (id : G → G) y) = id from
          funext fun y => by simp, mfderiv_id]
        exact adjointRep_one z
      have e₂ : rightMomentDeriv I I (fun _ : G => c) (1 : G) z = 0 :=
        (congrArg (adjointEquiv I c) (momentDeriv_const c 1 z)).trans (map_zero _)
      rw [e₁, e₂, map_zero, add_zero] at e
      exact e'.symm.trans e
    have hyA : ∀ i, R (A i) y = U (a i) := fun i => by
      have c₁ := mfderiv_comp_apply (I'' := I) (g := Prod.fst) (f := (ab i)) p
        mdifferentiableAt_fst (hab' i) y
      rw [mfderiv_fst] at c₁
      refine (rightMomentDeriv_comp (Φ := (id : G → G)) (f := A i) mdifferentiableAt_id (hA i)
        y).trans ?_
      refine (congrArg (rightMomentDeriv I I (id : G → G) (A i p))
        (c₁.trans (congrArg Prod.fst (hy₁ i)))).trans ?_
      exact hinv _ _
    have hyB : ∀ i, R (B' i) y = U (b i) := fun i => by
      have c₁ := mfderiv_comp_apply (I'' := I) (g := Prod.snd) (f := (ab i)) p
        mdifferentiableAt_snd (hab' i) y
      rw [mfderiv_snd] at c₁
      refine (rightMomentDeriv_comp (Φ := (id : G → G)) (f := B' i) mdifferentiableAt_id (hB i)
        y).trans ?_
      refine (congrArg (rightMomentDeriv I I (id : G → G) (B' i p))
        (c₁.trans (congrArg Prod.snd (hy₁ i)))).trans ?_
      exact hinv _ _
    have hyC : ∀ j, R (C j) y = U (ℓ j) := fun j => by
      refine (rightMomentDeriv_comp (Φ := (id : G → G)) (f := C j) mdifferentiableAt_id (hC j)
        y).trans ?_
      refine (congrArg (rightMomentDeriv I I (id : G → G) (C j p)) (hy₂ j)).trans ?_
      refine (rightMomentDeriv_conj _ _).trans (Eq.trans ?_ (hξ j).symm)
      rw [← hφℓ j]
      rfl
    have hL : ∀ l ∈ handleLetters A B' ++ List.ofFn C, MDifferentiableAt (𝓡 k) I l p := by
      simp only [handleLetters, List.mem_append, List.mem_flatten, List.mem_ofFn]
      rintro l (⟨_, ⟨i, rfl⟩, hl⟩ | ⟨j, rfl⟩)
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl | rfl | rfl
        exacts [hA i, hB i, ((contMDiffAt_id.inv).mdifferentiableAt (n := ∞) (by simp)).comp
            p (hA i),
          ((contMDiffAt_id.inv).mdifferentiableAt (n := ∞) (by simp)).comp p (hB i)]
      · exact hC j
    let Φ : M → G := fun p =>
      (List.ofFn fun i => ⁅(ab i p).1, (ab i p).2⁆).prod * (List.ofFn fun j => c j p).prod
    have hword : mfderiv (𝓡 k) I Φ p y = 0 := by
      have e : (handleLetters A B' ++ List.ofFn C).prod = Φ := by
        funext q
        simp [Φ, handleLetters, A, B', C, Pi.list_prod_apply, List.map_flatten, List.map_ofFn,
          List.prod_flatten, Function.comp_def, commutatorElement_def, mul_assoc]
      suffices h : mfderiv (𝓡 k) I (handleLetters A B' ++ List.ofFn C).prod p y = 0 by
        rw [e] at h
        exact h
      rw [mfderiv_list_prod_eq_zero_iff hL]
      have hrel : (handleLetters a b ++ List.ofFn ℓ).prod = 1 := by
        rw [List.prod_append, prod_handleLetters]
        exact hgen.isPresentedBySurfaceRelation.relation
      refine Eq.trans ?_ ((congrArg U hrel).trans
        (Goldman.cocycle_one (ρ := (adjointModelRep G I).comp (φ w)) hU'))
      rw [← wordCocycle_id (ρ := (adjointModelRep G I).comp (φ w)) hU', wordCocycle_comp]
      refine (wordCocycle_eq_of_forall₂ (adjointModelRep G I) ?_).symm
      refine List.rel_append ((forall₂_handleLetters
        (R := fun γ l => MDifferentiableAt (𝓡 k) I l p ∧ φ w γ = l p ∧ U γ = R l y)
        (fun γ l ⟨hl, he, hUγ⟩ =>
          ⟨((contMDiffAt_id.inv).mdifferentiableAt (n := ∞) (by simp)).comp p hl,
            by rw [map_inv, he]; rfl,
            by
              rw [Goldman.cocycle_inv (ρ := (adjointModelRep G I).comp (φ w)) hU']
              simp only [R, rightMomentDeriv_inv hl, hUγ, MonoidHom.coe_comp, comp_apply,
                map_inv, he]
              rfl⟩)
        (fun i => ⟨hA i, (hφp i).1, (hyA i).symm⟩)
        fun i => ⟨hB i, (hφp i).2, (hyB i).symm⟩).imp fun γ l h => h.2) ?_
      exact List.forall₂_iff_get.2 ⟨by simp, fun i h₁ h₂ => by
        simp only [List.get_ofFn]
        exact ⟨hφℓ _, (hyC _).symm⟩⟩
    obtain ⟨v, z, hvz⟩ := hspan y hword
    refine ⟨v, z, eq_of_cocycle_of_generators (ψ := φ w) (U := U)
      (V := fun γ => u' v γ + (z - adjointEquiv I (φ w γ) z)) hs hU' (fun γ δ => ?_)
      (hgens U (fun γ => u' v γ + (z - adjointEquiv I (φ w γ) z))
        (fun i => ?_) (fun i => ?_) fun j => ?_)⟩
    · show u' v (γ * δ) + (z - adjointEquiv I (φ w (γ * δ)) z) =
        u' v γ + (z - adjointEquiv I (φ w γ) z) +
          adjointEquiv I (φ w γ) (u' v δ + (z - adjointEquiv I (φ w δ) z))
      rw [hcoc, hcob, map_add]
      abel
    · rw [← hyA, hvz]
      simp only [R, map_add]
      refine congrArg₂ (fun s t : E => s + t) ((ha' i).2 v).symm ((hRA i z).trans ?_)
      rw [← (hφp i).1]
    · rw [← hyB, hvz]
      simp only [R, map_add]
      refine congrArg₂ (fun s t : E => s + t) ((hb' i).2 v).symm ((hRB i z).trans ?_)
      rw [← (hφp i).2]
    · rw [← hyC, hvz]
      simp only [R, map_add]
      refine congrArg₂ (fun s t : E => s + t) ((hℓ' j).2 v).symm ((hRC j z).trans ?_)
      rw [← hφℓ j]
  · intro v v'
    have hpar : ∀ v j, ∃ ξ : E, u' v (ℓ j) = ξ - adjointEquiv I (φ w (ℓ j)) ξ := fun v j => by
      obtain ⟨ξ, hξ⟩ := hrange p (mfderiv (𝓡 n) (𝓡 k) (fun w => (f w).1) w v) j
      refine ⟨ξ, ((hℓ' j).2 v).trans ?_⟩
      refine (rightMomentDeriv_comp (Φ := (id : G → G)) (f := C j) mdifferentiableAt_id (hC j)
        _).trans ?_
      refine (congrArg (rightMomentDeriv I I (id : G → G) (C j p)) hξ).trans ?_
      rw [hφℓ j]
      exact rightMomentDeriv_conj _ _
    refine ⟨hcoc v, hpar v, fun z ξ hz hξ => ?_⟩
    choose η hη using hpar v'
    have hcomp : ∀ (v : TangentSpace (𝓡 n) w) j (ζ : E),
        u' v (ℓ j) = ζ - adjointEquiv I (φ w (ℓ j)) ζ →
        mfderiv (𝓡 k) I (C j) p (mfderiv (𝓡 n) (𝓡 k) (fun w => (f w).1) w v) =
          mfderiv I I (fun h : G => h * C j p * h⁻¹) 1 ζ := fun v j ζ hζ => by
      refine eq_of_rightMomentDeriv_eq (hC j) ?_
      rw [rightMomentDeriv_conj, ← hφℓ j, ← hζ]
      exact ((hℓ' j).2 v).symm
    have := σ.isOfType.compactSpace
    have := σ.isOfType.t2Space
    rw [hgen.parabolicCupPairing_eq I hz m.form (fun g X Y => m.adjoint_invariant g X Y) (φ w)
      (hcoc v) (hcoc v') ξ, Manifold.pullback_apply,
      show (fun i => mfderiv (𝓡 n) (𝓡 k) (fun w => (f w).1) w (![v, v'] i)) =
        ![mfderiv (𝓡 n) (𝓡 k) (fun w => (f w).1) w v,
          mfderiv (𝓡 n) (𝓡 k) (fun w => (f w).1) w v'] from
        funext fun i => by fin_cases i <;> rfl,
      fusionProductForm_eq_fusedForm, ← ContinuousAlternatingMap.toBilin_apply]
    refine toBilin_eq_parabolicPairing (a := A) (b := B') (c := C) hA hB
      (fun i => (hφp i).1) (fun i => (hφp i).2) hφℓ
      hgen.isPresentedBySurfaceRelation.relation (hcoc v) (hcoc v')
      (fun i => (ha' i).2 v) (fun i => (hb' i).2 v) (fun j => (hℓ' j).2 v)
      (fun i => (ha' i).2 v') (fun i => (hb' i).2 v') (fun j => (hℓ' j).2 v')
      (η := η) (fun j => ?_) (fun j => ?_) ?_
    · rw [← hφℓ j]
      exact ((hℓ' j).2 v).symm.trans (hξ j)
    · rw [← hφℓ j]
      exact ((hℓ' j).2 v').symm.trans (hη j)
    · have e := fusedForm_handles_punctures (m := m) (a := A) (b := B') (c := C) hA hB hC τ
        (mfderiv (𝓡 n) (𝓡 k) (fun w => (f w).1) w v)
        (mfderiv (𝓡 n) (𝓡 k) (fun w => (f w).1) w v')
      have hpieces : (List.ofFn fun i => (Manifold.pullback (𝓡 k) (I.prod I) (ab i)
            m.fusedDoubleForm, fun q : M => ⁅(ab i q).1, (ab i q).2⁆)) ++
          List.ofFn (fun j => (τ j, c j)) =
          handlePuncturePieces m A B' C τ := by
        rw [← doubleTwoForm_eq_fusedDoubleForm]
        rfl
      rw [hpieces, e, mul_add]
      refine congrArg₂ (fun a b : ℝ => a + b) rfl ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [ContinuousAlternatingMap.toBilin_apply, ← one_div]
      exact hτ j p _ _ (ξ j) (η j) (hcomp v j (ξ j) (hξ j)) (hcomp v' j (η j) (hη j))

end LieGroup

end
