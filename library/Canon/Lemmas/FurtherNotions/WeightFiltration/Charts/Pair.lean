/-
Affine charts of closed sets of pairs of subspaces.
-/
import Canon.Lemmas.FurtherNotions.WeightFiltration.ComplexVariety.Pairs
import Canon.Lemmas.FurtherNotions.WeightFiltration.Charts.Grassmannian

/-!
# Affine charts of a closed set of pairs

A Zariski closed set of pairs of subspaces of a finite-dimensional complex vector space is covered
by finitely many affine charts, so it is a complex variety.  The coordinates are the entries of the
coframes that are the identity on chosen vectors of a basis.

## Main definitions

* `FurtherNotions.WeightFiltration.pairNormalCoord B I J y`: the entries of the two coframes.
* `FurtherNotions.WeightFiltration.pairNormalSet B I J Z`: the chart.

## Main results

* `FurtherNotions.WeightFiltration.isRegularAt_iff_pairNormalCoord`: the regular functions are the
  quotients of polynomials in the coordinates.
* `FurtherNotions.WeightFiltration.exists_affineCover`: finitely many affine charts cover the set.
-/

open Module MvPolynomial Module.Grassmannian Set Topology

noncomputable section

namespace FurtherNotions.WeightFiltration

attribute [local instance] Grassmannian.classicalTopology

section Pair

variable {V : Type} [AddCommGroup V] [Module ℂ V] {D a b : ℕ} (B : Basis (Fin D) ℂ V)
  (I : Fin a → Fin D) (J : Fin b → Fin D) {Z : Set (Grassmannian ℂ V a × Grassmannian ℂ V b)}

/-- The entries of the two coframes of a pair that are the identity on chosen basis vectors. -/
def pairNormalCoord (y : Z) : (Fin a × Fin D) ⊕ (Fin b × Fin D) → ℂ :=
  Sum.elim (normalCoord B I y.1.1) (normalCoord B J y.1.2)

/-- The pairs of subspaces that are complementary to chosen basis vectors. -/
def pairNormalSet (Z : Set (Grassmannian ℂ V a × Grassmannian ℂ V b)) : Set Z :=
  {y | y.1.1 ∈ normalSet B I ∧ y.1.2 ∈ normalSet B J}

theorem isOpen_pairNormalSet : IsOpen (pairNormalSet B I J Z) :=
  ((isOpen_normalSet B I).preimage (continuous_fst.comp continuous_subtype_val)).inter
    ((isOpen_normalSet B J).preimage (continuous_snd.comp continuous_subtype_val))

/-- The forms with given entries. -/
abbrev leftForms (x : (Fin a × Fin D) ⊕ (Fin b × Fin D) → ℂ) : Fin a → Dual ℂ V :=
  rowForms B (Matrix.of (Function.curry (x ∘ Sum.inl)))

/-- The forms with given entries. -/
abbrev rightForms (x : (Fin a × Fin D) ⊕ (Fin b × Fin D) → ℂ) : Fin b → Dual ℂ V :=
  rowForms B (Matrix.of (Function.curry (x ∘ Sum.inr)))

variable {B I J}

theorem isCoframe_leftForms {y : Z} (hy : y ∈ pairNormalSet B I J Z) :
    y.1.1.IsCoframe (leftForms B (pairNormalCoord B I J y)) := by
  obtain ⟨φ, hφ, h⟩ := hy.1
  exact isCoframe_normalCoord hφ h

theorem isCoframe_rightForms {y : Z} (hy : y ∈ pairNormalSet B I J Z) :
    y.1.2.IsCoframe (rightForms B (pairNormalCoord B I J y)) := by
  obtain ⟨φ, hφ, h⟩ := hy.2
  exact isCoframe_normalCoord hφ h

variable (B I J) in
theorem continuous_pairNormalCoord :
    Continuous ((pairNormalSet B I J Z).domRestrict (pairNormalCoord B I J)) := by
  have h1 := (continuousOn_normalCoord B I).comp_continuous
    (continuous_fst.comp (continuous_subtype_val.comp
      (continuous_subtype_val (p := (· ∈ pairNormalSet B I J Z))))) fun y => y.2.1
  have h2 := (continuousOn_normalCoord B J).comp_continuous
    (continuous_snd.comp (continuous_subtype_val.comp
      (continuous_subtype_val (p := (· ∈ pairNormalSet B I J Z))))) fun y => y.2.2
  refine continuous_pi fun s => ?_
  match s with
  | .inl s => exact (continuous_apply s).comp h1
  | .inr s => exact (continuous_apply s).comp h2

theorem eq_of_isCoframe {W W' : Grassmannian ℂ V a} {φ : Fin a → Dual ℂ V} (h : W.IsCoframe φ)
    (h' : W'.IsCoframe φ) : W = W' :=
  Grassmannian.ext (h.symm.trans h')

variable (B I J) in
theorem isEmbedding_pairNormalCoord :
    IsEmbedding ((pairNormalSet B I J Z).domRestrict (pairNormalCoord B I J)) := by
  choose g hg using fun x : range ((pairNormalSet B I J Z).domRestrict (pairNormalCoord B I J)) =>
    x.2
  have h1 (x) : (g x).1.1.1.IsCoframe (leftForms B x.1) := hg x ▸ isCoframe_leftForms (g x).2
  have h2 (x) : (g x).1.1.2.IsCoframe (rightForms B x.1) := hg x ▸ isCoframe_rightForms (g x).2
  have hgc : Continuous g := by
    refine continuous_induced_rng.2 (continuous_induced_rng.2 (Continuous.prodMk ?_ ?_))
    · refine continuous_of_isCoframe_rowForms (continuous_matrix fun i k => ?_) h1
      exact (continuous_apply (Sum.inl (i, k))).comp continuous_subtype_val
    · refine continuous_of_isCoframe_rowForms (continuous_matrix fun i k => ?_) h2
      exact (continuous_apply (Sum.inr (i, k))).comp continuous_subtype_val
  have hinv : Function.LeftInverse g (rangeFactorization _) := fun y =>
    Subtype.ext (Subtype.ext (Prod.ext (eq_of_isCoframe (h1 _) (isCoframe_leftForms y.2))
      (eq_of_isCoframe (h2 _) (isCoframe_rightForms y.2))))
  exact IsEmbedding.subtypeVal.comp
    (hinv.isEmbedding hgc ((continuous_pairNormalCoord B I J).subtype_mk _))

/-- The form with indeterminate entries. -/
def genericForm {σ : Type*} (B : Basis (Fin D) ℂ V) (s : Fin D → σ) (v : V) : MvPolynomial σ ℂ :=
  ∑ k, C (B.repr v k) * X (s k)

theorem eval_genericForm {σ : Type*} {A : Matrix (Fin a) (Fin D) ℂ} {i : Fin a} {s : Fin D → σ}
    {x : σ → ℂ} (h : ∀ k, x (s k) = A i k) (v : V) :
    rowForms B A i v = eval x (genericForm B s v) := by
  rw [rowForms_apply]
  simp [Matrix.mulVec, dotProduct, genericForm, h, mul_comm]

/-- The polynomial in the entries that gives the value at the coframes of a polynomial in the
Plücker coordinates. -/
def entryPolynomial (B : Basis (Fin D) ℂ V) (p : MvPolynomial ((Fin a → V) ⊕ (Fin b → V)) ℂ) :
    MvPolynomial ((Fin a × Fin D) ⊕ (Fin b × Fin D)) ℂ :=
  bind₁ (Sum.elim (fun v => (Matrix.of fun i j => genericForm B (fun k => .inl (i, k)) (v j)).det)
    fun w => (Matrix.of fun i j => genericForm B (fun k => .inr (i, k)) (w j)).det) p

theorem eval_entryPolynomial (p : MvPolynomial ((Fin a → V) ⊕ (Fin b → V)) ℂ)
    (x : (Fin a × Fin D) ⊕ (Fin b × Fin D) → ℂ) :
    eval x (entryPolynomial B p) = eval (pairCoord (leftForms B x) (rightForms B x)) p :=
  eval_bind₁_det
    (fun i v => eval_genericForm (A := Matrix.of (Function.curry (x ∘ Sum.inl)))
      (s := fun k => Sum.inl (i, k)) (fun _ => rfl) v)
    (fun i v => eval_genericForm (A := Matrix.of (Function.curry (x ∘ Sum.inr)))
      (s := fun k => Sum.inr (i, k)) (fun _ => rfl) v) p

variable (B I J) in
/-- The image of the chart is an algebraic set. -/
theorem isAlgebraicSet_pairNormalCoord (hZ : IsZariskiClosedPair Z) :
    AffineVariety.IsAlgebraicSet (pairNormalCoord B I J '' pairNormalSet B I J Z) := by
  obtain ⟨P, hP⟩ := hZ
  refine ⟨range (fun s : Fin a × Fin a => X (.inl (s.1, I s.2)) -
      C ((1 : Matrix (Fin a) (Fin a) ℂ) s.1 s.2)) ∪
    range (fun s : Fin b × Fin b => X (.inr (s.1, J s.2)) -
      C ((1 : Matrix (Fin b) (Fin b) ℂ) s.1 s.2)) ∪ entryPolynomial B '' P, ?_⟩
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩ p ((⟨s, rfl⟩ | ⟨s, rfl⟩) | ⟨p, hp, rfl⟩)
    · obtain ⟨φ, hφ, h⟩ := hy.1
      rw [map_sub, eval_X, eval_C, sub_eq_zero]
      exact normalCoord_apply hφ h _ _
    · obtain ⟨φ, hφ, h⟩ := hy.2
      rw [map_sub, eval_X, eval_C, sub_eq_zero]
      exact normalCoord_apply hφ h _ _
    · rw [eval_entryPolynomial]
      exact (hP _ _ _ (isCoframe_leftForms hy) (isCoframe_rightForms hy)).1 y.2 p hp
  · intro h
    have hA : (Matrix.of (Function.curry (x ∘ Sum.inl))).submatrix id I = 1 :=
      Matrix.ext fun i j => by
        have := h _ (.inl (.inl ⟨(i, j), rfl⟩))
        rwa [map_sub, eval_X, eval_C, sub_eq_zero] at this
    have hB : (Matrix.of (Function.curry (x ∘ Sum.inr))).submatrix id J = 1 :=
      Matrix.ext fun i j => by
        have := h _ (.inl (.inr ⟨(i, j), rfl⟩))
        rwa [map_sub, eval_X, eval_C, sub_eq_zero] at this
    obtain ⟨W₁, h₁, h₁'⟩ := exists_normalCoord_eq B hA
    obtain ⟨W₂, h₂, h₂'⟩ := exists_normalCoord_eq B hB
    have hW : (W₁, W₂) ∈ Z := (hP _ _ _ h₁ h₂).2 fun p hp => by
      rw [← eval_entryPolynomial]
      exact h _ (.inr ⟨p, hp, rfl⟩)
    refine ⟨⟨_, hW⟩, ⟨⟨_, h₁, ?_⟩, _, h₂, ?_⟩, funext fun s => ?_⟩
    · exact (pluckerCoord_rowForms hA).trans_ne one_ne_zero
    · exact (pluckerCoord_rowForms hB).trans_ne one_ne_zero
    · match s with
      | .inl s => exact h₁' s
      | .inr s => exact h₂' s

variable (B I J) in
/-- A polynomial in the entries is up to a power of the denominators one in the Plücker
coordinates. -/
theorem exists_eval_pairCoord (P : MvPolynomial ((Fin a × Fin D) ⊕ (Fin b × Fin D)) ℂ) :
    ∃ (q : MvPolynomial ((Fin a → V) ⊕ (Fin b → V)) ℂ) (N M : ℕ),
      ∀ (y : Z) φ ψ, y.1.1.IsCoframe φ → y.1.2.IsCoframe ψ →
        (y ∈ pairNormalSet B I J Z → eval (pairCoord φ ψ) q = pluckerCoord φ (B ∘ I) ^ N *
          pluckerCoord ψ (B ∘ J) ^ M * eval (pairNormalCoord B I J y) P) ∧
        (y ∉ pairNormalSet B I J Z → eval (pairCoord φ ψ) q = 0) := by
  let s : (Fin a × Fin D) ⊕ (Fin b × Fin D) → (Fin a → V) ⊕ (Fin b → V) :=
    Sum.map (fun s => Function.update (B ∘ I) s.1 (B s.2))
      fun s => Function.update (B ∘ J) s.1 (B s.2)
  obtain ⟨q, N, M, hq, h1, h0⟩ :=
    FurtherTheory.exists_isBihomogeneous (B ∘ I : Fin a → V) (B ∘ J : Fin b → V) (rename s P)
  refine ⟨q, N, M, fun y φ ψ hφ hψ => ⟨fun hy => ?_, fun hy => h0 _ ?_⟩⟩
  · obtain ⟨φ', hφ', hv', h⟩ := FurtherTheory.exists_isCoframe_pluckerCoord_eq_one hφ
      ((mem_normalSet_iff hφ).1 hy.1)
    obtain ⟨ψ', hψ', hw', h'⟩ := FurtherTheory.exists_isCoframe_pluckerCoord_eq_one hψ
      ((mem_normalSet_iff hψ).1 hy.2)
    have he : pairCoord φ ψ = FurtherTheory.biscale (pluckerCoord φ (B ∘ I))
        (pluckerCoord ψ (B ∘ J)) (pairCoord φ' ψ') := funext fun s => by
      match s with
      | .inl s => exact h s
      | .inr s => exact h' s
    rw [he, hq, h1 _ hv' hw', eval_rename]
    refine congrArg _ (congrArg (fun f => eval f P) (funext fun s => ?_))
    match s with
    | .inl s => exact ((normalCoord_eq hφ' s).trans (by rw [hv', div_one]; rfl)).symm
    | .inr s => exact ((normalCoord_eq hψ' s).trans (by rw [hw', div_one]; rfl)).symm
  · rw [pairNormalSet, mem_ofPred_eq, mem_normalSet_iff hφ, mem_normalSet_iff hψ, not_and_or,
      not_not, not_not] at hy
    exact hy

/-- The functions regular at a point of the chart are the quotients of polynomials in the
entries. -/
theorem isRegularAt_iff_pairNormalCoord {y : Z} (hy : y ∈ pairNormalSet B I J Z) (z : Z → ℂ) :
    FurtherNotions.IsRegularAt z y ↔ ∃ P Q : MvPolynomial ((Fin a × Fin D) ⊕ (Fin b × Fin D)) ℂ,
      eval (pairNormalCoord B I J y) Q ≠ 0 ∧ ∀ y' ∈ pairNormalSet B I J Z,
        eval (pairNormalCoord B I J y') Q * z y' = eval (pairNormalCoord B I J y') P := by
  constructor
  · rintro ⟨P, Q, hQ, h⟩
    refine ⟨entryPolynomial B P, entryPolynomial B Q, ?_, fun y' hy' => ?_⟩
    · rw [eval_entryPolynomial]
      exact hQ _ _ (isCoframe_leftForms hy) (isCoframe_rightForms hy)
    · rw [eval_entryPolynomial, eval_entryPolynomial]
      exact h y' _ _ (isCoframe_leftForms hy') (isCoframe_rightForms hy')
  · rintro ⟨P, Q, hQ, h⟩
    obtain ⟨p, N, M, hp⟩ := exists_eval_pairCoord B I J (Z := Z) P
    obtain ⟨q, N', M', hq⟩ := exists_eval_pairCoord B I J (Z := Z) Q
    refine ⟨X (.inl (B ∘ I)) ^ N' * X (.inr (B ∘ J)) ^ M' * p,
      X (.inl (B ∘ I)) ^ N * X (.inr (B ∘ J)) ^ M * q, fun φ ψ hφ hψ => ?_,
      fun y' φ ψ hφ hψ => ?_⟩
    · have h1 := (mem_normalSet_iff hφ).1 hy.1
      have h2 := (mem_normalSet_iff hψ).1 hy.2
      simp only [map_mul, map_pow, eval_X, (hq y φ ψ hφ hψ).1 hy]
      exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ h1) (pow_ne_zero _ h2))
        (mul_ne_zero (mul_ne_zero (pow_ne_zero _ h1) (pow_ne_zero _ h2)) hQ)
    · simp only [map_mul, map_pow, eval_X]
      by_cases hy' : y' ∈ pairNormalSet B I J Z
      · rw [(hq y' φ ψ hφ hψ).1 hy', (hp y' φ ψ hφ hψ).1 hy', ← h y' hy']
        simp only [pairCoord, Sum.elim_inl, Sum.elim_inr]
        ring
      · rw [(hq y' φ ψ hφ hψ).2 hy', (hp y' φ ψ hφ hψ).2 hy']
        ring

end Pair

/-- Renumbering the coordinates of an affine chart. -/
theorem isAffineChart_comp_equiv {M σ : Type} [TopologicalSpace M] {R : (M → ℂ) → M → Prop}
    {U : Set M} {f : M → σ → ℂ} {n : ℕ} (e : Fin n ≃ σ) (hU : IsOpen U)
    (hf : IsEmbedding (U.domRestrict f)) (ha : AffineVariety.IsAlgebraicSet (f '' U))
    (hR : ∀ x ∈ U, ∀ z, R z x ↔ ∃ P Q : MvPolynomial σ ℂ,
      eval (f x) Q ≠ 0 ∧ ∀ y ∈ U, eval (f y) Q * z y = eval (f y) P) :
    IsRegularChart R U fun y => f y ∘ e := by
  have hev (y : M) (P : MvPolynomial (Fin n) ℂ) : eval (f y ∘ e) P = eval (f y) (rename e P) :=
    (eval_rename _ _ _).symm
  have hev' (y : M) (P : MvPolynomial σ ℂ) :
      eval (f y ∘ e) (rename e.symm P) = eval (f y) P := by
    rw [eval_rename, Function.comp_assoc, e.self_comp_symm, Function.comp_id]
  refine ⟨hU, ?_, ?_, fun x hx z => (hR x hx z).trans ⟨?_, ?_⟩⟩
  · have h : Function.LeftInverse (fun x : Fin n → ℂ => x ∘ e.symm) fun x : σ → ℂ => x ∘ e :=
      fun x => by simp [Function.comp_assoc]
    exact (h.isEmbedding (continuous_pi fun i => continuous_apply _)
      (continuous_pi fun i => continuous_apply _)).comp hf
  · obtain ⟨P, hP⟩ := ha
    refine ⟨rename e.symm '' P, Set.ext fun x => ⟨?_, fun h => ?_⟩⟩
    · rintro ⟨y, hy, rfl⟩ _ ⟨p, hp, rfl⟩
      exact (hev' y p).trans ((hP ▸ mem_image_of_mem f hy) p hp)
    · obtain ⟨y, hy, hyx⟩ : x ∘ e.symm ∈ f '' U := hP ▸ fun p hp => by
        rw [← eval_rename]
        exact h _ ⟨p, hp, rfl⟩
      exact ⟨y, hy, by simp [hyx, Function.comp_assoc]⟩
  · rintro ⟨P, Q, hQ, h⟩
    exact ⟨rename e.symm P, rename e.symm Q, by rwa [hev'], fun y hy => by
      rw [hev', hev', h y hy]⟩
  · rintro ⟨P, Q, hQ, h⟩
    exact ⟨rename e P, rename e Q, by rwa [← hev], fun y hy => by rw [← hev, ← hev, h y hy]⟩

variable {V : Type} [AddCommGroup V] [Module ℂ V] {a b : ℕ}
  {Z : Set (Grassmannian ℂ V a × Grassmannian ℂ V b)}

/-- A Zariski closed set of pairs of subspaces is covered by finitely many affine charts. -/
theorem exists_affineCover [FiniteDimensional ℂ V] (hZ : IsZariskiClosedPair Z) :
    ∃ C : Set (Set Z), C.Finite ∧ ⋃₀ C = univ ∧
      ∀ U ∈ C, ∃ (n : ℕ) (f : Z → Fin n → ℂ), IsRegularChart FurtherNotions.IsRegularAt U f := by
  let B := finBasis ℂ V
  refine ⟨range fun s : (Fin a → Fin (finrank ℂ V)) × (Fin b → Fin (finrank ℂ V)) =>
    pairNormalSet B s.1 s.2 Z, finite_range _, eq_univ_of_forall fun y => ?_, ?_⟩
  · obtain ⟨I, hI⟩ := exists_mem_normalSet B y.1.1
    obtain ⟨J, hJ⟩ := exists_mem_normalSet B y.1.2
    exact ⟨_, ⟨(I, J), rfl⟩, hI, hJ⟩
  · rintro _ ⟨⟨I, J⟩, rfl⟩
    exact ⟨_, _, isAffineChart_comp_equiv (Fintype.equivFin _).symm (isOpen_pairNormalSet B I J)
      (isEmbedding_pairNormalCoord B I J) (isAlgebraicSet_pairNormalCoord B I J hZ)
      fun _ hx => isRegularAt_iff_pairNormalCoord hx⟩

end FurtherNotions.WeightFiltration
