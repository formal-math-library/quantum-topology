/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Banach.DifferenceBlock
import Canon.Lemmas.KTheory.Banach.OnePointSections

/-!
# `K_0` of functions vanishing at infinity inside `K_0` of the one-point compactification

The inclusion of the functions vanishing at infinity with a unit adjoined in the functions on
the one-point compactification is injective on equivariant `K_0`: a conjugation between matrices
from the smaller algebra is made to lie in it by dividing by its images under the two commuting
endomorphisms, value at infinity and scalar part.  The image consists of the classes that both
endomorphisms kill, by the difference construction applied twice.

## Main results

* `KTheory.AlgAction.sectionsHom`: the homomorphism of equivariant `K_0`.
* `KTheory.AlgAction.sectionsHom_injective`: it is injective.
* `KTheory.AlgAction.exists_sectionsHom_eq`: its image.
-/

open Filter Matrix
open scoped ZeroAtInfty Topology OnePoint

namespace KTheory

section Normalise

variable {G : Type*} [Group G] {R : Type*} [Semiring R] [Algebra ℂ R] {τ : G →* (R →ₐ[ℂ] R)}
  {ι : Type*} [Fintype ι] [DecidableEq ι] {Q : G → Matrix ι ι ℂ}

/-- A conjugation of `e` to `p` is divided by its image under an idempotent endomorphism `f` that
takes both matrices to `p`: the image becomes `1`, and stays `1` under an endomorphism that
commutes with `f`. -/
theorem exists_normalised_conj (f : R →ₐ[ℂ] R) (hf : ∀ g r, f (τ g r) = τ g (f r))
    (hff : ∀ r, f (f r) = f r) {e p w w' : Matrix ι ι R} (he : e.map f = p) (hp : p.map f = p)
    (hw : Intertwines τ Q Q w) (hw' : Intertwines τ Q Q w') (h₁ : w' * w = 1) (h₂ : w * w' = 1)
    (hc : w * e = p * w) :
    ∃ u u' : Matrix ι ι R, Intertwines τ Q Q u ∧ Intertwines τ Q Q u' ∧ u' * u = 1 ∧ u * u' = 1 ∧
      u * e = p * u ∧ u.map f = 1 ∧ u'.map f = 1 ∧
      ∀ k : R →ₐ[ℂ] R, (∀ r, k (f r) = f (k r)) → w.map k = 1 → w'.map k = 1 →
        u.map k = 1 ∧ u'.map k = 1 := by
  have g₁ : w'.map f * w.map f = 1 := by
    rw [← Matrix.map_mul, h₁, Matrix.map_one _ (map_zero f) (map_one f)]
  have g₂ : w.map f * w'.map f = 1 := by
    rw [← Matrix.map_mul, h₂, Matrix.map_one _ (map_zero f) (map_one f)]
  have hcf : w.map f * p = p * w.map f := by
    have h := congrArg (fun M : Matrix ι ι R => M.map f) hc
    simp only [Matrix.map_mul, he, hp] at h
    exact h
  have hcf' : w'.map f * p = p * w'.map f := by
    calc w'.map f * p = w'.map f * (p * (w.map f * w'.map f)) := by rw [g₂, Matrix.mul_one]
      _ = w'.map f * (w.map f * p) * w'.map f := by rw [hcf]; simp only [Matrix.mul_assoc]
      _ = p * w'.map f := by rw [← Matrix.mul_assoc, g₁, Matrix.one_mul]
  have hid : ∀ M : Matrix ι ι R, (M.map f).map f = M.map f := fun M => by ext i j; simp [hff]
  refine ⟨w'.map f * w, w' * w.map f, (hw'.map_algHom f hf).mul hw, hw'.mul (hw.map_algHom f hf),
    ?_, ?_, ?_, ?_, ?_, fun k hk hwk hwk' => ?_⟩
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (w.map f), g₂, Matrix.one_mul, h₁]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc w, h₂, Matrix.one_mul, g₁]
  · rw [Matrix.mul_assoc, hc, ← Matrix.mul_assoc, hcf', Matrix.mul_assoc]
  · rw [Matrix.map_mul, hid, g₁]
  · rw [Matrix.map_mul, hid, g₁]
  · have hmk : ∀ M : Matrix ι ι R, (M.map f).map k = (M.map k).map f := fun M => by
      ext i j
      simp [hk]
    constructor <;>
      rw [Matrix.map_mul, hmk, hwk, hwk', Matrix.map_one _ (map_zero f) (map_one f),
        Matrix.one_mul]

end Normalise

namespace AlgAction

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {A : Type*}
  [NonUnitalNormedRing A] [NormedSpace ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
  (α : AlgAction G A) (X : Type*) [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  [MulAction G X] [ContinuousSMul G X]

/-- The homomorphism to the equivariant `K_0` of the functions on the one-point
compactification. -/
noncomputable def sectionsHom : (α.zeroAtInftySpace X).k0 →+
    equivariantK0 (onePointAction X α.l1Action α.continuous_l1Action) :=
  (equivariantK0.map (onePointHom X) (α.onePointHom_equivariant X)).comp
    (AddSubgroup.subtype _)

/-- The image of a class of rank zero. -/
theorem sectionsHom_relClass {ι : Type*} [Fintype ι] [DecidableEq ι] {ρ : G →* Matrix ι ι ℂ}
    (hρ : Continuous ρ) {e : Matrix ι ι (Unitization ℂ C₀(X, A))} (he : IsIdempotentElem e)
    (heq : Intertwines (α.zeroAtInftySpace X).unitAction ρ ρ e) :
    α.sectionsHom X (relClass hρ he heq) =
      idemClass _ ρ hρ (e.map (onePointHom X)) (isIdempotentElem_map_algHom he _)
          (heq.map_algHom _ (α.onePointHom_equivariant X)) -
        idemClass _ ρ hρ ((scalarPart e).map (onePointHom X))
          (isIdempotentElem_map_algHom (isIdempotentElem_scalarPart he) _)
          ((intertwines_scalarPart heq).map_algHom _ (α.onePointHom_equivariant X)) := by
  rw [sectionsHom, AddMonoidHom.comp_apply, AddSubgroup.coe_subtype, coe_relClass, map_sub,
    map_idemClass, map_idemClass]

omit [MulAction G X] [ContinuousSMul G X] [IsTopologicalGroup G] [LocallyCompactSpace X] in
/-- The two endomorphisms take the image of a matrix to that of its scalar part. -/
theorem map_inftyEmb_map_onePointHom {m n : Type*} (M : Matrix m n (Unitization ℂ C₀(X, A))) :
    (M.map (onePointHom X)).map (inftyEmb A X) = (scalarPart M).map (onePointHom X) ∧
      (M.map (onePointHom X)).map (scalarEmb A X) = (scalarPart M).map (onePointHom X) :=
  ⟨by ext1 i j; exact inftyEmb_onePointHom X (M i j),
    by ext1 i j; exact scalarEmb_onePointHom X (M i j)⟩

/-- An intertwiner over the functions on the compactification comes from an intertwiner. -/
theorem intertwines_of_map_onePointHom {ι κ : Type*} [Fintype ι] [Fintype κ]
    {π : G → Matrix κ κ ℂ} {ρ : G → Matrix ι ι ℂ} {M : Matrix κ ι (Unitization ℂ C₀(X, A))}
    (hM : Intertwines (onePointAction X α.l1Action α.continuous_l1Action) π ρ
      (M.map (onePointHom X))) :
    Intertwines (α.zeroAtInftySpace X).unitAction π ρ M := fun g => by
  refine Matrix.map_injective (onePointHom_injective (A := A) X) ?_
  have h₁ : (M.map ((α.zeroAtInftySpace X).unitAction g)).map (onePointHom X) =
      (M.map (onePointHom X)).map (onePointAction X α.l1Action α.continuous_l1Action g) := by
    ext1 a b
    exact α.onePointHom_equivariant X g (M a b)
  have h₂ : ((π g).map (algebraMap ℂ (Unitization ℂ C₀(X, A)))).map (onePointHom X) =
      (π g).map (algebraMap ℂ _) := by
    ext1 a b
    exact (onePointHom (A := A) X).commutes _
  have h₃ : ((ρ g).map (algebraMap ℂ (Unitization ℂ C₀(X, A)))).map (onePointHom X) =
      (ρ g).map (algebraMap ℂ _) := by
    ext1 a b
    exact (onePointHom (A := A) X).commutes _
  simp only [Matrix.map_mul, h₁, h₂, h₃]
  exact hM g

/-- Idempotents with the same image class have conjugate images after padding, by an
intertwiner that both endomorphisms take to `1`. -/
theorem exists_normal_conj_of_map_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Q : G → Matrix ι ι ℂ} {e : Matrix ι ι (Unitization ℂ C₀(X, A))}
    {w w' : Matrix ι ι (C(OnePoint X, WithLp 1 (Unitization ℂ A)))}
    (hw : Intertwines (onePointAction X α.l1Action α.continuous_l1Action) Q Q w)
    (hw' : Intertwines (onePointAction X α.l1Action α.continuous_l1Action) Q Q w')
    (h₁ : w' * w = 1) (h₂ : w * w' = 1)
    (hc : w * e.map (onePointHom X) = (scalarPart e).map (onePointHom X) * w) :
    ∃ W W' : Matrix ι ι (Unitization ℂ C₀(X, A)),
      Intertwines (α.zeroAtInftySpace X).unitAction Q Q W ∧
      Intertwines (α.zeroAtInftySpace X).unitAction Q Q W' ∧ W' * W = 1 ∧ W * W' = 1 ∧
      W * e = scalarPart e * W := by
  have hmap := map_inftyEmb_map_onePointHom (A := A) X e
  have hmap' := map_inftyEmb_map_onePointHom (A := A) X (scalarPart e)
  rw [scalarPart_scalarPart] at hmap'
  obtain ⟨v, v', hv, hv', a₁, a₂, hvc, hvI, hvI', -⟩ := exists_normalised_conj
    (inftyEmb A X) (α.inftyEmb_equivariant X) (inftyEmb_inftyEmb X) hmap.1 hmap'.1
    hw hw' h₁ h₂ hc
  obtain ⟨u, u', hu, hu', b₁, b₂, huc, huS, huS', hk⟩ := exists_normalised_conj
    (scalarEmb A X) (α.scalarEmb_equivariant X) (scalarEmb_scalarEmb X) hmap.2 hmap'.2
    hv hv' a₁ a₂ hvc
  obtain ⟨huI, huI'⟩ := hk (inftyEmb A X) (inftyEmb_scalarEmb X) hvI hvI'
  have hone : (1 : Matrix ι ι ℂ).map
      (algebraMap ℂ (C(OnePoint X, WithLp 1 (Unitization ℂ A)))) = 1 :=
    Matrix.map_one _ (map_zero _) (map_one _)
  obtain ⟨W, rfl⟩ := exists_map_onePointHom_eq X u 1 (huS.trans hone.symm) (huI.trans hone.symm)
  obtain ⟨W', rfl⟩ :=
    exists_map_onePointHom_eq X u' 1 (huS'.trans hone.symm) (huI'.trans hone.symm)
  have hinj := Matrix.map_injective (m := ι) (n := ι) (onePointHom_injective (A := A) X)
  refine ⟨W, W', α.intertwines_of_map_onePointHom X hu, α.intertwines_of_map_onePointHom X hu',
    hinj ?_, hinj ?_, hinj ?_⟩
  · simp only [Matrix.map_mul, b₁, Matrix.map_one _ (map_zero _) (map_one _)]
  · simp only [Matrix.map_mul, b₂, Matrix.map_one _ (map_zero _) (map_one _)]
  · simp only [Matrix.map_mul]
    exact huc

/-- The inclusion is injective on equivariant `K_0`. -/
theorem sectionsHom_injective : Function.Injective (α.sectionsHom X) := by
  refine (injective_iff_map_eq_zero _).2 fun y hy => ?_
  obtain ⟨n, ρ, hρ, e, he, heq, rfl⟩ := exists_eq_relClass y
  rw [sectionsHom_relClass, sub_eq_zero] at hy
  obtain ⟨T, hT⟩ := exists_sum_equivalent_of_eq hy
  have hje := isIdempotentElem_map_algHom he (onePointHom (A := A) X)
  have hjp := isIdempotentElem_map_algHom (isIdempotentElem_scalarPart he)
    (onePointHom (A := A) X)
  have hjeq := heq.map_algHom (onePointHom (A := A) X) (α.onePointHom_equivariant X)
  have hjpq := (intertwines_scalarPart heq).map_algHom (onePointHom (A := A) X)
    (α.onePointHom_equivariant X)
  have hst := (((idemEquiv_numbered _ hρ hje hjeq).fromBlocks
    (IdemEquiv.refl T.isIdempotentElem T.equivariant)).trans
      (isIdempotentElem_fromBlocks hje T.isIdempotentElem)
      (isIdempotentElem_fromBlocks (numbered _ ρ hρ _ hjp hjpq).isIdempotentElem
        T.isIdempotentElem) hT).trans (isIdempotentElem_fromBlocks hje T.isIdempotentElem)
      (isIdempotentElem_fromBlocks hjp T.isIdempotentElem)
      ((idemEquiv_numbered _ hρ hjp hjpq).fromBlocks
        (IdemEquiv.refl T.isIdempotentElem T.equivariant)).symm
  obtain ⟨w, w', hw, hw', k₁, k₂, hconj⟩ := exists_conj_of_idemEquiv
    (isIdempotentElem_fromBlocks hje IsIdempotentElem.one)
    (isIdempotentElem_fromBlocks hjp IsIdempotentElem.one)
    (hjeq.fromBlocks intertwines_zero intertwines_zero intertwines_one)
    (hjpq.fromBlocks intertwines_zero intertwines_zero intertwines_one)
    (idemEquiv_free_of_sum hje hjp T.isIdempotentElem hjeq hjpq T.equivariant hst)
  have hblock : ∀ d : Matrix (Fin n) (Fin n) (Unitization ℂ C₀(X, A)),
      fromBlocks (fromBlocks (d.map (onePointHom X)) 0 0 (1 : Matrix (Fin T.rank) (Fin T.rank)
        (C(OnePoint X, WithLp 1 (Unitization ℂ A))))) 0 0
        (0 : Matrix (Fin n ⊕ Fin T.rank) (Fin n ⊕ Fin T.rank) _) =
      (fromBlocks (fromBlocks d 0 0 (1 : Matrix (Fin T.rank) (Fin T.rank)
        (Unitization ℂ C₀(X, A)))) 0 0
        (0 : Matrix (Fin n ⊕ Fin T.rank) (Fin n ⊕ Fin T.rank) _)).map (onePointHom X) := fun d => by
    simp only [fromBlocks_map, Matrix.map_zero _ (map_zero _),
      Matrix.map_one _ (map_zero _) (map_one _)]
  rw [hblock, hblock] at hconj
  obtain ⟨W, W', hW, hW', l₁, l₂, hWc⟩ := α.exists_normal_conj_of_map_eq X hw hw' k₁ k₂ (by
    rw [hconj]
    simp only [scalarPart_fromBlocks, scalarPart_zero, scalarPart_one])
  exact relClass_eq_zero_of_conj hρ T.continuous_rep he heq hW hW' l₁ l₂ hWc

/-- The image consists of the classes killed by the value at infinity and by the scalar part. -/
theorem exists_sectionsHom_eq
    (x : equivariantK0 (onePointAction X α.l1Action α.continuous_l1Action))
    (hinf : equivariantK0.map (inftyEmb A X) (α.inftyEmb_equivariant X) x = 0)
    (hsc : equivariantK0.map (scalarEmb A X) (α.scalarEmb_equivariant X) x = 0) :
    ∃ y, α.sectionsHom X y = x := by
  obtain ⟨n, m, ρ, hρ, p, hp, hpq, π, hπ, rfl⟩ := exists_eq_idemClass_sub_free x
  have hfq := α.inftyEmb_equivariant X
  have hgq := α.scalarEmb_equivariant X
  set τ := onePointAction X α.l1Action α.continuous_l1Action
  set f := inftyEmb A X
  set g := scalarEmb A X
  have hone : ∀ (k : C(OnePoint X, WithLp 1 (Unitization ℂ A)) →ₐ[ℂ]
      C(OnePoint X, WithLp 1 (Unitization ℂ A))) (hk : ∀ a r, k (τ a r) = τ a (k r))
      {μ : Type} [Fintype μ] [DecidableEq μ] {θ : G →* Matrix μ μ ℂ} (hθ : Continuous θ),
      equivariantK0.map k hk (idemClass τ θ hθ 1 IsIdempotentElem.one intertwines_one) =
        idemClass τ θ hθ 1 IsIdempotentElem.one intertwines_one := fun k hk {μ} _ _ θ hθ =>
    (map_idemClass hθ _ _ k hk).trans
      (idemClass_of_eq _ _ _ _ _ (Matrix.map_one _ (map_zero k) (map_one k)))
  -- subtract the value at infinity
  have hq : IsIdempotentElem (p.map f) := isIdempotentElem_map_algHom hp f
  have hqq : Intertwines τ ρ ρ (p.map f) := hpq.map_algHom f hfq
  rw [map_sub, hone f hfq hπ, map_idemClass, sub_eq_zero] at hinf
  rw [← hinf] at hsc ⊢
  set F := differenceBlock p (p.map f)
  have hF : IsIdempotentElem F := isIdempotentElem_differenceBlock hp hq
  set P := blockRep ρ ρ
  have hP : Continuous P := continuous_blockRep hρ hρ
  have hFq : Intertwines τ P P F := intertwines_differenceBlock hpq hqq
  -- subtract the scalar part
  have hG : IsIdempotentElem (F.map g) := isIdempotentElem_map_algHom hF g
  have hGq : Intertwines τ P P (F.map g) := hFq.map_algHom g hgq
  have hG1 : idemClass τ P hP (F.map g) hG hGq =
      idemClass τ ρ hρ 1 IsIdempotentElem.one intertwines_one := by
    rw [← map_idemClass hP hF hFq g hgq, idemClass_differenceBlock hρ hp hq hpq hqq, map_add,
      hone g hgq hρ, hsc, zero_add]
  set D := differenceBlock F (F.map g)
  have hD : IsIdempotentElem D := isIdempotentElem_differenceBlock hF hG
  have hDq : Intertwines τ (blockRep P P) (blockRep P P) D :=
    intertwines_differenceBlock hFq hGq
  have hgg : (F.map g).map g = F.map g := by ext1 a b; exact scalarEmb_scalarEmb X _
  have hfg : (F.map g).map f = (F.map f).map g := by ext1 a b; exact inftyEmb_scalarEmb X _
  have hFf : F.map f = fromBlocks 1 0 0 0 := by
    rw [map_differenceBlock, show (p.map f).map f = p.map f by ext1 a b; exact inftyEmb_inftyEmb X _,
      differenceBlock_self hq]
  have hDf : D.map f = fromBlocks 1 0 0 0 := by
    rw [map_differenceBlock, hfg, hFf, fromBlocks_map, Matrix.map_zero _ (map_zero g),
      Matrix.map_one _ (map_zero g) (map_one g),
      differenceBlock_self (isIdempotentElem_fromBlocks IsIdempotentElem.one IsIdempotentElem.zero)]
  have hDg : D.map g = fromBlocks 1 0 0 0 := by
    rw [map_differenceBlock, hgg, differenceBlock_self hG]
  have hc : (fromBlocks 1 0 0 0 : Matrix ((Fin n ⊕ Fin n) ⊕ (Fin n ⊕ Fin n))
      ((Fin n ⊕ Fin n) ⊕ (Fin n ⊕ Fin n)) ℂ).map
        (algebraMap ℂ (C(OnePoint X, WithLp 1 (Unitization ℂ A)))) = fromBlocks 1 0 0 0 := by
    simp only [fromBlocks_map, Matrix.map_zero _ (map_zero _),
      Matrix.map_one _ (map_zero _) (map_one _)]
  obtain ⟨e, hje⟩ := exists_map_onePointHom_eq X D _ (hDg.trans hc.symm) (hDf.trans hc.symm)
  have he : IsIdempotentElem e := Matrix.map_injective (onePointHom_injective (A := A) X) <| by
    simp only [Matrix.map_mul, hje, hD.eq]
  have heq : Intertwines (α.zeroAtInftySpace X).unitAction (blockRep P P) (blockRep P P) e :=
    α.intertwines_of_map_onePointHom X (hje ▸ hDq)
  refine ⟨relClass (continuous_blockRep hP hP) he heq, ?_⟩
  have hsp : (scalarPart e).map (onePointHom X) = fromBlocks 1 0 0 0 := by
    rw [← (map_inftyEmb_map_onePointHom X e).2, hje, hDg]
  have h10 : idemClass τ (blockRep P P) (continuous_blockRep hP hP) (fromBlocks 1 0 0 0)
      (isIdempotentElem_fromBlocks IsIdempotentElem.one IsIdempotentElem.zero)
      (intertwines_one.fromBlocks intertwines_zero intertwines_zero intertwines_zero) =
      idemClass τ P hP 1 IsIdempotentElem.one intertwines_one := by
    rw [idemClass_fromBlocks hP hP IsIdempotentElem.one IsIdempotentElem.zero intertwines_one
      intertwines_zero, idemClass_zero, add_zero]
  rw [sectionsHom_relClass, idemClass_of_eq _ _ hD _ hDq hje,
    idemClass_of_eq _ _ (isIdempotentElem_fromBlocks IsIdempotentElem.one IsIdempotentElem.zero) _
      (intertwines_one.fromBlocks intertwines_zero intertwines_zero intertwines_zero) hsp,
    idemClass_differenceBlock hP hF hG hFq hGq, h10, hG1,
    idemClass_differenceBlock hρ hp hq hpq hqq]
  abel

end AlgAction

end KTheory
