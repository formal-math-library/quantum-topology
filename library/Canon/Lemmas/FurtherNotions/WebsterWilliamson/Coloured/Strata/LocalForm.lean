import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Strata.EtaleMatrix
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.MatrixStack
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Smooth.Coordinates
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.TrivSqZeroExt.Ideal

/-!
# The local form of square matrices on a quotient stack

Maps from a quotient stack to the quotient stacks of square matrices give a square matrix for each
map, up to equivalence. If the matrices deform freely, every chart has étale coordinates near every
point, such that the matrices are block matrices: one block is the identity matrix, and the entries
of the other one are coordinates.

## Main definition

* `WebsterWilliamson.DeformFreely φ`: all deformations of the matrices come from the stack.

## Main results

* `WebsterWilliamson.DeformFreely.exists_localForm`
* `WebsterWilliamson.Web.Corner.deformFreely`: square blocks of a web deform freely.
-/

open Matrix MvPolynomial TrivSqZeroExt
open scoped DualNumber

noncomputable section

namespace WebsterWilliamson

open QuotientStack

/-- A point of a quotient stack that is the one of a chart after a surjective map lifts with it, if
the kernel of the map has square zero. -/
theorem QuotientStack.Chart.exists_lift_of_surjective {k : Type} [Field k] [Fintype k]
    {S : QuotientStack k} {F : Type} [Field F] [Algebra k F] [Algebra.IsAlgebraic k F]
    (p : Chart S F) {B C : Type} [CommRing B] [Algebra k B] [Algebra F B] [IsScalarTower k F B]
    [CommRing C] [Algebra k C] [Algebra F C] [IsScalarTower k F C] {π : B →ₐ[F] C}
    (hπ : Function.Surjective π) (hI : RingHom.ker π ^ 2 = ⊥) (f : p.ring →ₐ[F] C) (y : S.Points B)
    (h : mapPoint (π.restrictScalars k) y = mapPoint (f.restrictScalars k) p.point) :
    ∃ (f' : p.ring →ₐ[F] B) (g : S.Group B), π.comp f' = f ∧
      mapGroup (π.restrictScalars k) g = 1 ∧ g • mapPoint (f'.restrictScalars k) p.point = y := by
  let e := Ideal.quotientKerAlgEquivOfSurjective hπ
  let e₁ := e.toAlgHom.restrictScalars k
  let e₂ := e.symm.toAlgHom.restrictScalars k
  have he : e₁.comp (Ideal.Quotient.mkₐ k (RingHom.ker π)) = π.restrictScalars k := rfl
  have he' : e₂.comp (π.restrictScalars k) = Ideal.Quotient.mkₐ k (RingHom.ker π) :=
    AlgHom.ext fun x ↦ e.symm_apply_apply (Ideal.Quotient.mk _ x)
  obtain ⟨f', g, h₁, h₂, h₃⟩ := p.exists_algHom_lift hI (e.symm.toAlgHom.comp f) 1 y (by
    rw [one_smul, ← he', mapPoint_comp, h, ← mapPoint_comp]
    rfl)
  refine ⟨f', g, AlgHom.ext fun x ↦ ?_, ?_, h₃⟩
  · exact (congrArg e congr($h₁ x)).trans (e.apply_symm_apply _)
  · rw [← he, mapGroup_comp, h₂, map_one]

/-- The product rule for the second components of matrices of dual numbers. -/
theorem map_snd_mul {κ m : Type*} [CommRing κ] [Fintype m] (M N : Matrix m m κ[ε]) :
    (M * N).map snd = M.map fst * N.map snd + M.map snd * N.map fst := by
  refine ext fun i j ↦ ?_
  rw [map_apply, mul_apply, snd_sum]
  simp_rw [DualNumber.snd_mul, Finset.sum_add_distrib]
  rfl

variable {k : Type} [Field k] {S : QuotientStack k} {ι : Type} {m : ι → ℕ}

/-- Maps from a quotient stack to the quotient stacks of square matrices give square matrices that
deform freely, if any deformations of the matrices along an ideal of square zero come from one of
the point. -/
def DeformFreely (φ : ∀ t, Map S (matrixStack (m t) k)) : Prop :=
  ∀ ⦃A : Type⦄ [CommRing A] [Algebra k A] ⦃I : Ideal A⦄, I ^ 2 = ⊥ →
    ∀ (x : S.Points (A ⧸ I)) (M : ∀ t, Matrix (Fin (m t)) (Fin (m t)) A),
      (∀ t, matrixStack.points _ ((φ t).onPoints x) = (M t).map (Ideal.Quotient.mk I)) →
        ∃ y : S.Points A, mapPoint (Ideal.Quotient.mkₐ k I) y = x ∧
          ∀ t, matrixStack.points _ ((φ t).onPoints y) = M t

namespace DeformFreely

variable {φ : ∀ t, Map S (matrixStack (m t) k)} (h : DeformFreely φ)

include h

/-- The deformations along a surjective map whose kernel has square zero. -/
theorem exists_lift_of_surjective {A B : Type} [CommRing A] [Algebra k A] [CommRing B]
    [Algebra k B] {π : A →ₐ[k] B} (hπ : Function.Surjective π) (hI : RingHom.ker π ^ 2 = ⊥)
    (x : S.Points B) (M : ∀ t, Matrix (Fin (m t)) (Fin (m t)) A)
    (hM : ∀ t, matrixStack.points _ ((φ t).onPoints x) = (M t).map π) :
    ∃ y : S.Points A, mapPoint π y = x ∧ ∀ t, matrixStack.points _ ((φ t).onPoints y) = M t := by
  let e := Ideal.quotientKerAlgEquivOfSurjective hπ
  have he : e.toAlgHom.comp (Ideal.Quotient.mkₐ k (RingHom.ker π)) = π := rfl
  obtain ⟨y, hy, hy'⟩ := h hI (mapPoint e.symm.toAlgHom x) M fun t ↦ by
    rw [Map.onPoints_mapPoint]
    refine ext fun i j ↦ ?_
    exact (congrArg e.symm congr($(hM t) i j)).trans (e.symm_apply_apply (Ideal.Quotient.mk _ _))
  refine ⟨y, ?_, hy'⟩
  rw [← he, mapPoint_comp, hy, ← mapPoint_comp]
  exact (congrArg (mapPoint · x) (AlgHom.ext e.apply_symm_apply)).trans (mapPoint_id x)

variable [Fintype k] {F : Type} [Field F] [Algebra k F] [Algebra.IsAlgebraic k F] (p : Chart S F)

/-- The charts are smooth. -/
theorem formallySmooth_chart : Algebra.FormallySmooth F p.ring := by
  refine .of_comp_surjective fun B _ _ I hI f ↦ ?_
  let : Algebra k B := ((algebraMap F B).comp (algebraMap k F)).toAlgebra
  have : IsScalarTower k F B := .of_algebraMap_eq fun _ ↦ rfl
  let x := mapPoint (f.restrictScalars k) p.point
  choose M hM using fun t i j ↦
    Ideal.Quotient.mk_surjective (matrixStack.points _ ((φ t).onPoints x) i j)
  obtain ⟨y, hy, -⟩ := h hI x (fun t ↦ .of (M t)) fun t ↦ ext fun i j ↦ (hM t i j).symm
  obtain ⟨f', -, h, -, -⟩ := p.exists_algHom_lift hI f 1 y (hy.trans (one_smul _ x).symm)
  exact ⟨f', h⟩

variable (P : Ideal p.ring) [P.IsPrime]

/-- There are derivations from the functions on a chart to the residue field of a point that take
arbitrary values at the entries of the matrices, up to multiples of the matrices. -/
theorem exists_derivation (N : ∀ t, Matrix (Fin (m t)) (Fin (m t)) P.ResidueField) :
    ∃ d : Derivation F p.ring P.ResidueField, ∀ t, ∃ X Y : Matrix (Fin (m t)) (Fin (m t)) _,
      (matrixStack.points _ ((φ t).onPoints p.point)).map d =
        N t + X * (matrixStack.points _ ((φ t).onPoints p.point)).map (algebraMap _ _) +
          (matrixStack.points _ ((φ t).onPoints p.point)).map (algebraMap _ _) * Y := by
  let κ := P.ResidueField
  let f₀ := IsScalarTower.toAlgHom F p.ring κ
  let π : κ[ε] →ₐ[F] κ := fstHom F κ κ
  have hπ : Function.Surjective π := fun x ↦ ⟨inl x, rfl⟩
  have hI : RingHom.ker π ^ 2 = ⊥ := kerIdeal_sq κ κ
  let M t := matrixStack.points _ ((φ t).onPoints p.point)
  let M' t : Matrix (Fin (m t)) (Fin (m t)) κ[ε] := (M t).map (fun a ↦ inl (f₀ a)) + (N t).map inr
  obtain ⟨y, hy, hy'⟩ := h.exists_lift_of_surjective (π := π.restrictScalars k) hπ hI
    (mapPoint (f₀.restrictScalars k) p.point) M' fun t ↦ by
      rw [Map.onPoints_mapPoint]
      refine ext fun i j ↦ ?_
      change _ = fst (inl (f₀ (M t i j)) + inr (N t i j))
      rw [fst_add, fst_inl, fst_inr, add_zero]
      rfl
  obtain ⟨f, g, h₁, h₂, h₃⟩ := p.exists_lift_of_surjective hπ hI f₀ y hy
  have hf (a : p.ring) : (f a).fst = algebraMap p.ring κ a := congr($h₁ a)
  let d : Derivation F p.ring κ := .mk' ((sndHom κ κ).restrictScalars F ∘ₗ f.toLinearMap)
    fun a b ↦ by
      change (f (a * b)).snd = a • (f b).snd + b • (f a).snd
      rw [map_mul, DualNumber.snd_mul, hf, hf, Algebra.smul_def, Algebra.smul_def]
      exact congrArg _ (mul_comm _ _)
  refine ⟨d, fun t ↦ ?_⟩
  let a := matrixStack.group _ ((φ t).onGroup _ g⁻¹)
  have ha : matrixStack.group _ (mapGroup (π.restrictScalars k) ((φ t).onGroup _ g⁻¹)) = 1 := by
    rw [← Map.onGroup_mapGroup, map_inv, h₂, inv_one, map_one, map_one]
  have ha₁ : a.1.1.map fst = 1 := congr(($ha).1.1)
  have ha₂ : (a.2⁻¹).1.map fst = 1 := by
    have h₄ : GeneralLinearGroup.map (fstHom κ κ κ).toRingHom a.2 = 1 := congr(($ha).2)
    rw [← inv_eq_one, ← map_inv] at h₄
    exact congrArg Units.val h₄
  have hM₁ : (M' t).map fst = (M t).map (algebraMap p.ring κ) := ext fun i j ↦ by simp [M', f₀]
  have hM₂ : (M' t).map snd = N t := ext fun i j ↦ by simp [M']
  have h₄ : (M t).map f = a.1.1 * M' t * (a.2⁻¹).1 := by
    rw [← hy' t, ← matrixStack.points_smul, ← Map.onPoints_smul, ← h₃, inv_smul_smul,
      Map.onPoints_mapPoint]
    rfl
  have h₅ : (a.1.1 * M' t).map fst = (M t).map (algebraMap p.ring κ) :=
    (Matrix.map_mul (f := (fstHom κ κ κ).toRingHom)).trans <|
      (congrArg₂ (· * ·) ha₁ hM₁).trans (one_mul _)
  refine ⟨a.1.1.map snd, (a.2⁻¹).1.map snd, congr(($h₄).map snd).trans ?_⟩
  rw [map_snd_mul, map_snd_mul, ha₁, ha₂, h₅, hM₁, hM₂, one_mul, mul_one]
  exact add_comm _ _

omit P [P.IsPrime] in
/-- **The local form of square matrices.** If square matrices deform freely, every point of a chart
has an étale neighbourhood with étale coordinates, such that each matrix is equivalent there to a
block matrix: one block is the identity matrix, and the entries of the other one are some of the
coordinates, which vanish at the point. -/
theorem exists_localForm [Finite ι] (P : PrimeSpectrum p.ring) :
    ∃ (r s : ι → ℕ) (e : ∀ t, Fin (m t) ≃ Fin (r t) ⊕ Fin (s t)) (q : Chart S F) (f : q ⟶ p)
      (Q : PrimeSpectrum q.ring) (n : ℕ)
      (θ : MvPolynomial (Fin n ⊕ Σ t, Fin (s t) × Fin (s t)) F →ₐ[F] q.ring),
      Chart.IsEtale f ∧ Q.comap f.algHom.toRingHom = P ∧ θ.toRingHom.Etale ∧
        (∀ i, θ (X (.inr i)) ∈ Q.asIdeal) ∧ ∀ t, ∃ U V : GL (Fin (m t)) q.ring,
          matrixStack.points _ ((φ t).onPoints q.point) =
            U.1 * (fromBlocks 1 0 0 (.of fun i j ↦ θ (X (.inr ⟨t, i, j⟩)))).submatrix (e t) (e t) *
              V.1 := by
  have : Algebra.FormallySmooth F p.ring := h.formallySmooth_chart p
  have : Algebra.FinitePresentation F p.ring :=
    Algebra.FinitePresentation.of_finiteType.1 inferInstance
  have : Algebra.IsSmoothAt F P.asIdeal := .comp F p.ring (Localization.AtPrime P.asIdeal)
  obtain ⟨r, s, e, g, n, θ, hg, hθ, hP, hM⟩ := Algebra.IsSmoothAt.exists_etale_matrix (F := F)
    P.asIdeal _ (h.exists_derivation p P.asIdeal)
  let B := Localization.Away g
  have : Algebra.Etale p.ring B := .of_isLocalizationAway g
  obtain ⟨Q, hQ⟩ : P ∈ Set.range (PrimeSpectrum.comap (algebraMap p.ring B)) := by
    rw [PrimeSpectrum.localization_away_comap_range B g]
    exact hg
  let θ' : MvPolynomial (Fin n ⊕ Σ t, Fin (s t) × Fin (s t)) F →ₐ[F] (p.ofEtale B).ring :=
    ⟨θ.toRingHom, fun c ↦ (θ.commutes c).trans (IsScalarTower.algebraMap_apply F p.ring B c)⟩
  refine ⟨r, s, e, p.ofEtale B, p.ofEtaleMap B, Q, n, θ', p.isEtale_ofEtaleMap B, hQ, hθ,
    fun i ↦ ?_, fun t ↦ ?_⟩
  · refine Ideal.map_le_iff_le_comap.2 (fun x hx ↦ ?_) (hP i)
    exact (congrArg PrimeSpectrum.asIdeal hQ).ge hx
  · obtain ⟨U, V, hUV⟩ := hM t
    refine ⟨U, V, Eq.trans ?_ hUV⟩
    exact congrArg (matrixStack.points _) ((φ t).onPoints_mapPoint _ _)

end DeformFreely

section Web

variable {N : ℕ} {W : Web N} {A : Type} [CommRing A]

/-- The matrix of a vertex lifts along an ideal of square zero to one with any given square block
that lifts its block. -/
theorem Web.Corner.exists_map_eq {a : ℕ} (κ : W.Corner a) {I : Ideal A} (hI : I ^ 2 = ⊥)
    (g : blockSubgroup (W.vertex κ.vertex) (A ⧸ I)) (M : Matrix (Fin a) (Fin a) A)
    (hM : g.1.1.submatrix κ.row κ.col = M.map (Ideal.Quotient.mk I)) :
    ∃ g' : blockSubgroup (W.vertex κ.vertex) A,
      blockSubgroup.map _ (Ideal.Quotient.mk I) g' = g ∧ g'.1.1.submatrix κ.row κ.col = M := by
  obtain ⟨z, hz⟩ := blockSubgroup.surjective_map (W.vertex κ.vertex) hI g
  let M' (p : Fin N × Fin N) : A :=
    Function.extend (Prod.map κ.row κ.col) (Function.uncurry M) (Function.uncurry z.1.1) p
  have hM' (i j) : M' (κ.row i, κ.col j) = M i j :=
    (κ.row.injective.prodMap κ.col.injective).extend_apply (Function.uncurry M) _ (i, j)
  have hM'' (p q) (h : ¬ ∃ i j, κ.row i = p ∧ κ.col j = q) : M' (p, q) = z.1.1 p q :=
    Function.extend_apply' _ _ _ fun ⟨i, hi⟩ ↦ h ⟨i.1, i.2, congr(($hi).1), congr(($hi).2)⟩
  obtain ⟨g', hg', hg''⟩ := blockSubgroup.exists_map_eq hI (M := .of fun p q ↦ M' (p, q)) (g := g)
    (by
      ext p q
      by_cases h : ∃ i j, κ.row i = p ∧ κ.col j = q
      · obtain ⟨i, j, rfl, rfl⟩ := h
        exact (congrArg _ (hM' i j)).trans congr($hM i j).symm
      · exact (congrArg _ (hM'' p q h)).trans congr(($hz).1.1 p q)) fun p q h ↦ by
    refine (hM'' p q ?_).trans (z.2 p q h)
    rintro ⟨i, j, rfl, rfl⟩
    exact h (κ.vertex_eq i j)
  exact ⟨g', hg'', ext fun i j ↦ (congr($hg' (κ.row i) (κ.col j))).trans (hM' i j)⟩

/-- Square blocks of the matrices of different vertices of a web deform freely. -/
theorem Web.Corner.deformFreely (κ : ∀ t, W.Corner (m t))
    (hκ : Function.Injective fun t ↦ (κ t).vertex) : DeformFreely fun t ↦ (κ t).map k := by
  intro A _ _ I hI x M hM
  have h (a) : ∃ g : blockSubgroup (W.vertex a) A,
      blockSubgroup.map _ (Ideal.Quotient.mk I) g = W.points _ x a ∧
        ∀ t, (κ t).vertex = a → g.1.1.submatrix (κ t).row (κ t).col = M t := by
    by_cases ha : ∃ t, (κ t).vertex = a
    · obtain ⟨t, rfl⟩ := ha
      obtain ⟨g, hg, hg'⟩ := (κ t).exists_map_eq hI (W.points _ x _) (M t) (hM t)
      refine ⟨g, hg, fun t' h ↦ ?_⟩
      obtain rfl := hκ h
      exact hg'
    · obtain ⟨g, hg⟩ := blockSubgroup.surjective_map (W.vertex a) hI (W.points _ x a)
      exact ⟨g, hg, fun t h ↦ (ha ⟨t, h⟩).elim⟩
  choose y hy hy' using h
  exact ⟨(W.points A).symm y, (W.points _).injective (funext hy), fun t ↦ hy' _ t rfl⟩

end Web

end WebsterWilliamson
