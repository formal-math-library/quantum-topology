import Canon.Lemmas.AlgebraicGeometry.Grassmannian.Incidence
import Canon.Lemmas.AffineGroup.Torsor.Modification
import Canon.Lemmas.LanglandsStatement.Hecke.DiscFunctionsMap
import Canon.Lemmas.LanglandsStatement.Hecke.ModificationBound
import Canon.Lemmas.LanglandsStatement.Hecke.ModificationChange
import Canon.Lemmas.LanglandsStatement.Hecke.QuotientChange

/-!
# Modifications of descended torsors on discs descend

Let a torsor on the disc of a tuple over `A` come from one on the disc of a tuple over `R`.  For a
group with a faithful representation and a normalised integral, every modification of it comes
from a modification over each algebra between `R` and inside `A` that contains finitely many given
elements of `A`: these are the entries of a projection onto coordinates of its lattice.

## Main results

* `LanglandsTheory.PointsDescend.exists_finset_submodule_descend`
* `LanglandsTheory.PointsDescend.exists_isQuotientChange_discHom`
* `LanglandsTheory.PointsDescend.exists_finset_modification_descend`
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open HopfAlgebra ClassicalLanglands BeilinsonDrinfeldGrassmannian
open RightComodule (IsNormalizedIntegral)
open Grassmannian (extendSubmodule vectorMap)
open scoped TensorProduct

namespace LanglandsTheory.PointsDescend

/-- A submodule with projective quotient is extended from every subring that contains finitely many
given elements: the entries of a projection along it. -/
theorem exists_finset_submodule_descend {A : Type u} [CommRing A] {ι : Type u} [Fintype ι]
    (N : Submodule A (ι → A)) [Module.Projective A ((ι → A) ⧸ N)] :
    ∃ s : Finset A, ∀ (R : Type u) [CommRing R] [Algebra R A],
      Function.Injective (algebraMap R A) → ↑s ⊆ Set.range (algebraMap R A) →
        ∃ N' : Submodule R (ι → R), Module.Projective R ((ι → R) ⧸ N') ∧
          extendSubmodule A N' = N := by
  classical
  obtain ⟨e, he, hN⟩ := Grassmannian.exists_matrix_forall_extendSubmodule_eq_ker.{u, u} N
  have hN' : N = LinearMap.ker e.mulVecLin := by
    have h := hN A
    rw [show e.map (algebraMap A A) = e from by ext; rfl] at h
    rw [← h]
    refine le_antisymm (fun v hv => ?_) (Submodule.span_le.2 ?_)
    · exact cast (congrArg (· ∈ extendSubmodule A N)
        (show vectorMap A v = v from funext fun i => by simp))
        (Grassmannian.vectorMap_mem_extendSubmodule hv)
    · rintro _ ⟨v, hv, rfl⟩
      exact cast (congrArg (· ∈ N) (show v = vectorMap A v from funext fun i => by simp)) hv
  refine ⟨Finset.univ.image fun p : ι × ι => e p.1 p.2, fun R _ _ hinj hs => ?_⟩
  choose e' he' using fun i j => hs (Finset.mem_image.2 ⟨(i, j), Finset.mem_univ _, rfl⟩)
  let E : Matrix ι ι R := Matrix.of e'
  have hE : E.map (algebraMap R A) = e := by
    ext i j
    exact he' i j
  have hE2 : E * E = E := Matrix.map_injective hinj (by
    show (E * E).map (algebraMap R A) = E.map (algebraMap R A)
    rw [Matrix.map_mul, hE, he])
  refine ⟨LinearMap.ker E.mulVecLin, ?_, le_antisymm (Submodule.span_le.2 ?_) fun v hv => ?_⟩
  · refine Module.Projective.of_split
      ((LinearMap.ker E.mulVecLin).liftQ E.mulVecLin le_rfl) (LinearMap.ker E.mulVecLin).mkQ ?_
    refine Submodule.linearMap_qext _ (LinearMap.ext fun v => ?_)
    show (LinearMap.ker E.mulVecLin).mkQ (E.mulVec v) = (LinearMap.ker E.mulVecLin).mkQ v
    rw [← sub_eq_zero, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
      LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_sub, Matrix.mulVec_mulVec, hE2,
      sub_self]
  · rintro _ ⟨v, hv, rfl⟩
    rw [hN', SetLike.mem_coe, LinearMap.mem_ker, Matrix.mulVecLin_apply, ← hE]
    have hv' : E.mulVec v = 0 := hv
    refine funext fun i => ((RingHom.map_mulVec (algebraMap R A) E v i).symm).trans ?_
    rw [hv', Pi.zero_apply, map_zero, Pi.zero_apply]
  · rw [hN', LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv
    have key : v = ∑ j, v j • vectorMap A (Pi.single j (1 : R) - E.mulVec (Pi.single j 1)) := by
      funext i
      have h := congrFun hv i
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at h
      simp [Finset.sum_apply, Finset.sum_sub_distrib, mul_sub,
        Pi.single_apply, apply_ite (algebraMap R A), E, he', mul_comm, h]
    rw [key]
    refine sum_mem fun j _ => Submodule.smul_mem _ _
      (Grassmannian.vectorMap_mem_extendSubmodule ?_)
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_sub, Matrix.mulVec_mulVec, hE2,
      sub_self]

/-- Over the ring itself a submodule is its own extension. -/
theorem extendSubmodule_self {R : Type u} [CommRing R] {ι : Type u} [Fintype ι]
    (N : Submodule R (ι → R)) : extendSubmodule R N = N :=
  le_antisymm (Submodule.span_le.2 fun _ ⟨v, hv, e⟩ => e ▸
      cast (congrArg (· ∈ N) (funext fun i => by simp : v = vectorMap R v)) hv)
    fun v hv => cast (congrArg (· ∈ extendSubmodule R N) (funext fun i => by simp :
      vectorMap R v = v)) (Grassmannian.vectorMap_mem_extendSubmodule hv)

/-- The identity is a change of parameters. -/
theorem isQuotientChange_id {R S E : Type u} [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup E] [Module S E] [Module R E] [IsScalarTower R S E] (J : Ideal S) :
    IsQuotientChange (B := R) J J (AlgHom.id R S) (LinearMap.id : E →ₗ[R] E) where
  map_smul _ _ := rfl
  map_ideal := Ideal.map_id _
  mem_span_range s := Submodule.mem_sup_left (Submodule.subset_span ⟨s, rfl⟩)
  span_range := by
    rw [show Set.range (LinearMap.id : E →ₗ[R] E) = Set.univ from Set.range_id]
    exact Submodule.span_univ
  tensor w hw := by
    obtain ⟨v, rfl⟩ := (TensorProduct.lid R E).symm.surjective w
    rw [TensorProduct.lid_symm_apply, LinearMap.liftBaseChange_tmul, one_smul] at hw
    rw [TensorProduct.lid_symm_apply, LinearMap.lTensor_tmul, LinearMap.restrictScalars_apply,
      Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero _).2 (show v ∈ _ from hw),
      TensorProduct.tmul_zero]

section Descend

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {I : Type u} [Fintype I] {R : Type u} [CommRing R] [Algebra k R]
  {A : Type u} [CommRing A] [Algebra k A] [Algebra R A] [IsScalarTower k R A]
  {H : Type u} [CommRing H] [HopfAlgebra k H]
  {x : I → ((Spec (.of R)).asOver (Spec (.of k)) ⟶ X)}
  {y : I → ((Spec (.of A)).asOver (Spec (.of k)) ⟶ X)}
  {n : ℕ} {c : Fin n → Fin n → H}

/-- The sections of a bundle on the disc as a module over the parameters. -/
@[reducible] def rowsParamModule (T : AffineTorsor k H (discRing x)) : Module R (T.rows c) :=
  Module.compHom _ (algebraMap R (discRing x))

attribute [local instance] rowsParamModule

theorem isScalarTower_rowsParamModule (T : AffineTorsor k H (discRing x)) :
    IsScalarTower R (discRing x) (T.rows c) :=
  IsScalarTower.of_algebraMap_smul fun _ _ => rfl

attribute [local instance] isScalarTower_rowsParamModule

variable (hy : ∀ j, y j = algHomEquivSpec (IsScalarTower.toAlgHom k R A) ≫ x j)
  {T : AffineTorsor k H (discRing x)} {T' : AffineTorsor k H (discRing y)}

/-- The sections of a torsor on the disc change with the parameters by extension of scalars. -/
theorem exists_isQuotientChange_discHom (hc : FDComod.IsComatrix (k := k) c)
    (G : AffineTorsor.Hom (discHom hy) T T') (e : ℕ) :
    letI : Algebra R (discRing y) :=
      ((algebraMap A (discRing y)).comp (algebraMap R A)).toAlgebra
    letI : Module R (T'.rows c) := Module.compHom _ (algebraMap R A)
    haveI := isScalarTower_rowsParamModule (c := c) T
    haveI := isScalarTower_rowsParamModule (c := c) T'
    haveI : IsScalarTower R A (T'.rows c) := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
    ∃ (φ : discRing x →ₐ[R] discRing y) (φE : T.rows c →ₗ[R] T'.rows c),
      (∀ s, φ s = discHom hy s) ∧ (∀ v, φE v = G.mapRows v) ∧
      IsQuotientChange (B := A) (discKer x 0 ^ e) (discKer y 0 ^ e) φ φE := by
  let _ : Algebra R (discRing y) := ((algebraMap A (discRing y)).comp (algebraMap R A)).toAlgebra
  let _ : Algebra (discRing x) (discRing y) := (discHom hy).toRingHom.toAlgebra
  let _ : Module R (T'.rows c) := Module.compHom _ (algebraMap R A)
  have := isScalarTower_rowsParamModule (c := c) T
  have := isScalarTower_rowsParamModule (c := c) T'
  have : IsScalarTower R A (T'.rows c) := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have : IsScalarTower R (discRing x) (discRing y) :=
    IsScalarTower.of_algebraMap_eq fun a => (discHom_algebraMap hy a).symm
  let _ : Algebra (discRing x) T'.A :=
    ((algebraMap (discRing y) T'.A).comp (algebraMap (discRing x) (discRing y))).toAlgebra
  have : IsScalarTower (discRing x) (discRing y) T'.A := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower R (discRing x) (T'.rows c) :=
    IsScalarTower.of_algebraMap_smul fun a v => by
      rw [← algebraMap_smul (discRing y) (algebraMap R (discRing x) a) v,
        ← IsScalarTower.algebraMap_apply R (discRing x) (discRing y)]
      rfl
  have := T.isTorsor.projective_equivariantRows hc
  have := T.isTorsor.finite_equivariantRows hc
  have : Module.Projective (discRing x) (T.rows c) := ‹_›
  have : Module.Finite (discRing x) (T.rows c) := ‹_›
  let φE : T.rows c →ₗ[discRing x] T'.rows c :=
    { toFun := G.mapRows
      map_add' := map_add G.mapRows
      map_smul' := fun b v => (G.mapRows_smul b v).trans (algebraMap_smul (discRing y) b _) }
  have hθ' := exists_quotient_change_discHom hy e
  rw [show (IsScalarTower.toAlgHom k R A).toRingHom.toAlgebra = ‹Algebra R A› from
    Algebra.algebra_ext _ _ fun _ => rfl] at hθ'
  obtain ⟨θ, hθ, hθe⟩ := hθ'
  have hJ : (discKer x 0 ^ e).map (algebraMap (discRing x) (discRing y)) = discKer y 0 ^ e := by
    rw [Ideal.map_pow]
    exact congrArg (· ^ e) (map_discKer_discHom hy)
  exact ⟨IsScalarTower.toAlgHom R (discRing x) (discRing y), φE.restrictScalars R, fun _ => rfl,
    fun _ => rfl, IsQuotientChange.of_bijective φE
      (G.bijective_liftBaseChange_rows (fun _ => rfl) hc φE fun _ => rfl) hJ θ hθ hθe⟩

/-- Spanning sections modulo a power of the ideal go to spanning sections. -/
theorem exists_sub_mapRows_mem (hc : FDComod.IsComatrix (k := k) c)
    (G : AffineTorsor.Hom (discHom hy) T T') {ι : Type u} [Fintype ι] {z : ι → T.rows c} {e : ℕ}
    (hz : ∀ v : T.rows c, ∃ r, v - Fintype.linearCombination R z r ∈
      (discKer x 0 ^ e) • (⊤ : Submodule (discRing x) (T.rows c))) (v : T'.rows c) :
    ∃ r, v - Fintype.linearCombination A (fun i => G.mapRows (z i)) r ∈
      (discKer y 0 ^ e) • (⊤ : Submodule (discRing y) (T'.rows c)) := by
  let _ : Algebra R (discRing y) := ((algebraMap A (discRing y)).comp (algebraMap R A)).toAlgebra
  let _ : Module R (T'.rows c) := Module.compHom _ (algebraMap R A)
  have := isScalarTower_rowsParamModule (c := c) T
  have := isScalarTower_rowsParamModule (c := c) T'
  have : IsScalarTower R A (T'.rows c) := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  obtain ⟨φ, φE, -, hφE, hQC⟩ := exists_isQuotientChange_discHom hy hc G e
  rw [show (fun i => G.mapRows (z i)) = φE ∘ z from funext fun i => (hφE (z i)).symm]
  exact hQC.exists_sub_mem hz v

variable {P : AffineTorsor k H (puncturedRing x)} {P' : AffineTorsor k H (puncturedRing y)}
  [Algebra (discRing x) P.A] [IsScalarTower (discRing x) (puncturedRing x) P.A]
  [Algebra (discRing y) P'.A] [IsScalarTower (discRing y) (puncturedRing y) P'.A]

omit [Algebra (discRing x) P.A] [IsScalarTower (discRing x) (puncturedRing x) P.A] in
/-- Coordinates that give a lattice over larger parameters give one over those inside them. -/
theorem exists_lattice_descend (hc : FDComod.IsComatrix (k := k) c)
    (hinj : Function.Injective (algebraMap R A)) (G₀ : AffineTorsor.Hom (discHom hy) T T')
    {ι : Type u} [Fintype ι] (z : ι → T.rows c) {e : ℕ}
    (hz : ∀ v : T.rows c, ∃ r, v - Fintype.linearCombination R z r ∈
      (discKer x 0 ^ e) • (⊤ : Submodule (discRing x) (T.rows c)))
    {L' : Submodule (discRing y) (T'.rows c)} (hL' : (discKer y 0 ^ e) • ⊤ ≤ L')
    (N : Submodule R (ι → R)) [Module.Projective R ((ι → R) ⧸ N)]
    (hN : extendSubmodule A N = latticeCoords A (fun i => G₀.mapRows (z i)) L') :
    ∃ L : Submodule (discRing x) (T.rows c),
      (discKer x 0 ^ e) • ⊤ ≤ L ∧ latticeCoords R z L = N := by
  let _ : Algebra R (discRing y) := ((algebraMap A (discRing y)).comp (algebraMap R A)).toAlgebra
  let _ : Module R (T'.rows c) := Module.compHom _ (algebraMap R A)
  have : IsScalarTower R A (T'.rows c) := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  obtain ⟨φ, φE, -, hφE, hQC⟩ := exists_isQuotientChange_discHom hy hc G₀ e
  obtain ⟨𝔞, h𝔞⟩ := exists_ideal_isLatticeCoords hz N
  have hbot : 𝔞 = ⊥ := le_bot_iff.1 (((h𝔞 A (discRing y) (T'.rows c) _ φ φE hQC).1
    ⟨L', hL', by rw [show φE ∘ z = fun i => G₀.mapRows (z i) from funext fun i => hφE (z i), hN]⟩
      ).trans ((RingHom.injective_iff_ker_eq_bot _).1 hinj).le)
  obtain ⟨L, hL, hLN⟩ := (h𝔞 R (discRing x) (T.rows c) _ (AlgHom.id R _) LinearMap.id
    (isQuotientChange_id (discKer x 0 ^ e))).2 (by rw [hbot]; exact bot_le)
  rw [extendSubmodule_self] at hLN
  exact ⟨L, hL, hLN⟩

/-- Coordinates that give a modification over larger parameters give one over those inside them. -/
theorem exists_isModificationCoords_descend (hc : FDComod.IsComatrix (k := k) c)
    (htop : Algebra.adjoin k (Set.range fun p : Fin n × Fin n => c p.1 p.2) = ⊤)
    {μ : H →ₗ[k] k} (hμ : IsNormalizedIntegral μ) (hinj : Function.Injective (algebraMap R A))
    (f : AffineTorsor.Hom (IsScalarTower.toAlgHom k (discRing x) (puncturedRing x)) T P)
    (f' : AffineTorsor.Hom (IsScalarTower.toAlgHom k (discRing y) (puncturedRing y)) T' P')
    (G₀ : AffineTorsor.Hom (discHom hy) T T') (G : AffineTorsor.Hom (puncturedHom hy) P P')
    (hfG : ∀ a, f'.toAlgHom (G₀.toAlgHom a) = G.toAlgHom (f.toAlgHom a))
    {ι : Type u} [Fintype ι] (z : ι → T.rows c) {m : ℕ}
    (hz : ∀ v : T.rows c, ∃ r, v - Fintype.linearCombination R z r ∈
      (discKer x 0 ^ (2 * m)) • (⊤ : Submodule (discRing x) (T.rows c)))
    {L : Submodule (discRing x) (T.rows c)} (hL : (discKer x 0 ^ (2 * m)) • ⊤ ≤ L)
    [Module.Projective R ((ι → R) ⧸ latticeCoords R z L)]
    (h : IsModificationCoords A (discKer y 0) f' (fun i => G₀.mapRows (z i)) m
      (extendSubmodule A (latticeCoords R z L))) :
    IsModificationCoords R (discKer x 0) f z m (latticeCoords R z L) := by
  let _ : Algebra R (discRing y) := ((algebraMap A (discRing y)).comp (algebraMap R A)).toAlgebra
  let _ : Algebra (discRing x) (discRing y) := (discHom hy).toRingHom.toAlgebra
  let _ : Module R (T'.rows c) := Module.compHom _ (algebraMap R A)
  have : IsScalarTower R A (T'.rows c) := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  obtain ⟨φ, φE, hφ, hφE, hQC⟩ := exists_isQuotientChange_discHom hy hc G₀ (2 * m)
  have hθ : ∀ e : ℕ, ∃ θ : A ⊗[R] (discRing x ⧸ discKer x 0 ^ e) →+ discRing y ⧸ discKer y 0 ^ e,
      Function.Injective θ ∧ ∀ s, θ (1 ⊗ₜ Ideal.Quotient.mk _ s) =
        Ideal.Quotient.mk _ (algebraMap _ _ s) := fun e => by
    have hθ' := exists_quotient_change_discHom hy e
    rw [show (IsScalarTower.toAlgHom k R A).toRingHom.toAlgebra = ‹Algebra R A› from
      Algebra.algebra_ext _ _ fun _ => rfl] at hθ'
    obtain ⟨θ, hθb, hθe⟩ := hθ'
    refine ⟨θ, hθb.1, fun s => (hθe 1 s).trans (congrArg _ ?_)⟩
    rw [map_one, one_mul]
    rfl
  obtain ⟨𝔟, h𝔟⟩ := exists_ideal_isModificationCoords (f := f) (isBandIdeal_discKer x) hc htop hμ
    hz hL
  have hA := h𝔟 A (discRing y) (puncturedRing y) T' P' (discKer y 0) φ (discHom hy)
    (puncturedHom hy) f' G₀ G φE (isBandIdeal_discKer y) (map_discKer_discHom hy) hφ
    (fun _ => rfl) (fun s => puncturedHom_algebraMap hy s) hfG hφE hQC hθ
  rw [show φE ∘ z = fun i => G₀.mapRows (z i) from funext fun i => hφE (z i)] at hA
  have hbot : 𝔟 = ⊥ :=
    le_bot_iff.1 ((hA.1 h).trans ((RingHom.injective_iff_ker_eq_bot _).1 hinj).le)
  let _ : Algebra (discRing x) (discRing x) := Algebra.id _
  have hR := (h𝔟 R (discRing x) (puncturedRing x) T P (discKer x 0) (AlgHom.id R _)
    (AlgHom.id k _) (AlgHom.id k _) f (AffineTorsor.Hom.id T) (AffineTorsor.Hom.id P) LinearMap.id
    (isBandIdeal_discKer x) (Ideal.map_id _) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (fun v => Subtype.ext (funext fun _ => rfl))
    (isQuotientChange_id (discKer x 0 ^ (2 * m)))
    (fun e => ⟨(TensorProduct.lid R (discRing x ⧸ discKer x 0 ^ e)).toLinearMap.toAddMonoidHom,
      (TensorProduct.lid R _).injective, fun s => by simp⟩)).2 (by rw [hbot]; exact bot_le)
  rw [extendSubmodule_self] at hR
  exact hR

/-- A modification whose coordinates are extended from an algebra inside the parameters comes from
a modification over it. -/
theorem exists_modification_descend_of_coords (hc : FDComod.IsComatrix (k := k) c)
    (htop : Algebra.adjoin k (Set.range fun p : Fin n × Fin n => c p.1 p.2) = ⊤)
    {μ : H →ₗ[k] k} (hμ : IsNormalizedIntegral μ) (hinj : Function.Injective (algebraMap R A))
    (f : AffineTorsor.Hom (IsScalarTower.toAlgHom k (discRing x) (puncturedRing x)) T P)
    (f' : AffineTorsor.Hom (IsScalarTower.toAlgHom k (discRing y) (puncturedRing y)) T' P')
    (G₀ : AffineTorsor.Hom (discHom hy) T T') (G : AffineTorsor.Hom (puncturedHom hy) P P')
    (hfG : ∀ a, f'.toAlgHom (G₀.toAlgHom a) = G.toAlgHom (f.toAlgHom a))
    {ι : Type u} [Fintype ι] (z : ι → T.rows c) {m : ℕ}
    (hz : ∀ v : T.rows c, ∃ r, v - Fintype.linearCombination R z r ∈
      (discKer x 0 ^ (2 * m)) • (⊤ : Submodule (discRing x) (T.rows c)))
    {Q' : AffineTorsor k H (discRing y)}
    (g' : AffineTorsor.Hom (IsScalarTower.toAlgHom k (discRing y) (puncturedRing y)) Q' P')
    (h1 : (discKer y 0 ^ m) • g'.rowsImage c ≤ f'.rowsImage c)
    (h2 : (discKer y 0 ^ m) • f'.rowsImage c ≤ g'.rowsImage c)
    (N : Submodule R (ι → R)) [Module.Projective R ((ι → R) ⧸ N)]
    (hN : extendSubmodule A N = latticeCoords A (fun i => G₀.mapRows (z i))
      (((discKer y 0 ^ m) • g'.rowsImage c).comap
        ((f'.toBaseAlgHom.toLinearMap.compLeft (Fin n)).comp (T'.rows c).subtype))) :
    ∃ (Q : AffineTorsor k H (discRing x))
      (g : AffineTorsor.Hom (IsScalarTower.toAlgHom k (discRing x) (puncturedRing x)) Q P)
      (G₁ : AffineTorsor.Hom (discHom hy) Q Q'),
      ∀ a, g'.toAlgHom (G₁.toAlgHom a) = G.toAlgHom (g.toAlgHom a) := by
  obtain ⟨L, hL, rfl⟩ := exists_lattice_descend hy hc hinj G₀ z hz (smul_top_le_comap h2) N hN
  obtain ⟨Q, g, hg1, hg2, hQN⟩ := exists_isModificationCoords_descend hy hc htop hμ hinj f f' G₀ G
    hfG z hz hL ⟨Q', g', h1, h2, hN⟩
  let _ : Algebra R (discRing y) := ((algebraMap A (discRing y)).comp (algebraMap R A)).toAlgebra
  let _ : Algebra (discRing x) (discRing y) := (discHom hy).toRingHom.toAlgebra
  let _ : Module R (T'.rows c) := Module.compHom _ (algebraMap R A)
  have : IsScalarTower R A (T'.rows c) := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  obtain ⟨φ, φE, -, hφE, hQC⟩ := exists_isQuotientChange_discHom hy hc G₀ (2 * m)
  have hz' : φE ∘ z = fun i => G₀.mapRows (z i) := funext fun i => hφE (z i)
  -- its image is the given one
  let Q₁ := Q.baseChange (discHom hy)
  let G₁ := Q.baseChangeHom (discHom hy)
  obtain ⟨g₁, hg₁, -⟩ := G₁.existsUnique_extend
    (χ := IsScalarTower.toAlgHom k (discRing y) (puncturedRing y))
    (χ' := (puncturedHom hy).comp (IsScalarTower.toAlgHom k (discRing x) (puncturedRing x)))
    (fun s => puncturedHom_algebraMap hy s)
    (G.comp g (χ := (puncturedHom hy).comp
      (IsScalarTower.toAlgHom k (discRing x) (puncturedRing x))) fun _ => rfl)
  obtain ⟨k1, k2, hk⟩ := latticeCoords_modification_change (z := z) hc
    (isBandIdeal_discKer y).injective G₀ G g g₁ G₁ (map_discKer_discHom hy) (fun _ => rfl)
    (fun s => puncturedHom_algebraMap hy s) hfG
    (fun a => DFunLike.congr_fun hg₁ a) hφE hQC hz hg1 hg2
  rw [← hQN, hN, hz'] at hk
  set F := (f'.toBaseAlgHom.toLinearMap.compLeft (Fin n)).comp (T'.rows c).subtype
  have hzy := fun v => exists_sub_mapRows_mem hy hc G₀ hz v
  have hLL : ((discKer y 0 ^ m) • g₁.rowsImage c).comap F =
      ((discKer y 0 ^ m) • g'.rowsImage c).comap F :=
    le_antisymm (le_of_latticeCoords_le hzy (smul_top_le_comap k2) (smul_top_le_comap h2) hk.le)
      (le_of_latticeCoords_le hzy (smul_top_le_comap h2) (smul_top_le_comap k2) hk.ge)
  have hle : g₁.rowsImage c ≤ g'.rowsImage c :=
    (isBandIdeal_discKer y).le_of_smul_le_smul (m := m) fun w hw => by
      obtain ⟨v, hv, rfl⟩ := k1 hw
      have : (⟨v, hv⟩ : T'.rows c) ∈ ((discKer y 0 ^ m) • g'.rowsImage c).comap F := hLL ▸ hw
      exact this
  obtain ⟨M, hM⟩ :=
    g₁.exists_hom_of_rowsImage_le (isBandIdeal_discKer y).injective hc htop g' hle
  refine ⟨Q, g, M.comp G₁ (χ := discHom hy) (fun _ => rfl), fun a => ?_⟩
  exact (DFunLike.congr_fun hM (G₁.toAlgHom a)).trans (DFunLike.congr_fun hg₁ a)

end Descend

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {I : Type u} [Fintype I] {R : Type u} [CommRing R] [Algebra k R]
  {A : Type u} [CommRing A] [Algebra k A] [Algebra R A] [IsScalarTower k R A]
  {H : Type u} [CommRing H] [HopfAlgebra k H]
  {x : I → ((Spec (.of R)).asOver (Spec (.of k)) ⟶ X)}
  {y : I → ((Spec (.of A)).asOver (Spec (.of k)) ⟶ X)}
  {n : ℕ} {c : Fin n → Fin n → H}

attribute [local instance] rowsParamModule isScalarTower_rowsParamModule

/-- **A modification of a descended torsor descends** to every algebra over the parameters inside
`A` that contains finitely many given elements. -/
theorem exists_finset_modification_descend (hc : FDComod.IsComatrix (k := k) c)
    (htop : Algebra.adjoin k (Set.range fun p : Fin n × Fin n => c p.1 p.2) = ⊤)
    {μ : H →ₗ[k] k} (hμ : IsNormalizedIntegral μ)
    (hy : ∀ j, y j = algHomEquivSpec (IsScalarTower.toAlgHom k R A) ≫ x j)
    {T : AffineTorsor k H (discRing x)} {T' : AffineTorsor k H (discRing y)}
    (G₀ : AffineTorsor.Hom (discHom hy) T T') {P' : AffineTorsor k H (puncturedRing y)}
    (f' : AffineTorsor.Hom (IsScalarTower.toAlgHom k (discRing y) (puncturedRing y)) T' P')
    {Q' : AffineTorsor k H (discRing y)}
    (g' : AffineTorsor.Hom (IsScalarTower.toAlgHom k (discRing y) (puncturedRing y)) Q' P') :
    ∃ s : Finset A, ∀ (R' : Type u) [CommRing R'] [Algebra k R'] [Algebra R R'] [Algebra R' A]
      [IsScalarTower k R R'] [IsScalarTower k R' A] [IsScalarTower R R' A],
      Function.Injective (algebraMap R' A) → ↑s ⊆ Set.range (algebraMap R' A) →
      ∀ (x' : I → ((Spec (.of R')).asOver (Spec (.of k)) ⟶ X))
        (hx' : ∀ j, x' j = algHomEquivSpec (IsScalarTower.toAlgHom k R R') ≫ x j)
        (hy' : ∀ j, y j = algHomEquivSpec (IsScalarTower.toAlgHom k R' A) ≫ x' j)
        (T₁ : AffineTorsor k H (discRing x')) (P₁ : AffineTorsor k H (puncturedRing x'))
        (f₁ : AffineTorsor.Hom
          (IsScalarTower.toAlgHom k (discRing x') (puncturedRing x')) T₁ P₁)
        (F : AffineTorsor.Hom (discHom hx') T T₁) (G₁ : AffineTorsor.Hom (discHom hy') T₁ T')
        (G : AffineTorsor.Hom (puncturedHom hy') P₁ P'),
        (∀ a, G₁.toAlgHom (F.toAlgHom a) = G₀.toAlgHom a) →
        (∀ a, f'.toAlgHom (G₁.toAlgHom a) = G.toAlgHom (f₁.toAlgHom a)) →
        ∃ (Q : AffineTorsor k H (discRing x'))
          (g : AffineTorsor.Hom (IsScalarTower.toAlgHom k (discRing x') (puncturedRing x')) Q P₁)
          (M : AffineTorsor.Hom (discHom hy') Q Q'),
          ∀ a, g'.toAlgHom (M.toAlgHom a) = G.toAlgHom (g.toAlgHom a) := by
  classical
  let _ : Algebra (discRing y) P'.A :=
    ((algebraMap (puncturedRing y) P'.A).comp (algebraMap (discRing y) (puncturedRing y))).toAlgebra
  have : IsScalarTower (discRing y) (puncturedRing y) P'.A :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hI := isBandIdeal_discKer y
  obtain ⟨m₁, hm₁⟩ := hI.exists_pow_smul_rowsImage_le hc f' g'
  obtain ⟨m₂, hm₂⟩ := hI.exists_pow_smul_rowsImage_le hc g' f'
  have h1 : (discKer y 0 ^ max m₁ m₂) • g'.rowsImage c ≤ f'.rowsImage c :=
    (Submodule.smul_mono (Ideal.pow_le_pow_right (le_max_left _ _)) le_rfl).trans hm₁
  have h2 : (discKer y 0 ^ max m₁ m₂) • f'.rowsImage c ≤ g'.rowsImage c :=
    (Submodule.smul_mono (Ideal.pow_le_pow_right (le_max_right _ _)) le_rfl).trans hm₂
  have := T.isTorsor.projective_equivariantRows hc
  have := T.isTorsor.finite_equivariantRows hc
  have : Module.Projective (discRing x) (T.rows c) := ‹_›
  have : Module.Finite (discRing x) (T.rows c) := ‹_›
  obtain ⟨ι, _, z, hz⟩ :=
    (isBandIdeal_discKer x).exists_spanning (E := T.rows c) (2 * max m₁ m₂)
  let N := latticeCoords A (fun i => G₀.mapRows (z i))
    (((discKer y 0 ^ max m₁ m₂) • g'.rowsImage c).comap
      ((f'.toBaseAlgHom.toLinearMap.compLeft (Fin n)).comp (T'.rows c).subtype))
  have : Module.Projective A ((ι → A) ⧸ N) := IsModificationCoords.projective_quotient (f := f')
    hI hc (fun v => exists_sub_mapRows_mem hy hc G₀ hz v) ⟨Q', g', h1, h2, rfl⟩
  obtain ⟨s, hs⟩ := exists_finset_submodule_descend N
  refine ⟨s, fun R' _ _ _ _ _ _ _ hinj hR' x' hx' hy' T₁ P₁ f₁ F G₁ G hF hG => ?_⟩
  obtain ⟨N', _, hN'⟩ := hs R' hinj hR'
  let _ : Algebra (discRing x') P₁.A := ((algebraMap (puncturedRing x') P₁.A).comp
    (algebraMap (discRing x') (puncturedRing x'))).toAlgebra
  have : IsScalarTower (discRing x') (puncturedRing x') P₁.A :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  refine exists_modification_descend_of_coords hy' hc htop hμ hinj f₁ f' G₁ G hG
    (fun i => F.mapRows (z i)) (exists_sub_mapRows_mem hx' hc F hz) g' h1 h2 N' ?_
  refine hN'.trans (congrArg (fun w => latticeCoords A w _) ?_)
  exact funext fun i => Subtype.ext (funext fun j => (hF _).symm)

end LanglandsTheory.PointsDescend
