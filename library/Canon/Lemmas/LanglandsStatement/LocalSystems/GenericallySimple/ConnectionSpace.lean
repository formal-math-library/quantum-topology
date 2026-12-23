import Canon.Lemmas.ClassicalLanglands.BunG.Smooth.HomMaps
import Canon.Lemmas.LanglandsStatement.LocalSystems.GenericallySimple.CentralResidue
import Canon.Lemmas.RingTheory.Derivation.Codimension

/-!
# The space of connections on a family of torsors

The connections on the members of a family of torsors on a curve are the solutions of a system of
linear equations over the parameters. A component of the space of solutions carries a family of
bundles with connection.

## Main results

* `ClassicalLanglands.BunG.TwoChartTorsor.AdjustedConnections.exists_solution`: the equations.
* `ClassicalLanglands.BunG.TwoChartTorsor.exists_domain_of_connection`: a connection on a member is
  a member of a family over a domain, and at most as many derivations of the parameters fail to
  extend to the domain as there are obstructions to a connection, up to the centre.
-/

noncomputable section

open TensorProduct Module
open HopfAlgebra (AffineTorsor PointDerivation adjointCoact adjointComodule antipode)
open ClassicalLanglands.Picard (TwoChartCurve)

universe u

/-- Every element of an extension of scalars is a combination of generators. -/
theorem LinearEquiv.exists_eq_sum_tmul {R S N N' : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [AddCommMonoid N] [Module R N] [AddCommMonoid N'] [Module S N'] (e : S ⊗[R] N ≃ₗ[S] N') {m : ℕ}
    {f : (Fin m → R) →ₗ[R] N} (hf : Function.Surjective f) (z : N') :
    ∃ t : Fin m → S, z = ∑ j, e (t j ⊗ₜ f (Pi.single j 1)) := by
  obtain ⟨y, rfl⟩ := e.surjective z
  simp only [← map_sum, e.injective.eq_iff]
  induction y with
  | zero => exact ⟨0, by simp⟩
  | add x y hx hy =>
    obtain ⟨t, rfl⟩ := hx
    obtain ⟨t', rfl⟩ := hy
    exact ⟨t + t', by simp [TensorProduct.add_tmul, Finset.sum_add_distrib]⟩
  | tmul s x =>
    obtain ⟨w, rfl⟩ := hf x
    refine ⟨fun j ↦ w j • s, ?_⟩
    conv_lhs => rw [pi_eq_sum_univ' w, map_sum, TensorProduct.tmul_sum]
    simp [TensorProduct.smul_tmul]

/-- Rows change a derivation and its restriction. -/
theorem HopfAlgebra.AffineTorsor.Hom.IsRestriction.add_rowDerivation {k H B B' : Type u} [Field k]
    [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H] [CommRing B] [Algebra k B] [CommRing B']
    [Algebra k B'] {ψ : B →ₐ[k] B'} {T : AffineTorsor k H B} {T' : AffineTorsor k H B'}
    {f : AffineTorsor.Hom ψ T T'} {n : ℕ} {d : Fin n → Fin n → H}
    {b : Basis (Fin n) k (PointDerivation k H)} {δ : Derivation k T.A T.A}
    {δ' : Derivation k T'.A T'.A} (r : f.IsRestriction 1 δ δ')
    (hb : ∀ j, adjointCoact k H (b j) = ∑ i, b i ⊗ₜ d i j)
    (v : T.rows (fun i l ↦ antipode k (d l i))) :
    f.IsRestriction 1 (δ + T.rowDerivation hb v) (δ' + T'.rowDerivation hb (f.mapRows v)) :=
  fun x ↦ by
    rw [Derivation.add_apply, Derivation.add_apply, map_add, mul_add, r x, map_one, one_mul,
      one_mul, ← AffineTorsor.Hom.apply_rowDerivation]

namespace ClassicalLanglands.BunG.TwoChartTorsor

attribute [local instance] AffineTorsor.rowsModule

section Rows

variable {k H R R' : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing R] [Algebra k R]
  [CommRing R'] [Algebra k R'] {C : TwoChartCurve k} {T : TwoChartTorsor H C R}
  {T' : TwoChartTorsor H C R'} {n : ℕ} {c : Fin n → Fin n → H} {m : ℕ}

/-- Combinations of sections along a composite of maps of families. -/
theorem Hom.mapPair_sum_baseSMul {R'' : Type u} [CommRing R''] [Algebra k R'']
    {T'' : TwoChartTorsor H C R''} {f : R →ₐ[k] R'} {x : R' →ₐ[k] R''} {χ : R →ₐ[k] R''}
    {h : Hom f T T'} {e : Hom χ T T''} (h' : Hom x T' T'') (he : (h'.comp h).maps = e.maps)
    (u : Fin m → R') (y : Fin m → T.P₀.rows c × T.P₁.rows c) :
    h'.mapPair (∑ j, T'.baseSMul c (u j) (h.mapPair (y j))) =
      ∑ j, T''.baseSMul c (x (u j)) (e.mapPair (y j)) := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [h'.mapPair_baseSMul, ← Hom.mapPair_comp, Hom.mapPair_congr he]

variable [Algebra R R'] [IsScalarTower k R R'] {g : C.Aˣ} {a : ℕ} {ψ : (Fin a → R) →ₗ[R] T.P.rows c}

/-- Combinations of the images of elements of the kernel are in the kernel. -/
theorem Hom.coprod_sum_baseSMul (h : Hom (IsScalarTower.toAlgHom k R R') T T')
    (e : Fin m → LinearMap.ker ((T.scaledCech c g).coprod ψ)) (t : Fin m → R') :
    T'.scaledCech c g (∑ j, T'.baseSMul c (t j) (h.mapPair (e j).1.1)) +
      h.mapFree ψ (fun i ↦ ∑ j, t j * algebraMap R R' ((e j).1.2 i)) = 0 := by
  have h1 : ∀ j, h.mapFree ψ (fun i ↦ t j * algebraMap R R' ((e j).1.2 i)) =
      t j • h.homOverlap.mapRows (ψ (e j).1.2) := fun j ↦ by
    rw [← h.mapFree_comp, ← map_smul]
    rfl
  have h2 : ∀ j, T'.scaledCech c g (T'.baseSMul c (t j) (h.mapPair (e j).1.1)) =
      t j • h.homOverlap.mapRows (T.scaledCech c g (e j).1.1) := fun j ↦ by
    rw [← h.scaledCech_mapPair]
    exact map_smul (T'.scaledCech c g) (t j) (h.mapPair (e j).1.1)
  have h3 : (fun i ↦ ∑ j, t j * algebraMap R R' ((e j).1.2 i)) =
      ∑ j, fun i ↦ t j * algebraMap R R' ((e j).1.2 i) := funext fun i ↦ by simp
  rw [h3, map_sum, map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [h1, h2, ← smul_add, ← map_add]
  have h4 : T.scaledCech c g (e j).1.1 + ψ (e j).1.2 = 0 := (e j).2
  rw [h4, map_zero, smul_zero]

/-- Elements of the kernel after a change of parameters are combinations of the images of
generators. -/
theorem Hom.exists_eq_sum_baseSMul (h : Hom (IsScalarTower.toAlgHom k R R') T T')
    (hc : FDComod.IsComatrix (k := k) c) (hψ : Function.Surjective ((T.scaledCech c g).coprod ψ))
    {f : (Fin m → R) →ₗ[R] LinearMap.ker ((T.scaledCech c g).coprod ψ)}
    (hf : Function.Surjective f) {x : T'.P₀.rows c × T'.P₁.rows c} {w : Fin a → R'}
    (hx : T'.scaledCech c g x + h.mapFree ψ w = 0) : ∃ t : Fin m → R',
      x = ∑ j, T'.baseSMul c (t j) (h.mapPair (f (Pi.single j 1)).1.1) ∧
        w = fun i ↦ ∑ j, t j * algebraMap R R' ((f (Pi.single j 1)).1.2 i) := by
  obtain ⟨e, he⟩ := h.exists_scaledKerEquiv (g := g) hc hψ
  obtain ⟨t, ht⟩ := e.exists_eq_sum_tmul hf ⟨(x, w), hx⟩
  have h1 := (congrArg Subtype.val ht).trans ((AddSubmonoidClass.coe_finsetSum _ _).trans
    (Finset.sum_congr rfl fun j _ ↦ he (t j) _))
  exact ⟨t, (congrArg Prod.fst h1).trans Prod.fst_sum, funext fun i ↦
    (congrFun ((congrArg Prod.snd h1).trans Prod.snd_sum) i).trans (Finset.sum_apply _ _ _)⟩

/-- **The cokernel of the scaled Čech map** is that of the matrix of the equations. -/
theorem Hom.finrank_quotient_mulVecLin (h : Hom (IsScalarTower.toAlgHom k R R') T T')
    (hc : FDComod.IsComatrix (k := k) c) (hψ : Function.Surjective ((T.scaledCech c g).coprod ψ))
    {f : (Fin m → R) →ₗ[R] LinearMap.ker ((T.scaledCech c g).coprod ψ)}
    (hf : Function.Surjective f) :
    finrank R' ((Fin a → R') ⧸ LinearMap.range ((Matrix.of fun i j ↦ (f (Pi.single j 1)).1.2 i).map
        (algebraMap R R')).mulVecLin) =
      finrank R' (T'.P.rows c ⧸ LinearMap.range (T'.scaledCech c g)) := by
  let p := (LinearMap.range (T'.scaledCech c g)).mkQ ∘ₗ h.mapFree ψ
  have hp : Function.Surjective p := fun y ↦ by
    obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ y
    obtain ⟨⟨x, w⟩, rfl⟩ := h.surjective_scaledCech_coprod hc hψ y
    exact ⟨w, by simp [p]⟩
  have hM (t : Fin m → R') : ((Matrix.of fun i j ↦ (f (Pi.single j 1)).1.2 i).map
      (algebraMap R R')).mulVecLin t =
        fun i ↦ ∑ j, t j * algebraMap R R' ((f (Pi.single j 1)).1.2 i) :=
    funext fun i ↦ by simp [Matrix.mulVec, dotProduct, mul_comm]
  refine Eq.trans (Submodule.quotEquivOfEq _ _ (le_antisymm ?_ fun w hw ↦ ?_)).finrank_eq
    (p.quotKerEquivOfSurjective hp).finrank_eq
  · rintro _ ⟨t, rfl⟩
    refine (Submodule.Quotient.mk_eq_zero _).2 ⟨-∑ j, T'.baseSMul c (t j)
      (h.mapPair (f (Pi.single j 1)).1.1), ?_⟩
    rw [map_neg, neg_eq_iff_add_eq_zero, hM]
    exact h.coprod_sum_baseSMul (fun j ↦ f (Pi.single j 1)) t
  · obtain ⟨x, hx⟩ := (Submodule.Quotient.mk_eq_zero _).1 (LinearMap.mem_ker.1 hw)
    obtain ⟨t, -, ht⟩ := h.exists_eq_sum_baseSMul hc hψ hf (x := -x) (w := w) (by
      rw [map_neg, hx, neg_add_cancel])
    exact ⟨t, (hM t).trans ht.symm⟩

end Rows

variable {k H R F : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [CommRing R] [Algebra k R] [Field F] [Algebra k F] {C : TwoChartCurve k}
  {T : TwoChartTorsor H C R} {Q : TwoChartTorsor H C F} {n : ℕ} {d : Fin n → Fin n → H}
  {b : Basis (Fin n) k (PointDerivation k H)} {E : C.CoordinateFields}

section Solutions

variable {a : ℕ} {hb : ∀ j, adjointCoact k H (b j) = ∑ i, b i ⊗ₜ d i j}
  {ψ : (Fin a → R) →ₗ[R] T.P.rows fun i l ↦ antipode k (d l i)} [Algebra R F] [IsScalarTower k R F]

/-- A solution of the Čech equation gives a connection. A map of families carries it to the
connection of the image. -/
theorem AdjustedConnections.exists_carries {h : Hom (IsScalarTower.toAlgHom k R F) T Q}
    {A₀ : AdjustedConnections E T hb ψ} {A' : AdjustedConnections E Q hb (h.mapFree ψ)}
    (r₀ : h.hom₀.IsRestriction 1 A₀.conn₀ A'.conn₀) (r₁ : h.hom₁.IsRestriction 1 A₀.conn₁ A'.conn₁)
    {B : Type u} [CommRing B] [Algebra k B] [Algebra R B] [IsScalarTower k R B]
    {TB : TwoChartTorsor H C B} (hB : Hom (IsScalarTower.toAlgHom k R B) T TB)
    {w : TB.P₀.rows (fun i l ↦ antipode k (d l i)) × TB.P₁.rows fun i l ↦ antipode k (d l i)}
    {y : Fin a → B} (hw : TB.scaledCech _ E.g w + hB.mapFree ψ y = 0)
    (hy : (fun i ↦ algebraMap R B (A₀.shift i)) = y) {x : B →ₐ[k] F} {hx : Hom x TB Q}
    (he : (hx.comp hB).maps = h.maps) {A : Q.Connection E}
    (hA₀ : A.conn₀ = A'.conn₀ + Q.P₀.rowDerivation hb (hx.mapPair w).1)
    (hA₁ : A.conn₁ = A'.conn₁ + Q.P₁.rowDerivation hb (hx.mapPair w).2) :
    ∃ AB : TB.Connection E, hx.Carries AB A := by
  obtain ⟨A'', hs, s₀, s₁, -⟩ := A₀.exists_baseChange hB
  obtain ⟨δ, hδ, hδ₀, hδ₁⟩ := A''.exists_isRestriction (v₀ := w.1) (v₁ := w.2) (hs.trans hy ▸ hw)
  refine ⟨⟨_, _, δ, A''.isConnection₀.add_row hb w.1, A''.isConnection₁.add_row hb w.2, hδ, hδ₀,
    hδ₁⟩, ?_, ?_⟩
  · rw [hA₀]
    have r := isRestriction_of_square h.hom₀ hx.hom₀ hB.hom₀ (Hom.id Q).hom₀
      (fun x ↦ (DFunLike.congr_fun (congrArg Prod.fst he) x).symm) (map_one _)
      (baseDerivation_map _ _) r₀ A''.isConnection₀.apply_algebraMap
      A'.isConnection₀.apply_algebraMap s₀ fun a ↦ by simp [Hom.hom₀, Hom.id]
    exact r.add_rowDerivation hb w.1
  · rw [hA₁]
    have r := isRestriction_of_square h.hom₁ hx.hom₁ hB.hom₁ (Hom.id Q).hom₁
      (fun x ↦ (DFunLike.congr_fun (congrArg (·.2.1) he) x).symm) (map_one _)
      (baseDerivation_map _ _) r₁ A''.isConnection₁.apply_algebraMap
      A'.isConnection₁.apply_algebraMap s₁ fun a ↦ by simp [Hom.hom₁, Hom.id]
    exact r.add_rowDerivation hb w.2

/-- **Connections are the solutions of a linear system.** A connection on a member of a family is a
solution `t`, and a solution over a family of parameters that specialises to `t` gives a connection
that specialises to the given one. -/
theorem AdjustedConnections.exists_solution {m : ℕ} (A₀ : AdjustedConnections E T hb ψ)
    (hψ : Function.Surjective ((T.scaledCech (fun i l ↦ antipode k (d l i)) E.g).coprod ψ))
    {f : (Fin m → R) →ₗ[R]
      LinearMap.ker ((T.scaledCech (fun i l ↦ antipode k (d l i)) E.g).coprod ψ)}
    (hf : Function.Surjective f) (h : Hom (IsScalarTower.toAlgHom k R F) T Q)
    (A : Q.Connection E) : ∃ t : Fin m → F,
      (∀ i, algebraMap R F (A₀.shift i) =
        ∑ j, t j * algebraMap R F ((f (Pi.single j 1)).1.2 i)) ∧
      ∀ {B : Type u} [CommRing B] [Algebra k B] [Algebra R B] [IsScalarTower k R B]
        {TB : TwoChartTorsor H C B} (hB : Hom (IsScalarTower.toAlgHom k R B) T TB) {u : Fin m → B}
        (_ : ∀ i, algebraMap R B (A₀.shift i) =
          ∑ j, u j * algebraMap R B ((f (Pi.single j 1)).1.2 i)) {x : B →ₐ[k] F}
        (_ : ∀ j, x (u j) = t j) {hx : Hom x TB Q} (_ : (hx.comp hB).maps = h.maps),
        ∃ AB : TB.Connection E, hx.Carries AB A := by
  obtain ⟨A', hs, r₀, r₁, -⟩ := A₀.exists_baseChange h
  obtain ⟨v, ⟨⟨hv₀, hv₁⟩, hv⟩, -⟩ := A'.existsUnique_eq_add A.isConnection₀ A.isConnection₁
    A.isConnection A.isRestriction₀ A.isRestriction₁
  obtain ⟨t, hvt, ht⟩ := h.exists_eq_sum_baseSMul
    (FDComod.isComatrix_of_coact (M := adjointComodule k H) hb).transpose_antipode hψ hf hv
  refine ⟨t, fun i ↦ congrFun (hs.symm.trans ht) i, ?_⟩
  intro B _ _ _ _ TB hB u hu x hxu hx he
  have hvw := Hom.mapPair_sum_baseSMul hx he u fun j ↦ (f (Pi.single j 1)).1.1
  simp only [hxu, ← hvt] at hvw
  exact AdjustedConnections.exists_carries r₀ r₁ hB
    (hB.coprod_sum_baseSMul (fun j ↦ f (Pi.single j 1)) u) (funext hu) he (hvw ▸ hv₀) (hvw ▸ hv₁)

end Solutions

/-- **A connection on a member of a family lives on a component of the space of connections.** Let
`A` be a connection on a member of a family over a smooth domain `R` of parameters. There are a
domain `B` over `R`, a connection on the family over `B` and a member of it that is `A`. At a member
`L` over the generic point of `B` the derivations of `R` that come from `L` have at most the
codimension of the scaled Čech map minus the dimension of the centre. -/
theorem exists_domain_of_connection [IsAlgClosed k] [CharZero k] [ConnectedSpace (PrimeSpectrum H)]
    [IsDomain R] [Algebra.Smooth k R] (hH : HopfAlgebra.IsReductive k H)
    (hb : ∀ j, adjointCoact k H (b j) = ∑ i, b i ⊗ₜ d i j) {ρ : C.A →ₗ[k] k} (hρ : E.IsResidue ρ)
    {φ : R →ₐ[k] F} (h : Hom φ T Q) (A : Q.Connection E) :
    ∃ (B : Type u) (_ : CommRing B) (_ : IsDomain B) (_ : Algebra k B) (_ : Algebra.FiniteType k B)
      (_ : Algebra R B) (_ : IsScalarTower k R B) (TB : TwoChartTorsor H C B)
      (_ : Hom (IsScalarTower.toAlgHom k R B) T TB) (AB : TB.Connection E) (x : B →ₐ[k] F)
      (hx : Hom x TB Q), hx.Carries AB A ∧
      ∀ (L : Type u) [Field L] [Algebra k L] [Algebra B L] [IsScalarTower k B L] [Algebra R L]
        [IsScalarTower R B L] [IsScalarTower k R L] [FaithfulSMul B L] (TL : TwoChartTorsor H C L)
        (_ : Hom (IsScalarTower.toAlgHom k B L) TB TL),
        finrank L (Derivation k R L ⧸ Derivation.restricted k R L) +
            finrank k (LieAlgebra.center k (PointDerivation k H)) ≤
          finrank L (TL.P.rows (fun i l ↦ antipode k (d l i)) ⧸
            LinearMap.range (TL.scaledCech (fun i l ↦ antipode k (d l i)) E.g)) := by
  have hc : FDComod.IsComatrix (k := k) fun i l ↦ antipode k (d l i) :=
    (FDComod.isComatrix_of_coact (M := adjointComodule k H) hb).transpose_antipode
  have : Algebra.Smooth k H := hH.1
  obtain ⟨μ, hμ⟩ := hH.exists_isNormalizedIntegral
  obtain ⟨a, ψ, hψ, hfin, -⟩ := T.exists_scaledCech_model E.g hc
  obtain ⟨A₀⟩ := nonempty_adjustedConnections (hb := hb) E hμ hψ
  obtain ⟨π, hπ, hπK, hπs⟩ := A₀.exists_residues hH hρ hψ h A
  obtain ⟨m, f, hf⟩ := Module.Finite.exists_fin' R (LinearMap.ker
    ((T.scaledCech (fun i l ↦ antipode k (d l i)) E.g).coprod ψ))
  let _ : Algebra R F := φ.toAlgebra
  have : IsScalarTower k R F := .of_algebraMap_eq' φ.comp_algebraMap.symm
  obtain ⟨t, ht, hA⟩ := A₀.exists_solution hψ hf (h : Hom (IsScalarTower.toAlgHom k R F) T Q) A
  -- The component of the space of solutions.
  let M : Matrix (Fin a) (Fin m) R := .of fun i j ↦ (f (Pi.single j 1)).1.2 i
  let p : Fin a → MvPolynomial (Fin m) R := fun i ↦
    ∑ j, MvPolynomial.C (M i j) * MvPolynomial.X j - MvPolynomial.C (A₀.shift i)
  let α : MvPolynomial (Fin m) R →ₐ[R] F := MvPolynomial.aeval t
  have hpα : Ideal.span (Set.range p) ≤ RingHom.ker α := Ideal.span_le.2 (by
    rintro _ ⟨i, rfl⟩
    simp [p, α, ht, M, mul_comm])
  have : (RingHom.ker α).IsPrime := RingHom.ker_isPrime α
  obtain ⟨q, hq, hqα⟩ := Ideal.exists_minimalPrimes_le hpα
  have : q.IsPrime := hq.1.1
  let B := MvPolynomial (Fin m) R ⧸ q
  have : Algebra.FiniteType k B := .trans (S := R) inferInstance inferInstance
  let x : B →ₐ[k] F := (Ideal.Quotient.liftₐ q α hqα).restrictScalars k
  let u : Fin m → B := fun j ↦ Ideal.Quotient.mk q (MvPolynomial.X j)
  obtain ⟨TB, ⟨hB⟩⟩ := T.exists_hom (IsScalarTower.toAlgHom k R B)
  obtain ⟨hx, ⟨hx₀, hx₁, hx₂⟩, -⟩ := hB.existsUnique_factor (χ := x) (χ' := φ)
    (fun r ↦ (MvPolynomial.aeval_C t r).symm) h
  obtain ⟨AB, hAB⟩ := hA hB (u := u) (fun i ↦ by
    have h1 : Ideal.Quotient.mk q (p i) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.2 (hq.1.2 (Ideal.subset_span ⟨i, rfl⟩))
    rw [map_sub, sub_eq_zero, map_sum] at h1
    refine h1.symm.trans (Finset.sum_congr rfl fun j _ ↦ ?_)
    rw [map_mul, mul_comm]
    rfl) (x := x) (fun j ↦ MvPolynomial.aeval_X t j) (Prod.ext hx₀ (Prod.ext hx₁ hx₂))
  refine ⟨B, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, TB, hB, AB, x, hx, hAB, ?_⟩
  intro L _ _ _ _ _ _ _ _ TL hL
  have hRL : (IsScalarTower.toAlgHom k B L).comp (IsScalarTower.toAlgHom k R B) =
      IsScalarTower.toAlgHom k R L :=
    AlgHom.ext fun r ↦ (IsScalarTower.algebraMap_apply R B L r).symm
  have hα : (MvPolynomial.aeval fun j ↦ algebraMap B L (u j) : MvPolynomial (Fin m) R →ₐ[R] L) =
      (IsScalarTower.toAlgHom R B L).comp (Ideal.Quotient.mkₐ R q) :=
    MvPolynomial.algHom_ext fun j ↦ MvPolynomial.aeval_X _ j
  have hker : RingHom.ker (MvPolynomial.aeval fun j ↦ algebraMap B L (u j) :
      MvPolynomial (Fin m) R →ₐ[R] L) = q := by
    ext y
    rw [RingHom.mem_ker, hα, AlgHom.comp_apply, ← map_zero (IsScalarTower.toAlgHom R B L)]
    exact (FaithfulSMul.algebraMap_injective B L).eq_iff.trans Ideal.Quotient.eq_zero_iff_mem
  exact (Derivation.finrank_quotient_restricted_add_le M A₀.shift hπ
    (fun j ↦ hπK _ (f (Pi.single j 1)).2) hπs _ (hker ▸ hq)).trans_eq
      (((hL.comp hB).copy hRL.symm).finrank_quotient_mulVecLin hc hψ hf)

end ClassicalLanglands.BunG.TwoChartTorsor
