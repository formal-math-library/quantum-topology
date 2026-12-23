import Canon.Lemmas.ClassicalLanglands.BunG.Atlas.Agrees
import Canon.Lemmas.LanglandsSpectral.ICN.Dictionary.PoleDerivations
import Canon.Lemmas.LanglandsStatement.LocalSystems.Atlas.CechModel.Rows
import Canon.Lemmas.RingTheory.SymmetricAlgebraSmooth

/-!
# The space of connections with poles on a family

On charts with poles where the scaled Čech map of the adjoint bundle of a family is surjective,
connections with poles exist and form a torsor under its kernel, a finite projective module whose
formation commutes with every change of parameters.  So the symmetric algebra of the dual of the
kernel carries a universal connection with poles, smooth over the family.

See more: Arinkin–Gaitsgory, *Singular support of coherent sheaves and geometric Langlands
conjecture*, Section 10.

## Main results

* `ClassicalLanglands.BunG.TwoChartTorsor.exists_universal_kernel`: the algebra of the kernel.
* `LanglandsSpectral.PoleChart.exists_universal_poleConnection`: the universal connection.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry TensorProduct
open HopfAlgebra (AffineTorsor PointDerivation adjointCoact antipode)
open ClassicalLanglands.Picard (TwoChartCurve)
open ClassicalLanglands.BunG (TwoChartTorsor overlapUnit)
open ClassicalLanglands.DetCohomology (Lattice.finite_projective_ker)
open LanglandsStatement.ProjectiveLine (baseDerivation)

attribute [local instance] AffineTorsor.rowsModule

namespace ClassicalLanglands.BunG.TwoChartTorsor

variable {k H R : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing R] [Algebra k R]
  {C : TwoChartCurve k} {n : ℕ} {c : Fin n → Fin n → H} {T : TwoChartTorsor H C R} {g : C.Aˣ}

/-- The kernel of a surjective scaled Čech map is finite projective. -/
theorem finite_projective_scaledKer (hc : FDComod.IsComatrix (k := k) c)
    (hs : Function.Surjective (T.scaledCech c g)) :
    Function.Surjective ((T.scaledCech c g).coprod (0 : (Fin 0 → R) →ₗ[R] T.P.rows c)) ∧
      Module.Finite R (LinearMap.ker ((T.scaledCech c g).coprod
        (0 : (Fin 0 → R) →ₗ[R] T.P.rows c))) ∧
      Module.Projective R (LinearMap.ker ((T.scaledCech c g).coprod
        (0 : (Fin 0 → R) →ₗ[R] T.P.rows c))) := by
  have hψ : Function.Surjective ((T.scaledCech c g).coprod (0 : (Fin 0 → R) →ₗ[R] T.P.rows c)) :=
    fun y ↦ (hs y).elim fun x hx ↦ ⟨(x, 0), by simp [hx]⟩
  have := T.projective_overlap hc
  obtain ⟨_, _, _, _, h₀⟩ := T.chart₀ hc
  obtain ⟨_, _, _, _, h₁⟩ := T.chartTwist hc 0
  have he : T.scaledCech c g = ((T.shift c (overlapUnit C R g)).toLinearMap ∘ₗ
      T.ι₀.rowsRestrict c).coprod
      (-((T.shift c (C.coord R) ^ (0 : ℤ)).toLinearMap ∘ₗ T.ι₁.rowsRestrict c)) := by
    rw [zpow_zero]
    rfl
  refine ⟨hψ, ?_⟩
  rw [he] at hψ ⊢
  exact Lattice.finite_projective_ker (h₀.comp_commute ((Commute.all _ _).map _)) h₁ _ hψ

set_option maxHeartbeats 800000 in -- unifying the module structures on the rows is slow
/-- An algebra with a universal element of the tensor product with the kernel carries the
universal element of the kernel. -/
private theorem Hom.exists_universal_scaledKer {S : Type u} [CommRing S] [Algebra k S] [Algebra R S]
    [IsScalarTower k R S] {TS : TwoChartTorsor H C S}
    (h : Hom (IsScalarTower.toAlgHom k R S) T TS) (hc : FDComod.IsComatrix (k := k) c)
    (hs : Function.Surjective (T.scaledCech c g))
    (hu : ∃ u : S ⊗[R] LinearMap.ker ((T.scaledCech c g).coprod
        (0 : (Fin 0 → R) →ₗ[R] T.P.rows c)),
      ∀ (R' : Type u) [CommRing R'] [Algebra R R'] (t : R' ⊗[R] LinearMap.ker
        ((T.scaledCech c g).coprod (0 : (Fin 0 → R) →ₗ[R] T.P.rows c))),
        ∃! χ : S →ₐ[R] R', χ.toLinearMap.rTensor _ u = t) :
    ∃ w, TS.scaledCech c g w = 0 ∧
      ∀ (R' : Type u) [CommRing R'] [Algebra k R'] (T' : TwoChartTorsor H C R')
        (f : R →ₐ[k] R') (h' : Hom f T T') (v : T'.P₀.rows c × T'.P₁.rows c),
        T'.scaledCech c g v = 0 → ∃! χ : S →ₐ[k] R',
          χ.comp (IsScalarTower.toAlgHom k R S) = f ∧
            ∀ β : Hom χ TS T', (β.comp h).Agrees h' → β.mapPair w = v := by
  obtain ⟨hψ, -, -⟩ := finite_projective_scaledKer hc hs
  obtain ⟨u, hu⟩ := hu
  obtain ⟨eS, heS⟩ := h.exists_scaledKerEquiv hc hψ
  refine ⟨(eS u).1.1, ?_, fun R' _ _ T' f h' v hv ↦ ?_⟩
  · have := LinearMap.mem_ker.1 (eS u).2
    rw [LinearMap.coprod_apply] at this
    exact (add_eq_left.2 (by rw [Subsingleton.elim (eS u).1.2 0]; exact map_zero _)).symm.trans this
  let _ : Algebra R R' := f.toRingHom.toAlgebra
  have : IsScalarTower k R R' := .of_algebraMap_eq fun x ↦ (f.commutes x).symm
  let h'' : Hom (IsScalarTower.toAlgHom k R R') T T' := h'
  obtain ⟨e', he'⟩ := h''.exists_scaledKerEquiv hc hψ
  have hv' : (v, 0) ∈ LinearMap.ker ((T'.scaledCech c g).coprod
      (h''.mapFree (0 : (Fin 0 → R) →ₗ[R] T.P.rows c))) := by
    rw [LinearMap.mem_ker, LinearMap.coprod_apply, map_zero, add_zero, hv]
  obtain ⟨χ, hχ, huniq⟩ := hu R' (e'.symm ⟨(v, 0), hv'⟩)
  have heS₁ : ∀ (t : S) x, (eS (t ⊗ₜ x)).1.1 = TS.baseSMul c t (h.mapPair x.1.1) :=
    fun t x ↦ congrArg Prod.fst (heS t x)
  have he₁ : ∀ (t : R') x, (e' (t ⊗ₜ x)).1.1 = T'.baseSMul c t (h''.mapPair x.1.1) :=
    fun t x ↦ congrArg Prod.fst (he' t x)
  -- a map of families carries the universal element to its image
  have key : ∀ (χ : S →ₐ[R] R') (β : Hom (χ.restrictScalars k) TS T'), (β.comp h).Agrees h' →
      ∀ z, β.mapPair (eS z).1.1 = (e' (χ.toLinearMap.rTensor _ z)).1.1 := fun χ β hβ z ↦ by
    induction z using TensorProduct.induction_on with
    | zero => simp only [map_zero, ZeroMemClass.coe_zero, Prod.fst_zero]
    | add x y hx hy => simp only [map_add, Submodule.coe_add, Prod.fst_add, hx, hy]
    | tmul t x =>
      refine (congrArg β.mapPair (heS₁ t x)).trans (Eq.trans ?_ (he₁ (χ t) x).symm)
      refine (Hom.mapPair_baseSMul β t _).trans (congrArg (T'.baseSMul c (χ t)) ?_)
      exact (Hom.mapPair_comp h β _).symm.trans (Hom.Agrees.mapPair_eq hβ _)
  have hv₁ := congrArg (fun z ↦ z.1.1) (e'.apply_symm_apply ⟨(v, 0), hv'⟩)
  refine ExistsUnique.intro (χ.restrictScalars k) ⟨AlgHom.ext χ.commutes, fun β hβ ↦ ?_⟩
    fun χ' hχ' ↦ ?_
  · exact (key χ β hβ u).trans ((congrArg (fun z ↦ (e' z).1.1) hχ).trans hv₁)
  · let χR : S →ₐ[R] R' := { χ' with commutes' := DFunLike.congr_fun hχ'.1 }
    obtain ⟨β, hβ⟩ := h.exists_agrees_factor (χ := χR.restrictScalars k) hχ'.1 h'
    exact congrArg (AlgHom.restrictScalars k) (huniq χR (e'.injective (Subtype.ext (Prod.ext
      (((key χR β hβ u).symm.trans (hχ'.2 β hβ)).trans hv₁.symm) (Subsingleton.elim _ _)))))

/-- **The algebra of the kernel.**  When the scaled Čech map is surjective its kernel over all
parameters is represented by a smooth algebra. -/
theorem exists_universal_kernel (hc : FDComod.IsComatrix (k := k) c)
    (hs : Function.Surjective (T.scaledCech c g)) :
    ∃ (S : CommAlgCat.{u} k) (φ : R →ₐ[k] S), φ.toRingHom.Smooth ∧
      ∀ (TS : TwoChartTorsor H C S) (h : Hom φ T TS),
        ∃ w, TS.scaledCech c g w = 0 ∧
          ∀ (R' : Type u) [CommRing R'] [Algebra k R'] (T' : TwoChartTorsor H C R')
            (f : R →ₐ[k] R') (h' : Hom f T T') (v : T'.P₀.rows c × T'.P₁.rows c),
            T'.scaledCech c g v = 0 → ∃! χ : S →ₐ[k] R', χ.comp φ = f ∧
              ∀ β : Hom χ TS T', (β.comp h).Agrees h' → β.mapPair w = v := by
  obtain ⟨-, hfin, hproj⟩ := finite_projective_scaledKer hc hs
  let K := LinearMap.ker ((T.scaledCech c g).coprod (0 : (Fin 0 → R) →ₗ[R] T.P.rows c))
  obtain ⟨S, _, _, hsm, hu⟩ : ∃ (S : Type u) (_ : CommRing S) (_ : Algebra R S),
      Algebra.Smooth R S ∧ ∃ u : S ⊗[R] K, ∀ (R' : Type u) [CommRing R'] [Algebra R R']
        (t : R' ⊗[R] K), ∃! χ : S →ₐ[R] R', χ.toLinearMap.rTensor K u = t :=
    ⟨_, inferInstance, inferInstance, SymmetricAlgebra.smooth,
      SymmetricAlgebra.exists_universal_tensor R K⟩
  let _ : Algebra k S := ((algebraMap R S).comp (algebraMap k R)).toAlgebra
  have : IsScalarTower k R S := .of_algebraMap_eq fun _ ↦ rfl
  exact ⟨CommAlgCat.of k S, IsScalarTower.toAlgHom k R S, RingHom.smooth_algebraMap.2 hsm,
    fun _ h ↦ h.exists_universal_scaledKer hc hs hu⟩

end ClassicalLanglands.BunG.TwoChartTorsor

namespace HopfAlgebra.AffineTorsor

variable {k H B B' : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [CommRing B] [Algebra k B] [CommRing B'] [Algebra k B'] {n : ℕ} {d : Fin n → Fin n → H}
  {b : Module.Basis (Fin n) k (PointDerivation k H)}
  (hb : ∀ j, adjointCoact k H (b j) = ∑ i, b i ⊗ₜ d i j)
  {T : AffineTorsor k H B} {T' : AffineTorsor k H B'} {ψ : B →ₐ[k] B'}

/-- Rows added to corresponding connections correspond exactly when they are images. -/
theorem Hom.isRestriction_one_add_row_iff (f : Hom ψ T T') {D' : Derivation k B' B'}
    {δ : Derivation k T.A T.A} {δ' : Derivation k T'.A T'.A}
    (hδ' : T'.IsConnectionOver D' δ') (hf : f.IsRestriction 1 δ δ')
    (v : T.rows (fun i l ↦ antipode k (d l i))) (v' : T'.rows (fun i l ↦ antipode k (d l i))) :
    f.IsRestriction 1 (δ + T.rowDerivation hb v) (δ' + T'.rowDerivation hb v') ↔
      f.mapRows v = v' := by
  have key : f.IsRestriction 1 (δ + T.rowDerivation hb v)
      (δ' + T'.rowDerivation hb (f.mapRows v)) := fun x ↦ by
    rw [Derivation.add_apply, Derivation.add_apply, map_add, mul_add, hf x, map_one, one_mul,
      one_mul, ← Hom.apply_rowDerivation]
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ key⟩
  have e := f.derivation_ext (fun x ↦ (h x).trans (key x).symm) fun y ↦
    ((hδ'.add_row hb v').apply_algebraMap y).trans
      ((hδ'.add_row hb (f.mapRows v)).apply_algebraMap y).symm
  obtain ⟨_, -, hu⟩ := hδ'.existsUnique_row hb (hδ'.add_row hb v')
  exact (hu _ e).trans (hu _ rfl).symm

end HopfAlgebra.AffineTorsor

namespace LanglandsSpectral.PoleChart

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H] [Algebra.Smooth k H]
  {X : Over (Spec (CommRingCat.of k))} {P : PoleChart X} {a : ChartFamily H P.C} {n : ℕ}
  {d : Fin n → Fin n → H} {b : Module.Basis (Fin n) k (PointDerivation k H)}
  (hb : ∀ j, adjointCoact k H (b j) = ∑ i, b i ⊗ₜ d i j)

include hb in
/-- **Connections with poles exist** where the scaled Čech map is surjective. -/
theorem nonempty_connection
    (hs : Function.Surjective
      (a.family.scaledCech (fun i l ↦ antipode k (d l i)) P.F.g)) :
    Nonempty (P.Connection (𝟭 PoleVertex.{u}) a) := by
  obtain ⟨δ₀, h₀⟩ := exists_connection_of_smooth a.family.P₀ (baseDerivation a.base P.F.D₀)
  obtain ⟨δ₁, h₁⟩ := exists_connection_of_smooth a.family.P₁ (baseDerivation a.base P.F.D₁)
  obtain ⟨ρ₀, r₀, rd₀, rf₀⟩ := a.family.ι₀.exists_derivation δ₀ h₀.isEquivariant
    h₀.apply_algebraMap (baseDerivation a.base P.F.D) (P.F.baseDerivation_res₀ a.base)
  obtain ⟨ρ₁, r₁, rd₁, rf₁⟩ := a.family.ι₁.exists_derivation δ₁ h₁.isEquivariant
    h₁.apply_algebraMap (baseDerivation a.base P.F.D) (P.F.baseDerivation_res₁ a.base)
  obtain ⟨v, hv, -⟩ := (AffineTorsor.IsConnectionOver.mk r₁ rd₁).existsUnique_row hb
    (AffineTorsor.IsConnectionOver.mk r₀ rd₀)
  obtain ⟨⟨v₀, v₁⟩, hvv⟩ := hs v
  rw [TwoChartTorsor.scaledCech_apply, ClassicalLanglands.BunG.val_overlapUnit] at hvv
  have q₁ := TwoChartTorsor.isRestriction_add₁ hb rf₁ (-v₁)
  have q₀ := TwoChartTorsor.isRestriction_add₀ hb rf₀ (-v₀)
  have e : ρ₀ + a.family.P.rowDerivation hb
      (((1 : a.base) ⊗ₜ[k] (P.F.g : P.C.A)) • a.family.ι₀.mapRows (-v₀)) =
      ρ₁ + a.family.P.rowDerivation hb (a.family.ι₁.mapRows (-v₁)) := by
    rw [hv, add_assoc, ← map_add, map_neg, map_neg, smul_neg, ← hvv]
    congr 2
    abel
  rw [e] at q₀
  obtain ⟨A, -⟩ := exists_poleConnection (h₀.add_row hb _) (h₁.add_row hb _)
    ((AffineTorsor.IsConnectionOver.mk r₁ rd₁).add_row hb _) q₀ q₁
  exact ⟨A⟩

variable {δ₀ : Derivation k a.family.P₀.A a.family.P₀.A}
  {δ₁ : Derivation k a.family.P₁.A a.family.P₁.A} {δ : Derivation k a.family.P.A a.family.P.A}
  (h₀ : a.family.P₀.IsConnectionOver (baseDerivation a.base P.F.D₀) δ₀)
  (h₁ : a.family.P₁.IsConnectionOver (baseDerivation a.base P.F.D₁) δ₁)
  (h : a.family.P.IsConnectionOver (baseDerivation a.base P.F.D) δ)
  (r₀ : a.family.ι₀.IsRestriction ((1 : a.base) ⊗ₜ[k] (P.F.g : P.C.A)) δ₀ δ)
  (r₁ : a.family.ι₁.IsRestriction 1 δ₁ δ)

include h₀ h₁ h r₀ r₁ in
/-- The translates of connections with poles by the kernel of the scaled Čech map. -/
theorem exists_translate
    {v : a.family.P₀.rows (fun i l ↦ antipode k (d l i)) ×
      a.family.P₁.rows (fun i l ↦ antipode k (d l i))}
    (hv : a.family.scaledCech (fun i l ↦ antipode k (d l i)) P.F.g v = 0) :
    ∃ A : P.Connection (𝟭 PoleVertex.{u}) a, IsPoleDerivation A
      (δ₀ + a.family.P₀.rowDerivation hb v.1) (δ₁ + a.family.P₁.rowDerivation hb v.2) := by
  rw [TwoChartTorsor.scaledCech_apply, ClassicalLanglands.BunG.val_overlapUnit,
    sub_eq_zero] at hv
  have q₀ := TwoChartTorsor.isRestriction_add₀ hb r₀ v.1
  rw [hv] at q₀
  exact exists_poleConnection (h₀.add_row hb _) (h₁.add_row hb _) (h.add_row hb _) q₀
    (TwoChartTorsor.isRestriction_add₁ hb r₁ v.2)

include h₀ h₁ h r₀ r₁ in
/-- Connections with poles differ by elements of the kernel of the scaled Čech map. -/
theorem exists_translation (A : P.Connection (𝟭 PoleVertex.{u}) a) :
    ∃ v, a.family.scaledCech (fun i l ↦ antipode k (d l i)) P.F.g v = 0 ∧ IsPoleDerivation A
      (δ₀ + a.family.P₀.rowDerivation hb v.1) (δ₁ + a.family.P₁.rowDerivation hb v.2) := by
  obtain ⟨δ₀', δ₁', δ', hA, h₀', h₁', h', r₀', r₁'⟩ := exists_poleDerivations A
  obtain ⟨v₀, rfl, -⟩ := h₀.existsUnique_row hb h₀'
  obtain ⟨v₁, rfl, -⟩ := h₁.existsUnique_row hb h₁'
  refine ⟨(v₀, v₁), ?_, hA⟩
  have q₀ := TwoChartTorsor.isRestriction_add₀ hb r₀ v₀
  have q₁ := TwoChartTorsor.isRestriction_add₁ hb r₁ v₁
  have c₀ := h.add_row hb (((1 : a.base) ⊗ₜ[k] (P.F.g : P.C.A)) • a.family.ι₀.mapRows v₀)
  have c₁ := h.add_row hb (a.family.ι₁.mapRows v₁)
  have e₀ := a.family.ι₀.derivation_ext (fun x ↦ (r₀' x).trans (q₀ x).symm)
    fun y ↦ (h'.apply_algebraMap y).trans (c₀.apply_algebraMap y).symm
  have e₁ := a.family.ι₁.derivation_ext (fun x ↦ (r₁' x).trans (q₁ x).symm)
    fun y ↦ (h'.apply_algebraMap y).trans (c₁.apply_algebraMap y).symm
  obtain ⟨_, -, uw⟩ := h.existsUnique_row hb h'
  rw [TwoChartTorsor.scaledCech_apply, ClassicalLanglands.BunG.val_overlapUnit, sub_eq_zero]
  exact (uw _ e₀).trans (uw _ e₁).symm

include hb in
/-- **The universal connection with poles over a family**, where the scaled Čech map of its
adjoint bundle is surjective: a family with connection over a smooth algebra through which every
map to a family with connection factors exactly once. -/
theorem exists_universal_poleConnection
    (hc : FDComod.IsComatrix (k := k) fun i l ↦ antipode k (d l i))
    (hs : Function.Surjective
      (a.family.scaledCech (fun i l ↦ antipode k (d l i)) P.F.g)) :
    ∃ (x : PoleFamily H P) (α : a ⟶ x.family), α.base.hom.toRingHom.Smooth ∧
      ∀ (x' : PoleFamily H P) (α' : a ⟶ x'.family), ∃! β : x ⟶ x', α ≫ β.map = α' := by
  obtain ⟨A₀⟩ := nonempty_connection hb hs
  obtain ⟨S, φ, hsm, hS⟩ := TwoChartTorsor.exists_universal_kernel hc hs
  obtain ⟨TS, ⟨h⟩⟩ := a.family.exists_hom φ
  obtain ⟨w, hw, huniv⟩ := hS TS h
  let y : ChartFamily H P.C := ⟨S, TS⟩
  let α : a ⟶ y := ⟨CommAlgCat.ofHom φ, h⟩
  obtain ⟨B, hB, -⟩ := Connection.existsUnique_isPushforward α A₀
  obtain ⟨ε₀, ε₁, ε, hBd, e₀, e₁, e, s₀, s₁⟩ := exists_poleDerivations B
  obtain ⟨A, hA⟩ := exists_translate hb (a := y) e₀ e₁ e s₀ s₁ hw
  refine ⟨⟨y, A⟩, α, hsm, fun x' α' ↦ ?_⟩
  obtain ⟨B', hB', -⟩ := Connection.existsUnique_isPushforward α' A₀
  obtain ⟨ε₀', ε₁', ε', hB'd, k₀, k₁, k', s₀', s₁'⟩ := exists_poleDerivations B'
  obtain ⟨v, hv, hx'⟩ := exists_translation hb k₀ k₁ k' s₀' s₁' x'.conn
  have agrees : ∀ {p q : a ⟶ x'.family}, p = q → p.map.Agrees q.map := by
    rintro p q rfl
    exact TwoChartTorsor.Hom.agrees_rfl _
  -- a map over the given one respects the connections exactly when it carries `w` to `v`
  have key : ∀ β : y ⟶ x'.family, α ≫ β = α' →
      (Connection.IsPushforward β A x'.conn ↔ β.map.mapPair w = v) := by
    intro β hβ
    obtain ⟨B'', hB'', -⟩ := Connection.existsUnique_isPushforward β B
    obtain rfl : B'' = B' :=
      (Connection.existsUnique_isPushforward α' A₀).unique (hβ ▸ hB.comp hB'') hB'
    obtain ⟨r₀, r₁⟩ := (isPushforward_iff_isRestriction hBd hB'd).1 hB''
    rw [isPushforward_iff_isRestriction hA hx',
      β.map.hom₀.isRestriction_one_add_row_iff hb k₀ r₀,
      β.map.hom₁.isRestriction_one_add_row_iff hb k₁ r₁]
    exact (Prod.ext_iff (x := β.map.mapPair w) (y := v)).symm
  obtain ⟨χ, ⟨hχ, hχv⟩, huniq⟩ :=
    huniv x'.family.base x'.family.family α'.base.hom α'.map v hv
  obtain ⟨β, hβ⟩ := h.exists_agrees_factor hχ α'.map
  let β₀ : y ⟶ x'.family := ⟨CommAlgCat.ofHom χ, β⟩
  have hβ₀ : α ≫ β₀ = α' := ChartFamily.hom_ext_of_agrees hβ
  refine ⟨⟨β₀, (key β₀ hβ₀).2 (hχv β hβ)⟩, hβ₀, fun γ hγ ↦ ConnectionFamily.hom_ext ?_⟩
  have hγ' := agrees hγ
  have e : γ.map.base.hom = χ := huniq _ ⟨hγ'.1, fun β' hβ' ↦ by
    rw [← (key γ.map hγ).1 γ.isPushforward]
    exact (h.agrees_of_comp rfl (hβ'.trans hγ'.symm)).mapPair_eq w⟩
  exact ChartFamily.hom_ext_of_agrees
    (h.agrees_of_comp e (hγ'.trans hβ.symm))

end LanglandsSpectral.PoleChart

end
