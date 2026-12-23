import Canon.Lemmas.LanglandsSpectral.ICN.Dictionary.PoleConnectionSpace
import Canon.Lemmas.LanglandsStatement.LocalSystems.Atlas.CechModel.Model
import Canon.Lemmas.LanglandsStatement.LocalSystems.GenericallySimple.Connection
import Canon.Lemmas.RingTheory.SymmetricAlgebraSolutions

/-!
# The universal connection on a family

The connections on the base changes of a family of torsors on two charts are the points of an
algebra of finite type over its parameters: they are the solutions of linear equations in the finite
projective kernel of the completed scaled Čech map.

* `ClassicalLanglands.BunG.TwoChartTorsor.exists_universal_connection`: the universal connection.
-/

noncomputable section

open TensorProduct
open HopfAlgebra (AffineTorsor PointDerivation adjointCoact antipode)
open ClassicalLanglands.Picard (TwoChartCurve)
open LanglandsStatement.ProjectiveLine (baseDerivation)

universe u

namespace ClassicalLanglands.BunG.TwoChartTorsor

attribute [local instance] AffineTorsor.rowsModule

variable {k H R S A : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing R] [Algebra k R]
  [CommRing S] [Algebra k S] [CommRing A] [Algebra k A] {C : TwoChartCurve k}
  {T : TwoChartTorsor H C R} {U : TwoChartTorsor H C S} {T' : TwoChartTorsor H C A}

section Rows

variable {n : ℕ} {c : Fin n → Fin n → H} {g : C.Aˣ} {a : ℕ} {ψ : (Fin a → R) →ₗ[R] T.P.rows c}

variable (g ψ) in
/-- The completing coordinates of the kernel of the completed scaled Čech map. -/
def kerCoord (i : Fin a) : Module.Dual R (LinearMap.ker ((T.scaledCech c g).coprod ψ)) :=
  LinearMap.proj i ∘ₗ LinearMap.snd R _ _ ∘ₗ Submodule.subtype _

variable [Algebra R S] [IsScalarTower k R S] [Algebra R A] [IsScalarTower k R A]

/-- The completing coordinates after a change of parameters. -/
theorem Hom.rid_lTensor_kerCoord {h : Hom (IsScalarTower.toAlgHom k R S) T U}
    {e : S ⊗[R] LinearMap.ker ((T.scaledCech c g).coprod ψ) ≃ₗ[S]
      LinearMap.ker ((U.scaledCech c g).coprod (h.mapFree ψ))}
    (he : ∀ s x, (e (s ⊗ₜ x)).1 =
      (U.baseSMul c s (h.mapPair x.1.1), fun i ↦ s * algebraMap R S (x.1.2 i)))
    (z : S ⊗[R] LinearMap.ker ((T.scaledCech c g).coprod ψ)) (i : Fin a) :
    TensorProduct.rid R S ((kerCoord g ψ i).lTensor S z) = (e z).1.2 i := by
  induction z with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]; rfl
  | tmul s x =>
    rw [he]
    simp [kerCoord, Algebra.smul_def, mul_comm]

/-- A map of families on the kernel of the completed scaled Čech map. -/
theorem Hom.mapPair_scaledKer {h : Hom (IsScalarTower.toAlgHom k R S) T U}
    {e : S ⊗[R] LinearMap.ker ((T.scaledCech c g).coprod ψ) ≃ₗ[S]
      LinearMap.ker ((U.scaledCech c g).coprod (h.mapFree ψ))}
    (he : ∀ s x, (e (s ⊗ₜ x)).1 =
      (U.baseSMul c s (h.mapPair x.1.1), fun i ↦ s * algebraMap R S (x.1.2 i)))
    {h' : Hom (IsScalarTower.toAlgHom k R A) T T'}
    {e' : A ⊗[R] LinearMap.ker ((T.scaledCech c g).coprod ψ) ≃ₗ[A]
      LinearMap.ker ((T'.scaledCech c g).coprod (h'.mapFree ψ))}
    (he' : ∀ s x, (e' (s ⊗ₜ x)).1 =
      (T'.baseSMul c s (h'.mapPair x.1.1), fun i ↦ s * algebraMap R A (x.1.2 i)))
    {χ : S →ₐ[R] A} {β : Hom (χ.restrictScalars k) U T'} (hβ : (β.comp h).maps = h'.maps)
    (z : S ⊗[R] LinearMap.ker ((T.scaledCech c g).coprod ψ)) :
    β.mapPair (e z).1.1 = (e' (χ.toLinearMap.rTensor _ z)).1.1 := by
  induction z with
  | zero => simp only [map_zero, ZeroMemClass.coe_zero, Prod.fst_zero]
  | add x y hx hy => simp only [map_add, Submodule.coe_add, Prod.fst_add, hx, hy]
  | tmul s x =>
    refine (congrArg β.mapPair (congrArg Prod.fst (he s x))).trans
      (Eq.trans ?_ (congrArg Prod.fst (he' (χ s) x)).symm)
    refine (β.mapPair_baseSMul s _).trans (congrArg (T'.baseSMul c (χ s)) ?_)
    exact (Hom.mapPair_comp h β _).symm.trans (Hom.mapPair_congr hβ _)

end Rows

/-- A map of families respects connections that are changed by rows from the images of one pair of
derivations if it carries the rows to each other. -/
theorem Hom.carries_iff_mapPair [Algebra.FiniteType k H] {F : C.CoordinateFields} {n : ℕ}
    {d : Fin n → Fin n → H} {b : Module.Basis (Fin n) k (PointDerivation k H)}
    (hb : ∀ j, adjointCoact k H (b j) = ∑ i, b i ⊗ₜ d i j) {φ : R →ₐ[k] S} {f : R →ₐ[k] A}
    {h : Hom φ T U} {h' : Hom f T T'} {χ : S →ₐ[k] A} {β : Hom χ U T'}
    (hβ : (β.comp h).maps = h'.maps) {δ₀ : Derivation k T.P₀.A T.P₀.A}
    {δ₁ : Derivation k T.P₁.A T.P₁.A} {ε₀ : Derivation k U.P₀.A U.P₀.A}
    {ε₁ : Derivation k U.P₁.A U.P₁.A} {δ₀' : Derivation k T'.P₀.A T'.P₀.A}
    {δ₁' : Derivation k T'.P₁.A T'.P₁.A} (r₀ : h.hom₀.IsRestriction 1 δ₀ ε₀)
    (r₁ : h.hom₁.IsRestriction 1 δ₁ ε₁) (r₀' : h'.hom₀.IsRestriction 1 δ₀ δ₀')
    (r₁' : h'.hom₁.IsRestriction 1 δ₁ δ₁') (e₀ : U.P₀.IsConnectionOver (baseDerivation S F.D₀) ε₀)
    (e₁ : U.P₁.IsConnectionOver (baseDerivation S F.D₁) ε₁)
    (h₀ : T'.P₀.IsConnectionOver (baseDerivation A F.D₀) δ₀')
    (h₁ : T'.P₁.IsConnectionOver (baseDerivation A F.D₁) δ₁')
    {w : U.P₀.rows (fun i l ↦ antipode k (d l i)) × U.P₁.rows fun i l ↦ antipode k (d l i)}
    {v : T'.P₀.rows (fun i l ↦ antipode k (d l i)) × T'.P₁.rows fun i l ↦ antipode k (d l i)}
    {D : U.Connection F} {D' : T'.Connection F} (hD₀ : D.conn₀ = ε₀ + U.P₀.rowDerivation hb w.1)
    (hD₁ : D.conn₁ = ε₁ + U.P₁.rowDerivation hb w.2)
    (hD₀' : D'.conn₀ = δ₀' + T'.P₀.rowDerivation hb v.1)
    (hD₁' : D'.conn₁ = δ₁' + T'.P₁.rowDerivation hb v.2) :
    β.Carries D D' ↔ β.mapPair w = v := by
  have s₀ : β.hom₀.IsRestriction 1 ε₀ δ₀' :=
    AdjustedConnections.isRestriction_of_square h'.hom₀ β.hom₀ h.hom₀ (Hom.id T').hom₀
      (fun x ↦ (DFunLike.congr_fun (congrArg Prod.fst hβ) x).symm) (map_one _)
      (AdjustedConnections.baseDerivation_map _ _) r₀' e₀.apply_algebraMap h₀.apply_algebraMap r₀
      fun a ↦ by simp [Hom.hom₀, Hom.id]
  have s₁ : β.hom₁.IsRestriction 1 ε₁ δ₁' :=
    AdjustedConnections.isRestriction_of_square h'.hom₁ β.hom₁ h.hom₁ (Hom.id T').hom₁
      (fun x ↦ (DFunLike.congr_fun (congrArg (·.2.1) hβ) x).symm) (map_one _)
      (AdjustedConnections.baseDerivation_map _ _) r₁' e₁.apply_algebraMap h₁.apply_algebraMap r₁
      fun a ↦ by simp [Hom.hom₁, Hom.id]
  have i₀ := β.hom₀.isRestriction_one_add_row_iff hb h₀ s₀ w.1 v.1
  have i₁ := β.hom₁.isRestriction_one_add_row_iff hb h₁ s₁ w.2 v.2
  rw [← hD₀, ← hD₀'] at i₀
  rw [← hD₁, ← hD₁'] at i₁
  exact ⟨fun h ↦ Prod.ext (i₀.1 h.isRestriction₀) (i₁.1 h.isRestriction₁),
    fun h ↦ ⟨i₀.2 (congrArg Prod.fst h), i₁.2 (congrArg Prod.snd h)⟩⟩

/-- **A universal solution of the equations of a Čech model gives a universal connection.** -/
theorem AdjustedConnections.exists_universal_connection [Algebra.FiniteType k H]
    {F : C.CoordinateFields} {n : ℕ} {d : Fin n → Fin n → H}
    {b : Module.Basis (Fin n) k (PointDerivation k H)}
    {hb : ∀ j, adjointCoact k H (b j) = ∑ i, b i ⊗ₜ d i j}
    (hc : FDComod.IsComatrix (k := k) fun i l ↦ antipode k (d l i)) {a : ℕ}
    {ψ : (Fin a → R) →ₗ[R] T.P.rows fun i l ↦ antipode k (d l i)}
    (hψ : Function.Surjective ((T.scaledCech (fun i l ↦ antipode k (d l i)) F.g).coprod ψ))
    (A₀ : AdjustedConnections F T hb ψ) [Algebra R S] [IsScalarTower k R S]
    {u : S ⊗[R] LinearMap.ker ((T.scaledCech (fun i l ↦ antipode k (d l i)) F.g).coprod ψ)}
    (hu : ∀ i, TensorProduct.rid R S ((kerCoord F.g ψ i).lTensor S u) =
      algebraMap R S (A₀.shift i))
    (huniv : ∀ (A : Type u) [CommRing A] [Algebra R A]
      (t : A ⊗[R] LinearMap.ker ((T.scaledCech (fun i l ↦ antipode k (d l i)) F.g).coprod ψ)),
      (∀ i, TensorProduct.rid R A ((kerCoord F.g ψ i).lTensor A t) =
        algebraMap R A (A₀.shift i)) → ∃! g : S →ₐ[R] A, g.toLinearMap.rTensor _ u = t) :
    ∃ (U : TwoChartTorsor H C S) (h : Hom (IsScalarTower.toAlgHom k R S) T U) (D : U.Connection F),
      ∀ {A : Type u} [CommRing A] [Algebra k A] {f : R →ₐ[k] A} {T' : TwoChartTorsor H C A}
        (h' : Hom f T T') (D' : T'.Connection F), ∃! χ : S →ₐ[k] A,
          χ.comp (IsScalarTower.toAlgHom k R S) = f ∧
            ∃ e : Hom χ U T', (e.comp h).maps = h'.maps ∧ e.Carries D D' := by
  obtain ⟨U, ⟨h⟩⟩ := T.exists_hom (IsScalarTower.toAlgHom k R S)
  obtain ⟨A₁, hA₁, r₀, r₁, -⟩ := A₀.exists_baseChange h
  obtain ⟨e, he⟩ := h.exists_scaledKerEquiv hc hψ
  have hw : U.scaledCech _ F.g (e u).1.1 + h.mapFree ψ A₁.shift = 0 := by
    have h₁ : A₁.shift = (e u).1.2 :=
      hA₁.trans (funext fun i ↦ (hu i).symm.trans (Hom.rid_lTensor_kerCoord he u i))
    exact (congrArg (fun t ↦ U.scaledCech _ F.g (e u).1.1 + h.mapFree ψ t) h₁).trans (e u).2
  obtain ⟨δ, hδ, hδ₀, hδ₁⟩ := A₁.exists_isRestriction hw
  let D : U.Connection F := ⟨_, _, δ, A₁.isConnection₀.add_row hb _, A₁.isConnection₁.add_row hb _,
    hδ, hδ₀, hδ₁⟩
  refine ⟨U, h, D, ?_⟩
  intro A _ _ f T' h' D'
  let _ : Algebra R A := f.toRingHom.toAlgebra
  have : IsScalarTower k R A := .of_algebraMap_eq fun x ↦ (f.commutes x).symm
  let h'' : Hom (IsScalarTower.toAlgHom k R A) T T' := h'
  obtain ⟨A', hA', r₀', r₁', -⟩ := A₀.exists_baseChange h''
  obtain ⟨e', he'⟩ := h''.exists_scaledKerEquiv hc hψ
  obtain ⟨v, ⟨⟨hv₀, hv₁⟩, hv⟩, -⟩ := A'.existsUnique_eq_add D'.isConnection₀ D'.isConnection₁
    D'.isConnection D'.isRestriction₀ D'.isRestriction₁
  have hs (χ : S →ₐ[R] A) : (e' (χ.toLinearMap.rTensor _ u)).1.2 = A'.shift := by
    refine (funext fun i ↦ ?_).trans hA'.symm
    exact (Hom.rid_lTensor_kerCoord he' _ i).symm.trans ((χ.rid_lTensor_rTensor _ u).trans
      ((congrArg χ (hu i)).trans (χ.commutes _)))
  have key {χ : S →ₐ[R] A} {β : Hom (χ.restrictScalars k) U T'}
      (hβ : (β.comp h).maps = h''.maps) :
      β.Carries D D' ↔ χ.toLinearMap.rTensor _ u = e'.symm ⟨(v, A'.shift), hv⟩ := by
    have hm := Hom.mapPair_scaledKer he he' hβ u
    refine (Hom.carries_iff_mapPair hb hβ r₀ r₁ r₀' r₁' A₁.isConnection₀ A₁.isConnection₁
      A'.isConnection₀ A'.isConnection₁ (w := (e u).1.1) rfl rfl hv₀ hv₁).trans
      ⟨fun hb ↦ (LinearEquiv.eq_symm_apply e').2 (Subtype.ext (Prod.ext (hm.symm.trans hb) (hs χ))),
        fun ht ↦ hm.trans ?_⟩
    exact (congrArg (fun z ↦ (e' z).1.1) ht).trans
      (congrArg (·.1.1) (e'.apply_symm_apply ⟨(v, A'.shift), hv⟩))
  obtain ⟨χ, hχ, hχu⟩ := huniv A (e'.symm ⟨(v, A'.shift), hv⟩) fun i ↦
    (Hom.rid_lTensor_kerCoord he' _ i).trans ((congrArg (fun z ↦ z.1.2 i)
      (e'.apply_symm_apply ⟨(v, A'.shift), hv⟩)).trans (congrFun hA' i))
  obtain ⟨β, hβ⟩ := h.exists_factor (χ := χ.restrictScalars k)
    (AlgHom.ext fun r ↦ (χ.commutes r).symm) h''
  refine ⟨χ.restrictScalars k, ⟨AlgHom.ext χ.commutes, β, hβ, (key hβ).2 hχ⟩, ?_⟩
  rintro χ' ⟨hχ', β', hβ', hD'⟩
  let χR : S →ₐ[R] A := { χ' with commutes' := DFunLike.congr_fun hχ' }
  exact congrArg (AlgHom.restrictScalars k) (hχu χR ((key (χ := χR) hβ').1 hD'))

/-- **The universal connection on a family.** -/
theorem exists_universal_connection [Algebra.Smooth k H] {μ : H →ₗ[k] k}
    (hμ : RightComodule.IsNormalizedIntegral μ) (F : C.CoordinateFields)
    (T : TwoChartTorsor H C R) :
    ∃ (S : Type u) (_ : CommRing S) (_ : Algebra k S) (φ : R →ₐ[k] S) (U : TwoChartTorsor H C S)
      (h : Hom φ T U) (D : U.Connection F), φ.toRingHom.FiniteType ∧
      ∀ {A : Type u} [CommRing A] [Algebra k A] {f : R →ₐ[k] A} {T' : TwoChartTorsor H C A}
        (h' : Hom f T T') (D' : T'.Connection F), ∃! χ : S →ₐ[k] A, χ.comp φ = f ∧
          ∃ e : Hom χ U T', (e.comp h).maps = h'.maps ∧ e.Carries D D' := by
  obtain ⟨n, b, d, hb, hc, a, ψ, hψ, hfin, hproj, ⟨A₀⟩⟩ := exists_cechModel (F := F) (T := T) hμ
  obtain ⟨S, _, _, u, hS, hu, huniv⟩ :=
    SymmetricAlgebra.exists_universal_solution (M := LinearMap.ker ((T.scaledCech _ F.g).coprod ψ))
      (kerCoord F.g ψ) A₀.shift
  let _ : Algebra k S := ((algebraMap R S).comp (algebraMap k R)).toAlgebra
  have : IsScalarTower k R S := .of_algebraMap_eq fun _ ↦ rfl
  obtain ⟨U, h, D, hD⟩ := A₀.exists_universal_connection hc hψ hu huniv
  exact ⟨S, inferInstance, inferInstance, IsScalarTower.toAlgHom k R S, U, h, D,
    RingHom.finiteType_algebraMap.2 hS, hD⟩

/-- **The connections on a torsor over the ground field form an affine space**, if there are any. -/
theorem exists_isDomain_universal_connection [Algebra.Smooth k H] {μ : H →ₗ[k] k}
    (hμ : RightComodule.IsNormalizedIntegral μ) {F : C.CoordinateFields}
    {T : TwoChartTorsor H C k} (D₀ : T.Connection F) :
    ∃ (S : Type u) (_ : CommRing S) (_ : Algebra k S) (φ : k →ₐ[k] S) (U : TwoChartTorsor H C S)
      (h : Hom φ T U) (D : U.Connection F), IsDomain S ∧ Algebra.Smooth k S ∧
      ∀ {A : Type u} [CommRing A] [Algebra k A] {f : k →ₐ[k] A} {T' : TwoChartTorsor H C A}
        (h' : Hom f T T') (D' : T'.Connection F), ∃! χ : S →ₐ[k] A,
          ∃ e : Hom χ U T', (e.comp h).maps = h'.maps ∧ e.Carries D D' := by
  obtain ⟨n, b, d, hb, hc, a, ψ, hψ, hfin, hproj, ⟨A₀⟩⟩ := exists_cechModel (F := F) (T := T) hμ
  obtain ⟨v, ⟨-, hv⟩, -⟩ := A₀.existsUnique_eq_add D₀.isConnection₀ D₀.isConnection₁
    D₀.isConnection D₀.isRestriction₀ D₀.isRestriction₁
  obtain ⟨S, _, _, u, hS, hS', hu, huniv⟩ := SymmetricAlgebra.exists_isDomain_universal_solution
    (M := LinearMap.ker ((T.scaledCech _ F.g).coprod ψ)) (kerCoord F.g ψ) ⟨(v, A₀.shift), hv⟩
  obtain ⟨U, h, D, hD⟩ := A₀.exists_universal_connection hc hψ hu huniv
  refine ⟨S, inferInstance, inferInstance, _, U, h, D, hS, hS', fun {A} _ _ f T' h' D' ↦ ?_⟩
  simpa only [Subsingleton.elim _ f, true_and] using hD h' D'

end ClassicalLanglands.BunG.TwoChartTorsor
