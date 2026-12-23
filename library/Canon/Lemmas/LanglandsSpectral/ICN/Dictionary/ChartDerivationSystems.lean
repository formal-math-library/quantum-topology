import Canon.Lemmas.ClassicalLanglands.SchemeTorsor.AffineTransport
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.Chart.ConnectionOfDerivation
import Canon.Lemmas.LanglandsStatement.LocalSystems.FieldPoints.ChartRestrictions

/-!
# Bundles with connection on an affine chart and torsors with derivation

Let `x₀` be a reduced classical point whose lift is an isomorphism onto the curve, with an étale
coordinate and its vector field `D`.  The torsor of a bundle with connection at `x₀` has the
derivation of the connection; moving a map of classical points along `D` moves the map of torsors
along the derivation; maps of bundles with connection are the maps of torsors intertwining the
derivations, and every torsor with a derivation over `D` comes from a bundle with connection.

## Main results

* `LanglandsSpectral.transported_apply_eq_add`,
  `LanglandsSpectral.transportedMap_apply_of_moved`:
  moving points moves torsors.
* `LanglandsSpectral.localSystemHom_ext`, `exists_localSystemHom_of_intertwines`: maps.
* `LanglandsSpectral.exists_localSystem_of_derivation`: objects.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits AlgebraicGeometry Opposite
open ClassicalLanglands DerivedGeometry DeRhamCrystal LanglandsStatement
open AlgebraicGeometry.SchemeTorsor (AffineRestriction ConnectionAlongFst)
open AlgebraicGeometry.Scheme.diagonalNeighbourhood (firstOver firstFst firstSnd)
open LanglandsStatement.ProjectiveLine (baseDerivation baseDerivation_tmul)
open scoped TensorProduct

namespace LanglandsSpectral

open DeRhamCrystal.IsTransported

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {R R' : CommAlgCat.{u} k}
  {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom]
  {P : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) (X ⊗ parameters R)}
  {Q : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) (X ⊗ parameters R')}
  {A S' : Type u} [CommRing A] [Algebra k A] [CommRing S'] [Algebra k S']
  {j : (Spec (.of A)).asOver (Spec (.of k)) ⟶ X}
  {j' : (Spec (.of S')).asOver (Spec (.of k)) ⟶ X ⊗ parameters R'}
  {g : parameters R' ⟶ parameters R}
  {τ : Transport P.proj fun T _ _ a b => IsParameterClose T a b}
  {m : SchemeTorsor.MapOver (X ◁ g) Q P} {r : AffineRestriction P (prodChart j R)}
  {r' : AffineRestriction Q j'} {C : P.ConnectionAlongFst}

/-- **Transported maps along points moved by the field differ by the derivation of the
connection.** -/
theorem transported_apply_eq_add (hτ : τ.ExtendsConnection C)
    {d : Derivation k (R ⊗[k] A) (R ⊗[k] A)}
    {δ : Derivation k r.torsor.A r.torsor.A} (hC : C.HasDerivation r δ)
    (hdR : ∀ s : R, d (s ⊗ₜ 1) = 0)
    (hδd : ∀ b, δ (algebraMap (R ⊗[k] A) r.torsor.A b) = algebraMap _ r.torsor.A (d b))
    {ψ ψ' : R ⊗[k] A →ₐ[k] S'} {e : S'} (he : e * e = 0)
    (hψ : ∀ b, ψ' b = ψ b + e * ψ (d b))
    (hc : IsParameterClose S' (j' ≫ X ◁ g) (algHomEquivSpec ψ ≫ prodChart j R))
    (hc' : IsParameterClose S' (j' ≫ X ◁ g) (algHomEquivSpec ψ' ≫ prodChart j R))
    {φ : HopfAlgebra.AffineTorsor.Hom ψ r.torsor r'.torsor}
    {φ' : HopfAlgebra.AffineTorsor.Hom ψ' r.torsor r'.torsor}
    (hφ : IsTransported τ m r r' φ) (hφ' : IsTransported τ m r r' φ') (a : r.torsor.A) :
    φ'.toAlgHom a =
      φ.toAlgHom a + algebraMap S' r'.torsor.A e * φ.toAlgHom (δ a) := by
  let F := φ.toAlgHom
  let ε : r'.torsor.A := algebraMap S' r'.torsor.A e
  have hε : ε * ε = 0 := by rw [← map_mul, he, map_zero]
  obtain ⟨G, hG⟩ : ∃ G : r.torsor.A →ₐ[k] r'.torsor.A, ∀ a, G a = F a + ε * F (δ a) :=
    ⟨AlgHom.ofLinearMap (F.toLinearMap +
      LinearMap.mulLeft k ε ∘ₗ F.toLinearMap ∘ₗ (δ : r.torsor.A →ₗ[k] r.torsor.A))
      (by simp) (fun a b => by
        simp only [LinearMap.add_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
          LinearMap.mulLeft_apply, Derivation.coeFn_coe, Derivation.leibniz, smul_eq_mul, map_add,
          map_mul]
        linear_combination (-(F (δ a) * F (δ b))) * hε), fun a => rfl⟩
  have hb : φ'.toAlgHom.comp (IsScalarTower.toAlgHom k (R ⊗[k] A) r.torsor.A) =
      G.comp (IsScalarTower.toAlgHom k (R ⊗[k] A) r.torsor.A) := AlgHom.ext fun b => by
    simp [F, ε, hG, hδd, hψ, φ.map_algebraMap, φ'.map_algebraMap]
  refine (DFunLike.congr_fun (r.algHom_ext ?_ hb) a).trans (hG a)
  obtain ⟨c, hp, hpc, hpa⟩ := hC.exists_pointAlong hdR hδd hε hG
  have h₃ : IsParameterClose r'.torsor.A ((algHomEquivSpec F ≫ r.point) ≫ P.proj)
      (c ≫ firstFst X ▷ parameters R) := by
    rw [hp]
    exact .of_firstOver c
  have hpa' := (hτ c _ hp h₃).trans hpa
  have e₁ : c ≫ firstFst X ▷ parameters R =
      algHomEquivSpec (IsScalarTower.toAlgHom k S' r'.torsor.A) ≫
        algHomEquivSpec ψ' ≫ prodChart j R := by
    refine hpc.trans ((ConnectionAlongFst.algHomEquivSpec_point_proj r G).trans ?_)
    rw [← hb, ← algHomEquivSpec_comp_assoc]
    exact congrArg (algHomEquivSpec · ≫ prodChart j R) (AlgHom.ext φ'.map_algebraMap)
  have hF := hφ (isParameterClose_point hc r')
  have hle := hφ' (isParameterClose_point hc' r')
  refine hle.trans (Eq.trans ?_ hpa')
  refine Eq.trans ?_ (τ.map_congr hF.symm e₁.symm (h := ?_))
  · symm
    exact τ.map_map _ _ _ _ _ _
  · rw [← hF, ← e₁]
    exact h₃

end LanglandsSpectral

namespace LanglandsSpectral

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom] [SmoothOfRelativeDimension 1 X.hom]
  {x₀ : ReductionPoint X}

/-- The torsor of a bundle with connection at a classical point, over the chart with parameters
given by the lift of the point. -/
abbrev chartRestriction (x₀ : ReductionPoint X)
    (A : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k)))) :
    AffineRestriction A.toBunPoint.torsor (prodChart (pointLift x₀) A.toBunPoint.algebra) :=
  pointRestriction A x₀

variable {A A' : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k)))}
  {D : Derivation k x₀.1.obj x₀.1.obj}

omit [CharZero k] in
/-- **The derivation of a bundle with connection at the point.** -/
theorem exists_chartDerivation (A : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k))))
    (D : Derivation k x₀.1.obj x₀.1.obj) :
    ∃ δ : Derivation k (chartRestriction x₀ A).torsor.A (chartRestriction x₀ A).torsor.A,
      (chartRestriction x₀ A).torsor.IsConnectionOver (baseDerivation A.toBunPoint.algebra D) δ ∧
        A.connection.HasDerivation (chartRestriction x₀ A) δ := by
  obtain ⟨δ, ⟨h₁, h₂, h₃⟩, -⟩ := ConnectionAlongFst.existsUnique_chartDerivation
    (C := A.connection) (r := chartRestriction x₀ A)
    (d := baseDerivation A.toBunPoint.algebra D) fun s => by simp
  exact ⟨δ, ⟨h₁, h₂⟩, h₃⟩

variable {δ : Derivation k (chartRestriction x₀ A).torsor.A (chartRestriction x₀ A).torsor.A}

/-- **Moving a map of points along the field moves the map of torsors along the derivation.** -/
theorem transportedMap_apply_of_moved
    (hδ : (chartRestriction x₀ A).torsor.IsConnectionOver
      (baseDerivation A.toBunPoint.algebra D) δ)
    (hC : A.connection.HasDerivation (chartRestriction x₀ A) δ) {z : ReductionPoint X}
    (f f' : x₀ ⟶ z) (e : z.1.obj) (he : e * e = 0)
    (hf : ∀ a, f'.1.hom.hom a = f.1.hom.hom a + e * f.1.hom.hom (D a))
    (a : (chartRestriction x₀ A).torsor.A) :
    (transportedMap (𝟙 A) f').toAlgHom a =
      (transportedMap (𝟙 A) f).toAlgHom a +
        algebraMap (pointValues z A.toBunPoint.algebra) (pointRestriction A z).torsor.A (1 ⊗ₜ e) *
          (transportedMap (𝟙 A) f).toAlgHom (δ a) := by
  refine transported_apply_eq_add
    (extendsConnection_connectionTransport A) hC (fun s => by simp) hδ.apply_algebraMap
    (by rw [Algebra.TensorProduct.tmul_mul_tmul, he, TensorProduct.tmul_zero]) (fun b => ?_)
    (isParameterClose_parameterLift _ _ f) (isParameterClose_parameterLift _ _ f')
    (isTransported_transportedMap (𝟙 A) f) (isTransported_transportedMap (𝟙 A) f') a
  induction b using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, mul_add, hx, hy]; abel
  | tmul r a => simp [hf, TensorProduct.tmul_add]

variable [IsIso (pointLift x₀)]

omit [CharZero k] in
/-- The chart with parameters is an isomorphism. -/
theorem isIso_prodChart_pointLift (R : CommAlgCat.{u} k) :
    IsIso (prodChart (pointLift x₀) R) :=
  (isPullback_prodChart (pointLift x₀) R).isIso_fst_of_isIso

/-- **Maps of bundles with connection are determined at the point.** -/
theorem localSystemHom_ext {m m' : A ⟶ A'} (hg : m.toBunHom.map = m'.toBunHom.map)
    (h : (transportedMap m (𝟙 x₀)).toAlgHom = (transportedMap m' (𝟙 x₀)).toAlgHom) : m = m' := by
  have := isIso_prodChart_pointLift (x₀ := x₀) A'.toBunPoint.algebra
  have : IsIso (chartRestriction x₀ A').point := by
    apply (config := { allowSynthFailures := true }) AffineRestriction.isIso_point
    assumption
  have hid : algHomEquivSpec (𝟙 x₀ : x₀ ⟶ x₀).1.hom.hom ≫ pointLift x₀ = pointLift x₀ :=
    (congrArg (· ≫ pointLift x₀) algHomEquivSpec_id).trans (Category.id_comp _)
  refine LocalSystemPoint.Hom.ext (BunPoint.Hom.ext hg
    ((cancel_epi (chartRestriction x₀ A').point).1 ?_))
  exact ((point_transportedMap_of_comp_eq m (𝟙 x₀) hid).symm.trans
    (congrArg (algHomEquivSpec · ≫ _) h)).trans (point_transportedMap_of_comp_eq m' (𝟙 x₀) hid)

variable [Algebra (Polynomial k) x₀.1.obj] [IsScalarTower k (Polynomial k) x₀.1.obj]
  [Algebra.FormallyEtale (Polynomial k) x₀.1.obj]
  (hD : D (algebraMap (Polynomial k) x₀.1.obj Polynomial.X) = 1)

include hD in
/-- **A map of torsors intertwining the derivations is that of a map of bundles with
connection.** -/
theorem exists_localSystemHom_of_intertwines {g : A.toBunPoint.algebra ⟶ A'.toBunPoint.algebra}
    {δ' : Derivation k (chartRestriction x₀ A').torsor.A (chartRestriction x₀ A').torsor.A}
    (hC : A.connection.HasDerivation (chartRestriction x₀ A) δ)
    (hδ' : (chartRestriction x₀ A').torsor.IsConnectionOver
      (baseDerivation A'.toBunPoint.algebra D) δ')
    (hC' : A'.connection.HasDerivation (chartRestriction x₀ A') δ')
    (φ : HopfAlgebra.AffineTorsor.Hom
      (Algebra.TensorProduct.map g.hom (𝟙 x₀ : x₀ ⟶ x₀).1.hom.hom)
      (chartRestriction x₀ A).torsor (chartRestriction x₀ A').torsor)
    (hφ : ∀ a, δ' (φ.toAlgHom a) = φ.toAlgHom (δ a)) :
    ∃ m : A ⟶ A', m.toBunHom.map = g ∧
      (transportedMap m (𝟙 x₀)).toAlgHom = φ.toAlgHom := by
  have := isIso_prodChart_pointLift (x₀ := x₀) A'.toBunPoint.algebra
  obtain ⟨e, he⟩ := AffineRestriction.exists_mapOver
    (j' := prodChart (pointLift x₀) A'.toBunPoint.algebra) (chartRestriction x₀ A)
    (chartRestriction x₀ A') φ
    (f := X ◁ (algSpec (CommRingCat.of k)).map g.op)
    (algHomEquivSpec_map_prodChart g.hom
      ((congrArg (· ≫ pointLift x₀) algHomEquivSpec_id).trans (Category.id_comp _)))
  have hcomm := commutes_of_isRestriction hD hδ' hC hC' e
    (g := firstOver X ◁ (algSpec (CommRingCat.of k)).map g.op)
    (w₂ := whisker_exchange (firstSnd X) _) (w₁ := whisker_exchange (firstFst X) _)
    (φ := φ) he (h := 1) fun a => by rw [map_one, one_mul]; exact hφ a
  obtain ⟨m, hm, hme⟩ : ∃ m : A ⟶ A', m.toBunHom.map = g ∧ m.toBunHom.torsor.hom = e.hom :=
    ⟨⟨⟨g, e⟩, hcomm⟩, rfl, rfl⟩
  subst hm
  refine ⟨m, rfl, (chartRestriction x₀ A).algHom_ext ?_ ?_⟩
  · exact ((point_transportedMap_of_comp_eq m (𝟙 x₀)
      ((congrArg (· ≫ pointLift x₀) algHomEquivSpec_id).trans (Category.id_comp _))).trans
        (congrArg (_ ≫ ·) hme)).trans he.symm
  · exact AlgHom.ext fun b => ((transportedMap m (𝟙 x₀)).map_algebraMap b).trans
      (φ.map_algebraMap b).symm

omit [CharZero k] in
include hD in
/-- **Every torsor with a derivation over the field comes from a bundle with connection.** -/
theorem exists_localSystem_of_derivation [Algebra.FinitePresentation k H] (R : CommAlgCat.{u} k)
    (T : HopfAlgebra.AffineTorsor k H (R ⊗[k] x₀.1.obj)) (δT : Derivation k T.A T.A)
    (hT : T.IsConnectionOver (baseDerivation R D) δT) :
    ∃ (Q : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) (X ⊗ parameters R))
      (C : Q.ConnectionAlongFst)
      (φ : HopfAlgebra.AffineTorsor.Hom (AlgHom.id k (R ⊗[k] x₀.1.obj)) T
        (chartRestriction x₀ ⟨⟨R, Q⟩, C⟩).torsor),
      ∀ δA, (chartRestriction x₀ ⟨⟨R, Q⟩, C⟩).torsor.IsConnectionOver (baseDerivation R D) δA →
        C.HasDerivation (chartRestriction x₀ ⟨⟨R, Q⟩, C⟩) δA →
          ∀ a, δA (φ.toAlgHom a) = φ.toAlgHom (δT a) := by
  have := isIso_prodChart_pointLift (x₀ := x₀) R
  obtain ⟨Q, r, rfl⟩ := SchemeTorsor.exists_affineRestriction_torsor_eq
    (j := prodChart (pointLift x₀) R) T
  obtain ⟨C, hC⟩ := exists_hasDerivation hD hT
  let A₁ : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k))) := ⟨⟨R, Q⟩, C⟩
  obtain ⟨φ, hφ⟩ := r.exists_hom (chartRestriction x₀ A₁) (SchemeTorsor.MapOver.idMap Q rfl)
    (ψ := AlgHom.id k (R ⊗[k] x₀.1.obj)) (f := 𝟙 _)
    (by rw [algHomEquivSpec_id, Category.id_comp]; exact (Category.comp_id _).symm)
  refine ⟨Q, C, φ, fun δA hA hCA a => ?_⟩
  have h := ConnectionAlongFst.HasDerivation.map_eq (SchemeTorsor.MapOver.idMap Q rfl)
    (SchemeTorsor.MapOver.commutes_idMap Q (g := 𝟙 _) rfl rfl
      ((Category.id_comp _).trans (Category.comp_id _).symm)
      ((Category.id_comp _).trans (Category.comp_id _).symm) C.iso)
    φ.toAlgHom hφ (AlgHom.id k _) φ.map_algebraMap hT.apply_algebraMap (fun s => by simp)
    hA.apply_algebraMap 1 (fun b => (one_mul _).symm) hC hCA a
  rwa [map_one, one_mul] at h

end LanglandsSpectral

end
