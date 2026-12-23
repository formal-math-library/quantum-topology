import Canon.Lemmas.LanglandsSpectral.ICN.Dictionary.ChartDerivationSystems
import Canon.Lemmas.LanglandsSpectral.ICN.Dictionary.DualLegs
import Canon.Lemmas.LanglandsSpectral.ICN.Dictionary.TorsorDiagrams

/-!
# Bundles with connection on a chart and torsors along the diagram of a field

Let `x₀` be a classical point whose lift is an isomorphism onto the curve, `z` its dual numbers
and `f, f' : x₀ → z` the inclusion and the map of a field, with a common retraction.  Maps of the
torsors of two bundles with connection at `x₀`, `x₀` and `z` that commute with `f` and `f'` come
from one map of bundles with connection, and torsors with maps along `f` and `f'` are those of a
bundle with connection.

## Main results

* `LanglandsSpectral.exists_localSystemHom_of_span`: maps.
* `LanglandsSpectral.exists_localSystem_of_span`: objects.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits AlgebraicGeometry Opposite
open ClassicalLanglands DerivedGeometry DeRhamCrystal LanglandsStatement TrivSqZeroExt
open LanglandsSpectral.LocallyTrivialTorsor (hom_ext_of_comp exists_hom_comp_eq isIso_of_isIso_base)
open LanglandsStatement.ProjectiveLine (baseDerivation)
open scoped TensorProduct

namespace LanglandsSpectral

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom]
  [SmoothOfRelativeDimension 1 X.hom] {x₀ z : ReductionPoint X} [IsIso (pointLift x₀)]
  [Algebra (Polynomial k) x₀.1.obj] [IsScalarTower k (Polynomial k) x₀.1.obj]
  [Algebra.FormallyEtale (Polynomial k) x₀.1.obj] {D : Derivation k x₀.1.obj x₀.1.obj}
  (hD : D (algebraMap (Polynomial k) x₀.1.obj Polynomial.X) = 1)
  {f f' : x₀ ⟶ z} {π : z ⟶ x₀} (hf : f ≫ π = 𝟙 x₀) (hf' : f' ≫ π = 𝟙 x₀)
  {s : z.1.obj ≃ₐ[k] DualNumber x₀.1.obj} (hs : ∀ a, s (f.1.hom.hom a) = inl a)
  (hs' : ∀ a, s (f'.1.hom.hom a) = inl a + inr (D a))

omit [IsAlgClosed k] [CharZero k] in
/-- Maps of the two factors of tensor products commute. -/
theorem map_comp_map {R R' E E' : CommAlgCat.{u} k} (g : R ⟶ R') (h : E →ₐ[k] E') :
    CommAlgCat.ofHom (Algebra.TensorProduct.map g.hom (AlgHom.id k E)) ≫
        CommAlgCat.ofHom (Algebra.TensorProduct.map (𝟙 R' : R' ⟶ R').hom h) =
      CommAlgCat.ofHom (Algebra.TensorProduct.map (𝟙 R : R ⟶ R).hom h) ≫
        CommAlgCat.ofHom (Algebra.TensorProduct.map g.hom (AlgHom.id k E')) :=
  CommAlgCat.hom_ext (Algebra.TensorProduct.ext (by ext; simp) (by ext; simp))

/-- A leg of the span as a map of torsors over the tensor product with the identity. -/
def legHom (A : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k))))
    {x x' : ReductionPoint X} (g : x ⟶ x') :
    HopfAlgebra.AffineTorsor.Hom
      (Algebra.TensorProduct.map (AlgHom.id k A.toBunPoint.algebra) g.1.hom.hom)
      (pointRestriction A x).torsor (pointRestriction A x').torsor :=
  transportedMap (𝟙 A) g

include hs hs' in
omit [IsAlgClosed k] [Algebra.FiniteType k H] [IsIso (pointLift x₀)]
  [Algebra (Polynomial k) x₀.1.obj]
  [IsScalarTower k (Polynomial k) x₀.1.obj] [Algebra.FormallyEtale (Polynomial k) x₀.1.obj] in
/-- The second leg is the first moved along the derivation. -/
theorem legHom_apply {A : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k)))}
    {δ : Derivation k (chartRestriction x₀ A).torsor.A (chartRestriction x₀ A).torsor.A}
    (hδ : (chartRestriction x₀ A).torsor.IsConnectionOver
      (baseDerivation A.toBunPoint.algebra D) δ)
    (hC : A.connection.HasDerivation (chartRestriction x₀ A) δ)
    (a : (chartRestriction x₀ A).torsor.A) :
    (legHom A f').toAlgHom a = (legHom A f).toAlgHom a +
      algebraMap _ (pointRestriction A z).torsor.A (dualEps A.toBunPoint.algebra s) *
        (legHom A f).toAlgHom (δ a) :=
  transportedMap_apply_of_moved hδ hC f f' (s.symm (inr 1))
    (by rw [← map_mul, inr_mul_inr, map_zero])
    (fun b => s.injective (by
      rw [map_add, map_mul, hs, hs', hs, AlgEquiv.apply_symm_apply]
      ext <;> simp [-DualNumber.inr_eq_smul_eps])) a

variable {A A' : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k)))}

include hD hf hf' hs hs' in
/-- **Maps of torsors along the diagram come from maps of bundles with connection.** -/
theorem exists_localSystemHom_of_span (g : A.toBunPoint.algebra ⟶ A'.toBunPoint.algebra)
    (θ θ' : (connectionTorsors k H X).obj (A, x₀) ⟶ (connectionTorsors k H X).obj (A', x₀))
    (θz : (connectionTorsors k H X).obj (A, z) ⟶ (connectionTorsors k H X).obj (A', z))
    (hθ : θ.base = CommAlgCat.ofHom (Algebra.TensorProduct.map g.hom (AlgHom.id k x₀.1.obj)))
    (hθz : θz.base = CommAlgCat.ofHom (Algebra.TensorProduct.map g.hom (AlgHom.id k z.1.obj)))
    (w : ((connectionTorsors k H X).map ((𝟙 A, f) : (A, x₀) ⟶ (A, z))) ≫ θz =
      θ ≫ (connectionTorsors k H X).map ((𝟙 A', f) : (A', x₀) ⟶ (A', z)))
    (w' : ((connectionTorsors k H X).map ((𝟙 A, f') : (A, x₀) ⟶ (A, z))) ≫ θz =
      θ' ≫ (connectionTorsors k H X).map ((𝟙 A', f') : (A', x₀) ⟶ (A', z))) :
    ∃ m : A ⟶ A', m.toBunHom.map = g ∧
      (connectionTorsors k H X).map ((m, 𝟙 x₀) : (A, x₀) ⟶ (A', x₀)) = θ ∧
      θ' = θ ∧ (connectionTorsors k H X).map ((m, 𝟙 z) : (A, z) ⟶ (A', z)) = θz := by
  have retract : ∀ (B : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k)))) {h : x₀ ⟶ z},
      h ≫ π = 𝟙 x₀ → (connectionTorsors k H X).map ((𝟙 B, h) : (B, x₀) ⟶ (B, z)) ≫
        (connectionTorsors k H X).map ((𝟙 B, π) : (B, z) ⟶ (B, x₀)) = 𝟙 _ := fun B h e => by
    rw [← Functor.map_comp]
    refine (congrArg (connectionTorsors k H X).map ?_).trans ((connectionTorsors k H X).map_id _)
    exact Prod.ext (Category.comp_id _) e
  have hπ : θz ≫ (connectionTorsors k H X).map ((𝟙 A', π) : (A', z) ⟶ (A', x₀)) =
      (connectionTorsors k H X).map ((𝟙 A, π) : (A, z) ⟶ (A, x₀)) ≫ θ := by
    refine hom_ext_of_comp ((connectionTorsors k H X).map ((𝟙 A, f) : (A, x₀) ⟶ (A, z))) ?_ ?_
    · exact (congrArg (· ≫ _) hθz).trans
        ((map_comp_map g π.1.hom.hom).trans (congrArg (_ ≫ ·) hθ).symm)
    · rw [reassoc_of% w, retract A' hf, Category.comp_id, ← Category.assoc, retract A hf,
        Category.id_comp]
  have heq : θ' = θ := by
    calc θ' = θ' ≫ (connectionTorsors k H X).map ((𝟙 A', f') : (A', x₀) ⟶ (A', z)) ≫
          (connectionTorsors k H X).map ((𝟙 A', π) : (A', z) ⟶ (A', x₀)) := by
            rw [retract A' hf', Category.comp_id]
      _ = (connectionTorsors k H X).map ((𝟙 A, f') : (A, x₀) ⟶ (A, z)) ≫ θz ≫
          (connectionTorsors k H X).map ((𝟙 A', π) : (A', z) ⟶ (A', x₀)) := by rw [reassoc_of% w']
      _ = θ := by rw [hπ, ← Category.assoc, retract A hf', Category.id_comp]
  obtain ⟨δ, hδ, hC⟩ := exists_chartDerivation (x₀ := x₀) A D
  obtain ⟨δ', hδ', hC'⟩ := exists_chartDerivation (x₀ := x₀) A' D
  let φ : HopfAlgebra.AffineTorsor.Hom
      (Algebra.TensorProduct.map g.hom (𝟙 x₀ : x₀ ⟶ x₀).1.hom.hom)
      (chartRestriction x₀ A).torsor (chartRestriction x₀ A').torsor :=
    ⟨θ.map.toAlgHom, θ.map.isEquivariant, fun b => (θ.map.map_algebraMap b).trans (congrArg
      (fun ψ : pointValues x₀ A.toBunPoint.algebra ⟶ pointValues x₀ A'.toBunPoint.algebra =>
        algebraMap (pointValues x₀ A'.toBunPoint.algebra) (pointRestriction A' x₀).torsor.A
          (ψ.hom b)) hθ)⟩
  let φz : HopfAlgebra.AffineTorsor.Hom
      (Algebra.TensorProduct.map g.hom (AlgHom.id k z.1.obj))
      (pointRestriction A z).torsor (pointRestriction A' z).torsor :=
    ⟨θz.map.toAlgHom, θz.map.isEquivariant, fun b => (θz.map.map_algebraMap b).trans (congrArg
      (fun ψ : pointValues z A.toBunPoint.algebra ⟶ pointValues z A'.toBunPoint.algebra =>
        algebraMap (pointValues z A'.toBunPoint.algebra) (pointRestriction A' z).torsor.A
          (ψ.hom b)) hθz)⟩
  have hφ := intertwines_of_legs hs (legHom A f) (legHom A' f) (φ := φ) φz
    (fun a => DFunLike.congr_fun (congrArg (fun m => m.map.toAlgHom) w) a)
    (ℓ := (legHom A f').toAlgHom) (ℓ₂ := (legHom A' f').toAlgHom)
    (legHom_apply hs hs' hδ hC) (legHom_apply hs hs' hδ' hC')
    (fun a => DFunLike.congr_fun
      (congrArg (fun m => m.map.toAlgHom) (heq ▸ w')) a)
  obtain ⟨m, hm, hmφ⟩ := exists_localSystemHom_of_intertwines hD hC hδ' hC' φ hφ
  have h₁ : (connectionTorsors k H X).map ((m, 𝟙 x₀) : (A, x₀) ⟶ (A', x₀)) = θ :=
    LocallyTrivialTorsor.Hom.ext ((congrArg (fun u : A.toBunPoint.algebra ⟶ A'.toBunPoint.algebra =>
      CommAlgCat.ofHom (Algebra.TensorProduct.map u.hom (AlgHom.id k x₀.1.obj))) hm).trans hθ.symm)
      hmφ
  refine ⟨m, hm, h₁, heq,
    hom_ext_of_comp ((connectionTorsors k H X).map ((𝟙 A, f) : (A, x₀) ⟶ (A, z))) ?_ ?_⟩
  · exact (congrArg (fun u : A.toBunPoint.algebra ⟶ A'.toBunPoint.algebra =>
      CommAlgCat.ofHom (Algebra.TensorProduct.map u.hom (AlgHom.id k z.1.obj))) hm).trans hθz.symm
  · rw [w, ← h₁, ← Functor.map_comp, ← Functor.map_comp]
    exact congrArg (connectionTorsors k H X).map (Prod.ext
      ((Category.id_comp m).trans (Category.comp_id m).symm)
      ((Category.comp_id f).trans (Category.id_comp f).symm))

include hD hs hs' in
/-- **Torsors along the diagram are those of bundles with connection.** -/
theorem exists_localSystem_of_span [Algebra.Smooth k H] (R : CommAlgCat.{u} k)
    {T T₂ : HopfAlgebra.AffineTorsor k H (pointValues x₀ R)}
    {Tz : HopfAlgebra.AffineTorsor k H (pointValues z R)}
    {hT : T.IsLocallyTrivial} {hT₂ : T₂.IsLocallyTrivial} {hTz : Tz.IsLocallyTrivial}
    (L : (⟨pointValues x₀ R, T, hT⟩ : LocallyTrivialTorsor k H) ⟶ ⟨pointValues z R, Tz, hTz⟩)
    (L' : (⟨pointValues x₀ R, T₂, hT₂⟩ : LocallyTrivialTorsor k H) ⟶ ⟨pointValues z R, Tz, hTz⟩)
    (hL : L.base = CommAlgCat.ofHom (Algebra.TensorProduct.map (AlgHom.id k R) f.1.hom.hom))
    (hL' : L'.base = CommAlgCat.ofHom (Algebra.TensorProduct.map (AlgHom.id k R) f'.1.hom.hom)) :
    ∃ (Q : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) (X ⊗ parameters R))
      (C : Q.ConnectionAlongFst),
      let B : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k))) := ⟨⟨R, Q⟩, C⟩
      ∃ (a : (connectionTorsors k H X).obj (B, x₀) ⟶ ⟨pointValues x₀ R, T, hT⟩)
        (a' : (connectionTorsors k H X).obj (B, x₀) ⟶ ⟨pointValues x₀ R, T₂, hT₂⟩)
        (c : (connectionTorsors k H X).obj (B, z) ⟶ ⟨pointValues z R, Tz, hTz⟩),
        a.base = 𝟙 _ ∧ a'.base = 𝟙 _ ∧ c.base = 𝟙 _ ∧
          (connectionTorsors k H X).map ((𝟙 B, f) : (B, x₀) ⟶ (B, z)) ≫ c = a ≫ L ∧
          (connectionTorsors k H X).map ((𝟙 B, f') : (B, x₀) ⟶ (B, z)) ≫ c = a' ≫ L' := by
  let G : HopfAlgebra.AffineTorsor.Hom (Algebra.TensorProduct.map (AlgHom.id k R) f.1.hom.hom)
      T Tz := ⟨L.map.toAlgHom, L.map.isEquivariant, fun b => (L.map.map_algebraMap b).trans
        (congrArg (fun ψ : pointValues x₀ R ⟶ pointValues z R =>
          algebraMap (pointValues z R) Tz.A (ψ.hom b)) hL)⟩
  let G' : HopfAlgebra.AffineTorsor.Hom (Algebra.TensorProduct.map (AlgHom.id k R) f'.1.hom.hom)
      T₂ Tz := ⟨L'.map.toAlgHom, L'.map.isEquivariant, fun b => (L'.map.map_algebraMap b).trans
        (congrArg (fun ψ : pointValues x₀ R ⟶ pointValues z R =>
          algebraMap (pointValues z R) Tz.A (ψ.hom b)) hL')⟩
  obtain ⟨φ, δ, hδ, hG⟩ := exists_derivation_of_legs hs hs' G G'
  obtain ⟨Q, C, φ₀, h⟩ := exists_localSystem_of_derivation hD R T δ hδ
  let B : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k))) := ⟨⟨R, Q⟩, C⟩
  obtain ⟨δA, hδA, hCA⟩ := exists_chartDerivation (x₀ := x₀) B D
  let μ : (⟨pointValues x₀ R, T, hT⟩ : LocallyTrivialTorsor k H) ⟶
      (connectionTorsors k H X).obj (B, x₀) := ⟨𝟙 _, φ₀⟩
  let μ₂ : (⟨pointValues x₀ R, T, hT⟩ : LocallyTrivialTorsor k H) ⟶
      ⟨pointValues x₀ R, T₂, hT₂⟩ := ⟨𝟙 _, φ⟩
  have : IsIso μ.base := inferInstanceAs (IsIso (𝟙 (pointValues x₀ R)))
  have : IsIso μ := isIso_of_isIso_base μ
  have hμ : (CategoryTheory.inv μ).base = 𝟙 _ :=
    (Category.id_comp _).symm.trans (congrArg LocallyTrivialTorsor.Hom.base (IsIso.hom_inv_id μ))
  let F := (connectionTorsors k H X).map ((𝟙 B, f) : (B, x₀) ⟶ (B, z))
  have hF : F.base = CommAlgCat.ofHom (Algebra.TensorProduct.map (AlgHom.id k R) f.1.hom.hom) := rfl
  obtain ⟨c, hc, hFc⟩ := exists_hom_comp_eq F (CategoryTheory.inv μ ≫ L) (𝟙 _) <| by
    refine (Category.comp_id _).trans (hF.trans ?_)
    exact ((congrArg (· ≫ L.base) hμ).trans ((Category.id_comp _).trans hL)).symm
  refine ⟨Q, C, CategoryTheory.inv μ, CategoryTheory.inv μ ≫ μ₂, c, hμ,
    (congrArg (· ≫ μ₂.base) hμ).trans (Category.id_comp _), hc, hFc, ?_⟩
  rw [Category.assoc, IsIso.eq_inv_comp]
  have e₀ : ∀ a, c.map.toAlgHom (F.map.toAlgHom (μ.map.toAlgHom a)) = G.toAlgHom a := by
    intro a
    have key : μ ≫ F ≫ c = L := by rw [hFc, IsIso.hom_inv_id_assoc]
    exact DFunLike.congr_fun (congrArg (fun m => m.map.toAlgHom) key) a
  refine LocallyTrivialTorsor.Hom.ext ?_ (AlgHom.ext fun a => ?_)
  · exact (Category.id_comp _).trans (((congrArg (_ ≫ ·) hc).trans (Category.comp_id _)).trans
      (((rfl : ((connectionTorsors k H X).map ((𝟙 B, f') : (B, x₀) ⟶ (B, z))).base =
        CommAlgCat.ofHom (Algebra.TensorProduct.map (AlgHom.id k R) f'.1.hom.hom))).trans
          (hL'.symm.trans (Category.id_comp _).symm)))
  · change c.map.toAlgHom ((legHom B f').toAlgHom (φ₀.toAlgHom a)) = G'.toAlgHom (φ.toAlgHom a)
    rw [legHom_apply hs hs' hδA hCA, hG, h δA hδA hCA]
    refine (map_add c.map.toAlgHom _ _).trans (congrArg₂ (· + ·) (e₀ a) ?_)
    refine (map_mul c.map.toAlgHom _ _).trans (congrArg₂ (· * ·) ?_ (e₀ (δ a)))
    refine (c.map.map_algebraMap _).trans ?_
    exact congrArg (fun ψ : pointValues z R ⟶ pointValues z R =>
      algebraMap (pointValues z R) Tz.A (ψ.hom (dualEps R s))) hc

end LanglandsSpectral

end
