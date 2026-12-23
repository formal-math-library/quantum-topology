import Canon.Lemmas.LanglandsStatement.LocalSystems.FieldPoints.NaturalFamilies

/-!
# Maps given by natural families commute with the transports

Two points with constant parameter that are close in a chart factor through the algebra of finite
type that they generate, which is a classical point with two maps from that of the chart.
Naturality of a family along these maps says that its map of bundles commutes with the
transports, hence with the connections. Every classical point maps locally to one that receives a
map from a chart, so the family is that of this map at all of them.

## Main results

* `LanglandsStatement.IsNaturalFamily.map_transport`
* `LanglandsStatement.IsNaturalFamily.exists_hom`: a natural family is that of a map of bundles
  with connection at every classical point.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits AlgebraicGeometry Opposite
open ClassicalLanglands DerivedGeometry DeRhamCrystal
open AlgebraicGeometry.Scheme.diagonalNeighbourhood (firstOver firstFst firstSnd)
open scoped TensorProduct

namespace AlgebraicGeometry

variable {k : Type u} [CommRing k] {T : Type u} [CommRing T] [Algebra k T]
  {X : Over (Spec (CommRingCat.of k))}

/-- Close points have the same image. -/
theorem IsClose.left_apply {a b : (Spec (.of T)).asOver (Spec (.of k)) ⟶ X} (h : IsClose a b)
    (p : PrimeSpectrum T) : a.left p = b.left p := by
  obtain ⟨q, hq⟩ : p ∈ Set.range (PrimeSpectrum.comap (Ideal.Quotient.mk (nilradical T))) := by
    rw [range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective, Ideal.mk_ker]
    exact (PrimeSpectrum.mem_zeroLocus _ _).2 (nilradical_le_prime p.asIdeal)
  rw [← hq]
  exact congrArg (fun m : (Spec (.of (T ⧸ nilradical T))).asOver (Spec (.of k)) ⟶ X => m.left q) h

/-- Two points of an open chart are close when their maps of algebras differ by nilpotents. -/
theorem IsClose.isNilClose {S : Type u} [CommRing S] [Algebra k S]
    {j : (Spec (.of S)).asOver (Spec (.of k)) ⟶ X} [IsOpenImmersion j.left] {f g : S →ₐ[k] T}
    (h : IsClose (algHomEquivSpec f ≫ j) (algHomEquivSpec g ≫ j)) : IsNilClose f g := by
  have : Mono j := (Over.forget _).mono_of_mono_map (inferInstanceAs (Mono j.left))
  unfold IsClose at h
  rw [← Category.assoc, ← Category.assoc, cancel_mono] at h
  exact isClose_algHomEquivSpec_iff.1 h

/-- An equation of values of points passes to composed points. -/
theorem spec_comp_value_eq {T' B C : Type u} [CommRing T'] [Algebra k T'] [CommRing B] [Algebra k B]
    [CommRing C] [Algebra k C] {Q P : Over (Spec (CommRingCat.of k))} {a : B →ₐ[k] T}
    {θ : C →ₐ[k] B} {loc : T →ₐ[k] T'} {p : (Spec (.of C)).asOver (Spec (.of k)) ⟶ P}
    {q : (Spec (.of B)).asOver (Spec (.of k)) ⟶ Q} {n : Q ⟶ P}
    (h : (algHomEquivSpec (loc.comp a) ≫ q) ≫ n = algHomEquivSpec ((loc.comp a).comp θ) ≫ p) :
    algHomEquivSpec loc ≫ algHomEquivSpec (a.comp θ) ≫ p =
      algHomEquivSpec loc ≫ (algHomEquivSpec a ≫ q) ≫ n := by
  simpa only [algHomEquivSpec_comp_assoc, Category.assoc] using h.symm

/-- Values that agree near every prime agree. -/
theorem spec_comp_eq_of_away {B C : Type u} [CommRing B] [Algebra k B] [CommRing C] [Algebra k C]
    {Q P : Over (Spec (CommRingCat.of k))} {θ : C →ₐ[k] B}
    {p : (Spec (.of C)).asOver (Spec (.of k)) ⟶ P} {q : (Spec (.of B)).asOver (Spec (.of k)) ⟶ Q}
    {n : Q ⟶ P}
    (h : ∀ 𝔭 : PrimeSpectrum B, ∃ r : B, r ∉ 𝔭.asIdeal ∧
      algHomEquivSpec (IsScalarTower.toAlgHom k B (Localization.Away r)) ≫
          algHomEquivSpec ((AlgHom.id k B).comp θ) ≫ p =
        algHomEquivSpec (IsScalarTower.toAlgHom k B (Localization.Away r)) ≫
          (algHomEquivSpec (AlgHom.id k B) ≫ q) ≫ n) :
    algHomEquivSpec θ ≫ p = q ≫ n := by
  refine hom_ext_away fun 𝔭 => (h 𝔭).imp fun r hr => ⟨hr.1, ?_⟩
  simpa using hr.2

end AlgebraicGeometry

namespace Algebra.TensorProduct

variable {k R S S' T : Type u} [CommRing k] [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]
  [CommRing S'] [Algebra k S'] [CommRing T] [Algebra k T]

/-- Precomposing a map out of a tensor product on the second factor. -/
theorem lift_comp_map_id (σ : R →ₐ[k] T) (ι : S' →ₐ[k] T) (e : S →ₐ[k] S') :
    (Algebra.TensorProduct.lift σ ι fun _ _ => .all _ _).comp
        (Algebra.TensorProduct.map (AlgHom.id k R) e) =
      Algebra.TensorProduct.lift σ (ι.comp e) fun _ _ => .all _ _ :=
  Algebra.TensorProduct.ext' fun r s => by simp

end Algebra.TensorProduct

namespace AlgebraicGeometry.SchemeTorsor

variable {k : Type u} [CommRing k] {G Y Y' N N' : Over (Spec (CommRingCat.of k))} [GrpObj G]
  {P : SchemeTorsor G Y} {Q : SchemeTorsor G Y'}

/-- A map of torsors commutes with identifications if it commutes with carrying affine points along
them. -/
theorem MapOver.commutes_of_pointAlong {f : Y' ⟶ Y} (m : MapOver f Q P) {q₂ q₁ : N ⟶ Y}
    {r₂ r₁ : N' ⟶ Y'} {e' : Q.pullback r₂ ≅ Q.pullback r₁} {e : P.pullback q₂ ≅ P.pullback q₁}
    {g : N' ⟶ N} {w₂ : g ≫ q₂ = r₂ ≫ f} {w₁ : g ≫ q₁ = r₁ ≫ f}
    (h : ∀ (T : Type u) [CommRing T] [Algebra k T]
      (c : (Spec (.of T)).asOver (Spec (.of k)) ⟶ N')
      (p : (Spec (.of T)).asOver (Spec (.of k)) ⟶ Q.tot) (hp : p ≫ Q.proj = c ≫ r₂),
      pointAlong e' c p hp ≫ m.hom = pointAlong e (c ≫ g) (p ≫ m.hom)
        (by rw [Category.assoc, m.isPullback.w, reassoc_of% hp, Category.assoc, w₂])) :
    m.Commutes g w₂ w₁ e' e := by
  refine (P.isPullback_pullbackFst q₁).hom_ext ?_ ?_
  · refine hom_ext_affinePoints fun T _ _ q => ?_
    let c := q ≫ (Q.pullback r₂).proj
    let p := q ≫ Q.pullbackFst r₂
    have hp : p ≫ Q.proj = c ≫ r₂ := by simp [p, c, pullbackFst_proj]
    have hl : (Q.isPullback_pullbackFst r₂).lift p c hp = q := by
      apply (Q.isPullback_pullbackFst r₂).hom_ext <;> simp [p, c]
    have hl' : (P.isPullback_pullbackFst q₂).lift (p ≫ m.hom) (c ≫ g)
        ((Category.assoc _ _ _).trans ((congrArg (p ≫ ·) m.isPullback.w).trans
          (((Category.assoc _ _ _).symm.trans (congrArg (· ≫ f) hp)).trans
            ((Category.assoc _ _ _).trans ((congrArg (c ≫ ·) w₂.symm).trans
              (Category.assoc _ _ _).symm))))) =
        q ≫ (m.pulledBack r₂ q₂ g w₂).hom := by
      apply (P.isPullback_pullbackFst q₂).hom_ext <;> simp [p, c]
    have key := h T c p hp
    simp only [pointAlong, hl, hl', Category.assoc] at key
    simpa using key
  · simp

end AlgebraicGeometry.SchemeTorsor

namespace DeRhamCrystal

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {R : CommAlgCat.{u} k}
  {X : Over (Spec (CommRingCat.of k))}
  {P : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) (X ⊗ parameters R)}
  {S S' : Type u} [CommRing S] [Algebra k S] [CommRing S'] [Algebra k S']
  {j : (Spec (.of S)).asOver (Spec (.of k)) ⟶ X ⊗ parameters R}
  {j' : (Spec (.of S')).asOver (Spec (.of k)) ⟶ X ⊗ parameters R}
  {τ : Transport P.proj fun T _ _ a b => IsParameterClose T a b}

/-- Points along a transported map are transports. -/
theorem IsTransported.map_point {g : parameters R ⟶ parameters R}
    {m : SchemeTorsor.MapOver (X ◁ g) P P} (hm : m.hom = 𝟙 _)
    {r : SchemeTorsor.AffineRestriction P j} {r' : SchemeTorsor.AffineRestriction P j'}
    {ψ : S →ₐ[k] S'} {φ : HopfAlgebra.AffineTorsor.Hom ψ r.torsor r'.torsor}
    (hφ : IsTransported τ m r r' φ) (hc : IsParameterClose S' (j' ≫ X ◁ g) (algHomEquivSpec ψ ≫ j))
    {T : Type u} [CommRing T] [Algebra k T] (ω : r'.torsor.A →ₐ[k] T)
    {b : (Spec (.of T)).asOver (Spec (.of k)) ⟶ X ⊗ parameters R}
    (hb : b = algHomEquivSpec ((ω.comp (IsScalarTower.toAlgHom k S' r'.torsor.A)).comp ψ) ≫ j)
    (h : IsParameterClose T ((algHomEquivSpec ω ≫ r'.point) ≫ P.proj) b) :
    τ.map (algHomEquivSpec ω ≫ r'.point) b h = algHomEquivSpec (ω.comp φ.toAlgHom) ≫ r.point := by
  have h₀ := isParameterClose_point (m := m) hc r'
  have e₁ : algHomEquivSpec ω ≫ r'.point ≫ m.hom = algHomEquivSpec ω ≫ r'.point := by
    rw [hm, Category.comp_id]
  have e₂ : algHomEquivSpec ω ≫ algHomEquivSpec (IsScalarTower.toAlgHom k S' r'.torsor.A) ≫
      algHomEquivSpec ψ ≫ j = b := by
    rw [hb, algHomEquivSpec_comp_assoc, algHomEquivSpec_comp_assoc]
  rw [algHomEquivSpec_comp_assoc, hφ h₀, τ.comp_map ω _ _ h₀ (by rwa [e₁, e₂])]
  exact (τ.map_congr e₁ e₂).symm

/-- Transport to a given point is injective on the points over each point. -/
theorem Transport.eq_of_map_eq {T : Type u} [CommRing T] [Algebra k T]
    {p q : (Spec (.of T)).asOver (Spec (.of k)) ⟶ P.tot}
    {b : (Spec (.of T)).asOver (Spec (.of k)) ⟶ X ⊗ parameters R} {h h'}
    (hpq : p ≫ P.proj = q ≫ P.proj) (e : τ.map p b h = τ.map q b h') : p = q := by
  have key : ∀ (w : (Spec (.of T)).asOver (Spec (.of k)) ⟶ P.tot) (h), ∀ hw,
      τ.map (τ.map w b h) (w ≫ P.proj) hw = w :=
    fun w h hw => (τ.map_map w b _ h hw (.refl _)).trans (τ.map_self w (.refl _))
  have hp : IsParameterClose T (τ.map p b h ≫ P.proj) (p ≫ P.proj) := by
    rw [τ.map_proj]
    exact h.symm
  have hq : IsParameterClose T (τ.map q b h' ≫ P.proj) (q ≫ P.proj) := by
    rw [τ.map_proj]
    exact h'.symm
  exact (key p h hp).symm.trans ((τ.map_congr e hpq (h' := hq)).trans (key q h' hq))

/-- A point over the image of one point of a map comes along the transported map. -/
theorem IsTransported.exists_point {g : parameters R ⟶ parameters R}
    {m : SchemeTorsor.MapOver (X ◁ g) P P} (hm : m.hom = 𝟙 _)
    {r : SchemeTorsor.AffineRestriction P j} {r' : SchemeTorsor.AffineRestriction P j'}
    {ψ₀ : S →ₐ[k] S'} {φ : HopfAlgebra.AffineTorsor.Hom ψ₀ r.torsor r'.torsor}
    (hφ : IsTransported τ m r r' φ)
    (hc : IsParameterClose S' (j' ≫ X ◁ g) (algHomEquivSpec ψ₀ ≫ j))
    (hj : IsParameterClose S' j' (algHomEquivSpec ψ₀ ≫ j)) {T : Type u} [CommRing T] [Algebra k T]
    (ω : r.torsor.A →ₐ[k] T) (ψ : S' →ₐ[k] T)
    (hψ : ω.comp (IsScalarTower.toAlgHom k S r.torsor.A) = ψ.comp ψ₀) :
    ∃ ω' : r'.torsor.A →ₐ[k] T, ω'.comp (IsScalarTower.toAlgHom k S' r'.torsor.A) = ψ ∧
      ω'.comp φ.toAlgHom = ω := by
  let p := algHomEquivSpec ω ≫ r.point
  have hproj : p ≫ P.proj = algHomEquivSpec ψ ≫ algHomEquivSpec ψ₀ ≫ j := by
    rw [Category.assoc, r.point_proj, ← algHomEquivSpec_comp_assoc, hψ,
      algHomEquivSpec_comp_assoc]
  have h₁ : IsParameterClose T (p ≫ P.proj) (algHomEquivSpec ψ ≫ j') := by
    rw [hproj]
    exact (hj.comp ψ).symm
  let p₁ := τ.map p (algHomEquivSpec ψ ≫ j') h₁
  have hp₁ : p₁ ≫ P.proj = algHomEquivSpec ψ ≫ j' := τ.map_proj _ _ _
  obtain ⟨ω', hω', hω'ψ⟩ := r'.exists_point_eq p₁ hp₁.symm
  refine ⟨ω', hω'ψ, r.point_ext ?_ ?_⟩
  · have h₂ : IsParameterClose T (p₁ ≫ P.proj) (p ≫ P.proj) := by
      rw [hp₁]
      exact h₁.symm
    refine (hφ.map_point hm hc ω' (b := p ≫ P.proj)
      (by rw [hproj, hω'ψ, ← algHomEquivSpec_comp_assoc]) (by rwa [hω'])).symm.trans ?_
    exact (τ.map_congr hω' rfl (h' := h₂)).trans
      ((τ.map_map p _ _ h₁ h₂ (.refl _)).trans (τ.map_self p (.refl _)))
  · rw [hψ, ← hω'ψ]
    exact AlgHom.ext fun s => congrArg ω' (φ.map_algebraMap s)

end DeRhamCrystal

namespace LanglandsStatement

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom] [SmoothOfRelativeDimension 1 X.hom]
  {A A' : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k)))}
  {g : A.toBunPoint.algebra ⟶ A'.toBunPoint.algebra}
  {θ : ∀ x : ReductionPoint X, HopfAlgebra.AffineTorsor.Hom
      (Algebra.TensorProduct.map g.hom (AlgHom.id k x.1.obj))
      (pointRestriction A x).torsor (pointRestriction A' x).torsor}
  {T : Type u} [CommRing T] [Algebra k T]

variable (A) in
/-- Points along the torsor map of an endomorphism of points are transports. -/
theorem map_transportedMap_point {x y : ReductionPoint X} (f : x ⟶ y)
    (ω : (pointRestriction A y).torsor.A →ₐ[k] T)
    {b : (Spec (.of T)).asOver (Spec (.of k)) ⟶ X ⊗ parameters A.toBunPoint.algebra}
    (hb : b = algHomEquivSpec
      ((ω.comp (IsScalarTower.toAlgHom k _ (pointRestriction A y).torsor.A)).comp
        (Algebra.TensorProduct.map (AlgHom.id k A.toBunPoint.algebra) f.1.hom.hom)) ≫
      parameterLift x A.toBunPoint.algebra)
    (h : IsParameterClose T
      ((algHomEquivSpec ω ≫ (pointRestriction A y).point) ≫ A.toBunPoint.torsor.proj) b) :
    (connectionTransport A).map (algHomEquivSpec ω ≫ (pointRestriction A y).point) b h =
      algHomEquivSpec (ω.comp (transportedMap (𝟙 A) f).toAlgHom) ≫
        (pointRestriction A x).point := by
  exact (isTransported_transportedMap (𝟙 A) f).map_point rfl
    (isParameterClose_parameterLift A.toBunPoint.algebra (𝟙 A : A ⟶ A).toBunHom.map f) ω hb h

omit [CharZero k] in
/-- Lifts of points connected by a map are close with constant parameter. -/
theorem isParameterClose_map_parameterLift (R : CommAlgCat.{u} k) {x y : ReductionPoint X}
    (e : x ⟶ y) :
    IsParameterClose (pointValues y R) (parameterLift y R)
      (algHomEquivSpec (Algebra.TensorProduct.map (AlgHom.id k R) e.1.hom.hom) ≫
        parameterLift x R) := by
  have h₀ : parameterLift y R ≫ X ◁ (algSpec (CommRingCat.of k)).map (𝟙 R : R ⟶ R).op =
      parameterLift y R :=
    (congrArg (parameterLift y R ≫ ·) ((congrArg (X ◁ ·)
      ((algSpec (CommRingCat.of k)).map_id _)).trans (MonoidalCategory.whiskerLeft_id _ _))).trans
        (Category.comp_id _)
  exact Eq.subst (motive := fun z => IsParameterClose (pointValues y R) z _) h₀
    (isParameterClose_parameterLift R (𝟙 R) e)

omit [CharZero k] in
/-- **Two close points of a chart factor through a classical point with two maps from it.** -/
theorem IsChartPoint.exists_pair {x : ReductionPoint X} (hx : IsChartPoint x)
    {β₀ β : x.1.obj →ₐ[k] T}
    (h : IsClose (algHomEquivSpec β₀ ≫ pointLift x) (algHomEquivSpec β ≫ pointLift x)) :
    ∃ (y : ReductionPoint X) (ι : y.1.obj →ₐ[k] T) (f₀ f : x ⟶ y),
      ι.comp f₀.1.hom.hom = β₀ ∧ ι.comp f.1.hom.hom = β := by
  have := hx.2
  have : Algebra.FiniteType k x.1.obj := x.1.property
  have : Algebra.FiniteType k (x.1.obj ⊗[k] x.1.obj) :=
    Algebra.FiniteType.trans (S := x.1.obj) inferInstance inferInstance
  let μ : x.1.obj ⊗[k] x.1.obj →ₐ[k] T :=
    Algebra.TensorProduct.lift β₀ β fun _ _ => .all _ _
  have : Algebra.FiniteType k μ.range :=
    Algebra.FiniteType.of_surjective μ.rangeRestrict μ.rangeRestrict_surjective
  let γ₀ : x.1.obj →ₐ[k] μ.range :=
    μ.rangeRestrict.comp Algebra.TensorProduct.includeLeft
  let γ : x.1.obj →ₐ[k] μ.range :=
    μ.rangeRestrict.comp Algebra.TensorProduct.includeRight
  have hγ₀ : μ.range.val.comp γ₀ = β₀ := AlgHom.ext fun s => by simp [γ₀, μ]
  have hγ : μ.range.val.comp γ = β := AlgHom.ext fun s => by simp [γ, μ]
  have hclose : IsClose (algHomEquivSpec γ₀ ≫ pointLift x) (algHomEquivSpec γ ≫ pointLift x) := by
    refine (isClose_algHomEquivSpec_iff.2 fun s => ?_).comp_right (pointLift x)
    have hs : IsNilpotent (μ.range.val (γ s - γ₀ s)) := by
      rw [map_sub]
      simpa [← hγ, ← hγ₀] using h.isNilClose s
    exact (IsNilpotent.map_iff Subtype.val_injective).1 hs
  let a : parameters (CommAlgCat.of k μ.range) ⟶ X := algHomEquivSpec γ₀ ≫ pointLift x
  obtain ⟨f₀, hf₀⟩ := exists_hom_of_comp_eq (x' := chartPoint μ.range a)
    (reductionInclusion_pointLift x) (a' := a) rfl γ₀ rfl
  obtain ⟨f, hf⟩ := exists_hom_of_comp_eq (x' := chartPoint μ.range a)
    (reductionInclusion_pointLift x) (a' := algHomEquivSpec γ ≫ pointLift x) hclose.symm γ rfl
  exact ⟨chartPoint μ.range a, μ.range.val, f₀, f, hf₀.symm ▸ hγ₀, hf.symm ▸ hγ⟩

variable (hθ : IsNaturalFamily g θ)
  (n : SchemeTorsor.MapOver (X ◁ (algSpec (CommRingCat.of k)).map g.op) A'.toBunPoint.torsor
    A.toBunPoint.torsor)
  (hn : ∀ x : ReductionPoint X, IsChartPoint x → (pointRestriction A' x).point ≫ n.hom =
    algHomEquivSpec (θ x).toAlgHom ≫ (pointRestriction A x).point)

include hθ in
/-- Values are transported to values. -/
theorem IsNaturalFamily.map_value {x y : ReductionPoint X} (e : x ⟶ y)
    (ω : (pointRestriction A' y).torsor.A →ₐ[k] T)
    {b : (Spec (.of T)).asOver (Spec (.of k)) ⟶ X ⊗ parameters A'.toBunPoint.algebra}
    (hb : b = algHomEquivSpec
      ((ω.comp (IsScalarTower.toAlgHom k _ (pointRestriction A' y).torsor.A)).comp
        (Algebra.TensorProduct.map (AlgHom.id k A'.toBunPoint.algebra) e.1.hom.hom)) ≫
      parameterLift x A'.toBunPoint.algebra)
    (k₂ : IsParameterClose T ((algHomEquivSpec (ω.comp (θ y).toAlgHom) ≫
      (pointRestriction A y).point) ≫ A.toBunPoint.torsor.proj)
      (b ≫ X ◁ (algSpec (CommRingCat.of k)).map g.op)) :
    (connectionTransport A).map (algHomEquivSpec (ω.comp (θ y).toAlgHom) ≫
        (pointRestriction A y).point) (b ≫ X ◁ (algSpec (CommRingCat.of k)).map g.op) k₂ =
      algHomEquivSpec (ω.comp (transportedMap (𝟙 A') e).toAlgHom) ≫
        algHomEquivSpec (θ x).toAlgHom ≫ (pointRestriction A x).point := by
  rw [map_transportedMap_point A e _ ?_ k₂, ← algHomEquivSpec_comp_assoc, AlgHom.comp_assoc,
    AlgHom.comp_assoc, hθ e]
  refine (congrArg (· ≫ _) hb).trans ((Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) (lift_tensor_whiskerLeft (AlgHom.id k x.1.obj) g.hom
      ((congrArg (· ≫ pointLift x) algHomEquivSpec_id).trans (Category.id_comp _)))).trans
        ((algHomEquivSpec_comp_assoc _ _ _).symm.trans ?_)))
  refine congrArg (algHomEquivSpec · ≫ parameterLift x _) ?_
  refine Algebra.TensorProduct.ext' fun r s => ?_
  simp [(θ y).map_algebraMap]

include hθ in
/-- The map takes transports along a map of points to those of the values of the family. -/
theorem IsNaturalFamily.map_transport_point {x y : ReductionPoint X}
    (hx : (pointRestriction A' x).point ≫ n.hom =
      algHomEquivSpec (θ x).toAlgHom ≫ (pointRestriction A x).point)
    (e : x ⟶ y) (ω : (pointRestriction A' y).torsor.A →ₐ[k] T)
    {b : (Spec (.of T)).asOver (Spec (.of k)) ⟶ X ⊗ parameters A'.toBunPoint.algebra}
    (hb : b = algHomEquivSpec
      ((ω.comp (IsScalarTower.toAlgHom k _ (pointRestriction A' y).torsor.A)).comp
        (Algebra.TensorProduct.map (AlgHom.id k A'.toBunPoint.algebra) e.1.hom.hom)) ≫
      parameterLift x A'.toBunPoint.algebra)
    (k₁ : IsParameterClose T
      ((algHomEquivSpec ω ≫ (pointRestriction A' y).point) ≫ A'.toBunPoint.torsor.proj) b)
    (k₂ : IsParameterClose T ((algHomEquivSpec (ω.comp (θ y).toAlgHom) ≫
      (pointRestriction A y).point) ≫ A.toBunPoint.torsor.proj)
      (b ≫ X ◁ (algSpec (CommRingCat.of k)).map g.op)) :
    (connectionTransport A').map (algHomEquivSpec ω ≫ (pointRestriction A' y).point) b k₁ ≫ n.hom =
      (connectionTransport A).map (algHomEquivSpec (ω.comp (θ y).toAlgHom) ≫
        (pointRestriction A y).point) (b ≫ X ◁ (algSpec (CommRingCat.of k)).map g.op) k₂ := by
  rw [map_transportedMap_point A' e ω hb k₁, hθ.map_value e ω hb k₂, Category.assoc, hx]

include hθ hn in
/-- **At a pair in one chart the map commutes with the transports.** -/
theorem IsNaturalFamily.map_transport_chart {x : ReductionPoint X} (hx : IsChartPoint x)
    (p : (Spec (.of T)).asOver (Spec (.of k)) ⟶ A'.toBunPoint.torsor.tot)
    (b : (Spec (.of T)).asOver (Spec (.of k)) ⟶ X ⊗ parameters A'.toBunPoint.algebra)
    (h : IsParameterClose T (p ≫ A'.toBunPoint.torsor.proj) b)
    (σ : A'.toBunPoint.algebra →ₐ[k] T) (β₀ β : x.1.obj →ₐ[k] T)
    (h₀ : algHomEquivSpec (Algebra.TensorProduct.lift σ β₀ fun _ _ => .all _ _) ≫
      parameterLift x A'.toBunPoint.algebra = p ≫ A'.toBunPoint.torsor.proj)
    (h₁ : algHomEquivSpec (Algebra.TensorProduct.lift σ β fun _ _ => .all _ _) ≫
      parameterLift x A'.toBunPoint.algebra = b) (h') :
    (connectionTransport A).map (p ≫ n.hom) (b ≫ X ◁ (algSpec (CommRingCat.of k)).map g.op) h' =
      (connectionTransport A').map p b h ≫ n.hom := by
  let j := parameterLift x A'.toBunPoint.algebra
  have hfst : ∀ β : x.1.obj →ₐ[k] T,
      (algHomEquivSpec (Algebra.TensorProduct.lift σ β fun _ _ => .all _ _) ≫ j) ≫ fst _ _ =
        algHomEquivSpec β ≫ pointLift x := fun β =>
    (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (lift_fst _ _)).trans
      ((algHomEquivSpec_comp_assoc _ _ _).symm.trans (congrArg (algHomEquivSpec · ≫ pointLift x)
        (Algebra.TensorProduct.lift_comp_includeRight σ β fun _ _ => .all _ _))))
  obtain ⟨y, ι, f₀, f, hf₀, hf⟩ := hx.exists_pair (β₀ := β₀) (β := β) (by
    rw [← hfst β₀, ← hfst β, h₀, h₁]
    exact h.1)
  let ψ : A'.toBunPoint.algebra ⊗[k] y.1.obj →ₐ[k] T :=
    Algebra.TensorProduct.lift σ ι fun _ _ => .all _ _
  have hψ : ∀ (e : x ⟶ y) (β : x.1.obj →ₐ[k] T), ι.comp e.1.hom.hom = β →
      ψ.comp (Algebra.TensorProduct.map (AlgHom.id k A'.toBunPoint.algebra) e.1.hom.hom) =
        Algebra.TensorProduct.lift σ β fun _ _ => .all _ _ := by
    rintro e _ rfl
    exact Algebra.TensorProduct.lift_comp_map_id σ ι e.1.hom.hom
  -- the point over the generated algebra
  let c := algHomEquivSpec ψ ≫ parameterLift y A'.toBunPoint.algebra
  have hc : ∀ (e : x ⟶ y) (β : x.1.obj →ₐ[k] T), ι.comp e.1.hom.hom = β →
      IsParameterClose T c
        (algHomEquivSpec (Algebra.TensorProduct.lift σ β fun _ _ => .all _ _) ≫ j) := by
    intro e β he
    rw [← hψ e β he, algHomEquivSpec_comp_assoc]
    exact (isParameterClose_map_parameterLift _ e).comp ψ
  have hpc : IsParameterClose T (p ≫ A'.toBunPoint.torsor.proj) c :=
    (h₀ ▸ hc f₀ β₀ hf₀ : IsParameterClose T c (p ≫ A'.toBunPoint.torsor.proj)).symm
  let σ' := connectionTransport A'
  let p₁ := σ'.map p c hpc
  obtain ⟨ω, hω, hωψ⟩ := (pointRestriction A' y).exists_point_eq p₁ (σ'.map_proj p c hpc).symm
  -- the values at the two points
  have key : ∀ (e : x ⟶ y) (β : x.1.obj →ₐ[k] T) (b' : _ ⟶ X ⊗ parameters A'.toBunPoint.algebra),
      ι.comp e.1.hom.hom = β →
      algHomEquivSpec (Algebra.TensorProduct.lift σ β fun _ _ => .all _ _) ≫ j = b' →
      ∀ k₁ k₂, σ'.map p₁ b' k₁ ≫ n.hom = (connectionTransport A).map
        (algHomEquivSpec (ω.comp (θ y).toAlgHom) ≫ (pointRestriction A y).point)
        (b' ≫ X ◁ (algSpec (CommRingCat.of k)).map g.op) k₂ := by
    intro e β b' he hb' k₁ k₂
    exact ((congrArg (· ≫ n.hom) (σ'.map_congr hω.symm rfl (h := k₁)
      (h' := hω.symm ▸ k₁))).trans (hθ.map_transport_point n (hn x hx) e ω
        (hb'.symm.trans (congrArg (algHomEquivSpec · ≫ j)
          ((hψ e β he).symm.trans (congrArg (fun u : _ →ₐ[k] T => u.comp _) hωψ.symm))))
        (hω.symm ▸ k₁) k₂))
  have hval : ∀ b', IsParameterClose T (p₁ ≫ A'.toBunPoint.torsor.proj) b' →
      IsParameterClose T ((algHomEquivSpec (ω.comp (θ y).toAlgHom) ≫
          (pointRestriction A y).point) ≫ A.toBunPoint.torsor.proj)
        (b' ≫ X ◁ (algSpec (CommRingCat.of k)).map g.op) := by
    intro b' hb'
    have e : (algHomEquivSpec (ω.comp (θ y).toAlgHom) ≫ (pointRestriction A y).point) ≫
        A.toBunPoint.torsor.proj = (p₁ ≫ n.hom) ≫ A.toBunPoint.torsor.proj := by
      rw [Category.assoc, algHomEquivSpec_comp_assoc, Category.assoc p₁, n.isPullback.w, ← hω,
        Category.assoc]
      exact congrArg (algHomEquivSpec ω ≫ ·) ((pointRestriction A y).point_proj_map
        (pointRestriction A' y) (θ y) (lift_tensor_whiskerLeft (AlgHom.id k y.1.obj) g.hom
          ((congrArg (· ≫ pointLift y) algHomEquivSpec_id).trans (Category.id_comp _))))
    rw [e]
    exact hb'.map_mapOver n
  have h₁₀ : IsParameterClose T (p₁ ≫ A'.toBunPoint.torsor.proj)
      (p ≫ A'.toBunPoint.torsor.proj) :=
    Eq.subst (motive := fun z => IsParameterClose T z _) (σ'.map_proj p c hpc).symm hpc.symm
  have h₁₁ : IsParameterClose T (p₁ ≫ A'.toBunPoint.torsor.proj) b := h₁₀.trans h
  have e₀ := key f₀ β₀ _ hf₀ h₀ h₁₀ (hval _ h₁₀)
  rw [(σ'.map_map p c _ hpc h₁₀ (.refl _)).trans (σ'.map_self p (.refl _))] at e₀
  have e₁ := key f β b hf h₁ h₁₁ (hval _ h₁₁)
  rw [σ'.map_map p c b hpc h₁₁ h] at e₁
  rw [e₁]
  exact ((connectionTransport A).map_congr e₀ rfl (h' := by
    rw [← e₀]; exact h')).trans ((connectionTransport A).map_map _ _ _ _ _ _)

include hθ hn in
/-- **The map commutes with the transports.** -/
theorem IsNaturalFamily.map_transport (p : (Spec (.of T)).asOver (Spec (.of k)) ⟶
      A'.toBunPoint.torsor.tot)
    (b : (Spec (.of T)).asOver (Spec (.of k)) ⟶ X ⊗ parameters A'.toBunPoint.algebra)
    (h : IsParameterClose T (p ≫ A'.toBunPoint.torsor.proj) b) (h') :
    (connectionTransport A).map (p ≫ n.hom) (b ≫ X ◁ (algSpec (CommRingCat.of k)).map g.op) h' =
      (connectionTransport A').map p b h ≫ n.hom := by
  refine hom_ext_away fun 𝔭 => ?_
  obtain ⟨x, hx, hp⟩ :=
    exists_isChartPoint (((p ≫ A'.toBunPoint.torsor.proj) ≫ fst _ _).left 𝔭)
  obtain ⟨r, hr, ψ, hψ⟩ := hx.exists_away_parameterLift _ 𝔭 hp
  refine ⟨r, hr, ?_⟩
  have := hx.2
  let φ := IsScalarTower.toAlgHom k T (Localization.Away r)
  let σ := ψ.comp Algebra.TensorProduct.includeLeft
  let β₀ := ψ.comp
    (Algebra.TensorProduct.includeRight : x.1.obj →ₐ[k] A'.toBunPoint.algebra ⊗[k] x.1.obj)
  have hfst : algHomEquivSpec β₀ ≫ pointLift x =
      (algHomEquivSpec φ ≫ p ≫ A'.toBunPoint.torsor.proj) ≫ fst _ _ :=
    (algHomEquivSpec_comp_assoc _ _ _).trans ((congrArg (algHomEquivSpec ψ ≫ ·)
      (lift_fst _ _).symm).trans ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ fst _ _) hψ)))
  obtain ⟨β, hβ⟩ := (h.comp φ).1.exists_comp_eq (pointLift x) ⟨β₀, hfst⟩
  have hσ : algHomEquivSpec σ = (algHomEquivSpec φ ≫ b) ≫ snd _ _ :=
    (algHomEquivSpec_comp _ _).trans ((congrArg (algHomEquivSpec ψ ≫ ·) (lift_snd _ _).symm).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ snd _ _) hψ).trans (h.comp φ).2)))
  have h₀ : algHomEquivSpec (Algebra.TensorProduct.lift σ β₀ fun _ _ => .all _ _) ≫
      parameterLift x A'.toBunPoint.algebra =
        (algHomEquivSpec φ ≫ p) ≫ A'.toBunPoint.torsor.proj := by
    rw [show Algebra.TensorProduct.lift σ β₀ (fun _ _ => .all _ _) = ψ from
      Algebra.TensorProduct.ext (Algebra.TensorProduct.lift_comp_includeLeft _ _ _)
        (Algebra.TensorProduct.lift_comp_includeRight _ _ _), Category.assoc]
    exact hψ
  have h₁ : algHomEquivSpec (Algebra.TensorProduct.lift σ β fun _ _ => .all _ _) ≫
      parameterLift x A'.toBunPoint.algebra = algHomEquivSpec φ ≫ b :=
    CartesianMonoidalCategory.hom_ext _ _
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (lift_fst _ _)).trans
        ((algHomEquivSpec_comp_assoc _ _ _).symm.trans ((congrArg (algHomEquivSpec · ≫ pointLift x)
          (Algebra.TensorProduct.lift_comp_includeRight σ β fun _ _ => .all _ _)).trans hβ))))
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (lift_snd _ _)).trans
        ((algHomEquivSpec_comp _ _).symm.trans ((congrArg algHomEquivSpec
          (Algebra.TensorProduct.lift_comp_includeLeft σ β fun _ _ => .all _ _)).trans hσ))))
  have k₁ : IsParameterClose (Localization.Away r)
      ((algHomEquivSpec φ ≫ p) ≫ A'.toBunPoint.torsor.proj) (algHomEquivSpec φ ≫ b) := by
    rw [Category.assoc]
    exact h.comp φ
  have k₂ := k₁.map_mapOver n
  rw [(connectionTransport A).comp_map φ _ _ h' 
      (Eq.subst (motive := fun z => IsParameterClose _ z _) (Category.assoc _ _ _).symm
        (h'.comp φ)),
    reassoc_of% (connectionTransport A').comp_map φ p b h k₁,
    ← hθ.map_transport_chart n hn hx _ _ k₁ σ β₀ β h₀ h₁ k₂]
  exact (connectionTransport A).map_congr (Category.assoc _ _ _).symm (Category.assoc _ _ _).symm

include hθ hn in
/-- **The map respects the connections.** -/
theorem IsNaturalFamily.commutes :
    n.Commutes (firstOver X ◁ (algSpec (CommRingCat.of k)).map g.op)
      (whisker_exchange (firstSnd X) _) (whisker_exchange (firstFst X) _)
      A'.connection.iso A.connection.iso := by
  refine SchemeTorsor.MapOver.commutes_of_pointAlong n fun T _ _ c p hp => ?_
  have hc : IsParameterClose T (p ≫ A'.toBunPoint.torsor.proj) (c ≫ firstFst X ▷ _) :=
    Eq.subst (motive := fun z => IsParameterClose T z _) hp.symm (IsParameterClose.of_firstOver c)
  have key := hθ.map_transport n hn p (c ≫ firstFst X ▷ _) hc (hc.map_mapOver n)
  have e : (c ≫ firstFst X ▷ _) ≫ X ◁ (algSpec (CommRingCat.of k)).map g.op =
      (c ≫ firstOver X ◁ (algSpec (CommRingCat.of k)).map g.op) ≫ firstFst X ▷ _ :=
    (Category.assoc _ _ _).trans ((congrArg (c ≫ ·) (whisker_exchange (firstFst X) _).symm).trans
      (Category.assoc _ _ _).symm)
  exact (congrArg (· ≫ n.hom)
    (extendsConnection_connectionTransport A' c p hp hc).symm).trans (key.symm.trans
      (((connectionTransport A).map_congr rfl e (h' := e ▸ hc.map_mapOver n)).trans
        (extendsConnection_connectionTransport A _ _ _ _)))

omit [CharZero k] in
/-- Lifts of points connected by a map are close, also along the identity of parameters. -/
theorem isParameterClose_map_parameterLift_id (R : CommAlgCat.{u} k) {x y : ReductionPoint X}
    (e : x ⟶ y) :
    IsParameterClose (pointValues y R)
      (parameterLift y R ≫ X ◁ (algSpec (CommRingCat.of k)).map (𝟙 R : R ⟶ R).op)
      (algHomEquivSpec (Algebra.TensorProduct.map (AlgHom.id k R) e.1.hom.hom) ≫
        parameterLift x R) :=
  isParameterClose_parameterLift R (𝟙 R) e

/-- Points over the image of a point come along transported maps. -/
theorem exists_comp_transportedMap {y y' : ReductionPoint X} (f : y ⟶ y')
    (ω : (pointRestriction A' y).torsor.A →ₐ[k] T)
    (ψ : A'.toBunPoint.algebra ⊗[k] y'.1.obj →ₐ[k] T)
    (hψ : ω.comp (IsScalarTower.toAlgHom k _ (pointRestriction A' y).torsor.A) =
      ψ.comp (Algebra.TensorProduct.map (AlgHom.id k A'.toBunPoint.algebra) f.1.hom.hom)) :
    ∃ ω' : (pointRestriction A' y').torsor.A →ₐ[k] T,
      ω'.comp (IsScalarTower.toAlgHom k _ (pointRestriction A' y').torsor.A) = ψ ∧
        ω'.comp (transportedMap (𝟙 A') f).toAlgHom = ω :=
  (isTransported_transportedMap (𝟙 A') f).exists_point rfl
    (isParameterClose_map_parameterLift_id A'.toBunPoint.algebra f)
    (isParameterClose_map_parameterLift A'.toBunPoint.algebra f) ω ψ hψ

omit [CharZero k] in
/-- Points of a restriction are close to their images along a map of points. -/
theorem isParameterClose_point_map {x y : ReductionPoint X} (e : x ⟶ y)
    (ω : (pointRestriction A' y).torsor.A →ₐ[k] T) :
    IsParameterClose T
      ((algHomEquivSpec ω ≫ (pointRestriction A' y).point) ≫ A'.toBunPoint.torsor.proj)
      (algHomEquivSpec ((ω.comp (IsScalarTower.toAlgHom k _ (pointRestriction A' y).torsor.A)).comp
          (Algebra.TensorProduct.map (AlgHom.id k A'.toBunPoint.algebra) e.1.hom.hom)) ≫
        parameterLift x A'.toBunPoint.algebra) := by
  have h := (isParameterClose_map_parameterLift A'.toBunPoint.algebra e).comp
    (ω.comp (IsScalarTower.toAlgHom k (pointValues y A'.toBunPoint.algebra)
      (pointRestriction A' y).torsor.A))
  refine Eq.subst (motive := fun z => IsParameterClose T z _) ?_
    (Eq.subst (motive := fun z => IsParameterClose T _ z)
      (algHomEquivSpec_comp_assoc _ _ _).symm h)
  exact (algHomEquivSpec_comp_assoc _ _ _).trans ((congrArg (algHomEquivSpec ω ≫ ·)
    (pointRestriction A' y).point_proj.symm).trans (Category.assoc _ _ _).symm)

omit [CharZero k] in
/-- Values of the family lie over the map of parameters. -/
theorem value_proj (θ : ∀ x : ReductionPoint X, HopfAlgebra.AffineTorsor.Hom
      (Algebra.TensorProduct.map g.hom (AlgHom.id k x.1.obj))
      (pointRestriction A x).torsor (pointRestriction A' x).torsor)
    (n : SchemeTorsor.MapOver (X ◁ (algSpec (CommRingCat.of k)).map g.op) A'.toBunPoint.torsor
      A.toBunPoint.torsor) {y : ReductionPoint X}
    (ω : (pointRestriction A' y).torsor.A →ₐ[k] T) :
    ((algHomEquivSpec ω ≫ (pointRestriction A' y).point) ≫ n.hom) ≫ A.toBunPoint.torsor.proj =
      (algHomEquivSpec (ω.comp (θ y).toAlgHom) ≫ (pointRestriction A y).point) ≫
        A.toBunPoint.torsor.proj := by
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) n.isPullback.w).trans
    ((Category.assoc _ _ _).trans ?_))
  refine Eq.trans (congrArg (algHomEquivSpec ω ≫ ·) ?_)
    ((congrArg (· ≫ A.toBunPoint.torsor.proj) (algHomEquivSpec_comp_assoc _ _ _)).trans
      (Category.assoc _ _ _)).symm
  exact (((pointRestriction A y).point_proj_map (pointRestriction A' y) (θ y)
    (lift_tensor_whiskerLeft (AlgHom.id k y.1.obj) g.hom
      ((congrArg (· ≫ pointLift y) algHomEquivSpec_id).trans (Category.id_comp _)))).symm).trans
        (Category.assoc _ _ _).symm

include hθ hn in
/-- The family is that of the map at points with maps from charts. -/
theorem IsNaturalFamily.point_mapOver_of_hom {x y : ReductionPoint X} (hx : IsChartPoint x)
    (e : x ⟶ y) (ω : (pointRestriction A' y).torsor.A →ₐ[k] T) :
    (algHomEquivSpec ω ≫ (pointRestriction A' y).point) ≫ n.hom =
      algHomEquivSpec (ω.comp (θ y).toAlgHom) ≫ (pointRestriction A y).point := by
  have k₁ := isParameterClose_point_map (A' := A') e ω
  have k₃ := k₁.map_mapOver n
  have k₂ := Eq.subst (motive := fun z => IsParameterClose T z _) (value_proj θ n ω) k₃
  exact Transport.eq_of_map_eq (τ := connectionTransport A) (h := k₃) (h' := k₂)
    (value_proj θ n ω) ((hθ.map_transport n hn _ _ k₁ k₃).trans
      (hθ.map_transport_point n (hn x hx) e ω rfl k₁ k₂))

include hθ hn in
/-- The value at a point with a map to one that receives a map from a chart. -/
theorem IsNaturalFamily.value_point_of_hom {x y y' : ReductionPoint X} (hx : IsChartPoint x)
    (e : x ⟶ y') (f : y ⟶ y') (ω : (pointRestriction A' y).torsor.A →ₐ[k] T)
    (ψ : A'.toBunPoint.algebra ⊗[k] y'.1.obj →ₐ[k] T)
    (hψ : ω.comp (IsScalarTower.toAlgHom k _ (pointRestriction A' y).torsor.A) =
      ψ.comp (Algebra.TensorProduct.map (AlgHom.id k A'.toBunPoint.algebra) f.1.hom.hom)) :
    (algHomEquivSpec ω ≫ (pointRestriction A' y).point) ≫ n.hom =
      algHomEquivSpec (ω.comp (θ y).toAlgHom) ≫ (pointRestriction A y).point := by
  obtain ⟨ω', -, rfl⟩ := exists_comp_transportedMap f ω ψ hψ
  have k₁ := isParameterClose_point_map (A' := A') f ω'
  have k₃ := k₁.map_mapOver n
  have k₂ := Eq.subst (motive := fun z => IsParameterClose T z _) (value_proj θ n ω') k₃
  refine ((congrArg (· ≫ n.hom) (map_transportedMap_point A' f ω' rfl k₁).symm).trans
    ((hθ.map_transport n hn _ _ k₁ k₃).symm.trans (((connectionTransport A).map_congr
      (hθ.point_mapOver_of_hom n hn hx e ω') rfl (h' := k₂)).trans
        (hθ.map_value f ω' rfl k₂)))).trans ?_
  exact (algHomEquivSpec_comp_assoc _ _ _).symm

omit [CharZero k] in
/-- Near a prime, a point receives a map to a point with a map from a chart. -/
theorem exists_away_hom_chart (y : ReductionPoint X) (β : y.1.obj →ₐ[k] T) (𝔭 : PrimeSpectrum T) :
    ∃ r : T, r ∉ 𝔭.asIdeal ∧ ∃ (x y' : ReductionPoint X) (_ : IsChartPoint x) (_ : x ⟶ y')
      (f : y ⟶ y') (β' : y'.1.obj →ₐ[k] Localization.Away r),
      β'.comp f.1.hom.hom = (IsScalarTower.toAlgHom k T (Localization.Away r)).comp β := by
  obtain ⟨x, hx, hp⟩ := exists_isChartPoint ((pointLift y).left (𝔭.comap β.toRingHom))
  have := hx.2
  obtain ⟨r₀, hr₀, β₀, hβ₀⟩ := exists_away (pointLift x) (pointLift y) _ hp
  have : Algebra.FiniteType k y.1.obj := y.1.property
  have : Algebra.FiniteType k (Localization.Away r₀) :=
    Algebra.FiniteType.trans (S := y.1.obj) inferInstance
      (IsLocalization.finiteType_of_monoid_fg (Submonoid.powers r₀) _)
  let loc := IsScalarTower.toAlgHom k T (Localization.Away (β r₀))
  let β' : Localization.Away r₀ →ₐ[k] Localization.Away (β r₀) :=
    IsLocalization.liftAlgHom (M := Submonoid.powers r₀) (f := loc.comp β) (by
      rintro ⟨_, m, rfl⟩
      simpa [loc] using (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (β r₀))
        (β r₀)).pow m)
  have hβ' : β'.comp (IsScalarTower.toAlgHom k y.1.obj (Localization.Away r₀)) = loc.comp β :=
    AlgHom.ext fun s => IsLocalization.lift_eq _ s
  let j := algHomEquivSpec (IsScalarTower.toAlgHom k y.1.obj (Localization.Away r₀)) ≫ pointLift y
  obtain ⟨f, hf⟩ := exists_hom_of_comp_eq (x' := chartPoint (Localization.Away r₀) j)
    (reductionInclusion_pointLift y) (a' := j) rfl _ rfl
  obtain ⟨e, -⟩ := exists_hom_of_comp_eq (x' := chartPoint (Localization.Away r₀) j)
    (reductionInclusion_pointLift x) (a' := j) rfl β₀ hβ₀
  refine ⟨β r₀, hr₀, x, chartPoint (Localization.Away r₀) j, hx, e, f, β', ?_⟩
  rw [hf]
  exact hβ'

include hθ hn in
/-- The family is that of the map at the values of a point near a prime. -/
theorem IsNaturalFamily.point_mapOver_away (y : ReductionPoint X)
    (ω : (pointRestriction A' y).torsor.A →ₐ[k] T) (𝔭 : PrimeSpectrum T) :
    ∃ r : T, r ∉ 𝔭.asIdeal ∧
      algHomEquivSpec (IsScalarTower.toAlgHom k T (Localization.Away r)) ≫
          algHomEquivSpec (ω.comp (θ y).toAlgHom) ≫ (pointRestriction A y).point =
        algHomEquivSpec (IsScalarTower.toAlgHom k T (Localization.Away r)) ≫
          (algHomEquivSpec ω ≫ (pointRestriction A' y).point) ≫ n.hom := by
  let ι := IsScalarTower.toAlgHom k (pointValues y A'.toBunPoint.algebra)
    (pointRestriction A' y).torsor.A
  obtain ⟨r, hr, x, y', hx, e, f, β', hβ'⟩ := exists_away_hom_chart y ((ω.comp ι).comp
    (Algebra.TensorProduct.includeRight : y.1.obj →ₐ[k] A'.toBunPoint.algebra ⊗[k] y.1.obj)) 𝔭
  let loc := IsScalarTower.toAlgHom k T (Localization.Away r)
  let σ := ((loc.comp ω).comp ι).comp
    (Algebra.TensorProduct.includeLeft : A'.toBunPoint.algebra →ₐ[k] _)
  have hψ : (loc.comp ω).comp ι = (Algebra.TensorProduct.lift σ β' fun _ _ => .all _ _).comp
      (Algebra.TensorProduct.map (AlgHom.id k A'.toBunPoint.algebra) f.1.hom.hom) := by
    rw [Algebra.TensorProduct.lift_comp_map_id]
    refine Algebra.TensorProduct.ext (Algebra.TensorProduct.lift_comp_includeLeft _ _ _).symm ?_
    exact hβ'.symm.trans (Algebra.TensorProduct.lift_comp_includeRight _ _ _).symm
  refine ⟨r, hr, ?_⟩
  exact spec_comp_value_eq (a := ω) (θ := (θ y).toAlgHom) (loc := loc)
    (hθ.value_point_of_hom n hn hx e f (loc.comp ω) _ hψ)

include hθ hn in
/-- **The family is that of the map at every point.** -/
theorem IsNaturalFamily.point_mapOver (y : ReductionPoint X) :
    algHomEquivSpec (θ y).toAlgHom ≫ (pointRestriction A y).point =
      (pointRestriction A' y).point ≫ n.hom := by
  exact spec_comp_eq_of_away fun 𝔭 =>
    hθ.point_mapOver_away n hn y (AlgHom.id k (pointRestriction A' y).torsor.A) 𝔭

/-- A map of restrictions with the points of the map of bundles is the transported map. -/
theorem toAlgHom_transportedMap_eq
    (n : SchemeTorsor.MapOver (X ◁ (algSpec (CommRingCat.of k)).map g.op) A'.toBunPoint.torsor
      A.toBunPoint.torsor)
    (hc : n.Commutes (firstOver X ◁ (algSpec (CommRingCat.of k)).map g.op)
      (whisker_exchange (firstSnd X) _) (whisker_exchange (firstFst X) _)
      A'.connection.iso A.connection.iso) (x : ReductionPoint X)
    (φ : HopfAlgebra.AffineTorsor.Hom (Algebra.TensorProduct.map g.hom (AlgHom.id k x.1.obj))
      (pointRestriction A x).torsor (pointRestriction A' x).torsor)
    (h : algHomEquivSpec φ.toAlgHom ≫ (pointRestriction A x).point =
      (pointRestriction A' x).point ≫ n.hom) :
    (transportedMap (⟨⟨g, n⟩, hc⟩ : A ⟶ A') (𝟙 x)).toAlgHom = φ.toAlgHom :=
  (pointRestriction A x).point_ext
    ((point_transportedMap_of_comp_eq (⟨⟨g, n⟩, hc⟩ : A ⟶ A') (𝟙 x)
      ((congrArg (· ≫ pointLift x) algHomEquivSpec_id).trans (Category.id_comp _))).trans h.symm)
    (AlgHom.ext fun s =>
      ((transportedMap (⟨⟨g, n⟩, hc⟩ : A ⟶ A') (𝟙 x)).map_algebraMap s).trans
        (φ.map_algebraMap s).symm)

include hθ in
/-- **A natural family is that of a map of bundles with connection.** -/
theorem IsNaturalFamily.exists_hom :
    ∃ m : A ⟶ A', m.toBunHom.map = g ∧
      ∀ x : ReductionPoint X, (transportedMap m (𝟙 x)).toAlgHom = (θ x).toAlgHom := by
  obtain ⟨n, hn⟩ := hθ.exists_mapOver
  exact ⟨⟨⟨g, n⟩, hθ.commutes n hn⟩, rfl, fun x =>
    toAlgHom_transportedMap_eq n (hθ.commutes n hn) x (θ x) (hθ.point_mapOver n hn x)⟩

end LanglandsStatement

end
