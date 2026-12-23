import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.Torsors
import Canon.Lemmas.LanglandsStatement.LocalSystems.FieldPoints.ConnectionTorsors

/-!
# Torsors of a transport along a diagram of related points

Let a torsor on `Y` carry an equivariant transport along a relation of points. A diagram of algebras
with a point of `Y` over each, related along every arrow, gives a diagram of locally trivial
torsors: the inverse images along the points, and the transports as maps.

## Main definitions

* `DeRhamCrystal.IsTransportHom`: a map of restrictions is the transport.
* `DeRhamCrystal.transportedTorsors`: the diagram of torsors.

## Main results

* `DeRhamCrystal.existsUnique_isTransportHom`: the map at related points.
* `DeRhamCrystal.isTransportHom_arrowTransport`: the maps of the diagram are transports.
-/

noncomputable section

universe v u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits AlgebraicGeometry Opposite
open DerivedGeometry
open AlgebraicGeometry.SchemeTorsor (AffineRestriction)

namespace DeRhamCrystal

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  {Y : Over (Spec (CommRingCat.of k))}
  {P : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) Y}
  {Rel : ∀ (T : Type u) [CommRing T] [Algebra k T],
    ((Spec (.of T)).asOver (Spec (.of k)) ⟶ Y) →
      ((Spec (.of T)).asOver (Spec (.of k)) ⟶ Y) → Prop}
  (hRel : ∀ {T T' : Type u} [CommRing T] [Algebra k T] [CommRing T'] [Algebra k T'] {a b}
    (χ : T →ₐ[k] T'), Rel T a b → Rel T' (algHomEquivSpec χ ≫ a) (algHomEquivSpec χ ≫ b))
  (τ : Transport P.proj Rel)

section Hom

variable {S S' S'' : Type u} [CommRing S] [Algebra k S] [CommRing S'] [Algebra k S']
  [CommRing S''] [Algebra k S'']
  {j : (Spec (.of S)).asOver (Spec (.of k)) ⟶ Y} {j' : (Spec (.of S')).asOver (Spec (.of k)) ⟶ Y}
  {j'' : (Spec (.of S'')).asOver (Spec (.of k)) ⟶ Y}

/-- A map of restrictions over `ψ` is the transport on the universal point. -/
def IsTransportHom (r : AffineRestriction P j) (r' : AffineRestriction P j') {ψ : S →ₐ[k] S'}
    (φ : HopfAlgebra.AffineTorsor.Hom ψ r.torsor r'.torsor) : Prop :=
  ∀ h, algHomEquivSpec φ.toAlgHom ≫ r.point = τ.map r'.point
    (algHomEquivSpec (IsScalarTower.toAlgHom k S' r'.torsor.A) ≫ algHomEquivSpec ψ ≫ j) h

variable {τ} {ψ : S →ₐ[k] S'} (hc : Rel S' j' (algHomEquivSpec ψ ≫ j))

include hRel hc in
/-- The universal point is related to the one sent. -/
theorem rel_point (r' : AffineRestriction P j') :
    Rel r'.torsor.A (r'.point ≫ P.proj)
      (algHomEquivSpec (IsScalarTower.toAlgHom k S' r'.torsor.A) ≫ algHomEquivSpec ψ ≫ j) := by
  rw [r'.point_proj]
  exact hRel _ hc

include hRel hc in
/-- **Related points give exactly one transport map of the restrictions.** -/
theorem existsUnique_isTransportHom
    (hτ : ∀ {T : Type u} [CommRing T] [Algebra k T]
      (p : (Spec (.of T)).asOver (Spec (.of k)) ⟶ P.tot) a b (h : Rel T (p ≫ P.proj) b) (h'),
      τ.map (lift p a ≫ P.act) b h' = lift (τ.map p b h) a ≫ P.act)
    (r : AffineRestriction P j) (r' : AffineRestriction P j') :
    ∃! φ, IsTransportHom τ r r' (ψ := ψ) φ := by
  let b := algHomEquivSpec ψ ≫ j
  let l := (P.pullback j').proj
  let f := P.pullbackFst j'
  have hrel : ∀ (T : Type u) [CommRing T] [Algebra k T]
      (w : (Spec (.of T)).asOver (Spec (.of k)) ⟶ (P.pullback j').tot),
      Rel T ((w ≫ f) ≫ P.proj) (w ≫ l ≫ b) := fun T _ _ w => by
    obtain ⟨χ, hχ⟩ := algHomEquivSpec.surjective (w ≫ (P.pullback j').proj)
    simp only [f, l, Category.assoc, SchemeTorsor.pullbackFst_proj]
    rw [← Category.assoc w, ← hχ, ← Category.assoc w, ← hχ]
    exact hRel χ hc
  obtain ⟨q, hq⟩ := exists_hom_affinePoints (W := (P.pullback j').tot) (Z := P.tot)
    (fun T _ _ w => τ.map _ _ (hrel T w)) fun {T T'} _ _ _ _ χ w =>
      (τ.comp_map χ _ _ _ (by simpa using hrel T' (algHomEquivSpec χ ≫ w))).trans
        (τ.map_congr (Category.assoc _ _ _).symm (Category.assoc _ _ _).symm)
  have hproj : q ≫ P.proj = l ≫ b :=
    hom_ext_affinePoints fun T _ _ w => by rw [← Category.assoc, hq, τ.map_proj]
  have hact : (P.pullback j').act ≫ q = lift (fst _ _ ≫ q) (snd _ _) ≫ P.act := by
    refine hom_ext_affinePoints fun T _ _ w => ?_
    rw [← Category.assoc w (P.pullback j').act, hq]
    have h₁ : (w ≫ (P.pullback j').act) ≫ f =
        lift ((w ≫ fst _ _) ≫ f) (w ≫ snd _ _) ≫ P.act := by
      simp only [f, Category.assoc, SchemeTorsor.act_pullbackFst, comp_lift_assoc]
    have h₂ : (w ≫ (P.pullback j').act) ≫ l ≫ b = (w ≫ fst _ _) ≫ l ≫ b := by
      simp only [l, Category.assoc, reassoc_of% (P.pullback j').act_proj]
    have h₀ := hrel T (w ≫ fst _ _)
    refine (τ.map_congr h₁ h₂ (h' := ?_)).trans ((hτ _ _ _ h₀ _).trans ?_)
    · rw [Category.assoc, P.act_proj, lift_fst_assoc]
      exact h₀
    · rw [comp_lift_assoc, ← Category.assoc w (fst _ _) q, hq]
  let e : SchemeTorsor.MapOver b (P.pullback j') P :=
    ⟨q, SchemeTorsor.isPullback_of_equivariant q hproj hact, hact⟩
  obtain ⟨φ, hφ⟩ := r.exists_hom_of_mapOver r' e rfl
  have hφ' : IsTransportHom τ r r' φ := fun h => hφ.trans ((hq _ r'.iso.inv).trans
    (τ.map_congr rfl (by rw [← Category.assoc, r'.isModel.inv_proj])))
  exact ⟨φ, hφ', fun φ' h' => r.hom_ext r'
    ((h' (rel_point hRel hc r')).trans (hφ' (rel_point hRel hc r')).symm)⟩

/-- The identity is a transport map. -/
theorem isTransportHom_id (r : AffineRestriction P j) {ψ : S →ₐ[k] S} (hψ : ∀ s, ψ s = s)
    {φ : HopfAlgebra.AffineTorsor.Hom ψ r.torsor r.torsor}
    (hφ : φ.toAlgHom = AlgHom.id k r.torsor.A) : IsTransportHom τ r r φ := by
  intro h
  have e : algHomEquivSpec (IsScalarTower.toAlgHom k S r.torsor.A) ≫ algHomEquivSpec ψ ≫ j =
      r.point ≫ P.proj := by
    rw [r.point_proj, show ψ = AlgHom.id k S from AlgHom.ext hψ, algHomEquivSpec_id,
      Category.id_comp]
  rw [hφ, algHomEquivSpec_id, Category.id_comp]
  have h' : Rel r.torsor.A (r.point ≫ P.proj) (r.point ≫ P.proj) := by simpa only [e] using h
  exact ((τ.map_congr rfl e (h' := h')).trans (τ.map_self _ _)).symm

include hRel hc in
/-- Transport maps compose. -/
theorem IsTransportHom.comp {ψ' : S' →ₐ[k] S''} {ψ'' : S →ₐ[k] S''}
    (hc' : Rel S'' j'' (algHomEquivSpec ψ' ≫ j')) {r : AffineRestriction P j}
    {r' : AffineRestriction P j'} {r'' : AffineRestriction P j''}
    {φ : HopfAlgebra.AffineTorsor.Hom ψ r.torsor r'.torsor}
    {φ' : HopfAlgebra.AffineTorsor.Hom ψ' r'.torsor r''.torsor} (hψ : ∀ s, ψ'' s = ψ' (ψ s))
    (hφ : IsTransportHom τ r r' φ) (hφ' : IsTransportHom τ r' r'' φ') :
    IsTransportHom τ r r'' (φ'.comp φ hψ) := by
  intro h''
  have h₁ := rel_point hRel hc r'
  have h₂ := rel_point hRel hc' r''
  have h₃ : Rel r''.torsor.A ((algHomEquivSpec φ'.toAlgHom ≫ r'.point) ≫ P.proj)
      (algHomEquivSpec φ'.toAlgHom ≫ algHomEquivSpec (IsScalarTower.toAlgHom k S' r'.torsor.A) ≫
        algHomEquivSpec ψ ≫ j) := by
    simpa only [Category.assoc] using hRel φ'.toAlgHom h₁
  rw [HopfAlgebra.AffineTorsor.Hom.comp_toAlgHom, algHomEquivSpec_comp, Category.assoc, hφ h₁,
    τ.comp_map _ _ _ h₁ h₃]
  have e : algHomEquivSpec φ'.toAlgHom ≫
      algHomEquivSpec (IsScalarTower.toAlgHom k S' r'.torsor.A) ≫ algHomEquivSpec ψ ≫ j =
        algHomEquivSpec (IsScalarTower.toAlgHom k S'' r''.torsor.A) ≫
          algHomEquivSpec ψ'' ≫ j := by
    rw [← algHomEquivSpec_comp_assoc, ← algHomEquivSpec_comp_assoc, ← algHomEquivSpec_comp_assoc]
    refine congrArg (algHomEquivSpec · ≫ j) (AlgHom.ext fun s => ?_)
    simp [φ'.map_algebraMap, hψ]
  have h₄ : Rel r''.torsor.A (τ.map r''.point _ h₂ ≫ P.proj)
      (algHomEquivSpec (IsScalarTower.toAlgHom k S'' r''.torsor.A) ≫ algHomEquivSpec ψ'' ≫ j) := by
    rw [← e, ← hφ' h₂]
    exact h₃
  exact (τ.map_congr (hφ' h₂) e (h' := h₄)).trans (τ.map_map _ _ _ _ _ _)

end Hom

variable (hτ : ∀ {T : Type u} [CommRing T] [Algebra k T]
  (p : (Spec (.of T)).asOver (Spec (.of k)) ⟶ P.tot) a b (h : Rel T (p ≫ P.proj) b) (h'),
  τ.map (lift p a ≫ P.act) b h' = lift (τ.map p b h) a ≫ P.act)
variable {C : Type (u + 1)} [Category.{v} C] (alg : C ⥤ CommAlgCat.{u} k)
  (j : ∀ c, (Spec (.of (alg.obj c))).asOver (Spec (.of k)) ⟶ Y)
  (hj : ∀ {c c' : C} (f : c ⟶ c'), Rel (alg.obj c') (j c') (algHomEquivSpec (alg.map f).hom ≫ j c))

include hRel hτ hj in
/-- The map of the restrictions at the points of an arrow. -/
def arrowTransport {c c' : C} (f : c ⟶ c') :
    HopfAlgebra.AffineTorsor.Hom (alg.map f).hom
      (SchemeTorsor.exists_affineRestriction P (j c)).some.torsor
      (SchemeTorsor.exists_affineRestriction P (j c')).some.torsor :=
  (existsUnique_isTransportHom hRel (hj f) hτ
    (SchemeTorsor.exists_affineRestriction P (j c)).some
    (SchemeTorsor.exists_affineRestriction P (j c')).some).exists.choose

include hRel hτ hj in
/-- It is the transport. -/
theorem isTransportHom_arrowTransport {c c' : C} (f : c ⟶ c') :
    IsTransportHom τ (SchemeTorsor.exists_affineRestriction P (j c)).some
      (SchemeTorsor.exists_affineRestriction P (j c')).some
      (arrowTransport hRel τ hτ alg j hj f) :=
  (existsUnique_isTransportHom hRel (hj f) hτ
    (SchemeTorsor.exists_affineRestriction P (j c)).some
    (SchemeTorsor.exists_affineRestriction P (j c')).some).exists.choose_spec

/-- **The torsors of a transport along a diagram of related points.** -/
def transportedTorsors [Infinite k] [Algebra.Smooth k H] : C ⥤ LocallyTrivialTorsor k H where
  obj c := ⟨alg.obj c, (SchemeTorsor.exists_affineRestriction P (j c)).some.torsor,
    HopfAlgebra.AffineTorsor.isLocallyTrivial_of_smooth _⟩
  map f := ⟨alg.map f, arrowTransport hRel τ hτ alg j hj f⟩
  map_id c := by
    let r := (SchemeTorsor.exists_affineRestriction P (j c)).some
    have hψ : ∀ s, (alg.map (𝟙 c)).hom s = s := fun s => by rw [alg.map_id]; rfl
    let φ := (HopfAlgebra.AffineTorsor.Hom.id r.torsor).comp
      (HopfAlgebra.AffineTorsor.Hom.id r.torsor) (fun s => hψ s)
    refine LocallyTrivialTorsor.Hom.ext (alg.map_id c) ?_
    exact (congrArg HopfAlgebra.AffineTorsor.Hom.toAlgHom
      ((existsUnique_isTransportHom hRel (hj (𝟙 c)) hτ r r).unique
        (isTransportHom_arrowTransport hRel τ hτ alg j hj (𝟙 c))
        (isTransportHom_id r hψ (φ := φ) (AlgHom.id_comp _)))).trans (AlgHom.id_comp _)
  map_comp {a b c} f g := by
    have hψ : ∀ s, (alg.map (f ≫ g)).hom s = (alg.map g).hom ((alg.map f).hom s) := fun s => by
      rw [alg.map_comp]; rfl
    refine LocallyTrivialTorsor.Hom.ext (alg.map_comp f g) ?_
    exact congrArg HopfAlgebra.AffineTorsor.Hom.toAlgHom
      ((existsUnique_isTransportHom hRel (hj (f ≫ g)) hτ _ _).unique
        (isTransportHom_arrowTransport hRel τ hτ alg j hj (f ≫ g))
        (IsTransportHom.comp hRel (hj f) (hj g) hψ
          (isTransportHom_arrowTransport hRel τ hτ alg j hj f)
          (isTransportHom_arrowTransport hRel τ hτ alg j hj g)))

/-- They lie over the algebras. -/
theorem transportedTorsors_forget [Infinite k] [Algebra.Smooth k H] :
    transportedTorsors hRel τ hτ alg j hj ⋙ LocallyTrivialTorsor.forget k H = alg :=
  rfl

end DeRhamCrystal

end
