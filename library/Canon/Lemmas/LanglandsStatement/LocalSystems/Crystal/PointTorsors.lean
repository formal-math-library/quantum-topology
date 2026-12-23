import Canon.Lemmas.ClassicalLanglands.Torsor.AffinePointsDescent
import Canon.Lemmas.LanglandsStatement.LocalSystems.Crystal.DeRhamTorsor
import Canon.Lemmas.LanglandsStatement.LocalSystems.Crystal.TransportTorsor

/-!
# Torsors at the points of the de Rham space give a torsor with connection

A family of torsors on `Spec T`, one for each point of `X` over the reduced quotient of `T` and
compatible with the maps of algebras, comes from a torsor on `X` with an equivariant transport
along close points, hence with a connection.

## Main results

* `DeRhamCrystal.pointTransport`: the transport;
* `DeRhamCrystal.exists_connection_of_pointTorsors`: the torsor with connection.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits AlgebraicGeometry

namespace DeRhamCrystal

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))}

/-- The point over the reduced quotient under a point. -/
def reducedPoint {T : Type u} [CommRing T] [Algebra k T]
    (a : (Spec (.of T)).asOver (Spec (.of k)) ⟶ X) :
    (Spec (.of (T ⧸ nilradical T))).asOver (Spec (.of k)) ⟶ X :=
  algHomEquivSpec (Ideal.Quotient.mkₐ k (nilradical T)) ≫ a

/-- Points under a map of points correspond under the map of reduced quotients. -/
theorem reducedPoint_comp {T T' : Type u} [CommRing T] [Algebra k T] [CommRing T'] [Algebra k T']
    {φ : T →ₐ[k] T'} {a : (Spec (.of T)).asOver (Spec (.of k)) ⟶ X}
    {a' : (Spec (.of T')).asOver (Spec (.of k)) ⟶ X} (h : algHomEquivSpec φ ≫ a = a') :
    reducedPoint a' = algHomEquivSpec (reducedMap φ) ≫ reducedPoint a := by
  have e : (reducedMap φ).comp (Ideal.Quotient.mkₐ k (nilradical T)) =
      (Ideal.Quotient.mkₐ k (nilradical T')).comp φ := AlgHom.ext fun _ => rfl
  rw [reducedPoint, reducedPoint, ← h, ← algHomEquivSpec_comp_assoc, ← algHomEquivSpec_comp_assoc,
    e]

/-- Close points have the same point over the reduced quotient. -/
theorem IsClose.reducedPoint_eq {T : Type u} [CommRing T] [Algebra k T]
    {a b : (Spec (.of T)).asOver (Spec (.of k)) ⟶ X} (h : IsClose a b) :
    reducedPoint b = reducedPoint a :=
  h.symm

/-- The map of reduced quotients of an identity. -/
theorem reducedMap_id (T : Type u) [CommRing T] [Algebra k T] :
    algHomEquivSpec (reducedMap (AlgHom.id k T)) = 𝟙 _ := by
  rw [show reducedMap (AlgHom.id k T) = AlgHom.id k _ from
    Ideal.Quotient.algHom_ext _ (AlgHom.ext fun _ => rfl)]
  exact Over.OverMorphism.ext (Spec.map_id (CommRingCat.of _))

variable {G : Over (Spec (CommRingCat.of k))} [GrpObj G]
  (V : ∀ (T : Type u) [CommRing T] [Algebra k T],
    ((Spec (.of (T ⧸ nilradical T))).asOver (Spec (.of k)) ⟶ X) →
      SchemeTorsor G ((Spec (.of T)).asOver (Spec (.of k))))
  (ν : ∀ {T T' : Type u} [CommRing T] [Algebra k T] [CommRing T'] [Algebra k T'] (φ : T →ₐ[k] T')
    (z : (Spec (.of (T ⧸ nilradical T))).asOver (Spec (.of k)) ⟶ X)
    (z' : (Spec (.of (T' ⧸ nilradical T'))).asOver (Spec (.of k)) ⟶ X),
      z' = algHomEquivSpec (reducedMap φ) ≫ z →
        SchemeTorsor.MapOver (algHomEquivSpec φ) (V T' z') (V T z))

/-- The maps of a family of torsors at the points of the de Rham space compose. -/
def IsPointFunctorial : Prop :=
  ∀ {T T' T'' : Type u} [CommRing T] [Algebra k T] [CommRing T'] [Algebra k T'] [CommRing T'']
    [Algebra k T''] (φ : T →ₐ[k] T') (ψ : T' →ₐ[k] T'')
    (z : (Spec (.of (T ⧸ nilradical T))).asOver (Spec (.of k)) ⟶ X) z' z'' h h' h'',
      (ν ψ z' z'' h').hom ≫ (ν φ z z' h).hom = (ν (ψ.comp φ) z z'' h'').hom

variable {V ν} {P : SchemeTorsor G X}
  (e : ∀ (T : Type u) [CommRing T] [Algebra k T] (a : (Spec (.of T)).asOver (Spec (.of k)) ⟶ X),
    SchemeTorsor.MapOver a (V T (reducedPoint a)) P)

/-- The maps to `P` commute with the maps of the family. -/
def IsPointCompatible (ν : ∀ {T T' : Type u} [CommRing T] [Algebra k T] [CommRing T']
    [Algebra k T'] (φ : T →ₐ[k] T') (z : (Spec (.of (T ⧸ nilradical T))).asOver _ ⟶ X)
    (z' : (Spec (.of (T' ⧸ nilradical T'))).asOver _ ⟶ X),
      z' = algHomEquivSpec (reducedMap φ) ≫ z →
        SchemeTorsor.MapOver (algHomEquivSpec φ) (V T' z') (V T z)) : Prop :=
  ∀ {T T' : Type u} [CommRing T] [Algebra k T] [CommRing T'] [Algebra k T'] (φ : T →ₐ[k] T')
    (a : (Spec (.of T)).asOver (Spec (.of k)) ⟶ X) (a') (h : algHomEquivSpec φ ≫ a = a'),
      (ν φ (reducedPoint a) (reducedPoint a') (reducedPoint_comp h)).hom ≫ (e T a).hom =
        (e T' a').hom

/-- The identity on points of spectra. -/
theorem algHomEquivSpec_id (T : Type u) [CommRing T] [Algebra k T] :
    algHomEquivSpec (AlgHom.id k T) = 𝟙 ((Spec (.of T)).asOver (Spec (.of k))) :=
  Over.OverMorphism.ext (Spec.map_id (CommRingCat.of T))

variable (ν) in
/-- The torsor at a point, mapped to `P` over a point above it. -/
def carry {T : Type u} [CommRing T] [Algebra k T]
    {z : (Spec (.of (T ⧸ nilradical T))).asOver (Spec (.of k)) ⟶ X}
    (a : (Spec (.of T)).asOver (Spec (.of k)) ⟶ X) (ha : reducedPoint a = z) :
    SchemeTorsor.MapOver a (V T z) P :=
  (ν (AlgHom.id k T) (reducedPoint a) z
    (by rw [reducedMap_id, Category.id_comp, ha])).compOver (e T a)
      (by rw [algHomEquivSpec_id, Category.id_comp])

variable (hν : IsPointFunctorial V @ν) (he : IsPointCompatible e @ν)

include hν he in
/-- Carrying commutes with the maps of the family. -/
theorem carry_natural {T T' : Type u} [CommRing T] [Algebra k T] [CommRing T'] [Algebra k T']
    {φ : T →ₐ[k] T'} {z : (Spec (.of (T ⧸ nilradical T))).asOver (Spec (.of k)) ⟶ X}
    {z' : (Spec (.of (T' ⧸ nilradical T'))).asOver (Spec (.of k)) ⟶ X}
    (hz : z' = algHomEquivSpec (reducedMap φ) ≫ z)
    {a : (Spec (.of T)).asOver (Spec (.of k)) ⟶ X} (ha : reducedPoint a = z)
    {a' : (Spec (.of T')).asOver (Spec (.of k)) ⟶ X} (ha' : reducedPoint a' = z')
    (h : algHomEquivSpec φ ≫ a = a') :
    (ν φ z z' hz).hom ≫ (carry @ν e a ha).hom = (carry @ν e a' ha').hom := by
  change (ν φ z z' hz).hom ≫ (ν (AlgHom.id k T) (reducedPoint a) z _).hom ≫ (e T a).hom =
    (ν (AlgHom.id k T') (reducedPoint a') z' _).hom ≫ (e T' a').hom
  rw [← he φ a a' h, ← Category.assoc, ← Category.assoc,
    hν (AlgHom.id k T) φ (reducedPoint a) z z' _ _ (by rw [AlgHom.comp_id, hz, ha]),
    hν φ (AlgHom.id k T') (reducedPoint a) (reducedPoint a') z' (reducedPoint_comp h) _
      (by rw [AlgHom.id_comp, hz, ha])]
  congr 2

/-- The point of the torsor at the reduced point of a point of `P`. -/
def sectionAt {T : Type u} [CommRing T] [Algebra k T]
    {z : (Spec (.of (T ⧸ nilradical T))).asOver (Spec (.of k)) ⟶ X}
    (p : (Spec (.of T)).asOver (Spec (.of k)) ⟶ P.tot) (hp : reducedPoint (p ≫ P.proj) = z) :
    (Spec (.of T)).asOver (Spec (.of k)) ⟶ (V T z).tot :=
  (carry @ν e (p ≫ P.proj) hp).isPullback.lift p (𝟙 _) (Category.id_comp _).symm

/-- A section over any point above `z` that gives `p` is that of `p`. -/
theorem eq_sectionAt {T : Type u} [CommRing T] [Algebra k T]
    {z : (Spec (.of (T ⧸ nilradical T))).asOver (Spec (.of k)) ⟶ X}
    {a : (Spec (.of T)).asOver (Spec (.of k)) ⟶ X} (ha : reducedPoint a = z)
    {q : (Spec (.of T)).asOver (Spec (.of k)) ⟶ (V T z).tot} (hq : q ≫ (V T z).proj = 𝟙 _)
    (p : (Spec (.of T)).asOver (Spec (.of k)) ⟶ P.tot) (hp : reducedPoint (p ≫ P.proj) = z)
    (h : q ≫ (carry @ν e a ha).hom = p) : sectionAt (ν := @ν) e p hp = q := by
  have hpa : p ≫ P.proj = a := by
    rw [← h, Category.assoc, (carry @ν e a ha).isPullback.w, reassoc_of% hq]
  subst hpa
  exact (carry @ν e _ hp).isPullback.hom_ext (((carry @ν e _ hp).isPullback.lift_fst _ _ _).trans
    h.symm) (((carry @ν e _ hp).isPullback.lift_snd _ _ _).trans hq.symm)

/-- **The transport of a family of torsors at the points of the de Rham space.** -/
def pointTransport : Transport P.proj fun _ _ _ a b => IsClose a b where
  map p b h := sectionAt (ν := @ν) e p rfl ≫ (carry @ν e b (IsClose.reducedPoint_eq h)).hom
  map_proj p b h := by
    rw [Category.assoc, (carry @ν e b (IsClose.reducedPoint_eq h)).isPullback.w, ← Category.assoc,
      sectionAt, IsPullback.lift_snd, Category.id_comp]
  comp_map {T T'} _ _ _ _ φ p b h h' := by
    have hz : reducedPoint ((algHomEquivSpec φ ≫ p) ≫ P.proj) =
        algHomEquivSpec (reducedMap φ) ≫ reducedPoint (p ≫ P.proj) :=
      reducedPoint_comp (Category.assoc _ _ _).symm
    let m := ν φ (reducedPoint (p ≫ P.proj)) _ hz
    let q := m.isPullback.lift (algHomEquivSpec φ ≫ sectionAt (ν := @ν) e p rfl) (𝟙 _)
      (by rw [Category.assoc, sectionAt, IsPullback.lift_snd, Category.comp_id, Category.id_comp])
    have hq : sectionAt (ν := @ν) e (algHomEquivSpec φ ≫ p) rfl = q :=
      eq_sectionAt (ν := @ν) e rfl (m.isPullback.lift_snd _ _ _) _ rfl (by
        rw [← carry_natural e hν he hz rfl rfl (Category.assoc _ _ _).symm]
        rw [← Category.assoc, IsPullback.lift_fst, Category.assoc]
        exact congrArg (_ ≫ ·) (IsPullback.lift_fst _ _ _ _))
    rw [hq, ← carry_natural e hν he hz (IsClose.reducedPoint_eq h) (IsClose.reducedPoint_eq h') rfl,
      ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ _) (m.isPullback.lift_fst _ _ _).symm
  map_self p h := IsPullback.lift_fst _ _ _ _
  map_map p b b' h h' h'' := by
    let q := sectionAt (ν := @ν) e p rfl
    have hq : q ≫ (V _ (reducedPoint (p ≫ P.proj))).proj = 𝟙 _ := IsPullback.lift_snd _ _ _ _
    let p' := q ≫ (carry @ν e b (IsClose.reducedPoint_eq h)).hom
    have key : ∀ (z : _) (hp : reducedPoint (p' ≫ P.proj) = z) (hb' : reducedPoint b' = z),
        reducedPoint (p ≫ P.proj) = z →
        sectionAt (ν := @ν) e p' hp ≫ (carry @ν e b' hb').hom =
          q ≫ (carry @ν e b' (IsClose.reducedPoint_eq h'')).hom := by
      rintro _ hp hb' rfl
      rw [eq_sectionAt (ν := @ν) e (IsClose.reducedPoint_eq h) hq p' hp rfl]
    exact key _ rfl (IsClose.reducedPoint_eq h') (by
      rw [show p' ≫ P.proj = b by
        rw [Category.assoc, (carry @ν e b (IsClose.reducedPoint_eq h)).isPullback.w,
          reassoc_of% hq],
        (IsClose.reducedPoint_eq h)])

include hν he in
/-- The transport is equivariant. -/
theorem pointTransport_isEquivariant : (pointTransport e hν he).IsEquivariant := by
  intro T _ _ p g b h h'
  let q := sectionAt (ν := @ν) e p rfl
  have hq : q ≫ (V _ (reducedPoint (p ≫ P.proj))).proj = 𝟙 _ := IsPullback.lift_snd _ _ _ _
  have hqp : q ≫ (carry @ν e (p ≫ P.proj) rfl).hom = p := IsPullback.lift_fst _ _ _ _
  have act : ∀ {a : _ ⟶ X} (ha : reducedPoint a = reducedPoint (p ≫ P.proj)),
      (lift q g ≫ (V _ _).act) ≫ (carry @ν e a ha).hom =
        lift (q ≫ (carry @ν e a ha).hom) g ≫ P.act := fun ha => by
    rw [Category.assoc, (carry @ν e _ ha).act_hom, comp_lift_assoc]
    simp
  have hqg : (lift q g ≫ (V _ (reducedPoint (p ≫ P.proj))).act) ≫ (V _ _).proj = 𝟙 _ := by
    rw [Category.assoc, (V _ _).act_proj, lift_fst_assoc, hq]
  have key : ∀ (z : _) (hp : reducedPoint ((lift p g ≫ P.act) ≫ P.proj) = z)
      (hb : reducedPoint b = z), reducedPoint (p ≫ P.proj) = z →
      sectionAt (ν := @ν) e (lift p g ≫ P.act) hp ≫ (carry @ν e b hb).hom =
        lift (q ≫ (carry @ν e b (IsClose.reducedPoint_eq h)).hom) g ≫ P.act := by
    rintro _ hp hb rfl
    rw [eq_sectionAt (ν := @ν) e rfl hqg _ hp (by rw [act, hqp]), act]
  exact key _ rfl (IsClose.reducedPoint_eq h') (by rw [Category.assoc, P.act_proj, lift_fst_assoc])

include hν in
omit he e in
/-- **Torsors at the points of the de Rham space give a torsor with connection**, with maps from
them along all points, whose transport is that of the maps. -/
theorem exists_connection_of_pointTorsors [IsSeparated X.hom] [IsAffineHom G.hom] :
    ∃ (P : SchemeTorsor G X)
      (e : ∀ (T : Type u) [CommRing T] [Algebra k T]
        (a : (Spec (.of T)).asOver (Spec (.of k)) ⟶ X),
          SchemeTorsor.MapOver a (V T (reducedPoint a)) P)
      (he : IsPointCompatible e @ν),
      ∃! C : P.Connection, (pointTransport e hν he).Extends C.firstTransport := by
  obtain ⟨P, e, he⟩ := SchemeTorsor.exists_of_affinePoints
    (U := fun T _ _ a => V T (reducedPoint a))
    (μ := fun {T T'} _ _ _ _ φ a a' h => ν φ _ _ (reducedPoint_comp h))
    fun {T T' T''} _ _ _ _ _ _ φ ψ a a' a'' _ _ _ => hν φ ψ _ _ _ _ _ _
  have he' : IsPointCompatible e @ν := fun φ a a' h => he φ a a' h
  exact ⟨P, e, he',
    Transport.existsUnique_connection (pointTransport_isEquivariant e hν he')⟩

end DeRhamCrystal
