import Canon.Lemmas.LanglandsStatement.LocalSystems.Crystal.DeRhamFunctoriality
import Canon.Lemmas.LanglandsStatement.LocalSystems.Crystal.PointTorsors

/-!
# The torsors of the transport of a family are those of the family

The transport that a family of torsors at the points of `X_dR` gives on the torsor on `X` has at
each point the torsor of the family: the inverse images along the lifts of the point map to it,
compatibly with the transport. So the family comes from its torsor with connection.

## Main results

* `DeRhamCrystal.exists_isTorsorAt_pointTransport`.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits AlgebraicGeometry

namespace DeRhamCrystal

variable {k : Type u} [CommRing k] {X G : Over (Spec (CommRingCat.of k))} [GrpObj G]
  {V : ∀ (T : Type u) [CommRing T] [Algebra k T],
    ((Spec (.of (T ⧸ nilradical T))).asOver (Spec (.of k)) ⟶ X) →
      SchemeTorsor G ((Spec (.of T)).asOver (Spec (.of k)))}
  {ν : ∀ {T T' : Type u} [CommRing T] [Algebra k T] [CommRing T'] [Algebra k T'] (φ : T →ₐ[k] T')
    (z : (Spec (.of (T ⧸ nilradical T))).asOver (Spec (.of k)) ⟶ X)
    (z' : (Spec (.of (T' ⧸ nilradical T'))).asOver (Spec (.of k)) ⟶ X),
      z' = algHomEquivSpec (reducedMap φ) ≫ z →
        SchemeTorsor.MapOver (algHomEquivSpec φ) (V T' z') (V T z)}
  {P : SchemeTorsor G X}
  (e : ∀ (T : Type u) [CommRing T] [Algebra k T] (a : (Spec (.of T)).asOver (Spec (.of k)) ⟶ X),
    SchemeTorsor.MapOver a (V T (reducedPoint a)) P)
  (hν : IsPointFunctorial V @ν) (he : IsPointCompatible e @ν)

include hν he in
/-- The section of a transported point is that of the point. -/
theorem sectionAt_pointTransport_map {T : Type u} [CommRing T] [Algebra k T]
    {z : (Spec (.of (T ⧸ nilradical T))).asOver (Spec (.of k)) ⟶ X}
    (p : (Spec (.of T)).asOver (Spec (.of k)) ⟶ P.tot) (hp : reducedPoint (p ≫ P.proj) = z)
    (b : (Spec (.of T)).asOver (Spec (.of k)) ⟶ X) (h : IsClose (p ≫ P.proj) b)
    (hp' : reducedPoint ((pointTransport e hν he).map p b h ≫ P.proj) = z) :
    sectionAt (ν := @ν) e ((pointTransport e hν he).map p b h) hp' =
      sectionAt (ν := @ν) e p hp := by
  subst hp
  exact eq_sectionAt (ν := @ν) e (IsClose.reducedPoint_eq h) (IsPullback.lift_snd _ _ _ _) _ hp' rfl

include hν he in
/-- The section of the image of a point is the image of its section. -/
theorem sectionAt_natural {T T' : Type u} [CommRing T] [Algebra k T] [CommRing T'] [Algebra k T']
    {φ : T →ₐ[k] T'} {z : (Spec (.of (T ⧸ nilradical T))).asOver (Spec (.of k)) ⟶ X}
    {z' : (Spec (.of (T' ⧸ nilradical T'))).asOver (Spec (.of k)) ⟶ X}
    (hz : z' = algHomEquivSpec (reducedMap φ) ≫ z)
    (p : (Spec (.of T)).asOver (Spec (.of k)) ⟶ P.tot) (hp : reducedPoint (p ≫ P.proj) = z)
    (hp' : reducedPoint ((algHomEquivSpec φ ≫ p) ≫ P.proj) = z') :
    sectionAt (ν := @ν) e (algHomEquivSpec φ ≫ p) hp' ≫ (ν φ z z' hz).hom =
      algHomEquivSpec φ ≫ sectionAt (ν := @ν) e p hp := by
  let m := ν φ z z' hz
  let q := m.isPullback.lift (algHomEquivSpec φ ≫ sectionAt (ν := @ν) e p hp) (𝟙 _)
    (by rw [Category.assoc, sectionAt, IsPullback.lift_snd, Category.comp_id, Category.id_comp])
  have hq : sectionAt (ν := @ν) e (algHomEquivSpec φ ≫ p) hp' = q :=
    eq_sectionAt (ν := @ν) e hp' (m.isPullback.lift_snd _ _ _) _ hp' (by
      rw [← carry_natural e hν he hz hp hp' (Category.assoc _ _ _).symm, ← Category.assoc,
        IsPullback.lift_fst, Category.assoc]
      exact congrArg (_ ≫ ·) (IsPullback.lift_fst _ _ _ _))
  rw [hq]
  exact m.isPullback.lift_fst _ _ _

variable {e} in
include hν he in
/-- The inverse image along a lift of a point maps to the torsor of the family at the point. -/
theorem exists_mapOver_lift {T : Type u} [CommRing T] [Algebra k T]
    {z : (Spec (.of (T ⧸ nilradical T))).asOver (Spec (.of k)) ⟶ X}
    {N : Over (Spec (CommRingCat.of k))} {f : N ⟶ (Spec (.of T)).asOver (Spec (.of k))} {a : N ⟶ X}
    (ha : IsLift z f a) :
    ∃ m : SchemeTorsor.MapOver f (P.pullback a) (V T z),
      ∀ (T' : Type u) [CommRing T'] [Algebra k T']
        (w : (Spec (.of T')).asOver (Spec (.of k)) ⟶ (P.pullback a).tot) (φ : T →ₐ[k] T')
        (hp : reducedPoint ((w ≫ P.pullbackFst a) ≫ P.proj) = algHomEquivSpec (reducedMap φ) ≫ z),
        w ≫ (P.pullback a).proj ≫ f = algHomEquivSpec φ →
          w ≫ m.hom =
            sectionAt (ν := @ν) e (w ≫ P.pullbackFst a) hp ≫ (ν φ z _ rfl).hom := by
  have hred : ∀ (T' : Type u) [CommRing T'] [Algebra k T']
      (w : (Spec (.of T')).asOver (Spec (.of k)) ⟶ (P.pullback a).tot) (φ : T →ₐ[k] T'),
      w ≫ (P.pullback a).proj ≫ f = algHomEquivSpec φ →
        reducedPoint ((w ≫ P.pullbackFst a) ≫ P.proj) = algHomEquivSpec (reducedMap φ) ≫ z := by
    intro T' _ _ w φ hφ
    rw [Category.assoc, SchemeTorsor.pullbackFst_proj, reducedPoint, ← Category.assoc w]
    exact ha T' (w ≫ (P.pullback a).proj) φ (by rw [Category.assoc, hφ])
  choose F hFφ using fun (T' : Type u) (_ : CommRing T') (_ : Algebra k T')
    (w : (Spec (.of T')).asOver (Spec (.of k)) ⟶ (P.pullback a).tot) =>
      algHomEquivSpec.surjective (w ≫ (P.pullback a).proj ≫ f)
  let pt : ∀ (T' : Type u) [CommRing T'] [Algebra k T'],
      ((Spec (.of T')).asOver (Spec (.of k)) ⟶ (P.pullback a).tot) →
        ((Spec (.of T')).asOver (Spec (.of k)) ⟶ (V T z).tot) := fun T' _ _ w =>
    sectionAt (ν := @ν) e (w ≫ P.pullbackFst a) (hred T' w _ (hFφ T' _ _ w).symm) ≫
      (ν (F T' _ _ w) z _ rfl).hom
  have hpt : ∀ (T' : Type u) [CommRing T'] [Algebra k T']
      (w : (Spec (.of T')).asOver (Spec (.of k)) ⟶ (P.pullback a).tot) (φ : T →ₐ[k] T') hp,
      w ≫ (P.pullback a).proj ≫ f = algHomEquivSpec φ →
        pt T' w = sectionAt (ν := @ν) e (w ≫ P.pullbackFst a) hp ≫ (ν φ z _ rfl).hom := by
    intro T' _ _ w φ hp hφ
    obtain rfl : F T' _ _ w = φ := algHomEquivSpec.injective ((hFφ T' _ _ w).trans hφ)
    rfl
  obtain ⟨m, hm⟩ := exists_hom_affinePoints pt fun {T₁ T₂} _ _ _ _ χ w => by
    have hφ₁ := (hFφ T₁ _ _ w).symm
    have hφ₂ : (algHomEquivSpec χ ≫ w) ≫ (P.pullback a).proj ≫ f =
        algHomEquivSpec (χ.comp (F T₁ _ _ w)) := by
      rw [Category.assoc, hφ₁, algHomEquivSpec_comp]
    have hz : algHomEquivSpec (reducedMap (χ.comp (F T₁ _ _ w))) ≫ z =
        algHomEquivSpec (reducedMap χ) ≫ algHomEquivSpec (reducedMap (F T₁ _ _ w)) ≫ z := by
      rw [reducedMap_comp, algHomEquivSpec_comp_assoc]
    rw [hpt T₂ _ _ (hred T₂ _ _ hφ₂) hφ₂, ← hν (F T₁ _ _ w) χ z _ _ rfl hz rfl,
      ← Category.assoc (sectionAt e ((algHomEquivSpec χ ≫ w) ≫ P.pullbackFst a) _)]
    change algHomEquivSpec χ ≫ _ ≫ _ = _
    rw [← Category.assoc]
    refine congrArg (· ≫ (ν (F T₁ _ _ w) z _ rfl).hom) ?_
    have e₁ := sectionAt_natural e hν he hz (w ≫ P.pullbackFst a) (hred T₁ w _ hφ₁)
      (by rw [← Category.assoc (algHomEquivSpec χ)]; exact hred T₂ _ _ hφ₂)
    refine Eq.trans e₁.symm ?_
    congr 2
  have hproj : m ≫ (V T z).proj = (P.pullback a).proj ≫ f :=
    hom_ext_affinePoints fun T' _ _ w => by
      rw [← Category.assoc, hm, Category.assoc, (ν _ z _ rfl).isPullback.w, ← Category.assoc,
        sectionAt, IsPullback.lift_snd, Category.id_comp, hFφ]
  have hact : (P.pullback a).act ≫ m = lift (fst _ _ ≫ m) (snd _ _) ≫ (V T z).act := by
    refine hom_ext_affinePoints fun T' _ _ w => ?_
    let φ := F T' _ _ (w ≫ fst (P.pullback a).tot G)
    have hφ := (hFφ T' _ _ (w ≫ fst (P.pullback a).tot G)).symm
    have hφ' : (w ≫ (P.pullback a).act) ≫ (P.pullback a).proj ≫ f = algHomEquivSpec φ := by
      rw [Category.assoc, reassoc_of% (P.pullback a).act_proj, ← Category.assoc w, hφ]
    rw [← Category.assoc, hm, hpt T' _ φ (hred T' _ _ hφ') hφ', comp_lift_assoc,
      ← Category.assoc w (fst _ _) m, hm]
    change _ = lift (sectionAt e _ _ ≫ (ν φ z _ rfl).hom) _ ≫ _
    let q := sectionAt (ν := @ν) e ((w ≫ fst _ G) ≫ P.pullbackFst a) (hred T' _ φ hφ)
    have hq : q ≫ (V T' _).proj = 𝟙 _ := IsPullback.lift_snd _ _ _ _
    have e₂ : sectionAt (ν := @ν) e ((w ≫ (P.pullback a).act) ≫ P.pullbackFst a)
        (hred T' _ φ hφ') = lift q (w ≫ snd _ G) ≫ (V T' _).act := by
      refine eq_sectionAt (ν := @ν) e (hred T' _ φ hφ) ?_ _ _ ?_
      · rw [Category.assoc, (V T' _).act_proj, lift_fst_assoc, hq]
      · have hqf : q ≫ (carry @ν e _ (hred T' _ φ hφ)).hom =
            (w ≫ fst _ G) ≫ P.pullbackFst a := IsPullback.lift_fst _ _ _ _
        rw [Category.assoc, (carry @ν e _ _).act_hom, comp_lift_assoc, lift_fst_assoc, lift_snd]
        refine (congrArg (fun x => lift x (w ≫ snd _ G) ≫ P.act) hqf).trans ?_
        conv_rhs => rw [Category.assoc, SchemeTorsor.act_pullbackFst, comp_lift_assoc]
        rw [Category.assoc]
    rw [e₂, Category.assoc, (ν φ z _ rfl).act_hom, comp_lift_assoc]
    simp only [lift_fst_assoc, lift_snd]
    rfl
  exact ⟨⟨m, SchemeTorsor.isPullback_of_equivariant m hproj hact, hact⟩,
    fun T' _ _ w φ hp hφ => (hm T' w).trans (hpt T' w φ hp hφ)⟩

include hν he in
/-- **The torsor of the transport at each point is the torsor of the family.** -/
theorem exists_isTorsorAt_pointTransport {T : Type u} [CommRing T] [Algebra k T]
    (z : (Spec (.of (T ⧸ nilradical T))).asOver (Spec (.of k)) ⟶ X) :
    ∃ e' : ∀ {N : Over (Spec (CommRingCat.of k))}
        {f : N ⟶ (Spec (.of T)).asOver (Spec (.of k))} {a : N ⟶ X},
          IsLift z f a → SchemeTorsor.MapOver f (P.pullback a) (V T z),
      IsTorsorAt (pointTransport e hν he) z @e' := by
  choose e' he' using fun (N : Over (Spec (CommRingCat.of k)))
    (f : N ⟶ (Spec (.of T)).asOver (Spec (.of k))) (a : N ⟶ X) (ha : IsLift z f a) =>
      exists_mapOver_lift hν he ha
  refine ⟨fun {N f a} ha => e' N f a ha, fun {N N' g f f' a a'} ha ha' m hg hm =>
    hom_ext_affinePoints fun T' _ _ w => ?_⟩
  obtain ⟨φ, hφ⟩ := algHomEquivSpec.surjective (w ≫ (P.pullback a).proj ≫ f)
  have hφ' : (w ≫ m.hom) ≫ (P.pullback a').proj ≫ f' = algHomEquivSpec φ := by
    rw [Category.assoc, reassoc_of% m.isPullback.w, hg, hφ]
  have hp : reducedPoint ((w ≫ P.pullbackFst a) ≫ P.proj) =
      algHomEquivSpec (reducedMap φ) ≫ z := by
    rw [Category.assoc, SchemeTorsor.pullbackFst_proj, reducedPoint, ← Category.assoc w]
    exact ha T' (w ≫ (P.pullback a).proj) φ (by rw [Category.assoc, hφ])
  have hp' : reducedPoint (((w ≫ m.hom) ≫ P.pullbackFst a') ≫ P.proj) =
      algHomEquivSpec (reducedMap φ) ≫ z := by
    rw [Category.assoc, SchemeTorsor.pullbackFst_proj, reducedPoint, ← Category.assoc (w ≫ m.hom)]
    exact ha' T' ((w ≫ m.hom) ≫ (P.pullback a').proj) φ (by rw [Category.assoc, hφ'])
  have hc : IsClose ((w ≫ P.pullbackFst a) ≫ P.proj) (w ≫ (P.pullback a).proj ≫ g ≫ a') := by
    refine hp.trans (hp'.symm.trans (congrArg reducedPoint ?_))
    rw [Category.assoc, Category.assoc, SchemeTorsor.pullbackFst_proj, reassoc_of% m.isPullback.w]
  rw [← Category.assoc, he' N' f' a' ha' T' (w ≫ m.hom) φ hp' hφ', he' N f a ha T' w φ hp hφ.symm]
  refine congrArg (· ≫ (ν φ z _ rfl).hom) ?_
  have e₁ : (w ≫ m.hom) ≫ P.pullbackFst a' = (pointTransport e hν he).map _ _ hc :=
    (Category.assoc _ _ _).trans (hm T' w hc)
  refine Eq.trans ?_ (sectionAt_pointTransport_map e hν he _ hp _ hc (e₁ ▸ hp'))
  congr 1

end DeRhamCrystal
