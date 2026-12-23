/-
The unit of the adjunction of totalisations at a complex of acyclic objects.
-/
import Canon.Lemmas.FloerLinks.Webster.FiniteTotalQuasiIso

/-!
# Augmentations and units of totalisations

Let the finite complex of functors `Ψ` be augmented to a functor `F`, as a resolution of a
bimodule is to the bimodule. The totalisation of `Ψ` then maps naturally to the termwise `F`, and
the transpose of this map under the adjunction with the totalisation of `Φ` is the totalisation of
the transposed augmentation `X^i ⟶ Φ (F X^i)`. So it is a quasi-isomorphism on a complex bounded
above on whose terms the transposed augmentation is one.

## Main definitions

* `FloerLinks.Webster.augmentation`: the totalised augmentation.
* `FloerLinks.Webster.transposedAugmentation`: the augmentation, transposed.

## Main results

* `FloerLinks.Webster.quasiIso_augmentation_app`
* `FloerLinks.Webster.quasiIso_unit_app`
* `FloerLinks.Webster.exists_adjunction_augmentation`: both, for an adjunction and a natural map
  that need not be unfolded.
-/

open CategoryTheory Limits ComplexShape HomologicalComplex₂

noncomputable section

namespace FloerLinks.Webster

universe w v u v' u' r

variable {A : Type u'} [Category.{v'} A] [Abelian A] {B : Type u} [Category.{v} B] [Abelian B]

/-- The bicomplex of one row has a total complex. -/
instance hasTotal_ofRow (L : CochainComplex B ℤ) : ((ofRow B).obj L).HasTotal (up ℤ) :=
  haveI := Abelian.hasFiniteBiproducts (C := B)
  hasTotal_of_finite _ fun n => ⟨{n}, fun p hp => isZero_ofRow_X_X L p _ fun h =>
    hp (Finset.mem_singleton.2 (by omega))⟩

variable {Ψ : A ⥤ CochainComplex B ℤ} [Ψ.Additive] [HasTotals Ψ] {F : A ⥤ B} [F.Additive]
  (ε : Ψ ⟶ F ⋙ HomologicalComplex.single B (up ℤ) 0)

/-- The totalised augmentation, to the termwise functor. -/
def augmentation : finTot Ψ ⟶ F.mapHomologicalComplex (up ℤ) where
  app X := total.map (L := (ofRow B).obj ((F.mapHomologicalComplex (up ℤ)).obj X))
      ((NatTrans.mapHomologicalComplex ε (up ℤ)).app X) (up ℤ) ≫
    (totalOfRowIso ((F.mapHomologicalComplex (up ℤ)).obj X)).hom
  naturality X Y f := by
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine Eq.trans ?_ (congrArg _ (totalOfRowIso_hom_naturality
      ((F.mapHomologicalComplex (up ℤ)).map f)))
    refine (Category.assoc _ _ _).symm.trans (Eq.trans ?_ (Category.assoc _ _ _))
    refine congrArg (· ≫ _) ((total.map_comp _ _ _).symm.trans (Eq.trans ?_ (total.map_comp _ _ _)))
    exact congrArg (total.map · (up ℤ))
      ((NatTrans.mapHomologicalComplex ε (up ℤ)).naturality f)

variable {R : Type r} [Ring R] (G : B ⥤ ModuleCat.{w} R) [G.Additive] [G.PreservesHomology]
  [G.ReflectsIsomorphisms] (s : Finset ℤ)

include G in
/-- The totalised augmentation is a quasi-isomorphism on a complex bounded above on whose terms
the augmentation is one. -/
theorem quasiIso_augmentation_app (hs : (0 : ℤ) ∈ s)
    (hΨ : ∀ (M : A) (q : ℤ), q ∉ s → IsZero ((Ψ.obj M).X q)) (X : CochainComplex A ℤ) (b : ℤ)
    (hX : ∀ i, b < i → IsZero (X.X i)) (hε : ∀ i, QuasiIso (ε.app (X.X i))) :
    QuasiIso ((augmentation ε).app X) := by
  have := quasiIso_total_map_of_columns G s
    (L := (ofRow B).obj ((F.mapHomologicalComplex (up ℤ)).obj X))
    ((NatTrans.mapHomologicalComplex ε (up ℤ)).app X) b (fun i hi => Ψ.map_isZero (hX i hi))
    (fun i hi => (HomologicalComplex.single B (up ℤ) 0).map_isZero (F.map_isZero (hX i hi)))
    (fun i => hΨ (X.X i)) (fun i q hq => isZero_ofRow_X_X _ i q fun h => hq (h ▸ hs)) hε
  exact quasiIso_comp _ _ (hφ := this)

omit G R [Ring R] [G.Additive] [G.PreservesHomology] [G.ReflectsIsomorphisms]

variable {Φ : B ⥤ CochainComplex A ℤ} [Φ.Additive] [HasTotals Φ]
  (e : ∀ (p : ℤ) (M : A) (N : B), ((Ψ.obj M).X p ⟶ N) ≃+ (M ⟶ (Φ.obj N).X (-p)))
  (hleft : ∀ (p : ℤ) {M M' : A} (N : B) (a : M ⟶ M') (g : (Ψ.obj M').X p ⟶ N),
    e p M N ((Ψ.map a).f p ≫ g) = a ≫ e p M' N g)
  (hright : ∀ (p : ℤ) (M : A) {N N' : B} (g : (Ψ.obj M).X p ⟶ N) (b : N ⟶ N'),
    e p M N' (g ≫ b) = e p M N g ≫ (Φ.map b).f (-p))
  (hd : ∀ (p : ℤ) (M : A) (N : B) (g : (Ψ.obj M).X (p + 1) ⟶ N),
    e p M N ((Ψ.obj M).d p (p + 1) ≫ g) =
      p.negOnePow • (e (p + 1) M N g ≫ (Φ.obj N).d (-(p + 1)) (-p)))
  (hΦ : ∀ (N : B) (p : ℤ), p ∉ s → IsZero ((Φ.obj N).X (-p)))

/-- The component of degree `0` of the augmentation. -/
abbrev augmentationZero (M : A) : (Ψ.obj M).X 0 ⟶ F.obj M :=
  (ε.app M).f 0 ≫ (HomologicalComplex.singleObjXSelf (up ℤ) 0 (F.obj M)).hom

omit [F.Additive] [Ψ.Additive] [Φ.Additive] [HasTotals Ψ] [HasTotals Φ] in
include hd in
/-- The transposed augmentation is a chain map out of a single object. -/
theorem transpose_augmentation_d (M : A) :
    e 0 M (F.obj M) (augmentationZero ε M) ≫ (Φ.obj (F.obj M)).d 0 1 = 0 := by
  have h := hd (-1) M (F.obj M) (show (Ψ.obj M).X (-1 + 1) ⟶ _ from augmentationZero ε M)
  have h0 : (Ψ.obj M).d (-1) 0 ≫ (ε.app M).f 0 = 0 :=
    ((ε.app M).comm (-1) 0).symm.trans comp_zero
  have h1 : (Ψ.obj M).d (-1) (-1 + 1) ≫ augmentationZero ε M = 0 :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h0).trans zero_comp)
  rw [h1, map_zero, eq_comm, smul_eq_zero_iff_eq] at h
  exact h

/-- The augmentation, transposed, as a map out of single objects. -/
def transposedAugmentation :
    HomologicalComplex.single A (up ℤ) 0 ⟶ F ⋙ Φ where
  app M := HomologicalComplex.mkHomFromSingle (K := Φ.obj (F.obj M))
    (e 0 M (F.obj M) (augmentationZero ε M)) fun k hk => by
      obtain rfl : k = 1 := by
        change (0 : ℤ) + 1 = k at hk
        omega
      exact transpose_augmentation_d ε e hd M
  naturality M M' a := by
    refine HomologicalComplex.from_single_hom_ext ?_
    show ((HomologicalComplex.single A (up ℤ) 0).map a).f 0 ≫
        (HomologicalComplex.mkHomFromSingle (K := Φ.obj (F.obj M')) _ _).f 0 =
      (HomologicalComplex.mkHomFromSingle (K := Φ.obj (F.obj M)) _ _).f 0 ≫
        (Φ.map (F.map a)).f 0
    rw [HomologicalComplex.mkHomFromSingle_f, HomologicalComplex.mkHomFromSingle_f,
      HomologicalComplex.single_map_f_self]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    refine congrArg (_ ≫ ·) ?_
    refine ((hleft 0 _ a _).symm.trans ?_).trans (hright 0 _ _ _)
    refine congrArg (e 0 _ _) ?_
    have h := congrArg (fun f => HomologicalComplex.Hom.f f 0) (ε.naturality a)
    refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h)).trans ?_
    simp [augmentationZero, HomologicalComplex.single_map_f_self]

omit [Ψ.Additive] [Φ.Additive] [F.Additive] [HasTotals Ψ] [HasTotals Φ] in
/-- The transposed augmentation in degree `0`. -/
theorem transposedAugmentation_f_zero (M : A) :
    ((transposedAugmentation ε e hleft hright hd).app M).f 0 =
      (HomologicalComplex.singleObjXSelf (up ℤ) 0 M).hom ≫
        e 0 M (F.obj M) (augmentationZero ε M) := by
  simp only [transposedAugmentation]
  exact HomologicalComplex.mkHomFromSingle_f _ _

/-- **The transposed totalised augmentation** is the totalisation of the transposed
augmentation. -/
theorem totalHomEquiv_augmentation (X : CochainComplex A ℤ) :
    totalHomEquiv e hleft hright hd s hΦ ((augmentation ε).app X) =
      (totalOfRowIso X).inv ≫
        total.map (L := (Φ.mapHomologicalComplex (up ℤ)).obj
            ((F.mapHomologicalComplex (up ℤ)).obj X))
          ((NatTrans.mapHomologicalComplex (transposedAugmentation ε e hleft hright hd)
            (up ℤ)).app X) (up ℤ) := by
  refine HomologicalComplex.hom_ext _ _ fun i =>
    hom_ext_totalPart _ (finite_rightSupport s hΦ _ i) fun n q h => ?_
  obtain ⟨p, rfl⟩ : ∃ p, q = -p := ⟨-q, by omega⟩
  refine (totalRightPart_toRightX e s hΦ ((augmentation ε).app X).f i p n (by omega)).trans ?_
  refine Eq.trans ?_ ((Category.assoc _ _ _).trans (congrArg ((totalOfRowIso X).inv.f i ≫ ·)
    (map_totalPart (L := (Φ.mapHomologicalComplex (up ℤ)).obj
        ((F.mapHomologicalComplex (up ℤ)).obj X))
      ((NatTrans.mapHomologicalComplex (transposedAugmentation ε e hleft hright hd)
        (up ℤ)).app X) n (-p) i h))).symm
  have hl : totalLeftPart ((augmentation ε).app X).f i p n (by omega) =
      (ε.app (X.X i)).f p ≫
        ofRowDesc ((F.mapHomologicalComplex (up ℤ)).obj X) i p n (by omega) := by
    refine (ιTotal_map_assoc ((Ψ.mapHomologicalComplex (up ℤ)).obj X)
      ((ofRow B).obj ((F.mapHomologicalComplex (up ℤ)).obj X))
      ((NatTrans.mapHomologicalComplex ε (up ℤ)).app X) (up ℤ)
      i p n _ _).trans (congrArg (_ ≫ ·) ?_)
    show _ ≫ ((ofRow B).obj ((F.mapHomologicalComplex (up ℤ)).obj X)).totalDesc
      (fun a b h => ofRowDesc ((F.mapHomologicalComplex (up ℤ)).obj X) a b n h) = _
    exact ι_totalDesc ((ofRow B).obj ((F.mapHomologicalComplex (up ℤ)).obj X)) (c₁₂ := up ℤ) _ i p _
  rw [hl]
  show _ = ((HomologicalComplex.singleObjXSelf (up ℤ) 0 (X.X i)).inv ≫
    ((ofRow A).obj X).ιTotal (up ℤ) i 0 i (add_zero i)) ≫ totalPart _ n (-p) i h ≫ _
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  by_cases hp : p = 0
  · subst hp
    obtain rfl : n = i := by omega
    refine Eq.trans ?_ (congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
      (ι_totalPart_self ((ofRow A).obj X) n 0 n _)).trans (Category.id_comp _)))).symm
    refine Eq.trans ?_ (congrArg (_ ≫ ·)
      (transposedAugmentation_f_zero ε e hleft hright hd (X.X n))).symm
    rw [Iso.inv_hom_id_assoc, ofRowDesc_zero]
    refine congrArg (e 0 _ _) ?_
    simp [augmentationZero]
    rfl
  · refine Eq.trans ?_ ((congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
      (ι_totalPart_ne ((ofRow A).obj X) n (-p) i 0 i _ _ (by omega))).trans zero_comp))).trans
        comp_zero).symm
    rw [ofRowDesc, dif_neg hp]
    exact (congrArg (e p _ _) comp_zero).trans (map_zero _)

include hleft hright hd hΦ in
/-- The unit is a quasi-isomorphism on a complex bounded above on whose terms the augmentation
and the transposed augmentation are quasi-isomorphisms, if the totalisation of `Φ` keeps the
first. -/
theorem quasiIso_unit_app {R' : Type r} [Ring R'] (H : A ⥤ ModuleCat.{w} R') [H.Additive]
    [H.PreservesHomology] [H.ReflectsIsomorphisms]
    (X : CochainComplex A ℤ) (b : ℤ) (hX : ∀ i, b < i → IsZero (X.X i))
    (hσ : ∀ i, QuasiIso ((transposedAugmentation ε e hleft hright hd).app (X.X i)))
    (hτ : QuasiIso ((finTot Φ).map ((augmentation ε).app X))) :
    QuasiIso ((totalAdjunction e hleft hright hd s hΦ).unit.app X) := by
  have hcol := quasiIso_total_map_of_columns H (insert 0 (s.image (- ·)))
    (K := (ofRow A).obj X)
    (L := (Φ.mapHomologicalComplex (up ℤ)).obj ((F.mapHomologicalComplex (up ℤ)).obj X))
    ((NatTrans.mapHomologicalComplex (transposedAugmentation ε e hleft hright hd) (up ℤ)).app X) b
    (fun i hi => (HomologicalComplex.single A (up ℤ) 0).map_isZero (hX i hi))
    (fun i hi => Φ.map_isZero (F.map_isZero (hX i hi)))
    (fun i q hq => isZero_ofRow_X_X _ i q fun h => hq (h ▸ Finset.mem_insert_self _ _))
    (fun i q hq => neg_neg q ▸ hΦ _ (-q) fun h =>
      hq (Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨-q, h, neg_neg q⟩))) hσ
  have h : (totalAdjunction e hleft hright hd s hΦ).unit.app X ≫
      (finTot Φ).map ((augmentation ε).app X) =
        totalHomEquiv e hleft hright hd s hΦ ((augmentation ε).app X) :=
    ((totalAdjunction e hleft hright hd s hΦ).homEquiv_unit _ _ _).symm.trans (by
      simp [totalAdjunction, Adjunction.mkOfHomEquiv_homEquiv])
  have hc : QuasiIso ((totalAdjunction e hleft hright hd s hΦ).unit.app X ≫
      (finTot Φ).map ((augmentation ε).app X)) := by
    rw [h, totalHomEquiv_augmentation ε s e hleft hright hd hΦ X]
    exact quasiIso_comp _ _ (hφ' := hcol)
  exact quasiIso_of_comp_right _ ((finTot Φ).map ((augmentation ε).app X))

include hleft hright hd hΦ in
/-- **The adjunction with an augmentation**: the totalisations are adjoint, and some natural map
from that of `Ψ` to the termwise `F` is a quasi-isomorphism on complexes bounded above on whose
terms the augmentation is one; if the totalisation of `Φ` keeps it and the transposed augmentation
is a quasi-isomorphism on the terms too, so is the unit. -/
theorem exists_adjunction_augmentation {S S' : Type r} [Ring S] [Ring S']
    (G : B ⥤ ModuleCat.{w} S) [G.Additive] [G.PreservesHomology] [G.ReflectsIsomorphisms]
    (H : A ⥤ ModuleCat.{w} S') [H.Additive] [H.PreservesHomology] [H.ReflectsIsomorphisms]
    (hs : (0 : ℤ) ∈ s)
    (hΨ : ∀ (M : A) (q : ℤ), q ∉ s → IsZero ((Ψ.obj M).X q)) :
    ∃ (adj : finTot Ψ ⊣ finTot Φ) (τ : finTot Ψ ⟶ F.mapHomologicalComplex (up ℤ)),
      (∀ (X : CochainComplex A ℤ) (b : ℤ), (∀ i, b < i → IsZero (X.X i)) →
        (∀ i, QuasiIso (ε.app (X.X i))) → QuasiIso (τ.app X)) ∧
      ∀ (X : CochainComplex A ℤ) (b : ℤ), (∀ i, b < i → IsZero (X.X i)) →
        (∀ i, QuasiIso ((transposedAugmentation ε e hleft hright hd).app (X.X i))) →
        QuasiIso ((finTot Φ).map (τ.app X)) → QuasiIso (adj.unit.app X) :=
  ⟨totalAdjunction e hleft hright hd s hΦ, augmentation ε,
    fun X b hX hε => quasiIso_augmentation_app ε G s hs hΨ X b hX hε,
    fun X b hX hσ hτ => quasiIso_unit_app ε s e hleft hright hd hΦ H X b hX hσ hτ⟩

end FloerLinks.Webster
