import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Lines.BasesModulo
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Lines.ClosedCharts
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Flag.FreeSquare

/-!
# Bases of classes on open substacks

Classes may be a basis of all classes on an open substack of the source of a smooth map. This only
depends on the points of the open substack where the sheaf does not vanish. It can be checked after
a base change, for the restriction of the free sheaf of a chart to a closed substack.

## Main results

* `WebsterWilliamson.QuotientStack.Map.IsLocalEquivalence.openMap`: local equivalences of open
  substacks.
* `FurtherNotions.WebsterWilliamson.forall_isExtBasis_iff_of_isZero`: the choice of the open substack.
* `FurtherNotions.WebsterWilliamson.forall_isExtBasis_of_square`: base change.
-/

universe w

open CategoryTheory Limits Abelian Opposite

noncomputable section

namespace FurtherNotions.WebsterWilliamson

open _root_.WebsterWilliamson QuotientStack Chart Charts StatementNotions.EtaleCohomology

section Points

variable {k : Type} [CommRing k] {S T : QuotientStack k} {φ : Map S T}

/-- The restriction of a local equivalence to an open substack is a local equivalence. -/
theorem _root_.WebsterWilliamson.QuotientStack.Map.IsLocalEquivalence.openMap
    (hφ : φ.IsLocalEquivalence) (U : OpenPart T) : (openMap φ U).IsLocalEquivalence where
  existsUnique x y h hxy := (existsUnique_congr fun _ ↦ and_congr_left' Subtype.ext_iff).2
    (hφ.existsUnique x.1 y.1 h congr(($hxy).1))
  exists_lift {A} _ _ I hI y x h hxy := by
    obtain ⟨x', h', hx⟩ := hφ.exists_lift hI y.1 x.1 h congr(($hxy).1)
    exact ⟨⟨x', ((U.1 A).smul_mem_iff' h').1 (hx ▸ y.2)⟩, h', Subtype.ext hx⟩
  exists_etale {A} _ _ y P := by
    obtain ⟨B, _, _, _, _, x, h, hB, hP, hx⟩ := hφ.exists_etale y.1 P
    refine ⟨B, _, _, _, ‹_›, ⟨x, ((U.1 B).smul_mem_iff' h).1 ?_⟩, h, hB, hP, Subtype.ext hx⟩
    exact hx ▸ OpenPart.map _ y.2

end Points

variable {k : Type} [Field k] [Fintype k] {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  [∀ S : QuotientStack k, HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))]
  {κ : Type*} [Fintype κ] {β : κ → ℤ} {b : ℤ} {d : κ → ℕ}

section Open

variable {S T : QuotientStack k} {π : Map T S} (hπ : π.IsSmooth) {U D D' : OpenPart T}
  {X : Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])}
  (hX : IsZero ((Charts.restriction F ℤ_[ℓ] U).obj ((inverseImage hπ ℤ_[ℓ]).obj X)))
  (h : ∀ (L : Type) [Field L] [Algebra k L] (x : T.Points L), x ∉ U.1 L →
    (x ∈ D.1 L ↔ x ∈ D'.1 L))
  (z : ∀ i, Ext (C := Sheaf (etaleTopology T F) (ModuleCat.{0} ℤ_[ℓ])) (constantSheaf F ℓ ∅ (β i))
    (constantSheaf F ℓ ∅ b) (d i))

include hX h

/-- Classes are a basis on two open substacks, or on none of them, if these have the same points
where the sheaf does not vanish. -/
theorem forall_isExtBasis_iff_of_isZero :
    (∀ n, IsExtBasis (inverseImage (hπ.comp D.isSmooth_inclusion) ℤ_[ℓ]) (fun i ↦ inverseImageClass
      (hπ.comp D.isSmooth_inclusion) (twistMap D.isSmooth_inclusion (β i) b (d i) (z i))) X n) ↔
    ∀ n, IsExtBasis (inverseImage (hπ.comp D'.isSmooth_inclusion) ℤ_[ℓ])
      (fun i ↦ inverseImageClass (hπ.comp D'.isSmooth_inclusion)
        (twistMap D'.isSmooth_inclusion (β i) b (d i) (z i))) X n := by
  obtain ⟨Y, s, hs⟩ := exists_isOpenQuotient (hP := openSubstack_of_hom F D)
    ((inverseImage hπ ℤ_[ℓ]).obj X)
  exact (isBasisModulo_inverseImageClass_iff hπ hs fun _ ↦ rfl).symm.trans
    (isBasisModulo_inverseImageClass_iff hπ (isOpenQuotient_of_isZero hs hX h) fun _ ↦ rfl)

end Open

section LocalEquivalence

variable {S T U : QuotientStack k} {π : Map U S} (hπ : π.IsSmooth) {φ : Map T U}
  (hφ : φ.IsLocalEquivalence) {ψ : Map T S} (hψ : ψ.IsSmooth) (h : π.comp φ = ψ) (D : OpenPart U)
  {z : ∀ i, Ext (C := Sheaf (etaleTopology U F) (ModuleCat.{0} ℤ_[ℓ])) (constantSheaf F ℓ ∅ (β i))
    (constantSheaf F ℓ ∅ b) (d i)}
  {z' : ∀ i, Ext (C := Sheaf (etaleTopology T F) (ModuleCat.{0} ℤ_[ℓ])) (constantSheaf F ℓ ∅ (β i))
    (constantSheaf F ℓ ∅ b) (d i)}
  (hz : ∀ i, twistMap hφ.isSmooth (β i) b (d i) (z i) = z' i)
  (X : Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])) (n : ℕ)

include hφ h hz

/-- A local equivalence does not change whether classes are a basis on an open substack. -/
theorem isExtBasis_openPreimage_iff :
    IsExtBasis (inverseImage (hψ.comp (openPreimage φ D).isSmooth_inclusion) ℤ_[ℓ])
      (fun i ↦ inverseImageClass (hψ.comp (openPreimage φ D).isSmooth_inclusion)
        (twistMap (openPreimage φ D).isSmooth_inclusion (β i) b (d i) (z' i))) X n ↔
    IsExtBasis (inverseImage (hπ.comp D.isSmooth_inclusion) ℤ_[ℓ]) (fun i ↦ inverseImageClass
      (hπ.comp D.isSmooth_inclusion) (twistMap D.isSmooth_inclusion (β i) b (d i) (z i))) X n := by
  subst h
  have he := hφ.openMap D
  refine isExtBasis_inverseImageClass_comp_iff (hπ.comp D.isSmooth_inclusion) he.isSmooth _ rfl
    (fun i ↦ ?_) (he.bijective_mapExtAddHom _ _ n)
  rw [← hz]
  exact (twistMap_twistMap D.isSmooth_inclusion he.isSmooth _).trans
    (twistMap_twistMap hφ.isSmooth (openPreimage φ D).isSmooth_inclusion _).symm

end LocalEquivalence

/-- The inverse image of a sheaf that vanishes on an open substack. -/
theorem isZero_restriction_inverseImage {S T : QuotientStack k} {φ : Map S T} (hφ : φ.IsSmooth)
    {R : Type} [CommRing R] {U : OpenPart T} {X : WeilSheaf T F R}
    (hX : IsZero ((Charts.restriction F R U).obj X)) :
    IsZero ((Charts.restriction F R (openPreimage φ U)).obj ((inverseImage hφ R).obj X)) := by
  rw [isZero_restriction_iff_subsingleton] at hX ⊢
  exact fun p hp ↦ hX ((chartMap hφ).obj p) hp

/-- The inverse image of the free sheaf of a chart is the free sheaf of the fibre product. -/
theorem nonempty_freeSheaf_iso_inverseImage {S T : QuotientStack k} {φ : Map S T} {hφ : φ.IsSmooth}
    {R : Type} [CommRing R] {q : Chart T F} {p : Chart S F} (e : (chartMap hφ).obj p ⟶ q)
    {v : Chart T F ⥤ Chart S F} (adj : chartMap hφ ⊣ v)
    (he : ∀ p', Function.Bijective fun f : p' ⟶ p ↦ (chartMap hφ).map f ≫ e) :
    Nonempty (freeSheaf R p ≅ (inverseImage hφ R).obj (freeSheaf R q)) := by
  let g : freeSheaf R p ⟶ (inverseImage hφ R).obj (freeSheaf R q) :=
    sectionEquiv.symm (chartSection hφ R e)
  have : IsIso g := isIso_of_coyoneda_map_bijective _ fun X ↦
    (Function.Bijective.of_comp_iff' sectionEquiv.bijective _).1 <| by
      refine (congrArg Function.Bijective (funext fun f ↦ ?_)).mpr
        (bijective_app_chartSection e adj he X)
      exact (sectionEquiv_comp g f).trans
        (congrArg (f.hom.app (op p)) (sectionEquiv.apply_symm_apply _))
  exact ⟨asIso g⟩

section Square

variable {S₀ S T₀ T : QuotientStack k} {φ : Map S₀ S} (hφ : φ.IsSmooth) {π₀ : Map T₀ S₀}
  (hπ₀ : π₀.IsSmooth) {π : Map T S} (hπ : π.IsSmooth) {a : Map T₀ T} (ha : a.IsSmooth)
  (t : (π.comp a).Translation (φ.comp π₀)) {p : Chart S₀ F} {r : Chart T₀ F}
  (e : (chartMap hπ₀).obj r ⟶ p) {v₀ : Chart S₀ F ⥤ Chart T₀ F} (adj₀ : chartMap hπ₀ ⊣ v₀)
  {v : Chart S F ⥤ Chart T F} (adj : chartMap hπ ⊣ v)
  (he₀ : ∀ q, Function.Bijective fun f : q ⟶ r ↦ (chartMap hπ₀).map f ≫ e)
  (he : ∀ q, Function.Bijective fun f : q ⟶ (chartMap ha).obj r ↦
    (chartMap hπ).map f ≫ squareHom hφ hπ₀ hπ ha t e)
  {U : OpenPart S} {D : OpenPart T} {X : Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])}
  {s : freeSheaf ℤ_[ℓ] ((chartMap hφ).obj p) ⟶ X}
  (hs : IsOpenQuotient (openSubstack_of_hom F U) s)
  {X₀ : Sheaf (etaleTopology S₀ F) (ModuleCat.{0} ℤ_[ℓ])} {s₀ : freeSheaf ℤ_[ℓ] p ⟶ X₀}
  (hs₀ : IsOpenQuotient (openSubstack_of_hom F (openPreimage φ U)) s₀)
  (z : ∀ i, Ext (C := Sheaf (etaleTopology T F) (ModuleCat.{0} ℤ_[ℓ])) (constantSheaf F ℓ ∅ (β i))
    (constantSheaf F ℓ ∅ b) (d i))

include t e adj₀ adj he₀ he hs hs₀

/-- Classes are a basis on an open substack if they are a basis after a base change, for the
restriction of the free sheaf of a chart to a closed substack. -/
theorem forall_isExtBasis_of_square
    (h : ∀ n, IsExtBasis (inverseImage (hπ₀.comp (openPreimage a D).isSmooth_inclusion) ℤ_[ℓ])
      (fun i ↦ inverseImageClass (hπ₀.comp (openPreimage a D).isSmooth_inclusion)
        (twistMap (openPreimage a D).isSmooth_inclusion (β i) b (d i)
          (twistMap ha (β i) b (d i) (z i)))) X₀ n) (n : ℕ) :
    IsExtBasis (inverseImage (hπ.comp D.isSmooth_inclusion) ℤ_[ℓ]) (fun i ↦ inverseImageClass
      (hπ.comp D.isSmooth_inclusion) (twistMap D.isSmooth_inclusion (β i) b (d i) (z i))) X n := by
  obtain ⟨Y, u, hu⟩ := exists_isOpenQuotient (hP := openSubstack_of_hom F D)
    ((inverseImage hπ ℤ_[ℓ]).obj X)
  obtain ⟨Y₀, u₀, hu₀⟩ := exists_isOpenQuotient (hP := openSubstack_of_hom F (openPreimage a D))
    ((inverseImage hπ₀ ℤ_[ℓ]).obj X₀)
  rw [← isBasisModulo_inverseImageClass_iff hπ₀ hu₀ fun _ ↦ rfl] at h
  refine (isBasisModulo_inverseImageClass_iff hπ hu fun _ ↦ rfl).1 (fun n ↦ ?_) n
  obtain ⟨e'⟩ := nonempty_freeSheaf_iso_inverseImage (R := ℤ_[ℓ]) e adj₀ he₀
  have h' := bijective_freeSquare_comp (ℓ := ℓ) hφ hπ₀ hπ ha t e adj₀ adj he₀ he
  obtain ⟨j, hj⟩ := hs₀.exists_comp_eq (hs.inverseImage hφ) (fun _ h ↦ h) (freeChart hφ ℤ_[ℓ] p)
  let i := (inverseImage hπ₀ ℤ_[ℓ]).map j ≫ (squareIso F ℓ hφ hπ₀ hπ ha t).hom.app X
  obtain ⟨j', hj'⟩ := hu₀.exists_comp_eq (hu.inverseImage ha) (fun _ h ↦ h) i
  have hs₁ : IsOpenQuotient (openSubstack_of_hom F (openPreimage π U))
      ((inverseImage hπ ℤ_[ℓ]).map s) := (hs.inverseImage hπ).congr fun _ ↦ .rfl
  have hs₂ : IsOpenQuotient (openSubstack_of_hom F (openPreimage a (openPreimage π U)))
      ((inverseImage hπ₀ ℤ_[ℓ]).map s₀) := (hs₀.inverseImage hπ₀).congr fun q ↦ by
    have h := t.elem_smul_onPoints q.point
    exact (congrArg (· ∈ U.1 q.ring) h).to_iff.symm.trans ((U.1 q.ring).smul_mem_iff' _)
  have hi : (inverseImage hπ₀ ℤ_[ℓ]).map s₀ ≫ i = freeSquare hφ hπ₀ hπ ha t ℓ p ≫
      (inverseImage ha ℤ_[ℓ]).map ((inverseImage hπ ℤ_[ℓ]).map s) := by
    have h := (squareIso F ℓ hφ hπ₀ hπ ha t).hom.naturality s
    refine (Functor.map_comp_assoc _ s₀ j _).symm.trans ?_
    rw [hj, Functor.map_comp_assoc]
    exact (congrArg (_ ≫ ·) h).trans (Category.assoc ..).symm
  refine isBasisModulo_inverseImageClass_of_square hφ hπ₀ hπ ha t (fun _ ↦ rfl) (fun b n ↦ ?_) ?_
    hj' ?_ (h n)
  · exact bijective_restrictExt_of_isOpenQuotient hφ hs hs₀ hj (.refl _)
      (bijective_freeChart_comp hφ) _ _
  · exact bijective_restrictExt_of_isOpenQuotient ha hs₁ hs₂ hi e' h' _ _
  · obtain ⟨W, hW, hW'⟩ := OpenPart.exists_union {openPreimage π U, D}
    have hW (L : Type) [Field L] [Algebra k L] (x : T.Points L) :
        x ∈ W.1 L ↔ x ∈ (openPreimage π U).1 L ∨ x ∈ D.1 L :=
      ⟨fun hx ↦ by simpa using hW' L x hx, by
        rintro (h | h); exacts [hW _ (.inl rfl) _ _ _ h, hW _ (.inr rfl) _ _ _ h]⟩
    refine bijective_restrictExt_of_isOpenQuotient ha (isOpenQuotient_comp hs₁ hu hW)
      (isOpenQuotient_comp hs₂ hu₀ fun L _ _ x ↦ hW L (a.onPoints x)) ?_ e' h' _ _
    rw [Functor.map_comp, Category.assoc, hj', reassoc_of% hi]

end Square

end FurtherNotions.WebsterWilliamson
