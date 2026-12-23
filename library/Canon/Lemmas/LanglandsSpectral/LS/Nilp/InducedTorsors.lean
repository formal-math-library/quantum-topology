import Canon.DerivedGeometry.ClassifyingMap
import Canon.Lemmas.ClassicalLanglands.BunG.Universal.GramDet
import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.Torsors
import Canon.Lemmas.LanglandsSpectral.LS.ParabolicChart.Induced
import Canon.Lemmas.LanglandsStatement.LocalSystems.FieldPoints.ConnectionTorsors

/-!
# The prestack map of induced torsors

Along a map of Hopf algebras `π : H ⟶ H'`, with `Spec H` smooth with a normalised integral, every
locally trivial torsor of `Spec H'` is the reduction of an induced torsor of `Spec H`, through
which every map along `π` into it factors uniquely.  So inducing is a map of the prestacks of
torsors, which takes trivial torsors to trivial ones compatibly with the map of classifying
prestacks.

## Main definitions

* `LanglandsSpectral.inducedTorsors`: the map of prestacks.
* `LanglandsSpectral.classifyingInduced`: its compatibility with the trivial torsors.

## Main results

* `LanglandsSpectral.HomAlong.existsUnique_lift`: the universal property.
-/

noncomputable section

universe u

open CategoryTheory TensorProduct RightComodule HopfAlgebra DerivedGeometry WithConv

namespace LanglandsSpectral

variable {k H H' : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing H']
  [HopfAlgebra k H']

namespace HomAlong

variable {π : H →ₐc[k] H'} {B B' : Type u} [CommRing B] [Algebra k B] [CommRing B'] [Algebra k B']

/-- **Maps along a map of groups into a reduction factor uniquely through the torsor it
reduces.** -/
theorem existsUnique_lift [Algebra.FiniteType k H] {μ : H →ₗ[k] k} (hμ : IsNormalizedIntegral μ)
    {U : AffineTorsor k H B'} {U' : AffineTorsor k H' B'}
    (r : HomAlong π (AlgHom.id k B') U U') {χ : B →ₐ[k] B'} {T : AffineTorsor k H B}
    (g : HomAlong π χ T U') :
    ∃! h : AffineTorsor.Hom χ T U, r.toAlgHom.comp h.toAlgHom = g.toAlgHom := by
  obtain ⟨N, c, σ, hc, hσ, -, htop⟩ := exists_isSelfPairing_det_eq_one k H
  let f := T.baseChangeHom χ
  obtain ⟨e, he, heu⟩ := existsUnique_extend f (χ := AlgHom.id k B') (χ' := χ) (fun _ ↦ rfl) g
  obtain ⟨h₁, hh₁, hu⟩ := existsUnique_map hσ hc hμ htop e r (AffineTorsor.Hom.id U')
  refine ⟨h₁.comp f fun _ ↦ rfl, ?_, fun h₂ hh₂ ↦ ?_⟩
  · show r.toAlgHom.comp (h₁.toAlgHom.comp f.toAlgHom) = g.toAlgHom
    rw [← AlgHom.comp_assoc, hh₁, AffineTorsor.Hom.id_toAlgHom, AlgHom.id_comp, he]
  obtain ⟨e₂, he₂, -⟩ := f.existsUnique_extend (χ := AlgHom.id k B') (χ' := χ) (fun _ ↦ rfl) h₂
  have hr : r.compHom e₂ (χ := AlgHom.id k B') (fun _ ↦ rfl) = e := heu _ (by
    show (r.toAlgHom.comp e₂.toAlgHom).comp f.toAlgHom = g.toAlgHom
    rw [AlgHom.comp_assoc, he₂, hh₂])
  have h12 : e₂ = h₁ := hu _ (by
    show r.toAlgHom.comp e₂.toAlgHom = (AffineTorsor.Hom.id U').toAlgHom.comp e.toAlgHom
    rw [AffineTorsor.Hom.id_toAlgHom, AlgHom.id_comp, ← hr]
    rfl)
  exact AffineTorsor.Hom.ext (he₂.symm.trans (congrArg (fun z ↦ z.toAlgHom.comp f.toAlgHom) h12))

/-- Maps along a map of groups that carry one trivialisation to another carry its translates to
the translates by the image points. -/
theorem comp_translateLeft {T : AffineTorsor k H B} {T' : AffineTorsor k H' B}
    (r : HomAlong π (AlgHom.id k B) T T')
    {φ : AffineTorsor.Hom (Algebra.ofId k B) (AffineTorsor.unit k H) T}
    {φ' : AffineTorsor.Hom (Algebra.ofId k B) (AffineTorsor.unit k H') T'}
    (h : r.toAlgHom.comp φ.toAlgHom = φ'.toAlgHom.comp (π : H →ₐ[k] H'))
    (u : Points k H' B) :
    r.toAlgHom.comp (AffineTorsor.translateLeft
        (pointsPrecomp π (CommAlgCat.of k B) u : Points k H B) φ).toAlgHom =
      (AffineTorsor.translateLeft u φ').toAlgHom.comp (π : H →ₐ[k] H') := by
  let P := pointsPrecomp π (CommAlgCat.of k T'.A)
  have hP : ∀ v : Points k H' B, pointsMap k H T'.baseMap (pointsPrecomp π (CommAlgCat.of k B) v) =
      P (pointsMap k H' T'.baseMap v) := fun v ↦
    Units.ext (ofConv_injective (AlgHom.ext fun _ ↦ rfl))
  have hr : r.toAlgHom.comp T.baseMap = T'.baseMap :=
    AlgHom.ext fun b ↦ r.map_algebraMap b
  have key : pointsMap k H r.toAlgHom (AffineTorsor.homPoint (AffineTorsor.translateLeft
      (pointsPrecomp π (CommAlgCat.of k B) u : Points k H B) φ)) =
      P (AffineTorsor.homPoint (AffineTorsor.translateLeft u φ')) := by
    rw [AffineTorsor.homPoint_translateLeft, AffineTorsor.homPoint_translateLeft, map_mul,
      map_mul, pointsMap_pointsMap_apply, hr, ← hP]
    refine congrArg (_ * ·) (Units.ext (ofConv_injective ?_))
    exact h
  exact congrArg (fun v : Points k H T'.A ↦ (v : WithConv (H →ₐ[k] T'.A)).ofConv) key

end HomAlong

variable (π : H →ₐc[k] H')

/-- The map of the trivial torsors of the groups along the map of groups. -/
def trivialAlong (B : Type u) [CommRing B] [Algebra k B] :
    HomAlong π (AlgHom.id k B) (AffineTorsor.trivial k H B) (AffineTorsor.trivial k H' B) :=
  (HomAlong.existsUnique_extend (AffineTorsor.trivialisation k H B) (χ := AlgHom.id k B)
    (χ' := Algebra.ofId k B) (fun _ ↦ rfl)
    ((⟨(π : H →ₐ[k] H'), fun a ↦ by
        refine Eq.trans (CoalgHomClass.map_comp_comul_apply π a).symm ?_
        rfl,
      fun b ↦ (π : H →ₐ[k] H').commutes b⟩ :
      HomAlong π (AlgHom.id k k) (AffineTorsor.unit k H) (AffineTorsor.unit k H')).homComp
        (AffineTorsor.trivialisation k H' B) fun _ ↦ rfl)).exists.choose

/-- It carries the trivialisation to the trivialisation. -/
theorem trivialAlong_comp (B : Type u) [CommRing B] [Algebra k B] :
    (trivialAlong π B).toAlgHom.comp (AffineTorsor.trivialisation k H B).toAlgHom =
      (AffineTorsor.trivialisation k H' B).toAlgHom.comp (π : H →ₐ[k] H') :=
  (HomAlong.existsUnique_extend (AffineTorsor.trivialisation k H B) (χ := AlgHom.id k B)
    (χ' := Algebra.ofId k B) (fun _ ↦ rfl) _).exists.choose_spec

/-- It commutes with the maps of trivial torsors of the classifying prestacks. -/
theorem trivialAlong_classifyingTrivialMap
    {a b : ActedFunctor.QuotientPoint (ActedFunctor.point (affineGroupFunctor k H'))} (f : a ⟶ b) :
    (trivialAlong π b.base).toAlgHom.comp
        (classifyingTrivialMap k H ((classifyingFunctor π).map f)).toAlgHom =
      (classifyingTrivialMap k H' f).toAlgHom.comp (trivialAlong π a.base).toAlgHom := by
  refine algHom_ext_of_hom (AffineTorsor.trivialisation k H a.base) (fun x ↦ ?_) ?_
  · let t := classifyingTrivialMap k H ((classifyingFunctor π).map f)
    have e₁ : t.toAlgHom (algebraMap a.base (AffineTorsor.trivial k H a.base).A x) =
        algebraMap b.base (AffineTorsor.trivial k H b.base).A (f.base.hom x) := t.map_algebraMap x
    have e₂ : (trivialAlong π b.base).toAlgHom
        (algebraMap b.base (AffineTorsor.trivial k H b.base).A (f.base.hom x)) =
          algebraMap b.base (AffineTorsor.trivial k H' b.base).A (f.base.hom x) :=
      (trivialAlong π b.base).map_algebraMap _
    have e₃ : (trivialAlong π a.base).toAlgHom
        (algebraMap a.base (AffineTorsor.trivial k H a.base).A x) =
          algebraMap a.base (AffineTorsor.trivial k H' a.base).A x :=
      (trivialAlong π a.base).map_algebraMap _
    have e₄ : (classifyingTrivialMap k H' f).toAlgHom
        (algebraMap a.base (AffineTorsor.trivial k H' a.base).A x) =
          algebraMap b.base (AffineTorsor.trivial k H' b.base).A (f.base.hom x) :=
      (classifyingTrivialMap k H' f).map_algebraMap x
    exact ((congrArg (trivialAlong π b.base).toAlgHom e₁).trans e₂).trans
      ((congrArg (classifyingTrivialMap k H' f).toAlgHom e₃).trans e₄).symm
  · have h := congrArg AffineTorsor.Hom.toAlgHom
      (classifyingTrivialMap_spec k H ((classifyingFunctor π).map f))
    have h' := congrArg AffineTorsor.Hom.toAlgHom (classifyingTrivialMap_spec k H' f)
    refine (AlgHom.comp_assoc _ _ _).trans ((congrArg _ h).trans ?_)
    refine Eq.trans ?_ ((AlgHom.comp_assoc _ _ _).trans
        ((congrArg _ (trivialAlong_comp π a.base)).trans
      ((AlgHom.comp_assoc _ _ _).symm.trans (congrArg (fun z ↦ AlgHom.comp z _) h')))).symm
    refine (congrArg (fun z : Points k H b.base ↦ (trivialAlong π b.base).toAlgHom.comp
      (AffineTorsor.translateLeft z (AffineTorsor.trivialisation k H b.base)).toAlgHom)
        (map_inv (pointsPrecomp π b.base) (f.elem : Points k H' b.base)).symm).trans ?_
    exact (trivialAlong π b.base).comp_translateLeft (trivialAlong_comp π b.base) _

variable [Infinite k] [Algebra.Smooth k H] [Algebra.FiniteType k H] {μ : H →ₗ[k] k}
  (hμ : IsNormalizedIntegral μ)

omit [Infinite k] [Algebra.Smooth k H] in
include hμ in
/-- Induced torsors exist along every map of Hopf algebras out of one with a normalised
integral. -/
theorem exists_induced_of_integral {B : Type u} [CommRing B] [Algebra k B]
    (T' : AffineTorsor k H' B) :
    ∃ T : AffineTorsor k H B, Nonempty (HomAlong π (AlgHom.id k B) T T') := by
  obtain ⟨N, c, σ, hc, hσ, -, htop⟩ := exists_isSelfPairing_det_eq_one k H
  exact exists_induced π hσ hc hμ htop T'

/-- The induced torsor of a locally trivial torsor. -/
def inducedTorsor (x : LocallyTrivialTorsor k H') : LocallyTrivialTorsor k H :=
  ⟨x.base, (exists_induced_of_integral π hμ x.torsor).choose,
    AffineTorsor.isLocallyTrivial_of_smooth _⟩

/-- A torsor is a reduction of its induced torsor. -/
def inducedAlong (x : LocallyTrivialTorsor k H') :
    HomAlong π (AlgHom.id k x.base) (inducedTorsor π hμ x).torsor x.torsor :=
  (exists_induced_of_integral π hμ x.torsor).choose_spec.some

/-- The map of induced torsors of a map of torsors. -/
def inducedHom {x y : LocallyTrivialTorsor k H'} (f : x ⟶ y) :
    inducedTorsor π hμ x ⟶ inducedTorsor π hμ y :=
  ⟨f.base, ((inducedAlong π hμ y).existsUnique_lift hμ
    ((inducedAlong π hμ x).homComp f.map (χ := f.base.hom) fun _ ↦ rfl)).exists.choose⟩

/-- It commutes with the reductions. -/
theorem inducedAlong_inducedHom {x y : LocallyTrivialTorsor k H'} (f : x ⟶ y) :
    (inducedAlong π hμ y).toAlgHom.comp (inducedHom π hμ f).map.toAlgHom =
      f.map.toAlgHom.comp (inducedAlong π hμ x).toAlgHom :=
  ((inducedAlong π hμ y).existsUnique_lift hμ
    ((inducedAlong π hμ x).homComp f.map (χ := f.base.hom) fun _ ↦ rfl)).exists.choose_spec

include hμ in
/-- A map into an induced torsor is determined by the composite with the reduction. -/
theorem hom_inducedTorsor_ext {x : LocallyTrivialTorsor k H'} {a : LocallyTrivialTorsor k H}
    {f g : a ⟶ inducedTorsor π hμ x} (hb : f.base = g.base)
    (h : (inducedAlong π hμ x).toAlgHom.comp f.map.toAlgHom =
      (inducedAlong π hμ x).toAlgHom.comp g.map.toAlgHom) : f = g := by
  obtain ⟨fb, fm⟩ := f
  obtain ⟨gb, gm⟩ := g
  obtain rfl : fb = gb := hb
  let r := inducedAlong π hμ x
  obtain ⟨_, -, hu⟩ := r.existsUnique_lift hμ (r.compHom fm (χ := fb.hom) fun _ ↦ rfl)
  exact LocallyTrivialTorsor.Hom.ext rfl
    (congrArg AffineTorsor.Hom.toAlgHom ((hu fm rfl).trans (hu gm h.symm).symm))

/-- The functor of induced torsors. -/
def inducedFunctor : LocallyTrivialTorsor k H' ⥤ LocallyTrivialTorsor k H where
  obj := inducedTorsor π hμ
  map := inducedHom π hμ
  map_id x := hom_inducedTorsor_ext π hμ rfl ((inducedAlong_inducedHom π hμ (𝟙 x)).trans
    ((AlgHom.id_comp _).trans (AlgHom.comp_id _).symm))
  map_comp {x y z} f g := hom_inducedTorsor_ext π hμ rfl (by
    refine (inducedAlong_inducedHom π hμ (f ≫ g)).trans ?_
    show (g.map.toAlgHom.comp f.map.toAlgHom).comp _ = _
    rw [AlgHom.comp_assoc, ← inducedAlong_inducedHom π hμ f, ← AlgHom.comp_assoc,
      ← inducedAlong_inducedHom π hμ g]
    rfl)

/-- **Induced torsors, as a map of prestacks.** It agrees with the induction of torsors along an
arbitrary map of affine algebraic groups (`LanglandsSpectral.inducedTorsorsIso`). -/
def inducedTorsors :
    (ClassicalPrestack.torsors k H').toBasedCategory ⥤ᵇ
      (ClassicalPrestack.torsors k H).toBasedCategory where
  toFunctor := inducedFunctor π hμ
  w := rfl

/-- The map from a trivial torsor to the torsor induced from the trivial one. -/
def classifyingInducedApp (a : ActedFunctor.QuotientPoint
      (ActedFunctor.point (affineGroupFunctor k H'))) :
    (torsorClassifyingFunctor k H).obj ((classifyingFunctor π).obj a) ⟶
      inducedTorsor π hμ ((torsorClassifyingFunctor k H').obj a) :=
  ⟨𝟙 a.base, ((inducedAlong π hμ ((torsorClassifyingFunctor k H').obj a)).existsUnique_lift hμ
    (trivialAlong π a.base)).exists.choose⟩

/-- It commutes with the maps along the map of groups. -/
theorem inducedAlong_classifyingInducedApp (a : ActedFunctor.QuotientPoint
      (ActedFunctor.point (affineGroupFunctor k H'))) :
    (inducedAlong π hμ ((torsorClassifyingFunctor k H').obj a)).toAlgHom.comp
        (classifyingInducedApp π hμ a).map.toAlgHom = (trivialAlong π a.base).toAlgHom :=
  ((inducedAlong π hμ ((torsorClassifyingFunctor k H').obj a)).existsUnique_lift hμ
    (trivialAlong π a.base)).exists.choose_spec

/-- **Inducing takes trivial torsors to trivial ones**, compatibly with the map of classifying
prestacks. -/
def classifyingInduced :
    (classifyingFunctor π).toFunctor ⋙ torsorClassifyingFunctor k H ⟶
      torsorClassifyingFunctor k H' ⋙ inducedFunctor π hμ where
  app := classifyingInducedApp π hμ
  naturality a b f := by
    refine hom_inducedTorsor_ext π hμ ((Category.comp_id f.base).trans (Category.id_comp _).symm) ?_
    show (inducedAlong π hμ _).toAlgHom.comp ((classifyingInducedApp π hμ b).map.toAlgHom.comp
        (classifyingTrivialMap k H ((classifyingFunctor π).map f)).toAlgHom) =
      (inducedAlong π hμ _).toAlgHom.comp ((inducedHom π hμ
        ((torsorClassifyingFunctor k H').map f)).map.toAlgHom.comp
          (classifyingInducedApp π hμ a).map.toAlgHom)
    refine ((AlgHom.comp_assoc _ _ _).symm.trans ((congrArg (fun z ↦ AlgHom.comp z
      (classifyingTrivialMap k H ((classifyingFunctor π).map f)).toAlgHom)
        (inducedAlong_classifyingInducedApp π hμ b)).trans ?_))
    refine Eq.trans ?_ ((AlgHom.comp_assoc _ _ _).symm.trans ((congrArg (fun z ↦ AlgHom.comp z
      (classifyingInducedApp π hμ a).map.toAlgHom) (inducedAlong_inducedHom π hμ
        ((torsorClassifyingFunctor k H').map f))).trans ((AlgHom.comp_assoc _ _ _).trans
          (congrArg _ (inducedAlong_classifyingInducedApp π hμ a))))).symm
    exact trivialAlong_classifyingTrivialMap π f

/-- It lies over the identities of the algebras. -/
theorem forget_map_classifyingInduced_app (a) :
    (LocallyTrivialTorsor.forget k H).map ((classifyingInduced π hμ).app a) = 𝟙 a.base :=
  rfl

end LanglandsSpectral

end
