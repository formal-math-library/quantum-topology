import Canon.Lemmas.LanglandsSpectral.HK.DiscBandFunctions
import Canon.Lemmas.LanglandsStatement.Hecke.DiscFunctionsMap
import Canon.Lemmas.LanglandsSpectral.HK.RunPush.DiscRepeated
import Canon.Lemmas.LanglandsStatement.Hecke.NodeDisc

/-!
# The disc of a node as the disc of a tuple

A disc without punctures around the points of a tuple without repetitions has as functions those
of the disc of the tuple, and with all its points punctured those of the punctured disc.  These
identifications respect changes of parameters.

## Main results

* `LanglandsTheory.PointsDescend.exists_discFunctions_iso`
* `LanglandsTheory.PointsDescend.discFunctions_natural`
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open ClassicalLanglands LanglandsStatement LanglandsSpectral

namespace LanglandsTheory.PointsDescend

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom]

/-- The map of discs along which all points become punctured. -/
def toPunctureAll (D : PuncturedDiscData X) : D ⟶ punctureAll D where
  map := 𝟙 _
  exists_eq q hq := ⟨q, hq, by simp [testHom]⟩
  mem_punctured p hp := Or.inl (by
    simpa [testHom] using D.punctured_subset hp)

/-- The functions on a disc as a ring. -/
abbrev discFunctions (D : PuncturedDiscData X) : Type u :=
  (PuncturedDiscData.functionsFunctor.obj D : CommAlgCat.{u} k)

/-- The restriction of functions along a map of discs. -/
abbrev discFunctionsMap {D D' : PuncturedDiscData X} (f : D ⟶ D') :
    discFunctions D →ₐ[k] discFunctions D' :=
  (PuncturedDiscData.functionsFunctor.map f).hom

/-- Restriction of functions along the identity. -/
theorem appLE_id {Y : Scheme.{u}} (U : Y.Opens) :
    (𝟙 Y : Y ⟶ Y).appLE U U le_rfl = 𝟙 _ := by
  show (𝟙 Y : Y ⟶ Y).app U ≫ Y.presheaf.map _ = _
  rw [Scheme.Hom.id_app]
  exact (Category.id_comp _).trans ((congrArg Y.presheaf.map (Subsingleton.elim _ (𝟙 _))).trans
    (Y.presheaf.map_id _))

variable {I : Type u} [Fintype I]

/-- The functions of the ground field on the disc of a tuple. -/
theorem algebraMap_discRing_eq {R : Type u} [CommRing R] [Algebra k R]
    (x : I → ((Spec (.of R)).asOver (Spec (.of k)) ⟶ X)) :
    CommRingCat.ofHom (algebraMap k (discRing x)) =
      (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ discBaseMap x := by
  apply Spec.map_injective
  exact (Over.w (discι x)).symm.trans (isDiscInclusion_discInclusion x).comp_hom

variable {D : PuncturedDiscData X}
  {x : I → ((Spec (.of D.algebra)).asOver (Spec (.of k)) ⟶ X)}

omit [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] [Fintype I] in
/-- A tuple without repetitions of all the points of a disc is a subtuple of them. -/
theorem isSubtuple_tuple (hx : Function.Injective x) (hmem : ∀ i, x i ∈ D.points) :
    IsSubtuple (𝟙 (testScheme D.algebra)) D.tuple x :=
  ⟨hx, fun j => ⟨⟨x j, hmem j⟩, Category.id_comp _⟩⟩

/-- **With nothing punctured the functions are those of the disc of the tuple, and with everything
punctured those of the punctured disc.** -/
theorem exists_discFunctions_iso (hD : D.punctured = ∅) (hx : Function.Injective x)
    (hmem : ∀ i, x i ∈ D.points) (hall : ∀ p ∈ D.points, ∃ i, x i = p) :
    ∃ (χ : discFunctions D →ₐ[k] discRing x)
      (χK : discFunctions (punctureAll D) →ₐ[k] puncturedRing x),
      Function.Bijective χ ∧ Function.Bijective χK ∧
        (∀ s, χK (discFunctionsMap (toPunctureAll D) s) =
          algebraMap (discRing x) (puncturedRing x) (χ s)) ∧
        ∀ s, χ ((toPuncturedAt D.tuple D.puncturedLabels).hom s) =
          (isSubtuple_tuple hx hmem).discMap s := by
  classical
  let h := isSubtuple_tuple hx hmem
  let g : IsSubtuple (𝟙 (testScheme D.algebra)) x D.tuple :=
    ⟨Subtype.val_injective, fun p => (hall p.1 p.2).imp fun i hi =>
      (Category.id_comp _).trans hi⟩
  have hxx : IsSubtuple (𝟙 (testScheme D.algebra)) x x :=
    ⟨hx, fun j => ⟨j, Category.id_comp _⟩⟩
  have hDD : IsSubtuple (𝟙 (testScheme D.algebra)) D.tuple D.tuple :=
    ⟨Subtype.val_injective, fun j => ⟨j, Category.id_comp _⟩⟩
  have hgh : g.discMap ≫ h.discMap = 𝟙 _ :=
    (hxx.discMap_comp g h (Category.id_comp _).symm).symm.trans (hxx.discMap_id rfl)
  have hhg : h.discMap ≫ g.discMap = 𝟙 _ :=
    (hDD.discMap_comp h g (Category.id_comp _).symm).symm.trans (hDD.discMap_id rfl)
  have : IsIso h.discMap := ⟨g.discMap, hhg, hgh⟩
  -- the disc
  have hb := LanglandsSpectral.bijective_toPuncturedAt (D := D) hD
  have : IsIso (toPuncturedAt D.tuple D.puncturedLabels) :=
    (ConcreteCategory.isIso_iff_bijective _).2 hb
  let e := inv (toPuncturedAt D.tuple D.puncturedLabels) ≫ h.discMap
  have he : toPuncturedAt D.tuple D.puncturedLabels ≫ e = h.discMap :=
    IsIso.hom_inv_id_assoc _ _
  have hstr : (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ discBaseMap D.tuple ≫ h.discMap =
      CommRingCat.ofHom (algebraMap k (discRing x)) := by
    rw [h.discBaseMap_discMap]
    exact (algebraMap_discRing_eq x).symm
  let χ : discFunctions D →ₐ[k] discRing x :=
    { toRingHom := e.hom
      commutes' := fun r => by
        refine Eq.trans ?_ (DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hstr) r)
        show e.hom (D.functionsStructureMap.hom r) = _
        rw [← CommRingCat.comp_apply, PuncturedDiscData.functionsStructureMap, Category.assoc,
          Category.assoc, he] }
  -- the punctured disc
  have hall' : ∀ {ι : Type u} [Fintype ι] (z : ι → ((Spec (.of D.algebra)).asOver
      (Spec (.of k)) ⟶ X)) (i : Spec (discRing z) ⟶ _) (hi : IsDiscInclusion z i) (P : Set ι),
      (∀ p, p ∈ P) → puncturedAt z P = (show (Spec (discRing z)).Opens from puncturedDisc z) := by
    intro ι _ z i hi P hP
    have e₁ : puncturedAt z (Set.range (id : ι → ι)) = puncturedDisc z :=
      (hi.preimage_graphsComplementOpens id).symm.trans hi.preimage_compl_support
    have e₂ : P = Set.range (id : ι → ι) := Set.ext fun p => iff_of_true (hP p) ⟨p, rfl⟩
    exact (congrArg (puncturedAt z) e₂).trans e₁
  have hV : puncturedAt x (Set.univ : Set I) =
      (show (Spec (discRing x)).Opens from puncturedDisc x) :=
    hall' x _ (isDiscInclusion_discInclusion x) _ fun p => trivial
  have hle : (show (Spec (discRing x)).Opens from puncturedDisc x) ≤
      Spec.map h.discMap ⁻¹ᵁ puncturedAt D.tuple (punctureAll D).puncturedLabels := by
    rw [← hV]
    refine h.puncturedAt_le fun p hp => Or.inl ?_
    obtain ⟨i, hi⟩ := hall p.1 p.2
    exact ⟨i, Set.mem_univ i, (Category.id_comp _).trans hi.symm⟩
  have hge : puncturedAt D.tuple (punctureAll D).puncturedLabels ≤
      Spec.map g.discMap ⁻¹ᵁ (show (Spec (discRing x)).Opens from puncturedDisc x) := by
    rw [← hV]
    exact g.puncturedAt_le fun i _ => Or.inl
      ⟨⟨x i, hmem i⟩, hmem i, Category.id_comp _⟩
  let eK := (Spec.map h.discMap).appLE _ _ hle
  let eK' := (Spec.map g.discMap).appLE _ _ hge
  have : IsIso eK := by
    refine ⟨eK', ?_, ?_⟩
    · exact (appLE_eq_comp (φ := 𝟙 _) (((Spec.map_comp _ _).symm.trans
        ((congrArg Spec.map hhg).trans (Spec.map_id _))).symm) hle hge
        le_rfl).symm.trans (appLE_id _)
    · exact (appLE_eq_comp (φ := 𝟙 _) (((Spec.map_comp _ _).symm.trans
        ((congrArg Spec.map hgh).trans (Spec.map_id _))).symm) hge hle
        le_rfl).symm.trans (appLE_id _)
  have hsq : toPuncturedAt D.tuple (punctureAll D).puncturedLabels ≫ eK =
      h.discMap ≫ CommRingCat.ofHom (algebraMap (discRing x) (puncturedRing x)) := by
    refine (ΓSpecIso_inv_appLE h.discMap hle).trans (congrArg (h.discMap ≫ ·) ?_)
    ext s
    rw [IsAffineOpen.algebraMap_Spec_obj]
    rfl
  let χK : discFunctions (punctureAll D) →ₐ[k] puncturedRing x :=
    { toRingHom := eK.hom
      commutes' := fun r => by
        show eK.hom ((punctureAll D).functionsStructureMap.hom r) =
          algebraMap (discRing x) (puncturedRing x) (algebraMap k (discRing x) r)
        have hstr' : (punctureAll D).functionsStructureMap ≫ eK =
            CommRingCat.ofHom (algebraMap k (discRing x)) ≫
              CommRingCat.ofHom (algebraMap (discRing x) (puncturedRing x)) := by
          rw [← hstr, PuncturedDiscData.functionsStructureMap]
          exact congrArg (fun m => (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫
            discBaseMap D.tuple ≫ m) hsq
        exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hstr') r }
  refine ⟨χ, χK, ConcreteCategory.bijective_of_isIso e, ConcreteCategory.bijective_of_isIso eK,
    fun s => ?_, fun s => DFunLike.congr_fun (congrArg CommRingCat.Hom.hom he) s⟩
  obtain ⟨s, rfl⟩ := hb.2 s
  have hto : toPuncturedAt D.tuple D.puncturedLabels ≫
      PuncturedDiscData.functionsMap (toPunctureAll D) =
        toPuncturedAt D.tuple (punctureAll D).puncturedLabels := by
    refine (ΓSpecIso_inv_appLE (PuncturedDiscData.isSubtuple (toPunctureAll D)).discMap
      (PuncturedDiscData.puncturedAt_le (toPunctureAll D))).trans ?_
    rw [(PuncturedDiscData.isSubtuple (toPunctureAll D)).discMap_id
      (PuncturedDiscData.testHom_id D.algebra)]
    exact Category.id_comp _
  have key : toPuncturedAt D.tuple D.puncturedLabels ≫
      PuncturedDiscData.functionsMap (toPunctureAll D) ≫ eK =
        toPuncturedAt D.tuple D.puncturedLabels ≫ e ≫
          CommRingCat.ofHom (algebraMap (discRing x) (puncturedRing x)) :=
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ eK) hto)).trans (hsq.trans
      ((congrArg (· ≫ _) he).symm.trans (Category.assoc _ _ _)))
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom key) s

variable {D' : PuncturedDiscData X}
  {y : I → ((Spec (.of D'.algebra)).asOver (Spec (.of k)) ⟶ X)}

/-- **The identifications respect changes of parameters.** -/
theorem discFunctions_natural (hD : D.punctured = ∅) (hx : Function.Injective x)
    (hmem : ∀ i, x i ∈ D.points) (hy' : Function.Injective y) (hmem' : ∀ i, y i ∈ D'.points)
    {χ : discFunctions D →ₐ[k] discRing x} {χ' : discFunctions D' →ₐ[k] discRing y}
    (hχ : ∀ s, χ ((toPuncturedAt D.tuple D.puncturedLabels).hom s) =
      (isSubtuple_tuple hx hmem).discMap s)
    (hχ' : ∀ s, χ' ((toPuncturedAt D'.tuple D'.puncturedLabels).hom s) =
      (isSubtuple_tuple hy' hmem').discMap s)
    (f : D ⟶ D') (hy : ∀ j, y j = algHomEquivSpec f.map.hom ≫ x j) (s : discFunctions D) :
    χ' (discFunctionsMap f s) = discHom hy (χ s) := by
  obtain ⟨s, rfl⟩ := (LanglandsSpectral.bijective_toPuncturedAt hD).2 s
  have hto : toPuncturedAt D.tuple D.puncturedLabels ≫ PuncturedDiscData.functionsMap f =
      (PuncturedDiscData.isSubtuple f).discMap ≫ toPuncturedAt D'.tuple D'.puncturedLabels :=
    ΓSpecIso_inv_appLE (PuncturedDiscData.isSubtuple f).discMap (PuncturedDiscData.puncturedAt_le f)
  have hm : algHomEquivSpec f.map.hom = testHom f.map := rfl
  have hxy : IsSubtuple (testHom f.map) x y := ⟨hy', fun j => ⟨j, (hy j).symm⟩⟩
  have hDy : IsSubtuple (testHom f.map) D.tuple y :=
    ⟨hy', fun j => ⟨⟨x j, hmem j⟩, (hy j).symm⟩⟩
  have hdisc : ∀ t, discHom hy t = hxy.discMap t := by
    obtain rfl : y = fun j => algHomEquivSpec f.map.hom ≫ x j := funext hy
    intro t
    show (discHom hy).toRingHom t = _
    rw [toRingHom_discHom, discRingHom_eq]
    obtain ⟨h', -, he⟩ := LanglandsSpectral.exists_discMap_eq_comp
      (fun i => ⟨i, rfl⟩) hxy
    exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
      ((he.trans (by rw [h'.discMap_id rfl, Category.comp_id]; rfl)).symm)) t
  have key : (PuncturedDiscData.isSubtuple f).discMap ≫ (isSubtuple_tuple hy' hmem').discMap =
      (isSubtuple_tuple hx hmem).discMap ≫ hxy.discMap :=
    (hDy.discMap_comp (PuncturedDiscData.isSubtuple f) (isSubtuple_tuple hy' hmem')
      (Category.id_comp _).symm).symm.trans
        (hDy.discMap_comp (isSubtuple_tuple hx hmem) hxy (Category.comp_id _).symm)
  show χ' ((PuncturedDiscData.functionsMap f).hom _) = _
  rw [hχ]
  refine ((congrArg χ' (DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hto) s)).trans
    (hχ' _)).trans (Eq.trans ?_ (hdisc _).symm)
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom key) s

/-- The identifications respect changes of parameters on the punctured discs. -/
theorem puncturedFunctions_natural
    {χ : discFunctions D →ₐ[k] discRing x} {χ' : discFunctions D' →ₐ[k] discRing y}
    {χK : discFunctions (punctureAll D) →ₐ[k] puncturedRing x}
    {χK' : discFunctions (punctureAll D') →ₐ[k] puncturedRing y}
    (hχb : Function.Bijective χ) (hKb : Function.Bijective χK)
    (hK : ∀ s, χK (discFunctionsMap (toPunctureAll D) s) =
      algebraMap (discRing x) (puncturedRing x) (χ s))
    (hK' : ∀ s, χK' (discFunctionsMap (toPunctureAll D') s) =
      algebraMap (discRing y) (puncturedRing y) (χ' s))
    {f : D ⟶ D'} (f' : punctureAll D ⟶ punctureAll D') (hf : f'.map = f.map)
    (hy : ∀ j, y j = algHomEquivSpec f.map.hom ≫ x j)
    (hnat : ∀ s, χ' (discFunctionsMap f s) = discHom hy (χ s))
    (s : discFunctions (punctureAll D)) :
    χK' (discFunctionsMap f' s) = puncturedHom hy (χK s) := by
  have hw : toPunctureAll D ≫ f' = f ≫ toPunctureAll D' :=
    PuncturedDiscData.Hom.ext ((Category.id_comp _).trans (hf.trans (Category.comp_id _).symm))
  have hmap : ∀ t, discFunctionsMap f' (discFunctionsMap (toPunctureAll D) t) =
      discFunctionsMap (toPunctureAll D') (discFunctionsMap f t) := fun t => by
    have := congrArg (fun m => (PuncturedDiscData.functionsFunctor.map m).hom t) hw
    simpa only [Functor.map_comp, CommAlgCat.comp_apply] using this
  let e := AlgEquiv.ofBijective χK hKb
  let e₀ := AlgEquiv.ofBijective χ hχb
  have key : (χK'.comp (discFunctionsMap f')).comp e.symm.toAlgHom = puncturedHom hy := by
    apply algHomEquivSpec.injective
    have : Mono (puncturedι x) := Over.mono_of_mono_left _
    refine (cancel_mono (puncturedι x)).1 ?_
    rw [← algHomEquivSpec_comp, ← algHomEquivSpec_comp]
    refine congrArg algHomEquivSpec (AlgHom.ext fun t => ?_)
    obtain ⟨t, rfl⟩ := hχb.2 t
    show χK' (discFunctionsMap f' (e.symm (algebraMap _ _ (χ t)))) =
      puncturedHom hy (algebraMap _ _ (χ t))
    rw [← hK, show e.symm (χK _) = discFunctionsMap (toPunctureAll D) t from
      e.symm_apply_apply _, hmap, hK', hnat, hK, puncturedHom_algebraMap]
  refine Eq.trans ?_ (DFunLike.congr_fun key (χK s))
  show _ = χK' (discFunctionsMap f' (e.symm (e s)))
  rw [e.symm_apply_apply]

end LanglandsTheory.PointsDescend
