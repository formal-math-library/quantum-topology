import Canon.Lemmas.DerivedGeometry.Postnikov.SplitSelf
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.Pullback.ExtendedComplexes

/-!
# Extensions by complexes as a family over semifree algebras

Let `S₀` be a semifree algebra with `e : H₀(S₀) ≅ K`.  A diagram `D` of complexes of `K`-modules
gives for every semifree algebra `S` under `S₀` the diagram of the algebras
`H₀(S) ⊕ (H₀(S) ⊗_K D)`; at `S₀` this is the diagram of the `K ⊕ D`.

## Main definitions and results

* `LanglandsSpectral.extensionFamily`, `LanglandsSpectral.extensionUnit`: the family and the map
  to its apexes.
* `LanglandsSpectral.levelUnit_extensionUnit`: the maps to the other levels.
* `LanglandsSpectral.exists_extensionFamily_comparison`: the member at `S₀`.
-/

universe u

open CategoryTheory Limits TrivSqZeroExt CommDGAlgCat DerivedGeometry

noncomputable section

namespace LanglandsSpectral

open ComplexTotal (component)

section Inl

variable {k : Type u} [CommRing k] {T T' : Type u} [CommRing T] [Algebra k T] [CommRing T']
  [Algebra k T'] {C : ChainComplex (ModuleCat.{u} T) ℕ} {C' : ChainComplex (ModuleCat.{u} T') ℕ}

/-- The maps of extensions on the algebras. -/
theorem complexExtensionMap_inl (φ : T →ₐ[k] T') (f : ∀ n, C.X n →+ C'.X n)
    (hf : ∀ n t c, f n (t • c) = φ t • f n c)
    (hd : ∀ n c, f n ((C.d (n + 1) n).hom c) = (C'.d (n + 1) n).hom (f (n + 1) c)) (t : T) :
    (complexExtensionMap φ f hf hd).hom.toAlgHom (inl t : TrivSqZeroExt T (ComplexTotal C)) =
      (inl (φ t) : TrivSqZeroExt T' (ComplexTotal C')) :=
  TrivSqZeroExt.ext ((fst_complexAlgHom φ f hf _).trans (by simp))
    ((snd_complexAlgHom φ f hf _).trans (by simp))

end Inl

variable {k : Type u} [CommRing k] {K : Type u} [CommRing K] [Algebra k K]
  {S₀ : StrictSemifree k} (e : S₀.obj.zeroHomology ≃ₐ[k] K)

/-- The extension by an extended complex at a semifree algebra. -/
abbrev underExtension (C : ChainComplex (ModuleCat.{u} K) ℕ) (c : Under S₀) : CommDGAlgCat.{u} k :=
  complexExtension k (extendedComplex (underZeroMap e c) C)

/-- The map of extensions of a map under `S₀`. -/
abbrev underExtensionMap (C : ChainComplex (ModuleCat.{u} K) ℕ) {c c' : Under S₀} (f : c ⟶ c') :
    underExtension e C c ⟶ underExtension e C c' :=
  extendedMap (zeroHomologyMap f.right.hom) (zeroHomologyMap_comp_underZeroMap f) C

/-- The map by classes of degree zero to the extension. -/
def underExtensionUnit (C : ChainComplex (ModuleCat.{u} K) ℕ) (c : Under S₀) :
    c.right.obj ⟶ underExtension e C c :=
  ObjectProperty.homMk
    { toAlgHom := (inlAlgHom k _ (ComplexTotal (extendedComplex (underZeroMap e c) C))).comp
        c.right.generators.classZero
      map_mem := fun hx => ⟨fun hi => (fst_inl _ _).trans
          (c.right.generators.classZero_of_ne hi hx), fun i _ =>
          (congrArg (component i) (snd_inl _ _)).trans (map_zero _)⟩
      map_d := fun x => (congrArg inl (c.right.generators.classZero_d x)).trans
        ((inl_zero _).trans (((congrArg inr ((congrArg (ComplexTotal.d _) (snd_inl _ _)).trans
          (map_zero _))).trans (inr_zero _)).symm)) }

/-- The units are natural. -/
theorem underExtensionUnit_naturality (C : ChainComplex (ModuleCat.{u} K) ℕ) {c c' : Under S₀}
    (f : c ⟶ c') :
    f.right.hom ≫ underExtensionUnit e C c' =
      underExtensionUnit e C c ≫ underExtensionMap e C f :=
  hom_ext_apply fun x => by
    have h : c'.right.generators.classZero (f.right.hom.hom.toAlgHom x) =
        zeroHomologyMap f.right.hom (c.right.generators.classZero x) :=
      (classZero_map c'.right.generators c.right.generators f.right.hom x).trans
        (AlgHom.congr_fun (mapZeroHomology_eq_zeroHomologyMap f.right.hom) _)
    refine Eq.trans ?_ (complexExtensionMap_inl _ _
      (fun n t y => ExtendedModule.map_smul _ (zeroHomologyMap_comp_underZeroMap f) t y)
      (fun n y => ExtendedModule.map_mapLinear _ (zeroHomologyMap_comp_underZeroMap f)
        (C.d (n + 1) n).hom y) (c.right.generators.classZero x)).symm
    exact congrArg inl h

/-- The units commute with the maps of extensions over one algebra. -/
theorem underExtensionUnit_comp {C C' : ChainComplex (ModuleCat.{u} K) ℕ} (g : C ⟶ C')
    (c : Under S₀) :
    underExtensionUnit e C c ≫
        (complexExtensionFunctor k).map ((extendComplexes (underZeroMap e c)).map g) =
      underExtensionUnit e C' c :=
  hom_ext_apply fun x =>
    complexExtensionMap_inl (AlgHom.id k _) _
      (fun n t y => (((extendComplexes (underZeroMap e c)).map g).f n).hom.map_smul t y)
      (fun n y => congrArg (fun h => h.hom y)
        (((extendComplexes (underZeroMap e c)).map g).comm (n + 1) n).symm)
      (c.right.generators.classZero x)

variable {J : Type} [SmallCategory J] (D : J ⥤ ChainComplex (ModuleCat.{u} K) ℕ)

/-- **The extensions by a diagram of complexes over the semifree algebras under `S₀`.** -/
def extensionFamily : Under S₀ ⥤ (J ⥤ CommDGAlgCat.{u} k) where
  obj c := extendedSquares (underZeroMap e c) D
  map f := extendedSquaresMap D (zeroHomologyMap f.right.hom) (zeroHomologyMap_comp_underZeroMap f)
  map_id _ := NatTrans.ext (funext fun j =>
    complexExtensionMap_eq_id _ _ _
      (fun n x => ExtendedModule.map_mapLinear _ _ ((D.obj j).d (n + 1) n).hom x)
      (fun a => AlgHom.congr_fun zeroHomologyMap_id a)
      fun _ x => ExtendedModule.map_id (fun a => AlgHom.congr_fun zeroHomologyMap_id a) _ x)
  map_comp f g := NatTrans.ext (funext fun j =>
    complexExtensionMap_eq_comp _ _ _
      (fun n x => ExtendedModule.map_mapLinear _ _ ((D.obj j).d (n + 1) n).hom x) _ _ _
      (fun n x => ExtendedModule.map_mapLinear _ _ ((D.obj j).d (n + 1) n).hom x) _ _ _
      (fun n x => ExtendedModule.map_mapLinear _ _ ((D.obj j).d (n + 1) n).hom x)
      (fun a => AlgHom.congr_fun (zeroHomologyMap_comp f.right.hom g.right.hom) a)
      fun _ x => ExtendedModule.map_comp _ _ _
        (fun a => AlgHom.congr_fun (zeroHomologyMap_comp f.right.hom g.right.hom) a) _ _ _ x)

/-- The levels are connective. -/
theorem extensionFamily_connective (j : J) (c : Under S₀) :
    ∀ i < 0, (((extensionFamily e D).flip.obj j).obj c).obj.deg i = ⊥ :=
  complexExtension_connective k _

section Cones

variable {J : Type} [SmallCategory J]
  (D : WithInitial J ⥤ ChainComplex (ModuleCat.{u} K) ℕ)

/-- **The map to the apexes.** -/
def extensionUnit : underInclusion S₀ ⟶ (extensionFamily e D).flip.obj WithInitial.star where
  app c := underExtensionUnit e (D.obj WithInitial.star) c
  naturality _ _ f := underExtensionUnit_naturality e (D.obj WithInitial.star) f

/-- The maps to the levels are the units. -/
theorem levelUnit_extensionUnit (l : WithInitial J) (c : Under S₀) :
    (levelUnit (extensionUnit e D) l).app c = underExtensionUnit e (D.obj l) c :=
  underExtensionUnit_comp e (D.map (WithInitial.starInitial.to l)) c

/-- **The member at `S₀` is the diagram of the extensions of `K`**, up to maps bijective on
homology. -/
theorem exists_extensionFamily_comparison :
    ∃ α : D ⋙ complexExtensionFunctor k ⟶ (extensionFamily e D).obj (Under.mk (𝟙 S₀)),
      ∀ l, IsHomologyBijective (α.app l) := by
  let φ := underZeroMap e (Under.mk (𝟙 S₀))
  have hφ : Function.Bijective φ :=
    (show Function.Bijective (zeroHomologyMap (𝟙 S₀.obj)) by
      rw [zeroHomologyMap_id]; exact Function.bijective_id).comp e.symm.bijective
  let f : ∀ (C : ChainComplex (ModuleCat.{u} K) ℕ) n, C.X n →+ (extendedComplex φ C).X n :=
    fun C n => (ExtendedModule.oneTmul φ (C.X n)).toAddMonoidHom
  have hf : ∀ C n t x, f C n (t • x) = φ t • f C n x :=
    fun C n t x => (ExtendedModule.oneTmul φ (C.X n)).map_smulₛₗ t x
  let app : ∀ l, complexExtension k (D.obj l) ⟶ complexExtension k (extendedComplex φ (D.obj l)) :=
    fun l => complexExtensionMap φ (f (D.obj l)) (hf _) fun n x => rfl
  refine ⟨{ app := app, naturality := fun l l' u => ?_ }, fun l => ?_⟩
  · let F : ∀ n, (D.obj l).X n →+ (extendedComplex φ (D.obj l')).X n := fun n =>
      (f (D.obj l') n).comp ((D.map u).f n).hom.toAddMonoidHom
    have hF : ∀ n t x, F n (t • x) = φ t • F n x := fun n t x =>
      (congrArg (f (D.obj l') n) (((D.map u).f n).hom.map_smul t x)).trans (hf _ n t _)
    have hd : ∀ n x, F n (((D.obj l).d (n + 1) n).hom x) =
        ((extendedComplex φ (D.obj l')).d (n + 1) n).hom (F (n + 1) x) := fun n x =>
      congrArg (f (D.obj l') n) (congrArg (fun g => g.hom x) ((D.map u).comm (n + 1) n).symm)
    exact (complexExtensionMap_eq_comp _ _ _
      (fun n x => congrArg (fun g => g.hom x) ((D.map u).comm (n + 1) n).symm)
      _ _ _ _ φ F hF hd (fun _ => rfl) fun n x => rfl).symm.trans
      (complexExtensionMap_eq_comp _ _ _ _ _ _ _
        (fun n x => congrArg (fun g => g.hom x)
          (((extendComplexes φ).map (D.map u)).comm (n + 1) n).symm)
        φ F hF hd (fun _ => rfl) fun n x => rfl)
  · let R := extendedComplex φ (D.obj l)
    have hb : ∀ n, Function.Bijective (f (D.obj l) n) := fun n =>
      ExtendedModule.bijective_oneTmul hφ _
    have hinj : Function.Injective (complexAlgHom φ (f (D.obj l)) (hf _)) := fun x y hxy => by
      refine TrivSqZeroExt.ext (hφ.1 ?_) (ComplexTotal.ext fun n => (hb n).1 ?_)
      · have h := congrArg TrivSqZeroExt.fst hxy
        rwa [fst_complexAlgHom, fst_complexAlgHom] at h
      · have h := congrArg (fun w => component n (TrivSqZeroExt.snd w)) hxy
        simp only [snd_complexAlgHom, component_totalMap] at h
        exact h
    have hsurj : Function.Surjective (totalMap (f (D.obj l))) := fun y => by
      induction y using ComplexTotal.induction_on with
      | h₀ => exact ⟨0, map_zero _⟩
      | hadd a b ha hb' =>
        obtain ⟨a', rfl⟩ := ha
        obtain ⟨b', rfl⟩ := hb'
        exact ⟨a' + b', map_add _ _ _⟩
      | hof n x =>
        obtain ⟨x', rfl⟩ := (hb n).2 x
        exact ⟨ComplexTotal.of n x', totalMap_of _ n x'⟩
    refine isHomologyBijective_of_surjective _ (fun y => ?_) fun a ha _ => ⟨0, map_zero _, ?_⟩
    · let z : TrivSqZeroExt _ (ComplexTotal R) := y
      obtain ⟨t, ht⟩ := hφ.2 z.fst
      obtain ⟨v, hv⟩ := hsurj z.snd
      refine ⟨(inl t + inr v : TrivSqZeroExt K (ComplexTotal (D.obj l))), ?_⟩
      show complexAlgHom φ (f (D.obj l)) (hf _) (inl t + inr v) = z
      exact TrivSqZeroExt.ext (by simp [ht]) (by simp [hv])
    · exact (hinj (ha.trans (map_zero _).symm)).symm.trans rfl

end Cones

end LanglandsSpectral

end
