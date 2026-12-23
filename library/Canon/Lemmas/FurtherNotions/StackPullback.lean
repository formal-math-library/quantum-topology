import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.PullbackTilde
import Canon.Lemmas.ClassicalLanglands.SquareRoot.PullbackComparisons
import Canon.Lemmas.StatementNotions.AmpleGenerator.SchemeModule
import Canon.Lemmas.StatementNotions.AmpleGenerator.SignCharacter

/-!
# Inverse images of modules on stacks

The inverse image of a module on a scheme can be taken in steps. The fibre of the module of `R/I` at
a point `R ⟶ S` is zero exactly if `I` generates the unit ideal of `S`. The sign character pulled
back along a character `χ` of a group is trivial exactly if `χ` is.

## Main results

* `FurtherNotions.StackPullback.ofQuasicoherentCompIso`: inverse images along a composite.
* `FurtherNotions.StackPullback.subsingleton_pullback_tilde_iff`: the fibres of `R/I`.
* `FurtherNotions.StackPullback.nonempty_pullback_signCharacter_iso_iff`: the sign character.
-/

noncomputable section

universe u v w

open CategoryTheory AlgebraicGeometry StackModule StatementNotions

namespace FurtherNotions.StackPullback

open Scheme.Modules hiding pullback

section SignCharacter

variable {k : Type u} [Field k] {H : Type v} [Group H]

/-- The inverse image of the sign character along a character `χ` is the structure sheaf exactly if
`χ` is trivial, unless `2 = 0`. -/
theorem nonempty_pullback_signCharacter_iso_iff [NeZero (2 : k)] (χ : H →* ℤˣ) :
    Nonempty ((signCharacter k).pullback ((𝟭 _).prod (SingleObj.mapHom _ _ χ)) ≅
      const _ (structureModule (Spec (CommRingCat.of k)))) ↔ χ = 1 := by
  let F : Over (Spec (CommRingCat.of k)) × SingleObj H ⥤ TrivialCovering k :=
    (𝟭 _).prod (SingleObj.mapHom _ _ χ)
  have hw : HasWeight ((signCharacter k).pullback F) (F ⋙ coveringSign k) 1 :=
    (hasWeight_signCharacter k).pullback F
  refine ⟨fun ⟨i⟩ => ?_, fun hχ => ?_⟩
  · have h0 : HasWeight (ofScheme (X := Over.mk (𝟙 (Spec (CommRingCat.of k))))
        (π := F ⋙ coveringBase k) (fun y => Over.mkIdTerminal.from _)
        (fun _ => Over.mkIdTerminal.hom_ext _ _) (structureModule (Spec (CommRingCat.of k))))
        (F ⋙ coveringSign k) 0 := hasWeight_ofScheme
    obtain ⟨j⟩ := h0.nonempty_iso hasWeight_const
    obtain ⟨e, he, hf⟩ := hw
    refine MonoidHom.ext fun h => (Int.units_eq_one_or (χ h)).resolve_right fun hs => ?_
    let t : Over (Spec (CommRingCat.of k)) × SingleObj H := (Over.mk (𝟙 _), SingleObj.star _)
    let σ : t ⟶ t := (𝟙 _, h)
    have hσ : mapSign (F ⋙ coveringSign k) σ = -1 := hs
    have h1 : -e t = e t := by
      refine Eq.trans ?_ (restrictSection_eq_self_of_iso (j ≪≫ i.symm) (s := σ) rfl (e t))
      refine Eq.trans ?_ (hf _ _ σ).symm
      rw [hσ, pow_one, Units.neg_smul, one_smul]
    have h2 : (2 : Γ(Spec (CommRingCat.of k), ⊤)) = 0 := two_eq_zero_of_neg_eq (he t) h1
    have h3 := congrArg (Scheme.ΓSpecIso (CommRingCat.of k)).hom h2
    rw [map_ofNat, map_zero] at h3
    exact NeZero.ne (2 : k) h3
  · obtain ⟨e, he, hf⟩ := hw
    have h0 : HasWeight ((signCharacter k).pullback F) (F ⋙ coveringSign k) 0 := by
      refine ⟨e, he, fun a b f => (hf a b f).trans ?_⟩
      have h1 : mapSign (F ⋙ coveringSign k) f = 1 := DFunLike.congr_fun hχ f.2
      rw [h1, one_pow, one_pow]
    exact h0.nonempty_iso hasWeight_const

end SignCharacter

section Composite

/-- The identifications along composites are associative, in the other direction. -/
theorem map_inv_comp_hom {S T U V : Scheme.{u}} {φ : S ⟶ T} {q : T ⟶ U} {p : S ⟶ U}
    (w : φ ≫ q = p) (g : U ⟶ V) {q' : T ⟶ V} (hq : q ≫ g = q') {p' : S ⟶ V} (hp : p ≫ g = p')
    (w' : φ ≫ q' = p') (M : V.Modules) :
    (Scheme.Modules.pullback φ).map (pullbackCompCongrIso hq M).inv ≫
      (pullbackCompCongrIso w ((Scheme.Modules.pullback g).obj M)).hom =
      (pullbackCompCongrIso w' M).hom ≫ (pullbackCompCongrIso hp M).inv := by
  rw [Iso.eq_comp_inv, Category.assoc, ← pullbackCompCongrIso_assoc φ q g w hq w' hp M,
    ← Functor.map_comp_assoc, Iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.id_comp]

variable {B : Scheme.{u}} {Y : Type w} [Category.{v} Y] {π : Y ⥤ Over B} {X X' : Over B}

section Left

variable {q : ∀ y, π.obj y ⟶ X'} {q' : ∀ y, π.obj y ⟶ X} {g : X' ⟶ X}

/-- A cone over the points of a stack is one for the maps of schemes beneath. -/
theorem left_comp_left (hq : ∀ {a b} (f : a ⟶ b), π.map f ≫ q b = q a) {a b : Y} (f : a ⟶ b) :
    (π.map f).left ≫ (q b).left = (q a).left :=
  congrArg CommaMorphism.left (hq f)

/-- A composite of maps over the base is a composite of the maps of schemes beneath. -/
theorem left_comp_left_of_comp_eq (h : ∀ y, q y ≫ g = q' y) (y : Y) :
    (q y).left ≫ g.left = (q' y).left :=
  congrArg CommaMorphism.left (h y)

/-- The comparison maps of the inverse image of a module on a scheme are the canonical isomorphisms
of inverse images along composites. -/
theorem ofQuasicoherent_map_eq (hq : ∀ {a b} (f : a ⟶ b), π.map f ≫ q b = q a)
    (M : X'.left.Modules) [M.IsQuasicoherent] {a b : Y} (f : a ⟶ b) :
    (ofQuasicoherent q hq M).map f = (pullbackCompCongrIso (left_comp_left hq f) M).hom :=
  ofQuasicoherent_map hq M f

end Left

variable (q : ∀ y, π.obj y ⟶ X') (hq : ∀ {a b} (f : a ⟶ b), π.map f ≫ q b = q a) (g : X' ⟶ X)
  (q' : ∀ y, π.obj y ⟶ X) (hq' : ∀ {a b} (f : a ⟶ b), π.map f ≫ q' b = q' a)
  (h : ∀ y, q y ≫ g = q' y) (M : X.left.Modules) [M.IsQuasicoherent]

/-- The canonical isomorphisms of inverse images along composites commute with the comparison maps
of the two inverse images. -/
theorem ofQuasicoherentCompIso_naturality {a b : Y} (f : a ⟶ b) :
    (Scheme.Modules.pullback (π.map f).left).map
        (pullbackCompCongrIso (left_comp_left_of_comp_eq h b) M).inv ≫
      (ofQuasicoherent q hq ((Scheme.Modules.pullback g.left).obj M)).map f =
    (ofQuasicoherent q' hq' M).map f ≫
      (pullbackCompCongrIso (left_comp_left_of_comp_eq h a) M).inv := by
  rw [ofQuasicoherent_map_eq, ofQuasicoherent_map_eq]
  exact map_inv_comp_hom (left_comp_left hq f) g.left (left_comp_left_of_comp_eq h b)
    (left_comp_left_of_comp_eq h a) (left_comp_left hq' f) M

/-- The inverse image along a composite is the inverse image of the inverse image. -/
def ofQuasicoherentCompIso :
    ofQuasicoherent q' hq' M ≅ ofQuasicoherent q hq ((Scheme.Modules.pullback g.left).obj M) :=
  isoMk (fun y => (pullbackCompCongrIso (left_comp_left_of_comp_eq h y) M).symm)
    (ofQuasicoherentCompIso_naturality q @hq g q' @hq' h M)

end Composite

section Affine

variable {R S : CommRingCat.{u}} (φ : R ⟶ S) (I : Ideal R)

/-- A base change of `R/I` along `R ⟶ S` is zero exactly if `I` generates the unit ideal. -/
theorem subsingleton_iff_of_isBaseChangeMap {N : Type u} [AddCommGroup N] [Module S N]
    {z : (R ⧸ I) →+ N} (hz : φ.hom.IsBaseChangeMap z) : Subsingleton N ↔ I.map φ.hom = ⊤ := by
  constructor
  · intro h
    obtain ⟨f, hf, -⟩ := hz.existsUnique (S ⧸ I.map φ.hom)
      (Ideal.quotientMap _ φ.hom Ideal.le_comap_map).toAddMonoidHom fun r x => by
        obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
        exact congrArg (Ideal.Quotient.mk _) (map_mul φ.hom r y)
    refine Ideal.Quotient.subsingleton_iff.1 (subsingleton_of_zero_eq_one ?_)
    have h1 := hf 1
    rw [Subsingleton.elim (z 1) 0, map_zero] at h1
    exact h1.trans (map_one (Ideal.quotientMap _ φ.hom Ideal.le_comap_map))
  · intro h
    have h1 : I.map φ.hom ≤ Submodule.comap (LinearMap.toSpanSingleton S N (z 1)) ⊥ :=
      Ideal.map_le_iff_le_comap.2 fun i hi => by
        change φ.hom i • z 1 = 0
        rw [← hz.map_smul, ← map_zero z]
        exact congrArg z ((Algebra.algebraMap_eq_smul_one i).symm.trans
          (Ideal.Quotient.eq_zero_iff_mem.2 hi))
    have h2 : z 1 = 0 := (one_smul S (z 1)).symm.trans (h1 (h ▸ Submodule.mem_top : (1 : S) ∈ _))
    have h3 : Submodule.span S (Set.range z) ≤ ⊥ := Submodule.span_le.2 <| by
      rintro _ ⟨x, rfl⟩
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
      have hy : Ideal.Quotient.mk I y = y • (1 : R ⧸ I) := Algebra.algebraMap_eq_smul_one y
      change z _ = 0
      rw [hy, hz.map_smul, h2, smul_zero]
    exact subsingleton_of_forall_eq 0 fun n => h3 (hz.span_range ▸ Submodule.mem_top)

/-- The fibre of the module of `R/I` at `R ⟶ S` is zero exactly if `I` generates the unit ideal. -/
theorem subsingleton_pullback_tilde_iff :
    Subsingleton Γ((Scheme.Modules.pullback (Spec.map φ)).obj
      (tilde (ModuleCat.of R (R ⧸ I))), ⊤) ↔ I.map φ.hom = ⊤ :=
  subsingleton_iff_of_isBaseChangeMap φ I (isBaseChangeMap_pullbackTildeUnit φ _)

end Affine

end FurtherNotions.StackPullback
