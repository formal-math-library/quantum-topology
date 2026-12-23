import Canon.Lemmas.GeometricCanonicalBasis.Comparison.Cartan
import Canon.Lemmas.GeometricCanonicalBasis.OpenCover
import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected

/-!
# Affine covers in the pro-étale site

Every cover of an affine object of the pro-étale site of a scheme is refined by a finite family of
affine objects. Its disjoint union is again affine, and a sheaf takes disjoint unions to products.
So sections of a quotient sheaf over an affine object lift on a cover by one affine object.

## Main definitions

* `affineObjects`: the affine objects of the pro-étale site.
* `disjointUnion`: disjoint unions in the pro-étale site.

## Main results

* `exists_affine_refinement`: affine refinements of covers.
* `existsUnique_disjointUnion`: the sections of a sheaf over a disjoint union.
* `hasEnoughCovers_affineObjects`, `hasEnoughCovers_top`: the condition of Cartan's criterion.
-/

universe w u

open CategoryTheory Limits Opposite AlgebraicGeometry

noncomputable section

namespace ComparisonTheorems.GeometricCanonicalBasis

variable {X : Scheme.{u}}

/-- The affine objects of the pro-étale site. -/
def affineObjects (X : Scheme.{u}) : ObjectProperty X.ProEt := fun U ↦ IsAffine U.left

/-- Fibre products in the pro-étale site are fibre products of schemes. -/
theorem isPullback_left {U V W : X.ProEt} (f : W ⟶ U) (p : V ⟶ U) :
    IsPullback (pullback.fst f p).left (pullback.snd f p).left f.left p.left :=
  (IsPullback.of_hasPullback f p).map (Scheme.ProEt.forget X ⋙ Over.forget X)

/-- The fibre product of affine objects over an affine object is affine. -/
theorem isAffine_pullback {U V W : X.ProEt} (f : W ⟶ U) (p : V ⟶ U) (hU : IsAffine U.left)
    (hV : IsAffine V.left) (hW : IsAffine W.left) : IsAffine (pullback f p).left :=
  .of_isIso (isPullback_left f p).isoPullback.hom

section Sigma

variable {ι : Type w} [Small.{u} ι] (V : ι → X.ProEt)

set_option backward.isDefEq.respectTransparency.types false in
instance : WeaklyEtale (Sigma.desc fun i ↦ (V i).hom) :=
  IsZariskiLocalAtSource.sigmaDesc fun i ↦ (V i).prop

/-- The disjoint union of objects of the pro-étale site. -/
def disjointUnion : X.ProEt := .mk (Sigma.desc fun i ↦ (V i).hom)

/-- The inclusion of an object in the disjoint union. -/
def disjointUnionι (i : ι) : V i ⟶ disjointUnion V :=
  MorphismProperty.Over.homMk (Sigma.ι (fun i ↦ (V i).left) i) (Sigma.ι_desc _ _)

/-- The map of a disjoint union. -/
def disjointUnionDesc {U : X.ProEt} (f : ∀ i, V i ⟶ U) : disjointUnion V ⟶ U :=
  MorphismProperty.Over.homMk (Sigma.desc fun i ↦ (f i).left) (Sigma.hom_ext _ _ fun i ↦ by
    have h : (f i).left ≫ U.hom = (V i).hom := Over.w (f i).hom
    exact (Sigma.ι_desc_assoc _ _ _).trans (h.trans (Sigma.ι_desc (fun i ↦ (V i).hom) i).symm))

/-- The map of a disjoint union restricts to the given map on each of its parts. -/
lemma disjointUnionι_desc {U : X.ProEt} (f : ∀ i, V i ⟶ U) (i : ι) :
    disjointUnionι V i ≫ disjointUnionDesc V f = f i :=
  MorphismProperty.Over.Hom.ext (Sigma.ι_desc _ _)

/-- Two maps of a disjoint union are equal if they agree on each of its parts. -/
lemma disjointUnion_hom_ext {V : ι → X.ProEt} {U : X.ProEt} {f g : disjointUnion V ⟶ U}
    (h : ∀ i, disjointUnionι V i ≫ f = disjointUnionι V i ≫ g) : f = g :=
  MorphismProperty.Over.Hom.ext (Sigma.hom_ext _ _ fun i ↦ congr_arg (fun f ↦ f.left) (h i))

set_option backward.isDefEq.respectTransparency.types false in
/-- The inclusions in a disjoint union are a cover. -/
lemma generate_disjointUnionι_mem :
    Sieve.generate (Presieve.ofArrows V (disjointUnionι V)) ∈
      Scheme.ProEt.topology X (disjointUnion V) := by
  refine Precoverage.generate_mem_toGrothendieck ?_
  unfold Scheme.ProEt.precoverage
  rw [Precoverage.mem_comap_iff, Presieve.map_ofArrows]
  exact Scheme.zariskiPrecoverage_le_propQCPrecoverage _
    (sigmaOpenCover fun i ↦ (V i).left).mem₀

variable {V} {G : X.ProEtᵒᵖ ⥤ AddCommGrpCat.{u + 1}}
  (hG : Presheaf.IsSheaf (Scheme.ProEt.topology X) G)

include hG

/-- A sheaf takes disjoint unions to products. -/
theorem existsUnique_disjointUnion (s : ∀ i, G.obj (op (V i))) :
    ∃! t : G.obj (op (disjointUnion V)), ∀ i, G.map (disjointUnionι V i).op t = s i := by
  have h := (isSheaf_iff_isSheaf_of_type _ _).1
    ((Presheaf.isSheaf_iff_isSheaf_forget _ G (forget AddCommGrpCat)).1 hG)
  refine (Presieve.isSheafFor_arrows_iff _ _).1 (h.isSheafFor _ (generate_disjointUnionι_mem V)) s
    fun i j Z a b hab ↦ ?_
  have hab' : a.left ≫ Sigma.ι (fun i ↦ (V i).left) i = b.left ≫ Sigma.ι (fun i ↦ (V i).left) j :=
    congr_arg (fun f ↦ f.left) hab
  by_cases hij : i = j
  · subst hij
    rw [MorphismProperty.Over.Hom.ext ((cancel_mono _).1 hab')]
  · have : IsEmpty Z.left := ⟨fun z ↦
      (disjoint_opensRange_sigmaι (fun i ↦ (V i).left) i j hij).le_bot
        (x := Sigma.ι (fun i ↦ (V i).left) i (a.left z)) ⟨⟨a.left z, rfl⟩, ⟨b.left z, by
          rw [← Scheme.Hom.comp_apply, ← hab', Scheme.Hom.comp_apply]⟩⟩⟩
    exact (h.isSeparated _ (Scheme.ProEt.bot_mem_topology Z)).ext fun _ _ hf ↦ hf.elim

omit hG in
/-- Sections of a quotient sheaf that lift on a family of objects lift on its disjoint union. -/
lemma exists_app_disjointUnion_eq {G H : Sheaf (Scheme.ProEt.topology X) AddCommGrpCat.{u + 1}}
    (g : G ⟶ H) {U : X.ProEt} {f : ∀ i, V i ⟶ U} {s : H.obj.obj (op U)}
    (h : ∀ i, ∃ t, g.hom.app _ t = H.obj.map (f i).op s) :
    ∃ t, g.hom.app _ t = H.obj.map (disjointUnionDesc V f).op s := by
  choose t ht using h
  obtain ⟨t, ht', -⟩ := existsUnique_disjointUnion G.property t
  refine ⟨t, (existsUnique_disjointUnion H.property fun i ↦ H.obj.map (f i).op s).unique
    (fun i ↦ ?_) fun i ↦ ?_⟩
  · rw [← NatTrans.naturality_apply, ht']
    exact ht i
  · rw [← disjointUnionι_desc V f i, op_comp, H.obj.map_comp]
    rfl

end Sigma

set_option backward.isDefEq.respectTransparency.types false in
/-- A surjective map of affine objects is a cover. -/
lemma generate_singleton_mem {U V : X.ProEt} (p : V ⟶ U) (hU : IsAffine U.left)
    (hV : IsAffine V.left) [Surjective p.left] :
    Sieve.generate (Presieve.singleton p) ∈ Scheme.ProEt.topology X U := by
  refine Precoverage.generate_mem_toGrothendieck ?_
  unfold Scheme.ProEt.precoverage
  rw [Precoverage.mem_comap_iff, Presieve.map_singleton]
  have : WeaklyEtale (p.left ≫ U.hom) := by
    have h : p.left ≫ U.hom = V.hom := Over.w p.hom
    rw [h]
    exact V.prop
  exact Scheme.Hom.singleton_mem_propQCPrecoverage (f := p.left) (WeaklyEtale.of_comp p.left U.hom)

set_option backward.isDefEq.respectTransparency.types false in
/-- Every cover of an affine object is refined by a finite family of affine objects that is
jointly surjective. -/
theorem exists_affine_refinement {U : X.ProEt} (hU : IsAffine U.left) {S : Sieve U}
    (hS : S ∈ Scheme.ProEt.topology X U) : ∃ (n : ℕ) (V : Fin n → X.ProEt) (f : ∀ i, V i ⟶ U),
      (∀ i, IsAffine (V i).left) ∧ (∀ i, S (f i)) ∧ Surjective (disjointUnionDesc V f).left := by
  have : (Scheme.ProEt.precoverage X).IsStableUnderComposition := by
    unfold Scheme.ProEt.precoverage
    infer_instance
  have : (Scheme.ProEt.precoverage X).IsStableUnderBaseChange := by
    unfold Scheme.ProEt.precoverage
    infer_instance
  have : (Scheme.ProEt.precoverage X).HasIsos := by
    unfold Scheme.ProEt.precoverage
    infer_instance
  obtain ⟨R, hR, hRS⟩ := Precoverage.mem_toGrothendieck_iff_of_isStableUnderComposition.1 hS
  obtain ⟨ι, V, g, rfl⟩ := R.exists_eq_ofArrows
  unfold Scheme.ProEt.precoverage at hR
  rw [Precoverage.mem_comap_iff, Presieve.map_ofArrows] at hR
  let 𝒰 : Scheme.Cover (Scheme.propQCPrecoverage @WeaklyEtale) U.left := ⟨⟨ι, _, _⟩, hR⟩
  have : QuasiCompactCover 𝒰.forgetQc.toPreZeroHypercover :=
    Scheme.presieve₀_mem_qcPrecoverage_iff.1 𝒰.mem₀.1
  obtain ⟨𝒱, φ, _, -⟩ := QuasiCompactCover.exists_hom 𝒰.forgetQc
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin 𝒱.I₀
  have h𝒱 (i : 𝒱.I₀) : WeaklyEtale (𝒱.f i) := 𝒱.map_prop i
  let W (i : Fin n) : X.ProEt := .mk (𝒱.f (e.symm i) ≫ U.hom)
  let f (i : Fin n) : W i ⟶ U := MorphismProperty.Over.homMk (𝒱.f (e.symm i)) rfl
  refine ⟨n, W, f, fun i ↦ inferInstanceAs (IsAffine (Spec _)), fun i ↦ ?_, ⟨fun x ↦ ?_⟩⟩
  · have h1 : φ.h₀ (e.symm i) ≫ (g (φ.s₀ (e.symm i))).left = 𝒱.f (e.symm i) := φ.w₀ (e.symm i)
    let a : W i ⟶ V (φ.s₀ (e.symm i)) := MorphismProperty.Over.homMk (φ.h₀ (e.symm i)) (by
      have h2 : (g (φ.s₀ (e.symm i))).left ≫ U.hom = (V (φ.s₀ (e.symm i))).hom := Over.w (g _).hom
      exact (congr_arg (φ.h₀ (e.symm i) ≫ ·) h2.symm).trans ((Category.assoc _ _ _).symm.trans
        (congr_arg (· ≫ U.hom) h1)))
    have h4 : a ≫ g (φ.s₀ (e.symm i)) = f i := MorphismProperty.Over.Hom.ext h1
    rw [← h4]
    exact S.downward_closed (hRS _ _ ⟨φ.s₀ (e.symm i)⟩) a
  · obtain ⟨i, hi⟩ := e.symm.surjective (𝒱.idx x)
    obtain ⟨y, hy⟩ := 𝒱.covers x
    obtain ⟨y, hy⟩ : ∃ y, 𝒱.f (e.symm i) y = x := hi ▸ ⟨y, hy⟩
    refine ⟨Sigma.ι (fun i ↦ (W i).left) i y, Eq.trans ?_ hy⟩
    exact (Scheme.Hom.comp_apply _ _ _).symm.trans
      (congr_arg (fun f : (W _).left ⟶ U.left ↦ f y) (Sigma.ι_desc _ _))

/-- A finite disjoint union of affine objects is affine. -/
lemma isAffine_disjointUnion {ι : Type w} [Finite ι] {V : ι → X.ProEt}
    (hV : ∀ i, IsAffine (V i).left) : IsAffine (disjointUnion V).left :=
  inferInstanceAs (IsAffine (∐ fun i ↦ (V i).left))

/-- Sections of a quotient sheaf over an affine object of the pro-étale site lift on a cover by one
affine object. -/
theorem hasEnoughCovers_affineObjects :
    HasEnoughCovers (Scheme.ProEt.topology X) (affineObjects X) where
  pullback f p := isAffine_pullback f p
  exists_lift {G H} g _ U hU s := by
    obtain ⟨n, V, f, hV, hf, hp⟩ := exists_affine_refinement hU
      (Presheaf.imageSieve_mem (Scheme.ProEt.topology X) g.hom s)
    exact ⟨disjointUnion V, isAffine_disjointUnion hV, disjointUnionDesc V f,
      generate_singleton_mem _ hU (isAffine_disjointUnion hV), exists_app_disjointUnion_eq g hf⟩

/-- Every cover of an object of the pro-étale site is refined by a cover by one object. -/
theorem exists_disjointUnion_refinement {U : X.ProEt} {S : Sieve U}
    (hS : S ∈ Scheme.ProEt.topology X U) : ∃ (ι : Type u) (V : ι → X.ProEt) (f : ∀ i, V i ⟶ U),
      (∀ i, S (f i)) ∧ Sieve.generate (Presieve.singleton (disjointUnionDesc V f)) ∈
        Scheme.ProEt.topology X U := by
  choose W hW hx _ using fun x : U.left ↦
    exists_isAffineOpen_mem_and_subset (U := ⊤) (x := x) trivial
  choose n V f hV hf hf' using fun x ↦ exists_affine_refinement (U := proEtOpen U (W x)) (hW x)
    ((Scheme.ProEt.topology X).pullback_stable (proEtOpenι U (W x)) hS)
  let V' (i : Σ x, Fin (n x)) : X.ProEt := V i.1 i.2
  refine ⟨Σ x, Fin (n x), V', fun i ↦ f i.1 i.2 ≫ proEtOpenι U (W i.1), fun i ↦ hf i.1 i.2, ?_⟩
  refine (Scheme.ProEt.topology X).transitive (mem_topology_of_opens W (fun x ↦ ⟨x, hx x⟩)
    (.ofArrows _ fun x ↦ proEtOpenι U (W x)) fun x ↦ Sieve.ofArrows_mk _ _ x) _ ?_
  rintro Y _ ⟨_, a, _, ⟨x⟩, rfl⟩
  rw [Sieve.pullback_comp]
  refine (Scheme.ProEt.topology X).pullback_stable a ?_
  have := hf' x
  refine (Scheme.ProEt.topology X).superset_covering ?_ (generate_singleton_mem
    (disjointUnionDesc (V x) (f x)) (hW x) (isAffine_disjointUnion (hV x)))
  rw [Sieve.generate_le_iff]
  rintro _ _ ⟨⟩
  refine ⟨_, disjointUnionDesc (V x) fun i ↦ disjointUnionι V' ⟨x, i⟩, _, .mk, ?_⟩
  refine disjointUnion_hom_ext fun i ↦ ?_
  rw [← Category.assoc, ← Category.assoc, disjointUnionι_desc, disjointUnionι_desc,
    disjointUnionι_desc]

/-- Sections of a quotient sheaf over an object of the pro-étale site lift on a cover by one
object. -/
theorem hasEnoughCovers_top : HasEnoughCovers (Scheme.ProEt.topology X) ⊤ where
  pullback _ _ _ _ _ := trivial
  exists_lift g _ U _ s := by
    obtain ⟨ι, V, f, hf, hp⟩ := exists_disjointUnion_refinement
      (Presheaf.imageSieve_mem (Scheme.ProEt.topology X) g.hom s)
    exact ⟨disjointUnion V, trivial, disjointUnionDesc V f, hp, exists_app_disjointUnion_eq g hf⟩

end ComparisonTheorems.GeometricCanonicalBasis
