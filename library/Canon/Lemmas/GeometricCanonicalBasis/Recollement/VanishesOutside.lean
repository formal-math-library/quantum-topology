import Canon.Lemmas.GeometricCanonicalBasis.PullbackCover
import Canon.Lemmas.GeometricCanonicalBasis.Recollement.ClosedSheaf
import Canon.Lemmas.GeometricCanonicalBasis.Recollement.OpenSheaf

/-!
# Sheaves that vanish outside an open subscheme

Let `j : U ⟶ X` be an open immersion. A sheaf on the pro-étale site of `X` vanishes outside `U` if
each of its sections is zero in a neighbourhood of the complement, where neighbourhoods are taken in
the pro-étale topology. The sections of such a sheaf are determined by their restrictions to the
objects over `U`, and a compatible family of sections over these objects comes from a section as
soon as it is zero in a neighbourhood of the complement.

## Main definitions

* `VanishesOutside`: presheaves that vanish outside an open subscheme.

## Main results

* `vanishesOutside_of_isZero_pullback`: sheaves of modules that are zero on the closed complement.
* `VanishesOutside.hom_ext`, `VanishesOutside.exists_map_eq`: sections as families of sections over
  the open subscheme.
* `VanishesOutside.subsingleton`: the sections over small neighbourhoods of the complement.
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry

namespace ComparisonTheorems.GeometricCanonicalBasis

variable {U X : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j]

set_option backward.isDefEq.respectTransparency false in
/-- An object of the pro-étale site that lies over an open subscheme comes from the pro-étale site
of the subscheme. -/
theorem exists_iso_proEtMap {V : X.ProEt} (hV : Set.range V.hom ⊆ Set.range j) :
    ∃ W : U.ProEt, Nonempty (V ≅ (proEtMap j).obj W) := by
  let g := IsOpenImmersion.lift j V.hom hV
  have hg : g ≫ j = V.hom := IsOpenImmersion.lift_fac j V.hom hV
  have : WeaklyEtale (g ≫ j) := hg ▸ (inferInstance : WeaklyEtale V.hom)
  have : WeaklyEtale g := .of_comp g j
  exact ⟨.mk g, ⟨MorphismProperty.Over.isoMk (Iso.refl _) ((Category.id_comp _).trans hg)⟩⟩

/-- A sieve that contains all maps from the pro-étale site of an open subscheme contains all maps
from objects that lie over it. -/
theorem apply_of_range_subset {V V' : X.ProEt} {S : Sieve V}
    (hS : ∀ (W : U.ProEt) (f : (proEtMap j).obj W ⟶ V), S f) (f : V' ⟶ V)
    (hV' : Set.range V'.hom ⊆ Set.range j) : S f := by
  obtain ⟨W, ⟨e⟩⟩ := exists_iso_proEtMap j hV'
  have := S.downward_closed (hS W (e.inv ≫ f)) e.hom
  rwa [e.hom_inv_id_assoc] at this

instance full_proEtMap : (proEtMap j).Full :=
  have : IsIso (proEtMapAdjunction j).unit := (NatTrans.isIso_iff_isIso_app _).2 inferInstance
  (proEtMapAdjunction j).fullyFaithfulLOfIsIsoUnit.full

instance isCocontinuous_proEtMap :
    (proEtMap j).IsCocontinuous (Scheme.ProEt.topology U) (Scheme.ProEt.topology X) :=
  (Adjunction.isCocontinuous_iff_coverPreserving _ _ (proEtMapAdjunction j)).2
    (.of_isContinuous _ _ _)

/-- A presheaf vanishes outside an open subscheme if each of its sections is zero in a neighbourhood
of the complement for the pro-étale topology. -/
def VanishesOutside (F : X.ProEtᵒᵖ ⥤ AddCommGrpCat.{u + 1}) : Prop :=
  ∀ ⦃V : X.ProEt⦄ (s : F.obj (op V)) (S : Sieve V),
    (∀ (W : U.ProEt) (f : (proEtMap j).obj W ⟶ V), S f) →
    (∀ ⦃V' : X.ProEt⦄ (f : V' ⟶ V), F.map f.op s = 0 → S f) → S ∈ Scheme.ProEt.topology X V

variable {j}

/-- A sheaf of modules vanishes outside an open subscheme if its inverse image on the closed
complement is zero. -/
theorem vanishesOutside_of_isZero_pullback {ℓ : ℕ} [Fact ℓ.Prime] [QuasiCompact j] {Z : Scheme.{u}}
    (i : Z ⟶ X) [IsClosedImmersion i] (h : IsCompl (Set.range i) (Set.range j)) {L : AdicSheaf ℓ X}
    (hL : IsZero ((AdicSheaf.pullback ℓ i).obj L)) : VanishesOutside j L.val.presheaf := by
  intro V s S h1 h2
  have : QuasiCompact j.opensRange.ι := j.isoOpensRange_inv_comp ▸ inferInstance
  refine mem_topology_of_functorPushforward_mem i (U := j.opensRange)
    (fun x ↦ (h.codisjoint.top_le (Set.mem_univ x)).symm)
    (functorPushforward_mem_of_isZero (coefficientMap ℓ i) hL s fun V f hf ↦ h2 f hf)
    fun V f hf ↦ apply_of_range_subset j h1 f (Set.range_subset_iff.2 hf)

namespace VanishesOutside

variable {F : X.ProEtᵒᵖ ⥤ AddCommGrpCat.{u + 1}} (hF : VanishesOutside j F) {V : X.ProEt}

include hF

/-- A sieve on an object `V` is covering if it contains the maps on which a section vanishes and
restricts to a covering sieve on the objects over the open subscheme. -/
theorem mem_topology (s : F.obj (op V)) {S : Sieve V}
    (h : ∀ (W : U.ProEt) (f : (proEtMap j).obj W ⟶ V), S.pullback f ∈ Scheme.ProEt.topology X _)
    (h' : ∀ ⦃V' : X.ProEt⦄ (f : V' ⟶ V), F.map f.op s = 0 → S f) :
    S ∈ Scheme.ProEt.topology X V :=
  (Scheme.ProEt.topology X).transitive (hF s ((Scheme.ProEt.topology X).close S) h fun _ f hf ↦
    (Scheme.ProEt.topology X).le_close S _ (h' f hf)) S fun _ _ hf ↦ hf

variable (hF' : Presheaf.IsSheaf (Scheme.ProEt.topology X) F)

include hF'

/-- Sections that agree over an open subscheme are equal if the sheaf vanishes outside it. -/
theorem hom_ext {s t : F.obj (op V)}
    (h : ∀ (W : U.ProEt) (f : (proEtMap j).obj W ⟶ V), F.map f.op s = F.map f.op t) : s = t := by
  refine hF'.isSeparated _ (Presheaf.equalizerSieve (F := F) s t)
    (hF (s - t) _ h fun V' f hf ↦ ?_) _ _ fun _ _ h ↦ h
  exact sub_eq_zero.1 ((map_sub (F.map f.op).hom s t).symm.trans hf)

/-- A compatible family of sections over an open subscheme comes from a section of a sheaf that
vanishes outside it if it is zero in a neighbourhood of the complement. -/
theorem exists_map_eq (x : ∀ {W : U.ProEt} (_ : (proEtMap j).obj W ⟶ V),
    F.obj (op ((proEtMap j).obj W)))
    (hx : ∀ {W W' : U.ProEt} (g : W' ⟶ W) (f : (proEtMap j).obj W ⟶ V),
      F.map ((proEtMap j).map g).op (x f) = x ((proEtMap j).map g ≫ f))
    (hx' : ∀ S : Sieve V, (∀ (W : U.ProEt) (f : (proEtMap j).obj W ⟶ V), S f) →
      (∀ ⦃V' : X.ProEt⦄ (g : V' ⟶ V),
        (∀ (W : U.ProEt) (f : (proEtMap j).obj W ⟶ V'), x (f ≫ g) = 0) → S g) →
      S ∈ Scheme.ProEt.topology X V) :
    ∃ y : F.obj (op V), ∀ (W : U.ProEt) (f : (proEtMap j).obj W ⟶ V), F.map f.op y = x f := by
  let S : Sieve V :=
    { arrows V' g := ∃ y : F.obj (op V'), ∀ (W : U.ProEt) (f : (proEtMap j).obj W ⟶ V'),
        F.map f.op y = x (f ≫ g)
      downward_closed := by
        rintro V₁ V₂ g ⟨y, hy⟩ k
        refine ⟨F.map k.op y, fun W f ↦ ?_⟩
        rw [← Category.assoc, ← hy, op_comp, F.map_comp]
        rfl }
  have hS (W : U.ProEt) (g : (proEtMap j).obj W ⟶ V) : S g := ⟨x g, fun W' f ↦ by
    obtain ⟨f, rfl⟩ := (proEtMap j).map_surjective f
    exact hx f g⟩
  have hS' : S ∈ Scheme.ProEt.topology X V := hx' S hS fun V' g h ↦ ⟨0, fun W f ↦ by
    rw [h, map_zero]⟩
  choose y hy using fun (V' : X.ProEt) (g : V' ⟶ V) (hg : S g) ↦ hg
  have hy' {V₁ V₂ : X.ProEt} {g : V₁ ⟶ V} (hg : S g) (k : V₂ ⟶ V₁) (W : U.ProEt)
      (f : (proEtMap j).obj W ⟶ V₂) : F.map f.op (F.map k.op (y V₁ g hg)) = x (f ≫ k ≫ g) :=
    (ConcreteCategory.congr_hom (F.map_comp k.op f.op) _).symm.trans
      ((hy V₁ g hg W (f ≫ k)).trans (by rw [Category.assoc]))
  obtain ⟨z, hz, -⟩ := (isSheaf_iff_isSheaf_of_type _ _).1
    ((Presheaf.isSheaf_iff_isSheaf_forget _ _ (forget AddCommGrpCat)).1 hF') S hS'
    (fun V' g hg ↦ y V' g hg) fun V₁ V₂ V₃ g₁ g₂ f₁ f₂ h₁ h₂ h ↦
      hF.hom_ext hF' fun W f ↦ (hy' h₁ g₁ W f).trans (h ▸ (hy' h₂ g₂ W f).symm)
  refine ⟨z, fun W f ↦ (hz f (hS W f)).trans ?_⟩
  have h := hy _ f (hS W f) W (𝟙 _)
  rwa [op_id, F.map_id, Category.id_comp] at h

/-- A sheaf that vanishes outside an open subscheme has no nonzero sections over an affine object if
no proper open subset contains its points outside the subscheme. -/
theorem subsingleton (hV : IsAffine V.left)
    (h : ∀ O : V.left.Opens, (∀ x, V.hom x ∉ Set.range j → x ∈ O) → O = ⊤) :
    Subsingleton (F.obj (op V)) := by
  suffices h0 : ∀ s : F.obj (op V), s = 0 from ⟨fun s t ↦ (h0 s).trans (h0 t).symm⟩
  intro s
  let S : Sieve V :=
    { arrows V' f := F.map f.op s = 0 ∨ Set.range V'.hom ⊆ Set.range j
      downward_closed := by
        rintro V₁ V₂ f hf k
        refine hf.imp (fun h1 ↦ ?_) fun h1 ↦ ?_
        · rw [op_comp, F.map_comp, ConcreteCategory.comp_apply, h1, map_zero]
        · have h2 : k.left ≫ V₁.hom = V₂.hom := Over.w k.hom
          rintro _ ⟨x, rfl⟩
          exact h1 ⟨k.left x, congrArg (fun g : V₂.left ⟶ X ↦ g x) h2⟩ }
  have hS (W : U.ProEt) (f : (proEtMap j).obj W ⟶ V) : S f := .inr (by
    rintro _ ⟨x, rfl⟩
    exact ⟨W.hom x, rfl⟩)
  obtain ⟨n, V', f, hf, hV', hf'⟩ :=
    exists_finite_compactSpace_of_mem_topology (hF s S hS fun _ _ ↦ .inl)
  refine hF'.isSeparated _ (Presheaf.equalizerSieve (F := F) s 0)
    ((Scheme.ProEt.topology X).superset_covering ?_ (Precoverage.generate_mem_toGrothendieck
      (ofArrows_mem_precoverage_of_finite (fun i : {i // F.map (f i).op s = 0} ↦ V' i)
        (fun i ↦ f i) fun x ↦ ?_))) _ _ fun _ _ h ↦ h
  · rw [Sieve.generate_le_iff]
    rintro _ _ ⟨i⟩
    exact i.2.trans (map_zero _).symm
  · obtain ⟨z, hz, hzx⟩ : ∃ z, V.hom z ∉ Set.range j ∧ x ⤳ z := by
      by_contra! h1
      have h2 := h ⟨(closure {x})ᶜ, isClosed_closure.isOpen_compl⟩ fun z hz hz' ↦
        h1 z hz (specializes_iff_mem_closure.2 hz')
      exact (h2.ge trivial : x ∈ (closure {x})ᶜ) (subset_closure rfl)
    obtain ⟨i, y, rfl⟩ := hf' z
    have h1 : (f i).left ≫ V.hom = (V' i).hom := Over.w (f i).hom
    refine ⟨⟨i, (hf i).resolve_right fun h2 ↦ hz ?_⟩, ?_⟩
    · exact h2 ⟨y, congrArg (fun g : (V' i).left ⟶ X ↦ g y) h1.symm⟩
    · obtain ⟨x', -, hx'⟩ := Flat.generalizingMap (f i).left hzx
      exact ⟨x', hx'⟩

end VanishesOutside

end ComparisonTheorems.GeometricCanonicalBasis
