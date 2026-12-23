import Canon.Lemmas.ClassicalLanglands.BunG.StackAtlas.Lifts
import Canon.Lemmas.FurtherProofs.BundleQuotient.Ratio
import Canon.Lemmas.StatementNotions.AmpleGenerator.Restriction

/-!
# Isomorphisms of line bundles on a stack from local generators

Two line bundles on a stack are isomorphic if they have generators over a covering family of objects
that change by the same functions.

## Main definitions

* `AlgebraicGeometry.StackModule.restrictLocal`: the restriction of sections over an open subset
  along a map of objects.
* `AlgebraicGeometry.StackModule.LocalPair`: sections of two modules over an open subset, related
  over an object that covers it.

## Main results

* `AlgebraicGeometry.StackModule.exists_iso_of_generators`: the isomorphism that takes generators to
  generators.
-/

noncomputable section

universe u v w

open CategoryTheory TopologicalSpace StatementNotions

namespace AlgebraicGeometry.StackModule

open Scheme.Modules

variable {B : Scheme.{u}} {Y : Type w} [Category.{v} Y] {π : Y ⥤ Over B} {L L' : StackModule π}

section Local

variable {a b : Y} (f : a ⟶ b) {U : (π.obj b).left.Opens} {V : (π.obj a).left.Opens}
  (h : V ≤ (π.map f).left ⁻¹ᵁ U)

variable (L) in
/-- The restriction of sections over an open subset along a map of objects. -/
def restrictLocal (x : Γ(L.obj b, U)) : Γ(L.obj a, V) :=
  (L.map f).app V (pullbackSectionHom (π.map f).left _ h x)

/-- Restrictions of sections over an open subset are semilinear. -/
theorem restrictLocal_smul (r : Γ((π.obj b).left, U)) (x : Γ(L.obj b, U)) :
    restrictLocal L f h (r • x) = (π.map f).left.appLE U V h r • restrictLocal L f h x :=
  (congrArg ((L.map f).app V) (pullbackSection_smul _ _ _ _)).trans (Hom.app_smul _ _ _)

/-- Restrictions along maps of objects do not depend on the open subset. -/
theorem restrictLocal_res {W : (π.obj b).left.Opens} (hU : U ≤ W) (x : Γ(L.obj b, W)) :
    restrictLocal L f h ((L.obj b).res hU x) = restrictLocal L f (h.trans fun _ hx ↦ hU hx) x :=
  congrArg ((L.map f).app V) (pullbackSection_res _ _ _ _)

/-- Homomorphisms of modules commute with restrictions along maps of objects. -/
theorem restrictLocal_naturality (φ : L ⟶ L') (x : Γ(L.obj b, U)) :
    restrictLocal L' f h ((φ.app b).app U x) = (φ.app a).app V (restrictLocal L f h x) := by
  refine (congrArg ((L'.map f).app V) (pullbackSection_naturality _ _ _).symm).trans ?_
  exact congr(($(φ.naturality f)).app V _)

end Local

/-- A map whose image lies in that of a map with open image factors through it. -/
theorem exists_comp_eq_of_range_subset [π.IsFiberedInGroupoids] {a b c : Y} (f : b ⟶ c)
    [IsOpenImmersion (π.map f).left] (h : a ⟶ c)
    (hr : Set.range (π.map h).left ⊆ Set.range (π.map f).left) : ∃ g : a ⟶ b, g ≫ f = h := by
  have hs := IsOpenImmersion.lift_fac (π.map f).left (π.map h).left hr
  obtain ⟨g, ⟨-, hg⟩, -⟩ := Functor.IsFiberedInGroupoids.existsUnique_lift (p := π) f h
    (Over.homMk (IsOpenImmersion.lift (π.map f).left (π.map h).left hr)
      (by rw [← Over.w (π.map f), reassoc_of% hs, Over.w])) (Over.OverMorphism.ext hs)
  exact ⟨g, hg⟩

/-- Every section over the source of an open immersion comes from one over its image. -/
theorem surjective_transport {y z : Y} (g : z ⟶ y) [IsOpenImmersion (π.map g).left] :
    Function.Surjective (transport g L) := by
  have : IsIso ((L.map g).app ⊤) := Hom.isIso_iff_isIso_app.1 inferInstance ⊤
  exact (ConcreteCategory.bijective_of_isIso ((L.map g).app ⊤)).2.comp
    (bijective_pullbackSection_of_isOpenImmersion _ _ _ (by simp)).2

section Glue

variable (F : ∀ y, Γ(L.obj y, ⊤) → Γ(L'.obj y, ⊤) → Prop)

/-- Sections of two modules over the image of an object, whose restrictions are related. -/
structure LocalPair (y : Y) where
  /-- The object. -/
  z : Y
  /-- Its map. -/
  f : z ⟶ y
  /-- The map is an open immersion. -/
  isOpenImmersion : IsOpenImmersion (π.map f).left
  /-- The section of the first module. -/
  e : Γ(L.obj y, (π.map f).left.opensRange)
  /-- The section of the second module. -/
  e' : Γ(L'.obj y, (π.map f).left.opensRange)
  /-- The restrictions of the sections are related. -/
  rel : F z (transport f L e) (transport f L' e')

variable {F} (hL : L.IsLineBundle) (hL' : L'.IsLineBundle)
  (hF : ∀ {y s s'}, F y s s' → IsGenerator (L.obj y) s ∧ IsGenerator (L'.obj y) s')
  (hmap : ∀ {z y : Y} (f : z ⟶ y) {t t' s s'}, F z t t' → F y s s' →
    ∀ r : Γ((π.obj z).left, ⊤), restrictSection L f s = r • t → restrictSection L' f s' = r • t')

instance {y : Y} (j : LocalPair F y) : IsOpenImmersion (π.map j.f).left :=
  j.isOpenImmersion

include hF

/-- Sections over the image of an object are multiples of the generators there if their restrictions
are. -/
theorem LocalPair.exists_eq_smul {y : Y} (j : LocalPair F y)
    {x : Γ(L.obj y, (π.map j.f).left.opensRange)} {x' : Γ(L'.obj y, (π.map j.f).left.opensRange)}
    {r : Γ((π.obj j.z).left, ⊤)} (hx : transport j.f L x = r • transport j.f L j.e)
    (hx' : transport j.f L' x' = r • transport j.f L' j.e') :
    ∃ c : Γ((π.obj y).left, (π.map j.f).left.opensRange), x = c • j.e ∧ x' = c • j.e' := by
  have hj := (hF j.rel).1
  obtain ⟨c, hc⟩ := (isGenerator_of_transport _ hj _ le_rfl).2 x
  simp only [res_self] at hc
  refine ⟨c, hc.symm, injective_transport j.f ?_⟩
  rw [hx', transport_smul]
  rw [← hc, transport_smul] at hx
  have := (hj ⊤ le_rfl).1
  simp only [res_self] at this
  rw [this hx]

variable [π.IsFiberedInGroupoids]

include hL hL' hmap

/-- Local generators restrict to the same multiples of generators. -/
theorem LocalPair.exists_restrictLocal_eq_smul {a b : Y} (i : LocalPair F b) (h : a ⟶ b)
    (hV : ⊤ ≤ (π.map h).left ⁻¹ᵁ (π.map i.f).left.opensRange) {t t'} (ht : F a t t') :
    ∃ r : Γ((π.obj a).left, ⊤),
      restrictLocal L h hV i.e = r • t ∧ restrictLocal L' h hV i.e' = r • t' := by
  obtain ⟨g, hg⟩ := exists_comp_eq_of_range_subset i.f h (by
    rintro _ ⟨p, rfl⟩
    exact hV (Set.mem_univ p))
  have h3 : restrictLocal L h hV i.e = restrictSection L g (transport i.f L i.e) :=
    map_comp_app hL g i.f hg.symm _ _ _ _
  have h3' : restrictLocal L' h hV i.e' = restrictSection L' g (transport i.f L' i.e') :=
    map_comp_app hL' g i.f hg.symm _ _ _ _
  obtain ⟨r, hr⟩ := ((hF ht).1 ⊤ le_rfl).2 (restrictSection L g (transport i.f L i.e))
  simp only [res_self] at hr
  exact ⟨r, h3.trans hr.symm, h3'.trans (hmap g ht i.rel r hr.symm)⟩

/-- On a smaller image local generators are the same multiples of those there. -/
theorem LocalPair.exists_res_eq_smul {y : Y} (i j : LocalPair F y)
    (h : (π.map j.f).left.opensRange ≤ (π.map i.f).left.opensRange) :
    ∃ c : Γ((π.obj y).left, (π.map j.f).left.opensRange),
      (L.obj y).res h i.e = c • j.e ∧ (L'.obj y).res h i.e' = c • j.e' := by
  obtain ⟨r, hr, hr'⟩ := i.exists_restrictLocal_eq_smul hL hL' hF hmap j.f
    ((π.map j.f).left.preimage_opensRange.ge.trans fun _ hp ↦ h hp) j.rel
  exact j.exists_eq_smul hF (r := r) ((restrictLocal_res _ _ _ _).trans hr)
    ((restrictLocal_res _ _ _ _).trans hr')

/-- The restrictions of local generators along a map are the same multiples of those there. -/
theorem LocalPair.exists_map_eq_smul {a b : Y} (i : LocalPair F b) (f : a ⟶ b) (j : LocalPair F a)
    (h : (π.map j.f).left.opensRange ≤ (π.map f).left ⁻¹ᵁ (π.map i.f).left.opensRange) :
    ∃ c : Γ((π.obj a).left, (π.map j.f).left.opensRange),
      restrictLocal L f h i.e = c • j.e ∧ restrictLocal L' f h i.e' = c • j.e' := by
  have h1 : ⊤ ≤ (π.map (j.f ≫ f)).left ⁻¹ᵁ (π.map i.f).left.opensRange := fun p _ ↦ by
    rw [π.map_comp]
    exact h ⟨p, rfl⟩
  obtain ⟨r, hr, hr'⟩ := i.exists_restrictLocal_eq_smul hL hL' hF hmap (j.f ≫ f) h1 j.rel
  exact j.exists_eq_smul hF (r := r) ((map_comp_app hL j.f f rfl _ _ _ _).symm.trans hr)
    ((map_comp_app hL' j.f f rfl _ _ _ _).symm.trans hr')

omit hL hL' hF hmap in
/-- **Gluing of isomorphisms of line bundles on a stack**: if the stack is covered by objects with
generators of both that change by the same functions, the line bundles are isomorphic. -/
theorem exists_iso_of_generators (hL : L.IsLineBundle) (hL' : L'.IsLineBundle)
    (F : ∀ y, Γ(L.obj y, ⊤) → Γ(L'.obj y, ⊤) → Prop)
    (hF : ∀ {y s s'}, F y s s' → IsGenerator (L.obj y) s ∧ IsGenerator (L'.obj y) s')
    (hmap : ∀ {z y : Y} (f : z ⟶ y) {t t' s s'}, F z t t' → F y s s' →
      ∀ r : Γ((π.obj z).left, ⊤), restrictSection L f s = r • t → restrictSection L' f s' = r • t')
    (hcov : ∀ (y : Y) (x : (π.obj y).left) (U : (π.obj y).left.Opens), x ∈ U →
      ∃ (z : Y) (f : z ⟶ y) (t : Γ(L.obj z, ⊤)) (t' : Γ(L'.obj z, ⊤)), F z t t' ∧
        IsOpenImmersion (π.map f).left ∧ x ∈ Set.range (π.map f).left ∧
          Set.range (π.map f).left ⊆ U) :
    ∃ φ : L ≅ L', ∀ {y s s'}, F y s s' → (φ.hom.app y).app ⊤ s = s' := by
  have hex : ∀ (y : Y) (x : (π.obj y).left) (U : (π.obj y).left.Opens), x ∈ U →
      ∃ i : LocalPair F y, x ∈ (π.map i.f).left.opensRange ∧ (π.map i.f).left.opensRange ≤ U :=
    fun y x U hx ↦ by
      obtain ⟨z, f, t, t', ht, hf, hxf, hU⟩ := hcov y x U hx
      obtain ⟨e, rfl⟩ := surjective_transport f t
      obtain ⟨e', rfl⟩ := surjective_transport f t'
      exact ⟨⟨z, f, hf, e, e', ht⟩, hxf, hU⟩
  have hg : ∀ {y} (i : LocalPair F y), IsGenerator (L.obj y) i.e := fun i ↦
    isGenerator_of_transport _ (hF i.rel).1
  have hg' : ∀ {y} (i : LocalPair F y), IsGenerator (L'.obj y) i.e' := fun i ↦
    isGenerator_of_transport _ (hF i.rel).2
  have hiso (y : Y) : ∃ φ : L.obj y ≅ L'.obj y, ∀ i : LocalPair F y,
      φ.hom.app _ i.e = i.e' := by
    refine (existsUnique_iso_of_generators (top_unique fun x _ ↦ ?_) hg hg' ?_).exists
    · obtain ⟨i, hi, -⟩ := hex y x ⊤ trivial
      exact Opens.mem_iSup.2 ⟨i, hi⟩
    · intro i j x hx
      obtain ⟨k, hk, hkV⟩ := hex y x _ hx
      obtain ⟨c, hc, hc'⟩ := i.exists_res_eq_smul hL hL' hF hmap k (hkV.trans inf_le_left)
      obtain ⟨d, hd, hd'⟩ := j.exists_res_eq_smul hL hL' hF hmap k (hkV.trans inf_le_right)
      obtain ⟨r, hr⟩ := (hg j _ (hkV.trans inf_le_right)).2
        ((L.obj y).res (hkV.trans inf_le_left) i.e)
      refine ⟨_, hkV, r, hk, hr.symm, ?_⟩
      have hk := (hg k _ le_rfl).1
      simp only [res_self] at hk
      dsimp only at hr
      rw [hc, hd, smul_smul] at hr
      rw [hc', hd', smul_smul, hk hr]
  choose φ hφ using hiso
  have hnat : ∀ {a b : Y} (f : a ⟶ b), (Scheme.Modules.pullback (π.map f).left).map (φ b).hom ≫
      L'.map f = L.map f ≫ (φ a).hom := fun {a b} f ↦ by
    choose i hi hi' using fun x : (π.obj a).left ↦ hex b ((π.map f).left x) ⊤ trivial
    choose j hj hj' using fun x : (π.obj a).left ↦
      hex a x ((π.map f).left ⁻¹ᵁ (π.map (i x).f).left.opensRange) (hi x)
    have hq := (isInvertible_of_rank_one (hL.isLocallyFree b)).isQuasicoherent
    refine hom_ext_of_generators (V := fun x ↦ (π.map (j x).f).left.opensRange)
      (e := fun x ↦ pullbackSectionHom (π.map f).left (L.obj b) (hj' x) (i x).e)
      (top_unique fun x _ ↦ Opens.mem_iSup.2 ⟨x, hj x⟩) (fun x ↦ ?_) fun x ↦ ?_
    · exact (congrArg (IsGenerator _) (res_pullbackSection (L.obj b) le_rfl (hj' x) _)).mp
        (((hg (i x)).pullbackSection (π.map f).left hq).res (hj' x))
    · obtain ⟨c, hc, hc'⟩ := (i x).exists_map_eq_smul hL hL' hF hmap f (j x) (hj' x)
      refine (congrArg ((L'.map f).app _) (pullbackSection_naturality _ _ _)).trans ?_
      change restrictLocal L' f _ ((φ b).hom.app _ (i x).e) =
        (φ a).hom.app _ (restrictLocal L f _ (i x).e)
      rw [hφ, hc, hc', Hom.app_smul, hφ]
  refine ⟨isoMk φ hnat, fun {y s s'} hs ↦ ?_⟩
  have : IsOpenImmersion (π.map (𝟙 y)).left := by
    rw [π.map_id]
    exact inferInstanceAs (IsOpenImmersion (𝟙 _))
  obtain ⟨e, rfl⟩ := surjective_transport (𝟙 y) s
  obtain ⟨e', rfl⟩ := surjective_transport (𝟙 y) s'
  have h := restrictLocal_naturality (𝟙 y) (π.map (𝟙 y)).left.preimage_opensRange.ge
    (isoMk φ hnat).hom e
  exact h.symm.trans (congrArg (transport (𝟙 y) L') (hφ y ⟨y, 𝟙 y, this, e, e', hs⟩))

end Glue

end AlgebraicGeometry.StackModule
