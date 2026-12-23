import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.SiteSystems

/-!
# Maps of projective systems with a Frobenius isomorphism

A map between functors that are compatible with endofunctors gives maps of the projective systems
with an isomorphism with their image under the endofunctor. So a map between functors of sites gives
maps of such systems of sheaves.

## Main definitions

* `FurtherNotions.WebsterWilliamson.siteSystemHom`: the maps for a map of functors of sites.
* `FurtherNotions.WebsterWilliamson.siteSystemUnit`: the maps for a map of a composite to the identity.
* `FurtherNotions.WebsterWilliamson.siteConj`: functors of sites that commute with endofunctors.
-/

open CategoryTheory Functor Opposite WebsterWilliamson Weil

noncomputable section

namespace FurtherNotions.WebsterWilliamson

section

variable {C D : Type*} [Category* C] [Category* D] {P : C ⥤ C} {Q : D ⥤ D}

/-- A map of functors that is compatible with endofunctors gives maps of projective systems. -/
def mapSystemHom {G H : C ⥤ D} {α : G ⋙ Q ≅ P ⋙ G} {β : H ⋙ Q ≅ P ⋙ H} (γ : G ⟶ H)
    (h : ∀ X, Q.map (γ.app X) ≫ β.hom.app X = α.hom.app X ≫ γ.app (P.obj X)) :
    mapSystem G α ⟶ mapSystem H β where
  app V := ObjectProperty.homMk ⟨whiskerLeft V.obj.a γ, NatTrans.ext (funext fun n ↦ by
    have h₁ := h (V.obj.a.obj n)
    have h₂ := γ.naturality (V.obj.str.app n)
    dsimp [mapSystem] at h₁ h₂ ⊢
    rw [reassoc_of% h₁, Category.assoc, h₂])⟩
  naturality V W f := ObjectProperty.hom_ext _ (Endofunctor.Algebra.Hom.ext (NatTrans.ext
    (funext fun n ↦ γ.naturality (f.hom.f.app n))))

/-- A map from the identity to a composite of functors gives maps of projective systems, if it is
compatible with endofunctors. -/
def mapSystemUnit {G : C ⥤ D} {H : D ⥤ C} {α : G ⋙ Q ≅ P ⋙ G} {β : H ⋙ P ≅ Q ⋙ H}
    (γ : 𝟭 C ⟶ G ⋙ H) (h : ∀ X, P.map (γ.app X) ≫ β.hom.app (G.obj X) ≫ H.map (α.hom.app X) =
      γ.app (P.obj X)) : 𝟭 _ ⟶ mapSystem G α ⋙ mapSystem H β where
  app V := ObjectProperty.homMk ⟨whiskerLeft V.obj.a γ, NatTrans.ext (funext fun n ↦ by
    have h₁ := h (V.obj.a.obj n)
    have h₂ := γ.naturality (V.obj.str.app n)
    dsimp [mapSystem] at h₁ h₂ ⊢
    rw [H.map_comp, reassoc_of% h₁, h₂])⟩
  naturality V W f := ObjectProperty.hom_ext _ (Endofunctor.Algebra.Hom.ext (NatTrans.ext
    (funext fun n ↦ γ.naturality (f.hom.f.app n))))

end

section

variable {A B M : Type*} [Category* A] [Category* B] [Category* M] {J : GrothendieckTopology A}
  {K : GrothendieckTopology B} {c : A ⥤ A} {d : B ⥤ B} [c.IsContinuous J J] [d.IsContinuous K K]

/-- A map between functors of sites that are compatible with endofunctors gives maps of projective
systems. -/
def siteSystemHom {u v : A ⥤ B} [u.IsContinuous J K] [v.IsContinuous J K]
    {α : u.sheafPushforwardContinuous M J K ⋙ c.sheafPushforwardContinuous M J J ≅
      d.sheafPushforwardContinuous M K K ⋙ u.sheafPushforwardContinuous M J K}
    {β : v.sheafPushforwardContinuous M J K ⋙ c.sheafPushforwardContinuous M J J ≅
      d.sheafPushforwardContinuous M K K ⋙ v.sheafPushforwardContinuous M J K}
    {a : ∀ q, d.obj (u.obj q) ⟶ u.obj (c.obj q)} {b : ∀ q, d.obj (v.obj q) ⟶ v.obj (c.obj q)}
    (τ : u ⟶ v) (hα : IsGivenBy α a) (hβ : IsGivenBy β b)
    (h : ∀ q, a q ≫ τ.app (c.obj q) = d.map (τ.app q) ≫ b q) :
    mapSystem (v.sheafPushforwardContinuous M J K) β ⟶
      mapSystem (u.sheafPushforwardContinuous M J K) α :=
  mapSystemHom (sheafPushforwardContinuousNatTrans τ M J K) fun X ↦
    ObjectProperty.hom_ext _ (NatTrans.ext (funext fun ⟨q⟩ ↦ by
      have h₁ := congr(X.obj.map $(h q).op)
      rw [op_comp, op_comp, X.obj.map_comp, X.obj.map_comp] at h₁
      exact (congrArg (X.obj.map (τ.app (c.obj q)).op ≫ ·) (hα X q)).trans (h₁.trans
        (congrArg (· ≫ X.obj.map (d.map (τ.app q)).op) (hβ X q)).symm)))

/-- A map from a composite of functors of sites to the identity gives maps of projective systems, if
the functors are compatible with endofunctors. -/
def siteSystemUnit {u : A ⥤ B} {v : B ⥤ A} [u.IsContinuous J K] [v.IsContinuous K J]
    {α : v.sheafPushforwardContinuous M K J ⋙ d.sheafPushforwardContinuous M K K ≅
      c.sheafPushforwardContinuous M J J ⋙ v.sheafPushforwardContinuous M K J}
    {β : u.sheafPushforwardContinuous M J K ⋙ c.sheafPushforwardContinuous M J J ≅
      d.sheafPushforwardContinuous M K K ⋙ u.sheafPushforwardContinuous M J K}
    {a : ∀ q, c.obj (v.obj q) ⟶ v.obj (d.obj q)} {b : ∀ q, d.obj (u.obj q) ⟶ u.obj (c.obj q)}
    (τ : u ⋙ v ⟶ 𝟭 A) (hα : IsGivenBy α a) (hβ : IsGivenBy β b)
    (h : ∀ q, a (u.obj q) ≫ v.map (b q) ≫ τ.app (c.obj q) = c.map (τ.app q)) :
    𝟭 _ ⟶ mapSystem (v.sheafPushforwardContinuous M K J) α ⋙
      mapSystem (u.sheafPushforwardContinuous M J K) β :=
  have := isContinuous_comp u v J K J
  mapSystemUnit (sheafPushforwardContinuousNatTrans τ M J J) fun X ↦
    ObjectProperty.hom_ext _ (NatTrans.ext (funext fun ⟨q⟩ ↦ by
      have h₁ := congr(X.obj.map $(h q).op)
      rw [op_comp, op_comp, X.obj.map_comp, X.obj.map_comp, Category.assoc] at h₁
      exact (congrArg₂ (X.obj.map (τ.app (c.obj q)).op ≫ · ≫ ·)
        (hβ ((v.sheafPushforwardContinuous M K J).obj X) q) (hα X (u.obj q))).trans h₁))

/-- The maps of projective systems are injective, if the functors of sites are isomorphic. -/
theorem mono_siteSystemUnit {u : A ⥤ B} {v : B ⥤ A} [u.IsContinuous J K] [v.IsContinuous K J]
    {α : v.sheafPushforwardContinuous M K J ⋙ d.sheafPushforwardContinuous M K K ≅
      c.sheafPushforwardContinuous M J J ⋙ v.sheafPushforwardContinuous M K J}
    {β : u.sheafPushforwardContinuous M J K ⋙ c.sheafPushforwardContinuous M J J ≅
      d.sheafPushforwardContinuous M K K ⋙ u.sheafPushforwardContinuous M J K}
    {a : ∀ q, c.obj (v.obj q) ⟶ v.obj (d.obj q)} {b : ∀ q, d.obj (u.obj q) ⟶ u.obj (c.obj q)}
    (τ : u ⋙ v ⟶ 𝟭 A) [IsIso τ] (hα : IsGivenBy α a) (hβ : IsGivenBy β b)
    (h : ∀ q, a (u.obj q) ≫ v.map (b q) ≫ τ.app (c.obj q) = c.map (τ.app q)) (V) :
    Mono ((siteSystemUnit τ hα hβ h).app V) := by
  have := isContinuous_comp u v J K J
  have : IsIso (sheafPushforwardContinuousNatTrans τ M J J) :=
    (sheafPushforwardContinuousIso (asIso τ) M J J).isIso_inv
  exact (ObjectProperty.ι _ ⋙ Endofunctor.Algebra.forget _).mono_of_mono_map
    (inferInstanceAs (Mono (whiskerLeft V.obj.a (sheafPushforwardContinuousNatTrans τ M J J))))

/-- The map of the identity to a composite, and maps of functors of sites. -/
theorem siteSystemUnit_comp_siteSystemHom {u : A ⥤ B} {v v' : B ⥤ A} [u.IsContinuous J K]
    [v.IsContinuous K J] [v'.IsContinuous K J]
    {α : v.sheafPushforwardContinuous M K J ⋙ d.sheafPushforwardContinuous M K K ≅
      c.sheafPushforwardContinuous M J J ⋙ v.sheafPushforwardContinuous M K J}
    {α' : v'.sheafPushforwardContinuous M K J ⋙ d.sheafPushforwardContinuous M K K ≅
      c.sheafPushforwardContinuous M J J ⋙ v'.sheafPushforwardContinuous M K J}
    {β : u.sheafPushforwardContinuous M J K ⋙ c.sheafPushforwardContinuous M J J ≅
      d.sheafPushforwardContinuous M K K ⋙ u.sheafPushforwardContinuous M J K}
    {a : ∀ q, c.obj (v.obj q) ⟶ v.obj (d.obj q)} {a' : ∀ q, c.obj (v'.obj q) ⟶ v'.obj (d.obj q)}
    {b : ∀ q, d.obj (u.obj q) ⟶ u.obj (c.obj q)}
    (τ : u ⋙ v ⟶ 𝟭 A) (ι : v' ⟶ v) (hα : IsGivenBy α a) (hα' : IsGivenBy α' a')
    (hβ : IsGivenBy β b)
    (h : ∀ q, a (u.obj q) ≫ v.map (b q) ≫ τ.app (c.obj q) = c.map (τ.app q))
    (h' : ∀ q, a' q ≫ ι.app (d.obj q) = c.map (ι.app q) ≫ a q) :
    siteSystemUnit τ hα hβ h ≫ whiskerRight (siteSystemHom ι hα' hα h') (mapSystem _ β) =
      siteSystemUnit (whiskerLeft u ι ≫ τ) hα' hβ fun q ↦ by
        simp [← h, reassoc_of% h'] :=
  NatTrans.ext (funext fun V ↦ ObjectProperty.hom_ext _ (Endofunctor.Algebra.Hom.ext (NatTrans.ext
    (funext fun m ↦ ObjectProperty.hom_ext _ (NatTrans.ext (funext fun ⟨q⟩ ↦
      ((V.obj.a.obj m).obj.map_comp (τ.app q).op (ι.app (u.obj q)).op).symm))))))

/-- An isomorphism of functors of sites, as an isomorphism of functors of sheaves. -/
def siteConj {u : A ⥤ B} [u.IsContinuous J K] (i : u ⋙ d ≅ c ⋙ u) :
    u.sheafPushforwardContinuous M J K ⋙ c.sheafPushforwardContinuous M J J ≅
      d.sheafPushforwardContinuous M K K ⋙ u.sheafPushforwardContinuous M J K :=
  have := isContinuous_comp u d J K K
  have := isContinuous_comp c u J J K
  sheafPushforwardContinuousIso i.symm M J K

theorem isGivenBy_siteConj {u : A ⥤ B} [u.IsContinuous J K] (i : u ⋙ d ≅ c ⋙ u) :
    IsGivenBy (siteConj i : u.sheafPushforwardContinuous M J K ⋙ _ ≅ _) fun q ↦ i.hom.app q :=
  fun _ _ ↦ rfl

end

end FurtherNotions.WebsterWilliamson
