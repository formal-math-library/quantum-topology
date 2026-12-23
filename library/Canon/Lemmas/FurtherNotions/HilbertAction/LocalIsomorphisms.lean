/-
Sheaves on the spaces of flags of ideals that are isomorphic over a chart.
-/
import Canon.Lemmas.FurtherNotions.HilbertAction.AdditiveFunctions
import Canon.Lemmas.FurtherNotions.HilbertAction.DirectSums

/-!
# Sheaves that are isomorphic over a chart

Coherence is a local property: a sheaf is coherent if over every chart it is isomorphic to a
coherent sheaf.

## Main definitions and results

* `Supplements.HilbertKTheory.IsoOver M F G`: the isomorphisms of `F` and `G` over the chart `M`.
* `Supplements.HilbertKTheory.isCoherent_of_isoOver`: coherence is local.
* `Supplements.HilbertKTheory.piSheaf F`: the direct sum of a finite family of sheaves.
-/

noncomputable section

open CategoryTheory

namespace Supplements.HilbertKTheory

open Functions Site

variable {s : Finset ℕ} {F G : Site s ⥤ ModuleCat.{0} ℂ} {A B : Site s}

/-- The **isomorphisms over the chart** `M` and the smaller charts. -/
structure IsoOver (M : Finset (Finset (ℕ × ℕ))) (F G : Site s ⥤ ModuleCat.{0} ℂ) where
  /-- The isomorphisms of the sections. -/
  app (A : Site s) (hA : M ⊆ A.chart) : F.obj A ≃ₗ[ℂ] G.obj A
  naturality {A B : Site s} (f : A ⟶ B) (hA : M ⊆ A.chart) (hB : M ⊆ B.chart) (x : F.obj A) :
    app B hB (F.map f x) = G.map f (app A hA x)

namespace IsoOver

variable {M : Finset (Finset (ℕ × ℕ))}

/-- The isomorphism in the other direction. -/
def symm (φ : IsoOver M F G) : IsoOver M G F where
  app A hA := (φ.app A hA).symm
  naturality f hA hB x := (φ.app _ hB).injective <| by
    rw [φ.naturality f hA, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

/-- An isomorphism is one over each chart. -/
def ofIso (i : F ≅ G) (M : Finset (Finset (ℕ × ℕ))) : IsoOver M F G where
  app A _ := (i.app A).toLinearEquiv
  naturality f _ _ x := app_map (f := i.hom) f x

end IsoOver

/-- **Coherence is local.** -/
theorem isCoherent_of_isoOver
    (h : ∀ A : Site s, ∃ G, IsCoherent G ∧ Nonempty (IsoOver A.chart F G)) : IsCoherent F := by
  refine isCoherent_of (fun {A B} c f g k hfg => ?_) (fun {A B} ρ hρ y => ?_)
    (fun {A B} ρ hρ x hx => ?_) fun A => ?_
  all_goals obtain ⟨G, hG, ⟨φ⟩⟩ := h A
  · refine ModuleCat.hom_ext <| LinearMap.ext fun x => (φ.app B (Hom.le f)).injective ?_
    show φ.app B _ (F.map k x) = φ.app B _ (c • F.map f x + F.map g x)
    rw [map_add, map_smul, φ.naturality _ (subset_refl _), φ.naturality _ (subset_refl _),
      φ.naturality _ (subset_refl _), hG.linear c f g k hfg]
    rfl
  · obtain ⟨A', k, x, hk, h⟩ := hG.exists_eq hρ (φ.app B (Hom.le ρ) y)
    refine ⟨A', k, (φ.app A' (Hom.le k)).symm x, hk, fun {C} f g hfg => ?_⟩
    refine (φ.app C ((Hom.le k).trans (Hom.le f))).injective ?_
    rw [φ.naturality f (Hom.le k), φ.naturality g (Hom.le ρ), LinearEquiv.apply_symm_apply,
      h f g hfg]
  · obtain ⟨A', k, hk, h⟩ := hG.exists_map_eq_zero hρ (x := φ.app A (subset_refl _) x) (by
      rw [← φ.naturality ρ (subset_refl _) (Hom.le ρ), hx, map_zero])
    refine ⟨A', k, hk, (φ.app A' (Hom.le k)).injective ?_⟩
    rw [φ.naturality k (subset_refl _), h, map_zero]
  · obtain ⟨n, w, x, hx⟩ := hG.finite A
    refine ⟨_, inferInstance, w, fun i => (φ.app (A.up (w i)) (subset_refl _)).symm (x i),
      fun v y => ?_⟩
    obtain ⟨f, hf⟩ := hx v (φ.app (A.up v) (subset_refl _) y)
    refine ⟨f, (φ.app (A.up v) (subset_refl _)).injective ?_⟩
    rw [hf, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [φ.naturality (f i) (subset_refl _), LinearEquiv.apply_symm_apply]

/-- A sheaf that is isomorphic to a coherent one is coherent. -/
theorem IsCoherent.of_iso (hF : IsCoherent F) (i : F ≅ G) : IsCoherent G :=
  isCoherent_of_isoOver fun A => ⟨F, hF, ⟨.ofIso i.symm A.chart⟩⟩

/-- A sheaf without sections is coherent. -/
theorem isCoherent_of_eq_zero (h : ∀ (A : Site s) (x : F.obj A), x = 0) : IsCoherent F :=
  isCoherent_of
    (fun _ _ _ _ _ => ModuleCat.hom_ext <| LinearMap.ext fun _ => (h _ _).trans (h _ _).symm)
    (fun {A _} ρ _ _ => ⟨A, 𝟙 A, 0, ⟨subset_refl _, Hom.le ρ, by simp⟩,
      fun _ _ _ => (h _ _).trans (h _ _).symm⟩)
    (fun {A _} ρ _ _ _ => ⟨A, 𝟙 A, ⟨subset_refl _, Hom.le ρ, by simp⟩, h _ _⟩)
    fun _ => ⟨Fin 0, inferInstance, 0, fun i => i.elim0, fun _ y => ⟨fun i => i.elim0, h _ y⟩⟩

/-- A bijective map as an isomorphism over a chart. -/
def IsoOver.ofBijective (f : F ⟶ G) (hf : ∀ A, Function.Bijective (f.app A))
    (M : Finset (Finset (ℕ × ℕ))) : IsoOver M F G where
  app A _ := LinearEquiv.ofBijective (f.app A).hom (hf A)
  naturality k _ _ x := app_map (f := f) k x

/-- The direct sum of a finite family of sheaves. -/
def piSheaf {ι : Type} (F : ι → Site s ⥤ ModuleCat.{0} ℂ) : Site s ⥤ ModuleCat.{0} ℂ where
  obj A := ModuleCat.of ℂ (∀ i, (F i).obj A)
  map f := ModuleCat.ofHom (LinearMap.pi fun i => ((F i).map f).hom ∘ₗ LinearMap.proj i)
  map_id A := ModuleCat.hom_ext <| LinearMap.ext fun x => funext fun i => by
    show (F i).map (𝟙 A) (x i) = x i
    rw [(F i).map_id]
    rfl
  map_comp f g := ModuleCat.hom_ext <| LinearMap.ext fun x => funext fun i => by
    show (F i).map (f ≫ g) (x i) = (F i).map g ((F i).map f (x i))
    rw [map_map]

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {q t : K}
  {e : (Site s ⥤ ModuleCat.{0} ℂ) → V}

/-- Sheaves with a bijective map have the same values. -/
theorem IsAdditive.eq_of_bijective (he : IsAdditive q t e) (hF : IsCoherent F) (hG : IsCoherent G)
    (f : F ⟶ G) (hf : ∀ A, Function.Bijective (f.app A)) : e F = e G := by
  rw [he.eq_ker_add hF hG f fun A => (hf A).2, he.eq_zero ((isSubsheaf_ker hG f).isCoherent hF),
    zero_add]
  exact fun A x => Subtype.ext ((hf A).1 (x.2.trans (map_zero _).symm))

theorem IsAdditive.eq_directSum (he : IsAdditive q t e) (hF : IsCoherent F) (hG : IsCoherent G) :
    e (directSum F G) = e F + e G := by
  let i : F ⟶ directSum F G :=
    { app := fun A => ModuleCat.ofHom (LinearMap.inl ℂ (F.obj A) (G.obj A))
      naturality := fun A B k => ModuleCat.hom_ext <| LinearMap.ext fun x =>
        Prod.ext rfl (map_zero (G.map k).hom).symm }
  obtain ⟨w, h⟩ := exists_shortExact i (directSumSnd F G) (fun A => LinearMap.inl_injective)
    (fun A => LinearMap.snd_surjective) fun A x => ⟨fun hx => ⟨x.1, Prod.ext rfl hx.symm⟩, by
      rintro ⟨y, rfl⟩
      rfl⟩
  exact he.eq_add hF (hF.directSum hG) hG _ _ w h

/-- The direct sum of a finite family of coherent sheaves is coherent and has the sum of their
values. -/
theorem IsAdditive.isCoherent_piSheaf_and (he : IsAdditive q t e) {ι : Type} [Fintype ι]
    {F : ι → Site s ⥤ ModuleCat.{0} ℂ} (hF : ∀ i, IsCoherent (F i)) :
    IsCoherent (piSheaf F) ∧ e (piSheaf F) = ∑ i, e (F i) := by
  revert F
  refine Fintype.induction_empty_option (P := fun ι _ => ∀ {F : ι → Site s ⥤ ModuleCat.{0} ℂ},
    (∀ i, IsCoherent (F i)) → IsCoherent (piSheaf F) ∧ e (piSheaf F) = ∑ i, e (F i))
    (fun α β _ σ ih F hF => ?_) (fun {F} hF => ?_) (fun α _ ih F hF => ?_) ι
  · let := Fintype.ofEquiv β σ.symm
    obtain ⟨h, h'⟩ := ih fun i => hF (σ i)
    let f : piSheaf F ⟶ piSheaf fun i => F (σ i) :=
      { app := fun A => ModuleCat.ofHom (LinearMap.pi fun i => LinearMap.proj (σ i)) }
    have hf (A : Site s) : Function.Bijective (f.app A) :=
      (Equiv.piCongrLeft (fun i => (F i).obj A) σ).symm.bijective
    have hF' := isCoherent_of_isoOver fun A => ⟨_, h, ⟨.ofBijective f hf A.chart⟩⟩
    exact ⟨hF', by rw [he.eq_of_bijective hF' h f hf, h', Equiv.sum_comp σ fun i => e (F i)]⟩
  · have h0 (A : Site s) (x : (piSheaf F).obj A) : x = 0 := funext fun i => i.elim
    have h := isCoherent_of_eq_zero h0
    exact ⟨h, (he.eq_zero h h0).trans (by simp)⟩
  · obtain ⟨h, h'⟩ := ih fun i => hF (some i)
    let f : piSheaf F ⟶ directSum (F none) (piSheaf fun i => F (some i)) :=
      { app := fun A => ModuleCat.ofHom
          ((LinearMap.proj none).prod (LinearMap.pi fun i => LinearMap.proj (some i))) }
    have hf (A : Site s) : Function.Bijective (f.app A) := by
      refine ⟨fun x y h => funext fun i => ?_, fun y => ⟨Option.rec y.1 y.2, rfl⟩⟩
      cases i with
      | none => exact congrArg Prod.fst h
      | some i => exact congrFun (congrArg Prod.snd h) i
    have hF' := isCoherent_of_isoOver fun A =>
      ⟨_, (hF none).directSum h, ⟨.ofBijective f hf A.chart⟩⟩
    exact ⟨hF', by rw [he.eq_of_bijective hF' ((hF none).directSum h) f hf,
      he.eq_directSum (hF none) h, h', Fintype.sum_option]⟩

/-- The direct sum of a finite family of coherent sheaves is coherent. -/
theorem isCoherent_piSheaf {ι : Type} [Finite ι] {F : ι → Site s ⥤ ModuleCat.{0} ℂ}
    (hF : ∀ i, IsCoherent (F i)) : IsCoherent (piSheaf F) := by
  have := Fintype.ofFinite ι
  exact ((isAdditive_sheafClass (q := (1 : ℚ)) (t := 1) s).isCoherent_piSheaf_and hF).1

end Supplements.HilbertKTheory

end
