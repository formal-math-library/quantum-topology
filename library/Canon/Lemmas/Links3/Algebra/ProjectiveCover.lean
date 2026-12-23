import Canon.RepresentationTheory.Modular.ProjectiveCover
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.RingTheory.HopkinsLevitzki

/-!
# Projective covers

Comparison of a projective cover with the other epimorphisms from projective objects, the cover of
a direct sum, and the covers of finitely generated modules over an Artinian ring.

* `exists_iso`: the projective cover is unique up to isomorphism.
* `exists_factor`: the kernel of an epimorphism from a projective object is the kernel of the
  projective cover plus a projective object.
* `isProjectiveCover_map`: the direct sum of two projective covers is a projective cover.
* `nonempty_projectiveCover`: a finitely generated module over an Artinian ring has a projective
  cover.
-/

universe v u

namespace Published3.Links.ProjectiveCover

open CategoryTheory Limits

section Abelian

variable {C : Type u} [Category.{v} C] [Abelian C] {M M' : C}

/-- If `q : Q ⟶ M` factors through `p : P ⟶ M`, then the kernel of `(p, q) : P ⊞ Q ⟶ M` is the
kernel of `p` plus `Q`. -/
noncomputable def kernelDesc {P Q : C} (p : P ⟶ M) (q : Q ⟶ M) (g : Q ⟶ P) (hg : g ≫ p = q) :
    kernel (biprod.desc p q) ≅ kernel p ⊞ Q where
  hom := biprod.lift
    (kernel.lift p (kernel.ι _ ≫ (biprod.fst + biprod.snd ≫ g)) (by
      have h : (biprod.fst + biprod.snd ≫ g) ≫ p = biprod.desc p q := by ext <;> simp [hg]
      rw [Category.assoc, h, kernel.condition])) (kernel.ι _ ≫ biprod.snd)
  inv := kernel.lift _ (biprod.desc (kernel.ι p ≫ biprod.inl) (biprod.inr - g ≫ biprod.inl))
    (by ext <;> simp [hg])
  hom_inv_id := by
    ext <;> simp
  inv_hom_id := by
    ext <;> simp

/-- An epimorphism `p : P ⟶ M` from a projective object factors through the projective cover of `M`
by an epimorphism `f`. Its kernel is projective, and the kernel of `p` is that of the cover plus that
of `f`. -/
theorem exists_factor (c : ProjectiveCover M) {P : C} (hP : Projective P) (p : P ⟶ M)
    (hp : Epi p) : ∃ f : P ⟶ c.P, f ≫ c.π = p ∧ Epi f ∧ Projective (kernel f) ∧
      Nonempty (kernel p ≅ c.heller ⊞ kernel f) := by
  obtain ⟨hc, hπ, hess⟩ := c.isProjectiveCover
  let f := Projective.factorThru p c.π
  have hf : f ≫ c.π = p := Projective.factorThru_comp p c.π
  have hfe : Epi f := hess f (hf ▸ hp)
  let s := Projective.factorThru (𝟙 c.P) f
  have hs : s ≫ f = 𝟙 _ := Projective.factorThru_comp _ _
  let r : P ⟶ kernel f := kernel.lift f (𝟙 P - f ≫ s) (by simp [hs])
  have hr : r ≫ kernel.ι f = 𝟙 P - f ≫ s := kernel.lift_ι _ _ _
  have hsr : s ≫ r = 0 := by
    rw [← cancel_mono (kernel.ι f)]
    simp [hr, reassoc_of% hs]
  have hir : kernel.ι f ≫ r = 𝟙 _ := by
    rw [← cancel_mono (kernel.ι f)]
    simp [hr]
  obtain ⟨φ, hφ⟩ : ∃ φ : c.P ⊞ kernel f ≅ P, φ.hom ≫ p = biprod.desc c.π 0 :=
    ⟨{ hom := biprod.desc s (kernel.ι f)
       inv := biprod.lift f r
       hom_inv_id := by ext <;> simp [hs, hsr, hir]
       inv_hom_id := by simp [hr] }, by ext <;> simp [← hf, reassoc_of% hs]⟩
  exact ⟨f, hf, hfe, Retract.projective ⟨kernel.ι f, r, hir⟩,
    ⟨(kernelIsIsoComp φ.hom p).symm ≪≫ kernelIsoOfEq hφ ≪≫ kernelDesc c.π 0 0 (by simp)⟩⟩

/-- The kernel of the direct sum of two morphisms is the direct sum of their kernels. -/
noncomputable def kernelMapIso {P P' : C} (p : P ⟶ M) (p' : P' ⟶ M') :
    kernel p ⊞ kernel p' ≅ kernel (biprod.map p p') where
  hom := kernel.lift _ (biprod.map (kernel.ι p) (kernel.ι p')) (by ext <;> simp)
  inv := biprod.lift (kernel.lift p (kernel.ι _ ≫ biprod.fst) (by
      rw [Category.assoc, ← biprod.map_fst p p', kernel.condition_assoc, zero_comp]))
    (kernel.lift p' (kernel.ι _ ≫ biprod.snd) (by
      rw [Category.assoc, ← biprod.map_snd p p', kernel.condition_assoc, zero_comp]))
  hom_inv_id := by
    ext <;> simp
  inv_hom_id := by
    ext <;> simp

/-- If `p : P ⟶ M` is a projective cover, then `p` plus the identity of an object `X` is essential:
a morphism to `P ⊞ X` whose composite to `M ⊞ X` is an epimorphism is one itself. -/
theorem epi_of_epi_map {P : C} {p : P ⟶ M} (hp : IsProjectiveCover p) (X : C) {Q : C}
    (g : Q ⟶ P ⊞ X) (hg : Epi (g ≫ biprod.map p (𝟙 X))) : Epi g := by
  have h2 : Epi (g ≫ biprod.snd) := by
    have : g ≫ biprod.snd = (g ≫ biprod.map p (𝟙 X)) ≫ biprod.snd := by simp
    rw [this]
    infer_instance
  have h1 : Epi (kernel.ι (g ≫ biprod.snd) ≫ g ≫ biprod.fst) := by
    refine hp.2.2 _ ?_
    rw [epi_iff_surjective_up_to_refinements]
    intro A y
    obtain ⟨A', π, hπ, x, hx⟩ := surjective_up_to_refinements_of_epi
      (g ≫ biprod.map p (𝟙 X)) (y ≫ biprod.inl)
    have hx1 := hx =≫ biprod.fst
    have hx2 := hx =≫ biprod.snd
    simp only [Category.assoc, biprod.inl_fst, Category.comp_id, biprod.map_fst, biprod.inl_snd,
      comp_zero, biprod.map_snd] at hx1 hx2
    exact ⟨A', π, hπ, kernel.lift _ x hx2.symm, by simp [hx1]⟩
  refine Preadditive.epi_of_cancel_zero _ fun h hh => ?_
  have hι : kernel.ι (g ≫ biprod.snd) ≫ g =
      (kernel.ι (g ≫ biprod.snd) ≫ g ≫ biprod.fst) ≫ biprod.inl := by
    ext <;> simp
  have hl : biprod.inl ≫ h = 0 := by
    rw [← cancel_epi (kernel.ι (g ≫ biprod.snd) ≫ g ≫ biprod.fst), ← Category.assoc, ← hι]
    simp [hh]
  have hh' : biprod.snd ≫ biprod.inr ≫ h = h := by ext <;> simp [hl]
  have hr : biprod.inr ≫ h = 0 := by
    rw [← cancel_epi (g ≫ biprod.snd)]
    simp [hh', hh]
  ext <;> simp [hl, hr]

/-- Two projective covers of `M` are isomorphic over `M`. -/
theorem exists_iso (c c' : ProjectiveCover M) : ∃ φ : c.P ≅ c'.P, φ.hom ≫ c'.π = c.π := by
  have := c.isProjectiveCover.1
  have := c'.isProjectiveCover.1
  have := c.isProjectiveCover.2.1
  have := c'.isProjectiveCover.2.1
  let f := Projective.factorThru c.π c'.π
  have hf : f ≫ c'.π = c.π := Projective.factorThru_comp _ _
  have : Epi f := c'.isProjectiveCover.2.2 f (hf ▸ inferInstance)
  let s := Projective.factorThru (𝟙 c'.P) f
  have hs : s ≫ f = 𝟙 _ := Projective.factorThru_comp _ _
  have : Epi s := c.isProjectiveCover.2.2 s (by
    rw [← hf, reassoc_of% hs]
    infer_instance)
  have : Mono s := mono_of_mono_fac hs
  have : IsIso s := isIso_of_mono_of_epi s
  exact ⟨⟨f, s, by rw [← cancel_epi s, reassoc_of% hs, Category.comp_id], hs⟩, hf⟩

/-- The direct sum of two projective covers is a projective cover. -/
theorem isProjectiveCover_map {P P' : C} {p : P ⟶ M} {p' : P' ⟶ M'} (hp : IsProjectiveCover p)
    (hp' : IsProjectiveCover p') : IsProjectiveCover (biprod.map p p') := by
  have := hp.1
  have := hp.2.1
  have := hp'.1
  have := hp'.2.1
  refine ⟨inferInstance, inferInstance, fun Q g hg => epi_of_epi_map hp P' g ?_⟩
  have h : Epi ((g ≫ biprod.map p (𝟙 P') ≫ (biprod.braiding M P').hom) ≫ biprod.map p' (𝟙 M)) := by
    have : (g ≫ biprod.map p (𝟙 P') ≫ (biprod.braiding M P').hom) ≫ biprod.map p' (𝟙 M) =
        (g ≫ biprod.map p p') ≫ (biprod.braiding M M').hom := by
      ext <;> simp
    rw [this]
    infer_instance
  have h' := epi_of_epi_map hp' M _ h
  have : g ≫ biprod.map p (𝟙 P') =
      (g ≫ biprod.map p (𝟙 P') ≫ (biprod.braiding M P').hom) ≫ (biprod.braiding M P').inv := by
    simp
  rw [this]
  infer_instance

end Abelian

section Artinian

variable {R : Type u} [Ring R] [IsArtinianRing R]

/-- A finitely generated module over a left Artinian ring has a projective cover: a projective
submodule of a free module that maps onto it and is minimal with this property. -/
theorem nonempty_projectiveCover (M : ModuleCat.{u} R) [Module.Finite R M] :
    Nonempty (ProjectiveCover M) := by
  obtain ⟨n, q, hq⟩ := Module.Finite.exists_fin' R M
  obtain ⟨U, ⟨hU, hUq⟩, hmin⟩ := IsArtinian.set_has_minimal
    {U : Submodule R (Fin n → R) | Module.Projective R U ∧ Function.Surjective (q.domRestrict U)}
    ⟨⊤, .of_equiv Submodule.topEquiv.symm, fun m => by
      obtain ⟨x, hx⟩ := hq m
      exact ⟨⟨x, trivial⟩, hx⟩⟩
  let π : ModuleCat.of R U ⟶ M := ModuleCat.ofHom (q.domRestrict U)
  have hπ : Epi π := (ModuleCat.epi_iff_surjective _).2 hUq
  refine ⟨⟨_, π, inferInstance, hπ, fun Q g hg => (ModuleCat.epi_iff_surjective _).2 ?_⟩⟩
  let f : U →ₗ[R] U := (Projective.factorThru π (g ≫ π) ≫ g).hom
  have hf : ∀ (n : ℕ) (x : U), π ((f ^ n) x) = π x := fun n => by
    induction n with
    | zero => exact fun _ => rfl
    | succ n ih =>
      intro x
      rw [pow_succ', Module.End.mul_apply]
      exact (ConcreteCategory.congr_hom ((Category.assoc _ _ _).trans
        (Projective.factorThru_comp π (g ≫ π))) _).trans (ih x)
  obtain ⟨n, hn, hn1⟩ := (f.eventually_isCompl_ker_pow_range_pow.and
    (Filter.eventually_ge_atTop 1)).exists
  have hr : LinearMap.range (f ^ n) = ⊤ := by
    by_contra h
    refine hmin ((LinearMap.range (f ^ n)).map U.subtype) ⟨?_, ?_⟩ ?_
    · have : Module.Projective R (LinearMap.range (f ^ n)) :=
        .of_split (LinearMap.range (f ^ n)).subtype (Submodule.projectionOnto _ _ hn.symm)
          (Submodule.projectionOnto_comp_subtype hn.symm)
      exact .of_equiv (Submodule.equivSubtypeMap U (LinearMap.range (f ^ n)))
    · intro m
      obtain ⟨x, rfl⟩ := hUq m
      exact ⟨⟨_, _, ⟨x, rfl⟩, rfl⟩, hf n x⟩
    · refine lt_of_le_of_ne (Submodule.map_subtype_le _ _) fun h' => h ?_
      exact Submodule.map_injective_of_injective U.subtype_injective
        (h'.trans (Submodule.map_subtype_top U).symm)
  intro x
  obtain ⟨y, hy⟩ := LinearMap.range_eq_top.1 hr x
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn1
  rw [pow_succ', Module.End.mul_apply] at hy
  exact ⟨_, hy⟩

end Artinian

end Published3.Links.ProjectiveCover
