import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Levelwise.TorsionExtensions

/-!
# Objects on which a transformation vanishes

Let `τ` be a transformation from an exact functor `T` to the identity of an abelian category `C`,
and let `i` be the inclusion of the category `A` of the objects on which `τ` vanishes. An object of
`C` is flat if `τ` is injective on it. Assume that every object of `C` is a quotient of a flat one.
Then the extensions in `C` of a flat object by an object of `A` are those of its largest quotient in
`A`. For an object `M` of `A` such that powers of a number `c` kill the extensions of `T M` in `A`,
the extensions in `A` and in `C` are the same up to powers of `c`.

## Main results

* `FurtherNotions.WebsterWilliamson.ext_eq_zero_of_injective`: extensions of flat objects by injective
  objects of `A`.
* `FurtherNotions.WebsterWilliamson.bijective_extMap`: extensions of flat objects.
* `FurtherNotions.WebsterWilliamson.isExtBijective_id`: extensions of the objects of `A`.
-/

open CategoryTheory Abelian Limits

universe w w' v v' u u'

namespace FurtherNotions.WebsterWilliamson

variable {C : Type u'} [Category.{v'} C] [Abelian C]

/-- Every extension of positive degree vanishes on the source of a surjective map. -/
theorem exists_epi_comp_eq_zero [HasExt.{w} C] [EnoughInjectives C] {X Y : C} {n : ℕ}
    (x : Ext X Y (n + 1)) :
    ∃ (Z : C) (p : Z ⟶ X), Epi p ∧ (Ext.mk₀ p).comp x (zero_add _) = 0 := by
  suffices h : ∀ {Y : C} {n : ℕ} (x : Ext X Y n), n ≠ 0 →
    ∃ (Z : C) (p : Z ⟶ X), Epi p ∧ (Ext.mk₀ p).comp x (zero_add _) = 0 from h x n.succ_ne_zero
  intro Y n x
  induction x using StatementNotions.EtaleCohomology.ext_induction with
  | zero f => exact fun h ↦ absurd rfl h
  | @succ S hS n x hx =>
    intro
    obtain rfl | hn := eq_or_ne n 0
    · obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective _ _).2 x
      have := hS.epi_g
      refine ⟨pullback f S.g, pullback.fst f S.g, inferInstance, ?_⟩
      rw [← Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀, pullback.condition,
        ← Ext.mk₀_comp_mk₀, Ext.comp_assoc_of_second_deg_zero, hS.comp_extClass, Ext.comp_zero]
    · obtain ⟨Z, p, hp, h⟩ := hx hn
      exact ⟨Z, p, hp, (Ext.comp_assoc _ _ _ _ _ (by lia)).symm.trans
        ((congrArg (Ext.comp · _ _) h).trans (Ext.zero_comp ..))⟩

variable {T : C ⥤ C} {τ : T ⟶ 𝟭 C}

omit [Abelian C] in
/-- The subobjects of a flat object are flat. -/
theorem mono_app_of_mono [PreservesFiniteLimits T] {X Y : C} (f : X ⟶ Y) [Mono f]
    [Mono (τ.app Y)] : Mono (τ.app X) :=
  have : Mono (τ.app X ≫ (𝟭 C).map f) := by
    rw [← τ.naturality]
    infer_instance
  mono_of_mono _ ((𝟭 C).map f)

variable [PreservesFiniteColimits T]

/-- The transformation vanishes on its cokernels. -/
theorem app_cokernel (X : C) : τ.app (cokernel (τ.app X)) = 0 := by
  rw [← cancel_epi (T.map (cokernel.π (τ.app X))), τ.naturality, comp_zero]
  exact cokernel.condition _

variable {A : Type u} [Category.{v} A] {i : A ⥤ C}

/-- The cokernel of `τ` is an object of `A`. -/
theorem exists_exact (hi : ∀ X, τ.app X = 0 → i.essImage X) (X : C) :
    ∃ (Q : A) (q : X ⟶ i.obj Q) (w : τ.app X ≫ q = 0), Epi q ∧ (ShortComplex.mk _ _ w).Exact := by
  obtain ⟨Q, ⟨e⟩⟩ := hi _ (app_cokernel (τ := τ) X)
  have w : τ.app X ≫ cokernel.π (τ.app X) ≫ e.inv = 0 := by simp
  exact ⟨Q, _, w, inferInstance, (ShortComplex.exact_iff_of_iso
    (ShortComplex.isoMk (S₁ := .mk _ _ (cokernel.condition (τ.app X))) (S₂ := .mk _ _ w)
      (Iso.refl _) (Iso.refl _) e.symm)).1 (ShortComplex.exact_cokernel _)⟩

variable [T.Additive] [PreservesFiniteLimits T]

/-- If `τ` is zero on the first object of a short exact sequence and injective on the third one,
then the first object embeds in the cokernel of `τ` on the second one. -/
theorem mono_comp_cokernel {S : ShortComplex C} (hS : S.ShortExact) (h₁ : τ.app S.X₁ = 0)
    [Mono (τ.app S.X₃)] : Mono (S.f ≫ cokernel.π (τ.app S.X₂)) := by
  have := hS.mono_f
  refine Preadditive.mono_of_cancel_zero _ fun {X} a ha ↦ ?_
  obtain ⟨Y, q, hq, b, hb⟩ : ∃ (Y : C) (q : Y ⟶ X) (_ : Epi q) (b : Y ⟶ T.obj S.X₂),
      q ≫ a ≫ S.f = b ≫ τ.app S.X₂ :=
    (ShortComplex.exact_cokernel (τ.app S.X₂)).exact_up_to_refinements (a ≫ S.f)
      (by rw [Category.assoc, ha])
  have h : b ≫ T.map S.g = 0 := by
    rw [← cancel_mono (τ.app S.X₃), Category.assoc, τ.naturality, zero_comp, ← Category.assoc, ← hb]
    simp
  obtain ⟨Z, r, hr, c, hc⟩ : ∃ (Z : C) (r : Z ⟶ Y) (_ : Epi r) (c : Z ⟶ T.obj S.X₁),
      r ≫ b = c ≫ T.map S.f := (hS.map_of_exact T).exact.exact_up_to_refinements b h
  rw [← cancel_mono S.f, ← cancel_epi q, ← cancel_epi r, hb, reassoc_of% hc, τ.naturality, h₁]
  simp

/-- The snake lemma for a short exact sequence whose second object is flat and on whose third object
`τ` vanishes. -/
theorem exists_mono_exact {S : ShortComplex C} (hS : S.ShortExact) [Mono (τ.app S.X₂)]
    (h₃ : τ.app S.X₃ = 0) {Q₁ Q₂ : C} {q₁ : S.X₁ ⟶ Q₁} {q₂ : S.X₂ ⟶ Q₂}
    {w₁ : τ.app S.X₁ ≫ q₁ = 0} {w₂ : τ.app S.X₂ ≫ q₂ = 0} [Epi q₁]
    (hq₁ : (ShortComplex.mk _ _ w₁).Exact) (hq₂ : (ShortComplex.mk _ _ w₂).Exact) {v : Q₁ ⟶ Q₂}
    (hv : q₁ ≫ v = S.f ≫ q₂) :
    ∃ (δ : T.obj S.X₃ ⟶ Q₁) (w : δ ≫ v = 0), Mono δ ∧ (ShortComplex.mk _ _ w).Exact := by
  have := hS.mono_f
  have hT := hS.map_of_exact T
  have : Epi (S.map T).g := hT.epi_g
  have : Epi (T.map S.g) := hT.epi_g
  obtain ⟨s, hs⟩ : ∃ s : T.obj S.X₂ ⟶ S.X₁, s ≫ S.f = τ.app S.X₂ :=
    ⟨_, hS.exact.lift_f _ ((τ.naturality S.g).symm.trans (by rw [h₃, comp_zero]))⟩
  have hs' : T.map S.f ≫ s = τ.app S.X₁ := by
    rw [← cancel_mono S.f, Category.assoc, hs]
    exact τ.naturality S.f
  obtain ⟨δ, hδ⟩ : ∃ δ : T.obj S.X₃ ⟶ Q₁, T.map S.g ≫ δ = s ≫ q₁ :=
    ⟨_, hT.exact.g_desc (s ≫ q₁)
      ((Category.assoc ..).symm.trans ((congrArg (· ≫ q₁) hs').trans w₁))⟩
  have w : δ ≫ v = 0 := by
    rw [← cancel_epi (T.map S.g), reassoc_of% hδ, hv, reassoc_of% hs, comp_zero]
    exact w₂
  refine ⟨δ, w, Preadditive.mono_of_cancel_zero _ fun {X} a ha ↦ ?_,
    (ShortComplex.exact_iff_exact_up_to_refinements _).2 fun X a ha ↦ ?_⟩
  · obtain ⟨Y, r, hr, b, hb⟩ := surjective_up_to_refinements_of_epi (T.map S.g) a
    obtain ⟨Z, r', hr', d, hd⟩ : ∃ (Z : C) (r' : Z ⟶ Y) (_ : Epi r') (d : Z ⟶ T.obj S.X₁),
        r' ≫ b ≫ s = d ≫ τ.app S.X₁ := hq₁.exact_up_to_refinements (b ≫ s) (by
      rw [Category.assoc, ← hδ, ← reassoc_of% hb, ha, comp_zero])
    have h : r' ≫ b = d ≫ T.map S.f := by
      rw [← cancel_mono (τ.app S.X₂), ← hs, Category.assoc, Category.assoc, reassoc_of% hs',
        reassoc_of% hd]
    rw [← cancel_epi r, ← cancel_epi r', hb, reassoc_of% h, ← T.map_comp, S.zero]
    simp
  · obtain ⟨Y, r, hr, b, hb⟩ := surjective_up_to_refinements_of_epi q₁ a
    obtain ⟨Z, r', hr', d, hd⟩ : ∃ (Z : C) (r' : Z ⟶ Y) (_ : Epi r') (d : Z ⟶ T.obj S.X₂),
        r' ≫ b ≫ S.f = d ≫ τ.app S.X₂ := hq₂.exact_up_to_refinements (b ≫ S.f) (by
      rw [Category.assoc, ← hv, ← reassoc_of% hb]
      exact (congrArg (r ≫ ·) ha).trans comp_zero)
    have h : r' ≫ b = d ≫ s := by
      rw [← cancel_mono S.f, Category.assoc, Category.assoc, hs, hd]
    exact ⟨Z, r' ≫ r, inferInstance, d ≫ T.map S.g, by
      rw [Category.assoc, hb, reassoc_of% h, Category.assoc, hδ]⟩

variable [Abelian A] [i.Full] [i.Faithful] (hi : ∀ X, τ.app X = 0 ↔ i.essImage X)

include hi

section Injective

variable [PreservesFiniteLimits i]

/-- If the third object of a short exact sequence is flat, and the first one is an injective object
of `A`, then the first object is a direct summand. -/
theorem exists_comp_eq_id {S : ShortComplex C} (hS : S.ShortExact) [Mono (τ.app S.X₃)] {J : A}
    [Injective J] (e : S.X₁ ≅ i.obj J) : ∃ r : S.X₂ ⟶ S.X₁, S.f ≫ r = 𝟙 _ := by
  obtain ⟨Q, ⟨c⟩⟩ := (hi _).1 (app_cokernel (τ := τ) S.X₂)
  have := mono_comp_cokernel hS ((hi _).2 ⟨J, ⟨e.symm⟩⟩)
  let m : J ⟶ Q := i.preimage (e.inv ≫ (S.f ≫ cokernel.π (τ.app S.X₂)) ≫ c.inv)
  have : Mono (i.map m) := by
    rw [i.map_preimage]
    infer_instance
  have : Mono m := i.mono_of_mono_map this
  refine ⟨cokernel.π (τ.app S.X₂) ≫ c.inv ≫ i.map (Injective.factorThru (𝟙 J) m) ≫ e.inv, ?_⟩
  have h : i.map m ≫ i.map (Injective.factorThru (𝟙 J) m) = 𝟙 _ := by
    rw [← i.map_comp, Injective.comp_factorThru, i.map_id]
  rw [i.map_preimage] at h
  rw [← cancel_epi e.inv, ← cancel_mono e.hom]
  simpa using h

/-- The maps from a flat object to a quotient by an injective object of `A` lift. -/
theorem exists_comp_eq {S : ShortComplex C} (hS : S.ShortExact) {J : A} [Injective J]
    (e : S.X₁ ≅ i.obj J) {F : C} [Mono (τ.app F)] (f : F ⟶ S.X₃) :
    ∃ g : F ⟶ S.X₂, g ≫ S.g = f := by
  have := hS.mono_f
  have := hS.epi_g
  let k : S.X₁ ⟶ pullback f S.g := pullback.lift 0 S.f (by simp)
  have hk : k ≫ pullback.snd f S.g = S.f := pullback.lift_snd ..
  have : Mono k := mono_of_mono_fac hk
  let E := ShortComplex.mk k (pullback.fst f S.g) (pullback.lift_fst ..)
  have hE : E.ShortExact :=
    { exact := E.exact_of_f_is_kernel (KernelFork.IsLimit.ofι' _ _ fun {X} a ha ↦
        have h : (a ≫ pullback.snd f S.g) ≫ S.g = 0 := by
          rw [Category.assoc, ← pullback.condition, reassoc_of% ha, zero_comp]
        have h' : (hS.exact.lift _ h ≫ k) ≫ pullback.fst f S.g = a ≫ pullback.fst f S.g := by
          rw [Category.assoc, pullback.lift_fst, comp_zero]
          exact ha.symm
        ⟨hS.exact.lift _ h, pullback.hom_ext h' (by simp [E, hk])⟩) }
  obtain ⟨r, hr⟩ := exists_comp_eq_id hi hE e
  have h : E.f ≫ (𝟙 _ - r ≫ k) = 0 := by
    rw [Preadditive.comp_sub, Category.comp_id]
    exact sub_eq_zero.2 (by rw [reassoc_of% hr])
  have hs := hE.exact.g_desc _ h
  refine ⟨hE.exact.desc _ h ≫ pullback.snd f S.g, (cancel_epi (pullback.fst f S.g)).1 ?_⟩
  rw [Category.assoc, reassoc_of% hs, Preadditive.sub_comp, Category.id_comp, Category.assoc,
    reassoc_of% hk, S.zero, comp_zero, sub_zero, pullback.condition]

variable [HasExt.{w} C] [EnoughInjectives C]
  (hτ : ∀ X : C, ∃ (P : C) (p : P ⟶ X), Epi p ∧ Mono (τ.app P))

include hτ

/-- The extensions of flat objects by the injective objects of `A` vanish. -/
theorem ext_eq_zero_of_injective {J : A} [Injective J] {F : C} (hF : Mono (τ.app F)) {n : ℕ}
    (x : Ext F (i.obj J) (n + 1)) : x = 0 := by
  induction n generalizing F with
  | zero =>
    let S := ShortComplex.mk (Injective.ι (i.obj J)) (cokernel.π _) (cokernel.condition _)
    have hS : S.ShortExact := { exact := ShortComplex.exact_cokernel _ }
    have : Injective S.X₂ := inferInstanceAs (Injective (Injective.under _))
    obtain ⟨y, rfl⟩ := Ext.covariant_sequence_exact₁ _ hS x (Ext.eq_zero_of_injective _) rfl
    obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective _ _).2 y
    obtain ⟨g, rfl⟩ := exists_comp_eq hi hS (Iso.refl _) f
    rw [← Ext.mk₀_comp_mk₀, Ext.comp_assoc_of_second_deg_zero, hS.comp_extClass, Ext.comp_zero]
  | succ n ih =>
    obtain ⟨Z, p, hp, hx⟩ := exists_epi_comp_eq_zero x
    obtain ⟨P, q, hq, hP⟩ := hτ Z
    let S := ShortComplex.mk (kernel.ι (q ≫ p)) (q ≫ p) (kernel.condition _)
    have hS : S.ShortExact := { exact := ShortComplex.exact_kernel _ }
    obtain ⟨y, rfl⟩ := Ext.contravariant_sequence_exact₃ hS _ x (by
      rw [← Ext.mk₀_comp_mk₀, Ext.comp_assoc_of_second_deg_zero, hx, Ext.comp_zero])
        (add_comm 1 (n + 1))
    rw [ih (mono_app_of_mono S.f) y, Ext.comp_zero]

variable [PreservesFiniteColimits i] [i.Additive] [HasExt.{w'} A] [EnoughInjectives A]

/-- The extensions of a flat object by an object of `A` are those of its largest quotient in `A`. -/
theorem bijective_extMap {F : C} (hF : Mono (τ.app F)) {Q : A} {q : F ⟶ i.obj Q} [Epi q]
    {w : τ.app F ≫ q = 0} (hq : (ShortComplex.mk _ _ w).Exact) (N : A) (n : ℕ) :
    Function.Bijective (extMap i q N n) := by
  induction n generalizing N with
  | zero =>
    refine ⟨(injective_iff_map_eq_zero _).2 fun x hx ↦ ?_, fun y ↦ ?_⟩
    · obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective _ _).2 x
      rw [extMap_apply, Ext.mapExactFunctor_mk₀, Ext.mk₀_comp_mk₀, ← Ext.mk₀_zero] at hx
      have := (Ext.mk₀_bijective _ _).1 hx
      rw [i.map_injective ((cancel_epi q).1 (this.trans (by simp)) : i.map f = i.map 0),
        Ext.mk₀_zero]
    · obtain ⟨g, rfl⟩ := (Ext.mk₀_bijective _ _).2 y
      have hg : τ.app F ≫ g = 0 := (τ.naturality g).symm.trans
        ((congrArg (T.map g ≫ ·) ((hi _).2 (i.obj_mem_essImage N))).trans comp_zero)
      refine ⟨Ext.mk₀ (i.preimage (hq.desc g hg)), ?_⟩
      rw [extMap_apply, Ext.mapExactFunctor_mk₀, Ext.mk₀_comp_mk₀, i.map_preimage]
      exact congrArg Ext.mk₀ (hq.g_desc g hg)
  | succ n ih =>
    let S := ShortComplex.mk (Injective.ι N) (cokernel.π _) (cokernel.condition _)
    have hS : S.ShortExact := { exact := ShortComplex.exact_cokernel _ }
    have : Injective S.X₂ := inferInstanceAs (Injective (Injective.under _))
    have key (y : Ext Q S.X₃ n) : extMap i q N (n + 1) (y.comp hS.extClass rfl) =
        (extMap i q S.X₃ n y).comp (hS.map_of_exact i).extClass rfl := by
      rw [extMap_apply, extMap_apply, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_extClass]
      exact (Ext.comp_assoc _ _ _ _ _ (by lia)).symm
    refine ⟨(injective_iff_map_eq_zero _).2 fun x hx ↦ ?_, fun w ↦ ?_⟩
    · obtain ⟨y, rfl⟩ := Ext.covariant_sequence_exact₁ _ hS x (Ext.eq_zero_of_injective _) rfl
      obtain ⟨z, hz⟩ := Ext.covariant_sequence_exact₃ _ (hS.map_of_exact i) _ rfl
        ((key y).symm.trans hx)
      obtain ⟨z, rfl⟩ := (ih _).2 z
      obtain rfl : z.comp (Ext.mk₀ S.g) (add_zero n) = y := (ih _).1 (Eq.trans (by
        rw [extMap_apply, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀]
        exact (Ext.comp_assoc_of_third_deg_zero ..).symm) hz)
      rw [Ext.comp_assoc_of_second_deg_zero, hS.comp_extClass, Ext.comp_zero]
    · obtain ⟨u, rfl⟩ := Ext.covariant_sequence_exact₁ _ (hS.map_of_exact i) w
        (ext_eq_zero_of_injective hi hτ hF _) rfl
      obtain ⟨y, rfl⟩ := (ih _).2 u
      exact ⟨y.comp hS.extClass rfl, key y⟩

end Injective

variable [PreservesFiniteLimits i] [PreservesFiniteColimits i] [i.Additive] [HasExt.{w} C]
  [EnoughInjectives C] [HasExt.{w'} A] [EnoughInjectives A]

/-- If powers of `c` kill the extensions of `T M` by `N` in `A`, then the extensions of `M` by `N`
in `A` and in `C` are the same up to powers of `c`. -/
theorem isExtBijective_id (hτ : ∀ X : C, ∃ (P : C) (p : P ⟶ X), Epi p ∧ Mono (τ.app P)) {M N : A}
    {c : ℕ} (h : ∀ V : A, Nonempty (i.obj V ≅ T.obj (i.obj M)) →
      ∀ {n : ℕ} (x : Ext V N n), ∃ m : ℕ, c ^ m • x = 0) :
    IsExtBijective i c (𝟙 (i.obj M)) N := by
  obtain ⟨P, p, hp, hP⟩ := hτ (i.obj M)
  let S := ShortComplex.mk (kernel.ι p) p (kernel.condition _)
  have hS : S.ShortExact := { exact := ShortComplex.exact_kernel _ }
  have hP' : Mono (τ.app S.X₂) := hP
  have hM : τ.app S.X₃ = 0 := (hi _).2 (i.obj_mem_essImage M)
  have hF {F : C} (hF : Mono (τ.app F)) {Q : A} {q : F ⟶ i.obj Q} (_ : Epi q)
      {w : τ.app F ≫ q = 0} (hq : (ShortComplex.mk _ _ w).Exact) : IsExtBijective i c q N := by
    have hq' := bijective_extMap hi hτ hF hq N
    exact ⟨fun {n x} hx ↦ ⟨0, by rw [(hq' n).1 (hx.trans (map_zero _).symm), smul_zero]⟩,
      fun {n} y ↦ ⟨0, ((hq' n).2 y).imp fun x hx ↦ by rw [hx, pow_zero, one_smul]⟩⟩
  obtain ⟨Q₁, q₁, w₁, _, hq₁⟩ := exists_exact (fun X ↦ (hi X).1) S.X₁
  obtain ⟨Q₂, q₂, w₂, _, hq₂⟩ := exists_exact (fun X ↦ (hi X).1) S.X₂
  have e₁ : τ.app S.X₁ ≫ S.f ≫ q₂ = 0 := by
    rw [← Category.assoc]
    exact (congrArg (· ≫ q₂) (τ.naturality S.f).symm).trans
      ((Category.assoc ..).trans ((congrArg (T.map S.f ≫ ·) w₂).trans comp_zero))
  have e₂ : τ.app S.X₂ ≫ S.g = 0 :=
    (τ.naturality S.g).symm.trans ((congrArg (T.map S.g ≫ ·) hM).trans comp_zero)
  obtain ⟨v, hv⟩ : ∃ v : Q₁ ⟶ Q₂, q₁ ≫ i.map v = S.f ≫ q₂ :=
    ⟨i.preimage (hq₁.desc _ e₁), by rw [i.map_preimage]; exact hq₁.g_desc _ e₁⟩
  obtain ⟨g, hg⟩ : ∃ g : Q₂ ⟶ M, q₂ ≫ i.map g = S.g :=
    ⟨i.preimage (hq₂.desc _ e₂), by rw [i.map_preimage]; exact hq₂.g_desc _ e₂⟩
  have : Epi g := i.epi_of_epi_map (epi_of_epi_fac (hg : _ = p))
  let U := ShortComplex.mk (kernel.ι g) g (kernel.condition _)
  have hU : U.ShortExact := { exact := ShortComplex.exact_kernel _ }
  have hvg : v ≫ g = 0 := i.map_injective ((cancel_epi q₁).1 (by
    rw [i.map_comp, reassoc_of% hv, hg, S.zero, i.map_zero, comp_zero]))
  obtain ⟨u, hu⟩ : ∃ u : Q₁ ⟶ U.X₁, u ≫ U.f = v := ⟨_, kernel.lift_ι g v hvg⟩
  have : Mono (i.map U.f) := inferInstanceAs (Mono (i.map (kernel.ι g)))
  have : Epi u := i.epi_of_epi_map ((epi_iff_surjective_up_to_refinements _).2 fun X a ↦ by
    obtain ⟨Y, r, hr, b, hb⟩ := surjective_up_to_refinements_of_epi q₂ (a ≫ i.map U.f)
    have hb' : b ≫ S.g = 0 := by
      rw [← hg, ← reassoc_of% hb, ← i.map_comp, U.zero, i.map_zero, comp_zero, comp_zero]
    refine ⟨Y, r, hr, hS.exact.lift b hb' ≫ q₁, (cancel_mono (i.map U.f)).1 ?_⟩
    rw [Category.assoc, hb, Category.assoc, Category.assoc, ← i.map_comp, hu, hv,
      hS.exact.lift_f_assoc])
  obtain ⟨δ, w, hδ, hδ'⟩ := exists_mono_exact hS hM hq₁ hq₂ hv
  obtain ⟨V, ⟨e⟩⟩ := (hi (T.obj (i.obj M))).1 ((cancel_mono δ).1 ((τ.naturality δ).symm.trans
    (by rw [(hi _).2 (i.obj_mem_essImage Q₁), comp_zero, zero_comp])))
  have hδu : δ ≫ i.map u = 0 := by
    rw [← cancel_mono (i.map U.f), Category.assoc, ← i.map_comp, hu, w, zero_comp]
  let K := ShortComplex.mk (i.preimage (e.hom ≫ δ)) u
    (i.map_injective (by rw [i.map_comp, i.map_preimage, Category.assoc, hδu]; simp))
  have : Mono K.f := i.mono_of_mono_map (by rw [i.map_preimage]; infer_instance)
  let φ : K.map i ⟶ .mk _ _ w := ⟨e.hom, 𝟙 _, i.map U.f,
    ((Category.comp_id _).trans (i.map_preimage _)).symm,
      (Category.id_comp _).trans ((congrArg i.map hu.symm).trans (i.map_comp u U.f))⟩
  have : Epi φ.τ₁ := inferInstanceAs (Epi e.hom)
  have : IsIso φ.τ₂ := inferInstanceAs (IsIso (𝟙 _))
  have : Mono φ.τ₃ := inferInstanceAs (Mono (i.map U.f))
  have hK : K.ShortExact :=
    { exact := (ShortComplex.exact_map_iff_of_faithful K i).1
        ((ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).2 hδ') }
  exact .of_comm hS hU (by rw [Category.assoc, ← i.map_comp, hu, hv])
    (hg.trans (Category.comp_id _).symm)
      (.of_shortExact hK (hF (mono_app_of_mono S.f) ‹_› hq₁) (h V ⟨e⟩)) (hF hP' ‹_› hq₂)

end FurtherNotions.WebsterWilliamson
