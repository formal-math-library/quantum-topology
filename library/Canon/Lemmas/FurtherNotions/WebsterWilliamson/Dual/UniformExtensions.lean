import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Levelwise.AdicExtensions
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Levelwise.TorsionFunctors

/-!
# Extensions up to multiples by one number

The comparisons of extensions up to powers of a number `c` hold with one power of `c` for all
extensions: the extensions of `ℓ`-adic systems by a constructible one are those of Weil systems, up
to multiples by `ℓ ^ 3`.

## Main definitions

* `FurtherNotions.WebsterWilliamson.Uniform.IsExtBijective i c q N`: the map of extensions is bijective
  up to multiples by `c`.
* `FurtherNotions.WebsterWilliamson.Uniform.IsBijectiveUpTo F c X Y`: the functor `F` is bijective up to
  multiples by `c` on the maps from `X` to `Y`.

## Main results

* `FurtherNotions.WebsterWilliamson.Uniform.isExtBijective_of_isConstructible`
* `FurtherNotions.WebsterWilliamson.Uniform.isBijectiveUpTo_mapDerivedPlus`
-/

open CategoryTheory Abelian DerivedCategory Limits Opposite WebsterWilliamson

universe w w' v v' u u'

noncomputable section

namespace FurtherNotions.WebsterWilliamson.Uniform

section

variable {A : Type u} [Category.{v} A] [Abelian A] [HasExt.{w} A] {C : Type u'} [Category.{v'} C]
  [Abelian C] [HasExt.{w'} C] (i : A ⥤ C) [i.Additive] [PreservesFiniteLimits i]
  [PreservesFiniteColimits i]

/-- The map from the extensions of `Q` to those of `X` is bijective up to multiples by `c`. -/
structure IsExtBijective (c : ℕ) {X : C} {Q : A} (q : X ⟶ i.obj Q) (N : A) : Prop where
  /-- The number `c` kills the extensions that vanish. -/
  injective {n : ℕ} {x : Ext Q N n} (hx : extMap i q N n x = 0) : c • x = 0
  /-- The multiple by `c` of every extension comes from `Q`. -/
  surjective {n : ℕ} (y : Ext X (i.obj N) n) : ∃ x : Ext Q N n, extMap i q N n x = c • y

variable {i} {N : A}

namespace IsExtBijective

open FurtherNotions.WebsterWilliamson.IsExtBijective (extClass_comp)

variable {c d : ℕ}

theorem of_dvd {X : C} {Q : A} {q : X ⟶ i.obj Q} (hq : IsExtBijective i c q N) (h : c ∣ d) :
    IsExtBijective i d q N := by
  obtain ⟨e, rfl⟩ := h
  refine ⟨fun hx ↦ by rw [mul_comm, mul_smul, hq.injective hx, smul_zero], fun y ↦ ?_⟩
  obtain ⟨x, hx⟩ := hq.surjective y
  exact ⟨e • x, by rw [map_nsmul, hx, smul_smul, mul_comm]⟩

/-- The quotient of `Q` by an object whose extensions `d` kills. -/
theorem of_shortExact {S : ShortComplex A} (hS : S.ShortExact) {X : C} {q : X ⟶ i.obj S.X₂}
    (hq : IsExtBijective i c q N) (h : ∀ {n : ℕ} (x : Ext S.X₁ N n), d • x = 0) :
    IsExtBijective i (d * c) (q ≫ i.map S.g) N where
  injective {n x} hx := by
    have hm := hq.injective ((extMap_comp_map q S.g x).symm.trans hx)
    rw [← comp_nsmul] at hm
    obtain _ | n := n
    · have := hS.epi_g
      rw [mul_smul, eq_zero_of_epi hm, smul_zero]
    · obtain ⟨y, hy⟩ := Ext.contravariant_sequence_exact₃ hS N _ hm (add_comm 1 n)
      rw [mul_smul, ← hy, ← comp_nsmul, h y, Ext.comp_zero]
  surjective {n} y := by
    obtain ⟨x, hx⟩ := hq.surjective y
    have hr := h ((Ext.mk₀ S.f).comp x (zero_add n))
    rw [← comp_nsmul] at hr
    obtain ⟨z, hz⟩ := Ext.contravariant_sequence_exact₂ hS N _ hr
    exact ⟨z, by rw [mul_smul, ← hx, ← map_nsmul, ← hz, extMap_comp_map]⟩

section

variable {S : ShortComplex C} (hS : S.ShortExact) {U : ShortComplex A} (hU : U.ShortExact)
  {q₁ : S.X₁ ⟶ i.obj U.X₁} {q₂ : S.X₂ ⟶ i.obj U.X₂} {q₃ : S.X₃ ⟶ i.obj U.X₃}
  (h₁₂ : q₁ ≫ i.map U.f = S.f ≫ q₂) (h₂₃ : q₂ ≫ i.map U.g = S.g ≫ q₃)
include hS hU h₁₂ h₂₃

/-- The five lemma for a map of short exact sequences. -/
theorem of_comm (h₁ : IsExtBijective i c q₁ N) (h₂ : IsExtBijective i c q₂ N) :
    IsExtBijective i (c ^ 3) q₃ N where
  injective {n x} hx := by
    have h : extMap i q₂ N n ((Ext.mk₀ U.g).comp x (zero_add n)) = 0 := by
      rw [← extMap_comp_map, h₂₃, ← mk₀_comp_extMap, hx, Ext.comp_zero]
    have hm := h₂.injective h
    rw [← comp_nsmul] at hm
    obtain _ | n := n
    · have := hU.epi_g
      rw [pow_succ, mul_smul, eq_zero_of_epi hm, smul_zero]
    · obtain ⟨y, hy⟩ := Ext.contravariant_sequence_exact₃ hU N _ hm (add_comm 1 n)
      obtain ⟨w, hw⟩ := Ext.contravariant_sequence_exact₁ hS _ (extMap i q₁ N n y) (add_comm 1 n)
        (by rw [extClass_comp hS hU h₁₂ h₂₃, hy, map_nsmul, hx, smul_zero])
      obtain ⟨w', hw'⟩ := h₂.surjective w
      have h' : extMap i q₁ N n (c • y - (Ext.mk₀ U.f).comp w' (zero_add n)) = 0 := by
        rw [map_sub, map_nsmul, ← hw, ← extMap_comp_map, h₁₂, ← mk₀_comp_extMap, hw', comp_nsmul,
          sub_self]
      have := congrArg (Ext.comp hU.extClass · (add_comm 1 n)) (h₁.injective h')
      rw [comp_nsmul, comp_sub, comp_nsmul, hy, hU.extClass_comp_assoc, sub_zero,
        Ext.comp_zero] at this
      rw [pow_succ, pow_two, mul_smul, mul_smul, this]
  surjective {n} y := by
    obtain ⟨w, hw⟩ := h₂.surjective ((Ext.mk₀ S.g).comp y (zero_add n))
    have h : extMap i q₁ N n ((Ext.mk₀ U.f).comp w (zero_add n)) = 0 := by
      rw [← extMap_comp_map, h₁₂, ← mk₀_comp_extMap, hw, comp_nsmul,
        ← Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀, S.zero, Ext.mk₀_zero, Ext.zero_comp,
        smul_zero]
    have hr := h₁.injective h
    rw [← comp_nsmul] at hr
    obtain ⟨x, hx⟩ := Ext.contravariant_sequence_exact₂ hU N _ hr
    have h' : (Ext.mk₀ S.g).comp (c ^ 2 • y - extMap i q₃ N n x) (zero_add n) = 0 := by
      rw [comp_sub, comp_nsmul, mk₀_comp_extMap, ← h₂₃, extMap_comp_map, hx, map_nsmul, hw, pow_two,
        mul_smul, sub_self]
    obtain _ | n := n
    · have := hS.epi_g
      exact ⟨c • x, by
        rw [map_nsmul, ← sub_eq_zero.1 (eq_zero_of_epi h'), pow_succ' c 2, mul_smul]⟩
    · obtain ⟨t, ht⟩ := Ext.contravariant_sequence_exact₃ hS _ _ h' (add_comm 1 n)
      obtain ⟨t', ht'⟩ := h₁.surjective t
      refine ⟨c • x + hU.extClass.comp t' (add_comm 1 n), ?_⟩
      rw [map_add, ← extClass_comp hS hU h₁₂ h₂₃, ht', comp_nsmul, ht, map_nsmul, ← smul_add,
        add_sub_cancel, pow_succ' c 2, mul_smul]

end

end IsExtBijective

end

section

variable {C : Type u'} [Category.{v'} C] [Abelian C] {T : C ⥤ C} {τ : T ⟶ 𝟭 C}
  [PreservesFiniteColimits T] {A : Type u} [Category.{v} A] {i : A ⥤ C} [T.Additive]
  [PreservesFiniteLimits T] [Abelian A] [i.Full] [i.Faithful]
  (hi : ∀ X, τ.app X = 0 ↔ i.essImage X) [PreservesFiniteLimits i] [PreservesFiniteColimits i]
  [i.Additive] [HasExt.{w} C] [EnoughInjectives C] [HasExt.{w'} A] [EnoughInjectives A]
include hi

/-- If `c` kills the extensions of `T M` by `N` in `A`, then the extensions of `M` by `N` in `A` and
in `C` are the same up to multiples by `c ^ 3`. -/
theorem isExtBijective_id (hτ : ∀ X : C, ∃ (P : C) (p : P ⟶ X), Epi p ∧ Mono (τ.app P)) {M N : A}
    {c : ℕ} (h : ∀ V : A, Nonempty (i.obj V ≅ T.obj (i.obj M)) →
      ∀ {n : ℕ} (x : Ext V N n), c • x = 0) :
    IsExtBijective i (c ^ 3) (𝟙 (i.obj M)) N := by
  obtain ⟨P, p, hp, hP⟩ := hτ (i.obj M)
  let S := ShortComplex.mk (kernel.ι p) p (kernel.condition _)
  have hS : S.ShortExact := { exact := ShortComplex.exact_kernel _ }
  have hP' : Mono (τ.app S.X₂) := hP
  have hM : τ.app S.X₃ = 0 := (hi _).2 (i.obj_mem_essImage M)
  have hF {F : C} (hF : Mono (τ.app F)) {Q : A} {q : F ⟶ i.obj Q} (_ : Epi q)
      {w : τ.app F ≫ q = 0} (hq : (ShortComplex.mk _ _ w).Exact) : IsExtBijective i 1 q N := by
    have hq' := bijective_extMap hi hτ hF hq N
    exact ⟨fun {n x} hx ↦ by rw [(hq' n).1 (hx.trans (map_zero _).symm), smul_zero],
      fun {n} y ↦ ((hq' n).2 y).imp fun x hx ↦ by rw [hx, one_smul]⟩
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
      ((IsExtBijective.of_shortExact hK (hF (mono_app_of_mono S.f) ‹_› hq₁) (h V ⟨e⟩)).of_dvd
        (mul_one c).dvd) ((hF hP' ‹_› hq₂).of_dvd (one_dvd c))

end

section

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {R : Type} [CommRing R] {c : ℕ} {A : Type*} [Category* A] [Abelian A]
  [EnoughInjectives A] [HasExt A] {i : A ⥤ WeilSystem S F R} [i.Additive] [i.Full] [i.Faithful]
  [PreservesFiniteLimits i] [PreservesFiniteColimits i] [HasExt (WeilSystem S F R)]

/-- The extensions of such systems by a constructible one are those of Weil systems, up to multiples
by `c ^ 3`. -/
theorem isExtBijective_of_isConstructible
    (hi : ∀ V, i.essImage V ↔ ∀ m : ℕ, c ^ m • 𝟙 (V.obj.a.obj (op m)) = 0)
    (hc : ∀ x : R, c • x = 0 → x = 0) (M : A) {N : A}
    (hN : Weil.IsConstructible c (i.obj N).obj.a) : IsExtBijective i (c ^ 3) (𝟙 (i.obj M)) N := by
  refine isExtBijective_id (τ := scaledSystemMap S F R c) (fun X ↦ ?_) (exists_epi_mono_app hc)
    fun V ⟨e⟩ n x ↦ smul_eq_zero_of_iso_scaledSystem hi e hN x
  rw [scaledSystemMap_app_eq_zero_iff, ← hi]

end

section

variable {C D E : Type*} [Category* C] [Category* D] [Category* E] [Preadditive C] [Preadditive D]
  [Preadditive E]

/-- The functor `F` is bijective up to multiples by `c` on the maps from `X` to `Y`. -/
structure IsBijectiveUpTo (F : C ⥤ D) (c : ℕ) (X Y : C) : Prop where
  /-- The number `c` kills the maps that vanish. -/
  injective {f : X ⟶ Y} (hf : F.map f = 0) : c • f = 0
  /-- The multiple by `c` of every map has a preimage. -/
  surjective (g : F.obj X ⟶ F.obj Y) : ∃ f : X ⟶ Y, F.map f = c • g

variable {F : C ⥤ D} {c : ℕ} {X Y : C}

namespace IsBijectiveUpTo

theorem of_dvd (h : IsBijectiveUpTo F c X Y) {d : ℕ} (hd : c ∣ d) : IsBijectiveUpTo F d X Y := by
  obtain ⟨e, rfl⟩ := hd
  refine ⟨fun hf ↦ by rw [mul_comm, mul_smul, h.injective hf, smul_zero], fun g ↦ ?_⟩
  obtain ⟨f, hf⟩ := h.surjective (e • g)
  exact ⟨f, by rw [hf, mul_smul]⟩

theorem of_retract {X' Y' : C} (h : IsBijectiveUpTo F c X' Y') (r : Retract X X')
    (s : Retract Y Y') : IsBijectiveUpTo F c X Y where
  injective {f} hf := by
    have := h.injective (f := r.r ≫ f ≫ s.i) (by simp [hf])
    simpa using congr(r.i ≫ $this ≫ s.r)
  surjective g := by
    obtain ⟨f, hf⟩ := h.surjective (F.map r.r ≫ g ≫ F.map s.i)
    exact ⟨r.i ≫ f ≫ s.r, by simp [hf, ← F.map_comp, ← F.map_comp_assoc]⟩

theorem of_iso (h : IsBijectiveUpTo F c X Y) {X' Y' : C} (e : X ≅ X') (e' : Y ≅ Y') :
    IsBijectiveUpTo F c X' Y' :=
  h.of_retract (.ofIso e.symm) (.ofIso e'.symm)

theorem of_natIso (h : IsBijectiveUpTo F c X Y) {F' : C ⥤ D} (e : F ≅ F') :
    IsBijectiveUpTo F' c X Y where
  injective {f} hf := h.injective (by
    rw [← cancel_mono (e.hom.app Y), e.hom.naturality, hf, comp_zero, zero_comp])
  surjective g := by
    obtain ⟨f, hf⟩ := h.surjective (e.hom.app X ≫ g ≫ e.inv.app Y)
    refine ⟨f, ?_⟩
    rw [← cancel_epi (e.hom.app X), ← e.hom.naturality, hf]
    simp

theorem of_comp_right {G : D ⥤ E} [G.Full] [G.Faithful] [G.Additive]
    (h : IsBijectiveUpTo (F ⋙ G) c X Y) : IsBijectiveUpTo F c X Y where
  injective hf := h.injective ((congrArg G.map hf).trans (G.map_zero _ _))
  surjective g := by
    obtain ⟨f, hf⟩ := h.surjective (G.map g)
    exact ⟨f, G.map_injective (hf.trans (G.map_nsmul).symm)⟩

theorem comp_left {G : E ⥤ C} [G.Full] [G.Faithful] [G.Additive] {X Y : E}
    (h : IsBijectiveUpTo F c (G.obj X) (G.obj Y)) : IsBijectiveUpTo (G ⋙ F) c X Y where
  injective {f} hf :=
    G.map_injective (G.map_nsmul.trans ((h.injective hf).trans (G.map_zero _ _).symm))
  surjective g := by
    obtain ⟨f, hf⟩ := h.surjective g
    exact ⟨G.preimage f, (congrArg F.map (G.map_preimage f)).trans hf⟩

end IsBijectiveUpTo

end

variable {A : Type u} [Category.{v} A] [Abelian A] [HasExt.{w} A] {C : Type u'} [Category.{v'} C]
  [Abelian C] [HasExt.{w'} C] {i : A ⥤ C} [i.Additive] [PreservesFiniteLimits i]
  [PreservesFiniteColimits i] {c : ℕ} {M N : A} [HasDerivedCategory A] [HasDerivedCategory C]

theorem isBijectiveUpTo_mapDerivedCategory (h : IsExtBijective i c (𝟙 (i.obj M)) N) (n : ℤ) :
    IsBijectiveUpTo i.mapDerivedCategory c ((singleFunctor A 0).obj M)
      (((singleFunctor A 0).obj N)⟦n⟧) := by
  let Φ := i.mapDerivedCategory
  let s := i.mapDerivedCategorySingleFunctor 0
  have key {X Y Z W U : DerivedCategory C} (a : X ≅ Y) {f g : Y ⟶ Z} (b : Z ≅ W) (d : W ≅ U)
      (h : a.hom ≫ (f ≫ b.hom) ≫ d.hom = c • (a.hom ≫ (g ≫ b.hom) ≫ d.hom)) : f = c • g := by
    rw [← Preadditive.comp_nsmul, ← Preadditive.nsmul_comp, ← Preadditive.nsmul_comp,
      cancel_epi, cancel_mono, cancel_mono] at h
    exact h
  obtain hn | hn := lt_or_ge n 0
  · exact ⟨fun {f} _ ↦ by rw [eq_zero_of_neg hn f, smul_zero], fun g ↦ ⟨0,
      key (s.symm.app M) ((Φ.commShiftIso n).app _) ((shiftFunctor _ n).mapIso (s.app N))
        ((eq_zero_of_neg hn _).trans (eq_zero_of_neg hn _).symm)⟩⟩
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hn
    constructor
    · intro f hf
      obtain ⟨x, rfl⟩ := Ext.homAddEquiv.surjective f
      have hx : x.mapExactFunctor i = 0 := Ext.homAddEquiv.injective (by
        refine (x.mapExactFunctor_hom i).trans ?_
        rw [ShiftedHom.map]
        refine Eq.trans ?_ (map_zero _).symm
        exact (congr(_ ≫ ($hf ≫ _) ≫ _)).trans (by simp))
      exact (map_nsmul _ _ _).symm.trans
        ((congrArg Ext.homAddEquiv (h.injective ((extMap_id x).trans hx))).trans (map_zero _))
    · intro g
      obtain ⟨y, hy⟩ := Ext.homAddEquiv.surjective
        (s.inv.app M ≫ (g ≫ (Φ.commShiftIso (n : ℤ)).hom.app _) ≫
          (shiftFunctor _ (n : ℤ)).map (s.hom.app N))
      obtain ⟨x, hx⟩ := h.surjective y
      refine ⟨Ext.homAddEquiv x, ?_⟩
      rw [extMap_id] at hx
      have := (x.mapExactFunctor_hom i).symm.trans (congrArg Ext.homAddEquiv hx)
      rw [map_nsmul, hy] at this
      exact key (s.symm.app M) ((Φ.commShiftIso (n : ℤ)).app _)
        ((shiftFunctor _ (n : ℤ)).mapIso (s.app N)) this

theorem isBijectiveUpTo_mapDerivedPlus (h : IsExtBijective i c (𝟙 (i.obj M)) N) (n : ℤ) :
    IsBijectiveUpTo i.mapDerivedPlus c ((Plus.singleFunctor A 0).obj M)
      (((Plus.singleFunctor A 0).obj N)⟦n⟧) := by
  have h₁ : IsBijectiveUpTo i.mapDerivedCategory c
      (Plus.ι.obj ((Plus.singleFunctor A 0).obj M))
        (Plus.ι.obj (((Plus.singleFunctor A 0).obj N)⟦n⟧)) :=
    (isBijectiveUpTo_mapDerivedCategory h n).of_iso (.refl _)
      ((Plus.ι.commShiftIso n).symm.app ((Plus.singleFunctor A 0).obj N))
  exact (h₁.comp_left.of_natIso
    (StatementNotions.WebsterWilliamson.mapDerivedPlusι i).symm).of_comp_right

end FurtherNotions.WebsterWilliamson.Uniform
