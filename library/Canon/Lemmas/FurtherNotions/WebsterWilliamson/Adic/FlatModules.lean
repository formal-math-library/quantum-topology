import Canon.Lemmas.Supplements.WebsterWilliamson.AdicSystem
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Levelwise.OrthogonalObjects
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Uniform.DelayedSystem
import Canon.StatementNotions.WebsterWilliamson.Adic.ConstructibleComplex.ModuleSystem

/-!
# Systems of flat modules

A system of modules over the rings `O / ℓ ^ m` is the quotient of a system of flat modules. An adic
system of flat modules, such as an `ℓ`-adic sheaf without torsion, has no extensions by the systems
that are zero in the sense of Artin and Rees.

## Main definitions

* `FurtherNotions.WebsterWilliamson.delayModule S F E`: the delayed systems.
* `FurtherNotions.WebsterWilliamson.flatModule S F E`: the systems of flat modules.
* `FurtherNotions.WebsterWilliamson.nullComplex S F E`: the complexes whose cohomology is zero in the
  sense of Artin and Rees.

## Main result

* `FurtherNotions.WebsterWilliamson.ext_eq_zero_of_null`: extensions of adic systems of flat modules.
-/

open CategoryTheory Abelian Limits Opposite DerivedCategory WebsterWilliamson QuotientStack
open Supplements.WebsterWilliamson (IsAdicSystem)

universe w

noncomputable section

namespace FurtherNotions.WebsterWilliamson

section Roots

variable {C : Type*} [Category* C] [Abelian C] {c i j m : ℕ}

/-- The elements of an object that `c ^ i` kills are multiples of `c ^ j`. -/
def HasRoots (c i j : ℕ) (V : C) : Prop :=
  ∀ ⦃X : C⦄ (x : X ⟶ V), c ^ i • x = 0 →
    ∃ (Y : C) (q : Y ⟶ X) (_ : Epi q) (y : Y ⟶ V), q ≫ x = c ^ j • y

/-- If the elements that `c` kills are multiples of `c ^ m`, then those that `c ^ i` kills are
multiples of `c ^ j` for `i + j = m + 1`. -/
theorem hasRoots_of_add_eq {V : C} (h : HasRoots c 1 m V) (hm : i + j = m + 1) :
    HasRoots c i j V := by
  induction i generalizing j with
  | zero => exact fun X x hx ↦ ⟨X, 𝟙 X, inferInstance, 0, by simpa using hx⟩
  | succ i ih =>
    intro X x hx
    obtain ⟨Y, q, hq, y, hy⟩ := h (c ^ i • x) (by rwa [smul_smul, ← pow_add, add_comm])
    obtain ⟨Z, r, hr, z, hz⟩ := ih (j := j + 1) (by lia) (q ≫ x - c ^ j • y) (by
      rw [smul_sub, ← Preadditive.comp_nsmul, hy, smul_smul, ← pow_add,
        show i + j = m by lia, sub_self])
    refine ⟨Z, r ≫ q, inferInstance, r ≫ y + c • z, ?_⟩
    rw [Preadditive.comp_sub, Preadditive.comp_nsmul, sub_eq_iff_eq_add] at hz
    rw [Category.assoc, hz, smul_add, smul_smul, pow_succ, add_comm]

/-- The kernel of a surjective map. -/
theorem hasRoots_kernel {S : ShortComplex C} (hS : S.ShortExact) (h₂ : HasRoots c 1 m S.X₂)
    (h₃ : HasRoots c m 1 S.X₃) (h : c ^ (m + 1) • 𝟙 S.X₂ = 0) : HasRoots c 1 m S.X₁ := by
  have := hS.mono_f
  have := hS.epi_g
  intro X x hx
  obtain ⟨Y, q, hq, y, hy⟩ := h₂ (x ≫ S.f) (by rw [← Preadditive.nsmul_comp, hx, zero_comp])
  obtain ⟨Z, r, hr, z, hz⟩ := h₃ (y ≫ S.g) (by
    rw [← Preadditive.nsmul_comp, ← hy, Category.assoc, Category.assoc, S.zero, comp_zero,
      comp_zero])
  obtain ⟨Z', r', hr', w, hw⟩ := surjective_up_to_refinements_of_epi S.g z
  have h₀ : (r' ≫ r ≫ y - c • w) ≫ S.g = 0 := by
    rw [Preadditive.sub_comp, Preadditive.nsmul_comp, ← hw, ← Preadditive.comp_nsmul,
      Category.assoc, Category.assoc, hz, pow_one, sub_self]
  refine ⟨Z', r' ≫ r ≫ q, inferInstance, hS.exact.lift _ h₀, (cancel_mono S.f).1 ?_⟩
  have h' : c ^ (m + 1) • w = 0 := by
    rw [← Category.comp_id w, ← Preadditive.comp_nsmul, h, comp_zero]
  rw [Preadditive.nsmul_comp, hS.exact.lift_f, smul_sub, smul_smul, ← pow_succ, h', sub_zero,
    Category.assoc, Category.assoc, Category.assoc, hy]
  simp

/-- The quotient by `c ^ (m + 1)` of an object on which `c` is injective. -/
theorem hasRoots_cokernel {V W : C} [Mono (c • 𝟙 V)] {q : V ⟶ W} [Epi q]
    {w : (c ^ (m + 1) • 𝟙 V) ≫ q = 0} (h : (ShortComplex.mk _ _ w).Exact) : HasRoots c 1 m W := by
  intro X x hx
  obtain ⟨Y, r, hr, y, hy⟩ := surjective_up_to_refinements_of_epi q x
  obtain ⟨Z, s, hs, z, hz⟩ := h.exact_up_to_refinements (c • y) (by
    change (c • y) ≫ q = 0
    rw [Preadditive.nsmul_comp, ← hy, ← Preadditive.comp_nsmul, ← pow_one c, hx, comp_zero])
  have hz' : s ≫ y = c ^ m • z := (cancel_mono (c • 𝟙 V)).1 (by
    rw [Preadditive.comp_nsmul, Category.comp_id, Preadditive.comp_nsmul, Category.comp_id,
      smul_smul, ← pow_succ', ← Preadditive.comp_nsmul]
    exact hz.trans (by simp))
  exact ⟨Z, s ≫ r, inferInstance, z ≫ q, by
    rw [Category.assoc, hy, ← Category.assoc, hz', Preadditive.nsmul_comp]⟩

/-- A multiple by `c ^ m` of the second object of a short exact sequence that lies in the first one
vanishes, if `c ^ m` kills the first object and `c ^ (m + 1)` the second one. -/
theorem eq_zero_of_comp_eq_smul {S : ShortComplex C} (hS : S.ShortExact) (h₃ : HasRoots c m 1 S.X₃)
    (h₁ : c ^ m • 𝟙 S.X₁ = 0) (h₂ : c ^ (m + 1) • 𝟙 S.X₂ = 0) {X : C} {x : X ⟶ S.X₁} {y : X ⟶ S.X₂}
    (h : x ≫ S.f = c ^ m • y) : x = 0 := by
  have := hS.mono_f
  have := hS.epi_g
  obtain ⟨Z, r, hr, z, hz⟩ := h₃ (y ≫ S.g) (by
    rw [← Preadditive.nsmul_comp, ← h, Category.assoc, S.zero, comp_zero])
  obtain ⟨Z', r', hr', w, hw⟩ := surjective_up_to_refinements_of_epi S.g z
  have h₀ : (r' ≫ r ≫ y - c • w) ≫ S.g = 0 := by
    rw [Preadditive.sub_comp, Preadditive.nsmul_comp, ← hw, ← Preadditive.comp_nsmul,
      Category.assoc, Category.assoc, hz, pow_one, sub_self]
  have h' : c ^ m • (r' ≫ r ≫ y - c • w) = 0 := by
    rw [← hS.exact.lift_f _ h₀, ← Preadditive.nsmul_comp, ← Category.comp_id (hS.exact.lift _ h₀),
      ← Preadditive.comp_nsmul, h₁, comp_zero, zero_comp]
  have h'' : c ^ (m + 1) • w = 0 := by
    rw [← Category.comp_id w, ← Preadditive.comp_nsmul, h₂, comp_zero]
  rw [← cancel_epi r, ← cancel_epi r', ← cancel_mono S.f, Category.assoc, Category.assoc, h]
  rw [smul_sub, smul_smul, ← pow_succ, h'', sub_zero] at h'
  rw [Preadditive.comp_nsmul, Preadditive.comp_nsmul, h']
  simp

end Roots

section

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {R : Type} [CommRing R] {V W : WeilSystem S F R}

/-- A map from a delayed system, as a map to the later members. -/
def toLater (f : (delaySystem S F R).obj V ⟶ W) : V ⟶ (laterMembers S F R 1).obj W :=
  ObjectProperty.homMk
    { f := .ofOpSequence (fun m ↦ f.hom.f.app (op (m + 1))) fun m ↦
        (congrArg (· ≫ f.hom.f.app (op (m + 1))) (delay.map_succ m).symm).trans
          (f.hom.f.naturality (homOfLE (m + 1).le_succ).op)
      h := NatTrans.ext (funext fun m ↦ congr(($(f.hom.h)).app (op (m.unop + 1)))) }

/-- A map from the later members, as a map to a delayed system. -/
def toDelay (f : (laterMembers S F R 1).obj V ⟶ W) : V ⟶ (delaySystem S F R).obj W :=
  ObjectProperty.homMk
    { f := delay.lift (fun m ↦ f.hom.f.app (op m)) fun m ↦ f.hom.f.naturality (homOfLE m.le_succ).op
      h := delay.hom_ext fun m ↦ congr(($(f.hom.h)).app (op m)) }

theorem comp_toDelay {J : WeilSystem S F R} (f : (delaySystem S F R).obj J ⟶ V)
    (g : (laterMembers S F R 1).obj V ⟶ W) :
    f ≫ toDelay g = (delaySystem S F R).map (toLater f ≫ g) :=
  ObjectProperty.hom_ext _ (Endofunctor.Algebra.Hom.ext (delay.hom_ext fun _ ↦ rfl))

/-- The transition maps of an adic system are surjective. -/
theorem epi_toDelaySystem {ℓ : ℕ} (hV : IsAdicSystem ℓ V.obj.a) :
    Epi ((toDelaySystem S F R).app V) := by
  have hτ (m : ℕᵒᵖ) : Epi (((forgetSystem S F R).map ((toDelaySystem S F R).app V)).app m) := by
    obtain ⟨_ | m⟩ := m
    exacts [⟨fun _ _ _ ↦ (isZero_zero _).eq_of_src _ _⟩,
      epi_of_isColimit_cofork (hV m).choose_spec.some]
  exact (forgetSystem S F R).epi_of_epi_map (NatTrans.epi_of_epi_app _)

/-- A map from an adic system to a delayed system of modules factors through the transition maps. -/
theorem exists_toDelaySystem_comp_eq {ℓ : ℕ} (hV : IsAdicSystem ℓ V.obj.a)
    (hW : ∀ m : ℕ, ℓ ^ m • 𝟙 (W.obj.a.obj (op m)) = 0) (f : V ⟶ (delaySystem S F R).obj W) :
    ∃ g, (toDelaySystem S F R).app V ≫ g = f := by
  let τ := (toDelaySystem S F R).app V
  have : Epi τ := epi_toDelaySystem hV
  have h : kernel.ι τ ≫ f = 0 := by
    refine (forgetSystem S F R).map_injective (NatTrans.ext (funext fun m ↦ ?_))
    obtain ⟨_ | m⟩ := m
    · exact (isZero_zero _).eq_of_tgt _ _
    · obtain ⟨w, ⟨hw⟩⟩ := hV m
      refine (ShortComplex.exact_of_g_is_cokernel (.mk _ _ w) hw).comp_eq_zero
        congr(((forgetSystem S F R).map $(kernel.condition τ)).app (op (m + 1))) ?_
      let φ : V.obj.a.obj (op (m + 1)) ⟶ W.obj.a.obj (op m) := f.hom.f.app (op (m + 1))
      have hφ : ℓ ^ m • φ = 0 := by
        rw [← Category.comp_id φ, ← Preadditive.comp_nsmul, hW, comp_zero]
      exact (Preadditive.nsmul_comp ..).trans
        ((congrArg (ℓ ^ m • ·) (Category.id_comp φ)).trans hφ)
  exact ⟨(ShortComplex.exact_kernel τ).desc _ h, (ShortComplex.exact_kernel τ).g_desc _ h⟩

/-- All maps of delayed systems are delayed maps. -/
theorem exists_delaySystem_map_eq (f : (delaySystem S F R).obj V ⟶ (delaySystem S F R).obj W) :
    ∃ g, (delaySystem S F R).map g = f :=
  ⟨ObjectProperty.homMk
    { f := .ofOpSequence (fun m ↦ f.hom.f.app (op (m + 1))) fun m ↦
        (congrArg (· ≫ f.hom.f.app (op (m + 1))) (delay.map_succ m).symm).trans
          ((f.hom.f.naturality (homOfLE (m + 1).le_succ).op).trans
            (congrArg (f.hom.f.app (op (m + 2)) ≫ ·) (delay.map_succ m)))
      h := NatTrans.ext (funext fun m ↦ congr(($(f.hom.h)).app (op (m.unop + 1)))) },
    ObjectProperty.hom_ext _ (Endofunctor.Algebra.Hom.ext (delay.hom_ext fun _ ↦ rfl))⟩

end

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])}

section

variable (S F E)

theorem isModule_delaySystem (V : Adic.ModuleSystem S F E) :
    Adic.IsModule ℓ ((delaySystem S F _).obj V.obj)
  | 0 => (isZero_zero (Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} _))).eq_of_tgt _ _
  | m + 1 => by
    change ℓ ^ (m + 1) • 𝟙 (V.obj.obj.a.obj (op m)) = 0
    rw [pow_succ', mul_smul, V.property m, smul_zero]

/-- The delayed systems of modules. -/
abbrev delayModule : Adic.ModuleSystem S F E ⥤ Adic.ModuleSystem S F E :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ delaySystem S F _) (isModule_delaySystem S F E)

instance : PreservesFiniteLimits (delayModule S F E) := preservesFiniteLimits_lift _ _ _

instance : PreservesFiniteColimits (delayModule S F E) := preservesFiniteColimits_lift _ _ _

instance : (delayModule S F E).Additive := inferInstance

/-- The transition maps, as a map to the delayed system. -/
def toDelayModule : 𝟭 (Adic.ModuleSystem S F E) ⟶ delayModule S F E where
  app V := ObjectProperty.homMk ((toDelaySystem S F _).app V.obj)
  naturality _ _ f := ObjectProperty.hom_ext _ ((toDelaySystem S F _).naturality f.hom)

end

variable (S F E) in
/-- The systems of flat modules: a multiple of `ℓ` in the member after the `m`-th one vanishes only
for the multiples of `ℓ ^ m`. -/
def flatModule : ObjectProperty (Adic.ModuleSystem S F E) := fun V ↦
  ∀ m : ℕ, HasRoots ℓ 1 m (V.obj.obj.a.obj (op (m + 1)))

variable (S F E) in
/-- The members of a system of modules. -/
abbrev moduleMember (m : ℕᵒᵖ) :
    Adic.ModuleSystem S F E ⥤ Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} (IntegerRing E)) :=
  ObjectProperty.ι _ ⋙ forgetSystem S F _ ⋙ (evaluation _ _).obj m

theorem scaledSystemMap_app_eq_zero (V : Adic.ModuleSystem S F E) :
    (scaledSystemMap S F _ ℓ).app V.obj = 0 := scaledSystemMap_app_eq_zero_iff.2 V.property

theorem exists_epi_flatModule (V : Adic.ModuleSystem S F E) :
    ∃ (Q : Adic.ModuleSystem S F E) (p : Q ⟶ V), Epi p ∧ flatModule S F E Q := by
  obtain ⟨P, p, hp, hP⟩ := exists_epi_mono_smul_id (c := ℓ) (fun x hx ↦
    (mul_eq_zero.1 ((nsmul_eq_mul ℓ x).symm.trans hx)).resolve_left
      (Nat.cast_ne_zero.2 (Fact.out : ℓ.Prime).ne_zero)) V.obj
  obtain ⟨Q, q, w, hq, h⟩ := exists_exact (τ := scaledSystemMap S F _ ℓ)
    (i := (Adic.IsModule ℓ).ι) (fun X hX ↦ ⟨⟨X, scaledSystemMap_app_eq_zero_iff.1 hX⟩, ⟨.refl _⟩⟩) P
  have hp' : (scaledSystemMap S F _ ℓ).app P ≫ p = 0 := by
    have := (scaledSystemMap S F _ ℓ).naturality p
    rw [scaledSystemMap_app_eq_zero V, comp_zero] at this
    exact this.symm
  have hg : q ≫ (Adic.IsModule ℓ).ι.map (ObjectProperty.homMk (h.desc p hp')) = p :=
    h.g_desc p hp'
  refine ⟨Q, ObjectProperty.homMk (h.desc p hp'),
    (Adic.IsModule ℓ).ι.epi_of_epi_map (epi_of_epi_fac hg), fun m ↦ ?_⟩
  let M := forgetSystem S F (IntegerRing E) ⋙ (evaluation _ _).obj (op (m + 1))
  have : Mono (ℓ • 𝟙 (M.obj P)) := by
    rw [← M.map_id, ← Functor.map_nsmul]
    infer_instance
  change HasRoots ℓ 1 m (M.obj ((Adic.IsModule ℓ).ι.obj Q))
  exact hasRoots_cokernel (q := M.map q) (w := ((ShortComplex.mk _ _ w).map M).zero) (h.map M)

theorem flatModule_kernel {T : ShortComplex (Adic.ModuleSystem S F E)} (hT : T.ShortExact)
    (h₂ : flatModule S F E T.X₂) (h₃ : flatModule S F E T.X₃) : flatModule S F E T.X₁ := fun m ↦
  hasRoots_kernel (hT.map_of_exact (moduleMember S F E (op (m + 1)))) (h₂ m)
    (hasRoots_of_add_eq (h₃ m) rfl) (T.X₂.property (m + 1))

/-- An extension of a system of flat modules by a delayed injective system splits. -/
theorem exists_retraction {T : ShortComplex (Adic.ModuleSystem S F E)} (hT : T.ShortExact)
    (h : flatModule S F E T.X₃) {J : Adic.ModuleSystem S F E} [Injective J]
    (e : T.X₁ ≅ (delayModule S F E).obj J) : ∃ r : T.X₂ ⟶ T.X₁, T.f ≫ r = 𝟙 _ := by
  let u : (delaySystem S F _).obj J.obj ⟶ T.X₂.obj := (e.inv ≫ T.f).hom
  obtain ⟨Q, q, w, hq, hQ⟩ := exists_exact (τ := scaledSystemMap S F _ ℓ)
    (i := (Adic.IsModule ℓ).ι) (fun X hX ↦ ⟨⟨X, scaledSystemMap_app_eq_zero_iff.1 hX⟩, ⟨.refl _⟩⟩)
      ((laterMembers S F _ 1).obj T.X₂.obj)
  let v : J ⟶ Q := ObjectProperty.homMk (toLater u ≫ q)
  have : Mono v := Preadditive.mono_of_cancel_zero v fun {Z} z hz ↦ ObjectProperty.hom_ext _
      ((forgetSystem S F _).map_injective (NatTrans.ext (funext fun ⟨m⟩ ↦ by
    let M := forgetSystem S F (IntegerRing E) ⋙ (evaluation _ _).obj (op m)
    let N := moduleMember S F E (op (m + 1))
    let e' : N.obj T.X₁ ≅ M.obj J.obj := N.mapIso e
    obtain ⟨Y, p, hp, (y : Y ⟶ N.obj T.X₂), hy⟩ :=
      (hQ.map M).exact_up_to_refinements (M.map (z.hom ≫ toLater u)) ((M.map_comp _ _).symm.trans
        ((congrArg M.map ((Category.assoc _ _ _).trans congr(($hz).hom))).trans (M.map_zero _ _)))
    have h₀ : ℓ ^ m • 𝟙 (M.obj J.obj) = 0 := J.property m
    have h₁ : ℓ ^ m • 𝟙 (N.obj T.X₁) = 0 := by
      rw [← e'.hom_inv_id, ← Preadditive.comp_nsmul, ← Category.id_comp e'.inv,
        ← Preadditive.nsmul_comp, h₀, zero_comp, comp_zero]
    let z' : M.obj Z.obj ⟶ M.obj J.obj := M.map z.hom
    have hz' : M.map (z.hom ≫ toLater u) = (z' ≫ e'.inv) ≫ N.map T.f :=
      (M.map_comp _ _).trans (Category.assoc _ _ _).symm
    have h₂ : p ≫ z' ≫ e'.inv = 0 :=
      eq_zero_of_comp_eq_smul (hT.map_of_exact N) (hasRoots_of_add_eq (h m) rfl) h₁
        (T.X₂.property (m + 1)) (y := y) ((Category.assoc _ _ _).trans
          ((congrArg (p ≫ ·) hz'.symm).trans (hy.trans ((Preadditive.comp_nsmul ..).trans
            (congrArg (ℓ ^ m • ·) (Category.comp_id y))))))
    have h₃ : z' = 0 := (cancel_epi p).1 ((cancel_mono e'.inv).1 (by
      rw [Category.assoc, h₂, comp_zero, zero_comp]))
    exact h₃.trans (M.map_zero _ _).symm)))
  have hv : toLater u ≫ q ≫ (Injective.factorThru (𝟙 J) v).hom = 𝟙 J.obj :=
    (Category.assoc _ _ _).symm.trans congr(($(Injective.comp_factorThru (𝟙 J) v)).hom)
  let r : T.X₂ ⟶ (delayModule S F E).obj J :=
    ObjectProperty.homMk (toDelay (q ≫ (Injective.factorThru (𝟙 J) v).hom))
  have hr : e.inv ≫ T.f ≫ r = 𝟙 _ := ObjectProperty.hom_ext _
    ((Category.assoc _ _ _).symm.trans ((comp_toDelay u _).trans
      (congr((delaySystem S F _).map $hv).trans ((delaySystem S F _).map_id _))))
  exact ⟨r ≫ e.inv, by rw [← cancel_epi e.inv, reassoc_of% hr, Category.comp_id]⟩

/-- An adic system without torsion consists of flat modules. -/
theorem flatModule_of_isTorsionFree {V : Adic.ModuleSystem S F E}
    (hV : IsAdicSystem ℓ V.obj.obj.a) (h : Adic.IsTorsionFree V) :
    flatModule S F E V := fun m X x hx ↦ by
  obtain ⟨w, ⟨hw⟩⟩ := hV m
  have hx' : x ≫ V.obj.obj.a.map (homOfLE m.le_succ).op = 0 := ObjectProperty.hom_ext _
    (NatTrans.ext (funext fun p ↦ ModuleCat.hom_ext (LinearMap.ext fun s ↦
      h m p (x.hom.app p s) (by rw [pow_one] at hx; exact congr(($hx).hom.app p s)))))
  obtain ⟨Y, q, hq, y, hy⟩ :=
    (ShortComplex.exact_of_g_is_cokernel (.mk _ _ w) hw).exact_up_to_refinements x hx'
  exact ⟨Y, q, hq, y, hy.trans ((Preadditive.comp_nsmul ..).trans
    (congrArg (ℓ ^ m • ·) (Category.comp_id y)))⟩

/-- The maps from an adic system to a system of modules are those to the delayed system. -/
theorem bijective_comp_toDelayModule {V : Adic.ModuleSystem S F E}
    (hV : IsAdicSystem ℓ V.obj.obj.a) (N : Adic.ModuleSystem S F E) :
    Function.Bijective fun f : V ⟶ N ↦ f ≫ (toDelayModule S F E).app N := by
  have := epi_toDelaySystem hV
  have h (f : V ⟶ N) : (f ≫ (toDelayModule S F E).app N).hom =
      (toDelaySystem S F _).app V.obj ≫ (delaySystem S F _).map f.hom :=
    (toDelaySystem S F _).naturality f.hom
  refine ⟨fun f g hfg ↦ ?_, fun f ↦ ?_⟩
  · have h₁ := (cancel_epi _).1 ((h f).symm.trans ((congrArg (·.hom) hfg).trans (h g)))
    exact ObjectProperty.hom_ext _ ((forgetSystem S F _).map_injective (NatTrans.ext
      (funext fun m ↦ congr(($h₁).hom.f.app (op (m.unop + 1))))))
  · obtain ⟨g, hg⟩ := exists_toDelaySystem_comp_eq hV N.property f.hom
    obtain ⟨g, rfl⟩ := exists_delaySystem_map_eq g
    exact ⟨ObjectProperty.homMk g, ObjectProperty.hom_ext _ ((h _).trans hg)⟩

/-- An adic system of flat modules has no extensions by systems that are zero in the sense of Artin
and Rees. -/
theorem ext_eq_zero_of_null [HasExt.{w} (Adic.ModuleSystem S F E)] {V : Adic.ModuleSystem S F E}
    (hV : IsAdicSystem ℓ V.obj.obj.a) (h : flatModule S F E V) {r : ℕ}
    {N : Adic.ModuleSystem S F E}
    (hN : ∀ m : ℕ, N.obj.obj.a.map (homOfLE (m.le_add_right r)).op = 0) {n : ℕ} (x : Ext V N n) :
    x = 0 := by
  have hJ (J : Adic.ModuleSystem S F E) [Injective J] (n : ℕ)
      (x : Ext V ((delayModule S F E).obj J) (n + 1)) : x = 0 :=
    extAcyclic_of_splits exists_epi_flatModule flatModule_kernel
      (fun hT h e ↦ exists_retraction hT h e) h n x
  induction r generalizing N with
  | zero =>
    have : 𝟙 N = 0 := ObjectProperty.hom_ext _ ((forgetSystem S F _).map_injective
      (NatTrans.ext (funext fun m ↦ (N.obj.obj.a.map_id m).symm.trans (hN m.unop))))
    rw [← x.comp_mk₀_id, this, Ext.mk₀_zero, Ext.comp_zero]
  | succ r ih =>
    let t := (toDelayModule S F E).app N
    have hI (m : ℕ) :
        (Limits.image t).obj.obj.a.map (homOfLE (m.le_add_right r)).op = 0 := by
      let M (i : ℕ) := moduleMember S F E (op i)
      let e := Limits.factorThruImage t
      let ι := Limits.image.ι t
      let f : (M (m + r)).obj N ⟶ (M m).obj N := N.obj.obj.a.map (homOfLE (m.le_add_right r)).op
      let g : (M (m + r)).obj (Limits.image t) ⟶ (M m).obj (Limits.image t) :=
        (Limits.image t).obj.obj.a.map (homOfLE (m.le_add_right r)).op
      have h₁ : (M (m + r)).map e ≫ g = f ≫ (M m).map e :=
        (e.hom.hom.f.naturality (homOfLE (m.le_add_right r)).op).symm
      have h₂ : (M m).map e ≫ (M m).map ι = (M m).map t :=
        ((M m).map_comp _ _).symm.trans (congrArg (M m).map (Limits.image.fac t))
      have h₃ : f ≫ (M m).map t = 0 := by
        obtain _ | m := m
        · exact (isZero_zero _).eq_of_tgt _ _
        · have key {i j : ℕ} (h : i ≤ j) (e : i + (r + 1) = j) :
              N.obj.obj.a.map (homOfLE h).op = 0 := by
            subst e
            exact hN i
          exact (N.obj.obj.a.map_comp _ _).symm.trans (key (by lia) (by lia))
      have h₄ : g = 0 := (cancel_epi ((M (m + r)).map e)).1 ((cancel_mono ((M m).map ι)).1 (by
        rw [h₁, Category.assoc, h₂, h₃, comp_zero, zero_comp]))
      exact h₄
    refine eq_zero_of_comp_app (toDelayModule S F E) hJ (bijective_comp_toDelayModule hV) x ?_
    change x.comp (Ext.mk₀ t) _ = 0
    rw [← Limits.image.fac t, ← Ext.mk₀_comp_mk₀, ← Ext.comp_assoc_of_third_deg_zero,
      ih hI (x.comp (Ext.mk₀ (Limits.factorThruImage t)) (add_zero n)), Ext.zero_comp]

variable (S F E) in
/-- The complexes of modules whose cohomology is zero in the sense of Artin and Rees. -/
abbrev nullComplex : ObjectProperty (Plus (Adic.ModuleSystem S F E)) :=
  cohomologyProperty ((nullSystem S F _).inverseImage (ObjectProperty.ι _))

end FurtherNotions.WebsterWilliamson
