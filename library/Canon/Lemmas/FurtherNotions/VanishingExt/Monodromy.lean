/-
The monodromy on cochains of the cover by logarithms.
-/
import Canon.Lemmas.FurtherTheory.LagrangianFloer.LogSheets
import Canon.Lemmas.FurtherNotions.VanishingExt.NearbyCycles

/-!
# The monodromy on cochains of the cover by logarithms

The translations by multiples of `2πi` act on the space of logarithms of a function `f`, and so on
its singular cochains.  The difference of the action of `2πi` and the identity vanishes on the
cochains of the base.  At the points where a continuous `f` does not vanish, the stalks of the
complexes of cochains of the base and of the cover form a short exact sequence: the cochains of the
base are the invariant ones, and the difference is surjective.

## Main definitions

* `FurtherNotions.VanishingExt.deckMap f m`: the translation by `2πi m`.
* `FurtherNotions.VanishingExt.monodromyComplex k f`: the cochains of the base, followed by the
  difference.

## Main results

* `FurtherNotions.VanishingExt.shortExact_stalk_monodromyComplex`: exactness on stalks off the zeros.
-/

noncomputable section

namespace FurtherNotions.VanishingExt

/-! ### Pullback of cochains along a composite -/

section Pullback

open CategoryTheory Limits TopologicalSpace Opposite AlgebraicTopology FurtherTheory.LagrangianFloer
  FarTopology.CochainSheaf

variable (k : Type) [CommRing k] {X Y Z : TopCat.{0}} (g : Y ⟶ X)

/-- The map from the preimage of an open set. -/
abbrev preimageMap (V : Opens X) : C((Opens.map g).obj V, V) :=
  g.hom.restrictPreimage (V : Set X)

variable {k} in
/-- Maps from the sheaves of cochains are equal if they agree on cochains. -/
theorem cochainSheaf_hom_ext {n : ℕ} {F : X.Sheaf (ModuleCat.{0} k)} {a b : cochainSheaf k X n ⟶ F}
    (h : ∀ (V : Opens X) (φ : singularCochain V k n),
      a.hom.app (op V) (toSection k V φ) = b.hom.app (op V) (toSection k V φ)) : a = b := by
  refine ObjectProperty.hom_ext _
    (sheafify_hom_ext (Opens.grothendieckTopology X) _ _ F.property ?_)
  ext V φ
  exact h V.unop φ

/-- Pullback of cochains along a composite. -/
theorem cochainPullback_comp (h : Z ⟶ Y) :
    cochainPullback k g ≫ (directImageFunctor k g).map (cochainPullback k h) =
      cochainPullback k (h ≫ g) := by
  refine HomologicalComplex.hom_ext _ _ fun i => ?_
  match i with
  | Int.negSucc n => exact zero_comp
  | Int.ofNat n =>
    refine cochainSheaf_hom_ext fun V φ => ?_
    refine (congrArg ((cochainSheafMap k h n).hom.app (op ((Opens.map g).obj V)))
      (cochainSheafMap_toSection (m := g) V φ)).trans ?_
    refine (cochainSheafMap_toSection (m := h) _ _).trans
      (Eq.trans ?_ (cochainSheafMap_toSection (m := h ≫ g) V φ).symm)
    exact congrArg (toSection k _) (LinearMap.congr_fun
      (singularCochainMap_comp k k n (preimageMap g V) (preimageMap h _)) φ).symm

end Pullback

/-! ### The monodromy -/

section Monodromy

open CategoryTheory Limits TopologicalSpace Opposite AlgebraicTopology FurtherTheory.LagrangianFloer
  FarTopology.CochainSheaf

variable (k : Type) [CommRing k] {U : TopCat.{0}} (f : U → ℂ)

/-- The translation of logarithms by `2πi m`. -/
def deckMap (m : ℤ) : expCover f ⟶ expCover f :=
  TopCat.ofHom ⟨fun y => ⟨(y.1.1, y.1.2 + m * (2 * Real.pi * Complex.I)),
    (Complex.exp_periodic.int_mul m y.1.2).trans y.2⟩, by
      refine Continuous.subtype_mk ?_ _
      fun_prop⟩

/-- The cochains of the cover by logarithms. -/
abbrev coverCochains : SheafComplex k U :=
  (directImageFunctor k (expProjection f)).obj (cochainComplex k (expCover f))

/-- The action of the translation by `2πi` on cochains. -/
def monodromy : coverCochains k f ⟶ coverCochains k f :=
  ((directImageFunctor k (expProjection f)).map (cochainPullback k (deckMap f 1)) :
    _ ⟶ (directImageFunctor k (expProjection f)).obj ((directImageFunctor k (deckMap f 1)).obj _))

/-- The monodromy fixes the cochains that come from the base. -/
theorem cochainPullback_comp_monodromy :
    cochainPullback k (expProjection f) ≫ monodromy k f = cochainPullback k (expProjection f) :=
  cochainPullback_comp k (expProjection f) (deckMap f 1)

/-- The cochains of the base in those of the cover, followed by the difference of the monodromy and
the identity. -/
def monodromyComplex : ShortComplex (SheafComplex k U) where
  X₁ := cochainComplex k U
  X₂ := coverCochains k f
  X₃ := coverCochains k f
  f := cochainPullback k (expProjection f)
  g := monodromy k f - 𝟙 _
  zero := by rw [Preadditive.comp_sub, cochainPullback_comp_monodromy, Category.comp_id, sub_self]

end Monodromy

/-! ### Invariant cochains off the zeros -/

section Cochains

open CategoryTheory Limits TopologicalSpace Opposite AlgebraicTopology FurtherTheory.LagrangianFloer
  FarTopology.CochainSheaf Simplicial

section Orbits

variable {A S : Type*} [AddCommGroup A]

/-- Every function on the integers is a difference. -/
theorem exists_forall_sub_eq (g : ℤ → A) : ∃ h : ℤ → A, ∀ j, h (j + 1) - h j = g j := by
  let h : ℤ → A := fun j => match j with
    | .ofNat n => ∑ i ∈ Finset.range n, g i
    | .negSucc n => -∑ i ∈ Finset.range (n + 1), g (.negSucc i)
  refine ⟨h, fun j => ?_⟩
  match j with
  | .ofNat n => exact (congrArg (· - _) (Finset.sum_range_succ _ n)).trans (add_sub_cancel_left _ _)
  | .negSucc 0 =>
    show ∑ i ∈ Finset.range 0, g i - -∑ i ∈ Finset.range 1, g (.negSucc i) = _
    simp
  | .negSucc (n + 1) =>
    show -∑ i ∈ Finset.range (n + 1), g (.negSucc i) -
      -∑ i ∈ Finset.range (n + 1 + 1), g (.negSucc i) = _
    rw [Finset.sum_range_succ _ (n + 1)]
    abel

/-- If a permutation raises an integer by one, then every function is a difference. -/
theorem exists_forall_apply_sub_eq (t : Equiv.Perm S) {m : S → ℤ} (hm : ∀ s, m (t s) = m s + 1)
    (φ : S → A) : ∃ ψ : S → A, ∀ s, ψ (t s) - ψ s = φ s := by
  choose h hh using fun s => exists_forall_sub_eq fun j : ℤ => φ ((t ^ j) s)
  refine ⟨fun s => h ((t ^ (-m s)) s) (m s), fun s => ?_⟩
  have h₁ : (t ^ (-m (t s))) (t s) = (t ^ (-m s)) s := by
    rw [hm, ← Equiv.Perm.mul_apply, ← zpow_add_one, neg_add, neg_add_cancel_right]
  show h _ _ - h _ _ = _
  rw [h₁, hm, hh, ← Equiv.Perm.mul_apply, ← zpow_add, add_neg_cancel, zpow_zero]
  rfl

end Orbits

variable {k : Type} [CommRing k] {U : TopCat.{0}} {f : U → ℂ} {n : ℕ} (V : Opens U)

variable (f) in
/-- The part of the cover over an open set. -/
abbrev coverPart : Opens (expCover f) :=
  (Opens.map (expProjection f)).obj V

variable (f) in
/-- The translation of the part over an open set. -/
def deckPart (m : ℤ) : C(coverPart f V, coverPart f V) :=
  preimageMap (deckMap f m) (coverPart f V)

/-- Translations compose by the addition of their numbers. -/
theorem deckPart_comp (m m' : ℤ) : (deckPart f V m).comp (deckPart f V m') =
    deckPart f V (m + m') := by
  ext y : 1
  refine Subtype.ext (Subtype.ext (Prod.ext rfl ?_))
  show y.1.1.2 + m' * (2 * Real.pi * Complex.I) + m * (2 * Real.pi * Complex.I) =
    y.1.1.2 + ((m + m' : ℤ) : ℂ) * (2 * Real.pi * Complex.I)
  push_cast
  ring

/-- The translation by zero is the identity. -/
theorem deckPart_zero : deckPart f V 0 = ContinuousMap.id _ := by
  ext y : 1
  refine Subtype.ext (Subtype.ext (Prod.ext rfl ?_))
  show y.1.1.2 + ((0 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) = y.1.1.2
  simp

/-- The translation of simplices. -/
def deckSimplex (m : ℤ) (σ : (TopCat.toSSet.obj (TopCat.of (coverPart f V))) _⦋n⦌) :
    (TopCat.toSSet.obj (TopCat.of (coverPart f V))) _⦋n⦌ :=
  singularSimplexMap n (deckPart f V m) σ

/-- The translations of simplices compose by the addition of their numbers. -/
theorem deckSimplex_deckSimplex (m m' : ℤ)
    (σ : (TopCat.toSSet.obj (TopCat.of (coverPart f V))) _⦋n⦌) :
    deckSimplex V m (deckSimplex V m' σ) = deckSimplex V (m + m') σ :=
  ((TopCat.of (coverPart f V)).toSSetObjEquiv (op ⦋n⦌)).injective
    (congrArg (·.comp (SingularSimplex.toMap σ)) (deckPart_comp (f := f) V m m'))

/-- The translation of simplices by zero is the identity. -/
theorem deckSimplex_zero (σ : (TopCat.toSSet.obj (TopCat.of (coverPart f V))) _⦋n⦌) :
    deckSimplex V 0 σ = σ :=
  ((TopCat.of (coverPart f V)).toSSetObjEquiv (op ⦋n⦌)).injective
    (congrArg (·.comp (SingularSimplex.toMap σ)) (deckPart_zero (f := f) V))

/-- The translations by opposite numbers cancel. -/
theorem deckSimplex_cancel {m m' : ℤ} (h : m + m' = 0)
    (σ : (TopCat.toSSet.obj (TopCat.of (coverPart f V))) _⦋n⦌) :
    deckSimplex V m (deckSimplex V m' σ) = σ := by
  rw [deckSimplex_deckSimplex, h, deckSimplex_zero]

/-- The logarithm at the first vertex of a simplex. -/
def firstLog (σ : (TopCat.toSSet.obj (TopCat.of (coverPart f V))) _⦋n⦌) : ℂ :=
  (SingularSimplex.toMap σ (stdSimplex.vertex 0)).1.1.2

/-- The translation by `2πi` adds `2π` to the imaginary part of the logarithm at the first vertex.
-/
theorem firstLog_deckSimplex (σ : (TopCat.toSSet.obj (TopCat.of (coverPart f V))) _⦋n⦌) :
    (firstLog V (deckSimplex V 1 σ)).im = (firstLog V σ).im + 2 * Real.pi := by
  have h : firstLog V (deckSimplex V 1 σ) =
      firstLog V σ + ((1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) :=
    congrArg (fun g : C(_, coverPart f V) => (g (stdSimplex.vertex 0)).1.1.2)
      (toMap_singularSimplexMap n (deckPart f V 1) σ)
  rw [h]
  simp

/-- **The difference of the monodromy and the identity is surjective on cochains.** -/
theorem exists_singularCochainMap_sub_eq (φ : singularCochain (coverPart f V) k n) :
    ∃ ψ, singularCochainMap k k n (deckPart f V 1) ψ - ψ = φ := by
  let t : Equiv.Perm ((TopCat.toSSet.obj (TopCat.of (coverPart f V))) _⦋n⦌) :=
    { toFun := deckSimplex V 1
      invFun := deckSimplex V (-1)
      left_inv := deckSimplex_cancel V (by simp)
      right_inv := deckSimplex_cancel V (by simp) }
  -- the number of the sheet of the first vertex, for a discontinuous numbering
  obtain ⟨ψ, hψ⟩ := exists_forall_apply_sub_eq t
    (m := fun σ => ⌊(firstLog V σ).im / (2 * Real.pi)⌋) (fun σ => by
      show ⌊(firstLog V (deckSimplex V 1 σ)).im / (2 * Real.pi)⌋ = _
      rw [firstLog_deckSimplex, add_div, div_self Real.two_pi_pos.ne', Int.floor_add_one]) φ
  exact ⟨ψ, funext hψ⟩

/-- Cochains with the same section have the same section after a translation. -/
theorem toSection_deckPart_congr (m : ℤ) {φ φ' : singularCochain (coverPart f V) k n}
    (h : toSection k (coverPart f V) φ = toSection k (coverPart f V) φ') :
    toSection k (coverPart f V) (singularCochainMap k k n (deckPart f V m) φ) =
      toSection k (coverPart f V) (singularCochainMap k k n (deckPart f V m) φ') :=
  (cochainSheafMap_toSection (m := deckMap f m) (coverPart f V) φ).symm.trans
    ((congrArg _ h).trans (cochainSheafMap_toSection (m := deckMap f m) (coverPart f V) φ'))

/-- The translation of cochains by a sum is the composition of the translations. -/
theorem singularCochainMap_deckPart_add (m m' : ℤ) (φ : singularCochain (coverPart f V) k n) :
    singularCochainMap k k n (deckPart f V (m + m')) φ =
      singularCochainMap k k n (deckPart f V m') (singularCochainMap k k n (deckPart f V m) φ) := by
  rw [← deckPart_comp, singularCochainMap_comp]
  rfl

/-- A section which is invariant under the translation by `2πi` is invariant under all. -/
theorem toSection_deckPart_eq {φ : singularCochain (coverPart f V) k n}
    (h : toSection k (coverPart f V) (singularCochainMap k k n (deckPart f V 1) φ) =
      toSection k (coverPart f V) φ) (m : ℤ) :
    toSection k (coverPart f V) (singularCochainMap k k n (deckPart f V m) φ) =
      toSection k (coverPart f V) φ := by
  induction m using Int.induction_on with
  | zero => rw [deckPart_zero, singularCochainMap_id, LinearMap.id_apply]
  | succ i ih =>
    rw [add_comm, singularCochainMap_deckPart_add]
    exact (toSection_deckPart_congr V i h).trans ih
  | pred i ih =>
    refine (toSection_deckPart_congr V _ h).symm.trans ?_
    rw [← singularCochainMap_deckPart_add, add_sub_cancel]
    exact ih

section Section

/-- Near a point where a continuous function does not vanish, it has a continuous logarithm. -/
theorem exists_logSection (hf : Continuous f) {u : U} (hu : f u ≠ 0) : ∃ V : Opens U, u ∈ V ∧
    ∀ W ≤ V, ∃ s : C(W, coverPart f W), ∀ w, expProjection f (s w).1 = w.1 := by
  obtain ⟨a, ha, h⟩ := isLocalHomeomorph_expProjection hf
    (⟨(u, Complex.log (f u)), Complex.exp_log hu⟩ : expCover f)
  refine ⟨⟨a.target, a.open_target⟩, ?_, fun W hW => ?_⟩
  · have := a.map_source ha
    rwa [← h] at this
  have hs (w : W) : expProjection f (a.symm w) = w.1 := by
    rw [h]
    exact a.right_inv (hW w.2)
  refine ⟨⟨fun w => ⟨a.symm w, ?_⟩, ?_⟩, hs⟩
  · show expProjection f (a.symm w) ∈ W
    rw [hs]
    exact w.2
  · exact (a.continuousOn_symm.comp_continuous continuous_subtype_val
      fun w => hW w.2).subtype_mk _

variable {V} (hf : Continuous f) {s : C(V, coverPart f V)} (hs : ∀ v, expProjection f (s v).1 = v.1)
include hf hs

/-- Near every point of the cover, a section and the projection compose to a translation. -/
theorem exists_opens_deckPart_eq (y : coverPart f V) : ∃ (W : Opens (expCover f)) (m : ℤ)
    (hW : W ≤ coverPart f V), y.1 ∈ W ∧
      ∀ w : W, s (preimageMap (expProjection f) V (Set.inclusion hW w)) =
        deckPart f V m (Set.inclusion hW w) := by
  -- the logarithm of the section differs from that of `y` by a multiple of `2πi`
  obtain ⟨m, hm⟩ : ∃ m : ℤ, s (preimageMap (expProjection f) V y) = deckPart f V m y := by
    have h := hs (preimageMap (expProjection f) V y)
    obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1
      ((s (preimageMap (expProjection f) V y)).1.2.trans ((congrArg f h).trans y.1.2.symm))
    exact ⟨m, Subtype.ext (Subtype.ext (Prod.ext h hm))⟩
  let g₁ : C(coverPart f V, expCover f) :=
    ⟨fun w => (s (preimageMap (expProjection f) V w)).1, by fun_prop⟩
  let g₂ : C(coverPart f V, expCover f) := ⟨fun w => (deckPart f V m w).1, by fun_prop⟩
  have ho : IsOpen {w | g₁ w = g₂ w} :=
    (isLocalHomeomorph_expProjection hf).isLocallyInjective.isOpen_eqLocus g₁.continuous
      g₂.continuous (funext fun w => hs _)
  refine ⟨⟨_, (coverPart f V).isOpen.isOpenMap_subtype_val _ ho⟩, m, ?_, ⟨y, ?_, rfl⟩, ?_⟩
  · rintro _ ⟨w, -, rfl⟩
    exact w.2
  · exact congrArg Subtype.val hm
  · rintro ⟨_, w, hw, rfl⟩
    exact Subtype.ext hw

/-- **An invariant section comes from the base.** -/
theorem toSection_singularCochainMap_eq {φ : singularCochain (coverPart f V) k n}
    (h : toSection k (coverPart f V) (singularCochainMap k k n (deckPart f V 1) φ) =
      toSection k (coverPart f V) φ) :
    toSection k (coverPart f V) (singularCochainMap k k n (preimageMap (expProjection f) V)
      (singularCochainMap k k n s φ)) = toSection k (coverPart f V) φ := by
  refine eq_of_locally_eq fun y hy => ?_
  obtain ⟨W, m, hW, hyW, e⟩ := exists_opens_deckPart_eq hf hs ⟨y, hy⟩
  refine ⟨W, hW, hyW, ?_⟩
  rw [← toSection_deckPart_eq V h m, ← toSection_cochainRes, ← toSection_cochainRes]
  refine congrArg _ (funext fun σ => congrArg φ ?_)
  exact ((TopCat.of (coverPart f V)).toSSetObjEquiv (op ⦋n⦌)).injective
    (ContinuousMap.ext fun t => e (SingularSimplex.toMap σ t))

omit hf in
/-- **A cochain of the base with the zero section on the cover** has the zero section. -/
theorem toSection_eq_zero_of_preimageMap {φ : singularCochain V k n}
    (h : toSection k (coverPart f V)
      (singularCochainMap k k n (preimageMap (expProjection f) V) φ) = 0) :
    toSection k V φ = 0 := by
  refine eq_of_locally_eq fun v hv => ?_
  obtain ⟨N, hN, hvN, e⟩ := exists_cochainRes_eq (h.trans (map_zero _).symm) (s ⟨v, hv⟩).2
  rw [map_zero, cochainRes_eq_zero_iff] at e
  let W : Opens U := ⟨_, V.isOpen.isOpenMap_subtype_val _
    (N.isOpen.preimage (continuous_subtype_val.comp s.continuous))⟩
  have hW : W ≤ V := by
    rintro _ ⟨w, -, rfl⟩
    exact w.2
  refine ⟨W, hW, ⟨⟨v, hv⟩, hvN, rfl⟩, ?_⟩
  rw [map_zero, ← toSection_cochainRes, (cochainRes_eq_zero_iff hW φ).2 fun σ hσ => ?_, map_zero]
  have hσ' : singularSimplexMap n (preimageMap (expProjection f) V) (singularSimplexMap n s σ) =
      σ := ((TopCat.of V).toSSetObjEquiv (op ⦋n⦌)).injective
    (ContinuousMap.ext fun t => Subtype.ext (hs (SingularSimplex.toMap σ t)))
  rw [← hσ']
  refine e (singularSimplexMap n s σ) fun t => ?_
  obtain ⟨w, hw, hwt⟩ := hσ t
  obtain rfl : w = SingularSimplex.toMap σ t := Subtype.ext hwt
  exact hw

end Section

end Cochains

/-! ### Stalks -/

section Stalks

open CategoryTheory Limits TopologicalSpace Opposite AlgebraicTopology FurtherTheory.LagrangianFloer
  FarTopology.CochainSheaf TopCat.Sheaf.Microlocal

variable {k : Type} [CommRing k] {U : TopCat.{0}} {f : U → ℂ}

/-- The difference of the monodromy and the identity on sections given by cochains. -/
theorem monodromyComplex_g_toSection {n : ℕ} (V : Opens U)
    (φ : singularCochain (coverPart f V) k n) :
    ((monodromyComplex k f).g.f (n : ℤ)).hom.app (op V) (toSection k (coverPart f V) φ) =
      toSection k (coverPart f V) (singularCochainMap k k n (deckPart f V 1) φ - φ) := by
  refine Eq.trans ?_ (map_sub _ _ _).symm
  exact congrArg (· - toSection k (coverPart f V) φ)
    (cochainSheafMap_toSection (m := deckMap f 1) (coverPart f V) φ)

variable [T2Space (expCover f)] (hX : ∀ V : Opens (expCover f), ParacompactSpace V)
  (hf : Continuous f) {u : U} (hu : f u ≠ 0)
include hX

/-- The difference is surjective on stalks. -/
theorem surjective_stalk_monodromyComplex_g (n : ℕ) (u : U) : Function.Surjective
    ((moduleStalk k u).map ((monodromyComplex k f).g.f (n : ℤ))) := fun z => by
  obtain ⟨V, hV, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq _ z
  have := hX (coverPart f V)
  obtain ⟨φ, rfl⟩ := toSection_surjective (U := coverPart f V) s
  obtain ⟨ψ, rfl⟩ := exists_singularCochainMap_sub_eq V φ
  exact ⟨((coverCochains k f).X (n : ℤ)).presheaf.germ V u hV (toSection k (coverPart f V) ψ),
    (TopCat.Presheaf.stalkFunctor_map_germ_apply V u hV _ _).trans
      (congrArg _ (monodromyComplex_g_toSection V ψ))⟩

omit [T2Space (expCover f)] hX in
/-- Restriction of sections given by cochains of the cover. -/
theorem res_coverCochains {n : ℕ} {V W : Opens U} (h : W ≤ V)
    (φ : singularCochain (coverPart f V) k n) :
    TopCat.SheafComplex.res (coverCochains k f) (i := (n : ℤ)) h (toSection k (coverPart f V) φ) =
      toSection k (coverPart f W) (cochainRes k ((Opens.map (expProjection f)).map (homOfLE h)).le
        φ) :=
  (toSection_cochainRes ((Opens.map (expProjection f)).map (homOfLE h)).le φ).symm

omit [T2Space (expCover f)] hX in
include hf hu in
/-- The pullback of cochains is injective on stalks off the zeros. -/
theorem injective_stalk_monodromyComplex_f (n : ℕ) : Function.Injective
    ((moduleStalk k u).map ((monodromyComplex k f).f.f (n : ℤ))) := by
  refine (injective_iff_map_eq_zero ((moduleStalk k u).map
    ((monodromyComplex k f).f.f (n : ℤ))).hom).2 fun z hz => ?_
  obtain ⟨V₀, hV₀, hs⟩ := exists_logSection hf hu
  obtain ⟨V₁, hV₁, t, rfl⟩ := exists_sec_germ_eq (C := cochainComplex k U) (i := (n : ℤ)) z
  obtain ⟨V, hV, huV, φ, hφ⟩ := exists_cochain_locally (k := k) (n := n) t hV₁
  -- the image is the germ of a pulled back cochain, which vanishes over a smaller open set
  have h₁ : (moduleStalk k u).map ((monodromyComplex k f).f.f (n : ℤ))
      (((cochainComplex k U).X (n : ℤ)).presheaf.germ V₁ u hV₁ t) =
      ((coverCochains k f).X (n : ℤ)).presheaf.germ V u huV (toSection k (coverPart f V)
        (singularCochainMap k k n (preimageMap (expProjection f) V) φ)) := by
    rw [← germ_res_sec (C := cochainComplex k U) (i := (n : ℤ)) hV huV t]
    refine (congrArg _ (congrArg _ hφ.symm)).trans ?_
    exact (TopCat.Presheaf.stalkFunctor_map_germ_apply V u huV _ _).trans
      (congrArg _ (cochainSheafMap_toSection (m := expProjection f) V φ))
  obtain ⟨W, huW, h, h', e⟩ := exists_res_eq (C := coverCochains k f) (i := (n : ℤ)) (hV := huV)
    (hW := huV) (b := 0) ((h₁.symm.trans hz).trans (map_zero _).symm)
  obtain ⟨s, hs⟩ := hs (W ⊓ V₀) inf_le_right
  have hφ' : toSection k (W ⊓ V₀) (cochainRes k (inf_le_left.trans h) φ) = 0 := by
    refine toSection_eq_zero_of_preimageMap hs ?_
    refine (res_coverCochains (k := k) (f := f) (inf_le_left.trans h)
      (singularCochainMap k k n (preimageMap (expProjection f) V) φ)).symm.trans ?_
    exact (TopCat.SheafComplex.res_res (F := coverCochains k f) inf_le_left h _).symm.trans
      ((congrArg _ (e.trans (map_zero _))).trans (map_zero _))
  rw [← germ_res_sec (C := cochainComplex k U) (i := (n : ℤ)) (inf_le_left.trans (h.trans hV))
    (⟨huW, hV₀⟩ : u ∈ W ⊓ V₀) t]
  refine (congrArg _ (Eq.trans ?_ hφ')).trans (map_zero _)
  rw [toSection_cochainRes, hφ]
  exact (sectionRes_sectionRes _ _ _).symm

include hf hu in
/-- An invariant germ comes from the base. -/
theorem exists_stalk_monodromyComplex_f_eq {n : ℕ} {z : (moduleStalk k u).obj
    ((coverCochains k f).X (n : ℤ))} (hz : (moduleStalk k u).map
      ((monodromyComplex k f).g.f (n : ℤ)) z = 0) :
    ∃ w, (moduleStalk k u).map ((monodromyComplex k f).f.f (n : ℤ)) w = z := by
  obtain ⟨V₀, hV₀, hs⟩ := exists_logSection hf hu
  obtain ⟨V, hV, t, rfl⟩ := exists_sec_germ_eq (C := coverCochains k f) (i := (n : ℤ)) z
  have := hX (coverPart f V)
  obtain ⟨φ, rfl⟩ := toSection_surjective (U := coverPart f V) t
  obtain ⟨W, huW, h, h', e⟩ := exists_res_eq (C := coverCochains k f) (i := (n : ℤ)) (hV := hV)
    (hW := hV) (a := toSection k (coverPart f V) (singularCochainMap k k n (deckPart f V 1) φ - φ))
    (b := 0) ((((TopCat.Presheaf.stalkFunctor_map_germ_apply V u hV _ _).trans
      (congrArg _ (monodromyComplex_g_toSection V φ))).symm.trans hz).trans (map_zero _).symm)
  obtain ⟨s, hs⟩ := hs (W ⊓ V₀) inf_le_right
  have hW : W ⊓ V₀ ≤ V := inf_le_left.trans h
  let φ' := cochainRes k ((Opens.map (expProjection f)).map (homOfLE hW)).le φ
  have hφ' : toSection k (coverPart f (W ⊓ V₀))
      (singularCochainMap k k n (deckPart f (W ⊓ V₀) 1) φ' - φ') = 0 := by
    refine (res_coverCochains (k := k) (f := f) hW
      (singularCochainMap k k n (deckPart f V 1) φ - φ)).symm.trans ?_
    exact (TopCat.SheafComplex.res_res (F := coverCochains k f) inf_le_left h _).symm.trans
      ((congrArg _ (e.trans (map_zero _))).trans (map_zero _))
  have hW' : u ∈ W ⊓ V₀ := ⟨huW, hV₀⟩
  refine ⟨((cochainComplex k U).X (n : ℤ)).presheaf.germ (W ⊓ V₀) u hW'
    (toSection k (W ⊓ V₀) (singularCochainMap k k n s φ')), ?_⟩
  refine (TopCat.Presheaf.stalkFunctor_map_germ_apply (W ⊓ V₀) u hW' _ _).trans ?_
  refine Eq.trans (congrArg _ ?_) (germ_res_sec (C := coverCochains k f) (i := (n : ℤ)) hW hW' _)
  refine (cochainSheafMap_toSection (m := expProjection f) (W ⊓ V₀) _).trans ?_
  exact (toSection_singularCochainMap_eq hf hs (sub_eq_zero.1 ((map_sub _ _ _).symm.trans
    hφ'))).trans (res_coverCochains hW φ).symm

include hf hu in
/-- **The stalks of cochains form a short exact sequence off the zeros.** -/
theorem shortExact_stalk_monodromyComplex : ((monodromyComplex k f).map
    ((moduleStalk k u).mapHomologicalComplex (.up ℤ))).ShortExact := by
  refine HomologicalComplex.shortExact_of_degreewise_shortExact _ fun i => ?_
  match i with
  | Int.ofNat n =>
    exact
      { exact := (ShortComplex.moduleCat_exact_iff _).2 fun z hz =>
          exists_stalk_monodromyComplex_f_eq hX hf hu hz
        mono_f := (ModuleCat.mono_iff_injective _).2 (injective_stalk_monodromyComplex_f hf hu n)
        epi_g := (ModuleCat.epi_iff_surjective _).2 (surjective_stalk_monodromyComplex_g hX n u) }
  | Int.negSucc n =>
    have h₁ := (moduleStalk k u).map_isZero (isZero_cochainComplex_X k U (Int.negSucc_lt_zero n))
    have h₂ := (moduleStalk k u).map_isZero ((TopCat.Sheaf.pushforward (ModuleCat.{0} k)
      (expProjection f)).map_isZero (isZero_cochainComplex_X k (expCover f)
        (Int.negSucc_lt_zero n)))
    exact
      { exact := ShortComplex.exact_of_isZero_X₂ _ h₂
        mono_f := h₁.mono _
        epi_g := h₂.epi _ }

end Stalks

end FurtherNotions.VanishingExt

end
