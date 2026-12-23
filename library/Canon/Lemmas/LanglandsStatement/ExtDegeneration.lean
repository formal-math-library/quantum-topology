import Canon.Lemmas.LanglandsStatement.WeightDegeneration
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Linear
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Degeneration for duals of Ext groups of a stratified object

Let a finite partially ordered set index strata and let an object of a linear abelian category be
given with its extensions by zero from the closed unions `F C` and from the strata `P a`, in short
exact sequences `P a → F C → F (C ∖ a)`. With `H^j(-) = Ext^{n-j}(-, Y)^∨` this is a stratified
cohomology theory. If each stratum has cohomology only in the degree `d a` and degrees of comparable
strata are not equal or adjacent, the cohomology of a stratum is that of its closure and the
cohomology of a closed union in each degree is the product over its strata of that degree.

## Main results

* `ExtStratification.bijective_inclusion`: a stratum and its closure.
* `ExtStratification.bijective_toClosures`: the decomposition.
-/

noncomputable section

open CategoryTheory Abelian Limits

universe s w v u t

namespace LanglandsStatement

variable {k : Type t} [Field k] {𝒞 : Type u} [Category.{v} 𝒞] [Abelian 𝒞] [Linear k 𝒞]
  [HasExt.{w} 𝒞]

/-- Precomposition of `Ext` classes, as a linear map. -/
def extPrecomp {X X' : 𝒞} (f : X ⟶ X') (Y : 𝒞) (m : ℕ) : Ext X' Y m →ₗ[k] Ext X Y m where
  toFun β := (Ext.mk₀ f).comp β (zero_add m)
  map_add' _ _ := Ext.comp_add _ _ _ _
  map_smul' c β := Ext.comp_smul _ β _ c

/-- Composition with a class of degree one, as a linear map. -/
def extConnecting {X X' : 𝒞} (α : Ext X X' 1) (Y : 𝒞) (m : ℕ) :
    Ext X' Y m →ₗ[k] Ext X Y (m + 1) where
  toFun β := α.comp β (add_comm 1 m)
  map_add' _ _ := Ext.comp_add _ _ _ _
  map_smul' c β := Ext.comp_smul _ β _ c

/-- The transpose of an exact pair of linear maps is exact. -/
theorem dual_exact {U V W : Type*} [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] {f : U →ₗ[k] V} {g : V →ₗ[k] W} (h : Function.Exact f g)
    (φ : V →ₗ[k] k) : φ.comp f = 0 ↔ ∃ ψ : W →ₗ[k] k, ψ.comp g = φ := by
  constructor
  · intro hφ
    have hmem : φ ∈ (LinearMap.ker g).dualAnnihilator := by
      rw [Submodule.mem_dualAnnihilator]
      intro x hx
      obtain ⟨y, rfl⟩ := (h x).1 (LinearMap.mem_ker.1 hx)
      exact LinearMap.congr_fun hφ y
    rw [← LinearMap.range_dualMap_eq_dualAnnihilator_ker] at hmem
    obtain ⟨ψ, hψ⟩ := hmem
    exact ⟨ψ, hψ⟩
  · rintro ⟨ψ, rfl⟩
    ext x
    simp [h.apply_apply_eq_zero x]

/-- An object with its extensions by zero from closed unions of strata and from strata. -/
structure ExtStratification (Λ : Type s) [PartialOrder Λ] (𝒞 : Type u) [Category.{v} 𝒞]
    [Abelian 𝒞] where
  /-- The extension by zero from a closed union. -/
  closedObj : LowerSet Λ → 𝒞
  /-- The extension by zero from a stratum. -/
  stratumObj : Λ → 𝒞
  /-- Restriction to a smaller closed union. -/
  restr : ∀ {C D : LowerSet Λ}, D ≤ C → (closedObj C ⟶ closedObj D)
  /-- The inclusion of an open stratum. -/
  incl : ∀ {C : LowerSet Λ} {a : Λ}, Maximal (· ∈ C) a → (stratumObj a ⟶ closedObj C)
  restr_restr : ∀ {C D E : LowerSet Λ} (h : D ≤ C) (h' : E ≤ D),
    restr h ≫ restr h' = restr (h'.trans h)
  incl_restr_zero : ∀ {C : LowerSet Λ} {a : Λ} (h : Maximal (· ∈ C) a),
    incl h ≫ restr (LowerSet.erase_le (s := C) (a := a)) = 0
  shortExact : ∀ {C : LowerSet Λ} {a : Λ} (h : Maximal (· ∈ C) a),
    (ShortComplex.mk (incl h) (restr (LowerSet.erase_le (s := C) (a := a)))
      (incl_restr_zero h)).ShortExact
  incl_restr : ∀ {C D : LowerSet Λ} {a : Λ} (h : Maximal (· ∈ C) a) (h' : Maximal (· ∈ D) a)
    (hle : D ≤ C), incl h ≫ restr hle = incl h'
  isZero_bot : IsZero (closedObj ⊥)

namespace ExtStratification

variable {Λ : Type s} [PartialOrder Λ] (S : ExtStratification Λ 𝒞) (Y : 𝒞) (n : ℤ)

/-- The degree `j` dual `Ext` group: functionals on `Ext^{n - j}`, zero if `n - j < 0`. -/
abbrev dualExt (k : Type t) [Field k] [Linear k 𝒞] (X : 𝒞) (j : ℤ) : Type max w t :=
  ∀ m : {m : ℕ // (m : ℤ) = n - j}, Module.Dual k (Ext X Y m.1)

/-- The transpose of precomposition in each degree. -/
def pushforward {X X' : 𝒞} (f : X ⟶ X') (j : ℤ) : dualExt Y n k X j →+ dualExt Y n k X' j :=
  AddMonoidHom.mk' (fun x m => (x m).comp (extPrecomp f Y m.1))
    fun _ _ => funext fun _ => LinearMap.add_comp _ _ _

/-- The connecting map, transposed from that of `Ext`. -/
def connectingMap {C : LowerSet Λ} {a : Λ} (h : Maximal (· ∈ C) a) (i j : ℤ) (hij : i + 1 = j) :
    dualExt Y n k (S.closedObj (C.erase a)) i →+ dualExt Y n k (S.stratumObj a) j :=
  AddMonoidHom.mk' (fun x m => (x ⟨m.1 + 1, by have := m.2; omega⟩).comp
    (extConnecting (S.shortExact h).extClass Y m.1))
    fun _ _ => funext fun _ => LinearMap.add_comp _ _ _

variable (k) in
/-- The stratified cohomology theory of duals of `Ext`. -/
def toStratifiedCohomology : StratifiedCohomology.{s, max w t} Λ where
  closed C j := dualExt Y n k (S.closedObj C) j
  piece a j := dualExt Y n k (S.stratumObj a) j
  restrict hle j := pushforward Y n (S.restr hle) j
  inclusion h j := pushforward Y n (S.incl h) j
  connecting h i j hij := S.connectingMap Y n h i j hij
  restrict_restrict h h' j x := funext fun m => LinearMap.ext fun β => by
    simp [pushforward, extPrecomp, ← S.restr_restr h h', ← Ext.mk₀_comp_mk₀_assoc]
  exact_inclusion_restrict {C a} h j x := by
    have hex : ∀ m : ℕ, Function.Exact
        (extPrecomp (k := k) (S.restr (LowerSet.erase_le (s := C) (a := a))) Y m)
        (extPrecomp (k := k) (S.incl h) Y m) := by
      intro m β
      refine ⟨fun hβ => Ext.contravariant_sequence_exact₂ (S.shortExact h) Y β hβ, ?_⟩
      rintro ⟨γ, rfl⟩
      change (Ext.mk₀ _).comp ((Ext.mk₀ _).comp γ (zero_add m)) (zero_add m) = 0
      rw [Ext.mk₀_comp_mk₀_assoc, S.incl_restr_zero, Ext.mk₀_zero, Ext.zero_comp]
    refine ⟨fun hx => ?_, ?_⟩
    · choose ψ hψ using fun m : {m : ℕ // (m : ℤ) = n - j} =>
        (dual_exact (hex m.1) (x m)).1 (congrFun hx m)
      exact ⟨ψ, funext hψ⟩
    · rintro ⟨y, rfl⟩
      exact funext fun m => (dual_exact (hex m.1) _).2 ⟨y m, rfl⟩
  exact_restrict_connecting {C a} h i j hij x := by
    have hex : ∀ m : ℕ, Function.Exact
        (fun β : Ext (S.stratumObj a) Y m => (S.shortExact h).extClass.comp β (add_comm 1 m))
        (extPrecomp (k := k) (S.restr (LowerSet.erase_le (s := C) (a := a))) Y (m + 1)) := by
      intro m β
      refine ⟨fun hβ => Ext.contravariant_sequence_exact₃ (S.shortExact h) Y β hβ _, ?_⟩
      rintro ⟨γ, rfl⟩
      exact (S.shortExact h).comp_extClass_assoc γ _
    refine ⟨fun hx => ?_, ?_⟩
    · have key : ∀ m : {m : ℕ // (m : ℤ) = n - i}, ∃ ψ : Module.Dual k (Ext (S.closedObj C) Y m.1),
          ψ.comp (extPrecomp (S.restr (LowerSet.erase_le (s := C) (a := a))) Y m.1) = x m := by
        rintro ⟨m, hm⟩
        cases m with
        | zero =>
          have := (S.shortExact h).epi_g
          obtain ⟨g, hg⟩ := (extPrecomp (k := k)
            (S.restr (LowerSet.erase_le (s := C) (a := a))) Y 0).exists_leftInverse_of_injective
            (LinearMap.ker_eq_bot.2 (Ext.precomp_mk₀_injective_of_epi Y _))
          exact ⟨(x ⟨0, hm⟩).comp g, by rw [LinearMap.comp_assoc, hg, LinearMap.comp_id]⟩
        | succ m =>
          exact (dual_exact (hex m) (x ⟨m + 1, hm⟩)).1
            (congrFun hx ⟨m, by omega⟩)
      choose ψ hψ using key
      exact ⟨ψ, funext hψ⟩
    · rintro ⟨y, rfl⟩
      exact funext fun m => LinearMap.ext fun β => by
        change y ⟨m.1 + 1, _⟩ ((Ext.mk₀ _).comp
          ((S.shortExact h).extClass.comp β (add_comm 1 m.1)) (zero_add (m.1 + 1))) = 0
        rw [(S.shortExact h).comp_extClass_assoc, map_zero]
  exact_connecting_inclusion {C a} h i j hij x := by
    have hex : ∀ m : ℕ, Function.Exact (extPrecomp (k := k) (S.incl h) Y m)
        (fun β : Ext (S.stratumObj a) Y m => (S.shortExact h).extClass.comp β (add_comm 1 m)) := by
      intro m β
      refine ⟨fun hβ => Ext.contravariant_sequence_exact₁ (S.shortExact h) Y β _ hβ, ?_⟩
      rintro ⟨γ, rfl⟩
      exact (S.shortExact h).extClass_comp_assoc γ
    refine ⟨fun hx => ?_, ?_⟩
    · have key : ∀ m : {m : ℕ // (m : ℤ) = n - i},
          ∃ ψ : Module.Dual k (Ext (S.closedObj (C.erase a)) Y m.1),
            ∀ (m' : {m : ℕ // (m : ℤ) = n - j}) (hm' : m'.1 + 1 = m.1) (β : Ext _ Y m'.1),
              ψ ((S.shortExact h).extClass.comp β (by omega)) = x m' β := by
        rintro ⟨m, hm⟩
        cases m with
        | zero => exact ⟨0, fun m' hm' => absurd hm' (by simp)⟩
        | succ m =>
          obtain ⟨ψ, hψ⟩ := (dual_exact (g := extConnecting (S.shortExact h).extClass Y m) (hex m)
              (x ⟨m, by omega⟩)).1 (congrFun hx ⟨m, by omega⟩)
          refine ⟨ψ, fun m' hm' β => ?_⟩
          obtain ⟨m', hm''⟩ := m'
          obtain rfl : m' = m := by simpa using hm'
          exact LinearMap.congr_fun hψ β
      choose ψ hψ using key
      exact ⟨ψ, funext fun m => LinearMap.ext fun β => hψ ⟨m.1 + 1, by have := m.2; omega⟩ m rfl β⟩
    · rintro ⟨y, rfl⟩
      exact funext fun m => LinearMap.ext fun β => by
        change y ⟨m.1 + 1, _⟩ ((S.shortExact h).extClass.comp
          ((Ext.mk₀ _).comp β (zero_add m.1)) (add_comm 1 m.1)) = 0
        rw [(S.shortExact h).extClass_comp_assoc, map_zero]
  restrict_inclusion h h' hle j g := funext fun m => LinearMap.ext fun β => by
    simp [pushforward, extPrecomp, ← S.incl_restr h h' hle, ← Ext.mk₀_comp_mk₀_assoc]
  connecting_restrict {C D a} h h' hle i j hij x hDC := funext fun m => LinearMap.ext fun β => by
    let φ : ShortComplex.mk (S.incl h) _ (S.incl_restr_zero h) ⟶
        ShortComplex.mk (S.incl h') _ (S.incl_restr_zero h') :=
      ShortComplex.homMk (𝟙 _) (S.restr hDC) (S.restr hle)
        (by simp [S.incl_restr h h' hDC]) (by simp [S.restr_restr])
    have hn := ShortComplex.ShortExact.extClass_naturality (S.shortExact h) (S.shortExact h') φ
    change x ⟨m.1 + 1, _⟩ ((Ext.mk₀ (S.restr hle)).comp
        ((S.shortExact h').extClass.comp β (add_comm 1 m.1)) (zero_add (m.1 + 1))) =
      x ⟨m.1 + 1, _⟩ ((S.shortExact h).extClass.comp β (add_comm 1 m.1))
    congr 1
    rw [← Ext.comp_assoc (a₁₂ := 1) _ _ _ (zero_add 1) (add_comm 1 m.1) (by simp [add_comm])]
    simp only [φ, ShortComplex.homMk_τ₁, ShortComplex.homMk_τ₃] at hn
    rw [← hn]
    simp
  subsingleton_bot j := ⟨fun x y => funext fun m => LinearMap.ext fun β => by
    have h0 : β = 0 := by
      rw [← Ext.mk₀_id_comp β, S.isZero_bot.eq_of_src (𝟙 (S.closedObj ⊥)) 0, Ext.mk₀_zero,
        Ext.zero_comp]
    rw [h0, map_zero, map_zero]⟩

variable [Finite Λ] {d : Λ → ℤ}
  (hconc : ∀ a (m : ℕ), (m : ℤ) ≠ n - d a → Subsingleton (Ext (S.stratumObj a) Y m))
  (hgap : ∀ a b, b < a → d b ≠ d a ∧ d b + 1 ≠ d a)

omit [Finite Λ] in
include hconc in
/-- The concentration hypothesis, for the duals. -/
theorem subsingleton_piece (a : Λ) (j : ℤ) (hj : j ≠ d a) :
    Subsingleton ((S.toStratifiedCohomology k Y n).piece a j) := by
  refine ⟨fun x y => funext fun m => LinearMap.ext fun β => ?_⟩
  have := hconc a m.1 (by have := m.2; omega)
  rw [Subsingleton.elim β 0, map_zero, map_zero]

include hconc hgap in
/-- The cohomology of a stratum in its degree is that of its closure. -/
theorem bijective_inclusion (a : Λ) (m : ℕ) (hm : (m : ℤ) = n - d a) :
    Function.Bijective (extPrecomp (k := k) (S.incl (StratifiedCohomology.maximal_Iic a)) Y m
      ).dualMap := by
  obtain ⟨hinj, hsurj⟩ := (S.toStratifiedCohomology k Y n).bijective_inclusion_Iic
    (S.subsingleton_piece Y n hconc) hgap a
  have hu : ∀ m' : {m' : ℕ // (m' : ℤ) = n - d a}, m' = ⟨m, hm⟩ := fun m' =>
    Subtype.ext (Nat.cast_inj.1 (m'.2.trans hm.symm))
  refine ⟨(injective_iff_map_eq_zero _).2 fun φ hφ => ?_, fun ψ => ?_⟩
  · let x : dualExt Y n k (S.stratumObj a) (d a) := fun m' => (hu m').symm ▸ φ
    have hx : x = 0 := hinj (funext fun m' => by
      obtain rfl := hu m'
      exact hφ.trans (LinearMap.zero_comp _).symm)
    exact congrFun hx ⟨m, hm⟩
  · obtain ⟨x, hx⟩ := hsurj fun m' => (hu m').symm ▸ ψ
    exact ⟨x ⟨m, hm⟩, congrFun hx ⟨m, hm⟩⟩

include hconc hgap in
/-- In the degree corresponding to `m` the cohomology of a closed union is the product of those of
the closures of its strata of that degree. -/
theorem bijective_toClosures (C : LowerSet Λ) (m : ℕ) :
    Function.Bijective fun (φ : Module.Dual k (Ext (S.closedObj C) Y m))
      (a : {a : Λ // a ∈ C ∧ d a = n - m}) =>
        φ.comp (extPrecomp (S.restr (StratifiedCohomology.Iic_le_of_mem a.2.1)) Y m) := by
  obtain ⟨hinj, hsurj⟩ := (S.toStratifiedCohomology k Y n).bijective_toClosures
    (S.subsingleton_piece Y n hconc) hgap C (n - m)
  have hm : (m : ℤ) = n - (n - m) := by omega
  have hu : ∀ m' : {m' : ℕ // (m' : ℤ) = n - (n - (m : ℤ))}, m' = ⟨m, hm⟩ := fun m' =>
    Subtype.ext (Nat.cast_inj.1 (m'.2.trans hm.symm))
  refine ⟨fun φ ψ h => ?_, fun y => ?_⟩
  · let x : Module.Dual k (Ext (S.closedObj C) Y m) → dualExt Y n k (S.closedObj C) (n - m) :=
      fun φ m' => (hu m').symm ▸ φ
    have hx : x φ = x ψ := hinj (funext fun a => funext fun m' => by
      obtain rfl := hu m'
      exact congrFun h a)
    exact congrFun hx ⟨m, hm⟩
  · obtain ⟨x, hx⟩ := hsurj fun a m' => (hu m').symm ▸ y a
    exact ⟨x ⟨m, hm⟩, funext fun a => congrFun (congrFun hx a) ⟨m, hm⟩⟩

end ExtStratification

end LanglandsStatement
