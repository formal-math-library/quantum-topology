/-
Modules with enough deformations are projective where the parameters vanish.
-/
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.CategoryTheory.Abelian.Projective.Dimension
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Deformations and projective dimension

Let `t` be a central regular element of a ring `S`, and let `V` be a module over `S / t` with a
self-extension on which `t` acts by the quotient map followed by the inclusion.  Then the projective
dimension of `V` over `S / t` is smaller than over `S`.  For a regular sequence of `n` parameters
and `n` such deformations, a module of dimension at most `n` over `S` is projective over the
quotient.

* `FurtherProofs.QuiverAzumaya.exists_section`: the resulting sections.
-/

noncomputable section

open CategoryTheory

namespace FurtherProofs.QuiverAzumaya

/-- A linear map with values in the range of an injective one lifts. -/
theorem exists_lift_of_injective {R A B C : Type*} [Ring R] [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C] (g : A →ₗ[R] C) {i : B →ₗ[R] C}
    (hi : Function.Injective i) (h : ∀ x, g x ∈ Set.range i) :
    ∃ e : A →ₗ[R] B, ∀ x, i (e x) = g x := by
  refine ⟨(LinearEquiv.ofInjective i hi).symm ∘ₗ g.codRestrict (LinearMap.range i) h, fun x => ?_⟩
  exact congrArg Subtype.val ((LinearEquiv.ofInjective i hi).apply_symm_apply ⟨g x, h x⟩)

section Descent

variable {S S' : Type} [Ring S] [Ring S'] {φ : S →+* S'} (hφ : Function.Surjective φ)

/-- A module killed by the kernel of a surjective homomorphism is a module over the target. -/
abbrev descend {N : Type*} [AddCommGroup N] [Module S N]
    (hN : ∀ s, φ s = 0 → ∀ y : N, s • y = 0) : Module S' N :=
  letI : SMul S' N := ⟨fun s y => Function.surjInv hφ s • y⟩
  hφ.moduleLeft φ fun s y => sub_eq_zero.1 ((sub_smul _ _ _).symm.trans
    (hN _ (by rw [map_sub, Function.surjInv_eq hφ, sub_self]) y))

/-- The action of the target on such a module. -/
theorem descend_smul {N : Type*} [AddCommGroup N] [Module S N]
    (hN : ∀ s, φ s = 0 → ∀ y : N, s • y = 0) (s : S) (y : N) :
    letI := descend hφ hN
    φ s • y = s • y :=
  sub_eq_zero.1 ((sub_smul _ _ _).symm.trans
    (hN _ (by rw [map_sub, Function.surjInv_eq hφ, sub_self]) y))

/-- Linear maps between modules over the target are linear over it. -/
abbrev descendHom {N N' : Type*} [AddCommGroup N] [Module S N] [Module S' N] [AddCommGroup N']
    [Module S N'] [Module S' N'] (hN : ∀ s (y : N), φ s • y = s • y)
    (hN' : ∀ s (y : N'), φ s • y = s • y) (f : N →ₗ[S] N') : N →ₗ[S'] N' :=
  { f with
    map_smul' := fun x y => by
      obtain ⟨s, rfl⟩ := hφ x
      rw [hN, RingHom.id_apply, hN']
      exact f.map_smul s y }

variable {t : S} (hker : ∀ s, φ s = 0 ↔ ∃ r, s = t * r) {N N' : Type} [AddCommGroup N] [Module S N]
  [AddCommGroup N'] [Module S' N'] {π : N →ₛₗ[φ] N'} (hπ : Function.Surjective π)
  (hπt : ∀ y, π y = 0 ↔ ∃ z, y = t • z)

include hφ hker hπ hπt

/-- Semilinear maps to modules over the quotient factor. -/
theorem exists_factor {X : Type*} [AddCommGroup X] [Module S' X] (g : N →ₛₗ[φ] X) :
    ∃ g' : N' →ₗ[S'] X, ∀ y, g' (π y) = g y := by
  have hφt : φ t = 0 := (hker t).2 ⟨1, (mul_one t).symm⟩
  have key : ∀ y z, π y = π z → g y = g z := fun y z h => by
    obtain ⟨x, hx⟩ := (hπt (y - z)).1 (by rw [map_sub, h, sub_self])
    rw [← sub_eq_zero, ← map_sub, hx, map_smulₛₗ, hφt, zero_smul]
  have hs : ∀ x, π (Function.surjInv hπ x) = x := Function.surjInv_eq hπ
  refine ⟨{ toFun := fun x => g (Function.surjInv hπ x), map_add' := ?_, map_smul' := ?_ }, ?_⟩
  · intro x y
    rw [← map_add]
    exact key _ _ (by rw [map_add, hs, hs, hs])
  · intro r x
    obtain ⟨s, rfl⟩ := hφ r
    rw [RingHom.id_apply, ← map_smulₛₗ]
    exact key _ _ (by rw [map_smulₛₗ, hs, hs])
  · exact fun y => key _ _ (hs _)

/-- The quotient of a projective module is projective over the quotient. -/
theorem projective_of_semilinear [Module.Projective S N] : Module.Projective S' N' := by
  refine Module.Projective.of_lifting_property'' fun f hf => ?_
  let := Module.compHom N' φ
  let := Module.compHom (N' →₀ S') φ
  let f' : (N' →₀ S') →ₗ[S] N' := { f with map_smul' := fun s x => f.map_smul (φ s) x }
  let π' : N →ₗ[S] N' := { π with map_smul' := fun s x => π.map_smulₛₗ s x }
  obtain ⟨h, hh⟩ := Module.projective_lifting_property f' π' hf
  obtain ⟨g, hg⟩ := exists_factor hφ hker hπ hπt (X := N' →₀ S')
    { toFun := h, map_add' := h.map_add, map_smul' := h.map_smul }
  refine ⟨g, LinearMap.ext fun x => ?_⟩
  obtain ⟨y, rfl⟩ := hπ x
  rw [LinearMap.comp_apply, hg]
  exact LinearMap.congr_fun hh y

omit hπ hπt in
/-- **Change of rings**: the quotient of a module by a regular element has at most its projective
dimension. -/
theorem hasProjectiveDimensionLT_of_semilinear (hreg : ∀ s, t * s = 0 → s = 0) (n : ℕ)
    {N N' : Type} [AddCommGroup N] [Module S N] [AddCommGroup N'] [Module S' N']
    {π : N →ₛₗ[φ] N'} (hπ : Function.Surjective π)
    (hπt : ∀ y, π y = 0 ↔ ∃ z, y = t • z) (hN : ∀ y : N, t • y = 0 → y = 0)
    (h : HasProjectiveDimensionLT (ModuleCat.of S N) (n + 1)) :
    HasProjectiveDimensionLT (ModuleCat.of S' N') (n + 1) := by
  have hφt : φ t = 0 := (hker t).2 ⟨1, (mul_one t).symm⟩
  induction n generalizing N N' with
  | zero =>
    have h' : Projective (ModuleCat.of S N) := projective_iff_hasProjectiveDimensionLT_one.2 h
    have : Module.Projective S N := (IsProjective.iff_projective N).2 h'
    have := projective_of_semilinear hφ hker hπ hπt
    infer_instance
  | succ n ih =>
    -- free modules on the elements, and the kernels
    let p := Finsupp.linearCombination S (id : N → N)
    let p' := Finsupp.linearCombination S' (fun y : N => π y)
    have hp : Function.Surjective p := Finsupp.linearCombination_id_surjective S N
    have hp' : Function.Surjective p' := fun x => by
      obtain ⟨y, rfl⟩ := hπ x
      exact ⟨Finsupp.single y 1, by simp [p']⟩
    let r : (N →₀ S) →ₛₗ[φ] (N →₀ S') :=
      { toFun := Finsupp.mapRange φ φ.map_zero
        map_add' := fun x y => Finsupp.mapRange_add φ.map_add x y
        map_smul' := fun s x => by ext; simp }
    have hr : ∀ z, p' (r z) = π (p z) := fun z => by
      induction z using Finsupp.induction_linear with
      | zero => simp
      | add x y hx hy => simp only [map_add, hx, hy]
      | single y s =>
        have hs : r (Finsupp.single y s) = Finsupp.single y (φ s) :=
          Finsupp.mapRange_single (hf := φ.map_zero)
        rw [hs, Finsupp.linearCombination_single, Finsupp.linearCombination_single, map_smulₛₗ, id]
    have hrs : Function.Surjective r := Finsupp.mapRange_surjective φ φ.map_zero hφ
    have hrt : ∀ z, r z = 0 ↔ ∃ w, z = t • w := fun z => by
      constructor
      · intro hz
        have hz' : ∀ i, ∃ a, z i = t * a := fun i => (hker _).1 (DFunLike.congr_fun hz i)
        choose a ha using hz'
        refine ⟨Finsupp.onFinset z.support a fun i hi => ?_, Finsupp.ext ha⟩
        rw [Finsupp.mem_support_iff, ha]
        exact fun h => hi (hreg _ h)
      · rintro ⟨w, rfl⟩
        rw [map_smulₛₗ, hφt, zero_smul]
    let q : LinearMap.ker p →ₛₗ[φ] LinearMap.ker p' :=
      { toFun := fun z => ⟨r z, by rw [LinearMap.mem_ker, hr, LinearMap.mem_ker.1 z.2, map_zero]⟩
        map_add' := fun x y => Subtype.ext (r.map_add x y)
        map_smul' := fun s x => Subtype.ext (r.map_smulₛₗ s x) }
    have hF : ∀ z : N →₀ S, t • z = 0 → z = 0 := fun z hz =>
      Finsupp.ext fun i => hreg _ (DFunLike.congr_fun hz i)
    refine (LinearMap.shortExact_shortComplexKer hp').hasProjectiveDimensionLT_X₃ (n + 1)
      (ih (N := LinearMap.ker p) (N' := LinearMap.ker p') (π := q) (fun x => ?_)
        (fun y => ⟨fun hy => ?_, ?_⟩) (fun y hy => ?_) ?_) inferInstance
    · obtain ⟨z, hz⟩ := hrs x
      have hpz : π (p z) = 0 := by rw [← hr, hz]; exact x.2
      obtain ⟨y, hy⟩ := (hπt _).1 hpz
      obtain ⟨w, rfl⟩ := hp y
      refine ⟨⟨z - t • w, ?_⟩, Subtype.ext ?_⟩
      · rw [LinearMap.mem_ker, map_sub, map_smul, hy, sub_self]
      · show r (z - t • w) = x
        rw [map_sub, map_smulₛₗ, hφt, zero_smul, sub_zero, hz]
    · obtain ⟨w, hw⟩ := (hrt y).1 (congrArg Subtype.val hy)
      refine ⟨⟨w, hN _ ?_⟩, Subtype.ext hw⟩
      rw [← map_smul, ← hw]
      exact y.2
    · rintro ⟨z, rfl⟩
      rw [map_smulₛₗ, hφt, zero_smul]
    · exact Subtype.ext (hF _ (congrArg Subtype.val hy))
    · exact (LinearMap.shortExact_shortComplexKer hp).hasProjectiveDimensionLT_X₁ (n + 1)
        inferInstance h

omit hπ hπt in
/-- A deformation along a central regular element lowers the projective dimension over the quotient,
from a projective cover and its kernel. -/
theorem hasProjectiveDimensionLT_of_cover (ht : ∀ s, Commute t s) (hreg : ∀ s, t * s = 0 → s = 0)
    (n : ℕ) {V W F K : Type} [AddCommGroup V] [Module S V] [Module S' V]
    (hV : ∀ s (v : V), φ s • v = s • v) [AddCommGroup W] [Module S W] {ι : V →ₗ[S] W}
    {p : W →ₗ[S] V} (hι : Function.Injective ι) (hp : Function.Surjective p)
    (hex : Function.Exact ι p) (htW : ∀ w, t • w = ι (p w)) [AddCommGroup F] [Module S F]
    [Module.Projective S F]
    [AddCommGroup K] [Module S K] {j : K →ₗ[S] F} {c : F →ₗ[S] V} (hj : Function.Injective j)
    (hc : Function.Surjective c) (hjc : Function.Exact j c) (hK : ∀ z : K, t • z = 0 → z = 0)
    (h : HasProjectiveDimensionLT (ModuleCat.of S K) (n + 1)) :
    HasProjectiveDimensionLT (ModuleCat.of S' V) (n + 1) := by
  have hφt : φ t = 0 := (hker t).2 ⟨1, (mul_one t).symm⟩
  have htV : ∀ v : V, t • v = 0 := fun v => by rw [← hV, hφt, zero_smul]
  obtain ⟨l, hl⟩ := Module.projective_lifting_property p c hp
  replace hl : ∀ z, p (l z) = c z := LinearMap.congr_fun hl
  have hts : ∀ {N : Type} [AddCommGroup N] [Module S N] (s : S) (z : N), t • s • z = s • t • z :=
    fun s z => by rw [smul_smul, smul_smul, (ht s).eq]
  -- the quotient of the kernel
  let T : K →ₗ[S] K := { toFun := fun z => t • z, map_add' := smul_add t, map_smul' := hts }
  have hT : ∀ s, φ s = 0 → ∀ y : K ⧸ LinearMap.range T, s • y = 0 := fun s hs y => by
    obtain ⟨r, rfl⟩ := (hker s).1 hs
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    rw [← Submodule.Quotient.mk_smul, mul_smul]
    exact (Submodule.Quotient.mk_eq_zero _).2 ⟨r • z, rfl⟩
  let := descend hφ hT
  have hsmul := descend_smul hφ hT
  let q : K →ₛₗ[φ] K ⧸ LinearMap.range T :=
    { toFun := Submodule.Quotient.mk
      map_add' := fun _ _ => rfl
      map_smul' := fun s z => (Submodule.Quotient.mk_smul _ _ _).trans (hsmul s _).symm }
  have hq : Function.Surjective q := Submodule.Quotient.mk_surjective _
  have hqt : ∀ y, q y = 0 ↔ ∃ z, y = t • z := fun y =>
    (Submodule.Quotient.mk_eq_zero _).trans (exists_congr fun z => eq_comm)
  have hd := hasProjectiveDimensionLT_of_semilinear hφ hker hreg n hq hqt hK h
  -- the module is a retract of this quotient
  obtain ⟨e, he⟩ := exists_lift_of_injective
    { toFun := fun z => t • z, map_add' := smul_add t, map_smul' := hts : F →ₗ[S] F } hj fun z =>
      (hjc _).1 (by simp [htV])
  replace he : ∀ z, j (e z) = t • z := he
  obtain ⟨ρ, hρ⟩ := exists_lift_of_injective (l ∘ₗ j) hι fun z => (hex _).1 (by
    rw [LinearMap.comp_apply, hl]
    exact (hjc _).2 ⟨z, rfl⟩)
  obtain ⟨r, hr⟩ := exists_factor hφ hker hq hqt (X := V)
    { toFun := ρ, map_add' := ρ.map_add, map_smul' := fun s z => by rw [hV]; exact ρ.map_smul s z }
  have key : ∀ y z, c y = c z → q (e y) = q (e z) := fun y z h => by
    obtain ⟨x, hx⟩ := (hjc (y - z)).1 (by rw [map_sub, h, sub_self])
    rw [← sub_eq_zero, ← map_sub, ← map_sub]
    refine (hqt _).2 ⟨x, hj ?_⟩
    rw [he, map_smul, hx]
  have hs : ∀ v, c (Function.surjInv hc v) = v := Function.surjInv_eq hc
  let i : V →ₗ[S'] K ⧸ LinearMap.range T :=
    { toFun := fun v => q (e (Function.surjInv hc v))
      map_add' := fun v w => by
        rw [← map_add, ← map_add]
        exact key _ _ (by rw [map_add, hs, hs, hs])
      map_smul' := fun x v => by
        obtain ⟨s, rfl⟩ := hφ x
        rw [RingHom.id_apply, ← map_smulₛₗ, ← map_smul]
        exact key _ _ (by rw [map_smul, hs, hs, hV]) }
  have hri : ∀ v, r (i v) = v := fun v => by
    refine (hr _).trans (hι ((hρ _).trans ?_))
    rw [LinearMap.comp_apply, he, map_smul, htW, hl, hs]
  exact (Retract.mk (X := ModuleCat.of S' V) (Y := ModuleCat.of S' (K ⧸ LinearMap.range T))
    (ModuleCat.ofHom i) (ModuleCat.ofHom r)
    (by ext v; exact hri v)).hasProjectiveDimensionLT (n + 1)

end Descent

/-- **Sections**: a module of projective dimension at most `n`, killed by a regular sequence of `n`
central parameters, with a deformation along each of them that is constant along those before, is
projective among the modules killed by the parameters. -/
theorem exists_section {S : Type} [Ring S] {n : ℕ} {t : Fin n → S} (ht : ∀ i s, Commute (t i) s)
    (hreg : ∀ i s, t i * s ∈ Ideal.span (t '' {j | j < i}) → s ∈ Ideal.span (t '' {j | j < i}))
    {V : Type} [AddCommGroup V] [Module S V] (hV : ∀ i (v : V), t i • v = 0)
    (hd : HasProjectiveDimensionLT (ModuleCat.of S V) (n + 1))
    (hdef : ∀ i, ∃ (W : Type) (_ : AddCommGroup W) (_ : Module S W) (ι : V →ₗ[S] W) (p : W →ₗ[S] V),
      Function.Injective ι ∧ Function.Surjective p ∧ Function.Exact ι p ∧
        (∀ w, t i • w = ι (p w)) ∧ ∀ j < i, ∀ w : W, t j • w = 0)
    {M : Type} [AddCommGroup M] [Module S M] (hM : ∀ i (y : M), t i • y = 0)
    (f : M →ₗ[S] V) (hf : Function.Surjective f) : ∃ s : V →ₗ[S] M, f ∘ₗ s = LinearMap.id := by
  induction n generalizing S V M with
  | zero =>
    have h : Projective (ModuleCat.of S V) := projective_iff_hasProjectiveDimensionLT_one.2 hd
    have : Module.Projective S V := (IsProjective.iff_projective V).2 h
    exact Module.projective_lifting_property f LinearMap.id hf
  | succ n ih =>
    have : (Ideal.span {t 0}).IsTwoSided := ⟨fun b h => by
      obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.1 h
      rw [mul_assoc, (ht 0 b).eq, ← mul_assoc]
      exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)⟩
    let φ := Ideal.Quotient.mk (Ideal.span {t 0})
    have hφ : Function.Surjective φ := Ideal.Quotient.mk_surjective
    have hker : ∀ s, φ s = 0 ↔ ∃ r, s = t 0 * r := fun s => by
      rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton']
      exact exists_congr fun r => by rw [(ht 0 r).eq, eq_comm]
    have hkill : ∀ {N : Type} [AddCommGroup N] [Module S N], (∀ y : N, t 0 • y = 0) →
        ∀ s, φ s = 0 → ∀ y : N, s • y = 0 := fun hN s hs y => by
      obtain ⟨r, rfl⟩ := (hker s).1 hs
      rw [mul_smul, hN]
    let := descend hφ (hkill (hV 0))
    let := descend hφ (hkill (hM 0))
    have hV' := descend_smul hφ (hkill (hV 0))
    have hM' := descend_smul hφ (hkill (hM 0))
    suffices H : ∃ s : V →ₗ[S ⧸ Ideal.span {t 0}] M,
        descendHom hφ hM' hV' f ∘ₗ s = LinearMap.id by
      obtain ⟨s, hs⟩ := H
      refine ⟨{ s with map_smul' := fun x v => ?_ },
        LinearMap.ext fun v => LinearMap.congr_fun hs v⟩
      rw [RingHom.id_apply, ← hM', ← hV']
      exact s.map_smul _ v
    have hspan : ∀ i : Fin n, Ideal.span ((fun i => φ (t i.succ)) '' {j | j < i}) =
        Ideal.map φ (Ideal.span (t '' {j | j < i.succ})) := fun i => by
      rw [Ideal.map_span, Set.image_image]
      refine le_antisymm (Ideal.span_mono ?_) (Ideal.span_le.2 ?_)
      · rintro _ ⟨j, hj, rfl⟩
        exact ⟨j.succ, Fin.succ_lt_succ_iff.2 hj, rfl⟩
      · rintro _ ⟨j, hj, rfl⟩
        cases j using Fin.cases with
        | zero =>
          refine SetLike.mem_coe.2 (Eq.mpr (congrArg (· ∈ _) ?_) (zero_mem _))
          exact (hker _).2 ⟨1, (mul_one _).symm⟩
        | succ j => exact Ideal.subset_span ⟨j, Fin.succ_lt_succ_iff.1 hj, rfl⟩
    refine ih (t := fun i => φ (t i.succ)) (fun i x => ?_) (fun i x hx => ?_) (fun i v => ?_) ?_
      (fun i => ?_) (fun i y => ?_) _ hf
    · obtain ⟨s, rfl⟩ := hφ x
      exact (ht i.succ s).map φ
    · obtain ⟨s, rfl⟩ := hφ x
      rw [hspan, ← map_mul] at hx
      rw [hspan]
      obtain ⟨y, hy, hys⟩ := (Ideal.mem_map_iff_of_surjective φ hφ).1 hx
      refine Ideal.mem_map_of_mem φ (hreg _ _ ?_)
      obtain ⟨r, hr⟩ := (hker (t i.succ * s - y)).1 (by rw [map_sub, hys, sub_self])
      rw [← sub_add_cancel (t i.succ * s) y, hr, (ht 0 r).eq]
      exact add_mem (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨0, i.succ_pos, rfl⟩)) hy
    · rw [hV', hV]
    · obtain ⟨W, _, _, ι, p, hι, hp, hex, hW, -⟩ := hdef 0
      have h0 : ∀ s, t 0 * s = 0 → s = 0 := fun s hs => by
        have := hreg 0 s (hs ▸ zero_mem _)
        simpa using this
      have hc := Finsupp.linearCombination_id_surjective S V
      refine hasProjectiveDimensionLT_of_cover hφ hker (ht 0) h0 n hV' hι hp hex hW
        (LinearMap.ker (Finsupp.linearCombination S (id : V → V))).injective_subtype hc
        (LinearMap.exact_subtype_ker_map _) (fun z hz => Subtype.ext ?_)
        ((LinearMap.shortExact_shortComplexKer hc).hasProjectiveDimensionLT_X₁ (n + 1)
          inferInstance hd)
      exact Finsupp.ext fun v => h0 _ (DFunLike.congr_fun (congrArg Subtype.val hz) v)
    · obtain ⟨W, _, _, ι, p, hι, hp, hex, hW, hW'⟩ := hdef i.succ
      let := descend hφ (hkill (hW' 0 i.succ_pos))
      have hs := descend_smul hφ (hkill (hW' 0 i.succ_pos))
      exact ⟨W, inferInstance, inferInstance, descendHom hφ hV' hs ι, descendHom hφ hs hV' p, hι,
        hp, hex, fun w => (hs _ w).trans (hW w),
        fun j hj w => (hs _ w).trans (hW' _ (Fin.succ_lt_succ_iff.2 hj) w)⟩
    · rw [hM', hM]

end FurtherProofs.QuiverAzumaya
