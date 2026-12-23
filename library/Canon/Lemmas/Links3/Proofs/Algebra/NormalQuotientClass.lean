import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Pointed.NormalQuotient.Class
import Canon.Lemmas.Links3.Algebra.NormalQuotientClass

/-!
# The obstruction class of a cyclic module

Let `B = A / z A` for a normal regular element `z`, and let `X` be a `B`-module with one generator.
The proofs compute the obstruction class of `X` from the map of `A` onto `X`.

## Main results

* `Published3.Links.NormalQuotientClass.extClass_comp_eq`: the obstruction class of a cyclic module.
* `Published3.Links.NormalQuotientClass.shiftClass_eq`: the class of the proofs is the official one.
* `Published3.Links.NormalQuotientClass.isShift_iff`: so are the twisted modules.
-/

noncomputable section

universe u

open CategoryTheory Abelian

namespace Published3.Links.NormalQuotientClass

variable {A B : Type u} [Ring A] [Ring B] {π : A →+* B} {z : A} {X X' : ModuleCat.{u} B}

/-- **The obstruction class of a cyclic module.** Let `g` map `B` onto `X`, with the kernel `L`, and
let `K` be the kernel of `A → B → X`. A short exact sequence `0 → X' → N → L → 0` with a compatible
map `K → N` gives the obstruction class. -/
theorem extClass_comp_eq (h : IsNormalQuotient π z) (t : X ≃+ X')
    (ht : ∀ a b, a * z = z * b → ∀ x, t (π b • x) = π a • t x) {g : B →ₗ[B] X}
    (hg : Function.Surjective g) {N : ModuleCat.{u} B} {i : X' ⟶ N}
    {s : N ⟶ ModuleCat.of B (LinearMap.ker g)} {w : i ≫ s = 0}
    (hS : (ShortComplex.mk i s w).ShortExact)
    (ν : LinearMap.ker (g.comp π.toSemilinearMap) →ₛₗ[π] N)
    (hi : ∀ (a : A) (x : LinearMap.ker (g.comp π.toSemilinearMap)), x.1 = z * a →
      i (t (g (π a))) = ν x) (hs : ∀ x, (s (ν x)).1 = π x.1) :
    (LinearMap.shortExact_shortComplexKer hg).extClass.comp hS.extClass rfl =
      h.obstructionClass t ht := by
  have hp : Function.Surjective (g.comp π.toSemilinearMap) := hg.comp h.surjective
  have hP (x : A) (hx : z • x = 0) : x = 0 := h.regular (hx.trans (mul_zero z).symm)
  rw [← h.presentationClass_eq hp t ht hP]
  let ε : ExtendScalars π A →ₗ[B] B := ExtendScalars.lift π π.toAddMonoidHom (map_mul π)
  have hε (x : ExtendScalars π A) :
      g (ε x) = IsNormalQuotient.base (g.comp π.toSemilinearMap) x := by
    refine LinearMap.congr_fun (f := g ∘ₗ ε) (ExtendScalars.hom_ext π fun a => ?_) x
    exact (congrArg g (ExtendScalars.lift_mk π _ _ a)).trans
      (IsNormalQuotient.base_mk (g.comp π.toSemilinearMap) a).symm
  let φ₂ : (IsNormalQuotient.base (g.comp π.toSemilinearMap)).shortComplexKer ⟶
      g.shortComplexKer :=
    { τ₁ := ModuleCat.ofHom (ε.restrict fun x hx => (hε x).trans hx)
      τ₂ := ModuleCat.ofHom ε
      τ₃ := 𝟙 X
      comm₁₂ := rfl
      comm₂₃ := ModuleCat.hom_ext (LinearMap.ext hε) }
  let φ₁ : h.kerSequence hp t ht ⟶ ShortComplex.mk i s w :=
    { τ₁ := 𝟙 X'
      τ₂ := ModuleCat.ofHom (ExtendScalars.lift π ν.toAddMonoidHom ν.map_smulₛₗ)
      τ₃ := φ₂.τ₁
      comm₁₂ := ModuleCat.hom_ext <| LinearMap.ext fun x : X' => by
        have h1 := hi (Function.surjInv hp (t.symm x)) ⟨_, h.smul_mem_ker _⟩ rfl
        have h2 : g (π (Function.surjInv hp (t.symm x))) = t.symm x := Function.surjInv_eq hp _
        rw [h2, t.apply_symm_apply] at h1
        exact h1.trans (ExtendScalars.lift_mk π ν.toAddMonoidHom ν.map_smulₛₗ _).symm
      comm₂₃ := ModuleCat.hom_ext <| ExtendScalars.hom_ext π fun k => Subtype.ext <| by
        have h1 := (congrArg (fun y => (s y).1)
          (ExtendScalars.lift_mk π ν.toAddMonoidHom ν.map_smulₛₗ k)).trans (hs k)
        exact h1.trans (ExtendScalars.lift_mk π π.toAddMonoidHom (map_mul π) k.1).symm }
  have h1 := (IsNormalQuotient.shortExact_base hp).extClass_naturality
    (LinearMap.shortExact_shortComplexKer hg) φ₂
  have h2 := (h.shortExact_kerSequence hp t ht hP).extClass_naturality hS φ₁
  have h3 := (Ext.comp_mk₀_id (h.shortExact_kerSequence hp t ht hP).extClass).symm.trans h2
  have h4 := h1.trans (Ext.mk₀_id_comp (LinearMap.shortExact_shortComplexKer hg).extClass)
  refine Eq.symm ((congrArg (Ext.comp _ · rfl) h3).trans ?_)
  refine (Ext.comp_assoc_of_second_deg_zero _ _ _ _).symm.trans ?_
  exact congrArg (Ext.comp · _ rfl) h4

open GarsideBaxter.FiniteGeneration

/-- The quotients of the proofs are official ones if every right multiple of the element is also a
left multiple. -/
theorem isNormalQuotient_iff :
    IsNormalQuotient π z ↔ Pointed.IsNormalQuotient π z ∧ ∀ b, ∃ a, a * z = z * b := by
  constructor
  · exact fun h => ⟨⟨h.surjective, fun a ha => h.regular (ha.trans (mul_zero z).symm),
      fun a => (h.mem_ker_iff a).trans (exists_congr fun _ => eq_comm)⟩,
      fun b => h.isNormalElement.subset ⟨b, rfl⟩⟩
  · rintro ⟨h, hb⟩
    exact ⟨h.surjective, Set.Subset.antisymm (Set.range_subset_iff.2 hb)
      (Set.range_subset_iff.2 fun a => (h.exists_mul_eq a).imp fun _ => Eq.symm),
      isLeftRegular_iff_right_eq_zero_of_mul.2 h.regular,
      fun a => (h.ker_iff a).trans (exists_congr fun _ => eq_comm)⟩

variable (h : Pointed.IsNormalQuotient π z) {g : ModuleCat.of B B ⟶ X} {g' : ModuleCat.of B B ⟶ X'}

/-- The twist on the multiples of the generators. -/
theorem twist_apply {t : X ≃+ X'} (ht : ∀ a b, a * z = z * b → ∀ x, t (π b • x) = π a • t x)
    (h1 : t (g (1 : B)) = g' (1 : B)) {a b : A} (hab : a * z = z * b) : t (g (π b)) = g' (π a) := by
  have hg (c : B) : g c = c • g (1 : B) := by
    rw [← map_smul, smul_eq_mul, mul_one]
  have hg' (c : B) : g' c = c • g' (1 : B) := by
    rw [← map_smul, smul_eq_mul, mul_one]
  rw [hg, hg', ht a b hab, h1]

variable [Epi g] [Epi g']

/-- **The twisted modules agree.** Two cyclic modules are twisted in the sense of the proofs exactly
if there is an official twist that takes the one generator to the other. -/
theorem isShift_iff : Pointed.IsNormalQuotient.IsShift g g' h ↔ IsNormalQuotient π z ∧
    ∃ t : X ≃+ X', (∀ a b, a * z = z * b → ∀ x, t (π b • x) = π a • t x) ∧
      t (g (1 : B)) = g' (1 : B) := by
  constructor
  · intro hs
    have hg : ∀ x, ∃ a, g (π a) = x :=
      ((ModuleCat.epi_iff_surjective g).1 inferInstance).comp h.surjective
    have hg' : ∀ x, ∃ a, g' (π a) = x :=
      ((ModuleCat.epi_iff_surjective g').1 inferInstance).comp h.surjective
    choose b hb using hg
    choose a ha using hs.exists_eq_mul
    have key {c d : A} (hcd : c * z = z * d) : g' (π (a (b (g (π d))))) = g' (π c) := by
      rw [← sub_eq_zero, ← map_sub, ← map_sub, hs.eq_zero_iff _ (b (g (π d)) - d)
        (by rw [sub_mul, mul_sub, ha, hcd]), map_sub, map_sub, sub_eq_zero]
      exact hb _
    let f : X →+ X' := AddMonoidHom.mk' (fun x => g' (π (a (b x)))) fun x y => by
      have hxy := key (show (a (b x) + a (b y)) * z = z * (b x + b y) by
        rw [add_mul, mul_add, ha, ha])
      rwa [map_add, map_add, hb, hb, map_add, map_add] at hxy
    refine ⟨isNormalQuotient_iff.2 ⟨h, hs.exists_eq_mul⟩, AddEquiv.ofBijective f ⟨?_, fun y => ?_⟩,
      fun c d hcd x => ?_, ?_⟩
    · exact (injective_iff_map_eq_zero f).2 fun x hx =>
        (hb x).symm.trans ((hs.eq_zero_iff _ _ (ha _)).1 hx)
    · obtain ⟨c, rfl⟩ := hg' y
      obtain ⟨d, hd⟩ := h.exists_mul_eq c
      exact ⟨g (π d), key hd⟩
    · have hx : π d • x = g (π (d * b x)) := by
        rw [map_mul, ← smul_eq_mul, map_smul, hb]
      have hc := key (show c * a (b x) * z = z * (d * b x) by
        rw [mul_assoc, ha, ← mul_assoc, hcd, mul_assoc])
      rw [← hx, map_mul, ← smul_eq_mul, map_smul] at hc
      exact hc
    · have h1 := key (show (1 : A) * z = z * 1 by rw [one_mul, mul_one])
      rwa [map_one] at h1
  · rintro ⟨h', t, ht, h1⟩
    exact ⟨(isNormalQuotient_iff.1 h').2, fun a b hab => by
      rw [← twist_apply ht h1 hab, map_eq_zero_iff t t.injective]⟩

/-- **The classes agree.** -/
theorem shiftClass_eq (hs : Pointed.IsNormalQuotient.IsShift g g' h) (h' : IsNormalQuotient π z)
    (t : X ≃+ X') (ht : ∀ a b, a * z = z * b → ∀ x, t (π b • x) = π a • t x)
    (h1 : t (g (1 : B)) = g' (1 : B)) : h.shiftClass hs = h'.obstructionClass t ht := by
  refine extClass_comp_eq h' t ht ((ModuleCat.epi_iff_surjective g).1 inferInstance)
    (h.shortExact_kerSequence hs)
    { toFun := fun x => h.toReduced (h.coverKer g) x
      map_add' := map_add (h.toReduced (h.coverKer g)).hom
      map_smul' := map_smul (h.toReduced (h.coverKer g)).hom } (fun a x hx => ?_) fun x => rfl
  obtain ⟨c, hc⟩ := hs.exists_eq_mul a
  rw [twist_apply ht h1 hc]
  refine (h.inflate_apply hs _).trans ((h.elementClass_map g c).trans ?_)
  exact congrArg (h.toReduced (h.coverKer g)) (Subtype.ext (hc.trans hx.symm))

end Published3.Links.NormalQuotientClass
