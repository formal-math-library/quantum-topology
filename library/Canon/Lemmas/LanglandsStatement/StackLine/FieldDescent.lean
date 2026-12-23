import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.ConstantFunctions
import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.RestrictField
import Canon.Lemmas.LanglandsSpectral.HK.RootLines.SemilinearLines
import Canon.Lemmas.LanglandsStatement.StackLine.MapLine

/-!
# Lines that are trivial over a field extension

Let `K` be an extension of the field `k` and let a line on a prestack in groupoids over `k` have a
generating section on the points over `K`-algebras.  If functions on these points are constants of
`K`, the line is trivial: linear forms on `K` turn the section into sections of the line, and one of
these is a multiple of it by a unit.

## Main results

* `LanglandsStatement.StackLine.nonempty_trivial_iso`: lines with a generating section.
* `LanglandsStatement.StackLine.nonempty_trivial_iso_of_restrictField`: lines that are trivial over
  `K`.
* `LanglandsStatement.StackLine.nonempty_iso_of_restrictField`: lines that are isomorphic over `K`.
-/

universe u

open CategoryTheory TensorProduct DerivedGeometry ClassicalPrestack

namespace LanglandsStatement

section Module

variable {R S M N P : Type u} [CommRing R] [CommRing S] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module S N] [AddCommGroup P] {σ : R →+* S} {i : M →ₛₗ[σ] N}
  (hi : Submodule.span S (Set.range i) = ⊤)
include hi

/-- Additive maps that agree on the multiples of a spanning image are equal. -/
theorem addMonoidHom_ext_of_span {f g : N →+ P} (h : ∀ (c : S) (x : M), f (c • i x) = g (c • i x)) :
    f = g := by
  refine AddMonoidHom.ext fun y => ?_
  have key : ∀ c : S, f (c • y) = g (c • y) := by
    induction hi.ge (Submodule.mem_top (x := y)) using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨x, rfl⟩ := hy
      exact fun c => h c x
    | zero => exact fun c => by rw [smul_zero, map_zero, map_zero]
    | add a b _ _ ha hb => exact fun c => by rw [smul_add, map_add, map_add, ha, hb]
    | smul d a _ ha => exact fun c => by rw [← mul_smul, ha]
  simpa using key 1

/-- Linear forms on an extension of algebras are functionals on extended invertible modules. -/
theorem exists_extended_functional [Module.Invertible R M] [Module.Invertible S N] {l : S →+ R}
    (hl : ∀ r c, l (σ r * c) = r * l c) :
    ∃ θ : N →+ M, ∀ (c : S) (x : M), θ (c • i x) = l c • x := by
  let _ : Algebra R S := σ.toAlgebra
  let _ : Module R N := Module.compHom N σ
  have : IsScalarTower R S N := ⟨fun r s n => by
    rw [Algebra.smul_def, mul_smul]; rfl⟩
  let i' : M →ₗ[R] N := { i with map_smul' := fun r x => i.map_smulₛₗ r x }
  let l' : S →ₗ[R] R :=
    { l with map_smul' := fun r c => (congrArg l (Algebra.smul_def r c)).trans (hl r c) }
  let b : S ⊗[R] M →ₗ[S] N := AlgebraTensorModule.lift
    { toFun := fun s => s • i'
      map_add' := fun s t => add_smul _ _ _
      map_smul' := fun s t => mul_smul _ _ _ }
  have hb (s : S) (x : M) : b (s ⊗ₜ x) = s • i x := rfl
  have hs : Function.Bijective b := Module.Invertible.bijective_of_surjective
    (LinearMap.range_eq_top.1 (top_unique (hi.ge.trans (Submodule.span_le.2 (by
      rintro _ ⟨x, rfl⟩
      exact ⟨1 ⊗ₜ x, (hb 1 x).trans (one_smul _ _)⟩)))))
  let e := LinearEquiv.ofBijective b hs
  refine ⟨((TensorProduct.lid R M).toLinearMap ∘ₗ l'.rTensor M).toAddMonoidHom.comp
    e.symm.toLinearMap.toAddMonoidHom, fun c x => ?_⟩
  have h : e.symm (c • i x) = c ⊗ₜ x := e.symm_apply_eq.2 (hb c x).symm
  change TensorProduct.lid R M (l'.rTensor M (e.symm (c • i x))) = _
  rw [h, LinearMap.rTensor_tmul, TensorProduct.lid_tmul]
  rfl

end Module

namespace StackLine

variable {k : Type u} [CommRing k] {V : ClassicalPrestack k} {L : StackLine V}

/-- **A line with a generating section is trivial.** -/
theorem nonempty_trivial_iso (t : ∀ a, L.module a)
    (ht : ∀ {a b : V.obj} (φ : a ⟶ b), L.map φ (t a) = t b)
    (hs : ∀ a, Submodule.span (V.p.obj a) {t a} = ⊤) : Nonempty ((trivial V).Iso L) := by
  have hb (a : V.obj) : Function.Bijective (LinearMap.toSpanSingleton (V.p.obj a) _ (t a)) :=
    Module.Invertible.bijective_of_surjective (LinearMap.range_eq_top.1
      ((LinearMap.range_toSpanSingleton (t a)).trans (hs a)))
  exact ⟨{ app a := LinearEquiv.ofBijective _ (hb a)
           naturality φ x := ((L.map_smul φ x (t _)).trans (congrArg _ (ht φ))).symm }⟩

end StackLine

section Extension

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {V : ClassicalPrestack k}

/-- The pushforward of a point along the extension of its algebra to `K`. -/
theorem exists_extended_point (K : Type u) [Field K] [Algebra k K] (a : V.obj) :
    ∃ (b : V.obj) (φ : a ⟶ b) (e : (V.p.obj a ⊗[k] K) ≃ₐ[k] V.p.obj b),
      ∀ r, (V.p.map φ).hom r = e (r ⊗ₜ 1) := by
  obtain ⟨b, φ, h⟩ := V.exists_lift a
    (CommAlgCat.ofHom (Algebra.TensorProduct.includeLeft : V.p.obj a →ₐ[k] V.p.obj a ⊗[k] K))
  have hb := IsHomLift.codomain_eq V.p
    (CommAlgCat.ofHom (Algebra.TensorProduct.includeLeft : V.p.obj a →ₐ[k] V.p.obj a ⊗[k] K)) φ
  refine ⟨b, φ, CommAlgCat.algEquivOfIso (eqToIso hb.symm), fun r => ?_⟩
  have h' := IsHomLift.fac' V.p
    (CommAlgCat.ofHom (Algebra.TensorProduct.includeLeft : V.p.obj a →ₐ[k] V.p.obj a ⊗[k] K)) φ
  rw [h', eqToHom_refl, Category.id_comp]
  rfl

/-- The value of a linear form on `K` on an extended algebra. -/
def extendForm (l : K →ₗ[k] k) (R : Type u) [CommRing R] [Algebra k R] : R ⊗[k] K →ₗ[R] R :=
  (AlgebraTensorModule.rid k R R).toLinearMap ∘ₗ l.baseChange R

/-- The value on a product. -/
theorem extendForm_tmul (l : K →ₗ[k] k) {R : Type u} [CommRing R] [Algebra k R] (r : R) (x : K) :
    extendForm l R (r ⊗ₜ x) = l x • r :=
  rfl

/-- The values are natural in the algebra. -/
theorem extendForm_map (l : K →ₗ[k] k) {R R' : Type u} [CommRing R] [Algebra k R] [CommRing R']
    [Algebra k R'] (f : R →ₐ[k] R') (c : R ⊗[k] K) :
    extendForm l R' (Algebra.TensorProduct.map f (.id k K) c) = f (extendForm l R c) := by
  induction c using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero, map_zero, map_zero]
  | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
  | tmul r x =>
    rw [Algebra.TensorProduct.map_tmul, extendForm_tmul, extendForm_tmul, map_smul]
    rfl

/-- Linear forms on `K` separate the elements of extended algebras. -/
theorem exists_extendForm_ne_zero {R : Type u} [CommRing R] [Algebra k R] {c : R ⊗[k] K}
    (hc : c ≠ 0) : ∃ l : K →ₗ[k] k, extendForm l R c ≠ 0 := by
  let B := Module.Basis.ofVectorSpace k K
  have key (i) (c : R ⊗[k] K) : extendForm (B.coord i) R c = (B.baseChange R).repr c i := by
    induction c using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero]; rfl
    | add a b ha hb => rw [map_add, map_add, Finsupp.add_apply, ha, hb]
    | tmul r x => rw [extendForm_tmul, Module.Basis.baseChange_repr_tmul]; rfl
  by_contra! h
  exact hc ((B.baseChange R).repr.map_eq_zero_iff.1
    (Finsupp.ext fun i => (key i c).symm.trans (h _)))

/-- **Lines that are trivial over a field extension**: a line on a prestack over `k` with a
generating section on the points over `K`-algebras is trivial if functions on these points are
constants of `K`. -/
theorem StackLine.nonempty_trivial_iso_of_extension {L : StackLine V}
    (s : ∀ a : V.obj, (K →ₐ[k] V.p.obj a) → L.module a)
    (hs : ∀ {a b : V.obj} (φ : a ⟶ b) (g : K →ₐ[k] V.p.obj a),
      L.map φ (s a g) = s b ((V.p.map φ).hom.comp g))
    (hsp : ∀ a g, Submodule.span (V.p.obj a) {s a g} = ⊤)
    (hc : ∀ f : (∀ a : V.obj, (K →ₐ[k] V.p.obj a) → V.p.obj a),
      (∀ {a b : V.obj} (φ : a ⟶ b) (g : K →ₐ[k] V.p.obj a),
        (V.p.map φ).hom (f a g) = f b ((V.p.map φ).hom.comp g)) → ∃ c : K, ∀ a g, f a g = g c) :
    Nonempty ((StackLine.trivial V).Iso L) := by
  choose b φ e he using exists_extended_point (V := V) K
  -- the constants of the extended algebras
  let g (a : V.obj) : K →ₐ[k] V.p.obj (b a) :=
    (e a).toAlgHom.comp Algebra.TensorProduct.includeRight
  -- the functionals of linear forms
  have hi (a : V.obj) : Submodule.span (V.p.obj (b a)) (Set.range (L.map (φ a))) = ⊤ :=
    L.span_range_map (φ a)
  let i (a : V.obj) : L.module a →ₛₗ[(V.p.map (φ a)).hom.toRingHom] L.module (b a) :=
    { L.map (φ a) with map_smul' := L.map_smul (φ a) }
  have hθ (l : K →ₗ[k] k) (a : V.obj) : ∃ θ : L.module (b a) →+ L.module a,
      ∀ (c : V.p.obj (b a)) (x : L.module a),
        θ (c • i a x) = extendForm l (V.p.obj a) ((e a).symm c) • x := by
    refine exists_extended_functional (i := i a) (hi a)
      (l := (extendForm l (V.p.obj a)).toAddMonoidHom.comp
        (e a).symm.toAlgHom.toRingHom.toAddMonoidHom) fun r c => ?_
    change extendForm l _ ((e a).symm ((V.p.map (φ a)).hom r * c)) =
      r * extendForm l _ ((e a).symm c)
    rw [map_mul, he, AlgEquiv.symm_apply_apply, ← smul_eq_mul r, ← _root_.map_smul,
      Algebra.smul_def]
    rfl
  choose θ hθ using hθ
  let t (l : K →ₗ[k] k) (a : V.obj) : L.module a := θ l a (s (b a) (g a))
  have ht (l : K →ₗ[k] k) {a a' : V.obj} (χ : a ⟶ a') : L.map χ (t l a) = t l a' := by
    let f : (V.p.obj a) ⊗[k] K →ₐ[k] (V.p.obj a') ⊗[k] K :=
      Algebra.TensorProduct.map (V.p.map χ).hom (.id k K)
    let h : V.p.obj (b a) ⟶ V.p.obj (b a') :=
      CommAlgCat.ofHom (((e a').toAlgHom.comp f).comp (e a).symm.toAlgHom)
    have hh (c) : h.hom (e a c) = e a' (f c) := by
      change e a' (f ((e a).symm (e a c))) = _
      rw [AlgEquiv.symm_apply_apply]
    have hφ : V.p.map (φ a) ≫ h = V.p.map (χ ≫ φ a') := by
      rw [Functor.map_comp]
      refine CommAlgCat.hom_ext (AlgHom.ext fun r => ?_)
      change h.hom ((V.p.map (φ a)).hom r) = (V.p.map (φ a')).hom ((V.p.map χ).hom r)
      rw [he, he, hh]
      exact congrArg (e a') ((Algebra.TensorProduct.map_tmul _ _ _ _).trans
        (congrArg _ (map_one _)))
    have : V.p.IsHomLift (V.p.map (φ a) ≫ h) (χ ≫ φ a') := hφ ▸ IsHomLift.map V.p (χ ≫ φ a')
    obtain ⟨χ', ⟨hχ, hχ'⟩, -⟩ :=
      (V.isStronglyCocartesian (φ a)).universal_property' h (χ ≫ φ a')
    have hp := IsHomLift.eq_of_isHomLift V.p h χ'
    have key : (θ l a').comp (L.map χ') = (L.map χ).comp (θ l a) := by
      refine addMonoidHom_ext_of_span (i := i a) (hi a) fun c x => ?_
      obtain ⟨c, rfl⟩ := (e a).surjective c
      have h₁ : L.map χ' (e a c • i a x) = e a' (f c) • i a' (L.map χ x) := by
        refine (L.map_smul χ' (e a c) _).trans ?_
        rw [← hp, hh]
        refine congrArg (e a' (f c) • ·) ?_
        exact (L.map_comp _ _ x).symm.trans ((congrArg (fun m => L.map m x) hχ').trans
          (L.map_comp _ _ x))
      rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, h₁, hθ, hθ, AlgEquiv.symm_apply_apply,
        AlgEquiv.symm_apply_apply, L.map_smul, extendForm_map]
    have hg : (V.p.map χ').hom.comp (g a) = g a' := by
      refine AlgHom.ext fun x => ?_
      rw [← hp]
      refine (hh (1 ⊗ₜ x)).trans
        (congrArg (e a') ((Algebra.TensorProduct.map_tmul _ _ _ _).trans ?_))
      rw [map_one]
      rfl
    exact (DFunLike.congr_fun key (s (b a) (g a))).symm.trans
      (congrArg (θ l a') ((hs χ' (g a)).trans (congrArg _ hg)))
  -- over `K` they are constant multiples of the given section
  have hb (a) (g : K →ₐ[k] V.p.obj a) :
      Function.Bijective (LinearMap.toSpanSingleton (V.p.obj a) (L.module a) (s a g)) :=
    Module.Invertible.bijective_of_surjective (LinearMap.range_eq_top.1
      ((LinearMap.range_toSpanSingleton (s a g)).trans (hsp a g)))
  have hconst (l : K →ₗ[k] k) : ∃ c : K, ∀ a (g : K →ₐ[k] V.p.obj a), g c • s a g = t l a := by
    choose f hf using fun a g => (hb a g).2 (t l a)
    obtain ⟨c, hc⟩ := hc f fun {a a'} χ g => (hb a' _).1 (by
      refine Eq.trans ?_ (hf a' _).symm
      rw [← ht l χ, ← hf a g]
      exact ((L.map_smul χ (f a g) (s a g)).trans (congrArg _ (hs χ g))).symm)
    exact ⟨c, fun a g => hc a g ▸ hf a g⟩
  obtain ⟨l₀, hl₀⟩ : ∃ l : K →ₗ[k] k, l 1 = 1 := by
    obtain ⟨l, hl⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap k K)
      (LinearMap.ker_eq_bot.2 (FaithfulSMul.algebraMap_injective k K))
    exact ⟨l, by simpa using LinearMap.congr_fun hl 1⟩
  have h₁ (a : V.obj) : extendForm l₀ (V.p.obj a) ((e a).symm 1) = 1 := by
    rw [map_one, Algebra.TensorProduct.one_def, extendForm_tmul, hl₀, one_smul]
  by_cases hV : ∀ a : V.obj, Subsingleton (V.p.obj a)
  · refine nonempty_trivial_iso (fun _ => 0) (fun φ => map_zero _) fun a => ?_
    have := hV a
    have := Module.subsingleton (V.p.obj a) (L.module a)
    exact Subsingleton.elim _ _
  obtain ⟨a₀, ha₀⟩ := not_forall.1 hV
  -- one of the multiples is not zero
  obtain ⟨l, c, hc, hc₀⟩ : ∃ (l : K →ₗ[k] k) (c : K),
      (∀ a (g : K →ₐ[k] V.p.obj a), g c • s a g = t l a) ∧ c ≠ 0 := by
    have hn (a) (ha : ¬ Subsingleton (V.p.obj a)) : ¬ Subsingleton (V.p.obj (b a)) := fun h => ha
      (subsingleton_of_zero_eq_one ((h₁ a).symm.trans (by
        rw [Subsingleton.elim (1 : V.p.obj (b a)) 0, map_zero, map_zero])).symm)
    let a := b a₀
    obtain ⟨u, hu⟩ := (hb (b a) ((V.p.map (φ a)).hom.comp (g a₀))).2 (s (b a) (g a))
    have hu₀ : u ≠ 0 := by
      rintro rfl
      exact hn a (hn a₀ ha₀) (subsingleton_of_zero_eq_one ((hb (b a) (g a)).1
        ((map_zero _).trans (((map_zero _).symm.trans hu).trans (one_smul _ _).symm))))
    obtain ⟨l, hl⟩ := exists_extendForm_ne_zero ((map_ne_zero_iff _ (e a).symm.injective).2 hu₀)
    obtain ⟨c, hc⟩ := hconst l
    refine ⟨l, c, hc, fun h => hl ((hb a (g a₀)).1 ?_)⟩
    have ht : t l a = extendForm l (V.p.obj a) ((e a).symm u) • s a (g a₀) := by
      rw [← hθ]
      exact congrArg (θ l a) (hu.symm.trans (congrArg (u • ·) (hs (φ a) (g a₀)).symm))
    refine (ht.symm.trans ((hc a (g a₀)).symm.trans ?_)).trans (map_zero _).symm
    rw [h, map_zero, zero_smul]
  refine nonempty_trivial_iso (t l) (ht l) fun a => top_unique fun y _ => ?_
  obtain ⟨v, hv⟩ := (hb (b a) (g a)).2 (i a y)
  have hv' : i a y = (v * g a c⁻¹) • i a (t l a) := by
    have h := (hc (b a) (g a)).trans (ht l (φ a)).symm
    refine hv.symm.trans ?_
    change v • s (b a) (g a) = (v * g a c⁻¹) • L.map (φ a) (t l a)
    rw [← h, smul_smul, mul_assoc, ← map_mul, inv_mul_cancel₀ hc₀, map_one, mul_one]
  have h := congrArg (θ l₀ a) ((one_smul (V.p.obj (b a)) (i a y)).trans hv')
  rw [hθ, hθ, h₁, one_smul] at h
  exact Submodule.mem_span_singleton.2 ⟨_, h.symm⟩

namespace StackLine

/-- **Lines that are trivial over a field extension** `K` are trivial when the functions on the base
change to `K` are constants. -/
theorem nonempty_trivial_iso_of_restrictField {M : StackLine V}
    (e : (trivial (V.restrictField K)).Iso (M.restrictField K))
    (hV : (V.restrictField K).HasConstantFunctions) : Nonempty ((trivial V).Iso M) := by
  let pt (a : V.obj) (g : K →ₐ[k] V.p.obj a) : (V.restrictField K).obj :=
    (⟨a, g⟩ : ScalarPoint K V)
  refine nonempty_trivial_iso_of_extension (K := K)
    (fun a g => (e.app (pt a g) (1 : V.p.obj a) : M.module a)) (fun {a b} φ g => ?_)
    (fun a g => ?_) fun f hf => ?_
  · let φ' : pt a g ⟶ pt b ((V.p.map φ).hom.comp g) := (⟨φ, rfl⟩ : ScalarPoint.Hom _ _)
    exact (e.naturality φ' (1 : V.p.obj a)).symm.trans
      (congrArg (e.app (pt b _)) (map_one (V.p.map φ).hom))
  · refine top_unique fun y _ => ?_
    obtain ⟨r, rfl⟩ := (e.app (pt a g)).surjective y
    refine Submodule.mem_span_singleton.2 ⟨(r : V.p.obj a), ?_⟩
    exact ((e.app (pt a g)).map_smul (r : V.p.obj a) (1 : V.p.obj a)).symm.trans
      (congrArg (fun t : V.p.obj a => e.app (pt a g) t) (mul_one (M := V.p.obj a) r))
  · obtain ⟨c, hc⟩ := hV (fun P => f (P : ScalarPoint K V).point (P : ScalarPoint K V).scalars)
      fun {P Q} (φ : (P : ScalarPoint K V) ⟶ Q) => (hf φ.hom _).trans (by rw [φ.w])
    exact ⟨c, fun a g => hc (pt a g)⟩

/-- **Lines that are isomorphic over a field extension** `K` are isomorphic when the functions on
the base change to `K` are constants. -/
theorem nonempty_iso_of_restrictField {M N : StackLine V}
    (e : (M.restrictField K).Iso (N.restrictField K))
    (hV : (V.restrictField K).HasConstantFunctions) : Nonempty (M.Iso N) := by
  have h : Nonempty ((trivial (V.restrictField K)).Iso ((M.mapLine N).restrictField K)) := by
    refine nonempty_trivial_iso
      (fun P : ScalarPoint K V => ((e.app P).toLinearMap : M.module P.point →ₗ[V.p.obj P.point]
        N.module P.point))
      (fun {P Q : ScalarPoint K V} (φ : P ⟶ Q) => extendMap_eq φ.hom (e.naturality φ))
      fun P : ScalarPoint K V => top_unique fun f _ => ?_
    let f' : M.module P.point →ₗ[V.p.obj P.point] N.module P.point := f
    let e' : M.module P.point ≃ₗ[V.p.obj P.point] N.module P.point := e.app P
    obtain ⟨r, hr⟩ := (Module.Invertible.toModuleEnd_bijective (R := V.p.obj P.point)
      (M := N.module P.point)).2 (f' ∘ₗ e'.symm.toLinearMap)
    exact Submodule.mem_span_singleton.2 ⟨r, LinearMap.ext fun x : M.module P.point =>
      (DFunLike.congr_fun hr (e' x)).trans (congrArg f' (e'.symm_apply_apply x))⟩
  exact nonempty_iso_of_mapLine (nonempty_trivial_iso_of_restrictField h.some hV).some

end StackLine

end Extension

end LanglandsStatement
