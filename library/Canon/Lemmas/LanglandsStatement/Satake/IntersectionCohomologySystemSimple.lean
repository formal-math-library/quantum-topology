/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.CategoryTheory.StableSystem.Extend
import Canon.Lemmas.ClassicalLanglands.DModule.HolonomicSerre
import Canon.Lemmas.ClassicalLanglands.SixOperations.HolonomicClosure
import Canon.Lemmas.LanglandsStatement.Satake.IntersectionCohomologySystemExistence
import Canon.Lemmas.LanglandsStatement.Satake.SimpleObjects
import Canon.Lemmas.SatakeCategory.IntermediateExtensionIso

/-!
# The objects `IC_l` of the Satake category are simple and differ

Two objects `IC_l` and `IC_m` have isomorphic members from some level on exactly when `l = m`,
and isomorphic members at one level give isomorphic systems. A non-zero map to `IC_l` is onto at
each high level, the member there being simple; as the simple submodules of the source are
intersection cohomology modules, a kernel at a level contains the member of some object `IC_ν`,
which then maps to the source and to zero in `IC_l`, so a monomorphism is an isomorphism. In the same way a simple object receives a non-zero map from some `IC_ν`, which is an
isomorphism, both being simple.

## Main results

* `MatrixRealisation.nonempty_iso_intersectionCohomologySystem_iff`
* `MatrixRealisation.simple_intersectionCohomologySystem`
* `MatrixRealisation.exists_isIntersectionCohomologySystem_of_simple`: a simple object is some
  `IC_ν`.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry DerivedGeometry ClassicalLanglands

namespace LanglandsStatement.MatrixRealisation

attribute [local instance] smooth_latticeAmbient

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] (hG : HopfAlgebra.IsReductive k H)
  (P : HopfAlgebra.BorelTorus k H X) (ρ : MatrixRealisation k H) {l m : X →+ ℤ}
  {A B : ρ.SatakeCategory P}

include hG

/-- **Two objects `IC_l` and `IC_m` are isomorphic exactly when `l = m`.** -/
theorem nonempty_iso_intersectionCohomologySystem_iff (hl : P.IsDominant l) (hm : P.IsDominant m)
    (hA : ρ.IsIntersectionCohomologySystem P l A)
    (hB : ρ.IsIntersectionCohomologySystem P m B) : Nonempty (A ≅ B) ↔ l = m := by
  obtain ⟨a, hA⟩ := hA
  obtain ⟨b, hB⟩ := hB
  constructor
  · rintro ⟨e⟩
    obtain ⟨c, hc⟩ := StableSystemCat.exists_iso_of_iso ((ObjectProperty.ι _).mapIso e)
    obtain ⟨i⟩ := hc (a + b + c) (by omega)
    exact IsIntersectionCohomology.eq_of_iso hG P ρ hl hm (hA _ (by omega)) (hB _ (by omega)) i
  · rintro rfl
    let N := a + b + StableSystem.start A.obj + StableSystem.start B.obj
    obtain ⟨i⟩ := IsIntersectionCohomology.nonempty_iso hG P ρ hl (hA N (by omega))
      (hB N (by omega))
    obtain ⟨e⟩ := StableSystemCat.nonempty_iso_of_iso (R := k) (A := A.obj) (B := B.obj) (n := N)
      (by omega) (by omega) i
    exact ⟨(ρ.IsSatakeSystem P).isoMk e⟩

/-- A non-zero submodule of a member of an object receives a non-zero map from some `IC_ν`,
as its simple submodules are intersection cohomology modules. -/
theorem exists_intersectionCohomologySystem_hom {N : ℕ} (hBs : StableSystem.start B.obj ≤ N)
    (hBN : ρ.IsSatakeModule P N (StableSystem.obj B.obj N))
    {K : DModule (ρ.latticeAmbient N k)} (hK : ¬ IsZero K)
    (i : K.obj ⟶ StableSystem.obj B.obj N) [Mono i] :
    ∃ (ν : X →+ ℤ) (C : ρ.SatakeCategory P)
      (ψ : StableSystem.compatibleFamilies k C.obj B.obj),
      P.IsDominant ν ∧ ρ.IsIntersectionCohomologySystem P ν C ∧ StableSystem.start C.obj ≤ N ∧
        StableSystem.CompatibleFrom C.obj B.obj N ψ.1 ∧
        StableSystemCat.germ (R := k) (A := C.obj) (B := B.obj) ψ ≠ 0 ∧
        ∃ t, ψ.1 N = t ≫ i := by
  have := ρ.isProper_latticeAmbient N k
  have : CompactSpace (ρ.latticeAmbient N k).left :=
    QuasiCompact.compactSpace_of_compactSpace (ρ.latticeAmbient N k).hom
  have hKhol : IsHolonomicDModule K.obj := hBN.1.of_mono i K.property
  have : IsArtinianObject K := hKhol.hasFiniteLengthDModule.choose_spec.2
  let T := simpleSubobject hK
  let t : T ⟶ K := simpleSubobjectArrow hK
  have : Mono t.hom := inferInstanceAs (Mono ((isQuasicoherentDModule _).ι.map t))
  have hmono : Mono (t.hom ≫ i) := mono_comp _ _
  obtain ⟨ν, hν, hT⟩ := ρ.exists_isIntersectionCohomology_of_mono hG P (t.hom ≫ i) hBN
    ⟨T.property, inferInstanceAs (Simple T)⟩
  obtain ⟨C, hCs, hC⟩ := ρ.exists_isIntersectionCohomology_stableFrom hG P hν hT.1
  obtain ⟨e⟩ := IsIntersectionCohomology.nonempty_iso hG P ρ hν (hC N le_rfl) hT
  obtain ⟨ψ, hψ, hψc⟩ := StableSystemCat.exists_germ_extend (R := k) (A := C.obj) (B := B.obj)
    hCs hBs (e.hom ≫ t.hom ≫ i)
  refine ⟨ν, C, ψ, hν, ⟨N, hC⟩, hCs, hψc, ?_, e.hom ≫ t.hom, by rw [hψ, Category.assoc]⟩
  have : ∀ n, (ClassicalLanglands.pushforwardDModule (ρ.ambientInclusion n k)).Faithful :=
    fun n => ⟨fun {X Y} _ _ h' => by
      have := ρ.isClosedImmersion_ambientInclusion n k
      exact (bijective_map_pushforwardDModule _ X Y).1 h'⟩
  refine StableSystemCat.germ_ne_zero hCs hBs hψc fun h' => ?_
  rw [hψ] at h'
  have ht : t.hom = 0 := zero_of_comp_mono i ((cancel_epi e.hom).1 (h'.trans comp_zero.symm))
  exact Simple.not_isZero T ((IsZero.iff_id_eq_zero T).2 (ObjectProperty.hom_ext _
    ((cancel_mono t.hom).1 (by rw [ht, comp_zero, comp_zero]))))

/-- **An object `IC_l` is simple.** -/
theorem simple_intersectionCohomologySystem (hl : P.IsDominant l)
    (hA : ρ.IsIntersectionCohomologySystem P l A) : Simple A := by
  obtain ⟨a, hA⟩ := hA
  have hne : ∀ n, a ≤ n → ¬ IsZero (StableSystem.obj A.obj n) := fun n hn h => by
    obtain ⟨hq, hs⟩ := IsIntersectionCohomology.isSimpleDModule hG P ρ hl (hA n hn)
    exact Simple.not_isZero _ ((IsZero.iff_id_eq_zero (⟨_, hq⟩ : DModule _)).2
      (ObjectProperty.hom_ext _ ((IsZero.iff_id_eq_zero _).1 h)))
  have hA0 : ¬ IsZero A := fun h => by
    obtain ⟨c, hc⟩ := StableSystemCat.germ_hom_eq_zero_iff.1
      (show StableSystemCat.germ (R := k) (A := A.obj) (B := A.obj)
        ⟨fun _ => 𝟙 _, 0, fun _ _ _ _ => by simp⟩ = 0 from
        congrArg (fun f => f.hom) ((IsZero.iff_id_eq_zero A).1 h))
    exact hne (a + c) (by omega) ((IsZero.iff_id_eq_zero _).2 (hc _ (by omega)))
  refine ⟨fun {B} f _ => ⟨fun _ h => hA0 ?_, fun h => ?_⟩⟩
  · exact (IsZero.iff_id_eq_zero A).2 ((IsIso.inv_hom_id f).symm.trans
      ((congrArg (inv f ≫ ·) h).trans comp_zero))
  obtain ⟨⟨φ, c, hφ⟩, hgerm⟩ := StableSystemCat.exists_germ_eq f.hom
  obtain ⟨b, hB⟩ := B.property
  have h0 : StableSystemCat.germ (R := k) ⟨φ, c, hφ⟩ ≠ 0 := fun h' =>
    h (ObjectProperty.hom_ext _ (hgerm.symm.trans h'))
  rw [Ne, StableSystemCat.germ_hom_eq_zero_iff, not_exists] at h0
  obtain ⟨N, hN, hfN⟩ : ∃ N, a + b + c + StableSystem.start A.obj + StableSystem.start B.obj ≤ N ∧
      φ N ≠ 0 := by
    by_contra hall
    exact h0 _ fun n hn => by_contra fun hn' => hall ⟨n, hn, hn'⟩
  have hcN : StableSystem.CompatibleFrom B.obj A.obj N φ := fun i hi => hφ i (by omega)
  obtain ⟨hqA, hsA⟩ := IsIntersectionCohomology.isSimpleDModule hG P ρ hl (hA N (by omega))
  have hBN : ρ.IsSatakeModule P N (StableSystem.obj B.obj N) := hB N (by omega)
  let K : DModule (ρ.latticeAmbient N k) :=
    ⟨kernel (φ N), isQuasicoherentDModule_kernel (φ N) hBN.1.1.1 hqA⟩
  have hK : IsZero K := by
    by_contra hK
    obtain ⟨ν, C, ψ, -, -, hCs, hψc, hψ0, t, hψ⟩ :=
      ρ.exists_intersectionCohomologySystem_hom hG P (B := B) (by omega) hBN hK
        (kernel.ι (φ N))
    let g : C ⟶ B := ObjectProperty.homMk (StableSystemCat.germ ψ)
    have hg : g ≫ f = 0 := ObjectProperty.hom_ext _ <| by
      change StableSystemCat.germ ψ ≫ f.hom = 0
      rw [← hgerm, StableSystemCat.germ_comp_germ]
      refine StableSystemCat.germ_eq_of_eq (g := 0) hCs (by omega)
        (StableSystemCat.compatibleFrom_comp (by omega) hψc hcN) (fun i _ _ _ => by simp) ?_
      change ψ.1 N ≫ φ N = 0
      rw [hψ, Category.assoc, kernel.condition, comp_zero]
    exact hψ0 (congrArg (fun q => q.hom) (zero_of_comp_mono f hg))
  have : Mono (φ N) := Preadditive.mono_of_kernel_zero
    (((isQuasicoherentDModule _).ι.map_isZero hK).eq_of_src _ _)
  let φ' : (⟨_, hBN.1.1.1⟩ : DModule (ρ.latticeAmbient N k)) ⟶ ⟨_, hqA⟩ :=
    ObjectProperty.homMk (φ N)
  have : Mono φ'.hom := inferInstanceAs (Mono (φ N))
  have : Mono φ' := (isQuasicoherentDModule _).ι.mono_of_mono_map this
  have : IsIso φ' := isIso_of_mono_of_nonzero fun h' => hfN (congrArg (fun q => q.hom) h')
  have : IsIso (φ N) := inferInstanceAs (IsIso ((isQuasicoherentDModule _).ι.map φ'))
  have hiso : IsIso (StableSystemCat.germ (R := k) (A := B.obj) (B := A.obj) ⟨φ, c, hφ⟩) :=
    StableSystemCat.isIso_germ (n := N) (by omega) (by omega) hcN
  rw [hgerm] at hiso
  have : IsIso ((ObjectProperty.ι (ρ.IsSatakeSystem P)).map f) := hiso
  exact isIso_of_fully_faithful (ObjectProperty.ι (ρ.IsSatakeSystem P)) f

/-- **A simple object is some `IC_ν`.** -/
theorem exists_isIntersectionCohomologySystem_of_simple (A : ρ.SatakeCategory P) [Simple A] :
    ∃ ν, P.IsDominant ν ∧ ρ.IsIntersectionCohomologySystem P ν A := by
  obtain ⟨b, hb⟩ := A.property
  obtain ⟨N, hN, hne⟩ : ∃ N, b + StableSystem.start A.obj ≤ N ∧
      ¬ IsZero (StableSystem.obj A.obj N) := by
    by_contra hall
    refine Simple.not_isZero A ((IsZero.iff_id_eq_zero A).2 (ObjectProperty.hom_ext _ ?_))
    refine (StableSystemCat.germ_hom_eq_zero_iff (R := k) (A := A.obj) (B := A.obj)
      (f := ⟨fun _ => 𝟙 _, 0, fun _ _ _ _ => by simp⟩)).2
      ⟨b + StableSystem.start A.obj, fun n hn => ?_⟩
    exact (IsZero.iff_id_eq_zero _).1 (by_contra fun h => hall ⟨n, hn, h⟩)
  have hAN : ρ.IsSatakeModule P N (StableSystem.obj A.obj N) := hb N (by omega)
  let K : DModule (ρ.latticeAmbient N k) := ⟨_, hAN.1.1.1⟩
  have hK : ¬ IsZero K := fun h => hne ((isQuasicoherentDModule _).ι.map_isZero h)
  obtain ⟨ν, C, ψ, hν, hC, hCs, hψc, hψ0, -⟩ :=
    ρ.exists_intersectionCohomologySystem_hom hG P (B := A) (by omega) hAN hK (𝟙 K.obj)
  have := ρ.simple_intersectionCohomologySystem hG P hν hC
  let g : C ⟶ A := ObjectProperty.homMk (StableSystemCat.germ ψ)
  obtain ⟨c, hc⟩ := hC
  have hmono : ∀ n, N + c ≤ n → Mono (ψ.1 n) := fun n hn => by
    obtain ⟨hq, _⟩ := IsIntersectionCohomology.isSimpleDModule hG P ρ hν (hc n (by omega))
    let ψ' : (⟨_, hq⟩ : DModule (ρ.latticeAmbient n k)) ⟶ ⟨_, (hb n (by omega)).1.1.1⟩ :=
      ObjectProperty.homMk (ψ.1 n)
    have hne : ψ' ≠ 0 := fun h => hψ0 ((StableSystemCat.germ_eq_of_eq (n := n) (g := 0) (by omega)
      (by omega) (fun i hi => hψc i (by omega)) (fun _ _ _ _ => by simp)
      (congrArg (fun q => q.hom) h)).trans rfl)
    have : Mono ψ' := mono_of_nonzero_from_simple hne
    exact inferInstanceAs (Mono ((isQuasicoherentDModule _).ι.map ψ'))
  have : Mono g := Preadditive.mono_of_cancel_zero g fun {D} h hh => by
    obtain ⟨⟨η, d, hη⟩, hη'⟩ := StableSystemCat.exists_germ_eq h.hom
    have h0 : StableSystemCat.germ (R := k) ⟨η, d, hη⟩ ≫ StableSystemCat.germ ψ = 0 := by
      rw [hη']
      exact congrArg (fun q => q.hom) hh
    rw [StableSystemCat.germ_comp_germ, StableSystemCat.germ_hom_eq_zero_iff] at h0
    obtain ⟨e, he⟩ := h0
    refine ObjectProperty.hom_ext _ (hη'.symm.trans (StableSystemCat.germ_hom_eq_zero_iff.2
      ⟨N + c + e, fun n hn => ?_⟩))
    have := hmono n (by omega)
    exact zero_of_comp_mono (ψ.1 n) (he n (by omega))
  have : IsIso g := isIso_of_mono_of_nonzero fun h => hψ0 (congrArg (fun q => q.hom) h)
  obtain ⟨m, hm⟩ := StableSystemCat.exists_iso_of_iso ((ObjectProperty.ι _).mapIso (asIso g))
  exact ⟨ν, hν, c + m, fun n hn =>
    ⟨(hc n (by omega)).1, (hc n (by omega)).2.of_iso (hm n (by omega)).some⟩⟩

end LanglandsStatement.MatrixRealisation

end
