import Canon.Lemmas.ClassicalLanglands.BunG.Frames.Vanishing
import Canon.Lemmas.FurtherProofs.BundleQuotient.FrameBaseChange
import Canon.Lemmas.FurtherProofs.BundleQuotient.FrameBlocks
import Canon.Lemmas.Tame.Laurent

/-!
# Frames on a line of bundles

A family of bundles over the affine line has one frame with an invertible determinant on an open
part of the line that contains every point whose member has such a frame: the first cohomology
vanishes on an open part, and there the sections are free, block by block, since the localisations
of the polynomials are principal ideal domains.

## Main results

* `ClassicalLanglands.BunG.TwoChartTorsor.exists_ideal_surjective_cech`: the locus without first
  cohomology is open.
* `BundleQuotient.Setting.exists_isThetaFrame_away`: one frame on an open part of the line.
-/

noncomputable section

open Polynomial TensorProduct
open HopfAlgebra (AffineTorsor)
open ClassicalLanglands.Picard (TwoChartCurve)
open ClassicalLanglands.BunG (TwoChartTorsor)

universe u

namespace BundleQuotient

/-- A finite module that vanishes at a point with values in a field is killed by a parameter that
does not vanish there. -/
theorem exists_algebraMap_ne_zero_forall_smul_eq_zero {R K M : Type*} [CommRing R]
    [Field K] [Algebra R K] [AddCommGroup M] [Module R M] [Module.Finite R M]
    (h : Subsingleton (K ⊗[R] M)) : ∃ g, algebraMap R K g ≠ 0 ∧ ∀ x : M, g • x = 0 := by
  let p := RingHom.ker (algebraMap R K)
  have hp : p.IsPrime := RingHom.ker_isPrime _
  let φ : p.ResidueField →+* K := Ideal.ResidueField.lift p (algebraMap R K) le_rfl fun x hx ↦
    (isUnit_iff_ne_zero.2 hx :)
  let := φ.toAlgebra
  have : IsScalarTower R p.ResidueField K := IsScalarTower.of_algebraMap_eq fun r ↦
    (Ideal.ResidueField.lift_algebraMap _ _ _ _ _).symm
  have h1 : Subsingleton (K ⊗[p.ResidueField] (p.ResidueField ⊗[R] M)) :=
    (AlgebraTensorModule.cancelBaseChange R p.ResidueField K K M).toEquiv.subsingleton
  obtain ⟨g, hg, h2⟩ := Module.exists_notMem_forall_smul_eq_zero ⟨p, hp⟩
    (Module.FaithfullyFlat.lTensor_reflects_triviality p.ResidueField K (p.ResidueField ⊗[R] M))
  exact ⟨g, hg, h2⟩

end BundleQuotient

namespace ClassicalLanglands.BunG.TwoChartTorsor

attribute [local instance] AffineTorsor.rowsModule

variable {k H R : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing R] [Algebra k R]
  {C : TwoChartCurve k} {n : ℕ} {c : Fin n → Fin n → H}

/-- The parameters that kill the first cohomology of a family: where one of them is invertible the
first cohomology vanishes, and at every point without first cohomology one of them is not zero. -/
theorem exists_ideal_surjective_cech (hc : FDComod.IsComatrix (k := k) c)
    (T : TwoChartTorsor H C R) (m : ℤ) :
    ∃ I : Ideal R, (∀ g ∈ I, ∀ (R' : Type u) [CommRing R'] [Algebra k R'] (f : R →ₐ[k] R')
      (T' : TwoChartTorsor H C R'), Hom f T T' → IsUnit (f g) →
        Function.Surjective (T'.cech c m)) ∧
      ∀ (K : Type u) [Field K] [Algebra k K] (f : R →ₐ[k] K) (T' : TwoChartTorsor H C K),
        Hom f T T' → Function.Surjective (T'.cech c m) → ∃ g ∈ I, f g ≠ 0 := by
  let D := T.cechBase c m
  let Q := T.P.rows c ⧸ LinearMap.range D
  have : Module.Finite R Q := by
    obtain ⟨N, ψ, hψ⟩ := T.exists_surjective_coprod hc m
    refine Module.Finite.of_surjective ((LinearMap.range D).mkQ ∘ₗ ψ) fun q ↦ ?_
    obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ q
    obtain ⟨⟨x, w⟩, rfl⟩ := hψ y
    exact ⟨w, (Submodule.Quotient.eq _).2 ⟨-x, by simp [D]⟩⟩
  refine ⟨Module.annihilator R Q, fun g hg R' _ _ f T' h hunit ↦
    T'.surjective_cechBase_iff.1 fun y ↦ ?_, fun K _ _ f T' h hs ↦ ?_⟩
  · let : Algebra R R' := f.toRingHom.toAlgebra
    have : IsScalarTower k R R' := IsScalarTower.of_algHom f
    obtain ⟨e, e', -, he⟩ :=
      Hom.exists_cechEquiv (m := m) (h : Hom (IsScalarTower.toAlgHom k R R') T T') hc
    obtain ⟨x, hx⟩ := D.surjective_baseChange_of_isUnit
      (fun v ↦ (Submodule.Quotient.mk_eq_zero _).1
        ((Submodule.Quotient.mk_smul _ _ _).trans (Module.mem_annihilator.1 hg _))) hunit
      (e'.symm y)
    exact ⟨e x, (he x).trans (by rw [hx, e'.apply_symm_apply])⟩
  · let : Algebra R K := f.toRingHom.toAlgebra
    have : IsScalarTower k R K := IsScalarTower.of_algHom f
    obtain ⟨e, e', -, he⟩ :=
      Hom.exists_cechEquiv (m := m) (h : Hom (IsScalarTower.toAlgHom k R K) T T') hc
    have hsurj : Function.Surjective (D.baseChange K) := fun y ↦ by
      obtain ⟨x, hx⟩ := T'.surjective_cechBase_iff.2 hs (e' y)
      exact ⟨e.symm x, e'.injective (by rw [← he, e.apply_symm_apply, hx])⟩
    have hQ : Subsingleton (K ⊗[R] Q) := by
      refine subsingleton_of_forall_eq 0 fun z ↦ ?_
      obtain ⟨y, rfl⟩ := LinearMap.lTensor_surjective K
        (Submodule.mkQ_surjective (LinearMap.range D)) z
      obtain ⟨x, rfl⟩ := hsurj y
      rw [LinearMap.baseChange_eq_ltensor, ← LinearMap.lTensor_comp_apply,
        LinearMap.range_mkQ_comp, LinearMap.lTensor_zero, LinearMap.zero_apply]
    obtain ⟨g, hg, h0⟩ := BundleQuotient.exists_algebraMap_ne_zero_forall_smul_eq_zero hQ
    exact ⟨g, Module.mem_annihilator.2 h0, hg⟩

end ClassicalLanglands.BunG.TwoChartTorsor

namespace BundleQuotient.Setting

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {C : TwoChartCurve k}
  (D : Setting C H)

/-- Over the zero ring all sections are frames with an invertible determinant. -/
theorem isThetaFrame_of_subsingleton {R : Type u} [CommRing R] [Algebra k R] [Subsingleton R]
    (l : Fin (D.r * D.e) → Fin D.r → k) (T : TwoChartTorsor H C R)
    (v : Fin D.a → T.P₀.rows D.c × T.P₁.rows D.c) : D.IsThetaFrame l T v := by
  have key : ∀ (A : Type u) [CommRing A] [Algebra k A] (P : AffineTorsor k H (R ⊗[k] A)),
      Subsingleton P := fun A _ _ P ↦
    have : Subsingleton (R ⊗[k] A) :=
      (Algebra.TensorProduct.includeLeftRingHom (R := k) (A := R) (B := A)).codomain_trivial
    (algebraMap (R ⊗[k] A) P).codomain_trivial
  have h₀ := key _ T.P₀
  have h₁ := key _ T.P₁
  have h := key _ T.P
  exact ⟨fun y ↦ ⟨0, Subsingleton.elim _ _⟩, ⟨fun i ↦ Subsingleton.elim _ _, fun x _ ↦
    ⟨0, Subsingleton.elim _ _, fun _ _ ↦ Subsingleton.elim _ _⟩⟩, fun _ _ _ ↦ Subsingleton.elim _ _,
    fun _ _ _ ↦ Subsingleton.elim _ _, fun _ _ _ ↦ isUnit_of_subsingleton _⟩

/-- The part of a line without first cohomology. -/
theorem exists_surjective_away (F : TwoChartTorsor H C k[X]) :
    ∃ (p : k[X]) (F' : TwoChartTorsor H C (Localization.Away p)),
      Nonempty (TwoChartTorsor.Hom (IsScalarTower.toAlgHom k k[X] (Localization.Away p)) F F') ∧
      Function.Surjective (F'.cech D.c (D.m - 1)) ∧ ∀ (s : k) (T : TwoChartTorsor H C k),
        Nonempty (TwoChartTorsor.Hom (aeval s) F T) → Function.Surjective (T.cech D.c (D.m - 1)) →
          aeval s p ≠ 0 ∧ ∃ χ : Localization.Away p →ₐ[k] k,
            (∀ f, χ (algebraMap k[X] _ f) = aeval s f) ∧ Nonempty (TwoChartTorsor.Hom χ F' T) := by
  obtain ⟨I, hI, hI'⟩ := F.exists_ideal_surjective_cech D.isComatrix (D.m - 1)
  obtain ⟨p, rfl⟩ := (IsPrincipalIdealRing.principal I).principal
  obtain ⟨F', ⟨h'⟩⟩ := F.exists_hom (IsScalarTower.toAlgHom k k[X] (Localization.Away p))
  refine ⟨p, F', ⟨h'⟩, hI p (Ideal.mem_span_singleton_self p) _ _ F' h'
    (IsLocalization.Away.algebraMap_isUnit p), ?_⟩
  rintro s T ⟨h⟩ hT
  have hp : aeval s p ≠ 0 := by
    obtain ⟨g, hg, hg0⟩ := hI' k _ T h hT
    obtain ⟨g', rfl⟩ := Ideal.mem_span_singleton'.1 hg
    rw [map_mul] at hg0
    exact right_ne_zero_of_mul hg0
  let χ : Localization.Away p →ₐ[k] k :=
    IsLocalization.liftAlgHom (M := Submonoid.powers p) (f := aeval s) <| by
      rintro ⟨_, i, rfl⟩
      rw [map_pow]
      exact (isUnit_iff_ne_zero.2 hp).pow i
  have hχ : ∀ f : k[X], χ (algebraMap k[X] _ f) = aeval s f := fun f ↦ by
    simp [χ, IsLocalization.liftAlgHom_apply]
  exact ⟨hp, χ, hχ, ⟨(h'.existsUnique_factor (χ := χ) (fun f ↦ (hχ f).symm) h).choose⟩⟩

/-- The part of a line without first cohomology has frames in the same blocks as one member. -/
theorem exists_isFrame_away (F : TwoChartTorsor H C k[X]) {s₀ : k} {T₀ : TwoChartTorsor H C k}
    (h₀ : Nonempty (TwoChartTorsor.Hom (aeval s₀) F T₀)) {l : Fin (D.r * D.e) → Fin D.r → k}
    {w₀ : Fin D.a → T₀.P₀.rows D.c × T₀.P₁.rows D.c} (hw₀ : D.IsThetaFrame l T₀ w₀) :
    ∃ (p : k[X]) (F' : TwoChartTorsor H C (Localization.Away p))
      (w : Fin D.a → F'.P₀.rows D.c × F'.P₁.rows D.c),
      Nonempty (TwoChartTorsor.Hom (IsScalarTower.toAlgHom k k[X] (Localization.Away p)) F F') ∧
      Function.Surjective (F'.cech D.c (D.m - 1)) ∧ F'.IsFrame D.c D.m w ∧
      (∀ j, D.component F' (D.frameBlock j) (w j) = w j) ∧ ∀ (s : k) (T : TwoChartTorsor H C k),
        Nonempty (TwoChartTorsor.Hom (aeval s) F T) → Function.Surjective (T.cech D.c (D.m - 1)) →
          aeval s p ≠ 0 ∧ ∃ χ : Localization.Away p →ₐ[k] k,
            (∀ f, χ (algebraMap k[X] _ f) = aeval s f) ∧ Nonempty (TwoChartTorsor.Hom χ F' T) := by
  obtain ⟨p, F', h', hF', hp⟩ := D.exists_surjective_away F
  obtain ⟨hp0, χ, -, ⟨h⟩⟩ := hp s₀ T₀ h₀ hw₀.surjective_cech
  have : IsDomain (Localization.Away p) := IsLocalization.isDomain_localization
    (powers_le_nonZeroDivisors_of_noZeroDivisors fun h ↦ hp0 (by rw [h, map_zero]))
  have : IsPrincipalIdealRing (Localization.Away p) :=
    Skein.isPrincipalIdealRing_of_isLocalization (Submonoid.powers p) _
  obtain ⟨w, hw, hwβ⟩ := exists_isFrame_of_hom
    (TwoChartTorsor.surjective_cech_mono hF' (sub_le_self D.m zero_le_one)) h hw₀
  exact ⟨p, F', w, h', hF', hw, hwβ, hp⟩

omit [HopfAlgebra k H] in
/-- The map between two localisations of polynomials. -/
theorem exists_algHom_away_mul (p p' : k[X]) :
    ∃ ψ : Localization.Away p →ₐ[k] Localization.Away (p * p'),
      ψ.comp (IsScalarTower.toAlgHom k k[X] _) = IsScalarTower.toAlgHom k k[X] _ ∧
        IsUnit (ψ (algebraMap _ _ p')) := by
  obtain ⟨hu, hu'⟩ : IsUnit (algebraMap k[X] (Localization.Away (p * p')) p) ∧
      IsUnit (algebraMap k[X] (Localization.Away (p * p')) p') := by
    rw [← IsUnit.mul_iff, ← map_mul]
    exact IsLocalization.Away.algebraMap_isUnit _
  let ψ : Localization.Away p →ₐ[k] Localization.Away (p * p') :=
    IsLocalization.liftAlgHom (M := Submonoid.powers p) (f := IsScalarTower.toAlgHom k k[X] _) <| by
      rintro ⟨_, i, rfl⟩
      rw [map_pow]
      exact hu.pow i
  have hψ : ∀ f : k[X], ψ (algebraMap k[X] _ f) = algebraMap k[X] _ f := fun f ↦ by
    simp [ψ, IsLocalization.liftAlgHom_apply]
  exact ⟨ψ, AlgHom.ext hψ, by rwa [hψ]⟩

/-- On the part of a line where such frames exist there is one frame for all. -/
theorem exists_isThetaFrame_away (l : Fin (D.r * D.e) → Fin D.r → k) (F : TwoChartTorsor H C k[X]) :
    ∃ (q : k[X]) (F' : TwoChartTorsor H C (Localization.Away q))
      (_ : TwoChartTorsor.Hom (IsScalarTower.toAlgHom k k[X] (Localization.Away q)) F F')
      (w : Fin D.a → F'.P₀.rows D.c × F'.P₁.rows D.c), D.IsThetaFrame l F' w ∧
        ∀ (s : k) (T : TwoChartTorsor H C k) (w₀ : Fin D.a → T.P₀.rows D.c × T.P₁.rows D.c),
          Nonempty (TwoChartTorsor.Hom (aeval s) F T) → D.IsThetaFrame l T w₀ → q.eval s ≠ 0 := by
  by_cases hex : ∃ (s : k) (T : TwoChartTorsor H C k) (w₀ : _),
    Nonempty (TwoChartTorsor.Hom (aeval s) F T) ∧ D.IsThetaFrame l T w₀
  swap
  · obtain ⟨F', ⟨h⟩⟩ := F.exists_hom (IsScalarTower.toAlgHom k k[X] (Localization.Away (0 : k[X])))
    have : Subsingleton (Localization.Away (0 : k[X])) :=
      IsLocalization.subsingleton (M := Submonoid.powers (0 : k[X])) (Submonoid.mem_powers _)
    exact ⟨0, F', h, 0, D.isThetaFrame_of_subsingleton l F' 0,
      fun s T w₀ hT hw ↦ (hex ⟨s, T, w₀, hT, hw⟩).elim⟩
  obtain ⟨s₀, T₀, w₀, h₀, hw₀⟩ := hex
  obtain ⟨p, F₁, w, ⟨h₁⟩, hF₁, hw, hwβ, hp⟩ := D.exists_isFrame_away F h₀ hw₀
  have hF₁' := TwoChartTorsor.surjective_cech_mono hF₁ (sub_le_self D.m zero_le_one)
  obtain ⟨G₀, G₁, hG⟩ := F₁.exists_isGram D.isSelfPairing w
  obtain ⟨n, p', hp'⟩ := IsLocalization.Away.surj p (D.theta l l G₀)
  have hβ : ∀ {R' : Type u} [CommRing R'] [Algebra k R'] {χ : Localization.Away p →ₐ[k] R'}
      {T : TwoChartTorsor H C R'} (h : TwoChartTorsor.Hom χ F₁ T) (i : Fin D.a),
      D.component T (D.frameBlock i) ((h.mapPair ∘ w) i) = (h.mapPair ∘ w) i := fun h i ↦ by
    rw [Function.comp_apply, ← D.mapPair_component, hwβ]
  obtain ⟨ψ, hψ, hu⟩ := exists_algHom_away_mul p p'
  obtain ⟨F', ⟨h'⟩⟩ := F₁.exists_hom ψ
  refine ⟨p * p', F', hψ ▸ h'.comp h₁, h'.mapPair ∘ w, .of_isUnit_theta
    (h'.surjective_cech D.isComatrix hF₁) (h'.isFrame D.isComatrix hF₁' hw) (hβ h')
    (hG.map h') ?_, fun s T w₀ hT hw₀ ↦ ?_⟩
  · rw [theta_map]
    exact isUnit_of_mul_isUnit_left (y := ψ (algebraMap _ _ p ^ n)) (by rwa [← map_mul, hp'])
  · obtain ⟨hp0, χ, hχ, ⟨h⟩⟩ := hp s T hT hw₀.surjective_cech
    have h1 := (hw₀.of_isFrame (h.isFrame D.isComatrix hF₁' hw) (hβ h)).isUnit_theta _ _ (hG.map h)
    rw [theta_map] at h1
    have h2 := congrArg χ hp'
    rw [map_mul, map_pow, hχ, hχ] at h2
    rw [← coe_aeval_eq_eval, map_mul, ← h2]
    exact mul_ne_zero hp0 (mul_ne_zero h1.ne_zero (pow_ne_zero n hp0))

end BundleQuotient.Setting
