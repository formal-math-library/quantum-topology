import Canon.Lemmas.AffineGroup.Torsor.Frame
import Canon.Lemmas.ClassicalLanglands.BeilinsonDrinfeld.Band
import Canon.Lemmas.LanglandsStatement.Hecke.BandIdeal
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.LocalProperties.FinitePresentation

/-!
# Band ideals are recognised locally

An ideal `I` of an algebra `S` over the parameters is a band ideal when a flat cover of `Spec S`
by `Spec Tⱼ`, each lying over a basic open `D(gⱼ)` of the parameters, makes it an equation that is
a band divisor over `D(gⱼ)`, the quotients by its powers being the localisations at `gⱼ` of those
by the powers of `I`.

## Main results

* `Module.finite_projective_of_isLocalizedModule_span`
* `BeilinsonDrinfeldGrassmannian.IsBandIdeal.of_cover`
-/

noncomputable section

universe u

open scoped TensorProduct

/-- Being finite projective is local on the base. -/
theorem Module.finite_projective_of_isLocalizedModule_span {R : Type u} [CommRing R] {M : Type u}
    [AddCommGroup M] [Module R M] {J : Type u} (g : J → R) (hg : Ideal.span (Set.range g) = ⊤)
    (Mₚ : J → Type u) [∀ j, AddCommGroup (Mₚ j)] [∀ j, Module R (Mₚ j)]
    [∀ j, Module (Localization.Away (g j)) (Mₚ j)]
    [∀ j, IsScalarTower R (Localization.Away (g j)) (Mₚ j)] (φ : ∀ j, M →ₗ[R] Mₚ j)
    [∀ j, IsLocalizedModule (Submonoid.powers (g j)) (φ j)]
    [∀ j, Module.Finite (Localization.Away (g j)) (Mₚ j)]
    [∀ j, Module.Projective (Localization.Away (g j)) (Mₚ j)] :
    Module.Finite R M ∧ Module.Projective R M := by
  classical
  choose idx hidx using fun r : Set.range g => r.2
  have hloc : ∀ r : Set.range g,
      IsLocalization.Away (r : R) (Localization.Away (g (idx r))) := fun r => by
    have h : IsLocalization.Away (g (idx r)) (Localization.Away (g (idx r))) := inferInstance
    exact hidx r ▸ h
  have hmod : ∀ r : Set.range g,
      IsLocalizedModule (Submonoid.powers (r : R)) (φ (idx r)) := fun r => by
    have h : IsLocalizedModule (Submonoid.powers (g (idx r))) (φ (idx r)) := inferInstance
    exact hidx r ▸ h
  have : Module.FinitePresentation R M :=
    Module.FinitePresentation.of_localizationSpan' (Set.range g) hg
      (Rₚ := fun r => Localization.Away (g (idx r))) (Mₚ := fun r => Mₚ (idx r))
      (fun r => φ (idx r)) fun r => Module.finitePresentation_of_projective _ _
  have : Module.Flat R M :=
    Module.flat_of_isLocalized_span (R := R) R M (Set.range g) hg (fun r => Mₚ (idx r))
      (fun r => φ (idx r)) fun r =>
        Module.Flat.trans R (Localization.Away (g (idx r))) (Mₚ (idx r))
  exact ⟨inferInstance, Module.Flat.projective_of_finitePresentation⟩

namespace BeilinsonDrinfeldGrassmannian

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S] {I : Ideal S}
  {T : Type u} [CommRing T] [Algebra R T] [Algebra S T] [IsScalarTower R S T] {f : T} {g : R}

/-- The lattice generated in `Tⁿ` by one in `Sⁿ` has for quotient the localisation of its
quotient, when the quotients of `T` by the powers of `f` are those of `S` by those of `I`. -/
theorem isLocalizedModule_mapQ {n e : ℕ} (hf : I.map (algebraMap S T) = Ideal.span {f})
    (hg : IsUnit (algebraMap R T g))
    (hsurj : ∀ t : T, ∃ (N : ℕ) (s : S),
      algebraMap R T (g ^ N) * t - algebraMap S T s ∈ Ideal.span {f ^ e})
    (hker : ∀ s : S, algebraMap S T s ∈ Ideal.span {f ^ e} →
      ∃ N : ℕ, algebraMap R S (g ^ N) * s ∈ I ^ e)
    (L : Submodule S (Fin n → S)) (hle : ∀ t ∈ I ^ e, ∀ v : Fin n → S, t • v ∈ L)
    (LT : Submodule T (Fin n → T))
    (hLT : LT = Submodule.span T ((Algebra.linearMap S T).compLeft (Fin n) '' L))
    (ψ : ((Fin n → S) ⧸ L) →ₗ[R] (Fin n → T) ⧸ LT)
    (hψ : ∀ v, ψ (L.mkQ v) = LT.mkQ ((Algebra.linearMap S T).compLeft (Fin n) v)) :
    (∀ v : Fin n → T, f ^ e • v ∈ LT) ∧ IsLocalizedModule (Submonoid.powers g) ψ := by
  classical
  set ι := (Algebra.linearMap S T).compLeft (Fin n)
  have hmem : ∀ t ∈ Ideal.span {f ^ e}, ∀ v : Fin n → T, t • v ∈ LT := by
    rw [← Ideal.span_singleton_pow, ← hf, ← Ideal.map_pow]
    intro t ht v
    induction ht using Submodule.span_induction with
    | mem t ht =>
      obtain ⟨s, hs, rfl⟩ := ht
      rw [show v = ∑ i, v i • (Pi.single i 1 : Fin n → T) from pi_eq_sum_univ' v,
        Finset.smul_sum]
      refine sum_mem fun i _ => ?_
      rw [smul_comm]
      refine LT.smul_mem _ (hLT ▸ Submodule.subset_span ⟨_, hle s hs (Pi.single i 1), ?_⟩)
      funext j
      simp [ι, Pi.single_apply, apply_ite (algebraMap S T)]
    | zero => simp
    | add a b _ _ ha hb => rw [add_smul]; exact add_mem ha hb
    | smul c a _ ha => rw [smul_assoc]; exact LT.smul_mem c ha
  have hpow : ∀ v : Fin n → T, f ^ e • v ∈ LT := hmem _ (Ideal.mem_span_singleton_self _)
  -- what lies in `fᵉ Tⁿ` coordinatewise lies in the lattice
  have hcoord : ∀ v : Fin n → T, (∀ i, v i ∈ Ideal.span {f ^ e}) → v ∈ LT := fun v hv => by
    rw [show v = ∑ i, v i • (Pi.single i 1 : Fin n → T) from pi_eq_sum_univ' v]
    exact sum_mem fun i _ => hmem _ (hv i) _
  have happrox : ∀ v : Fin n → T, ∃ (N : ℕ) (w : Fin n → S),
      algebraMap R T (g ^ N) • v - ι w ∈ LT := fun v => by
    choose N s hs using fun i => hsurj (v i)
    refine ⟨∑ i, N i, fun i => algebraMap R S (g ^ (∑ l, N l - N i)) * s i, hcoord _ fun i => ?_⟩
    have hN : ∑ l, N l - N i + N i = ∑ l, N l :=
      Nat.sub_add_cancel (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
    have := Ideal.mul_mem_left _ (algebraMap R T (g ^ (∑ l, N l - N i))) (hs i)
    rw [mul_sub, ← mul_assoc, ← map_mul, ← pow_add, hN] at this
    simpa [ι, ← IsScalarTower.algebraMap_apply R S T] using this
  have hzero : ∀ v : Fin n → S, ι v ∈ LT →
      ∃ N : ℕ, algebraMap R S (g ^ N) • v ∈ L := by
    intro v hv
    rw [hLT] at hv
    have : ∀ u ∈ Submodule.span T (ι '' L), ∃ (N : ℕ) (w : Fin n → S), w ∈ L ∧
        ∀ i, algebraMap R T (g ^ N) * u i - algebraMap S T (w i) ∈ Ideal.span {f ^ e} := by
      intro u hu
      induction hu using Submodule.span_induction with
      | mem u hu =>
        obtain ⟨w, hw, rfl⟩ := hu
        exact ⟨0, w, hw, fun i => by simp [ι]⟩
      | zero => exact ⟨0, 0, L.zero_mem, fun i => by simp⟩
      | add a b _ _ ha hb =>
        obtain ⟨N, w, hw, ha⟩ := ha
        obtain ⟨N', w', hw', hb⟩ := hb
        refine ⟨N + N', algebraMap R S (g ^ N') • w + algebraMap R S (g ^ N) • w',
          add_mem (L.smul_mem _ hw) (L.smul_mem _ hw'), fun i => ?_⟩
        have := add_mem (Ideal.mul_mem_left _ (algebraMap R T (g ^ N')) (ha i))
          (Ideal.mul_mem_left _ (algebraMap R T (g ^ N)) (hb i))
        refine cast (congrArg (· ∈ Ideal.span {f ^ e}) ?_) this
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add, map_mul, map_pow,
          ← IsScalarTower.algebraMap_apply R S T]
        ring
      | smul c a _ ha =>
        obtain ⟨N, w, hw, ha⟩ := ha
        obtain ⟨N', s, hs⟩ := hsurj c
        refine ⟨N' + N, s • w, L.smul_mem _ hw, fun i => ?_⟩
        have := add_mem (Ideal.mul_mem_left _ (algebraMap R T (g ^ N') * c) (ha i))
          (Ideal.mul_mem_right (algebraMap S T (w i)) _ hs)
        refine cast (congrArg (· ∈ Ideal.span {f ^ e}) ?_) this
        simp only [Pi.smul_apply, smul_eq_mul, map_mul, map_pow, pow_add]
        ring
    obtain ⟨N, w, hw, h⟩ := this _ hv
    have h' : ∀ i, ∃ N', algebraMap R S (g ^ N') * (algebraMap R S (g ^ N) * v i - w i) ∈ I ^ e :=
      fun i => hker _ (by simpa [ι, ← IsScalarTower.algebraMap_apply R S T] using h i)
    choose M hM using h'
    refine ⟨(∑ i, M i) + N, ?_⟩
    have hd : ∀ i, algebraMap R S (g ^ (∑ l, M l)) *
        (algebraMap R S (g ^ N) * v i - w i) ∈ I ^ e := fun i => by
      rw [← Nat.sub_add_cancel (Finset.single_le_sum (f := M) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i)), pow_add, map_mul, mul_assoc]
      exact Ideal.mul_mem_left _ _ (hM i)
    have hsplit : algebraMap R S (g ^ ((∑ l, M l) + N)) • v =
        (∑ i, (algebraMap R S (g ^ (∑ l, M l)) * (algebraMap R S (g ^ N) * v i - w i)) •
          (Pi.single i 1 : Fin n → S)) + algebraMap R S (g ^ (∑ l, M l)) • w := funext fun l => by
      simp [Finset.sum_apply, Pi.single_apply, pow_add]
      ring
    rw [hsplit]
    exact add_mem (sum_mem fun i _ => hle _ (hd i) _) (L.smul_mem _ hw)
  refine ⟨hpow, ⟨fun x => ?_, fun y => ?_, fun {x₁ x₂} h => ?_⟩⟩
  · obtain ⟨_, N, rfl⟩ := x
    rw [Module.End.isUnit_iff]
    have hu : IsUnit (algebraMap R T (g ^ N)) := by rw [map_pow]; exact hg.pow N
    obtain ⟨u, hu⟩ := hu
    refine ⟨fun a b hab => ?_, fun a => ⟨(↑u⁻¹ : T) • a, ?_⟩⟩
    · simp only [Module.algebraMap_end_apply, ← algebraMap_smul T (g ^ N), ← hu] at hab
      simpa [smul_smul] using congrArg ((↑u⁻¹ : T) • ·) hab
    · show (g ^ N) • ((↑u⁻¹ : T) • a) = a
      rw [← algebraMap_smul T (g ^ N), ← hu, smul_smul, Units.mul_inv, one_smul]
  · obtain ⟨v, rfl⟩ := LT.mkQ_surjective y
    obtain ⟨N, w, hw⟩ := happrox v
    refine ⟨⟨L.mkQ w, ⟨g ^ N, N, rfl⟩⟩, ?_⟩
    rw [hψ]
    refine Eq.trans ?_ ((Submodule.Quotient.eq LT).2 hw)
    show (g ^ N) • LT.mkQ v = _
    rw [← algebraMap_smul T (g ^ N), ← map_smul]
    rfl
  · obtain ⟨a, rfl⟩ := L.mkQ_surjective x₁
    obtain ⟨b, rfl⟩ := L.mkQ_surjective x₂
    rw [hψ, hψ, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq, ← map_sub] at h
    obtain ⟨N, hN⟩ := hzero _ h
    refine ⟨⟨g ^ N, N, rfl⟩, (Submodule.Quotient.eq L).2 ?_⟩
    show (g ^ N) • a - (g ^ N) • b ∈ L
    rwa [← smul_sub, ← algebraMap_smul S (g ^ N)]

namespace IsBandIdeal

/-- **Band ideals are recognised on a flat cover**: a finitely generated ideal that is the unit
ideal in `K` and bounds its poles is a band ideal when on each member of the cover it is the
equation of a band divisor over a basic open of the parameters. -/
theorem of_cover {K : Type u} [CommRing K] [Algebra S K]
    (hinj : Function.Injective (algebraMap S K)) (hmap : I.map (algebraMap S K) = ⊤)
    (hpole : ∀ x : K, ∃ N, ∀ t ∈ I ^ N, algebraMap S K t * x ∈ (algebraMap S K).range)
    (hfg : I.FG) {J : Type u} [Fintype J] (g : J → R) (hg : Ideal.span (Set.range g) = ⊤)
    (T : J → Type u) [∀ j, CommRing (T j)] [∀ j, Algebra R (T j)] [∀ j, Algebra S (T j)]
    [∀ j, IsScalarTower R S (T j)] [∀ j, Algebra (Localization.Away (g j)) (T j)]
    [∀ j, IsScalarTower R (Localization.Away (g j)) (T j)] [∀ j, Module.Flat S (T j)]
    (hcover : ∀ p : PrimeSpectrum S, ∃ j q, PrimeSpectrum.comap (algebraMap S (T j)) q = p)
    (f : ∀ j, T j) (hf : ∀ j, I.map (algebraMap S (T j)) = Ideal.span {f j})
    (hband : ∀ j, IsBandDivisor (Localization.Away (g j)) (f j))
    (hsurj : ∀ j e, ∀ t : T j, ∃ (N : ℕ) (s : S),
      algebraMap R (T j) (g j ^ N) * t - algebraMap S (T j) s ∈ Ideal.span {f j ^ e})
    (hker : ∀ j e, ∀ s : S, algebraMap S (T j) s ∈ Ideal.span {f j ^ e} →
      ∃ N : ℕ, algebraMap R S (g j ^ N) * s ∈ I ^ e) :
    IsBandIdeal R K I := by
  classical
  have hgu : ∀ j, IsUnit (algebraMap R (T j) (g j)) := fun j => by
    rw [IsScalarTower.algebraMap_apply R (Localization.Away (g j)) (T j)]
    exact (IsLocalization.Away.algebraMap_isUnit (g j)).map _
  -- the quotients by the powers are finite projective over the parameters
  have hquot : ∀ e, Module.Finite R (S ⧸ I ^ e) ∧ Module.Projective R (S ⧸ I ^ e) := by
    intro e
    let ψ : ∀ j, (S ⧸ I ^ e) →ₗ[R] T j ⧸ Ideal.span {f j ^ e} := fun j =>
      (Ideal.quotientMapₐ (Ideal.span {f j ^ e}) (IsScalarTower.toAlgHom R S (T j)) (by
        rw [← Ideal.map_le_iff_le_comap, ← Ideal.span_singleton_pow, ← hf, ← Ideal.map_pow]
        exact le_rfl)).toLinearMap
    have : ∀ j, IsLocalizedModule (Submonoid.powers (g j)) (ψ j) := fun j => by
      refine ⟨fun x => ?_, fun y => ?_, fun {x₁ x₂} h => ?_⟩
      · obtain ⟨_, N, rfl⟩ := x
        rw [Module.End.isUnit_iff]
        obtain ⟨u, hu⟩ : IsUnit (algebraMap R (T j) (g j ^ N)) := by
          rw [map_pow]; exact (hgu j).pow N
        refine ⟨fun a b hab => ?_, fun a => ⟨(↑u⁻¹ : T j) • a, ?_⟩⟩
        · simp only [Module.algebraMap_end_apply, ← algebraMap_smul (T j) (g j ^ N), ← hu] at hab
          simpa [smul_smul] using congrArg ((↑u⁻¹ : T j) • ·) hab
        · show (g j ^ N) • ((↑u⁻¹ : T j) • a) = a
          rw [← algebraMap_smul (T j) (g j ^ N), ← hu, smul_smul, Units.mul_inv, one_smul]
      · obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective y
        obtain ⟨N, s, hs⟩ := hsurj j e t
        refine ⟨⟨Ideal.Quotient.mk _ s, ⟨g j ^ N, N, rfl⟩⟩, Eq.trans ?_ (Ideal.Quotient.eq.2 hs)⟩
        show (g j ^ N) • (Ideal.Quotient.mk (Ideal.span {f j ^ e}) t) = _
        rw [← algebraMap_smul (T j) (g j ^ N)]
        rfl
      · obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x₁
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x₂
        obtain ⟨N, hN⟩ := hker j e (a - b) (by rw [map_sub]; exact Ideal.Quotient.eq.1 h)
        refine ⟨⟨g j ^ N, N, rfl⟩, ?_⟩
        show (g j ^ N) • (Ideal.Quotient.mk (I ^ e) a) = (g j ^ N) • (Ideal.Quotient.mk (I ^ e) b)
        rw [← algebraMap_smul S (g j ^ N), ← algebraMap_smul S (g j ^ N)]
        refine Ideal.Quotient.eq.2 ?_
        show algebraMap R S (g j ^ N) * a - algebraMap R S (g j ^ N) * b ∈ I ^ e
        rwa [← mul_sub]
    have : ∀ j, Module.Finite (Localization.Away (g j)) (T j ⧸ Ideal.span {f j ^ e}) :=
      fun j => (hband j).finite_quotient e
    have : ∀ j, Module.Projective (Localization.Away (g j)) (T j ⧸ Ideal.span {f j ^ e}) :=
      fun j => (hband j).projective_quotient e
    exact Module.finite_projective_of_isLocalizedModule_span g hg
      (fun j => T j ⧸ Ideal.span {f j ^ e}) ψ
  -- kernels of the quotients that it supports
  have hkerproj : ∀ (n e : ℕ) (L : Submodule S (Fin n → S)),
      (∀ t ∈ I ^ e, ∀ v : Fin n → S, t • v ∈ L) → Module.Projective R ((Fin n → S) ⧸ L) →
        Module.Finite R ((Fin n → S) ⧸ L) → Module.Projective S L ∧ Module.Finite S L := by
    intro n e L hle _ _
    let LT : ∀ j, Submodule (T j) (Fin n → T j) := fun j =>
      Submodule.span (T j) ((Algebra.linearMap S (T j)).compLeft (Fin n) '' L)
    let ψ : ∀ j, ((Fin n → S) ⧸ L) →ₗ[R] (Fin n → T j) ⧸ LT j := fun j =>
      (L.liftQ ((LT j).mkQ.restrictScalars S ∘ₗ (Algebra.linearMap S (T j)).compLeft (Fin n))
        fun v hv => (Submodule.Quotient.mk_eq_zero (LT j)).2
          (Submodule.subset_span ⟨v, hv, rfl⟩)).restrictScalars R
    have hloc := fun j => isLocalizedModule_mapQ (hf j) (hgu j) (hsurj j e) (hker j e) L hle
      (LT j) rfl (ψ j) fun v => rfl
    -- on the members of the cover the lattices are finite projective
    have hsplit : ∀ j, Module.Projective (T j) (LT j) := fun j => by
      have := (hloc j).2
      have : Module.Projective (Localization.Away (g j)) ((Fin n → T j) ⧸ LT j) :=
        Module.projective_of_isLocalizedModule (Submonoid.powers (g j)) (ψ j)
      have : Module.Finite (Localization.Away (g j)) ((Fin n → T j) ⧸ LT j) :=
        Module.Finite.of_isLocalizedModule (Submonoid.powers (g j)) (ψ j)
      exact ((hband j).projective_of_projective_quotient n e (LT j) (hloc j).1 ‹_› ‹_›).1
    -- the submodule is finitely generated
    have : Module.Finite S ((Fin n → S) ⧸ L) := Module.Finite.of_restrictScalars_finite R S _
    have hLfg : Module.Finite S L := by
      let P : Submodule S (Fin n → S) := (I ^ e) • ⊤
      have hP : P ≤ L := Submodule.smul_le.2 fun t ht v _ => hle t ht v
      have hPfg : P.FG := (Submodule.FG.smul hfg.pow Module.Finite.fg_top)
      have := (hquot e).1
      have : Module.Finite R ((Fin n → S) ⧸ P) := by
        let q : (Fin n → S ⧸ I ^ e) →ₗ[R] (Fin n → S) ⧸ P :=
          ∑ i, ((Submodule.liftQ (I ^ e) ((P.mkQ) ∘ₗ LinearMap.single S (fun _ => S) i)
            fun t ht => (Submodule.Quotient.mk_eq_zero P).2 (by
              have h := Submodule.smul_mem_smul ht
                (Submodule.mem_top (x := (Pi.single i (1 : S) : Fin n → S)))
              rwa [← Pi.single_smul, smul_eq_mul, mul_one] at h)).restrictScalars R) ∘ₗ
                LinearMap.proj i
        refine Module.Finite.of_surjective q fun y => ?_
        obtain ⟨v, rfl⟩ := P.mkQ_surjective y
        refine ⟨fun i => Ideal.Quotient.mk _ (v i), ?_⟩
        conv_rhs => rw [pi_eq_sum_univ' v, map_sum]
        simp only [q, LinearMap.sum_apply]
        refine Finset.sum_congr rfl fun i _ => ?_
        show P.mkQ (Pi.single i (v i)) = P.mkQ (v i • Pi.single i 1)
        rw [← Pi.single_smul, smul_eq_mul, mul_one]
      let L₁ := (L.map P.mkQ).restrictScalars R
      have hq : Function.Surjective ((Submodule.factor hP).restrictScalars R) :=
        Submodule.factor_surjective hP
      obtain ⟨σ, hσ⟩ := Module.projective_lifting_property
        ((Submodule.factor hP).restrictScalars R) LinearMap.id hq
      have : Module.Finite R L₁ := by
        refine Module.Finite.of_surjective ((LinearMap.id - σ ∘ₗ
          (Submodule.factor hP).restrictScalars R).codRestrict L₁ fun y => ?_) fun y => ⟨y.1, ?_⟩
        · obtain ⟨v, hv, hvy⟩ := y.2
          refine Subtype.ext ?_
          show (y : (Fin n → S) ⧸ P) - σ (Submodule.factor hP y) = y
          rw [← hvy, show Submodule.factor hP (P.mkQ v) = 0 from
            (Submodule.Quotient.mk_eq_zero L).2 hv, map_zero, sub_zero]
        · obtain ⟨v, rfl⟩ := P.mkQ_surjective y
          obtain ⟨w, hw⟩ := P.mkQ_surjective (σ (Submodule.factor hP (P.mkQ v)))
          refine ⟨v - w, ?_, ?_⟩
          · refine (Submodule.Quotient.eq L).1 ?_
            refine ((LinearMap.congr_fun hσ _).symm.trans ?_)
            show Submodule.factor hP (σ (Submodule.factor hP (P.mkQ v))) =
              Submodule.factor hP (P.mkQ w)
            rw [hw]
          · rw [map_sub, hw]
            rfl
      obtain ⟨b, w, hw⟩ := Module.Finite.exists_fin (R := R) (M := L₁)
      choose v hv hvw using fun i => (w i).2
      refine Module.Finite.iff_fg.2 ?_
      have hL : L = Submodule.span S (Set.range v) ⊔ P := by
        refine le_antisymm (fun y hy => ?_)
          (sup_le (Submodule.span_le.2 (Set.range_subset_iff.2 hv)) hP)
        have hy' : (⟨P.mkQ y, y, hy, rfl⟩ : L₁) ∈ Submodule.span R (Set.range w) := hw ▸ trivial
        obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun R).1 hy'
        have hc' := congrArg Subtype.val hc
        simp only [Submodule.coe_sum, Submodule.coe_smul, ← hvw] at hc'
        refine Submodule.mem_sup.2 ⟨∑ i, algebraMap R S (c i) • v i,
          sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩),
          y - ∑ i, algebraMap R S (c i) • v i, ?_, add_sub_cancel _ _⟩
        rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub, map_sum, ← hc',
          sub_eq_zero]
        exact Finset.sum_congr rfl fun i _ => by rw [map_smul, algebraMap_smul]
      rw [hL]
      exact (Submodule.fg_span (Set.finite_range v)).sup hPfg
    refine ⟨?_, hLfg⟩
    -- descent from the product of the members of the cover
    have hA : Module.FaithfullyFlat S (∀ j, T j) := by
      have : Module.Flat S (∀ j, T j) := Module.Flat.of_linearEquiv
        (DirectSum.linearEquivFunOnFintype S J T).symm
      refine Module.FaithfullyFlat.of_comap_surjective fun p => ?_
      obtain ⟨j, q, hq⟩ := hcover p
      refine ⟨PrimeSpectrum.comap (Pi.evalRingHom (fun j => T j) j) q, ?_⟩
      rw [← hq]
      rfl
    let β : (∀ j, T j) ⊗[S] L →ₗ[(∀ j, T j)] Fin n → (∀ j, T j) :=
      LinearMap.liftBaseChange (∀ j, T j)
        ((Algebra.linearMap S (∀ j, T j)).compLeft (Fin n) ∘ₗ L.subtype)
    have hβ : Function.Injective β := by
      have h : ⇑β = TensorProduct.piScalarRight S (∀ j, T j) (∀ j, T j) (Fin n) ∘
          L.subtype.lTensor (∀ j, T j) := by
        funext z
        induction z using TensorProduct.induction_on with
        | zero => simp
        | add a b ha hb => simp only [Function.comp_apply, map_add] at ha hb ⊢; rw [ha, hb]
        | tmul a v => funext i; simp [β, Algebra.smul_def, mul_comm]
      rw [h]
      exact (LinearEquiv.injective _).comp
        (Module.Flat.lTensor_preserves_injective_linearMap _ Subtype.val_injective)
    let P : Submodule (∀ j, T j) (Fin n → (∀ j, T j)) := LinearMap.range β
    have hP : ∀ v, v ∈ P ↔ ∀ j, (fun i => v i j) ∈ LT j := by
      intro v
      constructor
      · rintro ⟨z, rfl⟩ j
        induction z using TensorProduct.induction_on with
        | zero => simp only [map_zero]; exact (LT j).zero_mem
        | add a b ha hb => rw [map_add]; exact (LT j).add_mem ha hb
        | tmul a w =>
          rw [show (fun i => β (a ⊗ₜ w) i j) =
              a j • (Algebra.linearMap S (T j)).compLeft (Fin n) w from funext fun i => by
            simp [β, Pi.algebraMap_apply]]
          exact (LT j).smul_mem _ (Submodule.subset_span ⟨w, w.2, rfl⟩)
      · intro hv
        have hvsum : v = ∑ j, fun i => (Pi.single j (v i j) : (∀ j, T j)) := by
          funext i
          rw [Finset.sum_apply]
          exact (Finset.univ_sum_single (v i)).symm
        rw [hvsum]
        refine sum_mem fun j _ => ?_
        have hgen : ∀ u ∈ LT j, (fun i => (Pi.single j (u i) : (∀ j, T j))) ∈ P := by
          intro u hu
          induction hu using Submodule.span_induction with
          | mem u hu =>
            obtain ⟨w, hw, rfl⟩ := hu
            refine ⟨(Pi.single j 1 : (∀ j, T j)) ⊗ₜ ⟨w, hw⟩, funext fun i => funext fun l => ?_⟩
            by_cases hl : l = j
            · subst hl; simp [β, Pi.algebraMap_apply]
            · simp [β, Pi.algebraMap_apply, Pi.single_eq_of_ne hl]
          | zero => exact ⟨0, funext fun i => by simp⟩
          | add a b _ _ ha hb =>
            refine cast (congrArg (· ∈ P) (funext fun i => ?_)) (add_mem ha hb)
            exact (Pi.single_add (f := T) j _ _).symm
          | smul c a _ ha =>
            refine cast (congrArg (· ∈ P) (funext fun i => funext fun l => ?_))
              (P.smul_mem (Pi.single j c) ha)
            by_cases hl : l = j
            · subst hl; simp
            · simp [Pi.single_eq_of_ne hl]
        exact hgen _ (hv j)
    -- sections component by component
    obtain ⟨b, p, hp⟩ := Module.Finite.exists_fin' S L
    let πj : ∀ j, (Fin b → T j) →ₗ[T j] LT j := fun j =>
      ∑ a, LinearMap.toSpanSingleton (T j) (LT j) ⟨_, Submodule.subset_span
        ⟨(p (Pi.single a 1) : Fin n → S), (p (Pi.single a 1)).2, rfl⟩⟩ ∘ₗ LinearMap.proj a
    have hπ : ∀ j, Function.Surjective (πj j) := fun j u => by
      obtain ⟨u, hu⟩ := u
      suffices ∃ c, ((πj j c : LT j) : Fin n → T j) = u from this.imp fun c hc => Subtype.ext hc
      induction hu using Submodule.span_induction with
      | mem u hu =>
        obtain ⟨w, hw, rfl⟩ := hu
        obtain ⟨c, hc⟩ := hp ⟨w, hw⟩
        refine ⟨fun a => algebraMap S (T j) (c a), ?_⟩
        simp only [πj, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply,
          LinearMap.toSpanSingleton_apply, Submodule.coe_sum, algebraMap_smul]
        have hc' := congrArg Subtype.val hc
        rw [pi_eq_sum_univ' c, map_sum, Submodule.coe_sum] at hc'
        rw [← show ∑ a, c a • (p (Pi.single a 1) : Fin n → S) = w by
          simpa only [map_smul, Submodule.coe_smul] using hc', map_sum]
        exact Finset.sum_congr rfl fun a _ => (map_smul _ _ _).symm
      | zero => exact ⟨0, by rw [map_zero]; rfl⟩
      | add u w _ _ hu hw =>
        obtain ⟨c, rfl⟩ := hu
        obtain ⟨d, rfl⟩ := hw
        exact ⟨c + d, by rw [map_add]; rfl⟩
      | smul t u _ hu =>
        obtain ⟨c, rfl⟩ := hu
        exact ⟨t • c, by rw [map_smul]; rfl⟩
    choose sj hsj using fun j =>
      have := hsplit j
      Module.projective_lifting_property (πj j) LinearMap.id (hπ j)
    let α : P →ₗ[(∀ j, T j)] Fin b → (∀ j, T j) :=
      { toFun := fun v a j => sj j ⟨_, (hP v).1 v.2 j⟩ a
        map_add' := fun v w => funext fun a => funext fun j => by
          show sj j (⟨_, (hP v).1 v.2 j⟩ + ⟨_, (hP w).1 w.2 j⟩) a = _
          rw [map_add]
          rfl
        map_smul' := fun t v => funext fun a => funext fun j => by
          show sj j (t j • ⟨_, (hP v).1 v.2 j⟩) a = _
          rw [map_smul]
          rfl }
    let γ : (Fin b → (∀ j, T j)) →ₗ[(∀ j, T j)] P := ∑ a, LinearMap.toSpanSingleton (∀ j, T j) P
      ⟨β (1 ⊗ₜ p (Pi.single a 1)), LinearMap.mem_range_self β _⟩ ∘ₗ LinearMap.proj a
    have hγα : γ ∘ₗ α = LinearMap.id := by
      refine LinearMap.ext fun v => Subtype.ext (funext fun i => funext fun j => ?_)
      have h := congrArg (fun u : LT j => (u : Fin n → T j) i)
        (LinearMap.congr_fun (hsj j) ⟨_, (hP v).1 v.2 j⟩)
      simp only [πj, γ, LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.proj_apply,
        LinearMap.toSpanSingleton_apply, Submodule.coe_sum, Submodule.coe_smul,
        Finset.sum_apply, LinearMap.id_apply] at h ⊢
      refine Eq.trans ?_ h
      refine Finset.sum_congr rfl fun a _ => ?_
      simp [β, α, Algebra.smul_def, Pi.algebraMap_apply]
    have : Module.Projective (∀ j, T j) P := Module.Projective.of_split α γ hγα
    have : Module.Finite (∀ j, T j) P := Module.Finite.of_surjective γ fun x =>
      ⟨α x, LinearMap.congr_fun hγα x⟩
    let eP := LinearEquiv.ofInjective β hβ
    have : Module.Projective (∀ j, T j) ((∀ j, T j) ⊗[S] L) := Module.Projective.of_equiv eP.symm
    have : Module.Finite (∀ j, T j) ((∀ j, T j) ⊗[S] L) := Module.Finite.equiv eP.symm
    have : Module.FinitePresentation (∀ j, T j) ((∀ j, T j) ⊗[S] L) :=
      Module.finitePresentation_of_projective _ _
    have : Module.Flat S L := Module.Flat.of_flat_tensorProduct S _ (∀ j, T j)
    have := Module.FinitePresentation.of_finitePresentation_tensorProduct_of_faithfullyFlat
      (R := S) (∀ j, T j) (E := L)
    exact Module.Flat.projective_of_finitePresentation
  refine
    { injective := hinj
      map_eq_top := hmap
      exists_pow_mul_mem := hpole
      fg := hfg
      projective_pow := fun e => ?_
      finite_quotient := fun e => (hquot e).1
      projective_quotient := fun e => (hquot e).2
      projective_of_projective_quotient := hkerproj }
  let p : (Fin 1 → S) ≃ₗ[S] S := LinearEquiv.funUnique (Fin 1) S S
  let L : Submodule S (Fin 1 → S) := Submodule.comap p.toLinearMap (I ^ e)
  let q : ((Fin 1 → S) ⧸ L) ≃ₗ[R] S ⧸ I ^ e :=
    (Submodule.Quotient.equiv L (I ^ e) p (Submodule.map_comap_eq_of_surjective p.surjective _)
      ).restrictScalars R
  have := (hquot e).1
  have := (hquot e).2
  obtain ⟨_, _⟩ := hkerproj 1 e L
    (fun t ht v => show p (t • v) ∈ I ^ e by
      rw [map_smul]; exact Ideal.mul_mem_right _ _ ht)
    (.of_equiv q.symm) (.equiv q.symm)
  exact Module.Projective.of_equiv (p.submoduleMap L ≪≫ₗ
    LinearEquiv.ofEq _ _ (Submodule.map_comap_eq_of_surjective p.surjective _))

end IsBandIdeal

end BeilinsonDrinfeldGrassmannian
