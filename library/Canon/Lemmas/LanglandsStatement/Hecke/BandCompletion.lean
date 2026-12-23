import Canon.Lemmas.ClassicalLanglands.BeilinsonDrinfeld.Band
import Canon.Lemmas.LanglandsStatement.Hecke.LatticeBand

/-!
# Lattices in a band over a completion

Let `T` be an algebra over `S` in which the image of `f` is regular and such that `S` and `T` have
the same quotients by every power of `f`, for example the completion along `f`. If `f` is a band
divisor over `R` then so is its image in `T`, and a submodule of `Tⁿ` containing `f ^ e Tⁿ` is
finite projective exactly when its inverse image in `Sⁿ` is: lattices in a band over the curve and
over the disc agree.

## Main results

* `BeilinsonDrinfeldGrassmannian.IsBandDivisor.of_completion`
* `BeilinsonDrinfeldGrassmannian.IsBandDivisor.projective_iff_comap`
-/

namespace BeilinsonDrinfeldGrassmannian

variable {R S T : Type*} [CommRing R] [CommRing S] [CommRing T] [Algebra R S] [Algebra R T]
  [Algebra S T] [IsScalarTower R S T] {f : S} {n : ℕ}

/-- `T` has the quotients of `S` by the powers of `f`, and `f` is regular in it. -/
structure IsPowerCompletion (f : S) (T : Type*) [CommRing T] [Algebra S T] : Prop where
  /-- The image of `f` is regular. -/
  regular : ∀ t, algebraMap S T f * t = 0 → t = 0
  /-- Every element of `T` is one of `S` modulo a power of `f`. -/
  surjective : ∀ (e : ℕ) (t : T), ∃ s, t - algebraMap S T s ∈ Ideal.span {algebraMap S T f ^ e}
  /-- Powers of `f` divide in `S` what they divide in `T`. -/
  dvd : ∀ (e : ℕ) (s : S), algebraMap S T s ∈ Ideal.span {algebraMap S T f ^ e} →
    s ∈ Ideal.span {f ^ e}

variable (hT : IsPowerCompletion f T)
include hT

/-- The quotients by the powers of `f` agree over the base. -/
theorem IsPowerCompletion.nonempty_quotientEquiv (e : ℕ) :
    Nonempty ((S ⧸ Ideal.span {f ^ e}) ≃ₗ[R] T ⧸ Ideal.span {algebraMap S T f ^ e}) := by
  let φ : S →ₗ[R] T ⧸ Ideal.span {algebraMap S T f ^ e} :=
    ((Ideal.Quotient.mkₐ R _).comp (IsScalarTower.toAlgHom R S T)).toLinearMap
  have hker : LinearMap.ker φ = (Ideal.span {f ^ e}).restrictScalars R := by
    ext s
    show Ideal.Quotient.mk _ (algebraMap S T s) = 0 ↔ s ∈ Ideal.span {f ^ e}
    rw [Ideal.Quotient.eq_zero_iff_mem]
    refine ⟨hT.dvd e s, fun hs => ?_⟩
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hs
    exact Ideal.mem_span_singleton'.2 ⟨algebraMap S T c, by rw [map_mul, map_pow]⟩
  have hsurj : Function.Surjective φ := fun y => by
    obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨s, hs⟩ := hT.surjective e t
    exact ⟨s, (Ideal.Quotient.eq.2 hs).symm⟩
  exact ⟨(Submodule.Quotient.restrictScalarsEquiv R (Ideal.span {f ^ e})).symm ≪≫ₗ
    (Submodule.quotEquivOfEq _ _ hker.symm) ≪≫ₗ φ.quotKerEquivOfSurjective hsurj⟩

variable {e : ℕ} {L : Submodule T (Fin n → T)}

/-- A submodule containing `f ^ e Tⁿ` and its inverse image in `Sⁿ` have the same quotient. -/
theorem IsPowerCompletion.nonempty_quotientPiEquiv
    (hle : ∀ v : Fin n → T, algebraMap S T f ^ e • v ∈ L) :
    Nonempty (((Fin n → S) ⧸ (L.restrictScalars S).comap ((Algebra.linearMap S T).compLeft (Fin n)))
      ≃ₗ[R] ((Fin n → T) ⧸ L)) := by
  let φ : (Fin n → S) →ₗ[R] (Fin n → T) ⧸ L :=
    (L.mkQ.restrictScalars R).comp
      (((Algebra.linearMap S T).compLeft (Fin n)).restrictScalars R)
  have hker : LinearMap.ker φ =
      ((L.restrictScalars S).comap ((Algebra.linearMap S T).compLeft (Fin n))).restrictScalars R :=
    Submodule.ext fun s => Submodule.Quotient.mk_eq_zero L
  have hsurj : Function.Surjective φ := fun y => by
    obtain ⟨w, rfl⟩ := Submodule.mkQ_surjective L y
    choose s hs using fun i => hT.surjective e (w i)
    choose c hc using fun i => Ideal.mem_span_singleton'.1 (hs i)
    refine ⟨s, ((Submodule.Quotient.eq L).2 ?_).symm⟩
    convert hle c using 1
    funext i
    show w i - algebraMap S T (s i) = algebraMap S T f ^ e * c i
    rw [← hc i, mul_comm]
  exact ⟨(Submodule.Quotient.restrictScalarsEquiv R _).symm ≪≫ₗ
    (Submodule.quotEquivOfEq _ _ hker.symm) ≪≫ₗ φ.quotKerEquivOfSurjective hsurj⟩

/-- If the inverse image in `Sⁿ` is finite projective, so is the submodule of `Tⁿ`. -/
theorem IsPowerCompletion.projective_of_comap
    (hle : ∀ v : Fin n → T, algebraMap S T f ^ e • v ∈ L)
    [Module.Projective S
      ((L.restrictScalars S).comap ((Algebra.linearMap S T).compLeft (Fin n)))]
    [Module.Finite S ((L.restrictScalars S).comap ((Algebra.linearMap S T).compLeft (Fin n)))] :
    Module.Projective T L ∧ Module.Finite T L := by
  classical
  set g := algebraMap S T f ^ e
  set L₀ := (L.restrictScalars S).comap ((Algebra.linearMap S T).compLeft (Fin n))
  let a : (Fin n → S) → Fin n → T := fun s i => algebraMap S T (s i)
  have hreg : ∀ t, g * t = 0 → t = 0 := by
    intro t
    suffices ∀ j : ℕ, algebraMap S T f ^ j * t = 0 → t = 0 from this e
    intro j
    induction j with
    | zero => simp
    | succ j ih => exact fun h => ih (hT.regular _ (by rwa [← mul_assoc, ← pow_succ']))
  obtain ⟨m, p, hp⟩ := Module.Finite.exists_fin' S L₀
  obtain ⟨σ, hσ⟩ := Module.projective_lifting_property p LinearMap.id hp
  let E : Fin n → L₀ := fun i => ⟨fun l => (Pi.single i (f ^ e) : Fin n → S) l, by
    show a (Pi.single i (f ^ e)) ∈ L
    convert hle (Pi.single i 1) using 1
    funext l
    by_cases h : l = i
    · subst h; simp [a, g]
    · simp [a, Pi.single_eq_of_ne h]⟩
  let v : Fin m → L := fun b => ⟨a (p (Pi.single b 1) : Fin n → S), (p (Pi.single b 1)).2⟩
  -- every element is one from `L₀` plus a multiple of `g`
  have hdec : ∀ y ∈ L, ∃ x : L₀, ∃ c : Fin n → T, y = a x + g • c := by
    intro y hy
    choose s hs using fun i => hT.surjective e (y i)
    choose c hc using fun i => Ideal.mem_span_singleton'.1 (hs i)
    have hy' : y = a s + g • c := funext fun i => by
      show y i = algebraMap S T (s i) + g * c i
      rw [mul_comm, hc i, add_sub_cancel]
    refine ⟨⟨s, ?_⟩, c, hy'⟩
    show a s ∈ L
    have := L.sub_mem hy (hle c)
    rwa [hy', add_sub_cancel_right] at this
  have hscale : ∀ x : L₀, f ^ e • x = ∑ i, (x : Fin n → S) i • E i := fun x =>
    Subtype.ext <| funext fun l => by
      simp only [Submodule.coe_smul, Submodule.coe_sum, Finset.sum_apply, Pi.smul_apply, E,
        smul_eq_mul]
      rw [Finset.sum_eq_single l (fun i _ hi => by simp [Pi.single_eq_of_ne' hi]) (by simp),
        Pi.single_eq_same, mul_comm]
  let ω : Fin m → (Fin n → T) →ₗ[T] T := fun b =>
    ∑ i, algebraMap S T (σ (E i) b) • LinearMap.proj i
  have hω : ∀ b (y : Fin n → T), ω b y = ∑ i, algebraMap S T (σ (E i) b) * y i := fun b y => by
    simp [ω, Algebra.smul_def]
  have hdiv : ∀ b, ∀ y ∈ L, ∃ t, ω b y = g * t := by
    intro b y hy
    obtain ⟨x, c, rfl⟩ := hdec y hy
    refine ⟨algebraMap S T (σ x b) + ω b c, ?_⟩
    rw [map_add, map_smul, smul_eq_mul, mul_add, add_left_inj]
    show ω b (a x) = algebraMap S T f ^ e * _
    rw [← map_pow, ← map_mul, ← smul_eq_mul,
      ← Pi.smul_apply, ← map_smul, hscale x, map_sum, Finset.sum_apply, map_sum, hω]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, Pi.smul_apply, smul_eq_mul, map_mul, mul_comm]
  choose t ht using hdiv
  have huniq : ∀ x y, g * x = g * y → x = y := fun x y h =>
    sub_eq_zero.1 (hreg _ (by rw [mul_sub, h, sub_self]))
  let α : L →ₗ[T] Fin m → T :=
    { toFun := fun y b => t b y y.2
      map_add' := fun y z => funext fun b => huniq _ _ <| by
        rw [← ht, Pi.add_apply, mul_add, ← ht, ← ht]
        exact map_add (ω b) _ _
      map_smul' := fun r y => funext fun b => huniq _ _ <| by
        rw [← ht, Pi.smul_apply, RingHom.id_apply, smul_eq_mul, mul_left_comm, ← ht]
        exact map_smul (ω b) r _ }
  let β : (Fin m → T) →ₗ[T] L := ∑ b, (LinearMap.toSpanSingleton T L (v b)) ∘ₗ LinearMap.proj b
  have hβα : β ∘ₗ α = LinearMap.id := by
    refine LinearMap.ext fun y => Subtype.ext (funext fun l => huniq _ _ ?_)
    simp only [β, LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.proj_apply,
      LinearMap.toSpanSingleton_apply, Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, Finset.mul_sum, LinearMap.id_apply]
    have hE : ∀ i, (E i : Fin n → S) l = ∑ b, σ (E i) b * (p (Pi.single b 1) : Fin n → S) l := by
      intro i
      conv_lhs => rw [← LinearMap.id_apply (R := S) (E i), ← hσ, LinearMap.comp_apply,
        pi_eq_sum_univ' (σ (E i)), map_sum, Submodule.coe_sum, Finset.sum_apply]
      exact Finset.sum_congr rfl fun b _ => by rw [map_smul]; rfl
    calc ∑ b, g * (α y b * (v b : Fin n → T) l)
        = ∑ b, (∑ i, algebraMap S T (σ (E i) b) * (y : Fin n → T) i) * (v b : Fin n → T) l :=
          Finset.sum_congr rfl fun b _ => by
            rw [← mul_assoc, ← hω, ht b y y.2]
            rfl
      _ = ∑ i, (y : Fin n → T) i * algebraMap S T ((E i : Fin n → S) l) := by
        simp only [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hE i, map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        simp only [v, a, map_mul]
        ring
      _ = g * (y : Fin n → T) l := by
        rw [Finset.sum_eq_single l (fun i _ hi => by simp [E, Pi.single_eq_of_ne' hi]) (by simp)]
        simp [E, g, mul_comm]
  exact ⟨Module.Projective.of_split α β hβα,
    Module.Finite.of_surjective β fun x => ⟨α x, LinearMap.congr_fun hβα x⟩⟩

variable (hf : IsBandDivisor R f)
include hf

omit hT in
/-- A band divisor is one in every completion along it. -/
theorem IsBandDivisor.of_completion (hT : IsPowerCompletion f T) :
    IsBandDivisor R (algebraMap S T f) where
  regular := hT.regular
  projective_quotient e := by
    have := hf.projective_quotient e
    obtain ⟨E⟩ := hT.nonempty_quotientEquiv (R := R) e
    exact .of_equiv E
  finite_quotient e := by
    have := hf.finite_quotient e
    obtain ⟨E⟩ := hT.nonempty_quotientEquiv (R := R) e
    exact .equiv E
  projective_of_projective_quotient n e L hle hp hfin := by
    obtain ⟨E⟩ := hT.nonempty_quotientPiEquiv (R := R) hle
    obtain ⟨_, _⟩ := hf.projective_of_projective_quotient n e
      ((L.restrictScalars S).comap ((Algebra.linearMap S T).compLeft (Fin n))) (fun v => by
        show (fun i => algebraMap S T ((f ^ e • v) i)) ∈ L
        convert hle (fun i => algebraMap S T (v i)) using 1
        funext i
        simp)
      (.of_equiv E.symm) (.equiv E.symm)
    exact hT.projective_of_comap hle

/-- A submodule of `Tⁿ` in a band is finite projective exactly when its inverse image in `Sⁿ`
is. -/
theorem IsBandDivisor.projective_iff_comap
    (hle : ∀ v : Fin n → T, algebraMap S T f ^ e • v ∈ L) :
    Module.Projective T L ∧ Module.Finite T L ↔
      Module.Projective S
          ((L.restrictScalars S).comap ((Algebra.linearMap S T).compLeft (Fin n))) ∧
        Module.Finite S
          ((L.restrictScalars S).comap ((Algebra.linearMap S T).compLeft (Fin n))) := by
  refine ⟨fun h => ?_, fun ⟨_, _⟩ => hT.projective_of_comap hle⟩
  obtain ⟨_, _⟩ := ((hf.of_completion hT).projective_iff hle).1 h
  obtain ⟨E⟩ := hT.nonempty_quotientPiEquiv (R := R) hle
  refine (hf.projective_iff (e := e) fun v => ?_).2 ⟨.of_equiv E.symm, .equiv E.symm⟩
  show (fun i => algebraMap S T ((f ^ e • v) i)) ∈ L
  convert hle (fun i => algebraMap S T (v i)) using 1
  funext i
  simp

end BeilinsonDrinfeldGrassmannian
