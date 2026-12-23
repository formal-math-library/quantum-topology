import Canon.Lemmas.LanglandsStatement.Hecke.LatticeBand
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.RingTheory.Finiteness.Ideal
import Mathlib.RingTheory.Finiteness.Projective
import Mathlib.RingTheory.TensorProduct.Quotient

/-!
# Band ideals

A band ideal of an algebra `S` over the parameters `R`, with `S → K`, is an ideal like that of a
family of divisors, finite over the parameters, in the functions on its affine disc, `K` being the
functions off the divisor.  The ideal need not be principal.  Regularity of elements of `K` is
then a closed condition on the parameters, and a submodule of a finite projective module that
contains a power of the ideal and has quotient projective over the parameters is projective.

## Main definitions

* `BeilinsonDrinfeldGrassmannian.IsBandIdeal`: band ideals.

## Main results

* `BeilinsonDrinfeldGrassmannian.IsBandIdeal.exists_inverse_family`
* `BeilinsonDrinfeldGrassmannian.IsBandIdeal.exists_ideal_mem_range_iff`
* `BeilinsonDrinfeldGrassmannian.IsBandIdeal.projective_of_quotient`
* `BeilinsonDrinfeldGrassmannian.IsBandIdeal.quotient_of_projective`
-/

noncomputable section

universe u

open scoped TensorProduct

namespace BeilinsonDrinfeldGrassmannian

/-- An ideal of `S` that is the unit ideal in `K ⊇ S`, by powers of which everything in `K` is
multiplied into `S`, with finite projective powers, quotients finite projective over `R`, and
projective submodules for projective quotients that it supports. -/
structure IsBandIdeal (R : Type*) {S : Type*} (K : Type*) [CommRing R] [CommRing S] [CommRing K]
    [Algebra R S] [Algebra S K] (I : Ideal S) : Prop where
  /-- Functions are functions off the divisor. -/
  injective : Function.Injective (algebraMap S K)
  /-- The divisor is invisible in `K`. -/
  map_eq_top : I.map (algebraMap S K) = ⊤
  /-- Poles have bounded order. -/
  exists_pow_mul_mem :
    ∀ x : K, ∃ N, ∀ t ∈ I ^ N, algebraMap S K t * x ∈ (algebraMap S K).range
  /-- The ideal is finitely generated. -/
  fg : I.FG
  /-- Its powers are projective. -/
  projective_pow : ∀ e : ℕ, Module.Projective S ↥(I ^ e)
  /-- Its multiples are finite over the base. -/
  finite_quotient : ∀ e : ℕ, Module.Finite R (S ⧸ I ^ e)
  /-- Its multiples are projective over the base. -/
  projective_quotient : ∀ e : ℕ, Module.Projective R (S ⧸ I ^ e)
  /-- Kernels of quotients that it supports are finite projective. -/
  projective_of_projective_quotient : ∀ (n e : ℕ) (L : Submodule S (Fin n → S)),
    (∀ t ∈ I ^ e, ∀ v : Fin n → S, t • v ∈ L) → Module.Projective R ((Fin n → S) ⧸ L) →
      Module.Finite R ((Fin n → S) ⧸ L) → Module.Projective S L ∧ Module.Finite S L

namespace IsBandIdeal

variable {R S K : Type u} [CommRing R] [CommRing S] [CommRing K] [Algebra R S] [Algebra S K]
  {I : Ideal S} (hI : IsBandIdeal R K I)

include hI

/-- The powers of the ideal are invertible in `K`: they have finitely many elements and as many
elements of `K` integral on the power, with product sum one. -/
theorem exists_inverse_family (e : ℕ) :
    ∃ (m : ℕ) (t : Fin m → S) (q : Fin m → K), (∀ j, t j ∈ I ^ e) ∧
      (∀ j, ∀ s ∈ I ^ e, algebraMap S K s * q j ∈ (algebraMap S K).range) ∧
      ∑ j, algebraMap S K (t j) * q j = 1 := by
  classical
  have := hI.projective_pow e
  have : Module.Finite S ↥(I ^ e) := Module.Finite.iff_fg.2 (hI.fg.pow)
  obtain ⟨n, p, hp⟩ := Module.Finite.exists_fin' S ↥(I ^ e)
  obtain ⟨σ, hσ⟩ := Module.projective_lifting_property p LinearMap.id hp
  let t : Fin n → ↥(I ^ e) := fun j => p (Pi.single j 1)
  have hone : (1 : K) ∈ (I ^ e).map (algebraMap S K) := by
    rw [Ideal.map_pow, hI.map_eq_top, Ideal.top_pow]
    trivial
  obtain ⟨c, hc, h1⟩ : ∃ (ι : Finset ↥(I ^ e)) (a : ↥(I ^ e) → K),
      ∑ s ∈ ι, a s * algebraMap S K s = 1 := by
    rw [Ideal.map, Set.image_eq_range] at hone
    obtain ⟨a, ha⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hone
    exact ⟨a.support, a, by simpa [Finsupp.sum] using ha⟩
  refine ⟨n, fun j => t j, fun j => ∑ s ∈ c, hc s * algebraMap S K (σ s j), fun j => (t j).2,
    fun j s hs => ⟨σ ⟨s, hs⟩ j, ?_⟩, ?_⟩
  · have hcomm : ∀ s' : ↥(I ^ e), algebraMap S K (σ ⟨s, hs⟩ j) * algebraMap S K s' =
        algebraMap S K s * algebraMap S K (σ s' j) := fun s' => by
      rw [← map_mul, ← map_mul, mul_comm (σ ⟨s, hs⟩ j)]
      refine congrArg (algebraMap S K) ?_
      exact (congrFun (map_smul σ (s' : S) ⟨s, hs⟩) j).symm.trans
        ((congrFun (congrArg σ (Subtype.ext (mul_comm _ _) :
          (s' : S) • (⟨s, hs⟩ : ↥(I ^ e)) = s • s')) j).trans (congrFun (map_smul σ s s') j))
    calc algebraMap S K (σ ⟨s, hs⟩ j)
        = algebraMap S K (σ ⟨s, hs⟩ j) * ∑ s' ∈ c, hc s' * algebraMap S K s' := by
          rw [h1, mul_one]
      _ = _ := by
          simp only [Finset.mul_sum, mul_left_comm _ (hc _), hcomm]
  · have hid : ∀ s : ↥(I ^ e), ∑ j, σ s j * (t j : S) = s := fun s => by
      have := congrArg Subtype.val (LinearMap.congr_fun hσ s)
      rw [LinearMap.comp_apply, pi_eq_sum_univ' (σ s), map_sum] at this
      simp only [map_smul, Submodule.coe_sum, Submodule.coe_smul, smul_eq_mul,
        LinearMap.id_apply] at this
      exact this
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Eq.trans (Finset.sum_congr rfl fun s _ => ?_) h1
    conv_rhs => rw [← hid s]
    simp only [map_sum, map_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring

/-- A function off the divisor is regular when its multiples by a generating family of a power
of the ideal lie in that power. -/
theorem mem_range_iff (e : ℕ) {ι : Type*} {t : ι → S} (ht : Ideal.span (Set.range t) = I ^ e)
    (x : K) : x ∈ (algebraMap S K).range ↔
      ∀ l, algebraMap S K (t l) * x ∈ algebraMap S K '' (I ^ e : Ideal S) := by
  constructor
  · rintro ⟨s, rfl⟩ l
    exact ⟨t l * s, Ideal.mul_mem_right _ _ (ht.le (Ideal.subset_span ⟨l, rfl⟩)), map_mul _ _ _⟩
  · intro h
    obtain ⟨m, t', q, ht', hq, h1⟩ := hI.exists_inverse_family e
    have hall : ∀ s ∈ I ^ e, algebraMap S K s * x ∈ algebraMap S K '' (I ^ e : Ideal S) := by
      intro s hs
      rw [← ht] at hs
      induction hs using Submodule.span_induction with
      | mem s hs => obtain ⟨l, rfl⟩ := hs; exact h l
      | zero => exact ⟨0, zero_mem _, by simp⟩
      | add a b _ _ ha hb =>
        obtain ⟨a', ha', ea⟩ := ha
        obtain ⟨b', hb', eb⟩ := hb
        exact ⟨a' + b', add_mem ha' hb', by rw [map_add, ea, eb, map_add, add_mul]⟩
      | smul c a _ ha =>
        obtain ⟨a', ha', ea⟩ := ha
        exact ⟨c * a', Ideal.mul_mem_left _ _ ha',
          by rw [map_mul, ea, smul_eq_mul, map_mul, mul_assoc]⟩
    have hterm : ∀ j, algebraMap S K (t' j) * q j * x ∈ (algebraMap S K).range := fun j => by
      obtain ⟨a, ha, ea⟩ := hall _ (ht' j)
      rw [mul_right_comm, ← ea]
      exact hq j a ha
    rw [← one_mul x, ← h1, Finset.sum_mul]
    exact sum_mem fun j _ => hterm j

/-- **Regularity of a function off the divisor is a closed condition on the parameters.** -/
theorem exists_ideal_mem_range_iff (x : K) :
    ∃ 𝔞 : Ideal R, ∀ (R' S' K' : Type u) [CommRing R'] [CommRing S'] [CommRing K'] [Algebra R R']
      [Algebra R' S'] [Algebra S S'] [Algebra S' K'] (I' : Ideal S') (ψ : K →+* K'),
      IsBandIdeal R' K' I' → I.map (algebraMap S S') = I' →
      (∀ s, ψ (algebraMap S K s) = algebraMap S' K' (algebraMap S S' s)) →
      (∀ (e : ℕ), ∃ θ : R' ⊗[R] (S ⧸ I ^ e) →+ S' ⧸ I' ^ e, Function.Injective θ ∧
        ∀ s, θ (1 ⊗ₜ Ideal.Quotient.mk _ s) = Ideal.Quotient.mk _ (algebraMap S S' s)) →
      (ψ x ∈ (algebraMap S' K').range ↔ 𝔞 ≤ RingHom.ker (algebraMap R R')) := by
  obtain ⟨N, hN⟩ := hI.exists_pow_mul_mem x
  obtain ⟨m, t, ht⟩ := Submodule.fg_iff_exists_fin_generating_family.1 (hI.fg.pow (n := N))
  choose a ha using fun l => hN (t l) (ht.le (Submodule.subset_span ⟨l, rfl⟩))
  have := hI.projective_quotient N
  refine ⟨Ideal.span (Set.range fun p : Fin m × ((S ⧸ I ^ N) →ₗ[R] R) =>
    p.2 (Ideal.Quotient.mk (I ^ N) (a p.1))), fun R' S' K' _ _ _ _ _ _ _ I' ψ hI' hmap hψ hθ => ?_⟩
  obtain ⟨θ, hθ, hθmk⟩ := hθ N
  refine Iff.trans ?_ (Module.Projective.tmul_eq_zero_iff_span_coord_le_ker
    (fun l => Ideal.Quotient.mk (I ^ N) (a l)) R')
  have ht' : Ideal.span (Set.range fun l => algebraMap S S' (t l)) = I' ^ N := by
    rw [← hmap, ← Ideal.map_pow, ← ht]
    exact ((Ideal.map_span _ _).trans (by rw [← Set.range_comp]; rfl)).symm
  rw [hI'.mem_range_iff N ht']
  refine forall_congr' fun l => ?_
  have hl : algebraMap S' K' (algebraMap S S' (t l)) * ψ x =
      algebraMap S' K' (algebraMap S S' (a l)) := by
    rw [← hψ, ← map_mul, ← ha l, hψ]
  rw [hl, (hI'.injective).mem_set_image, SetLike.mem_coe, ← Ideal.Quotient.eq_zero_iff_mem,
    ← hθmk]
  exact map_eq_zero_iff θ hθ

/-- A submodule of a finite projective module that contains the multiples by a power of the
ideal and has quotient finite projective over the parameters is finite projective. -/
theorem projective_of_quotient {E : Type u} [AddCommGroup E] [Module S E] [Module R E]
    [IsScalarTower R S E] [Module.Projective S E] [Module.Finite S E] {e : ℕ}
    {L : Submodule S E} (hle : ∀ t ∈ I ^ e, ∀ v : E, t • v ∈ L) [Module.Projective R (E ⧸ L)]
    [Module.Finite R (E ⧸ L)] : Module.Projective S L ∧ Module.Finite S L := by
  obtain ⟨n, p, hp⟩ := Module.Finite.exists_fin' S E
  obtain ⟨σ, hσ⟩ := Module.projective_lifting_property p LinearMap.id hp
  let L' : Submodule S (Fin n → S) := L.comap p
  have hq : Function.Surjective (L.mkQ ∘ₗ p) := L.mkQ_surjective.comp hp
  have hk : LinearMap.ker (L.mkQ ∘ₗ p) = L' := by rw [LinearMap.ker_comp, Submodule.ker_mkQ]
  let eq : ((Fin n → S) ⧸ L') ≃ₗ[R] E ⧸ L :=
    ((Submodule.quotEquivOfEq _ _ hk.symm).trans
      ((L.mkQ ∘ₗ p).quotKerEquivOfSurjective hq)).restrictScalars R
  obtain ⟨_, _⟩ := hI.projective_of_projective_quotient n e L'
    (fun t ht v => show p (t • v) ∈ L by rw [map_smul]; exact hle t ht (p v))
    (.of_equiv eq.symm) (.equiv eq.symm)
  have hσp : ∀ v : E, p (σ v) = v := fun v => LinearMap.congr_fun hσ v
  let i : L →ₗ[S] L' := (σ ∘ₗ L.subtype).codRestrict L' fun v => by
    show p (σ v) ∈ L
    rw [hσp]
    exact v.2
  let r : L' →ₗ[S] L := (p ∘ₗ L'.subtype).codRestrict L fun v => v.2
  have hri : r ∘ₗ i = LinearMap.id := LinearMap.ext fun v => Subtype.ext (hσp v)
  exact ⟨Module.Projective.of_split i r hri,
    Module.Finite.of_surjective r fun v => ⟨i v, LinearMap.congr_fun hri v⟩⟩

/-- The powers of the ideal have elements and functionals on them that add up to one. -/
theorem exists_dual_family (e : ℕ) :
    ∃ (m : ℕ) (t : Fin m → ↥(I ^ e)) (d : Fin m → ↥(I ^ e) →ₗ[S] S),
      ∑ j, d j (t j) = 1 := by
  obtain ⟨m, t, q, ht, hq, h1⟩ := hI.exists_inverse_family e
  choose d hd using fun j (s : ↥(I ^ e)) => hq j s s.2
  refine ⟨m, fun j => ⟨t j, ht j⟩, fun j =>
    { toFun := d j
      map_add' := fun a b => hI.injective ?_
      map_smul' := fun b s => hI.injective ?_ }, hI.injective ?_⟩
  · rw [map_add, hd, hd, hd, Submodule.coe_add, map_add, add_mul]
  · rw [RingHom.id_apply, smul_eq_mul, map_mul, hd, hd, Submodule.coe_smul, smul_eq_mul, map_mul,
      mul_assoc]
  · rw [map_sum, map_one, ← h1]
    exact Finset.sum_congr rfl fun j _ => hd j ⟨t j, ht j⟩

omit hI in
/-- A functional on an ideal with quotient projective over the parameters extends, linearly over
them, to the division of a projective module by the ideal. -/
theorem exists_division {E : Type u} [AddCommGroup E] [Module S E] [Module R E]
    [IsScalarTower R S E] [Module.Projective S E] [Module.Finite S E] (J : Ideal S)
    [Module.Projective R (S ⧸ J)] (D : ↥J →ₗ[S] S) :
    ∃ Φ : E →ₗ[R] E, ∀ (a : J) (w : E), Φ ((a : S) • w) = D a • w := by
  obtain ⟨σ, hσ⟩ := Module.projective_lifting_property ((Submodule.mkQ J).restrictScalars R)
    (LinearMap.id : (S ⧸ J) →ₗ[R] S ⧸ J) (Submodule.mkQ_surjective _)
  have hsub : ∀ b : S, b - σ (Submodule.mkQ J b) ∈ J := fun b =>
    (Submodule.Quotient.mk_eq_zero _).1 (by
      show Submodule.mkQ J (b - σ (Submodule.mkQ J b)) = 0
      rw [map_sub]
      exact sub_eq_zero.2 (LinearMap.congr_fun hσ _).symm)
  let τ : S →ₗ[R] ↥J :=
    (LinearMap.id - σ ∘ₗ (Submodule.mkQ J).restrictScalars R).codRestrict (J.restrictScalars R)
      hsub
  have hτ : ∀ a : J, τ a = a := fun a => Subtype.ext (by
    show (a : S) - σ (Submodule.mkQ J a) = a
    rw [show Submodule.mkQ J (a : S) = 0 from (Submodule.Quotient.mk_eq_zero _).2 a.2,
      map_zero, sub_zero])
  obtain ⟨N, p, hp⟩ := Module.Finite.exists_fin' S E
  obtain ⟨i, hi⟩ := Module.projective_lifting_property p LinearMap.id hp
  refine ⟨p.restrictScalars R ∘ₗ (D.restrictScalars R ∘ₗ τ).compLeft (Fin N) ∘ₗ
    i.restrictScalars R, fun a w => ?_⟩
  refine Eq.trans ?_ (congrArg (D a • ·) (LinearMap.congr_fun hi w))
  show p (fun b => D (τ (i ((a : S) • w) b))) = D a • p (i w)
  rw [← map_smul]
  refine congrArg p (funext fun b => ?_)
  have ha : i ((a : S) • w) b = ((i w b • a : ↥J) : S) := by
    rw [map_smul, Pi.smul_apply, Submodule.coe_smul, smul_eq_mul, smul_eq_mul, mul_comm]
  rw [ha, hτ, map_smul, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_comm]

/-- A finite projective submodule of a finite projective module that contains the multiples by a
power of the ideal has quotient finite projective over the parameters: division by the power
makes the quotient a direct summand of a sum of copies of the functions on its multiple. -/
theorem quotient_of_projective {E : Type u} [AddCommGroup E] [Module S E] [Module R E]
    [IsScalarTower R S E] [Module.Projective S E] [Module.Finite S E] {e : ℕ}
    {L : Submodule S E} (hle : ∀ t ∈ I ^ e, ∀ v : E, t • v ∈ L) [Module.Projective S L]
    [Module.Finite S L] : Module.Projective R (E ⧸ L) ∧ Module.Finite R (E ⧸ L) := by
  classical
  obtain ⟨m, t, d, h1⟩ := hI.exists_dual_family e
  have := hI.projective_quotient e
  have := hI.finite_quotient e
  generalize I ^ e = J at *
  choose Φ hΦ using fun j => exists_division (R := R) (E := E) J (d j)
  obtain ⟨σ, hσ⟩ := Module.projective_lifting_property ((Submodule.mkQ J).restrictScalars R)
    (LinearMap.id : (S ⧸ J) →ₗ[R] S ⧸ J) (Submodule.mkQ_surjective _)
  obtain ⟨M, p, hp⟩ := Module.Finite.exists_fin' S L
  obtain ⟨s, hs⟩ := Module.projective_lifting_property p LinearMap.id hp
  -- multiplication into the submodule, in coordinates
  let T : Fin m → E →ₗ[S] Fin M → S := fun j =>
    s ∘ₗ ((t j : S) • LinearMap.id).codRestrict L (hle _ (t j).2)
  have hT : ∀ j (w : E), (p (T j w) : E) = (t j : S) • w := fun j w =>
    congrArg Subtype.val (LinearMap.congr_fun hs _)
  let α₀ : E →ₗ[S] Fin m → Fin M → S ⧸ J :=
    LinearMap.pi fun j => (Submodule.mkQ J).compLeft (Fin M) ∘ₗ T j
  have hα₀ : L ≤ LinearMap.ker α₀ := fun w hw => funext fun j => funext fun a => by
    show Submodule.mkQ J (T j w a) = 0
    have hTw : T j w = (t j : S) • s ⟨w, hw⟩ := by
      rw [← map_smul]
      rfl
    rw [hTw]
    exact (Submodule.Quotient.mk_eq_zero _).2 (Ideal.mul_mem_right _ _ (t j).2)
  let β₀ : Fin m → (Fin M → S) →ₗ[R] E ⧸ L := fun j =>
    L.mkQ.restrictScalars R ∘ₗ Φ j ∘ₗ L.subtype.restrictScalars R ∘ₗ p.restrictScalars R
  -- the division kills what lies in the power
  have hβ₀ : ∀ j (r : Fin M → S), (∀ a, r a ∈ J) → β₀ j r = 0 := fun j r hr => by
    rw [pi_eq_sum_univ' r, map_sum]
    refine Finset.sum_eq_zero fun a _ => (Submodule.Quotient.mk_eq_zero L).2 ?_
    show Φ j ((p (r a • _) : L) : E) ∈ L
    rw [map_smul, Submodule.coe_smul, hΦ j ⟨r a, hr a⟩]
    exact L.smul_mem _ (p _).2
  let β : (Fin m → Fin M → S ⧸ J) →ₗ[R] E ⧸ L :=
    ∑ j, β₀ j ∘ₗ σ.compLeft (Fin M) ∘ₗ LinearMap.proj j
  have hβα : β ∘ₗ (L.liftQ α₀ hα₀).restrictScalars R = LinearMap.id := by
    refine LinearMap.ext fun z => ?_
    obtain ⟨w, rfl⟩ := Submodule.mkQ_surjective L z
    have hterm : ∀ j, β₀ j (σ.compLeft (Fin M) (α₀ w j)) = L.mkQ (d j (t j) • w) := fun j => by
      refine Eq.trans (sub_eq_zero.1 (((β₀ j).map_sub _ (T j w)).symm.trans
        (hβ₀ j _ fun a => (Submodule.Quotient.eq _).1 (LinearMap.congr_fun hσ _)))) ?_
      show L.mkQ (Φ j (p (T j w) : E)) = _
      rw [hT, hΦ]
    show β (α₀ w) = _
    simp only [β, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply, hterm,
      LinearMap.id_apply]
    rw [← map_sum, ← Finset.sum_smul, h1, one_smul]
  have : Module.Projective R (Fin M → S ⧸ J) :=
    .of_equiv (DirectSum.linearEquivFunOnFintype R (Fin M) fun _ => S ⧸ J)
  have : Module.Projective R (Fin m → Fin M → S ⧸ J) :=
    .of_equiv (DirectSum.linearEquivFunOnFintype R (Fin m) fun _ => Fin M → S ⧸ J)
  exact ⟨Module.Projective.of_split _ β hβα,
    Module.Finite.of_surjective β fun x => ⟨_, LinearMap.congr_fun hβα x⟩⟩

end IsBandIdeal

end BeilinsonDrinfeldGrassmannian
