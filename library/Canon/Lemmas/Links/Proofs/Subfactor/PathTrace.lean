import Canon.Lemmas.Subfactor.PathMarkov
import Canon.Published.Subfactor.JonesSequence

/-!
# The Markov trace of the path model

The path model on the line graph with vertices `1, …, r - 1` gives a sequence of projections and, as
the limit of the traces of its levels, a functional `Subfactor.PathTower.pathTr` on the algebra that
they generate. The projections satisfy the relations of Jones on the walks of the graph. So they
become a sequence of Jones projections, with the parameter `τ = (4 cos² (π / r))⁻¹`, in the quotient
by the elements that vanish on the walks. There the functional is the only Markov trace, and its
values are those of every Markov trace with this parameter.

## Main definitions

* `Published.Links.PathTrace.nullIdeal`: the ideal of the elements that vanish on the walks.

## Main results

* `Published.Links.PathTrace.pathTr`: a functional on the quotient is a Markov trace exactly when it
  comes from `Subfactor.PathTower.pathTr`.
* `Published.Links.PathTrace.exists_apply_toQuotient_eq`: the functional comes from the quotient.
* `Published.Links.PathTrace.tr_lift`: the values of an arbitrary Markov trace.
-/

open Set Subfactor.PathTower Subfactor.PathLevel
open Subfactor.MarkovSequence (alg alg_mono exists_mem_alg_Ico mid_induction)

noncomputable section

namespace Published.Links.PathTrace

open Published.Subfactor

/-! ### Uniqueness of Markov traces -/

section Unique

variable {A : Type*} [Ring A] [Algebra ℂ A] {τ : ℝ} {e : ℕ → A} {φ ψ : A →ₗ[ℂ] ℂ}

/-- Two Markov traces of a sequence of Jones projections agree on the algebra that the projections
generate. -/
theorem eq_of_mem_adjoin (hφ : IsMarkovSequence (τ : ℂ) e φ) (hψ : IsMarkovSequence (τ : ℂ) e ψ)
    {x : A} (hx : x ∈ Algebra.adjoin ℂ (range e)) : φ x = ψ x := by
  have hs : _root_.Subfactor.MarkovSequence.IsJonesSequence e τ :=
    ⟨hφ.isIdempotentElem, hφ.mul_succ_mul, hφ.succ_mul_mul, hφ.commute⟩
  have hx' : x ∈ alg e (Ici 0) := by rwa [alg, show Ici 0 = univ from Ici_bot, image_univ]
  obtain ⟨m, -, hm⟩ := exists_mem_alg_Ico hx'
  clear hx hx'
  induction m generalizing x with
  | zero =>
    rw [alg, Ico_self, image_empty, Algebra.adjoin_empty, Algebra.mem_bot] at hm
    obtain ⟨c, rfl⟩ := hm
    rw [Algebra.algebraMap_eq_smul_one, map_smul, map_smul, hφ.map_one, hψ.map_one]
  | succ m ih =>
    have h {χ : A →ₗ[ℂ] ℂ} (hχ : IsMarkovSequence (τ : ℂ) e χ) {a b : A} (ha : a ∈ alg e (Ico 0 m))
        (hb : b ∈ alg e (Ico 0 m)) : χ (a * e m * b) = τ * χ (b * a) := by
      rw [hχ.map_mul_comm, ← mul_assoc]
      exact hχ.markov m _ (alg_mono e (fun i hi => hi.2) (mul_mem hb ha))
    refine mid_induction (P := fun z => φ z = ψ z) (fun b hb => ih hb) (fun a ha b hb => ?_)
      (fun z w hz hw => by rw [map_add, map_add, hz, hw])
      (fun c z hz => by rw [map_smul, map_smul, hz]) (hs.mem_mid_top m.zero_le hm)
    rw [h hφ ha hb, h hψ ha hb, ih (mul_mem hb ha)]

/-- A Markov trace on the image of an algebra in which the relations of Jones hold gives one on the
algebra. -/
theorem comp {B : Type*} [Ring B] [Algebra ℂ B] {p : ℕ → B} (hp : IsJonesSequence (τ : ℂ) p)
    (f : B →ₐ[ℂ] A) (h : IsMarkovSequence (τ : ℂ) (fun i => f (p i)) φ) :
    IsMarkovSequence (τ : ℂ) p (φ ∘ₗ f.toLinearMap) where
  toIsJonesSequence := hp
  map_one := by simpa using h.map_one
  map_mul_comm x y := by simpa using h.map_mul_comm (f x) (f y)
  markov n w hw := by
    have h' : f w ∈ Algebra.adjoin ℂ ((fun i => f (p i)) '' Iio n) := by
      rw [← image_image f p, ← AlgHom.map_adjoin]
      exact Subalgebra.mem_map.2 ⟨w, hw, rfl⟩
    simpa using h.markov n _ h'

/-- A homomorphism applied to a noncommutative polynomial in elements of an algebra. -/
theorem apply_lift {B ι : Type*} [Ring B] [Algebra ℂ B] (f : A →ₐ[ℂ] B) (u : ι → A)
    (p : FreeAlgebra ℂ ι) : f (FreeAlgebra.lift ℂ u p) = FreeAlgebra.lift ℂ (f ∘ u) p :=
  DFunLike.congr_fun (FreeAlgebra.hom_ext (f := f.comp (FreeAlgebra.lift ℂ u)) (funext fun k => by
    simp)) p

end Unique

/-! ### The path model -/

variable {r : ℕ}

/-- The elements of the algebra of the path projections that vanish on the walks from some level
on. -/
def nullIdeal (r : ℕ) : Ideal (pathAlg r) where
  carrier := {z | ∃ M, ∀ N, M ≤ N → NullOn (z.1 N)}
  add_mem' := by
    rintro x y ⟨M, hM⟩ ⟨N, hN⟩
    refine ⟨max M N, fun K hK p q hq => ?_⟩
    change x.1 K p q + y.1 K p q = 0
    rw [hM K (le_of_max_le_left hK) p q hq, hN K (le_of_max_le_right hK) p q hq, add_zero]
  zero_mem' := ⟨0, fun _ _ => nullOn_zero⟩
  smul_mem' a z := by
    rintro ⟨M, hM⟩
    exact ⟨M, fun K hK => (hM K hK).mul_left _⟩

instance : (nullIdeal r).IsTwoSided where
  mul_mem_of_left b := by
    rintro ⟨M, hM⟩
    obtain ⟨N, hN⟩ := exists_mem_stableFrom b.2
    exact ⟨max M N, fun K hK =>
      (hM K (le_of_max_le_left hK)).mul_right (hN K (le_of_max_le_right hK)).1⟩

/-- The quotient map from the algebra of the path projections to its operators on the walks. -/
abbrev toQuotient (r : ℕ) : pathAlg r →ₐ[ℂ] pathAlg r ⧸ nullIdeal r :=
  Ideal.Quotient.mkₐ ℂ (nullIdeal r)

/-- The functional `Subfactor.PathTower.pathTr` vanishes on the ideal, so it comes from the
quotient. -/
theorem exists_apply_toQuotient_eq (hd : 0 < loop r) : ∃ tr : pathAlg r ⧸ nullIdeal r →ₗ[ℂ] ℂ,
    ∀ a, tr (toQuotient r a) = _root_.Subfactor.PathTower.pathTr hd a := by
  refine ⟨(Submodule.liftQ ((nullIdeal r).restrictScalars ℂ)
    (_root_.Subfactor.PathTower.pathTr hd) ?_) ∘ₗ
      (Submodule.Quotient.restrictScalarsEquiv ℂ (nullIdeal r)).symm.toLinearMap, fun a => rfl⟩
  rintro z ⟨M, hM⟩
  obtain ⟨N, hN⟩ := exists_mem_stableFrom z.2
  rw [LinearMap.mem_ker, pathTr_eq hd hN (le_max_right M N)]
  exact ltr_of_nullOn (hM _ (le_max_left M N))

/-- In the quotient the path projections are a sequence of Jones projections, and
`Subfactor.PathTower.pathTr` is a Markov trace. -/
theorem isMarkovSequence (hr : 3 ≤ r) {tr : pathAlg r ⧸ nullIdeal r →ₗ[ℂ] ℂ}
    (htr : ∀ a, tr (toQuotient r a) = _root_.Subfactor.PathTower.pathTr (loop_pos hr) a) :
    IsMarkovSequence (((4 * Real.cos (Real.pi / r) ^ 2)⁻¹ : ℝ) : ℂ)
      (fun k => toQuotient r (jpA r k)) tr := by
  have hnull {x y : pathAlg r} (h : ∃ M, ∀ N, M ≤ N → NullOn ((x - y).1 N)) :
      toQuotient r x = toQuotient r y := Ideal.Quotient.eq.2 h
  have hsurj := Ideal.Quotient.mkₐ_surjective ℂ (nullIdeal r)
  refine ⟨⟨fun i => ?_, fun i => ?_, fun i => ?_, fun i j hij => ?_⟩, ?_, fun x y => ?_,
    fun n w hw => ?_⟩
  · rw [IsIdempotentElem, ← map_mul]
    exact hnull ⟨0, fun N _ => nullOn_proj_sq (loop_pos hr) i⟩
  · rw [ofReal_inv_four_mul_cos_sq, ← map_mul, ← map_mul, ← map_smul]
    exact hnull ⟨i + 3, fun N hN => nullOn_proj_triple hN⟩
  · rw [ofReal_inv_four_mul_cos_sq, ← map_mul, ← map_mul, ← map_smul]
    exact hnull ⟨i + 3, fun N hN => nullOn_proj_triple' hN⟩
  · rw [Commute, SemiconjBy, ← map_mul, ← map_mul]
    exact congrArg _ (Subtype.ext (jp_comm hij))
  · rw [← map_one (toQuotient r), htr, pathTr_one _ (by omega)]
  · obtain ⟨a, rfl⟩ := hsurj x
    obtain ⟨b, rfl⟩ := hsurj y
    rw [← map_mul, ← map_mul, htr, htr, pathTr_mul_comm]
  · rw [← image_image (toQuotient r) (jpA r), ← AlgHom.map_adjoin] at hw
    obtain ⟨a, ha, rfl⟩ := Subalgebra.mem_map.1 hw
    rw [← map_mul, htr, htr, ofReal_inv_four_mul_cos_sq]
    exact pathTr_mul_jpA _ n a (mem_stableFrom_of_mem_adjoin n ha)

/-- **The Markov trace of the path model.**  Let `r ≥ 3`. On the algebra of the path projections,
with the elements that vanish on the walks set to zero, a functional is a Markov trace in the sense
of `Published.Subfactor.IsMarkovSequence` with the parameter `(4 cos² (π / r))⁻¹` exactly when it is
`Subfactor.PathTower.pathTr`. -/
theorem pathTr (hr : 3 ≤ r) (tr : pathAlg r ⧸ nullIdeal r →ₗ[ℂ] ℂ) :
    IsMarkovSequence (((4 * Real.cos (Real.pi / r) ^ 2)⁻¹ : ℝ) : ℂ)
        (fun k => toQuotient r (jpA r k)) tr ↔
      ∀ a, tr (toQuotient r a) = _root_.Subfactor.PathTower.pathTr (loop_pos hr) a := by
  refine ⟨fun h a => ?_, isMarkovSequence hr⟩
  obtain ⟨tr', htr'⟩ := exists_apply_toQuotient_eq (loop_pos hr)
  rw [← htr']
  refine eq_of_mem_adjoin h (isMarkovSequence hr htr') ?_
  rw [show (fun k => toQuotient r (jpA r k)) = toQuotient r ∘ jpA r from rfl, range_comp,
    ← AlgHom.map_adjoin, adjoin_range_jpA]
  exact Subalgebra.mem_map.2 ⟨a, Algebra.mem_top, rfl⟩

/-- **Every Markov trace with the parameter of the path model.**  Let `e 0, e 1, …` be any sequence
of Jones projections with a Markov trace `tr` and the parameter `(4 cos² (π / r))⁻¹`, where `r ≥ 3`.
The trace of a noncommutative polynomial in the `e i` is the value of `Subfactor.PathTower.pathTr`
at the same polynomial in the path projections. -/
theorem tr_lift (hr : 3 ≤ r) {A : Type*} [Ring A] [Algebra ℂ A] {e : ℕ → A} {tr : A →ₗ[ℂ] ℂ}
    (h : IsMarkovSequence (((4 * Real.cos (Real.pi / r) ^ 2)⁻¹ : ℝ) : ℂ) e tr)
    (p : FreeAlgebra ℂ ℕ) :
    tr (FreeAlgebra.lift ℂ e p) =
      _root_.Subfactor.PathTower.pathTr (loop_pos hr) (FreeAlgebra.lift ℂ (jpA r) p) := by
  obtain ⟨tr', htr'⟩ := exists_apply_toQuotient_eq (loop_pos hr)
  have h' := isMarkovSequence hr htr'
  let u : ℕ → (pathAlg r ⧸ nullIdeal r) × A := fun k => (toQuotient r (jpA r k), e k)
  have hu : IsJonesSequence (((4 * Real.cos (Real.pi / r) ^ 2)⁻¹ : ℝ) : ℂ) u :=
    ⟨fun i => Prod.ext (h'.isIdempotentElem i) (h.isIdempotentElem i),
      fun i => Prod.ext (h'.mul_succ_mul i) (h.mul_succ_mul i),
      fun i => Prod.ext (h'.succ_mul_mul i) (h.succ_mul_mul i),
      fun i j hij => Prod.ext (h'.commute i j hij) (h.commute i j hij)⟩
  have key := eq_of_mem_adjoin (comp hu (AlgHom.snd ℂ _ A) h) (comp hu (AlgHom.fst ℂ _ A) h')
    (x := FreeAlgebra.lift ℂ u p)
    (by rw [Algebra.adjoin_range_eq_range_freeAlgebra_lift]; exact ⟨p, rfl⟩)
  change tr (AlgHom.snd ℂ _ A _) = tr' (AlgHom.fst ℂ _ A _) at key
  rw [apply_lift, apply_lift] at key
  rw [← htr', apply_lift]
  exact key

/-- For `r = 0` the graph has no vertices, and `Subfactor.PathTower.pathTr` is zero. -/
theorem pathTr_zero (hd : 0 < loop 0) : _root_.Subfactor.PathTower.pathTr hd = 0 := by
  ext a
  rw [show a = 0 from Subtype.ext (funext fun N => Matrix.ext fun p => (p 0).elim0), map_zero,
    map_zero]

end Published.Links.PathTrace
