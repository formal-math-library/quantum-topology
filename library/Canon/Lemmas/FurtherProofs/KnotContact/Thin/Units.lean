/-
The integers of the half turns of a braid over static strands are units.
-/
import Canon.Lemmas.NgDGA.BraidTwist
import Mathlib.Algebra.DualNumber
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Units from uniqueness

The twist of a generator of the braid group has, up to signs and integers, the shape of Ng's.  It
respects two triangular matrices of cords, whose entries are unknown integers.  By the linear parts
of the twists they are all equal up to sign.  Over a ring in which they are zero, the closure of the
product of all generators has two different maps of the cords to the dual numbers.  So the integers
are units if such a map is unique.

## Main definitions

* `NgDGA.Twist.IsLetter t k`: the matrices of the twist `t` have the shape of the generator `k`.
* `NgDGA.IsLinearLetter φ k`: the linear part of `φ` is that of the generator `k`, up to signs.
* `NgDGA.Weight.IsTriangular w N`: the matrices of the weight `w` are triangular.
* `NgDGA.Twist.IsClosed t w w' l U μ g`: the map `g` of the cords is compatible with the closure.

## Main results

* `NgDGA.Twist.isUnit_of_unique`: the integers are units.
-/

open scoped DualNumber

noncomputable section

namespace NgDGA

variable {R : Type*} [CommRing R] {n : ℕ}

/-- The first of the two strands of a generator. -/
def lowStrand (k : Fin (n - 1)) : Fin n := ⟨k, by omega⟩

/-- The second of the two strands of a generator. -/
def highStrand (k : Fin (n - 1)) : Fin n := ⟨k + 1, by omega⟩

theorem lowStrand_ne_highStrand (k : Fin (n - 1)) : lowStrand k ≠ highStrand k := by
  simp [lowStrand, highStrand, Fin.ext_iff]

/-- The matrices of the twist have the shape of those of a generator, with any units and integers in
the places of the ones. -/
def Twist.IsLetter (t : Twist R (Fin n)) (k : Fin (n - 1)) : Prop :=
  ∃ (u v : Fin n → Rˣ) (x y : R),
    t.L = Matrix.diagonal (fun i => algebraMap R _ (u i : R)) *
      swapMat (lowStrand k) (highStrand k)
        (x • FreeAlgebra.ι R (⟨(highStrand k, lowStrand k), (lowStrand_ne_highStrand k).symm⟩ :
          OffDiag (Fin n))) ∧
    t.R' = swapMat (lowStrand k) (highStrand k)
        (y • FreeAlgebra.ι R (⟨(lowStrand k, highStrand k), lowStrand_ne_highStrand k⟩ :
          OffDiag (Fin n))) *
      Matrix.diagonal fun i => algebraMap R _ (v i : R)

/-- Up to products of two cords the map sends each cord, up to sign, to the cord between the places
to which the generator takes its ends. -/
def IsLinearLetter (φ : CordAlg ℤ (Fin n) →ₐ[ℤ] CordAlg ℤ (Fin n)) (k : Fin (n - 1)) : Prop :=
  ∃ s : OffDiag (Fin n) → ℤˣ, ∀ (S : Type) [CommRing S] (c : Fin n → Fin n → S)
    (p : OffDiag (Fin n)),
    FreeAlgebra.lift ℤ (fun p : OffDiag (Fin n) => c p.1.1 p.1.2 • (ε : S[ε]))
        (φ (FreeAlgebra.ι ℤ p)) =
      ((s p : ℤ) • c (Equiv.swap (lowStrand k) (highStrand k) p.1.1)
        (Equiv.swap (lowStrand k) (highStrand k) p.1.2)) • (ε : S[ε])

/-- The half turns over static strands: `w.mA` is upper and `w.mH` lower triangular, and their
diagonals agree up to sign with the given number. -/
structure Weight.IsTriangular (w : Weight ℤ (Fin n)) (N : ℕ) : Prop where
  α_eq_zero : ∀ i j, j < i → w.α i j = 0
  β_eq_zero : ∀ i j, i < j → w.β i j = 0
  δ_natAbs : w.δ.natAbs = N
  γ_natAbs : w.γ.natAbs = N

/-- A map of the cords that is compatible with the closure of a twist, with the units `l` on the
strands, and that makes the half turns over the static strands cancel. -/
structure Twist.IsClosed {S : Type} [CommRing S] (t : Twist ℤ (Fin n)) (w w' : Weight ℤ (Fin n))
    (l : Fin n → Sˣ) (U μ : Sˣ) (g : CordAlg ℤ (Fin n) →ₐ[ℤ] S) : Prop where
  map_φ : ∀ p : OffDiag (Fin n), l p.1.1 * g (t.φ (FreeAlgebra.ι ℤ p)) =
    g (FreeAlgebra.ι ℤ p) * l p.1.2
  map_eq_zero : (U : S) • w.mA.map g + (μ : S) • w.mH.map g = 0
  map_eq_zero' : w'.mA.map g + (μ : S) • w'.mH.map g = 0

/-- The exchange of the two strands of a generator. -/
abbrev strandSwap (k : Fin (n - 1)) : Equiv.Perm (Fin n) := Equiv.swap (lowStrand k) (highStrand k)

/-- A function on pairs of different strands that no generator changes is constant. -/
theorem eq_of_forall_strandSwap {α : Type*} {f : Fin n → Fin n → α}
    (h : ∀ k i j, i ≠ j → f (strandSwap k i) (strandSwap k j) = f i j) {i j i' j' : Fin n}
    (hij : i ≠ j) (hij' : i' ≠ j') : f i j = f i' j' := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := i.2; omega⟩
  have key : ∀ π : Equiv.Perm (Fin (m + 1)), ∀ i j, i ≠ j → f (π i) (π j) = f i j := by
    intro π
    have hπ : π ∈ Submonoid.closure (Set.range fun i : Fin m => Equiv.swap i.castSucc i.succ) := by
      rw [Equiv.Perm.mclosure_swap_castSucc_succ]
      trivial
    induction hπ using Submonoid.closure_induction with
    | mem x hx =>
      obtain ⟨k, rfl⟩ := hx
      exact h k
    | one => exact fun _ _ _ => rfl
    | mul x y _ _ hx hy => exact fun i j hij => (hx _ _ (y.injective.ne hij)).trans (hy i j hij)
  have h1 := key (Equiv.swap (Equiv.swap i i' j) j' * Equiv.swap i i') i j hij
  have h2 : Equiv.swap i i' j ≠ i' := fun e => hij ((Equiv.swap i i').injective (by simp [e]))
  rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_left,
    Equiv.swap_apply_of_ne_of_ne h2.symm hij'] at h1
  exact h1.symm

/-- The strand that starts in the first place goes through all places. -/
theorem sameCycle_prod_strandSwap (i j : Fin n) :
    ((List.ofFn fun k : Fin (n - 1) => strandSwap k).reverse.prod).SameCycle i j := by
  have h1 : (List.ofFn fun k : Fin (n - 1) => strandSwap k) =
      List.zipWith Equiv.swap (List.finRange n) (List.finRange n).tail := by
    refine List.ext_getElem (by simp) fun k h1 h2 => ?_
    simp [strandSwap, lowStrand, highStrand]
  have h2 : (List.ofFn fun k : Fin (n - 1) => strandSwap k).reverse.prod =
      (List.formPerm (List.finRange n))⁻¹ := by
    rw [List.formPerm, ← h1, List.prod_inv_reverse]
    congr 2
    rw [List.map_ofFn]
    congr 1
  rw [h2, Equiv.Perm.sameCycle_inv]
  exact ((List.nodup_finRange n).isCycleOn_formPerm).2 (by simp) (by simp)

/-- **The weights of a letter.**  If a twist of the shape of a generator respects a matrix of cords,
its linear part relates the weights of this matrix at the places that the generator exchanges. -/
theorem weights_of_letter {t : Twist ℤ (Fin n)} {k : Fin (n - 1)} {u v : Fin n → ℤˣ} {x y : ℤ}
    (hL : t.L = Matrix.diagonal (fun i => algebraMap ℤ _ (u i : ℤ)) *
      swapMat (lowStrand k) (highStrand k)
        (x • FreeAlgebra.ι ℤ (⟨(highStrand k, lowStrand k), (lowStrand_ne_highStrand k).symm⟩ :
          OffDiag (Fin n))))
    (hR : t.R' = swapMat (lowStrand k) (highStrand k)
        (y • FreeAlgebra.ι ℤ (⟨(lowStrand k, highStrand k), lowStrand_ne_highStrand k⟩ :
          OffDiag (Fin n))) *
      Matrix.diagonal fun i => algebraMap ℤ _ (v i : ℤ)) {s : OffDiag (Fin n) → ℤˣ}
    (hs : ∀ p : OffDiag (Fin n), FreeAlgebra.lift ℤ (fun _ : OffDiag (Fin n) => (ε : ℤ[ε]))
      (t.φ (FreeAlgebra.ι ℤ p)) = (s p : ℤ) • (ε : ℤ[ε])) {a : Fin n → Fin n → ℤ} {d : ℤ}
    (h : (weighted a d (FreeAlgebra.ι ℤ)).map t.φ = t.L * weighted a d (FreeAlgebra.ι ℤ) * t.R') :
    (∀ i, u i * v i * d = d) ∧ ∀ i j (hij : i ≠ j), s ⟨(i, j), hij⟩ * a i j = u i * v j *
      (a (strandSwap k i) (strandSwap k j) -
        (if i = lowStrand k ∧ j = highStrand k then x * d else 0) -
        if i = highStrand k ∧ j = lowStrand k then d * y else 0) := by
  have hpq := lowStrand_ne_highStrand k
  set p := lowStrand k
  set q := highStrand k
  set Φ := FreeAlgebra.lift ℤ (fun _ : OffDiag (Fin n) => (ε : ℤ[ε])) with hΦ
  have e : ∀ i j, Φ (t.φ (weighted a d (FreeAlgebra.ι ℤ) i j)) = (u i : ℤ[ε]) * (v j : ℤ[ε]) *
      Φ ((swapMat p q (x • FreeAlgebra.ι ℤ (⟨(q, p), hpq.symm⟩ : OffDiag (Fin n))) *
        weighted a d (FreeAlgebra.ι ℤ) *
        swapMat p q (y • FreeAlgebra.ι ℤ (⟨(p, q), hpq⟩ : OffDiag (Fin n)))) i j) := by
    intro i j
    have h1 := congrFun (congrFun h i) j
    rw [hL, hR, Matrix.mul_assoc (Matrix.diagonal _), Matrix.mul_assoc, ← Matrix.mul_assoc _ _
      (Matrix.diagonal _), Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.map_apply] at h1
    rw [h1, map_mul, map_mul, AlgHom.commutes, AlgHom.commutes]
    simp only [eq_intCast]
    ring
  have hε : ∀ i j, Φ (weighted a d (FreeAlgebra.ι ℤ) i j) =
      if i = j then (d : ℤ[ε]) else (a i j : ℤ[ε]) * ε := by
    intro i j
    split_ifs with hij
    · subst hij
      simp
    · simp [weighted_ne _ _ _ hij, hΦ]
  have hX : Φ (x • FreeAlgebra.ι ℤ (⟨(q, p), hpq.symm⟩ : OffDiag (Fin n))) = (x : ℤ[ε]) * ε := by
    simp [hΦ]
  have hY : Φ (y • FreeAlgebra.ι ℤ (⟨(p, q), hpq⟩ : OffDiag (Fin n))) = (y : ℤ[ε]) * ε := by
    simp [hΦ]
  simp only [mul_swapMat_apply, swapMat_mul_apply, map_sub, apply_ite Φ, map_mul, hε, map_zero,
    hX, hY] at e
  refine ⟨fun i => ?_, fun i j hij => ?_⟩
  · have h1 := congrArg TrivSqZeroExt.fst (e i i)
    rw [weighted_self, AlgHom.commutes, AlgHom.commutes] at h1
    by_cases hp : i = p
    · subst hp
      simpa [hpq, hpq.symm] using h1.symm
    · simpa [hp] using h1.symm
  · have h1 := congrArg TrivSqZeroExt.snd (e i j)
    rw [weighted_ne _ _ _ hij, map_smul, map_smul, hs, if_neg ((Equiv.swap p q).injective.ne hij)]
      at h1
    have h2 : s ⟨(i, j), hij⟩ * a i j =
        TrivSqZeroExt.snd (a i j • (s ⟨(i, j), hij⟩ : ℤ) • (ε : ℤ[ε])) := by
      simp [mul_comm]
    rw [h2, h1, show strandSwap k = Equiv.swap p q from rfl]
    by_cases hp : i = p
    · subst hp
      by_cases hq : j = q
      · subst hq
        simp [hpq, hpq.symm]
      · simp [hpq, hq, hij, hij.symm, Equiv.swap_apply_of_ne_of_ne hij.symm hq]
    · by_cases hp' : j = p
      · subst hp'
        by_cases hq : i = q
        · subst hq
          simp [hpq, hpq.symm]
        · simp [hpq, hq, hij, Equiv.swap_apply_of_ne_of_ne hij hq]
      · simp [hp, hp']

/-- The map of the cords with given values. -/
def cordLift {S : Type} [CommRing S] (c : Fin n → Fin n → S) : CordAlg ℤ (Fin n) →ₐ[ℤ] S :=
  FreeAlgebra.lift ℤ fun p => c p.1.1 p.1.2

/-- The value at a cord. -/
theorem cordLift_ι {S : Type} [CommRing S] (c : Fin n → Fin n → S) (p : OffDiag (Fin n)) :
    cordLift c (FreeAlgebra.ι ℤ p) = c p.1.1 p.1.2 :=
  FreeAlgebra.lift_ι_apply _ _

/-- Cord matrices whose entries are zero off the diagonal cancel when their diagonals do. -/
theorem smul_map_add_smul_map {S : Type} [CommRing S] {a b : Fin n → Fin n → ℤ} {d d' U μ : ℤ}
    (g : CordAlg ℤ (Fin n) →ₐ[ℤ] S) (h : ∀ i j, i ≠ j → (a i j : S) = 0 ∧ (b i j : S) = 0)
    (h' : U * d + μ * d' = 0) : (U : S) • (weighted a d (FreeAlgebra.ι ℤ)).map g +
      (μ : S) • (weighted b d' (FreeAlgebra.ι ℤ)).map g = 0 := by
  refine Matrix.ext fun i j => ?_
  rw [Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.map_apply]
  by_cases hij : i = j
  · subst hij
    have := congrArg (Int.cast : ℤ → S) h'
    simpa using this
  · have h0 : ∀ (a : Fin n → Fin n → ℤ) d, (a i j : S) = 0 →
        g (weighted a d (FreeAlgebra.ι ℤ) i j) = 0 := fun a d ha => by
      rw [weighted_ne _ _ _ hij, map_smul, Algebra.smul_def, eq_intCast, ha, zero_mul]
    rw [h0 _ _ (h i j hij).1, h0 _ _ (h i j hij).2]
    simp

section Ring

variable {F : Type} [CommRing F] (r : Fin n → Fin n → Fˣ)

/-- The maps of the cords to the multiples of `ε`, in coordinates `r`. -/
abbrev smallMap (z : F) (x : Fin n → Fˣ) :=
  cordLift fun i j => (z * r i j * (x i * (x j)⁻¹ : Fˣ)) • (ε : F[ε])

variable {r}

/-- If the twists of the letters carry small maps to small maps, so do those of the words. -/
theorem exists_smallMap_comp {t : Fin (n - 1) → Twist ℤ (Fin n)}
    (h : ∀ k, ∃ e : Fin n → Fˣ, ∀ z x, (smallMap r z x).comp (t k).φ =
      smallMap r z (e * x ∘ strandSwap k)) (ks : List (Fin (n - 1))) :
    ∃ e : Fin n → Fˣ, ∀ z x, (smallMap r z x).comp (ks.map t).prod.φ =
      smallMap r z (e * x ∘ (ks.map strandSwap).prod) := by
  induction ks with
  | nil => exact ⟨1, fun z x => by simp [AlgHom.comp_id]⟩
  | cons k ks ih =>
    obtain ⟨e, he⟩ := h k
    obtain ⟨e', he'⟩ := ih
    refine ⟨e' * e ∘ (ks.map strandSwap).prod, fun z x => ?_⟩
    rw [List.map_cons, List.prod_cons, Twist.mul_φ, ← AlgHom.comp_assoc, he, he', List.map_cons,
      List.prod_cons]
    congr 1
    ext i
    simp [mul_assoc]

/-- **Two closed maps.**  If the weights are zero off the diagonal in the ring `F`, small maps of
the cords are compatible with the closure of the product of all generators: they are not unique. -/
theorem false_of_smallMap [Nontrivial F] (hn : 2 ≤ n) {t : Fin (n - 1) → Twist ℤ (Fin n)}
    (h : ∀ k, ∃ e : Fin n → Fˣ, ∀ z x, (smallMap r z x).comp (t k).φ =
      smallMap r z (e * x ∘ strandSwap k)) {w w' : Weight ℤ (Fin n)} {N : ℕ}
    (hw : w.IsTriangular N) (hw' : w'.IsTriangular N)
    (h0 : ∀ i j, i ≠ j → (w.α i j : F) = 0 ∧ (w.β i j : F) = 0 ∧ (w'.α i j : F) = 0 ∧
      (w'.β i j : F) = 0)
    (hu : ∀ P U μ : F[ε]ˣ, ∃ l : Fin n → F[ε]ˣ, ∏ i, l i = P ∧
      ∀ g g' : CordAlg ℤ (Fin n) →ₐ[ℤ] F[ε],
        ((List.ofFn t).reverse.prod).IsClosed w w' l U μ g →
        ((List.ofFn t).reverse.prod).IsClosed w w' l U μ g' → g = g') : False := by
  obtain ⟨μ, hμ⟩ : ∃ μ : ℤˣ, w'.δ + μ * w'.γ = 0 := by
    rcases Int.natAbs_eq_natAbs_iff.1 (hw'.δ_natAbs.trans hw'.γ_natAbs.symm) with e | e
    · exact ⟨-1, by simp [e]⟩
    · exact ⟨1, by simp [e]⟩
  obtain ⟨U, hU⟩ : ∃ U : ℤˣ, U * w.δ + μ * w.γ = 0 := by
    rcases Int.natAbs_eq_natAbs_iff.1 (hw.δ_natAbs.trans hw.γ_natAbs.symm) with e | e
    · exact ⟨-μ, by simp [e]⟩
    · exact ⟨μ, by simp [e]⟩
  obtain ⟨e, he⟩ := exists_smallMap_comp h (List.finRange (n - 1)).reverse
  have hT : (List.map t (List.finRange (n - 1)).reverse) = (List.ofFn t).reverse := by
    rw [List.map_reverse, List.ofFn_eq_map]
  have hσ : (List.map strandSwap (List.finRange (n - 1)).reverse) =
      (List.ofFn fun k : Fin (n - 1) => strandSwap k).reverse := by
    rw [List.map_reverse, List.ofFn_eq_map]
  rw [hT, hσ] at he
  set T := (List.ofFn t).reverse.prod
  set ζ := (List.ofFn fun k : Fin (n - 1) => strandSwap k).reverse.prod with hζ
  obtain ⟨l, hl, hu⟩ := hu (Units.map (TrivSqZeroExt.inlHom F F).toMonoidHom (∏ i, e i)⁻¹)
    (Units.map (Int.castRingHom F[ε]).toMonoidHom U)
    (Units.map (Int.castRingHom F[ε]).toMonoidHom μ)
  let f : F[ε] →* F := (TrivSqZeroExt.fstHom F F F).toRingHom.toMonoidHom
  have hf : ∀ i, ((Units.map f (l i) : Fˣ) : F) = TrivSqZeroExt.fst (l i : F[ε]) := fun i => rfl
  have hl' : ∏ i, Units.map f (l i) = (∏ i, e i)⁻¹ := by
    rw [← map_prod, hl]
    ext
    simp [f]
  obtain ⟨x, hx⟩ := exists_coboundary ζ sameCycle_prod_strandSwap
    (fun i => (Units.map f (l i) * e i)⁻¹) (by
      rw [Finset.prod_inv_distrib, Finset.prod_mul_distrib, hl', inv_mul_cancel, inv_one])
  have hc : ∀ m : ℤ, (m : F) = 0 → (m : F[ε]) = 0 := fun m hm => by
    rw [← TrivSqZeroExt.inl_intCast, hm, TrivSqZeroExt.inl_zero]
  have key : ∀ z, T.IsClosed w w' l (Units.map (Int.castRingHom F[ε]).toMonoidHom U)
      (Units.map (Int.castRingHom F[ε]).toMonoidHom μ) (smallMap r z x) := by
    intro z
    refine ⟨fun p => ?_, ?_, ?_⟩
    · have h1 : smallMap r z x (T.φ (FreeAlgebra.ι ℤ p)) =
          smallMap r z (e * x ∘ ζ) (FreeAlgebra.ι ℤ p) := by
        rw [← he]
        rfl
      have h2 : ∀ i, (e * x ∘ ζ) i = x i * (Units.map f (l i))⁻¹ := fun i => by
        rw [Pi.mul_apply, Function.comp_apply, hx, mul_inv, mul_comm (e i), mul_assoc, mul_assoc,
          inv_mul_cancel, mul_one]
      rw [h1, cordLift_ι, cordLift_ι]
      simp only [h2]
      ext
      · simp
      · have h3 : f (l p.1.1)⁻¹.1 * f (l p.1.1) = 1 := by rw [← map_mul, Units.inv_mul, map_one]
        simp [← hf]
        linear_combination (z * r p.1.1 p.1.2 * x p.1.1 * f (l p.1.2) * (x p.1.2)⁻¹.1) * h3
    · exact smul_map_add_smul_map _ (fun i j hij => ⟨hc _ (h0 i j hij).1, hc _ (h0 i j hij).2.1⟩) hU
    · have := smul_map_add_smul_map (U := 1) (d := w'.δ) (d' := w'.γ) (μ := μ) (smallMap r z x)
        (fun i j hij => ⟨hc _ (h0 i j hij).2.2.1, hc _ (h0 i j hij).2.2.2⟩) (by rwa [one_mul])
      rwa [Int.cast_one, one_smul] at this
  have h1 := AlgHom.congr_fun (hu (smallMap r 0 x) (smallMap r 1 x) (key 0) (key 1))
    (FreeAlgebra.ι ℤ (⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp⟩ : OffDiag (Fin n)))
  rw [cordLift_ι, cordLift_ι] at h1
  have h2 := congrArg TrivSqZeroExt.snd h1
  simp only [zero_mul, zero_smul, TrivSqZeroExt.snd_zero, one_mul, TrivSqZeroExt.snd_smul,
    DualNumber.snd_eps, smul_eq_mul, mul_one, ← Units.val_mul] at h2
  exact Units.ne_zero _ h2.symm

/-- The twist of a letter carries small maps to small maps, if its signs are those of the
coordinates `r`, up to factors on the strands. -/
theorem smallMap_comp {φ : CordAlg ℤ (Fin n) →ₐ[ℤ] CordAlg ℤ (Fin n)} {k : Fin (n - 1)}
    {s : OffDiag (Fin n) → ℤˣ} (hs : ∀ (c : Fin n → Fin n → F) (p : OffDiag (Fin n)),
      FreeAlgebra.lift ℤ (fun p : OffDiag (Fin n) => c p.1.1 p.1.2 • (ε : F[ε]))
        (φ (FreeAlgebra.ι ℤ p)) =
      ((s p : ℤ) • c (strandSwap k p.1.1) (strandSwap k p.1.2)) • (ε : F[ε])) {e : Fin n → Fˣ}
    (h : ∀ i j (hij : i ≠ j), ((s ⟨(i, j), hij⟩ : ℤ) : F) * r (strandSwap k i) (strandSwap k j) =
      r i j * (e i * (e j)⁻¹ : Fˣ)) (z : F) (x : Fin n → Fˣ) :
    (smallMap r z x).comp φ = smallMap r z (e * x ∘ strandSwap k) := by
  refine FreeAlgebra.hom_ext (funext fun p => ?_)
  have h1 : ∀ (a b : Algebra ℤ F[ε]) (f : OffDiag (Fin n) → F[ε]) (y : CordAlg ℤ (Fin n)),
      @FreeAlgebra.lift ℤ _ _ F[ε] _ a f y = @FreeAlgebra.lift ℤ _ _ F[ε] _ b f y := by
    intro a b f y
    rw [Subsingleton.elim a b]
  have h2 := hs (fun i j => z * r i j * (x i * (x j)⁻¹ : Fˣ)) p
  have h3 := h p.1.1 p.1.2 p.2
  show smallMap r z x (φ (FreeAlgebra.ι ℤ p)) =
    smallMap r z (e * x ∘ strandSwap k) (FreeAlgebra.ι ℤ p)
  rw [cordLift_ι]
  refine (h1 _ _ _ _).trans (h2.trans ?_)
  congr 1
  rw [zsmul_eq_mul]
  simp at h3 ⊢
  linear_combination (z * x (strandSwap k p.1.1) * (x (strandSwap k p.1.2))⁻¹.1) * h3

end Ring

/-- **The integers of the half turns are units.** Suppose that twists of the shapes of the
generators respect two pairs of triangular matrices, and that the map of the cords for the closure
of the product of all generators is unique over each ring. Then all entries of the matrices are
units. -/
theorem Twist.isUnit_of_unique (hn : 2 ≤ n) {N : ℕ} {w : Bool → Weight ℤ (Fin n)}
    (hw : ∀ b, (w b).IsTriangular N) {t : Fin (n - 1) → Twist ℤ (Fin n)}
    (ht : ∀ k, (t k).IsLetter k) (hφ : ∀ k, IsLinearLetter (t k).φ k)
    (hv : ∀ k b, (t k).IsValid (w b))
    (hu : ∀ (S : Type) [CommRing S] (P U μ : Sˣ), ∃ l : Fin n → Sˣ, ∏ i, l i = P ∧
      ∀ g g' : CordAlg ℤ (Fin n) →ₐ[ℤ] S,
        ((List.ofFn t).reverse.prod).IsClosed (w true) (w false) l U μ g →
        ((List.ofFn t).reverse.prod).IsClosed (w true) (w false) l U μ g' → g = g') :
    N = 1 ∧ ∀ b i j, (i < j → IsUnit ((w b).α i j)) ∧ (j < i → IsUnit ((w b).β i j)) := by
  choose u v x y hL hR using ht
  choose s hs using hφ
  have hs1 : ∀ k p, FreeAlgebra.lift ℤ (fun _ : OffDiag (Fin n) => (ε : ℤ[ε]))
      ((t k).φ (FreeAlgebra.ι ℤ p)) = (s k p : ℤ) • (ε : ℤ[ε]) := fun k p => by
    have := hs k ℤ (fun _ _ => 1) p
    simpa using this
  have hA := fun k b => weights_of_letter (hL k) (hR k) (hs1 k) (hv k b).mapA
  have hH := fun k b => weights_of_letter (hL k) (hR k) (hs1 k) (hv k b).mapH
  let k₀ : Fin (n - 1) := ⟨0, by omega⟩
  have hne := lowStrand_ne_highStrand k₀
  have hlt : lowStrand k₀ < highStrand k₀ := by simp [lowStrand, highStrand, Fin.lt_def]
  set K := N * (y k₀).natAbs with hK
  have h01 : ∀ b, ((w b).α (lowStrand k₀) (highStrand k₀)).natAbs = K := by
    intro b
    have h1 := (hA k₀ b).2 _ _ hne.symm
    simp [(hw b).α_eq_zero _ _ hlt, hne.symm] at h1
    rw [sub_eq_zero.1 h1, Int.natAbs_mul, (hw b).δ_natAbs]
  -- the linear part of a combination with zero diagonal
  have hm : ∀ b k i j (hij : i ≠ j),
      s k ⟨(i, j), hij⟩ * ((w b).δ * (w b).β i j - (w b).γ * (w b).α i j) =
        u k i * v k j * ((w b).δ * (w b).β (strandSwap k i) (strandSwap k j) -
          (w b).γ * (w b).α (strandSwap k i) (strandSwap k j)) := by
    intro b k i j hij
    have h1 := (hA k b).2 i j hij
    have h2 := (hH k b).2 i j hij
    split_ifs at h1 h2 <;> linear_combination (w b).δ * h2 - (w b).γ * h1
  have habs : ∀ {a c : ℤ} {s u v : ℤˣ}, s * a = u * v * c → c.natAbs = a.natAbs := fun h => by
    simpa [Int.natAbs_mul] using (congrArg Int.natAbs h).symm
  have hent : ∀ b i j, (i < j → ((w b).α i j).natAbs = K) ∧ (j < i → ((w b).β i j).natAbs = K) := by
    intro b i j
    rcases N.eq_zero_or_pos with h0 | h0
    · have hδ : (w b).δ = 0 := Int.natAbs_eq_zero.1 ((hw b).δ_natAbs.trans h0)
      have hγ : (w b).γ = 0 := Int.natAbs_eq_zero.1 ((hw b).γ_natAbs.trans h0)
      refine ⟨fun h => ?_, fun h => ?_⟩
      · rw [eq_of_forall_strandSwap (f := fun i j => ((w b).α i j).natAbs) (fun k i j hij =>
          habs (by simpa [hδ] using (hA k b).2 i j hij)) h.ne hne.symm, (hw b).α_eq_zero _ _ hlt,
          hK, h0, zero_mul, Int.natAbs_zero]
      · rw [eq_of_forall_strandSwap (f := fun i j => ((w b).β i j).natAbs) (fun k i j hij =>
          habs (by simpa [hγ] using (hH k b).2 i j hij)) h.ne' hne, (hw b).β_eq_zero _ _ hlt, hK,
          h0, zero_mul, Int.natAbs_zero]
    · have h1 := fun (i j : Fin n) (hij : i ≠ j) => eq_of_forall_strandSwap
        (f := fun i j => ((w b).δ * (w b).β i j - (w b).γ * (w b).α i j).natAbs)
        (fun k i j hij => habs (hm b k i j hij)) hij hne
      simp only [(hw b).β_eq_zero _ _ hlt, mul_zero, zero_sub, Int.natAbs_neg, Int.natAbs_mul,
        (hw b).γ_natAbs, h01] at h1
      refine ⟨fun h => Nat.eq_of_mul_eq_mul_left h0 ?_, fun h => Nat.eq_of_mul_eq_mul_left h0 ?_⟩
      · rw [← h1 i j h.ne, (hw b).β_eq_zero _ _ h, mul_zero, zero_sub, Int.natAbs_neg,
          Int.natAbs_mul, (hw b).γ_natAbs]
      · rw [← h1 i j h.ne', (hw b).α_eq_zero _ _ h, mul_zero, sub_zero, Int.natAbs_mul,
          (hw b).δ_natAbs]
  have hzero : ∀ m : ℕ, m ∣ K → ∀ b i j, i ≠ j →
      ((w b).α i j : ZMod m) = 0 ∧ ((w b).β i j : ZMod m) = 0 := by
    intro m hmK b i j hij
    have h1 : ∀ a : ℤ, a.natAbs = K → (a : ZMod m) = 0 := fun a ha =>
      (ZMod.intCast_zmod_eq_zero_iff_dvd a m).2 (Int.natCast_dvd.2 (ha ▸ hmK))
    rcases hij.lt_or_gt with h | h
    · exact ⟨h1 _ ((hent b i j).1 h), by rw [(hw b).β_eq_zero _ _ h, Int.cast_zero]⟩
    · exact ⟨by rw [(hw b).α_eq_zero _ _ h, Int.cast_zero], h1 _ ((hent b i j).2 h)⟩
  have hK1 : K = 1 := by
    by_contra hK1
    rcases Nat.eq_zero_or_pos K with hK0 | hK0
    · have : Nontrivial (ZMod 2) := ZMod.nontrivial_iff.2 (by norm_num)
      refine false_of_smallMap (F := ZMod 2) (r := fun _ _ => 1) hn (fun k => ⟨1, smallMap_comp
        (hs k (ZMod 2)) fun i j hij => ?_⟩) (hw true) (hw false) (fun i j hij => ?_) (hu _)
      · rcases Int.units_eq_one_or (s k ⟨(i, j), hij⟩) with h | h <;> simp [h]
      · have h := fun b => hzero 2 (hK0 ▸ dvd_zero 2) b i j hij
        exact ⟨(h true).1, (h true).2, h false⟩
    · have : Nontrivial (ZMod K) := ZMod.nontrivial_iff.2 hK1
      have hN : N ≠ 0 := fun h => by simp [hK, h] at hK0
      have huv : ∀ k i, u k i * v k i = 1 := fun k i => by
        have h1 : (w true).δ ≠ 0 := fun h => hN (by rw [← (hw true).δ_natAbs, h, Int.natAbs_zero])
        exact Units.ext (mul_right_cancel₀ h1 (by simpa using (hA k true).1 i))
      have hr : ∀ i j, ∃ r : ℤˣ, i ≠ j →
          (w true).δ * (w true).β i j - (w true).γ * (w true).α i j = r * (N * K) := by
        intro i j
        by_cases hij : i = j
        · exact ⟨1, fun h => absurd hij h⟩
        have h1 : ((w true).δ * (w true).β i j - (w true).γ * (w true).α i j).natAbs = N * K := by
          rcases Ne.lt_or_gt hij with h | h
          · rw [(hw true).β_eq_zero _ _ h, mul_zero, zero_sub, Int.natAbs_neg, Int.natAbs_mul,
              (hw true).γ_natAbs, (hent true i j).1 h]
          · rw [(hw true).α_eq_zero _ _ h, mul_zero, sub_zero, Int.natAbs_mul, (hw true).δ_natAbs,
              (hent true i j).2 h]
        rcases Int.natAbs_eq ((w true).δ * (w true).β i j - (w true).γ * (w true).α i j) with h | h
        · exact ⟨1, fun _ => by rw [h, h1]; simp⟩
        · exact ⟨-1, fun _ => by rw [h, h1]; simp⟩
      choose r hr using hr
      have hsr : ∀ k i j (hij : i ≠ j), s k ⟨(i, j), hij⟩ * r (strandSwap k i) (strandSwap k j) =
          r i j * (u k i * (u k j)⁻¹) := by
        intro k i j hij
        have h1 := hm true k i j hij
        rw [hr i j hij, hr _ _ ((strandSwap k).injective.ne hij)] at h1
        have h2 : (N : ℤ) * K ≠ 0 := by exact_mod_cast (Nat.mul_pos (Nat.pos_of_ne_zero hN) hK0).ne'
        have h3 := mul_right_cancel₀ h2 (a := s k ⟨(i, j), hij⟩ * (r i j : ℤ))
          (c := u k i * v k j * r (strandSwap k i) (strandSwap k j)) (by linear_combination h1)
        rw [← eq_inv_of_mul_eq_one_right (huv k j)]
        have h4 := fun a : ℤˣ => congrArg (Units.val (α := ℤ)) (Int.units_mul_self a)
        refine Units.ext ?_
        have h5 := h4 (s k ⟨(i, j), hij⟩)
        have h6 := h4 (u k i * v k j)
        simp only [Units.val_mul, Units.val_one] at h5 h6 ⊢
        linear_combination -(s k ⟨(i, j), hij⟩ * (u k i * v k j : ℤ)) * h3 +
          r i j * (u k i * v k j : ℤ) * h5 -
          s k ⟨(i, j), hij⟩ * (r (strandSwap k i) (strandSwap k j) : ℤ) * h6
      refine false_of_smallMap (F := ZMod K)
        (r := fun i j => Units.map (Int.castRingHom (ZMod K)).toMonoidHom (r i j)) hn (fun k =>
          ⟨fun i => Units.map (Int.castRingHom (ZMod K)).toMonoidHom (u k i), smallMap_comp
            (hs k (ZMod K)) fun i j hij => ?_⟩) (hw true) (hw false) (fun i j hij => ?_) (hu _)
      · have := congrArg (fun x : ℤˣ => ((x : ℤ) : ZMod K)) (hsr k i j hij)
        simpa using this
      · have h := fun b => hzero K dvd_rfl b i j hij
        exact ⟨(h true).1, (h true).2, h false⟩
  refine ⟨Nat.eq_one_of_mul_eq_one_right hK1, fun b i j => ⟨fun h => ?_, fun h => ?_⟩⟩
  · rw [Int.isUnit_iff_natAbs_eq, (hent b i j).1 h, hK1]
  · rw [Int.isUnit_iff_natAbs_eq, (hent b i j).2 h, hK1]

end NgDGA
