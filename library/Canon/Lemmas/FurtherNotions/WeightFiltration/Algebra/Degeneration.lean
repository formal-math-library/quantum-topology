/-
Double complexes whose spectral sequence degenerates at the second page.
-/
import Canon.Lemmas.FurtherNotions.WeightFiltration.Algebra.Ddc

/-!
# Degeneration at the second page

The spectral sequence of a double complex, filtered by the columns, degenerates at the second page
when a class of the first `r` columns that extends to one more column extends to all of them.  This
is so without vertical differential, it does not change along quasi-isomorphisms on the columns, and
it holds therefore when there is a second differential as on the forms of a compact Kähler manifold.

## Main definitions

* `FurtherNotions.WeightFiltration.DoubleComplex.Degenerates K`

## Main results

* `FurtherNotions.WeightFiltration.DoubleComplex.Hom.degenerates_iff_of_isQuasiIso`
* `FurtherNotions.WeightFiltration.DoubleComplex.Ddc.degenerates`
* `FurtherNotions.WeightFiltration.DoubleComplex.Degenerates.of_retract`
-/

namespace FurtherNotions.WeightFiltration.DoubleComplex

universe u u' v v' w w'

variable {k : Type u} [CommRing k] {K : DoubleComplex.{u, v} k} {L : DoubleComplex.{u, v'} k}

variable (K) in
/-- The spectral sequence of the double complex **degenerates** at the second page: a class of the
columns below `r` that extends to one more column extends to all columns. -/
def Degenerates : Prop :=
  ∀ (r : ℕ) (x : K.Total), (∀ p < r + 1, K.totalD x p = 0) →
    ∃ y, K.totalD y = 0 ∧ K.VanishesBelow r (y - x)

/-- Without vertical differential the spectral sequence degenerates. -/
theorem degenerates_of_d_eq_zero (hK : ∀ p q x, K.d p q x = 0) : K.Degenerates := by
  intro r x hx
  have hK' p (y : ∀ q, K.X p q) : K.columnD p y = 0 := columnD_eq_zero.2 fun q => hK p q _
  refine ⟨fun p => if p < r then x p else 0, funext fun p => ?_, 0, fun p hp => ?_⟩
  · rcases p with _ | p
    · rw [totalD_zero, hK']
      rfl
    · rw [totalD_succ, hK', smul_zero, zero_add]
      change K.columnδ p (if p < r then x p else 0) = 0
      split_ifs with hp
      · have := hx (p + 1) (Nat.succ_lt_succ hp)
        rwa [totalD_succ, hK', smul_zero, zero_add] at this
      · exact map_zero _
  · rw [map_zero, Pi.sub_apply, if_pos hp, sub_self]
    rfl

/-- The difference of two families that are coboundaries in the columns below `r` is one. -/
theorem VanishesBelow.sub {r : ℕ} {x y : K.Total} (hx : K.VanishesBelow r x)
    (hy : K.VanishesBelow r y) : K.VanishesBelow r (x - y) := by
  obtain ⟨z, hz⟩ := hx
  obtain ⟨w, hw⟩ := hy
  exact ⟨z - w, fun p hp => by rw [map_sub, Pi.sub_apply, hz p hp, hw p hp, Pi.sub_apply]⟩

/-- Degeneration does not change along quasi-isomorphisms on the columns. -/
theorem Hom.degenerates_iff_of_isQuasiIso {φ : Hom K L} (hφ : φ.IsQuasiIso) :
    K.Degenerates ↔ L.Degenerates := by
  constructor
  · intro h r u hu
    obtain ⟨v, w, hv, hw⟩ := hφ.exists_total (isLowerSet_Iio (r + 1)) (x := 0) (u := u)
      (fun p _ => congrFun (map_zero _) p) fun p hp => by rw [map_zero, hu p hp]; rfl
    obtain ⟨y, hy, hyv⟩ := h r v hv
    refine ⟨φ.total y, by rw [← total_totalD, hy, map_zero], ?_⟩
    have := (hyv.map φ).sub ⟨w, fun p hp => hw p (Nat.lt_succ_of_lt hp)⟩
    rwa [map_sub, ← Pi.sub_def u (φ.total v), sub_sub_sub_cancel_right] at this
  · intro h r x hx
    obtain ⟨u, hu, hux⟩ := h r (φ.total x) fun p hp => by
      rw [← total_totalD]
      exact (congrArg (φ.column p) (hx p hp)).trans (map_zero _)
    obtain ⟨v, w, hv, hw⟩ := hφ.exists_total isLowerSet_univ (x := 0) (u := u)
      (fun p _ => congrFun (map_zero _) p) fun p _ => by rw [map_zero, hu]
    have hz : L.VanishesBelow r (φ.total (v - x)) := by
      have := hux.sub ⟨w, fun p _ => hw p trivial⟩
      rwa [← Pi.sub_def u (φ.total v), sub_sub_sub_cancel_left, ← map_sub] at this
    obtain ⟨z, hz⟩ := hz
    obtain ⟨y, -, hy, -⟩ := hφ.exists_total (isLowerSet_Iio r) (fun p hp => by
      rw [map_sub, Pi.sub_apply, hx p (Nat.lt_succ_of_lt hp), hv p trivial]
      exact sub_zero _) fun p hp => (hz p hp).symm
    exact ⟨v, funext fun p => hv p trivial, y, hy⟩

/-- A double complex with a second differential degenerates. -/
theorem Ddc.degenerates (C : K.Ddc) : K.Degenerates :=
  (Hom.degenerates_iff_of_isQuasiIso C.isQuasiIso_incl).1 <|
    (Hom.degenerates_iff_of_isQuasiIso C.isQuasiIso_proj).2 <|
      degenerates_of_d_eq_zero fun _ _ _ => rfl

section Retract

variable {k' : Type u'} [CommRing k'] {L : DoubleComplex.{u', v'} k'}

/-- An additive map commutes with the signs of two rings. -/
theorem map_neg_one_pow_smul {M : Type w} {N : Type w'} [AddCommGroup M] [Module k M]
    [AddCommGroup N] [Module k' N] (f : M →+ N) (n : ℕ) (x : M) :
    f ((-1 : k) ^ n • x) = (-1 : k') ^ n • f x := by
  induction n with
  | zero => simp
  | succ n ih => simp [pow_succ', ih]

/-- Additive maps that commute with the differentials commute with the total differential. -/
theorem totalD_map {f : ∀ p q, K.X p q →+ L.X p q}
    (hd : ∀ p q x, f p (q + 1) (K.d p q x) = L.d p q (f p q x))
    (hδ : ∀ p q x, f (p + 1) q (K.δ p q x) = L.δ p q (f p q x)) (x : K.Total) (p q : ℕ) :
    L.totalD (fun p q => f p q (x p q)) p q = f p q (K.totalD x p q) := by
  rcases p with _ | p <;> rcases q with _ | q <;> simp [hd, hδ,
    map_neg_one_pow_smul (k := k) (k' := k')]

/-- A retract, by additive maps, of a double complex that degenerates does so too. -/
theorem Degenerates.of_retract (hL : L.Degenerates) {f : ∀ p q, K.X p q →+ L.X p q}
    {g : ∀ p q, L.X p q →+ K.X p q} (hgf : ∀ p q x, g p q (f p q x) = x)
    (hfd : ∀ p q x, f p (q + 1) (K.d p q x) = L.d p q (f p q x))
    (hfδ : ∀ p q x, f (p + 1) q (K.δ p q x) = L.δ p q (f p q x))
    (hgd : ∀ p q x, g p (q + 1) (L.d p q x) = K.d p q (g p q x))
    (hgδ : ∀ p q x, g (p + 1) q (L.δ p q x) = K.δ p q (g p q x)) : K.Degenerates := by
  intro r x hx
  obtain ⟨y, hy, z, hz⟩ := hL r (fun p q => f p q (x p q)) fun p hp => funext fun q => by
    rw [totalD_map hfd hfδ, hx p hp]
    exact map_zero _
  refine ⟨fun p q => g p q (y p q), funext fun p => funext fun q => ?_,
    fun p q => g p q (z p q), fun p hp => funext fun q => ?_⟩
  · rw [totalD_map hgd hgδ, hy]
    exact map_zero _
  · rw [totalD_map hgd hgδ, hz p hp]
    exact (map_sub _ _ _).trans (congrArg _ (hgf p q _))

end Retract

end FurtherNotions.WeightFiltration.DoubleComplex
