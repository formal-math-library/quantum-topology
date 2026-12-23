import Canon.Lemmas.LatticeConjectures.LevinWen.Corner.Exchange
import Canon.Lemmas.LatticeConjectures.LevinWen.General.CornerProducts
import Canon.Lemmas.LatticeConjectures.LevinWen.General.JunctionBend

/-!
# The adjoint of a corner

The adjoint of the corner of a string is the corner of the dual string, between bent junctions.
Each identity is one pentagon of a pair, solved by the unitarity of the bend.

## Main results

* `LatticeConjectures.LevinWenNet.conjTranspose_cornerL`, `conjTranspose_cornerMid`,
  `conjTranspose_cornerR`: the adjoints of the three corners.
-/

open Matrix

namespace LatticeConjectures.LevinWenNet

open FusionTheory LevinWen

universe u

variable {M : Type u} [Fintype M] [DecidableEq M] (T : FusionTheory M)

/-! ### The identities of the F-symbols -/

variable {T}

/-- The pentagon of a pair on the left of a corner. -/
theorem sum_bendLeft_mul_star_mul_F {s a a' b c c' : M} (ψa : T.V s a a') (ψc : T.V s c c')
    (x' : T.V a' b c') (x : T.V a b c) :
    ∑ φc : T.V (T.dual s) c' c, ∑ φa : T.V (T.dual s) a' a,
        T.bendLeft (T.cupRev s) a a' ψa φa * star (T.bendLeft (T.cupRev s) c c' ψc φc) *
          T.F (T.dual s) a' b c ⟨a, φa, x⟩ ⟨c', φc, x'⟩ =
      ((T.qdim c' / (T.qdim s * T.qdim c) : ℝ) : ℂ) *
        star (T.F s a b c' ⟨a', ψa, x'⟩ ⟨c, ψc, x⟩) := by
  classical
  have hrow : ∀ φc : T.V (T.dual s) c' c,
      ∑ φa : T.V (T.dual s) a' a,
          T.bendLeft (T.cupRev s) a a' ψa φa * T.F (T.dual s) a' b c ⟨a, φa, x⟩ ⟨c', φc, x'⟩ =
        ∑ ψ : T.V s c c', T.bendLeft (T.cupRev s) c c' ψ φc *
          star (T.F s a b c' ⟨a', ψa, x'⟩ ⟨c, ψ, x⟩) := by
    intro φc
    let W : (Σ t, T.V s t c' × T.V a b t) → ℂ := fun R => star (T.F s a b c' ⟨a', ψa, x'⟩ R)
    let G : (Σ t, T.V s t c' × T.V a b t) → ℂ := fun R => ∑ g : T.V T.one R.1 c,
      T.F T.one a b c ⟨a, T.unitR a, x⟩ ⟨R.1, g, R.2.2⟩ *
        T.F (T.dual s) s R.1 c ⟨T.one, T.cupRev s, g⟩ ⟨c', φc, R.2.1⟩
    have hp : ∀ R, G R = ∑ r, ∑ h : T.V (T.dual s) r a, ∑ i : T.V s a r, ∑ j : T.V r b c',
        T.F (T.dual s) s a a ⟨T.one, T.cupRev s, T.unitR a⟩ ⟨r, h, i⟩ *
          T.F (T.dual s) r b c ⟨a, h, x⟩ ⟨c', φc, j⟩ * T.F s a b c' ⟨r, i, j⟩ R := fun R =>
      T.pentagon (T.dual s) s a b c T.one a c' R.1 (T.cupRev s) (T.unitR a) x φc R.2.1 R.2.2
    calc _ = ∑ R, W R * G R := by
          simp only [hp, Finset.mul_sum]
          rw [Finset.sum_comm, Fintype.sum_eq_single a']
          · symm
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun h _ => ?_
            rw [Finset.sum_comm, Fintype.sum_eq_single ψa]
            · rw [Finset.sum_comm, Fintype.sum_eq_single x']
              · rw [← mul_one (T.bendLeft _ _ _ _ _ * _),
                  ← (T.F_mul_star s a b c' ⟨a', ψa, x'⟩ ⟨a', ψa, x'⟩).trans (if_pos rfl),
                  Finset.mul_sum]
                refine Finset.sum_congr rfl fun R _ => ?_
                simp only [W, bendLeft, of_apply]
                ring
              · intro j hj
                have h0 := T.F_mul_star s a b c' ⟨a', ψa, j⟩ ⟨a', ψa, x'⟩
                rw [if_neg (by simp [hj])] at h0
                rw [← mul_zero (T.F (T.dual s) s a a ⟨T.one, T.cupRev s, T.unitR a⟩ ⟨a', h, ψa⟩ *
                  T.F (T.dual s) a' b c ⟨a, h, x⟩ ⟨c', φc, j⟩), ← h0, Finset.mul_sum]
                exact Finset.sum_congr rfl fun R _ => by simp only [W]; ring
            · intro i hi
              rw [Finset.sum_comm]
              refine Finset.sum_eq_zero fun j _ => ?_
              have h0 := T.F_mul_star s a b c' ⟨a', i, j⟩ ⟨a', ψa, x'⟩
              rw [if_neg (by simp [hi])] at h0
              rw [← mul_zero (T.F (T.dual s) s a a ⟨T.one, T.cupRev s, T.unitR a⟩ ⟨a', h, i⟩ *
                T.F (T.dual s) a' b c ⟨a, h, x⟩ ⟨c', φc, j⟩), ← h0, Finset.mul_sum]
              exact Finset.sum_congr rfl fun R _ => by simp only [W]; ring
          · intro r hr
            rw [Finset.sum_comm]
            refine Finset.sum_eq_zero fun h _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_eq_zero fun i _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_eq_zero fun j _ => ?_
            have h0 := T.F_mul_star s a b c' ⟨r, i, j⟩ ⟨a', ψa, x'⟩
            rw [if_neg fun e => hr (congrArg Sigma.fst e)] at h0
            rw [← mul_zero (T.F (T.dual s) s a a ⟨T.one, T.cupRev s, T.unitR a⟩ ⟨r, h, i⟩ *
              T.F (T.dual s) r b c ⟨a, h, x⟩ ⟨c', φc, j⟩), ← h0, Finset.mul_sum]
            exact Finset.sum_congr rfl fun R _ => by simp only [W]; ring
      _ = _ := by
          rw [Fintype.sum_sigma, Fintype.sum_eq_single c]
          · rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun ψ _ => ?_
            rw [Fintype.sum_eq_single x]
            · simp only [G, W]
              rw [Fintype.sum_eq_single (T.unitR c) fun g hg => absurd (T.unitR_unique c g) hg,
                T.F_vacuum_left, if_pos rfl, one_mul, mul_comm]
              rfl
            · intro z hz
              simp only [G, W]
              rw [Fintype.sum_eq_single (T.unitR c) fun g hg => absurd (T.unitR_unique c g) hg,
                T.F_vacuum_left, if_neg (Ne.symm hz), zero_mul, mul_zero]
          · intro t ht
            have : IsEmpty (T.V T.one t c) := ⟨fun g => ht (T.vacuum_left _ _ g)⟩
            simp [G]
  calc _ = ∑ φc : T.V (T.dual s) c' c, star (T.bendLeft (T.cupRev s) c c' ψc φc) *
        ∑ ψ : T.V s c c', T.bendLeft (T.cupRev s) c c' ψ φc *
          star (T.F s a b c' ⟨a', ψa, x'⟩ ⟨c, ψ, x⟩) := by
        refine Finset.sum_congr rfl fun φc _ => ?_
        rw [← hrow φc, Finset.mul_sum]
        exact Finset.sum_congr rfl fun φa _ => by ring
    _ = ∑ ψ : T.V s c c', (T.bendLeft (T.cupRev s) c c' * (T.bendLeft (T.cupRev s) c c')ᴴ) ψ ψc *
          star (T.F s a b c' ⟨a', ψa, x'⟩ ⟨c, ψ, x⟩) := by
        simp only [Finset.mul_sum, Matrix.mul_apply, conjTranspose_apply, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun ψ _ => Finset.sum_congr rfl fun φc _ => by ring
    _ = _ := by
        simp [T.bendLeft_mul_conjTranspose, Matrix.one_apply]

/-- The pentagon of a pair on the right of a corner. -/
theorem sum_bendRight_mul_star_mul_F {o a b b' c c' : M} (χb : T.V b o b') (χc : T.V c o c')
    (x' : T.V a b' c') (x : T.V a b c) :
    ∑ φc : T.V c' (T.dual o) c, ∑ φb : T.V b' (T.dual o) b,
        T.bendRight (T.cup o) b b' χb φb * star (T.bendRight (T.cup o) c c' χc φc) *
          T.F a b' (T.dual o) c ⟨c', x', φc⟩ ⟨b, x, φb⟩ =
      ((T.qdim c' / (T.qdim o * T.qdim c) : ℝ) : ℂ) *
        star (T.F a b o c' ⟨c, x, χc⟩ ⟨b', x', χb⟩) := by
  classical
  have hrow : ∀ φc : T.V c' (T.dual o) c,
      ∑ φb : T.V b' (T.dual o) b,
          T.bendRight (T.cup o) b b' χb φb * T.F a b' (T.dual o) c ⟨c', x', φc⟩ ⟨b, x, φb⟩ =
        ∑ χ : T.V c o c', T.bendRight (T.cup o) c c' χ φc *
          star (T.F a b o c' ⟨c, x, χ⟩ ⟨b', x', χb⟩) := by
    intro φc
    let W : (Σ p, T.V a b p × T.V p o c') → ℂ := fun L => star (T.F a b o c' L ⟨b', x', χb⟩)
    let G : (Σ p, T.V a b p × T.V p o c') → ℂ := fun L => ∑ g : T.V L.1 T.one c,
      T.F L.1 o (T.dual o) c ⟨c', L.2.2, φc⟩ ⟨T.one, g, T.cup o⟩ *
        T.F a b T.one c ⟨L.1, L.2.1, g⟩ ⟨b, x, T.unitL b⟩
    have hp : ∀ L, G L = ∑ r, ∑ h : T.V a r c', ∑ i : T.V b o r, ∑ j : T.V r (T.dual o) b,
        T.F a b o c' L ⟨r, h, i⟩ * T.F a r (T.dual o) c ⟨c', h, φc⟩ ⟨b, x, j⟩ *
          T.F b o (T.dual o) b ⟨r, i, j⟩ ⟨T.one, T.unitL b, T.cup o⟩ := fun L =>
      T.pentagon a b o (T.dual o) c L.1 c' b T.one L.2.1 L.2.2 φc x (T.unitL b) (T.cup o)
    calc _ = ∑ L, W L * G L := by
          simp only [hp, Finset.mul_sum]
          rw [Finset.sum_comm, Fintype.sum_eq_single b']
          · symm
            rw [Finset.sum_comm, Fintype.sum_eq_single x']
            · rw [Finset.sum_comm, Fintype.sum_eq_single χb]
              · rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun j _ => ?_
                rw [← mul_one (T.bendRight _ _ _ _ _ * _),
                  ← (T.star_F_mul a b o c' ⟨b', x', χb⟩ ⟨b', x', χb⟩).trans (if_pos rfl),
                  Finset.mul_sum]
                refine Finset.sum_congr rfl fun L _ => ?_
                simp only [W, bendRight, of_apply]
                ring
              · intro i hi
                rw [Finset.sum_comm]
                refine Finset.sum_eq_zero fun j _ => ?_
                have h0 := T.star_F_mul a b o c' ⟨b', x', χb⟩ ⟨b', x', i⟩
                rw [if_neg (by simp [Ne.symm hi])] at h0
                rw [← mul_zero (T.F a b' (T.dual o) c ⟨c', x', φc⟩ ⟨b, x, j⟩ *
                  T.F b o (T.dual o) b ⟨b', i, j⟩ ⟨T.one, T.unitL b, T.cup o⟩), ← h0,
                  Finset.mul_sum]
                exact Finset.sum_congr rfl fun L _ => by simp only [W]; ring
            · intro h hh
              rw [Finset.sum_comm]
              refine Finset.sum_eq_zero fun i _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_eq_zero fun j _ => ?_
              have h0 := T.star_F_mul a b o c' ⟨b', x', χb⟩ ⟨b', h, i⟩
              rw [if_neg (by simp [Ne.symm hh])] at h0
              rw [← mul_zero (T.F a b' (T.dual o) c ⟨c', h, φc⟩ ⟨b, x, j⟩ *
                T.F b o (T.dual o) b ⟨b', i, j⟩ ⟨T.one, T.unitL b, T.cup o⟩), ← h0,
                Finset.mul_sum]
              exact Finset.sum_congr rfl fun L _ => by simp only [W]; ring
          · intro r hr
            rw [Finset.sum_comm]
            refine Finset.sum_eq_zero fun h _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_eq_zero fun i _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_eq_zero fun j _ => ?_
            have h0 := T.star_F_mul a b o c' ⟨b', x', χb⟩ ⟨r, h, i⟩
            rw [if_neg fun e => hr (congrArg Sigma.fst e).symm] at h0
            rw [← mul_zero (T.F a r (T.dual o) c ⟨c', h, φc⟩ ⟨b, x, j⟩ *
              T.F b o (T.dual o) b ⟨r, i, j⟩ ⟨T.one, T.unitL b, T.cup o⟩), ← h0, Finset.mul_sum]
            exact Finset.sum_congr rfl fun L _ => by simp only [W]; ring
      _ = _ := by
          rw [Fintype.sum_sigma, Fintype.sum_eq_single c]
          · rw [Fintype.sum_prod_type, Fintype.sum_eq_single x]
            · refine Finset.sum_congr rfl fun χ _ => ?_
              simp only [G, W]
              rw [Fintype.sum_eq_single (T.unitL c) fun g hg => absurd (T.unitL_unique c g) hg,
                T.F_vacuum_right, if_pos rfl, mul_one, mul_comm]
              rfl
            · intro z hz
              refine Finset.sum_eq_zero fun χ _ => ?_
              simp only [G, W]
              rw [Fintype.sum_eq_single (T.unitL c) fun g hg => absurd (T.unitL_unique c g) hg,
                T.F_vacuum_right, if_neg hz, mul_zero, mul_zero]
          · intro t ht
            have : IsEmpty (T.V t T.one c) := ⟨fun g => ht (T.vacuum_right _ _ g)⟩
            simp [G]
  calc _ = ∑ φc : T.V c' (T.dual o) c, star (T.bendRight (T.cup o) c c' χc φc) *
        ∑ χ : T.V c o c', T.bendRight (T.cup o) c c' χ φc *
          star (T.F a b o c' ⟨c, x, χ⟩ ⟨b', x', χb⟩) := by
        refine Finset.sum_congr rfl fun φc _ => ?_
        rw [← hrow φc, Finset.mul_sum]
        exact Finset.sum_congr rfl fun φb _ => by ring
    _ = ∑ χ : T.V c o c', (T.bendRight (T.cup o) c c' * (T.bendRight (T.cup o) c c')ᴴ) χ χc *
          star (T.F a b o c' ⟨c, x, χ⟩ ⟨b', x', χb⟩) := by
        simp only [Finset.mul_sum, Matrix.mul_apply, conjTranspose_apply, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun χ _ => Finset.sum_congr rfl fun φc _ => by ring
    _ = _ := by
        simp [T.bendRight_mul_conjTranspose, Matrix.one_apply, mul_comm (T.qdim c)]

/-- The pentagon of a pair at a turn. -/
theorem sum_star_bendRight_mul_F {o a a' b b' c : M} (χa : T.V a o a')
    (x' : T.V a' b' c) (x : T.V a b c) (κ : T.V (T.dual o) b b') :
    ∑ φ : T.V a' (T.dual o) a, star (T.bendRight (T.cup o) a a' χa φ) *
        T.F a' (T.dual o) b c ⟨a, φ, x⟩ ⟨b', x', κ⟩ =
      ∑ χ : T.V o b' b, T.bendLeft (T.cup o) b b' κ χ *
        star (T.F a o b' c ⟨a', χa, x'⟩ ⟨b, x, χ⟩) := by
  classical
  let L₀ : (Σ f, T.V a f c × T.V o b' f) → ℂ := fun R => T.F a o b' c ⟨a', χa, x'⟩ R
  let W : (Σ p, T.V a o p × T.V p (T.dual o) a) → ℂ := fun L =>
    star (T.F a o (T.dual o) a L ⟨T.one, T.unitL a, T.cup o⟩)
  let G : (Σ p, T.V a o p × T.V p (T.dual o) a) → (Σ f, T.V a f c × T.V o b' f) → ℂ := fun L R =>
    ∑ g : T.V L.1 b' c, T.F L.1 (T.dual o) b c ⟨a, L.2.2, x⟩ ⟨b', g, κ⟩ *
      T.F a o b' c ⟨L.1, L.2.1, g⟩ R
  have hp : ∀ L R, G L R = ∑ r, ∑ h : T.V a r a, ∑ i : T.V o (T.dual o) r, ∑ j : T.V r b R.1,
      T.F a o (T.dual o) a L ⟨r, h, i⟩ * T.F a r b c ⟨a, h, x⟩ ⟨R.1, R.2.1, j⟩ *
        T.F o (T.dual o) b R.1 ⟨r, i, j⟩ ⟨b', R.2.2, κ⟩ := fun L R =>
    T.pentagon a o (T.dual o) b c L.1 a R.1 b' L.2.1 L.2.2 x R.2.1 R.2.2 κ
  have hR : ∀ R, ∑ L, W L * G L R = if h : R.1 = b then
      (if x = h ▸ R.2.1 then T.bendLeft (T.cup o) b b' κ (h ▸ R.2.2) else 0) else 0 := by
    intro R
    simp only [hp, Finset.mul_sum]
    rw [Finset.sum_comm, Fintype.sum_eq_single T.one]
    · rw [Finset.sum_comm, Fintype.sum_eq_single (T.unitL a) fun h hh =>
        absurd (T.unitL_unique a h) hh, Finset.sum_comm, Fintype.sum_eq_single (T.cup o)]
      · obtain ⟨t, z, χ⟩ := R
        dsimp only
        by_cases ht : t = b
        · subst ht
          rw [dif_pos rfl, Finset.sum_comm, Fintype.sum_eq_single (T.unitR t) fun g hg =>
            absurd (T.unitR_unique t g) hg]
          calc _ = (∑ L, W L * T.F a o (T.dual o) a L ⟨T.one, T.unitL a, T.cup o⟩) *
                ((if x = z then 1 else 0) * T.bendLeft (T.cup o) t b' κ χ) := by
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun L _ => ?_
                rw [T.F_vacuum_middle]
                simp only [bendLeft, of_apply]
                ring
            _ = _ := by
                rw [(T.star_F_mul _ _ _ _ _ _).trans (if_pos rfl), one_mul, ite_mul, one_mul,
                  zero_mul]
        · have : IsEmpty (T.V T.one b t) := ⟨fun g => ht (T.vacuum_left _ _ g).symm⟩
          simp [ht]
      · intro i hi
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun j _ => ?_
        have h0 := T.star_F_mul a o (T.dual o) a ⟨T.one, T.unitL a, T.cup o⟩ ⟨T.one, T.unitL a, i⟩
        rw [if_neg (by simp [Ne.symm hi])] at h0
        rw [← mul_zero (T.F a T.one b c ⟨a, T.unitL a, x⟩ ⟨R.1, R.2.1, j⟩ *
          T.F o (T.dual o) b R.1 ⟨T.one, i, j⟩ ⟨b', R.2.2, κ⟩), ← h0, Finset.mul_sum]
        exact Finset.sum_congr rfl fun L _ => by simp only [W]; ring
    · intro r hr
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun h _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun j _ => ?_
      have h0 := T.star_F_mul a o (T.dual o) a ⟨T.one, T.unitL a, T.cup o⟩ ⟨r, h, i⟩
      rw [if_neg fun e => hr (congrArg Sigma.fst e).symm] at h0
      rw [← mul_zero (T.F a r b c ⟨a, h, x⟩ ⟨R.1, R.2.1, j⟩ *
        T.F o (T.dual o) b R.1 ⟨r, i, j⟩ ⟨b', R.2.2, κ⟩), ← h0, Finset.mul_sum]
      exact Finset.sum_congr rfl fun L _ => by simp only [W]; ring
  calc _ = ∑ L : (Σ p, T.V a o p × T.V p (T.dual o) a), W L * ∑ g : T.V L.1 b' c,
        T.F L.1 (T.dual o) b c ⟨a, L.2.2, x⟩ ⟨b', g, κ⟩ *
          ∑ R, T.F a o b' c ⟨L.1, L.2.1, g⟩ R * star (L₀ R) := by
        simp only [L₀, T.F_mul_star, W]
        rw [Fintype.sum_sigma, Fintype.sum_eq_single a', Fintype.sum_prod_type,
          Fintype.sum_eq_single χa]
        · refine Finset.sum_congr rfl fun φ _ => ?_
          simp [bendRight]
        · intro χ hχ
          simp [hχ]
        · intro p hp'
          simp [hp']
    _ = ∑ R, star (L₀ R) * ∑ L, W L * G L R := by
        simp only [G, Finset.mul_sum]
        conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun L _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun R _ => Finset.sum_congr rfl fun g _ => by ring
    _ = _ := by
        simp only [hR, L₀]
        rw [Fintype.sum_sigma, Fintype.sum_eq_single b, Fintype.sum_prod_type,
          Fintype.sum_eq_single x]
        · exact Finset.sum_congr rfl fun χ _ => by simp [mul_comm]
        · intro z hz
          simp [Ne.symm hz]
        · intro t ht
          simp [ht]

variable (T)

/-- Bending at a turn and bending back. -/
theorem bendLeft_mul_map_star (o b b' : M) :
    T.bendLeft (T.cupRev o) b' b * (T.bendLeft (T.cup o) b b').map star =
      star (T.F o (T.dual o) o o ⟨T.one, T.cup o, T.unitR o⟩ ⟨T.one, T.unitL o, T.cupRev o⟩) •
        (1 : Matrix (T.V o b' b) (T.V o b' b) ℂ) := by
  have h := congrArg (fun A => A.map (starRingEnd ℂ))
    (T.map_star_bendLeft_mul (a := o) (b := b') (c := b) (T.cup o) (T.cupRev o))
  ext φ χ
  have h' := congrFun (congrFun h φ) χ
  simpa [Matrix.mul_apply, Matrix.one_apply, apply_ite] using h'

/-! ### The adjoints -/

/-- The adjoint of a block. -/
theorem conjTranspose_block {a b c a' b' c' : M} (A : T.V a b c → T.V a' b' c' → ℂ) :
    (block T A)ᴴ = block T fun x' x => star (A x x') := by
  simp only [block, Matrix.conjTranspose_sum, Matrix.conjTranspose_single]
  exact Finset.sum_comm

/-- The bends at the two ends of the corners `cornerL` and `cornerR` cancel the weights. -/
theorem bendScale_mul_weight (s a b c a' c' : M) :
    bendScale T s a a' * bendScale T s c c' * ((T.qdim c' / (T.qdim s * T.qdim c) : ℝ) : ℂ) *
        ((T.vertexWeight a' b c' / T.vertexWeight a b c : ℝ) : ℂ) =
      ((T.vertexWeight a b c / T.vertexWeight a' b c' : ℝ) : ℂ) := by
  simp only [bendScale, ← Complex.ofReal_mul, Complex.ofReal_inj, vertexWeight]
  have := T.qdim_pos s
  have := T.qdim_pos a
  have := T.qdim_pos a'
  have := T.qdim_pos b
  have := T.qdim_pos c
  have := T.qdim_pos c'
  rw [← sq_eq_sq₀ (by positivity) (by positivity)]
  have h4 : ∀ r : ℝ, 0 ≤ r → (√r ^ 2) ^ 2 = r ^ 2 := fun r hr => by rw [Real.sq_sqrt hr]
  simp only [mul_pow, div_pow, Real.sq_sqrt, Real.sqrt_nonneg]
  rw [← sq_eq_sq₀ (by positivity) (by positivity)]
  simp only [mul_pow, div_pow, Real.sq_sqrt (show (0 : ℝ) ≤ T.qdim a' * T.qdim b / T.qdim c' by
    positivity), Real.sq_sqrt (show (0 : ℝ) ≤ T.qdim a * T.qdim b / T.qdim c by positivity),
    h4 (T.qdim s * T.qdim a / T.qdim a') (by positivity),
    h4 (T.qdim s * T.qdim c / T.qdim c') (by positivity)]
  field_simp

/-- The vertex weight is symmetric in the two legs. -/
theorem vertexWeight_swap (a b c : M) : T.vertexWeight a b c = T.vertexWeight b a c := by
  rw [FusionTheory.vertexWeight, FusionTheory.vertexWeight, mul_comm (T.qdim a)]

/-- The bends at the two ends of the corner `cornerMid` cancel the weights. -/
theorem bendScale_mul_weight_mid (s a b c a' b' : M) :
    bendScale T s a a' * bendScale T s b b' * ((T.qdim s)⁻¹ : ℝ) *
        ((T.vertexWeight a' b' c / T.vertexWeight a b c : ℝ) : ℂ) =
      ((T.vertexWeight a b c / T.vertexWeight a' b' c : ℝ) : ℂ) := by
  simp only [bendScale, ← Complex.ofReal_mul, Complex.ofReal_inj, vertexWeight]
  have := T.qdim_pos s
  have := T.qdim_pos a
  have := T.qdim_pos a'
  have := T.qdim_pos b
  have := T.qdim_pos b'
  have := T.qdim_pos c
  have h4 : ∀ r : ℝ, 0 ≤ r → (√r ^ 2) ^ 2 = r ^ 2 := fun r hr => by rw [Real.sq_sqrt hr]
  rw [← sq_eq_sq₀ (by positivity) (by positivity)]
  simp only [mul_pow, div_pow, inv_pow, Real.sq_sqrt, Real.sqrt_nonneg]
  rw [← sq_eq_sq₀ (by positivity) (by positivity)]
  simp only [mul_pow, div_pow, inv_pow,
    Real.sq_sqrt (show (0 : ℝ) ≤ T.qdim a' * T.qdim b' / T.qdim c by positivity),
    Real.sq_sqrt (show (0 : ℝ) ≤ T.qdim a * T.qdim b / T.qdim c by positivity),
    h4 (T.qdim s * T.qdim a / T.qdim a') (by positivity),
    h4 (T.qdim s * T.qdim b / T.qdim b') (by positivity)]
  field_simp

/-- A weighted sum of indicators, paired with a function of a junction. -/
theorem sum_smul_ite {ι N : Type*} [Fintype ι] [AddCommMonoid N] [Module ℂ N] (f : ι → State T)
    (w : ι → ℂ) (A : State T → N) :
    ∑ x, (∑ l, if x = f l then w l else 0) • A x = ∑ l, w l • A (f l) := by
  simp only [Finset.sum_smul]
  refine Finset.sum_comm.trans (Finset.sum_congr rfl fun l _ => ?_)
  rw [Fintype.sum_eq_single (f l) fun x hx => by rw [if_neg hx, zero_smul], if_pos rfl]

/-- Two weighted sums of indicators, paired with a function of two junctions. -/
theorem sum_sum_smul_mul {ι κ N : Type*} [Fintype ι] [Fintype κ] [AddCommMonoid N] [Module ℂ N]
    (f : ι → State T) (g : κ → State T) (v : ι → ℂ) (w : κ → ℂ) (A : State T → State T → N) :
    ∑ x, ∑ y, ((∑ l, if x = f l then v l else 0) * ∑ m, if y = g m then w m else 0) • A x y =
      ∑ p : ι × κ, (v p.1 * w p.2) • A (f p.1) (g p.2) := by
  simp only [mul_smul, ← Finset.smul_sum, sum_smul_ite, Fintype.sum_prod_type]

variable {T}

/-- **The adjoint of the corner between the first leg and the root.** -/
theorem conjTranspose_cornerL (s : M) (j k : State T) :
    (cornerL T s j k)ᴴ = ∑ j', ∑ k',
      (leftBend T j j' * star (leftBend T k k')) • cornerL T (T.dual s) j' k' := by
  by_cases h : j.1 = s ∧ k.1 = s
  swap
  · rw [cornerL_eq_zero h, conjTranspose_zero]
    refine (Finset.sum_eq_zero fun j' _ => Finset.sum_eq_zero fun k' _ => ?_).symm
    by_contra hne
    obtain ⟨hw, hc⟩ := smul_ne_zero_iff.1 hne
    obtain ⟨hj, hk⟩ := mul_ne_zero_iff.1 hw
    refine hc (cornerL_eq_zero fun e => h ?_)
    rw [leftBend_ne_zero hj, leftBend_ne_zero (star_ne_zero.1 hk)] at e
    have hd := (Function.Involutive.injective T.dual_dual)
    exact ⟨hd e.1, hd e.2⟩
  obtain ⟨hj, hk⟩ := h
  obtain ⟨s', a, a', ψa⟩ := j
  obtain ⟨s'', c, c', ψc⟩ := k
  subst hj
  change s'' = s' at hk
  subst hk
  simp only [leftBend_apply, star_sum, apply_ite star, star_zero]
  rw [sum_sum_smul_mul, cornerL_apply]
  simp only [cornerL_apply]
  change (∑ b, block T fun (x : T.V a b c) (x' : T.V a' b c') =>
      ((T.vertexWeight a b c / T.vertexWeight a' b c' : ℝ) : ℂ) *
        star (T.F s'' a b c' ⟨a', ψa, x'⟩ ⟨c, ψc, x⟩))ᴴ =
    ∑ p : T.V (T.dual s'') a' a × T.V (T.dual s'') c' c,
      (leftBendEntry T ψa p.1 * star (leftBendEntry T ψc p.2)) •
        ∑ b, block T fun (x' : T.V a' b c') (x : T.V a b c) =>
          ((T.vertexWeight a' b c' / T.vertexWeight a b c : ℝ) : ℂ) *
            star (T.F (T.dual s'') a' b c ⟨a, p.1, x⟩ ⟨c', p.2, x'⟩)
  simp only [conjTranspose_sum, conjTranspose_block, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [sum_smul_block]
  refine congrArg (block T) (funext fun x' => funext fun x => ?_)
  have key := congrArg star (sum_bendLeft_mul_star_mul_F ψa ψc x' x)
  simp only [star_sum, star_mul', Complex.star_def, Complex.conj_ofReal, Complex.conj_conj] at key
  calc _ = ((T.vertexWeight a b c / T.vertexWeight a' b c' : ℝ) : ℂ) *
        T.F s'' a b c' ⟨a', ψa, x'⟩ ⟨c, ψc, x⟩ := by
        rw [star_mul', star_star, Complex.star_def, Complex.conj_ofReal]
    _ = bendScale T s'' a a' * bendScale T s'' c c' *
          ((T.vertexWeight a' b c' / T.vertexWeight a b c : ℝ) : ℂ) *
          (((T.qdim c' / (T.qdim s'' * T.qdim c) : ℝ) : ℂ) *
            T.F s'' a b c' ⟨a', ψa, x'⟩ ⟨c, ψc, x⟩) := by
        rw [← bendScale_mul_weight T s'' a b c a' c']
        ring
    _ = _ := by
        have hp := turnPhase_mul_star T s''
        rw [Complex.star_def] at hp
        rw [← key, Finset.mul_sum, Fintype.sum_prod_type, Finset.sum_comm]
        refine Finset.sum_congr rfl fun φc _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun φa _ => ?_
        simp only [leftBendEntry, star_mul', star_bendScale, Complex.star_def, Complex.conj_conj]
        linear_combination -(bendScale T s'' a a' * bendScale T s'' c c' *
          ((T.vertexWeight a' b c' / T.vertexWeight a b c : ℝ) : ℂ) *
          (starRingEnd ℂ) (T.bendLeft (T.cupRev s'') a a' ψa φa) *
          T.bendLeft (T.cupRev s'') c c' ψc φc *
          (starRingEnd ℂ) (T.F (T.dual s'') a' b c ⟨a, φa, x⟩ ⟨c', φc, x'⟩)) *
          hp

/-- **The adjoint of the corner between the second leg and the root.** -/
theorem conjTranspose_cornerR (s : M) (j k : State T) :
    (cornerR T s j k)ᴴ = ∑ j', ∑ k',
      (rightBend T j j' * star (rightBend T k k')) • cornerR T (T.dual s) j' k' := by
  by_cases h : j.2.1 = T.dual s ∧ k.2.1 = T.dual s
  swap
  · rw [cornerR_eq_zero h, conjTranspose_zero]
    refine (Finset.sum_eq_zero fun j' _ => Finset.sum_eq_zero fun k' _ => ?_).symm
    by_contra hne
    obtain ⟨hw, hc⟩ := smul_ne_zero_iff.1 hne
    obtain ⟨hj, hk⟩ := mul_ne_zero_iff.1 hw
    refine hc (cornerR_eq_zero fun e => h ?_)
    rw [rightBend_ne_zero hj, rightBend_ne_zero (star_ne_zero.1 hk)] at e
    have hd := (Function.Involutive.injective T.dual_dual)
    exact ⟨hd e.1, hd e.2⟩
  obtain ⟨hj, hk⟩ := h
  obtain ⟨b, o, b', χb⟩ := j
  obtain ⟨c, o', c', χc⟩ := k
  subst hj hk
  simp only [rightBend_apply, star_sum, apply_ite star, star_zero]
  rw [sum_sum_smul_mul, cornerR_apply]
  simp only [cornerR_apply]
  change (∑ a, block T fun (x : T.V a b c) (x' : T.V a b' c') =>
      ((T.vertexWeight a b c / T.vertexWeight a b' c' : ℝ) : ℂ) *
        T.F a b (T.dual s) c' ⟨c, x, χc⟩ ⟨b', x', χb⟩)ᴴ =
    ∑ p : T.V b' (T.dual (T.dual s)) b × T.V c' (T.dual (T.dual s)) c,
      (rightBendEntry T χb p.1 * star (rightBendEntry T χc p.2)) •
        ∑ a, block T fun (x' : T.V a b' c') (x : T.V a b c) =>
          ((T.vertexWeight a b' c' / T.vertexWeight a b c : ℝ) : ℂ) *
            T.F a b' (T.dual (T.dual s)) c ⟨c', x', p.2⟩ ⟨b, x, p.1⟩
  simp only [conjTranspose_sum, conjTranspose_block, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [sum_smul_block]
  refine congrArg (block T) (funext fun x' => funext fun x => ?_)
  calc _ = ((T.vertexWeight a b c / T.vertexWeight a b' c' : ℝ) : ℂ) *
        star (T.F a b (T.dual s) c' ⟨c, x, χc⟩ ⟨b', x', χb⟩) := by
        rw [star_mul', Complex.star_def, Complex.conj_ofReal]
    _ = bendScale T (T.dual s) b b' * bendScale T (T.dual s) c c' *
          ((T.vertexWeight a b' c' / T.vertexWeight a b c : ℝ) : ℂ) *
          (((T.qdim c' / (T.qdim (T.dual s) * T.qdim c) : ℝ) : ℂ) *
            star (T.F a b (T.dual s) c' ⟨c, x, χc⟩ ⟨b', x', χb⟩)) := by
        rw [vertexWeight_swap T a b c, vertexWeight_swap T a b' c',
          ← bendScale_mul_weight T (T.dual s) b a c b' c']
        ring
    _ = _ := by
        rw [← sum_bendRight_mul_star_mul_F χb χc x' x, Finset.mul_sum, Fintype.sum_prod_type,
          Finset.sum_comm]
        refine Finset.sum_congr rfl fun φc _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun φb _ => ?_
        simp only [rightBendEntry, star_mul', star_bendScale]
        ring

/-- **The adjoint of the corner between the two legs.** -/
theorem conjTranspose_cornerMid (s : M) (j k : State T) :
    (cornerMid T s j k)ᴴ = ∑ j', ∑ k',
      (rightBend T j j' * leftBend T k k') • cornerMid T (T.dual s) j' k' := by
  by_cases h : j.2.1 = T.dual s ∧ k.1 = s
  swap
  · rw [cornerMid_eq_zero h, conjTranspose_zero]
    refine (Finset.sum_eq_zero fun j' _ => Finset.sum_eq_zero fun k' _ => ?_).symm
    by_contra hne
    obtain ⟨hw, hc⟩ := smul_ne_zero_iff.1 hne
    obtain ⟨hj, hk⟩ := mul_ne_zero_iff.1 hw
    refine hc (cornerMid_eq_zero fun e => h ?_)
    rw [rightBend_ne_zero hj, leftBend_ne_zero hk] at e
    have hd := (Function.Involutive.injective T.dual_dual)
    exact ⟨hd e.1, hd e.2⟩
  obtain ⟨hj, hk⟩ := h
  obtain ⟨a, o, a', χa⟩ := j
  obtain ⟨s', b, b', ψb⟩ := k
  subst hk
  change o = T.dual s' at hj
  subst hj
  simp only [rightBend_apply, leftBend_apply]
  rw [sum_sum_smul_mul, cornerMid_apply]
  simp only [cornerMid_apply]
  change (∑ c, block T fun (x : T.V a b c) (x' : T.V a' b' c) =>
      ((T.vertexWeight a b c / T.vertexWeight a' b' c * Real.sqrt (T.qdim s') : ℝ) : ℂ) *
        ∑ χ : T.V (T.dual s') b' b, T.bendLeft (T.cupRev s') b b' ψb χ *
          star (T.F a (T.dual s') b' c ⟨a', χa, x'⟩ ⟨b, x, χ⟩))ᴴ =
    ∑ p : T.V a' (T.dual (T.dual s')) a × T.V (T.dual s') b' b,
      (rightBendEntry T χa p.1 * leftBendEntry T ψb p.2) •
        ∑ c, block T fun (x' : T.V a' b' c) (x : T.V a b c) =>
          ((T.vertexWeight a' b' c / T.vertexWeight a b c *
              Real.sqrt (T.qdim (T.dual s')) : ℝ) : ℂ) *
            ∑ κ : T.V (T.dual (T.dual s')) b b', T.bendLeft (T.cupRev (T.dual s')) b' b p.2 κ *
              star (T.F a' (T.dual (T.dual s')) b c ⟨a, p.1, x⟩ ⟨b', x', κ⟩)
  simp only [conjTranspose_sum, conjTranspose_block, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [sum_smul_block]
  refine congrArg (block T) (funext fun x' => funext fun x => ?_)
  set P : ℂ := bendScale T (T.dual s') a a' * bendScale T s' b b' *
    ((T.vertexWeight a' b' c / T.vertexWeight a b c * Real.sqrt (T.qdim (T.dual s')) : ℝ) : ℂ)
  have hz : turnPhase T s' * star (T.F (T.dual s') (T.dual (T.dual s')) (T.dual s') (T.dual s')
      ⟨T.one, T.cup (T.dual s'), T.unitR (T.dual s')⟩
      ⟨T.one, T.unitL (T.dual s'), T.cupRev (T.dual s')⟩) = ((T.qdim s')⁻¹ : ℝ) := by
    rw [turnPhase, mul_assoc, Complex.star_def, Complex.mul_conj',
      T.norm_zigzag (T.cup (T.dual s')) (T.cupRev (T.dual s')), T.qdim_dual]
    have := (T.qdim_pos s').ne'
    push_cast
    field_simp
  calc _ = ((T.vertexWeight a b c / T.vertexWeight a' b' c * Real.sqrt (T.qdim s') : ℝ) : ℂ) *
        ∑ χ : T.V (T.dual s') b' b, star (T.bendLeft (T.cupRev s') b b' ψb χ) *
          T.F a (T.dual s') b' c ⟨a', χa, x'⟩ ⟨b, x, χ⟩ := by
        simp only [star_mul', star_sum, Complex.star_def, Complex.conj_ofReal, Complex.conj_conj]
    _ = P * turnPhase T s' * ∑ φb : T.V (T.dual s') b' b,
          star (T.bendLeft (T.cupRev s') b b' ψb φb) * ∑ χ : T.V (T.dual s') b' b,
            ((T.bendLeft (T.cupRev (T.dual s')) b' b *
              (T.bendLeft (T.cup (T.dual s')) b b').map star) φb χ) *
                T.F a (T.dual s') b' c ⟨a', χa, x'⟩ ⟨b, x, χ⟩ := by
        rw [bendLeft_mul_map_star]
        simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
          ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun χ _ => ?_
        have hw := bendScale_mul_weight_mid T s' a b c a' b'
        simp only [P, bendScale, T.qdim_dual, Complex.ofReal_mul] at hw ⊢
        rw [← hz] at hw
        rw [← hw]
        ring
    _ = P * turnPhase T s' * ∑ φb : T.V (T.dual s') b' b,
          star (T.bendLeft (T.cupRev s') b b' ψb φb) * ∑ κ : T.V (T.dual (T.dual s')) b b',
            T.bendLeft (T.cupRev (T.dual s')) b' b φb κ *
              ∑ φa : T.V a' (T.dual (T.dual s')) a, T.bendRight (T.cup (T.dual s')) a a' χa φa *
                star (T.F a' (T.dual (T.dual s')) b c ⟨a, φa, x⟩ ⟨b', x', κ⟩) := by
        refine congrArg _ (Finset.sum_congr rfl fun φb _ => congrArg _ ?_)
        simp only [Matrix.mul_apply, map_apply, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun κ _ => ?_
        have h := congrArg star (sum_star_bendRight_mul_F χa x' x κ)
        simp only [star_sum, star_mul', star_star] at h
        rw [h, Finset.mul_sum]
        exact Finset.sum_congr rfl fun χ _ => mul_assoc _ _ _
    _ = _ := by
        simp only [Fintype.sum_prod_type, Finset.mul_sum]
        conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun φb _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun φa _ => Finset.sum_congr rfl fun κ _ => ?_
        simp only [P, rightBendEntry, leftBendEntry]
        ring

end LatticeConjectures.LevinWenNet
