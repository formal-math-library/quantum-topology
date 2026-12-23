import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.Chart.InvariantFlag
import Mathlib.GroupTheory.Perm.Sign

/-!
# The Weyl group acts on the fixed flags of a regular element

For a regular element the relative positions of its fixed flags multiply, so that the flags in the
position of a product are reached through those of the factors; and the simple transpositions at
single places generate the families of permutations.

## Main statements

* `GarsideBaxter.DonaldsonThomas.forall_of_mulSingle_swap`: generation.
* `GarsideBaxter.DonaldsonThomas.IsRegularAt.of_relativePosition`: the other fixed flags are
  regular too.
* `GarsideBaxter.DonaldsonThomas.IsRegularAt.relativePosition_mul_iff`: positions multiply.
-/

open Matrix FockGoncharov HigherTeichmuller
open scoped MatrixGroups

namespace GarsideBaxter.DonaldsonThomas

/-- **Generation.** A property of families of permutations that holds for the constant `1`, is
closed under products and holds for each transposition of neighbours at one place holds always. -/
theorem forall_of_mulSingle_swap {ι : Type*} [Finite ι] [DecidableEq ι] {m : ℕ}
    {Q : (ι → Equiv.Perm (Fin m)) → Prop} (h1 : Q 1)
    (hmul : ∀ v w, Q v → Q w → Q (v * w))
    (hswap : ∀ p (i j : Fin m), (i : ℕ) + 1 = j → Q (Pi.mulSingle p (Equiv.swap i j))) :
    ∀ w, Q w := by
  have hsingle : ∀ p u, Q (Pi.mulSingle p u) := by
    intro p
    cases m with
    | zero => exact fun u => by rw [Subsingleton.elim u 1, Pi.mulSingle_one]; exact h1
    | succ n =>
      intro u
      have hu : u ∈ Submonoid.closure
          (Set.range fun i : Fin n => Equiv.swap i.castSucc i.succ) := by
        rw [Equiv.Perm.mclosure_swap_castSucc_succ]
        trivial
      induction hu using Submonoid.closure_induction with
      | mem u hu =>
        obtain ⟨i, rfl⟩ := hu
        exact hswap p _ _ (by simp)
      | one => rw [Pi.mulSingle_one]; exact h1
      | mul u v _ _ hu hv => rw [Pi.mulSingle_mul]; exact hmul _ _ hu hv
  have key : ∀ s : Finset ι, ∀ w : ι → Equiv.Perm (Fin m), (∀ p ∉ s, w p = 1) → Q w := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact fun w hw => by rw [show w = 1 from funext fun p => hw p (by simp)]; exact h1
    | insert a s ha ih =>
      intro w hw
      rw [show w = Pi.mulSingle a (w a) * Function.update w a 1 from funext fun p => by
        by_cases hp : p = a
        · subst hp; simp
        · simp [hp]]
      refine hmul _ _ (hsingle a _) (ih _ fun p hp => ?_)
      by_cases hpa : p = a
      · subst hpa; simp
      · simp [hpa, hw p (by simp [hp, hpa])]
  intro w
  have := Fintype.ofFinite ι
  exact key Finset.univ w fun p hp => absurd (Finset.mem_univ p) hp

variable {K : Type*} [Field K] {m : ℕ}

/-- Two flags in position `1` are equal. -/
theorem hasRelativePosition_one_iff {F F' : Flag K m} : HasRelativePosition F F' 1 ↔ F' = F := by
  constructor
  · rintro ⟨g, g', rfl, rfl, h⟩
    exact congrArg _ (Units.ext (h.trans (submatrix_id_id _)))
  · rintro rfl
    induction F' using QuotientGroup.induction_on with
    | H g => exact ⟨g, g, rfl, rfl, (submatrix_id_id _).symm⟩

/-- A regular element is regular at each of its fixed flags. -/
theorem IsRegularAt.of_relativePosition {A : PGL(m, K)} {F F' : Flag K m} (h : IsRegularAt A F)
    {w : Equiv.Perm (Fin m)} (hfix : A • F' = F') (hw : HasRelativePosition F F' w) :
    IsRegularAt A F' := by
  obtain ⟨g, a, d, rfl, rfl, hd, e⟩ := h.exists_diagonal
  have he : (g * permGL w)⁻¹ * a * (g * permGL w) = (permGL w)⁻¹ * (g⁻¹ * a * g) * permGL w := by
    group
  have hdiag := permGL_conj_diagonal w e
  rw [← he] at hdiag
  have hfix' : ProjGenLinGroup.mk a • ((g * permGL w : GL (Fin m) K) : Flag K m) =
      (g * permGL w : GL (Fin m) K) := smul_mk_eq_iff.2 (by
    show Matrix.BlockTriangular _ id
    rw [hdiag]
    exact blockTriangular_diagonal _)
  obtain rfl : F' = ((g * permGL w : GL (Fin m) K) : Flag K m) :=
    (existsUnique_fixed_relativePosition h w).unique ⟨hfix, hw⟩
      ⟨hfix', g, g * permGL w, rfl, rfl, mul_permGL g w⟩
  refine ⟨g * permGL w, a, rfl, rfl, smul_mk_eq_iff.1 hfix', fun i j hij => w.injective (hd ?_)⟩
  simp only [congrFun₂ hdiag, diagonal_apply_eq] at hij
  exact hij

/-- **Positions multiply**: seen from a fixed flag in position `w`, a fixed flag is in position
`w'` exactly when it is in position `w * w'` seen from the first flag. -/
theorem IsRegularAt.relativePosition_mul_iff {A : PGL(m, K)} {F F' F'' : Flag K m}
    (h : IsRegularAt A F) {w w' : Equiv.Perm (Fin m)} (hfix' : A • F' = F')
    (hw : HasRelativePosition F F' w) (hfix'' : A • F'' = F'') :
    HasRelativePosition F' F'' w' ↔ HasRelativePosition F F'' (w * w') := by
  obtain ⟨g, a, d, rfl, rfl, hd, e⟩ := h.exists_diagonal
  have hfix : ∀ u : Equiv.Perm (Fin m), ProjGenLinGroup.mk a •
      ((g * permGL u : GL (Fin m) K) : Flag K m) = (g * permGL u : GL (Fin m) K) := fun u =>
    smul_mk_eq_iff.2 (by
      rw [show (g * permGL u)⁻¹ * a * (g * permGL u) = (permGL u)⁻¹ * (g⁻¹ * a * g) * permGL u by
        group]
      show Matrix.BlockTriangular _ id
      rw [permGL_conj_diagonal u e]
      exact blockTriangular_diagonal _)
  have hpos : ∀ u : Equiv.Perm (Fin m), HasRelativePosition (g : Flag K m)
      ((g * permGL u : GL (Fin m) K) : Flag K m) u :=
    fun u => ⟨g, g * permGL u, rfl, rfl, mul_permGL g u⟩
  obtain rfl : F' = ((g * permGL w : GL (Fin m) K) : Flag K m) :=
    (existsUnique_fixed_relativePosition h w).unique ⟨hfix', hw⟩ ⟨hfix w, hpos w⟩
  have hstep : HasRelativePosition ((g * permGL w : GL (Fin m) K) : Flag K m)
      ((g * permGL (w * w') : GL (Fin m) K) : Flag K m) w' :=
    ⟨g * permGL w, g * permGL (w * w'), rfl, rfl, by
      rw [mul_permGL, mul_permGL, submatrix_submatrix]
      rfl⟩
  constructor <;> intro hc
  · obtain rfl := (existsUnique_fixed_relativePosition (h.of_relativePosition hfix' hw) w').unique
      ⟨hfix'', hc⟩ ⟨hfix _, hstep⟩
    exact hpos _
  · obtain rfl := (existsUnique_fixed_relativePosition h (w * w')).unique
      ⟨hfix'', hc⟩ ⟨hfix _, hpos _⟩
    exact hstep

end GarsideBaxter.DonaldsonThomas
