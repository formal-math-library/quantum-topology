import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Pointed.Linked.Basic
import Mathlib.Algebra.Group.Subgroup.Basic

/-!
# Change of the group of a linking

A datum over `L` covers a datum over `Γ` when both have the same degrees and characters over a
common quotient of the two groups.  A linking is then also one of the covering datum.

## Main definitions

* `GarsideBaxter.FiniteGeneration.Pointed.Datum.IsCover`: the covering.
* `GarsideBaxter.FiniteGeneration.Pointed.Linking.cover`: the linking of the covering datum.

## Main statements

* `GarsideBaxter.FiniteGeneration.Pointed.Datum.exists_isCover`: covering data exist.
* `GarsideBaxter.FiniteGeneration.Pointed.Datum.IsCover.χ_eq_one`: their characters on the kernel.
* `GarsideBaxter.FiniteGeneration.Pointed.Linking.IsRealisation.cover`: realisations on which the
  group acts through the common quotient.
-/

noncomputable section

namespace GarsideBaxter.FiniteGeneration.Pointed

variable {k ι Γ L G : Type*} [Field k] [CommGroup Γ] [CommGroup L] [Group G]

/-- The two data have the same degrees and characters over the common quotient `G`. -/
structure Datum.IsCover (q : Γ →* G) (p : L →* G) (D : Datum k Γ ι) (D' : Datum k L ι) : Prop where
  /-- The degrees agree in the quotient. -/
  map_g : ∀ i, p (D'.g i) = q (D.g i)
  /-- The characters agree on elements with the same image. -/
  χ_eq : ∀ i μ a, p μ = q a → D'.χ i μ = D.χ i a

variable {q : Γ →* G} {p : L →* G} {D : Datum k Γ ι} {D' : Datum k L ι}

/-- **Covering data exist** when the characters are trivial on the kernel of the quotient. -/
theorem Datum.exists_isCover (hq : Function.Surjective q) (hp : Function.Surjective p)
    (hχ : ∀ i, q.ker ≤ (D.χ i).ker) : ∃ D' : Datum k L ι, D.IsCover q p D' := by
  refine ⟨⟨fun i => Function.surjInv hp (q (D.g i)),
    fun i => (MonoidHom.liftOfSurjective q hq ⟨D.χ i, hχ i⟩).comp p⟩,
    fun i => Function.surjInv_eq hp _, fun i μ a h => ?_⟩
  change MonoidHom.liftOfSurjective q hq ⟨D.χ i, hχ i⟩ (p μ) = D.χ i a
  rw [h]
  exact MonoidHom.liftOfRightInverse_comp_apply q _ (Function.rightInverse_surjInv hq)
    ⟨D.χ i, hχ i⟩ a

/-- A covering datum has the same braiding. -/
theorem Datum.IsCover.braiding_eq (h : D.IsCover q p D') : D'.braiding = D.braiding :=
  funext fun i => funext fun j => congrArg Units.val (h.χ_eq j _ _ (h.map_g i))

/-- The characters of a covering datum are trivial on the kernel of the covering. -/
theorem Datum.IsCover.χ_eq_one (h : D.IsCover q p D') {μ : L} (hμ : μ ∈ p.ker) (i : ι) :
    D'.χ i μ = 1 := by
  rw [h.χ_eq i μ 1 (by rw [MonoidHom.mem_ker.1 hμ, map_one]), map_one]

namespace Linking

variable [DecidableEq ι]

/-- The linking of a covering datum. -/
def cover (S : Linking D) (h : D.IsCover q p D') (hq : Function.Surjective q) : Linking D' where
  comp := S.comp
  lam := S.lam
  rel := S.rel
  edge a b hab := by rw [h.braiding_eq]; exact S.edge a b hab
  linked a b hab := MonoidHom.ext fun μ => by
    obtain ⟨c, hc⟩ := hq (p μ)
    rw [MonoidHom.mul_apply, h.χ_eq a μ c hc.symm, h.χ_eq b μ c hc.symm, ← MonoidHom.mul_apply,
      S.linked a b hab]
    rfl
  rel_comp := S.rel_comp
  rel_scale := S.rel_scale
  rel_zero := S.rel_zero
  rel_leftD u hu i := by rw [h.braiding_eq]; exact S.rel_leftD u hu i
  rel_rightD u hu i := by rw [h.braiding_eq]; exact S.rel_rightD u hu i

variable {S : Linking D} {n : ℕ} {A : Type*} [Ring A] [Algebra k A] {K : Γ →* A} {x : ι → A}

/-- A realisation gives one of the covering linking when the group acts through the quotient. -/
theorem IsRealisation.cover (hx : S.IsRealisation n K x) (h : D.IsCover q p D')
    (hq : Function.Surjective q) (K' : L →* A) (hK : ∀ μ a, p μ = q a → K' μ = K a) :
    (S.cover h hq).IsRealisation n K' x where
  K_mul μ i := by
    obtain ⟨a, ha⟩ := hq (p μ)
    rw [hK μ a ha.symm, h.χ_eq i μ a ha.symm]
    exact hx.K_mul a i
  rel := hx.rel
  link i j hij hj := by
    rw [h.braiding_eq, hK _ (D.g i * D.g j) (by rw [map_mul, map_mul, h.map_g, h.map_g])]
    exact hx.link i j hij hj
  eq_zero := hx.eq_zero

end Linking

end GarsideBaxter.FiniteGeneration.Pointed
