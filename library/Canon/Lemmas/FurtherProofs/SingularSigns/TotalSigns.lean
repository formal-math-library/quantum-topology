/-
The numbers of solutions over a cobordism of links for all singular bundle data.
-/
import Canon.Lemmas.FurtherProofs.SingularSigns.CobordismMap

/-!
# Signs for all singular bundle data

Along the closed components of a surface singular bundle data over a cobordism may change.  If two
of the data have a common isolated solution, then they have the same isolated solutions, with the
same signs.  If in all there are finitely many solutions, then their numbers are the sums of those
for finitely many data.

## Main results

* `SingularInstanton.exists_hasTotalSigns`: **all solutions**.
-/

open scoped Quaternion

noncomputable section

namespace SingularInstanton

variable {n₁ n₀ : ℕ} {Γ₁ : ArcLink (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₁}
  {Γ₀ : ArcLink (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₀} {M₁ M₀ : Form}
  {a₁ : AuxData Γ₁ M₁} {a₀ : AuxData Γ₀ M₀} {J₁ : TangentField Γ₁.link}
  {J₀ : TangentField Γ₀.link} {S T : Set (ℝ × ℍ[ℝ])} {C₁ C₀ : Type}
  {c : CobordismData S a₁ a₀} {j : AlmostComplexStructure S J₁ J₀}
  {cls₁ : Form → C₁} {cls₀ : Form → C₀} {σ₁ σ₀ : Form → Border PairPath PairPath → ℤ}
  {ε' : CobordismData S a₁ a₀ → Set PairPath → ℤ} {n' : CobordismData S a₁ a₀ → C₁ → C₀ → ℤ}

/-- The signs of the orbits of isolated solutions may be replaced by equal ones. -/
theorem HasSolutionSigns.congr {ε ε' : Set PairPath → ℤ} {n : C₁ → C₀ → ℤ}
    (h : HasSolutionSigns c j cls₁ cls₀ σ₁ σ₀ ε n)
    (he : ∀ ⦃β₁ β₀ O⦄, IsSolutionOrbit c β₁ β₀ O → ε' O = ε O) :
    HasSolutionSigns c j cls₁ cls₀ σ₁ σ₀ ε' n where
  finite := h.finite
  isUnit hO := he hO ▸ h.isUnit hO
  hasTransportSign_iff h₁ h₀ hA hA' hb₁ hb₀ := by
    rw [h.hasTransportSign_iff h₁ h₀ hA hA' hb₁ hb₀, he ⟨_, h₁, h₀, hA, hA', rfl⟩]
  eq_sum s t := (h.eq_sum s t).trans
    (finsum_mem_congr rfl fun O ⟨_, _, hO, _⟩ => (he hO).symm)

/-- **All solutions** over a cobordism, for singular bundle data that may change along the closed
components of the surface. -/
theorem exists_hasTotalSigns {P : AddSubmonoid (C₁ → C₀ → ℤ)}
    (h : ∀ c' ∈ c.bundles T, HasSolutionSigns c' j cls₁ cls₀ σ₁ σ₀ (ε' c') (n' c') ∧ n' c' ∈ P)
    (hc : ∀ c₁ ∈ c.bundles T, ∀ c₂ ∈ c.bundles T, ∀ ⦃β₁ β₀ β₁' β₀' O⦄,
      IsSolutionOrbit c₁ β₁ β₀ O → IsSolutionOrbit c₂ β₁' β₀' O → ∀ ⦃β₁ β₀ O⦄,
        IsSolutionOrbit c₁ β₁ β₀ O → ε' c₁ O = ε' c₂ O ∧
          ∃ β₁' β₀', IsSolutionOrbit c₂ β₁' β₀' O ∧ cls₁ β₁' = cls₁ β₁ ∧ cls₀ β₀' = cls₀ β₀)
    (hf : {O | ∃ c' ∈ c.bundles T, ∃ β₁ β₀, IsSolutionOrbit c' β₁ β₀ O}.Finite) :
    ∃ ε, ∃ n ∈ P, HasTotalSigns c T j cls₁ cls₀ σ₁ σ₀ ε n := by
  classical
  have : Nonempty (CobordismData S a₁ a₀) := ⟨c⟩
  choose! κ hκ using fun (O : Set PairPath)
    (hO : ∃ c' ∈ c.bundles T, ∃ β₁ β₀, IsSolutionOrbit c' β₁ β₀ O) => hO
  let X (c' : CobordismData S a₁ a₀) (s : C₁) (t : C₀) : Set (Set PairPath) :=
    {O | ∃ β₁ β₀, IsSolutionOrbit c' β₁ β₀ O ∧ cls₁ β₁ = s ∧ cls₀ β₀ = t}
  have hX {c₁ c₂ : CobordismData S a₁ a₀} (h₁ : c₁ ∈ c.bundles T) (h₂ : c₂ ∈ c.bundles T)
      {β₁ β₀ β₁' β₀' : Form} {O : Set PairPath} (hO : IsSolutionOrbit c₁ β₁ β₀ O)
      (hO' : IsSolutionOrbit c₂ β₁' β₀' O) : X c₁ = X c₂ := by
    funext s t
    refine Set.Subset.antisymm ?_ ?_
    · rintro Q ⟨γ₁, γ₀, hQ, rfl, rfl⟩
      exact (hc c₁ h₁ c₂ h₂ hO hO' hQ).2
    · rintro Q ⟨γ₁, γ₀, hQ, rfl, rfl⟩
      exact (hc c₂ h₂ c₁ h₁ hO' hO hQ).2
  let ρ := Function.invFunOn X (c.bundles T)
  have hρ {c' : CobordismData S a₁ a₀} (h' : c' ∈ c.bundles T) :
      ρ (X c') ∈ c.bundles T ∧ X (ρ (X c')) = X c' :=
    ⟨Function.invFunOn_mem ⟨c', h', rfl⟩, Function.invFunOn_eq ⟨c', h', rfl⟩⟩
  let ε (O : Set PairPath) : ℤ := ε' (κ O) O
  have hε {c' : CobordismData S a₁ a₀} (h' : c' ∈ c.bundles T) :
      HasSolutionSigns c' j cls₁ cls₀ σ₁ σ₀ ε (n' c') := by
    refine (h c' h').1.congr fun β₁ β₀ O hO => ?_
    obtain ⟨h1, β₁', β₀', h2⟩ := hκ O ⟨c', h', β₁, β₀, hO⟩
    exact (hc _ h1 c' h' h2 hO h2).1
  let R : Finset (CobordismData S a₁ a₀) := hf.toFinset.image fun O => ρ (X (κ O))
  have hR {c' : CobordismData S a₁ a₀} (h' : c' ∈ R) : c' ∈ c.bundles T ∧ ρ (X c') = c' := by
    obtain ⟨O, hO, rfl⟩ := Finset.mem_image.1 h'
    obtain ⟨h1, h2⟩ := hρ (hκ O (hf.mem_toFinset.1 hO)).1
    exact ⟨h1, congrArg ρ h2⟩
  have hU (s : C₁) (t : C₀) : {O | ∃ β₁ β₀, (∃ c' ∈ c.bundles T, IsSolutionOrbit c' β₁ β₀ O) ∧
      cls₁ β₁ = s ∧ cls₀ β₀ = t} = ⋃ c' ∈ (R : Set (CobordismData S a₁ a₀)), X c' s t := by
    ext O
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨β₁, β₀, ⟨c', h', hO⟩, rfl, rfl⟩
      have h1 : ∃ c' ∈ c.bundles T, ∃ β₁ β₀, IsSolutionOrbit c' β₁ β₀ O := ⟨c', h', β₁, β₀, hO⟩
      obtain ⟨h2, β₁', β₀', h3⟩ := hκ O h1
      refine ⟨_, Finset.mem_image_of_mem _ (hf.mem_toFinset.2 h1), ?_⟩
      rw [(hρ h2).2, hX h2 h' h3 hO]
      exact ⟨β₁, β₀, hO, rfl, rfl⟩
    · rintro ⟨c', h', β₁, β₀, hO, h1⟩
      exact ⟨β₁, β₀, ⟨c', (hR h').1, hO⟩, h1⟩
  have hfin (s : C₁) (t : C₀) : {O | ∃ β₁ β₀, (∃ c' ∈ c.bundles T, IsSolutionOrbit c' β₁ β₀ O) ∧
      cls₁ β₁ = s ∧ cls₀ β₀ = t}.Finite :=
    hf.subset fun O ⟨β₁, β₀, ⟨c', h', hO⟩, _⟩ => ⟨c', h', β₁, β₀, hO⟩
  refine ⟨ε, ∑ c' ∈ R, n' c', P.sum_mem fun c' h' => (h c' (hR h').1).2,
    fun h' => ⟨_, hε h'⟩, hfin, fun s t => ?_⟩
  rw [hU, finsum_mem_biUnion ?_ R.finite_toSet fun c' h' => (hε (hR h').1).finite s t,
    finsum_mem_coe_finset, Finset.sum_apply, Finset.sum_apply]
  · exact Finset.sum_congr rfl fun c' h' => (hε (hR h').1).eq_sum s t
  · rintro c₁ h₁ c₂ h₂ hne
    refine Set.disjoint_left.2 ?_
    rintro O ⟨β₁, β₀, hO, -⟩ ⟨β₁', β₀', hO', -⟩
    exact hne ((hR h₁).2.symm.trans ((congrArg ρ (hX (hR h₁).1 (hR h₂).1 hO hO')).trans (hR h₂).2))

end SingularInstanton
