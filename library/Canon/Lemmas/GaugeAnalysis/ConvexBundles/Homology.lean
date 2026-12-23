/-
The instanton complex and its homology do not depend on the atlas.
-/
import Canon.Lemmas.GaugeAnalysis.ConvexBundles.Trajectories

/-!
# The instanton complex and the charts of an atlas

Data for the instanton homology of one marked bifold on two atlases, with the same metric and
perturbation, have the same complex and so the same homology.

## Main results

* `InstantonWeb.FloerData.exists_differential_eq`: the differentials.
* `InstantonWeb.FloerData.nonempty_homology_equiv`: the homology.
-/

open scoped Manifold ContDiff

noncomputable section

namespace InstantonWeb.FloerData

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {S U w : Set M} {a b : FloerData I S U w}

/-- The isomorphism of the chain groups given by a bijection of the generators. -/
def chainCongr (e : a.CriticalClass ≃ b.CriticalClass) : a.Chain ≃ₗ[ZMod 2] b.Chain :=
  Finsupp.domLCongr e

/-- A bijection of the generators which keeps the numbers of trajectories commutes with the
differentials. -/
theorem differential_chainCongr (e : a.CriticalClass ≃ b.CriticalClass) (h : ∀ x y,
    Nat.card (a.UnparametrisedTrajectory x y) = Nat.card (b.UnparametrisedTrajectory (e x) (e y))) :
    b.differential ∘ₗ (chainCongr e).toLinearMap =
      (chainCongr e).toLinearMap ∘ₗ a.differential := by
  refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring ?_
  have h1 : ∀ (d : FloerData I S U w) (x : d.CriticalClass), d.differential (Finsupp.single x 1) =
      ∑ᶠ y, Finsupp.single y ((Nat.card (d.UnparametrisedTrajectory x y) : ℕ) : ZMod 2) :=
    fun d x => (Finsupp.linearCombination_single _ _ _).trans (one_smul _ _)
  have h2 : ∀ x c, chainCongr e (Finsupp.single x c) = Finsupp.single (e x) c :=
    Finsupp.domLCongr_single e
  show b.differential (chainCongr e (Finsupp.single x 1)) =
    chainCongr e (a.differential (Finsupp.single x 1))
  rw [h2, h1, h1, ← finsum_comp_equiv e]
  refine (finsum_congr fun y => ?_).trans ((chainCongr e).toAddEquiv.map_finsum _).symm
  exact (congrArg _ (congrArg Nat.cast (h x y).symm)).trans (h2 y _).symm

/-- An isomorphism of the chain groups that commutes with the differentials is one of the
homology groups. -/
theorem nonempty_homology_equiv_of_chain (f : a.Chain ≃ₗ[ZMod 2] b.Chain)
    (hf : b.differential ∘ₗ f.toLinearMap = f.toLinearMap ∘ₗ a.differential) :
    Nonempty (a.homology ≃ₗ[ZMod 2] b.homology) := by
  have h1 : ∀ x, b.differential (f x) = f (a.differential x) := LinearMap.congr_fun hf
  have h2 : ∀ y, a.differential (f.symm y) = f.symm (b.differential y) := fun y =>
    f.injective (by rw [← h1, f.apply_symm_apply, f.apply_symm_apply])
  have h3 : a.cycles.map f.toLinearMap = b.cycles := by
    rw [Submodule.map_equiv_eq_comap_symm]
    ext y
    exact (Eq.congr_left (h2 y)).trans f.symm.map_eq_zero_iff
  refine ⟨Submodule.Quotient.equiv _ _ (f.ofSubmodules _ _ h3) ?_⟩
  rw [Submodule.map_equiv_eq_comap_symm]
  ext y
  exact ⟨fun ⟨x, hx⟩ => ⟨f x, (h1 x).trans (by rw [hx]; exact f.apply_symm_apply _)⟩,
    fun ⟨x, hx⟩ => ⟨f.symm x, (h2 x).trans (congrArg f.symm hx)⟩⟩

variable [IsManifold I ∞ M] [T2Space M]

/-- **The differential does not depend on the atlas**: over two atlases the bijection of the
generators commutes with the differentials. -/
theorem exists_differential_eq (h : a.IsSame b) : ∃ e : a.CriticalClass ≃ b.CriticalClass,
      (∀ (c : a.CriticalPoint) (c' : b.CriticalPoint), e (Quot.mk _ c) = Quot.mk _ c' ↔
        c.1.Corresponds h.isJoined h.isJoined' c'.1) ∧
      b.differential ∘ₗ (chainCongr e).toLinearMap =
        (chainCongr e).toLinearMap ∘ₗ a.differential := by
  obtain ⟨e, he⟩ := exists_criticalClass_equiv h
  exact ⟨e, he, differential_chainCongr e fun x y =>
    (exists_unparametrisedTrajectory_equiv h (fun c c' => (he c c').2) x y).elim
      Nat.card_congr⟩

/-- **The homology does not depend on the atlas.** -/
theorem nonempty_homology_equiv (h : a.IsSame b) :
    Nonempty (a.homology ≃ₗ[ZMod 2] b.homology) :=
  (exists_differential_eq h).elim fun _ he => nonempty_homology_equiv_of_chain _ he.2

end InstantonWeb.FloerData
