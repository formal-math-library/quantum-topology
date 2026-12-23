import Canon.Lemmas.RelativeCohomology.Spheres
import Canon.Lemmas.StableHomotopy.FundamentalLoops
import Canon.Lemmas.Topology.SphereMaps

/-!
# The cohomology of the spaces of a sphere spectrum

If a spectrum has fundamental loops, its `n`-th space, `n ≥ 1`, is the cube `[0, 1]^n` with its
boundary collapsed.  So its cohomology relative to the base point is that of a sphere.

## Main results

* `FurtherProofs.ReflectionComparison.nonempty_linearEquiv_relativeCohomology`,
  `FurtherProofs.ReflectionComparison.subsingleton_relativeCohomology`.
-/

open AlgebraicTopology
open scoped unitInterval Topology

namespace FurtherProofs.ReflectionComparison

variable {A : SequentialSpectrum.{0}} (F : A.FundamentalLoops) {n : ℕ}

include F in
/-- The `n`-th space of a spectrum with fundamental loops, `n ≥ 1`, is the collapsed cube. -/
theorem exists_homeomorph_wedge (hn : 0 < n) :
    ∃ e : BoxMap.Wedge PUnit.{1} n ≃ₜ A.space n, e BoxMap.Wedge.base = A.base n := by
  have : T2Space (A.space n) := F.t2Space n hn
  obtain ⟨g, hg, hgc⟩ := BoxMap.Wedge.exists_comp_cubeMap_eq (F.loop n)
  have hmk : ∀ x u, g (BoxMap.Wedge.mk x u) = F.loop n u := fun x u => DFunLike.congr_fun hgc u
  have hb : (fun _ => 0 : Fin n → I) ∈ Cube.boundary (Fin n) := ⟨⟨0, hn⟩, Or.inl rfl⟩
  have hbase : ∀ x u, g (BoxMap.Wedge.mk x u) = A.base n →
      (BoxMap.Wedge.mk x u : BoxMap.Wedge PUnit.{1} n) = BoxMap.Wedge.base := fun x u h => by
    rcases F.eq_of_loop_eq n _ _ ((hmk x u).symm.trans (h.trans ((F.loop n).2 _ hb).symm)) with
      ⟨h1, -⟩ | rfl
    · exact BoxMap.Wedge.mk_eq_base _ h1
    · exact BoxMap.Wedge.mk_eq_base _ hb
  have hinj : Function.Injective g := by
    intro z z' h
    induction z using BoxMap.Wedge.ind with
    | hbase =>
      induction z' using BoxMap.Wedge.ind with
      | hbase => rfl
      | hmk x u => exact (hbase x u (h.symm.trans hg)).symm
    | hmk x u =>
      induction z' using BoxMap.Wedge.ind with
      | hbase => exact hbase x u (h.trans hg)
      | hmk x' u' =>
        rw [hmk, hmk] at h
        rcases F.eq_of_loop_eq n _ _ h with ⟨h1, h2⟩ | rfl
        · exact (BoxMap.Wedge.mk_eq_base x h1).trans (BoxMap.Wedge.mk_eq_base x' h2).symm
        · rfl
  have hsurj : Function.Surjective g := fun y => by
    obtain ⟨u, hu⟩ := F.surjective n hn y
    exact ⟨BoxMap.Wedge.mk PUnit.unit u, (hmk _ u).trans hu⟩
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g ⟨hinj, hsurj⟩)
    g.continuous, hg⟩

variable (R : Type*) [CommRing R] (M : Type*) [AddCommGroup M] [Module R M]

include F in
/-- The cohomology of the `n`-th space, `n ≥ 1`, of a spectrum with fundamental loops is the
coefficient module in degree `n`. -/
theorem nonempty_linearEquiv_relativeCohomology (hn : 0 < n) :
    Nonempty (relativeCohomology R (A.space n) M {A.base n} n ≃ₗ[R] M) := by
  obtain ⟨e, he⟩ := exists_homeomorph_wedge F hn
  obtain ⟨l⟩ := relativeCohomology.nonempty_linearEquiv_of_basedHomotopyEquiv (R := R) (A := M)
    (ContinuousMap.nonempty_basedHomotopyEquiv_of_homeomorph e he) n
  obtain ⟨l'⟩ := BoxMap.Wedge.nonempty_relativeCohomology_linearEquiv_of_unique R M PUnit.{1} n
  exact ⟨l.trans l'⟩

include F in
/-- The cohomology of the `n`-th space, `n ≥ 1`, of a spectrum with fundamental loops vanishes
outside the degree `n`. -/
theorem subsingleton_relativeCohomology (hn : 0 < n) {m : ℕ} (hm : m ≠ n) :
    Subsingleton (relativeCohomology R (A.space n) M {A.base n} m) := by
  obtain ⟨e, he⟩ := exists_homeomorph_wedge F hn
  obtain ⟨l⟩ := relativeCohomology.nonempty_linearEquiv_of_basedHomotopyEquiv (R := R) (A := M)
    (ContinuousMap.nonempty_basedHomotopyEquiv_of_homeomorph e he) m
  have := BoxMap.Wedge.subsingleton_relativeCohomology_of_unique R M PUnit.{1} hm
  exact l.toEquiv.subsingleton

end FurtherProofs.ReflectionComparison
