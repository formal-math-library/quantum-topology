import Canon.Lemmas.FoamCategories.KRSS.ZeroRow
import Canon.Lemmas.Soergel.KoszulRetract
import Canon.Lemmas.Soergel.Symmetrizer.HMComplex
import Canon.Lemmas.Soergel.Yified.Structure

/-!
# Classes of reduced block homology in the lowest internal degree

Triply graded homology in Hochschild degree zero is the homology of the common invariants. If the
complex is free on the right, a class of it in an internal degree below which, in steps of two,
there is nothing, is no multiple of the first variable, so it gives a class of reduced block
homology.

## Main results

* `FoamCat.nontrivial_reducedBlockHomology_zero`.
-/

noncomputable section

namespace FoamCat

open Soergel Soergel.BimoduleComplex Soergel.TwistedAction KnotsQuivers

variable {k : Type} [CommRing k] {n : ℕ} {M : BimoduleComplex k n}

/-- A common invariant is acted on alike from both sides. -/
theorem xl_eq_xr_of_mem_commonInvariants {m : M.carrier} (hm : m ∈ commonInvariants M)
    (i : Fin n) : M.xl i m = M.xr i m := by
  have h : M.xl i m - M.xr i m = 0 := LinearMap.mem_ker.mp ((Submodule.mem_iInf _).mp hm i)
  exact sub_eq_zero.mp h

/-- The projection onto a bidegree preserves the common invariants. -/
theorem proj_mem_commonInvariants {m : M.carrier} (hm : m ∈ commonInvariants M) (p : ℤ × ℤ) :
    Internal.proj (fun p : ℤ × ℤ => M.piece p.1 p.2) M.isInternal p m ∈ commonInvariants M := by
  refine (Submodule.mem_iInf _).mpr fun i => LinearMap.mem_ker.mpr ?_
  rw [← Internal.proj_apply_of_mapsTo (fun p : ℤ × ℤ => M.piece p.1 p.2) M.isInternal
    (f := M.theta i) (Equiv.prodCongr (Equiv.addRight (2 : ℤ)) (Equiv.refl _))
    (fun q v hv => M.theta_mem i hv) p m,
    LinearMap.mem_ker.mp ((Submodule.mem_iInf _).mp hm i), map_zero]

/-- The projection onto a bidegree and the differential. -/
theorem proj_d (a b : ℤ) (x : M.carrier) :
    Internal.proj (fun p : ℤ × ℤ => M.piece p.1 p.2) M.isInternal (a, b) (M.d x) =
      M.d (Internal.proj (fun p : ℤ × ℤ => M.piece p.1 p.2) M.isInternal (a, b - 1) x) := by
  have h := Internal.proj_apply_of_mapsTo (fun p : ℤ × ℤ => M.piece p.1 p.2) M.isInternal
    (f := M.d) (Equiv.prodCongr (Equiv.refl _) (Equiv.addRight (1 : ℤ)))
    (fun q v hv => M.d_mem _ _ v hv) (a, b - 1) x
  simpa using h

/-- The projection onto a bidegree and the left action of a variable. -/
theorem proj_xl (a b : ℤ) (i : Fin n) (x : M.carrier) :
    Internal.proj (fun p : ℤ × ℤ => M.piece p.1 p.2) M.isInternal (a, b) (M.xl i x) =
      M.xl i (Internal.proj (fun p : ℤ × ℤ => M.piece p.1 p.2) M.isInternal (a - 2, b) x) := by
  have h := Internal.proj_apply_of_mapsTo (fun p : ℤ × ℤ => M.piece p.1 p.2) M.isInternal
    (f := M.xl i) (Equiv.prodCongr (Equiv.addRight (2 : ℤ)) (Equiv.refl _))
    (fun q v hv => M.xl_mem _ _ _ v hv) (a - 2, b) x
  simpa using h

/-- The right action of a variable on a complex that is free on the right is injective. -/
theorem injective_xr_of_rightFree (h : M.RightFree) (i : Fin n) :
    Function.Injective (M.xr i) := by
  obtain ⟨W, _, _, e, he⟩ := h
  intro x y hxy
  have h' := congrArg e hxy
  rw [he, he] at h'
  exact e.injective (Finsupp.mapDomain_injective (fun _ _ h => add_right_cancel h) h')

/-- The Koszul cocycles of Hochschild degree zero are the common invariants. -/
theorem single_mem_hochschildCocycle {a b : ℤ} {m : M.carrier} (hm : m ∈ M.piece a b)
    (hm' : m ∈ commonInvariants M) :
    (Pi.single ∅ m : Finset (Fin n) → M.carrier) ∈ M.hochschildCocycle a 0 b := by
  refine Submodule.mem_inf.mpr ⟨fun I => ?_, LinearMap.mem_ker.mpr (funext fun I => ?_)⟩
  · rcases eq_or_ne I ∅ with rfl | h
    · rw [Pi.single_eq_same]
      exact ⟨by simpa using hm, fun h0 => absurd rfl h0⟩
    · rw [Pi.single_eq_of_ne h]
      exact ⟨zero_mem _, fun _ => rfl⟩
  · rw [M.koszulD_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    rcases eq_or_ne (I.erase i) ∅ with h | h
    · rw [h, Pi.single_eq_same, LinearMap.mem_ker.mp ((Submodule.mem_iInf _).mp hm' i), smul_zero]
    · rw [Pi.single_eq_of_ne h, map_zero, smul_zero]

/-- A cochain of Hochschild degree zero is its value on the empty set. -/
theorem eq_single_of_mem_hochschildCochain {a b : ℤ} {φ : Finset (Fin n) → M.carrier}
    (h : φ ∈ M.hochschildCochain a 0 b) : φ = Pi.single ∅ (φ ∅) := by
  funext I
  rcases eq_or_ne I ∅ with rfl | hI
  · rw [Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne hI]
    exact (h I).2 (by simpa using hI)

/-- Nothing is a coboundary of Hochschild degree zero. -/
theorem hochschildCoboundary_zero (a b : ℤ) : M.hochschildCoboundary a 0 b = ⊥ := by
  refine eq_bot_iff.mpr ?_
  rintro _ ⟨ψ, hψ, rfl⟩
  have h : ψ = 0 := funext fun I => (hψ I).2 (by omega)
  rw [h, map_zero]
  exact zero_mem _

/-- A nontrivial triply graded homology in Hochschild degree zero has a cycle of common
invariants that bounds no common invariant. -/
theorem exists_cycle_of_nontrivial {a b : ℤ} (h : Nontrivial (HHH M a 0 b)) :
    ∃ m, m ∈ M.piece a b ∧ m ∈ commonInvariants M ∧ M.d m = 0 ∧
      ∀ w, w ∈ M.piece a (b - 1) → w ∈ commonInvariants M → M.d w ≠ m := by
  obtain ⟨x, hx⟩ := exists_ne (0 : HHH M a 0 b)
  obtain ⟨⟨φ, hφ, hφ'⟩, rfl⟩ := HHH.ofCocycle_surjective M a 0 b x
  have hs := eq_single_of_mem_hochschildCochain hφ.1
  refine ⟨φ ∅, by simpa using (hφ.1 ∅).1, ?_, ?_, fun w hw hw' hd => hx ?_⟩
  · refine (Submodule.mem_iInf _).mpr fun i => LinearMap.mem_ker.mpr ?_
    have h0 := congrFun (LinearMap.mem_ker.mp hφ.2) {i}
    rw [M.koszulD_apply, Finset.sum_singleton, Finset.erase_singleton, Pi.zero_apply] at h0
    simpa [koszulSign, Finset.filter_singleton] using h0
  · rw [SetLike.mem_coe, Submodule.mem_comap, hochschildCoboundary_zero, Submodule.mem_bot] at hφ'
    simpa using congrFun hφ' ∅
  · refine (HHH.ofCocycle_eq_zero_iff M _).mpr (Submodule.mem_sup_right
      ⟨Pi.single ∅ w, single_mem_hochschildCocycle hw hw', ?_⟩)
    change LinearMap.compLeft M.d (Finset (Fin n)) (Pi.single ∅ w) = φ
    rw [hs, ← hd]
    funext I
    rcases eq_or_ne I ∅ with rfl | hI
    · simp
    · simp [hI]

/-- If the triply graded homology in Hochschild degree zero vanishes, every cycle of common
invariants bounds a common invariant. -/
theorem exists_eq_d_of_subsingleton {a b : ℤ} (h : Subsingleton (HHH M a 0 b)) {u : M.carrier}
    (hu : u ∈ M.piece a b) (hu' : u ∈ commonInvariants M) (hdu : M.d u = 0) :
    ∃ v, v ∈ commonInvariants M ∧ M.d v = u := by
  have hmem : (Pi.single ∅ u : Finset (Fin n) → M.carrier) ∈ M.tripleCocycle a 0 b := by
    refine ⟨single_mem_hochschildCocycle hu hu', ?_⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, hochschildCoboundary_zero, Submodule.mem_bot]
    funext I
    rcases eq_or_ne I ∅ with rfl | hI
    · simpa using hdu
    · simp [hI]
  have h0 := (HHH.ofCocycle_eq_zero_iff M ⟨_, hmem⟩).mp (Subsingleton.elim _ _)
  rw [tripleCoboundary, hochschildCoboundary_zero, bot_sup_eq] at h0
  obtain ⟨ψ, hψ, he⟩ := h0
  refine ⟨ψ ∅, (Submodule.mem_iInf _).mpr fun i => LinearMap.mem_ker.mpr ?_, ?_⟩
  · have h1 := congrFun (LinearMap.mem_ker.mp hψ.2) {i}
    rw [M.koszulD_apply, Finset.sum_singleton, Finset.erase_singleton, Pi.zero_apply] at h1
    simpa [koszulSign, Finset.filter_singleton] using h1
  · simpa using congrFun he ∅

/-- The values of the multiples of the first variable are such multiples of common
invariants. -/
theorem exists_emptyValue_eq_xl (hn : 0 < n) {r : ℕ}
    {y : M.HochschildTotal (outsideBlock n r)} (hy : y ∈ blockMultiples M r) :
    ∃ u, u ∈ commonInvariants M ∧ emptyValue M (outsideBlock n r) y = M.xl ⟨0, hn⟩ u := by
  suffices h : blockMultiples M r ≤
      ((commonInvariants M).map (M.xl ⟨0, hn⟩)).comap (emptyValue M (outsideBlock n r)) by
    obtain ⟨u, hu, he⟩ := h hy
    exact ⟨u, hu, he.symm⟩
  refine iSup₂_le fun i hi => ?_
  obtain rfl : i = ⟨0, hn⟩ := Fin.ext hi
  rintro _ ⟨v, hv, rfl⟩
  refine Submodule.mem_comap.mpr ⟨_, emptyValue_mem_commonInvariants hv, ?_⟩
  exact (emptyValue_hochschildEnd M _ ⟨M.xl ⟨0, hn⟩, xl_mem_biCentralizer M _⟩ v).symm

/-- A common invariant that is a boundary modulo the multiples of the first variable is the sum
of the differential and of such a multiple of common invariants of matching bidegrees. -/
theorem exists_eq_d_add_xl (hn : 0 < n) {r : ℕ} {a b : ℤ} {m : M.carrier} (hm : m ∈ M.piece a b)
    (hm' : m ∈ commonInvariants M)
    (h : emptyClass M (outsideBlock n r) ⟨m, hm'⟩ ∈ blockBoundaries M r) :
    ∃ w u, (w ∈ M.piece a (b - 1) ∧ w ∈ commonInvariants M) ∧
      (u ∈ M.piece (a - 2) b ∧ u ∈ commonInvariants M) ∧ M.d w + M.xl ⟨0, hn⟩ u = m := by
  obtain ⟨_, ⟨w, hw, rfl⟩, y, hy, hsum⟩ := Submodule.mem_sup.mp h
  obtain ⟨u, hu, hy'⟩ := exists_emptyValue_eq_xl hn hy
  have he := congrArg (emptyValue M (outsideBlock n r)) hsum
  rw [map_add, emptyValue_emptyClass, hy'] at he
  have hew : emptyValue M (outsideBlock n r) (M.hochschildDifferential (outsideBlock n r) w) =
      M.d (emptyValue M (outsideBlock n r) w) :=
    emptyValue_hochschildEnd M _ ⟨M.d, d_mem_biCentralizer M⟩ w
  rw [hew] at he
  have he' := congrArg (Internal.proj (fun p : ℤ × ℤ => M.piece p.1 p.2) M.isInternal (a, b)) he
  rw [map_add, proj_d, proj_xl,
    Internal.proj_of_mem (fun p : ℤ × ℤ => M.piece p.1 p.2) M.isInternal (i := (a, b)) hm] at he'
  exact ⟨_, _,
    ⟨Internal.proj_mem (fun p : ℤ × ℤ => M.piece p.1 p.2) M.isInternal (a, b - 1) _,
      proj_mem_commonInvariants (emptyValue_mem_commonInvariants hw) _⟩,
    ⟨Internal.proj_mem (fun p : ℤ × ℤ => M.piece p.1 p.2) M.isInternal (a - 2, b) _,
      proj_mem_commonInvariants hu _⟩, he'⟩

/-- The class of a cycle of common invariants is a cycle of the block. -/
theorem emptyClass_mem_blockCycles {r : ℕ} {a b : ℤ} {m : M.carrier} (hm : m ∈ M.piece a b)
    (hm' : m ∈ commonInvariants M) (hdm : M.d m = 0) :
    emptyClass M (outsideBlock n r) ⟨m, hm'⟩ ∈ blockCycles M r a 0 b := by
  refine ⟨⟨emptyClass_mem_hochschildPiece _ hm, emptyClass_mem_blockInvariants _⟩,
    Submodule.mem_comap.mpr ?_⟩
  rw [show M.hochschildDifferential (outsideBlock n r) (emptyClass M (outsideBlock n r) ⟨m, hm'⟩) =
    M.hochschildEnd (outsideBlock n r) ⟨M.d, d_mem_biCentralizer M⟩
      (emptyClass M (outsideBlock n r) ⟨m, hm'⟩) from rfl, hochschildEnd_emptyClass,
    Subtype.ext (a1 := (⟨M.d m, _⟩ : ↥(commonInvariants M))) (a2 := 0) hdm, map_zero]
  exact zero_mem _

/-- In Hochschild degree zero a class of triply graded homology of a complex free on the right
gives a class of reduced block homology if there is no homology two internal degrees lower. -/
theorem nontrivial_reducedBlockHomology_zero_of_rightFree (hM : M.RightFree) (hn : 0 < n) (r : ℕ)
    {a b : ℤ} (h : Nontrivial (HHH M a 0 b)) (h' : Subsingleton (HHH M (a - 2) 0 b)) :
    Nontrivial (ReducedBlockHomology M r a 0 b) := by
  obtain ⟨m, hm, hm', hdm, hne⟩ := exists_cycle_of_nontrivial h
  refine nontrivial_of_ne (Submodule.Quotient.mk ⟨_, emptyClass_mem_blockCycles hm hm' hdm⟩) 0
    fun h0 => ?_
  have h0' := (Submodule.Quotient.mk_eq_zero
    ((blockBoundaries M r).submoduleOf (blockCycles M r a 0 b))).mp h0
  obtain ⟨w, u, ⟨hw, hw'⟩, ⟨hu, hu'⟩, he⟩ := exists_eq_d_add_xl hn hm hm' h0'
  have hdu : M.d u = 0 := by
    have h1 := congrArg M.d he
    have h2 : M.d (M.d w) = 0 := LinearMap.congr_fun M.d_comp_d _
    rw [map_add, h2, zero_add, hdm, M.d_xl_apply, xl_eq_xr_of_mem_commonInvariants
      (mem_commonInvariants_of_biCentralizer M ⟨M.d, d_mem_biCentralizer M⟩ hu')] at h1
    exact injective_xr_of_rightFree hM _ (h1.trans (map_zero _).symm)
  obtain ⟨v, hv, hdv⟩ := exists_eq_d_of_subsingleton h' hu hu' hdu
  refine hne (w + Internal.proj (fun p : ℤ × ℤ => M.piece p.1 p.2) M.isInternal (a, b - 1)
      (M.xl ⟨0, hn⟩ v))
    (add_mem hw (Internal.proj_mem (fun p : ℤ × ℤ => M.piece p.1 p.2) M.isInternal (a, b - 1) _))
    (add_mem hw' (proj_mem_commonInvariants
      (mem_commonInvariants_of_biCentralizer M ⟨M.xl _, xl_mem_biCentralizer M _⟩ hv) _)) ?_
  rw [map_add, ← proj_d, M.d_xl_apply, hdv, proj_xl,
    Internal.proj_of_mem (fun p : ℤ × ℤ => M.piece p.1 p.2) M.isInternal (i := (a - 2, b)) hu]
  exact he

/-- The same for a complex that is free on the right up to homotopy. -/
theorem nontrivial_reducedBlockHomology_zero (hM : M.RightFreeUpToHtpy) (hn : 0 < n) (r : ℕ)
    {a b : ℤ} (h : Nontrivial (HHH M a 0 b)) (h' : Subsingleton (HHH M (a - 2) 0 b)) :
    Nontrivial (ReducedBlockHomology M r a 0 b) := by
  obtain ⟨X, hX, ⟨e⟩⟩ := hM
  obtain ⟨e₁⟩ := HtpyEquiv.sim ⟨e⟩ a 0 b
  obtain ⟨e₂⟩ := HtpyEquiv.sim ⟨e⟩ (a - 2) 0 b
  have := nontrivial_reducedBlockHomology_zero_of_rightFree hX hn r
    e₁.symm.toEquiv.nontrivial e₂.symm.toEquiv.subsingleton
  exact (reducedBlockHomologyEquiv r e a 0 b).toEquiv.nontrivial

end FoamCat
