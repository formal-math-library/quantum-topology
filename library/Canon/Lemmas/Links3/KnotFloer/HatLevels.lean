import Canon.Lemmas.FloerApplications.Sutured.EndomorphismHomology
import Canon.Lemmas.Homology.PiecesTotal
import Canon.FurtherNotions.KnotFloer.HatHomology
import Canon.Published2.KnotHomology

/-!
# The knot homology group of an Alexander grading

The knot homology group of one Alexander grading with integer coefficients is the direct sum, over
the Maslov gradings, of the groups of hat knot Floer homology in the two gradings.

## Main results

* `Published2.KnotHomology.nonempty_hat_linearEquiv_directSum`: the groups agree.
-/

open scoped Manifold ContDiff DirectSum

open HeegaardFloer FurtherNotions.KnotFloer

namespace Published2.KnotHomology

section Algebra

variable {V W G : Type*} [AddCommGroup V] [AddCommGroup W]

/-- An injective map that commutes with the endomorphisms keeps the cycles modulo boundaries. -/
private theorem nonempty_cyclesModBoundaries_map {δ : V →ₗ[ℤ] V} {ε : W →ₗ[ℤ] W} {i : V →ₗ[ℤ] W}
    (hi : Function.Injective i) (h : ∀ v, i (δ v) = ε (i v)) (P Q : Submodule ℤ V) :
    Nonempty (Grid.cyclesModBoundaries δ P Q ≃ₗ[ℤ]
      Grid.cyclesModBoundaries ε (P.map i) (Q.map i)) := by
  have hP : (LinearMap.ker δ ⊓ P).map i = LinearMap.ker ε ⊓ P.map i := by
    ext w
    constructor
    · rintro ⟨v, ⟨hv, hvP⟩, rfl⟩
      exact ⟨(h v).symm.trans ((congrArg i hv).trans (map_zero i)), v, hvP, rfl⟩
    · rintro ⟨hw, v, hv, rfl⟩
      exact ⟨v, ⟨hi ((h v).trans (hw.trans (map_zero i).symm)), hv⟩, rfl⟩
  let e := Submodule.equivMapOfInjective i hi (LinearMap.ker δ ⊓ P) ≪≫ₗ LinearEquiv.ofEq _ _ hP
  refine ⟨Submodule.Quotient.equiv _ _ e (le_antisymm ?_ ?_)⟩
  · rintro _ ⟨z, ⟨v, hv, hz⟩, rfl⟩
    exact ⟨i v, ⟨v, hv, rfl⟩, (h v).symm.trans (congrArg i hz)⟩
  · rintro z ⟨_, ⟨v, hv, rfl⟩, hz⟩
    obtain ⟨u, rfl⟩ := e.surjective z
    exact ⟨u, ⟨v, hv, hi ((h v).trans hz)⟩, rfl⟩

/-- The vectors on the fibres of a function on the basis span the free module. -/
private theorem isInternal_supported (N : G → ℤ) :
    DirectSum.IsInternal fun j => Finsupp.supported ℤ ℤ {x | N x = j} := by
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top (fun j => ?_) ?_
  · refine (Finsupp.disjoint_supported_supported (s := {x | N x = j}) (t := {x | N x ≠ j})
      (Set.disjoint_left.2 fun x h h' => h' h)).mono_right ?_
    exact iSup₂_le fun i hi => Finsupp.supported_mono fun x hx h => hi (hx.symm.trans h)
  · rw [← Finsupp.supported_iUnion, eq_top_iff, ← Finsupp.supported_univ]
    exact Finsupp.supported_mono fun x _ => Set.mem_iUnion.2 ⟨N x, rfl⟩

/-- The homology on the generators of one level, for coefficients `c` that lower `M` by one and keep
the level `A`, is the sum of the homologies in the degrees. -/
private theorem nonempty_level_linearEquiv_directSum [Finite G] {c : G → G → ℤ} {M A : G → ℤ}
    (hc : ∀ x y, c x y ≠ 0 → M x = M y + 1 ∧ A x = A y) (t : ℤ) :
    Nonempty (FarFloer.CyclesModBoundaries
        (Finsupp.linearCombination ℤ fun x : ↥{x | A x = t} =>
          ∑ᶠ y : ↥{x | A x = t}, Finsupp.single y (c x y)) ≃ₗ[ℤ]
      ⨁ m, IsHatHomology.piece (Finsupp.linearCombination ℤ fun x =>
        ∑ᶠ y, Finsupp.single y (c x y)) M A m t) := by
  classical
  have := Fintype.ofFinite G
  set δ := Finsupp.linearCombination ℤ fun x : ↥{x | A x = t} =>
    ∑ᶠ y : ↥{x | A x = t}, Finsupp.single y (c x y)
  set ε := Finsupp.linearCombination ℤ fun x => ∑ᶠ y, Finsupp.single y (c x y)
  have hδ : ∀ x y, δ (Finsupp.single x 1) y = c x y := fun x y => by
    rw [Finsupp.linearCombination_single, one_smul, FarFloer.finsum_single_apply]
  have hε : ∀ x y, ε (Finsupp.single x 1) y = c x y := fun x y => by
    rw [Finsupp.linearCombination_single, one_smul, FarFloer.finsum_single_apply]
  let i : (↥{x | A x = t} →₀ ℤ) →ₗ[ℤ] (G →₀ ℤ) := Finsupp.lmapDomain ℤ ℤ Subtype.val
  have hi : Function.Injective i := Finsupp.mapDomain_injective Subtype.val_injective
  have h : ∀ v, i (δ v) = ε (i v) := by
    refine LinearMap.congr_fun (f := i ∘ₗ δ) (g := ε ∘ₗ i) (Finsupp.lhom_ext' fun x =>
      LinearMap.ext_ring (Finsupp.ext fun y => ?_))
    change Finsupp.mapDomain Subtype.val (δ (Finsupp.single x 1)) y =
      ε (Finsupp.mapDomain Subtype.val (Finsupp.single x 1)) y
    rw [Finsupp.mapDomain_single, hε]
    by_cases hy : A y = t
    · exact (Finsupp.mapDomain_apply Subtype.val_injective _ (⟨y, hy⟩ : ↥{x | A x = t})).trans
        (hδ x ⟨y, hy⟩)
    · rw [Finsupp.mapDomain_of_notMem_range _ _ fun ⟨z, hz⟩ => hy (hz ▸ z.2)]
      exact (by_contra fun h => hy ((hc _ _ (Ne.symm h)).2.symm.trans x.2))
  let P : ℤ → Submodule ℤ (↥{x | A x = t} →₀ ℤ) := fun j =>
    Finsupp.supported ℤ ℤ {x | -M x = j}
  let _ : DirectSum.Decomposition P := (isInternal_supported _).chooseDecomposition
  have hd : ∀ j, ∀ v ∈ P j, δ v ∈ P (j + 1) := fun j v hv => by
    rw [← Finsupp.sum_single v, map_finsuppSum]
    refine Submodule.sum_mem _ fun x hx => ?_
    change δ (Finsupp.single x (v x)) ∈ _
    rw [← mul_one (v x), ← Finsupp.smul_single', map_smul]
    refine Submodule.smul_mem _ _ fun y hy => ?_
    have h1 := (hc _ _ ((hδ x y).symm.trans_ne (Finsupp.mem_support_iff.1 hy))).1
    have h2 : -M x = j := hv hx
    change -M y = j + 1
    omega
  have hP : ∀ m, (P (-m)).map i = Finsupp.supported ℤ ℤ {x | M x = m ∧ A x = t} := fun m => by
    refine (Finsupp.lmapDomain_supported _ _ _ _).trans (congrArg _ ?_)
    ext x
    exact ⟨fun ⟨y, hy, hyx⟩ => hyx ▸ ⟨neg_injective hy, y.2⟩, fun hx => ⟨⟨x, hx.2⟩,
      congrArg Neg.neg hx.1, rfl⟩⟩
  have key : ∀ m, Nonempty ((↥(LinearMap.ker δ ⊓ P (-m)) ⧸
      ((P (-m - 1)).map δ).comap (LinearMap.ker δ ⊓ P (-m)).subtype) ≃ₗ[ℤ]
        IsHatHomology.piece ε M A m t) := fun m => by
    have := nonempty_cyclesModBoundaries_map hi h (P (-m)) (P (-(m + 1)))
    rw [← neg_add']
    rwa [hP, hP] at this
  exact ⟨(ModuleComplex.piecesTotalEquiv hd).symm ≪≫ₗ
    DirectSum.lequivCongrLeft ℤ (Equiv.neg ℤ) ≪≫ₗ
      DFinsupp.mapRange.linearEquiv fun m => (key m).some⟩

end Algebra

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ} {X : Type*}
  [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]

/-- **One Alexander grading of hat knot Floer homology.**  On a diagram with finitely many
generators, with gradings `M` and `A`, the knot homology group of Alexander grading `t` is the
direct sum over all `m` of the groups of Maslov grading `m` and Alexander grading `t`. -/
theorem nonempty_hat_linearEquiv_directSum (q : (Fin d → S) → X) (a b : Fin d → Set S) (w z : S)
    {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)}
    (o : CoherentOrientation 𝒥 (torus.model q a) (torus.model q b))
    (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) [Finite ↥(torus.model q a ∩ torus.model q b)]
    {M A : ↥(torus.model q a ∩ torus.model q b) → ℤ}
    (hMA : IsKnotFilteredComplex.IsRelativeGrading q a b w z M A) (t : ℤ) :
    Nonempty (hat q a b {w, z} o J A t ≃ₗ[ℤ]
      ⨁ m, IsHatHomology.piece (IsHatHomology.differential q a b w z J
        (fun _ _ φ O => o.diskSign J φ O) ℤ) M A m t) := by
  have hc : ∀ x y, IsHatHomology.count q a b w z J (fun _ _ φ O => o.diskSign J φ O) x y =
      o.signedCount J x y fun φ => (∀ μ, HasClassMaslovIndex q a b φ μ ↔ μ = 1) ∧
        ∀ p ∈ ({w, z} : Set S), ∀ n, HasClassMultiplicity q a b p φ n ↔ n = 0 := fun x y =>
    (finsum_congr fun _ => @finsum_eq_if _ _ _ (Classical.propDecidable _) _).trans
      (congrArg (o.signedCount J x y) (funext fun φ => propext
        ⟨fun h => ⟨h.1.1, by rintro p (rfl | rfl); exacts [h.1.2, h.2.2]⟩,
          fun h => ⟨⟨h.1, h.2 w (Or.inl rfl)⟩, h.1, h.2 z (Or.inr rfl)⟩⟩))
  have hδ : o.signedDifferential J (fun _ _ φ => (∀ μ, HasClassMaslovIndex q a b φ μ ↔ μ = 1) ∧
      ∀ p ∈ ({w, z} : Set S), ∀ n, HasClassMultiplicity q a b p φ n ↔ n = 0) {x | A x = t} =
        Finsupp.linearCombination ℤ fun x : ↥{x | A x = t} => ∑ᶠ y : ↥{x | A x = t},
          Finsupp.single y (IsHatHomology.count q a b w z J (fun _ _ φ O => o.diskSign J φ O)
            x y) :=
    congrArg _ (funext fun x => finsum_congr fun y => congrArg _ (hc x y).symm)
  unfold hat CoherentOrientation.signedHomology IsHatHomology.differential
  rw [hδ]
  simp only [Int.cast_id]
  refine nonempty_level_linearEquiv_directSum (fun x y hxy => ?_) t
  rw [hc] at hxy
  obtain ⟨φ, hφ⟩ := not_forall.1 (mt finsum_eq_zero_of_forall_eq_zero hxy)
  obtain ⟨h1, h2⟩ := not_not.1 fun h => hφ (if_neg h)
  have hM := hMA.1 x y φ 1 0 ((h1 1).2 rfl) ((h2 w (Or.inl rfl) 0).2 rfl)
  have hA := hMA.2 x y φ 0 0 ((h2 w (Or.inl rfl) 0).2 rfl) ((h2 z (Or.inr rfl) 0).2 rfl)
  exact ⟨by omega, by omega⟩

end Published2.KnotHomology
