import Canon.Lemmas.GeometricCanonicalBasis.FlagSchemeBasic
import Mathlib.Algebra.MvPolynomial.Funext

/-!
# The variety of representations with a stable flag is irreducible

The variety is covered by affine spaces, one for every choice of coordinates. Over an infinite field
there is a flag in general position to the coordinates, so these affine spaces have a common point.
-/

universe u

open CategoryTheory Opposite AlgebraicGeometry Topology

namespace ComparisonTheorems.GeometricCanonicalBasis

/-- A space that is covered by irreducible open subspaces with a common point is irreducible. -/
theorem irreducibleSpace_of_isOpenEmbedding {X ι : Type*} [TopologicalSpace X] {Y : ι → Type*}
    [∀ i, TopologicalSpace (Y i)] [∀ i, PreirreducibleSpace (Y i)] {f : ∀ i, Y i → X}
    (hf : ∀ i, IsOpenEmbedding (f i)) (cover : ∀ x, ∃ i, x ∈ Set.range (f i)) {x : X}
    (hx : ∀ i, x ∈ Set.range (f i)) : IrreducibleSpace X := by
  have key {U : Set X} (hU : IsOpen U) (hne : U.Nonempty) (j : ι) : (f j ⁻¹' U).Nonempty := by
    obtain ⟨y, hy⟩ := hne
    obtain ⟨i, y, rfl⟩ := cover y
    obtain ⟨z, hz⟩ := hx i
    obtain ⟨w, hw, w', hw'⟩ := nonempty_preirreducible_inter (hU.preimage (hf i).continuous)
      ((hf j).isOpen_range.preimage (hf i).continuous) ⟨y, hy⟩
      ⟨z, show f i z ∈ Set.range (f j) from hz ▸ hx j⟩
    exact ⟨w', show f j w' ∈ U from hw' ▸ hw⟩
  have : PreirreducibleSpace X := .of_forall_nonempty_inter fun U V hU hV hU' hV' => by
    obtain ⟨i, -⟩ := cover x
    obtain ⟨y, hy⟩ := nonempty_preirreducible_inter (hU.preimage (hf i).continuous)
      (hV.preimage (hf i).continuous) (key hU hU' i) (key hV hV' i)
    exact ⟨f i y, hy⟩
  exact ⟨⟨x⟩⟩

variable {m n : ℕ} {μ : Fin m → ℕ}

/-- Over an infinite field there is a basis all of whose minors on the blocks from `r` on are
invertible, for every numbering of the coordinates. -/
theorem exists_basis_isUnit_stepMinor {K : Type*} [Field K] [Infinite K] (h : ∑ r, μ r = n) :
    ∃ b : Module.Basis (Σ r : Fin m, Fin (μ r)) K (Fin n → K),
      ∀ (σ : (Σ r : Fin m, Fin (μ r)) ≃ Fin n) (r : ℕ), IsUnit (stepMinor b σ r).det := by
  let X (j : Σ r : Fin m, Fin (μ r)) (a : Fin n) : MvPolynomial ((Σ r, Fin (μ r)) × Fin n) K :=
    .X (j, a)
  have hX (σ : (Σ r : Fin m, Fin (μ r)) ≃ Fin n) (r : ℕ) : (stepMinor X σ r).det ≠ 0 := by
    intro h0
    have := congrArg (MvPolynomial.eval fun p : (Σ r, Fin (μ r)) × Fin n =>
      if σ p.1 = p.2 then (1 : K) else 0) h0
    rw [← det_stepMinor_comp, map_zero] at this
    refine one_ne_zero (this.symm.trans ?_).symm
    convert Matrix.det_one (n := {j : Σ r : Fin m, Fin (μ r) // r ≤ level j}) (R := K)
    ext i j
    simp [stepMinor, X, Matrix.one_apply, Subtype.ext_iff, eq_comm]
  obtain ⟨x, hx⟩ : ∃ x, MvPolynomial.eval x (∏ σ : (Σ r : Fin m, Fin (μ r)) ≃ Fin n,
      ∏ r ∈ Finset.range (m + 1), (stepMinor X σ r).det) ≠ 0 := by
    by_contra! h0
    exact Finset.prod_ne_zero_iff.2 (fun σ _ => Finset.prod_ne_zero_iff.2 fun r _ => hX σ r)
      (MvPolynomial.funext fun x => (h0 x).trans (map_zero _).symm)
  let b (j : Σ r : Fin m, Fin (μ r)) (a : Fin n) : K := x (j, a)
  have hb (σ : (Σ r : Fin m, Fin (μ r)) ≃ Fin n) (r : ℕ) : IsUnit (stepMinor b σ r).det := by
    by_cases hr : r < m + 1
    · rw [map_prod, Finset.prod_ne_zero_iff] at hx
      have := hx σ (Finset.mem_univ σ)
      rw [map_prod, Finset.prod_ne_zero_iff] at this
      have := this r (Finset.mem_range.2 hr)
      rw [← det_stepMinor_comp] at this
      refine isUnit_iff_ne_zero.2 ?_
      convert this using 4
      ext a
      simp [b, X]
    · have : IsEmpty {j : Σ r : Fin m, Fin (μ r) // r ≤ level j} :=
        ⟨fun j => hr ((j.2.trans_lt j.1.1.2).trans (Nat.lt_succ_self m))⟩
      simp
  have hli : LinearIndependent K b := by
    let σ : (Σ r : Fin m, Fin (μ r)) ≃ Fin n := finSigmaFinEquiv.trans (finCongr h)
    have h0 : (Matrix.of fun i j => b j (σ i)).det ≠ 0 := by
      rw [← Matrix.det_submatrix_equiv_self (Equiv.subtypeUnivEquiv fun j => Nat.zero_le (level j))]
      exact (hb σ 0).ne_zero
    exact (Matrix.linearIndependent_cols_of_det_ne_zero h0).of_comp (LinearMap.funLeft K K σ)
  refine ⟨basisOfLinearIndependentOfCardEqFinrank' b hli (by simp [h]), fun σ r => ?_⟩
  rw [coe_basisOfLinearIndependentOfCardEqFinrank']
  exact hb σ r

variable {I Ω : Type u} [Finite I] (out inn : Ω → I) (k : Type u) [Field k] [Infinite k] {d : I → ℕ}
  {ν : Fin m → I → ℕ}

/-- The variety of representations with a stable flag is irreducible. -/
theorem irreducibleSpace_flagScheme (h : ∀ i, ∑ r, ν r i = d i) :
    IrreducibleSpace (flagScheme out inn k d ν) := by
  have hV (i : I) : ∃ V : BundleFlag (d i) (fun r => ν r i) (Spec (.of k)),
      ∀ σ t, V.InChart σ t := by
    obtain ⟨b, hb⟩ := exists_basis_isUnit_stepMinor (K := k) (h i)
    obtain ⟨b', hb'⟩ := exists_basis_comp (Scheme.ΓSpecIso (.of k)).inv.hom b
    refine ⟨⟨fun t r => flagStep level (fun j => (Spec (.of k)).presheaf.germ ⊤ t trivial ∘ b' j) r,
      fun t => ⟨⊤, trivial, b', fun _ _ _ => rfl⟩⟩, fun σ t => ?_⟩
    obtain ⟨b'', hb''⟩ := exists_basis_comp ((Spec (.of k)).presheaf.germ ⊤ t trivial).hom b'
    rw [BundleFlag.inChart_iff _ b'' fun r => by rw [funext hb'']]
    intro r
    rw [funext hb'', det_stepMinor_comp, funext hb', det_stepMinor_comp]
    exact ((hb σ r).map _).map _
  choose V hV using hV
  let x : Spec (.of k) ⟶ repSpace out inn k d := AffineSpace.homOfVector (𝟙 _) 0
  have hx : IsStableFlag x V := fun t r a v _ => by
    have : pointMatrix x a = 0 := by
      ext p q
      exact AffineSpace.homOfVector_appTop_coord _ _ _
    rw [this, Matrix.map_zero _ (map_zero _), Matrix.zero_mulVec]
    exact zero_mem _
  choose ξ _ _ inj surj using exists_chart (out := out) (inn := inn) (k := k) (d := d) (ν := ν)
  let E := flagFamilyRepresentableBy out inn k d ν
  have hξ (σ) : IsOpenImmersion (E.homEquiv.symm (ξ σ)) := by
    refine IsOpenChart.isOpenImmersion ⟨inj σ, fun T q => ⟨⟨_, isOpen_inChart σ q.1.2⟩,
      fun T' g => (surj σ T' _).trans ?_⟩⟩ E
    exact ⟨fun h t i => ((q.1.2 i).inChart_pullback_iff g).1 (h i t),
      fun h i t => ((q.1.2 i).inChart_pullback_iff g).2 (h t i)⟩
  refine irreducibleSpace_of_isOpenEmbedding (fun σ => (E.homEquiv.symm (ξ σ)).isOpenEmbedding)
    (fun y => ?_) (x := E.homEquiv.symm ⟨(x, V), hx⟩ (default : PrimeSpectrum k)) fun σ => ?_
  · choose σ hσ using fun i => ((E.homEquiv (𝟙 _)).1.2 i).exists_inChart y
    let U : (flagScheme out inn k d ν).Opens := ⟨_, isOpen_inChart σ (E.homEquiv (𝟙 _)).1.2⟩
    obtain ⟨b, hb⟩ := (surj σ _ ((flagFamilyFunctor out inn k d ν).map U.ι.op
      (E.homEquiv (𝟙 _)))).2 fun i t => (BundleFlag.inChart_pullback_iff _ _).2 (t.2 i)
    have : b ≫ E.homEquiv.symm (ξ σ) = U.ι := E.homEquiv.injective (by
      rw [E.homEquiv_comp, Equiv.apply_symm_apply, hb, ← E.homEquiv_comp, Category.comp_id])
    exact ⟨σ, b ⟨y, hσ⟩, congrArg (fun g : U.toScheme ⟶ flagScheme out inn k d ν => g ⟨y, hσ⟩) this⟩
  · obtain ⟨b, hb⟩ := (surj σ _ ⟨(x, V), hx⟩).2 fun i => hV i (σ i)
    rw [← hb, ← E.comp_homEquiv_symm]
    exact ⟨_, rfl⟩

end ComparisonTheorems.GeometricCanonicalBasis
