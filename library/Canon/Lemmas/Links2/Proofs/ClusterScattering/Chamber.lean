import Canon.Lemmas.Checks.Cluster.Proofs.ChamberFacets
import Canon.Lemmas.Cluster.Scattering.Mutation.Cone

/-!
# The chambers of seeds

The proofs use the open cone `Cluster.chamberCone` of a family of exponents: the combinations with
positive coefficients at the exchangeable indices.  The official cluster chamber
`Cluster.clusterChamber` of a seed without frozen indices is a closed cone.  For the g-vectors of
the seed the open cone is the interior of the official chamber, and the chamber is its closure.

With principal coefficients the proofs take the g-vectors and the unit vectors of the frozen
indices.  That cone consists of the points over the open cone of the g-vectors.

## Main results

* `Published2.Links.ClusterScattering.interior_clusterChamber`: the interior.
* `Published2.Links.ClusterScattering.closure_chamberCone`: the closure.
* `Published2.Links.ClusterScattering.chamberCone_principal`: the cone with frozen indices.
-/

namespace Published2.Links.ClusterScattering

open Cluster SkewSymmetrizableSeed MvPolynomial

variable {n : ℕ} {ε : Matrix (Fin n) (Fin n) ℤ} {d : Fin n → ℕ+}
  {hε : ∀ i j, ((d i : ℕ) : ℤ) * ε i j = -(((d j : ℕ) : ℤ) * ε j i)}
  {S : (Fin (n + n) → FractionRing (MvPolynomial (Fin n ⊕ Fin n) ℚ)) ×
    Matrix (Fin (n + n)) (Finset.univ.map (Fin.castAddEmb n) : Finset (Fin (n + n))) ℤ}
  {hS : LabelledReachable (principalInitialSeed ε) S} {g : Fin n → Fin n → ℤ}

/-- The combinations of the g-vectors of a seed have unique coefficients, so they are the points of
`M°` in real coordinates. -/
theorem exists_homeomorph_sum (hε : ∀ i j, ((d i : ℕ) : ℤ) * ε i j = -(((d j : ℕ) : ℤ) * ε j i))
    (hS : LabelledReachable (principalInitialSeed ε) S)
    (hg : ∀ i, IsGVector ε (S.1 (Fin.castAdd n i)) (g i)) :
    ∃ e : (Fin n → ℝ) ≃ₜ (Fin n → ℝ), ∀ c,
      e c = ∑ i, c i • fun j => (dualBasisPoint d (g i) j : ℝ) := by
  set L : (Fin n → ℝ) →ₗ[ℝ] Fin n → ℝ :=
    Fintype.linearCombination ℝ fun i j => (dualBasisPoint d (g i) j : ℝ)
  have hL : Function.Injective L := fun c c' h => funext fun i => by
    have hw : ((multiplierLcm d / d i : ℕ) : ℝ) ≠ 0 := by
      exact_mod_cast multiplierLcm_div_ne_zero d i
    have happ : ∀ c a, L c a = ∑ j, c j * (dualBasisPoint d (g j) a : ℝ) := fun c a => by
      simp [L, Fintype.linearCombination_apply, Finset.sum_apply]
    refine mul_right_cancel₀ hw ?_
    rw [← Checks.CVectors.sum_cVector_mul hS hg hε, ← Checks.CVectors.sum_cVector_mul hS hg hε]
    simp only [← happ, h]
  exact ⟨(LinearEquiv.ofBijective L ⟨hL,
    LinearMap.injective_iff_surjective.1 hL⟩).toContinuousLinearEquiv.toHomeomorph, fun c => rfl⟩

/-- Every seed reached by mutations has g-vectors, and only one family of them. -/
theorem existsUnique_isGVector
    (hε : ∀ i j, ((d i : ℕ) : ℤ) * ε i j = -(((d j : ℕ) : ℤ) * ε j i))
    (hS : LabelledReachable (principalInitialSeed ε) S) :
    ∃! g : Fin n → Fin n → ℤ, ∀ i, IsGVector ε (S.1 (Fin.castAdd n i)) (g i) := by
  obtain ⟨ks, rfl⟩ := Checks.CVectors.exists_seedAfter_eq hS
  obtain ⟨g, hg, -⟩ := Checks.CVectors.exists_isGVector_sum_eq hε ks
  exact ⟨g, hg, fun g' hg' => funext fun i => (hg' i).unique (hg i)⟩

/-- Without frozen indices the cone of the proofs is the image of the open orthant. -/
theorem chamberCone_univ_eq_image {e : (Fin n → ℝ) ≃ₜ (Fin n → ℝ)}
    (he : ∀ c, e c = ∑ i, c i • fun j => (dualBasisPoint d (g i) j : ℝ)) :
    chamberCone Finset.univ d g = e '' Set.univ.pi fun _ => Set.Ioi 0 := by
  ext Q
  simp only [chamberCone, Set.mem_ofPred_eq, Set.mem_image, Set.mem_pi, Set.mem_Ioi, he,
    Finset.mem_univ, Set.mem_univ, true_implies, eq_comm]

/-- The official cluster chamber is the image of the closed orthant. -/
theorem clusterChamber_eq_image (hg : ∀ i, IsGVector ε (S.1 (Fin.castAdd n i)) (g i))
    {e : (Fin n → ℝ) ≃ₜ (Fin n → ℝ)}
    (he : ∀ c, e c = ∑ i, c i • fun j => (dualBasisPoint d (g i) j : ℝ)) :
    clusterChamber d ε hε S hS = e '' Set.univ.pi fun _ => Set.Ici 0 := by
  ext Q
  have h : ∀ c : Fin n → ℝ, (fun a => ∑ i, c i * (dualBasisPoint d (g i) a : ℝ)) = e c :=
    fun c => by
      rw [he]
      funext a
      simp [Finset.sum_apply]
  simp only [mem_clusterChamber_iff hg, h, Set.mem_image, Set.mem_pi, Set.mem_Ici, Set.mem_univ,
    true_implies, eq_comm]

/-- The open cone of the proofs at the g-vectors of a seed is the interior of the official cluster
chamber of the seed. -/
theorem interior_clusterChamber (hg : ∀ i, IsGVector ε (S.1 (Fin.castAdd n i)) (g i)) :
    interior (clusterChamber d ε hε S hS) = chamberCone Finset.univ d g := by
  obtain ⟨e, he⟩ := exists_homeomorph_sum hε hS hg
  rw [chamberCone_univ_eq_image he, clusterChamber_eq_image hg he, ← e.image_interior,
    interior_pi_set Set.finite_univ]
  simp only [interior_Ici]

/-- The official cluster chamber of a seed is the closure of the open cone of the proofs at the
g-vectors of the seed. -/
theorem closure_chamberCone (hg : ∀ i, IsGVector ε (S.1 (Fin.castAdd n i)) (g i)) :
    closure (chamberCone Finset.univ d g) = clusterChamber d ε hε S hS := by
  obtain ⟨e, he⟩ := exists_homeomorph_sum hε hS hg
  rw [chamberCone_univ_eq_image he, clusterChamber_eq_image hg he, ← e.image_closure,
    closure_pi_set]
  simp only [closure_Ioi]

/-- With principal coefficients the cone of the g-vectors `g i` and the unit vectors of the frozen
indices consists of the points over the open cone of the `g i`. -/
theorem chamberCone_principal {Q : Fin n ⊕ Fin n → ℝ} :
    Q ∈ chamberCone ((Finset.univ : Finset (Fin n)).map Function.Embedding.inl) (Sum.elim d d)
        (Sum.elim (fun i => Sum.elim (g i) 0) fun j => Pi.single (Sum.inr j) 1) ↔
      Q ∘ Sum.inl ∈ chamberCone Finset.univ d g := by
  classical
  have hexpand : ∀ c : Fin n ⊕ Fin n → ℝ,
      (∑ l, c l • fun a => (dualBasisPoint (Sum.elim d d) ((Sum.elim (fun i => Sum.elim (g i) 0)
        fun j => Pi.single (Sum.inr j) 1 : Fin n ⊕ Fin n → Fin n ⊕ Fin n → ℤ) l) a : ℝ)) =
        Sum.elim (∑ i, c (Sum.inl i) • fun a => (dualBasisPoint d (g i) a : ℝ))
          (fun a => c (Sum.inr a) * ((multiplierLcm d / d a : ℕ) : ℝ)) := fun c => by
    funext l
    rcases l with a | a <;>
      simp [Finset.sum_apply, Fintype.sum_sum_type, cast_dualBasisPoint,
        multiplierLcm_sumElim_self, Pi.single_apply]
  simp only [chamberCone, Set.mem_ofPred_eq, hexpand]
  refine ⟨?_, fun ⟨c, hc, hQ⟩ => ?_⟩
  · rintro ⟨c, hc, rfl⟩
    exact ⟨fun i => c (Sum.inl i), fun i _ => hc _ (by simp), rfl⟩
  · refine ⟨Sum.elim c fun a => Q (Sum.inr a) / ((multiplierLcm d / d a : ℕ) : ℝ),
      fun l hl => ?_, funext fun l => ?_⟩
    · obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hl
      exact hc i (Finset.mem_univ i)
    · rcases l with a | a
      · exact congrFun hQ a
      · have hne : ((multiplierLcm d / d a : ℕ) : ℝ) ≠ 0 := by
          exact_mod_cast multiplierLcm_div_ne_zero d a
        simp [div_mul_cancel₀ _ hne]

end Published2.Links.ClusterScattering
