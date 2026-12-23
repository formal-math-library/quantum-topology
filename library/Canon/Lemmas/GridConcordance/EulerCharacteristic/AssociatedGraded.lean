/-
The associated graded object of the hat complex of a grid diagram of a knot.
-/
import Canon.Lemmas.Grid.EulerCharacteristicKnot
import Canon.Lemmas.GridConcordance.Algebra.GradedPieceHomology
import Canon.Lemmas.GridConcordance.EulerCharacteristic.FiniteRank
import Canon.Lemmas.GridConcordance.Hat.Basis

/-!
# The associated graded homology of `Ĉ(G)` is hat grid homology

For a filtered graded complex the homology of the quotient of the level `a` by the level `a - 1`
in the degree `m` is the module of the elements of the level `a` and the degree `m` with boundary
in the level `a - 1`, modulo the boundaries and the elements of the level `a - 1`.  For `Ĉ(G)` of
a grid diagram of a knot this is the hat grid homology of Maslov grading `m` and Alexander grading
`a`: the differential changes by rectangles with an `X`, which lower the level.

## Main results

* `GridConcordance.nonempty_subquotient_equiv_cyclesModBoundaries`: the linear algebra.
* `GridConcordance.nonempty_hatPieceHomology_equiv_gridHomology`: the case of `Ĉ(G)`.
* `GridConcordance.finite_setOf_nontrivial_hatPieceHomology`: it is non-zero in finitely many
  bidegrees only.
-/

open Module Grid

namespace GridConcordance

section General

variable {k : Type*} [Ring k] {W M : Type*} [AddCommGroup W] [Module k W] [AddCommGroup M]
  [Module k M]

/-- **The quotient of a level by the one below, through a model.**  Let `σ` carry the pieces
`P j` of a complex `(W, D)` into the degree `j` and the level `F₁` of a filtered complex `(M, d)`,
spanning these modulo the lower level `F₀` and meeting `F₀` only in zero, and commute with the
differentials modulo `F₀`.  Then the homology of `F₁ / F₀` in the degree `m` is that of
`(W, D)` in the piece `P m`. -/
theorem nonempty_subquotient_equiv_cyclesModBoundaries (d : M →ₗ[k] M) (D : W →ₗ[k] W)
    (gr : ℤ → Submodule k M) (F₁ F₀ : Submodule k M) (P : ℤ → Submodule k W) (σ : W →ₗ[k] M)
    (m : ℤ) (hd : ∀ j, ∀ x ∈ gr j, d x ∈ gr (j - 1)) (hd₀ : ∀ x ∈ F₀, d x ∈ F₀)
    (hD : ∀ j, ∀ v ∈ P j, D v ∈ P (j - 1))
    (hσ : ∀ j, ∀ v ∈ P j, σ v ∈ gr j ⊓ F₁)
    (hspan : ∀ j, ∀ x ∈ gr j ⊓ F₁, ∃ v ∈ P j, x - σ v ∈ gr j ⊓ F₀)
    (hinj : ∀ j, ∀ v ∈ P j, σ v ∈ F₀ → v = 0)
    (hcomm : ∀ j, ∀ v ∈ P j, d (σ v) - σ (D v) ∈ F₀) :
    Nonempty ((↥(gr m ⊓ F₁ ⊓ F₀.comap d) ⧸
      ((gr (m + 1) ⊓ F₁).map d ⊔ (gr m ⊓ F₀)).comap (gr m ⊓ F₁ ⊓ F₀.comap d).subtype) ≃ₗ[k]
      cyclesModBoundaries D (P m) (P (m + 1))) := by
  set Z := gr m ⊓ F₁ ⊓ F₀.comap d with hZ
  set B := ((gr (m + 1) ⊓ F₁).map d ⊔ (gr m ⊓ F₀)).comap Z.subtype
  set A := LinearMap.ker D ⊓ P m
  have hmem : ∀ v : A, σ v ∈ Z := fun v => by
    refine Submodule.mem_inf.2 ⟨hσ m v v.2.2, ?_⟩
    have h := hcomm m v v.2.2
    rw [LinearMap.mem_ker.1 v.2.1, map_zero, sub_zero] at h
    exact h
  let ψ : A →ₗ[k] ↥Z ⧸ B := B.mkQ ∘ₗ (σ ∘ₗ A.subtype).codRestrict Z hmem
  have hsurj : Function.Surjective ψ := by
    intro q
    obtain ⟨⟨x, hx, hdx⟩, rfl⟩ := Submodule.mkQ_surjective B q
    obtain ⟨v, hv, hr⟩ := hspan m x hx
    have hDv : D v = 0 := by
      refine hinj (m - 1) _ (hD m v hv) ?_
      have h := sub_mem (sub_mem (Submodule.mem_comap.1 hdx) (hd₀ _ hr.2)) (hcomm m v hv)
      simpa [map_sub] using h
    refine ⟨⟨v, LinearMap.mem_ker.2 hDv, hv⟩, ?_⟩
    rw [eq_comm, ← sub_eq_zero]
    change B.mkQ _ - B.mkQ _ = 0
    rw [← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact Submodule.mem_sup_right hr
  have hker : LinearMap.ker ψ = ((P (m + 1)).map D).comap A.subtype := by
    ext v
    rw [LinearMap.mem_ker]
    change B.mkQ _ = 0 ↔ _
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    change σ v ∈ (gr (m + 1) ⊓ F₁).map d ⊔ (gr m ⊓ F₀) ↔ (v : W) ∈ (P (m + 1)).map D
    constructor
    · intro h
      obtain ⟨_, ⟨y, hy, rfl⟩, r, hr, hvy⟩ := Submodule.mem_sup.1 h
      obtain ⟨w, hw, hr'⟩ := hspan (m + 1) y hy
      refine ⟨w, hw, (sub_eq_zero.1 (hinj m _ (sub_mem v.2.2 ?_) ?_)).symm⟩
      · simpa using hD (m + 1) w hw
      · have h1 := add_mem (add_mem (hcomm (m + 1) w hw) (hd₀ _ hr'.2)) hr.2
        convert h1 using 1
        simp only [map_sub, ← hvy]
        abel
    · rintro ⟨w, hw, hwv⟩
      have hy := hσ (m + 1) w hw
      have hdy : σ v - d (σ w) ∈ gr m ⊓ F₀ := by
        refine ⟨sub_mem (hσ m v v.2.2).1 ?_, ?_⟩
        · simpa using hd (m + 1) _ hy.1
        · have h := neg_mem (hcomm (m + 1) w hw)
          rwa [hwv, neg_sub] at h
      have h := Submodule.add_mem_sup (Submodule.mem_map_of_mem (f := d) hy) hdy
      rwa [add_sub_cancel] at h
  exact ⟨((Submodule.quotEquivOfEq _ _ hker).symm ≪≫ₗ ψ.quotKerEquivOfSurjective hsurj).symm⟩

end General

variable {n : ℕ} {G : Diagram n} (i : Fin n)

/-- For a diagram of a knot, the bidegree of `U^a x` is its degree and its level in `Ĉ(G)`. -/
theorem generatorDegree_eq_iff (hG : ∀ j j', G.comp j = G.comp j')
    [hc : Nonempty G.Component] (p : Equiv.Perm (Fin n) × (Fin n → ℕ)) (d a : ℤ) :
    G.generatorDegree p = (d, fun _ => (a : ℚ)) ↔
      hatDegree G p = d ∧ hatLevel G p = a := by
  have key : ∀ c, (G.alexander p.1 c - ∑ j ∈ G.columns c, (p.2 j : ℚ)) =
      ((hatLevel G p : ℤ) : ℚ) := fun c => by
    rw [G.columns_eq_univ_of_forall_comp_eq hG, G.alexander_eq_totalAlexander hG, hatLevel]
    push_cast
    rfl
  rw [Diagram.generatorDegree, Prod.mk.injEq]
  refine and_congr Iff.rfl ⟨fun h => ?_, fun h => funext fun c => by rw [key, h]⟩
  obtain ⟨c⟩ := hc
  have h1 := congrFun h c
  rw [key] at h1
  exact_mod_cast h1

/-- The model of the associated graded complex mapped to `Ĉ(G)`: `(x, a)` goes to the class of
`U^a x`. -/
private noncomputable def modelMap : ((Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ ZMod 2) →ₗ[ZMod 2]
    (Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2)) ⧸
      Diagram.IsHatTau.varMultiples n i :=
  (Diagram.IsHatTau.varMultiples n i).mkQ.restrictScalars (ZMod 2) ∘ₗ
    (monomialEquiv n (ZMod 2)).toLinearMap

private theorem repr_modelMap (v : (Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ ZMod 2)
    (p : HatIndex i) : (hatBasis i).repr (modelMap i v) p = v p.1 := by
  change (hatBasis i).repr ((Diagram.IsHatTau.varMultiples n i).mkQ _) p = _
  rw [hatBasis_repr_mkQ, LinearEquiv.coe_coe, Diagram.coeff_monomialEquiv]
  rfl

private theorem modelMap_mapDomain (w : HatIndex i →₀ ZMod 2) :
    modelMap i (w.mapDomain Subtype.val) = (hatBasis i).repr.symm w := by
  refine (hatBasis i).repr.injective ?_
  ext p
  rw [repr_modelMap, LinearEquiv.apply_symm_apply,
    Finsupp.mapDomain_apply Subtype.val_injective]

private theorem modelMap_single_eq_zero (x : Equiv.Perm (Fin n)) {a : Fin n → ℕ} (ha : a i ≠ 0)
    (c : ZMod 2) : modelMap i (Finsupp.single (x, a) c) = 0 := by
  refine (hatBasis i).repr.injective ?_
  ext p
  rw [repr_modelMap, map_zero, Finsupp.zero_apply, Finsupp.single_apply, if_neg]
  intro h
  exact ha ((congrArg (fun g => g.2 i) h).trans p.2)

/-- Setting `U_i` to zero drops the rectangles over the `O` of the column `i`. -/
private theorem modelMap_blockedBoundary
    (v : (Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ ZMod 2) :
    modelMap i (G.blockedBoundary (ZMod 2) (fun _ => 1) {i} v) =
      modelMap i (G.blockedBoundary (ZMod 2) (fun _ => 1) ∅ v) := by
  have h : modelMap i ∘ₗ G.blockedBoundary (ZMod 2) (fun _ => 1) {i} =
      modelMap i ∘ₗ G.blockedBoundary (ZMod 2) (fun _ => 1) ∅ := by
    refine Finsupp.lhom_ext fun g c => ?_
    simp only [LinearMap.comp_apply, G.blockedBoundary_single, map_sum, Finset.notMem_empty,
      false_imp_iff, implies_true, and_true, Finset.mem_singleton, forall_eq]
    refine Finset.sum_subset (fun r hr => ?_) (fun r hr hr' => ?_)
    · simp only [Finset.mem_filter] at hr ⊢
      exact ⟨hr.1, hr.2.1, hr.2.2.1⟩
    · refine modelMap_single_eq_zero i _ ?_ _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr hr'
      have h1 : r.rect.chain (i, G.O i) = 1 :=
        (r.rect.chain_eq_zero_or_eq_one _).resolve_left fun h0 => hr' ⟨hr.1, hr.2, h0⟩
      simp [Diagram.rectExponent, h1]
  exact LinearMap.congr_fun h v

/-- **The associated graded homology of `Ĉ(G)`.**  For a grid diagram of a knot, the homology in
degree `m` of the piece of level `a` of the associated graded complex of `Ĉ(G)` is the hat grid
homology in the bidegree `(m, a)`. -/
theorem nonempty_hatPieceHomology_equiv_gridHomology (hG : ∀ j j', G.comp j = G.comp j')
    (m a : ℤ) :
    Nonempty (GradedPieceHomology (hatGrading G i)
        (hatFiltration G i)
        ((Diagram.IsHatTau.differential G i).restrictScalars (ZMod 2)) m a ≃ₗ[ZMod 2]
      G.gridHomology (ZMod 2) (fun _ => 1) {i} m (fun _ => (a : ℚ))) := by
  classical
  have : Nonempty G.Component := ⟨G.comp i⟩
  have hS : IsSignFunction (ZMod 2) (fun _ : EmptyRectB n => (1 : ℤˣ)) := Or.inl (by decide)
  rw [G.gridHomology_eq (ZMod 2) (fun _ => 1) {i} hS]
  refine nonempty_subquotient_equiv_cyclesModBoundaries
    ((Diagram.IsHatTau.differential G i).restrictScalars (ZMod 2))
    (G.blockedBoundary (ZMod 2) (fun _ => 1) {i}) (fun j => hatGrading G i j)
    _ _ (fun j => G.gradedPiece (ZMod 2) {i} j fun _ => (a : ℚ)) (modelMap i) m
    (fun j x hx => differential_mem_hatGrading G i hx) (fun x hx => differential_mem_level G i hx)
    (fun j v hv => ?_) (fun j v hv => ?_) (fun j x hx => ?_) (fun j v hv hv₀ => ?_)
    (fun j v hv => ?_)
  · exact G.blockedBoundary_mem_gradedPiece (ZMod 2) _ {i} (by simpa using hv)
  · rw [inf_comm, level_inf_hatGrading_eq_span G i hG, Basis.mem_span_image]
    intro p hp
    rw [Finset.mem_coe, Finsupp.mem_support_iff, repr_modelMap] at hp
    have h := (generatorDegree_eq_iff hG p.1 j a).1
      ((Finsupp.mem_supported _ _).1 hv (Finsupp.mem_support_iff.2 hp)).2
    exact ⟨h.2.le, h.1⟩
  · rw [inf_comm, level_inf_hatGrading_eq_span G i hG, Basis.mem_span_image] at hx
    refine ⟨(((hatBasis i).repr x).filter fun p => hatLevel G p.1 = a).mapDomain Subtype.val,
      ?_, ?_⟩
    · rw [Diagram.gradedPiece, Finsupp.mem_supported]
      intro g hg
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support (Finset.mem_coe.1 hg))
      rw [Finsupp.support_filter, Finset.mem_filter] at hp
      refine ⟨fun l hl => ?_, (generatorDegree_eq_iff hG p.1 j a).2 ⟨(hx hp.1).2, hp.2⟩⟩
      rw [Finset.mem_singleton.1 hl]
      exact p.2
    · rw [inf_comm, level_inf_hatGrading_eq_span G i hG, Basis.mem_span_image, modelMap_mapDomain]
      intro p hp
      rw [Finset.mem_coe, Finsupp.mem_support_iff, map_sub, Finsupp.sub_apply,
        LinearEquiv.apply_symm_apply, Finsupp.filter_apply] at hp
      by_cases hpa : hatLevel G p.1 = a
      · exact absurd (by rw [if_pos hpa, sub_self]) hp
      · rw [if_neg hpa, sub_zero, ← Finsupp.mem_support_iff] at hp
        obtain ⟨h1, h2⟩ := hx hp
        exact ⟨by omega, h2⟩
  · simp only [level_eq_span_hatBasis G i hG, Basis.mem_span_image] at hv₀
    ext g
    rw [Finsupp.zero_apply]
    by_contra hg
    obtain ⟨hgi, hdeg⟩ := (Finsupp.mem_supported _ _).1 hv (Finsupp.mem_support_iff.2 hg)
    let p : HatIndex i := ⟨g, hgi i (Finset.mem_singleton_self i)⟩
    have h1 : hatLevel G g ≤ a - 1 := hv₀ (a := p) (by
      rw [Finset.mem_coe, Finsupp.mem_support_iff, repr_modelMap]
      exact hg)
    have h2 := ((generatorDegree_eq_iff hG g j a).1 hdeg).2
    omega
  · rw [modelMap_blockedBoundary]
    set c := monomialEquiv n (ZMod 2) v
    have hc : c ∈ G.bigradedPiece (ZMod 2) j fun _ => (a : ℚ) := by
      rw [← G.mem_gradedPiece_iff_monomialEquiv_mem (ZMod 2)]
      unfold Diagram.gradedPiece at hv ⊢
      refine Finsupp.supported_mono (fun g hg => ?_) hv
      exact ⟨fun l hl => absurd hl (Finset.notMem_empty l), hg.2⟩
    have hcF : c ∈ G.alexanderFiltration (ZMod 2) fun _ => (a : ℚ) :=
      (G.mem_alexanderFiltration_iff (ZMod 2)).2 fun x e he comp =>
        (congrFun (congrArg Prod.snd
          (G.generatorDegree_eq_of_mem_bigradedPiece (ZMod 2) hc x e he)) comp).le
    have hlow : (⨆ comp : G.Component, G.alexanderFiltration (ZMod 2)
        ((fun _ => (a : ℚ)) - Pi.single comp 1)) ≤
        G.alexanderFiltration (ZMod 2) fun _ => (((a - 1 : ℤ)) : ℚ) := by
      refine iSup_le fun comp => G.alexanderFiltration_mono (ZMod 2) fun c' => ?_
      have hc' : c' = comp :=
        (G.subsingleton_component_of_forall_comp_eq hG).elim c' comp
      rw [hc', Pi.sub_apply, Pi.single_eq_same]
      push_cast
      rfl
    have h := Submodule.mem_map_of_mem (f := (Diagram.IsHatTau.varMultiples n i).mkQ)
      (hlow (G.differential_sub_gradedDifferential_mem (ZMod 2) (fun _ => 1) hcF))
    rw [map_sub, ← G.monomialEquiv_blockedBoundary (ZMod 2)] at h
    exact h

open scoped Manifold

variable {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- The associated graded homology of `Ĉ(G)` of a knot is non-zero in finitely many bidegrees
only. -/
theorem finite_setOf_nontrivial_hatPieceHomology (hG : G.Presents K) :
    {p : ℤ × ℤ | Nontrivial (GradedPieceHomology (hatGrading G i)
      (hatFiltration G i)
      ((Diagram.IsHatTau.differential G i).restrictScalars (ZMod 2)) p.1 p.2)}.Finite := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine (finite_setOf_finrank_gridHomology_ne_zero hG i (ZMod 2) (S := fun _ => 1)
    (Or.inl (by decide))).subset fun p hp => ?_
  obtain ⟨e⟩ := nonempty_hatPieceHomology_equiv_gridHomology i hG.comp_eq p.1 p.2
  have := G.finite_gridHomology (ZMod 2) (fun _ => 1) {i} p.1 fun _ => (p.2 : ℚ)
  rw [Set.mem_ofPred_eq] at hp ⊢
  have := e.symm.toEquiv.nontrivial
  exact Module.finrank_pos.ne'

end GridConcordance
