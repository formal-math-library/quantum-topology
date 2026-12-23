/-
Filtered quasi-isomorphism of the grid complexes of two marked grid diagrams, as a relation.
-/
import Canon.Grid.Filtered
import Canon.Lemmas.Grid.ComplexFiltered
import Canon.Lemmas.Grid.DifferentialSq
import Canon.Lemmas.Grid.ComplexGauge
import Canon.Lemmas.Grid.FilteredMonomial
import Canon.Lemmas.Grid.FilteredRoof
import Canon.Lemmas.Grid.RectSymmetry
import Canon.Lemmas.Homology.FilteredBasis

/-!
# Marked grid diagrams with filtered quasi-isomorphic grid complexes

`G.FilteredEquiv k G' m m' e e' S S'` is, word for word, the conclusion of the invariance
statement `Grid.Diagram.filteredQuasiIsomorphic_of_presentsAt`, for a ring of coefficients `k`:
`m i` and `m' i` are the marked columns of the component number `i` of the two diagrams, and
`e`, `e'` number the components.

## Main results

* `Grid.Diagram.isFilteredComplex_labelled`: the grid complex with its components numbered is a
  filtered complex, for signs that can serve.
* `Grid.Diagram.FilteredEquiv.refl`, `.symm`, `.trans`: the relation is an equivalence relation
  on validly marked diagrams with signs that can serve.
* `Grid.Diagram.filteredEquiv_of_gradedQuasiIso`: the criterion for a map of the free modules on
  the generators `U^m x`: a filtered map commuting or anticommuting with the counts of all empty
  rectangles, whose part preserving the Alexander gradings is bijective on the homology of the
  associated graded complexes, gives the relation.
-/

open MonomialGenerators

namespace Grid

namespace Diagram

variable {n n' n'' l : ℕ} (k : Type*) [CommRing k]

/-- The marked diagrams `(G, m, e)` and `(G', m', e')`, with the signs `S` and `S'`, have
quasi-isomorphic grid complexes: the grid complexes over `k`, with the Alexander filtrations
indexed by the numbers of the components and the variable number `i` acting as the variable of
the column `m i`, respectively `m' i`, are quasi-isomorphic as filtered chain complexes. -/
def FilteredEquiv (G : Diagram n) (G' : Diagram n') (m : Fin l → Fin n) (m' : Fin l → Fin n')
    (e : G.Component ≃ Fin l) (e' : G'.Component ≃ Fin l)
    (S : EmptyRectB n → ℤˣ) (S' : EmptyRectB n' → ℤˣ) : Prop :=
  FilteredQuasiIsomorphicAlong (k := k) (fun i : Fin l => Pi.single i (1 : ℚ)) m m'
    (fun d => (G.maslovPiece k d).toAddSubgroup)
    (fun s : Fin l → ℚ => G.alexanderFiltration k (fun c => s (e c)))
    (G.differential k S)
    (fun d => (G'.maslovPiece k d).toAddSubgroup)
    (fun s : Fin l → ℚ => G'.alexanderFiltration k (fun c => s (e' c)))
    (G'.differential k S')

variable {k}

/-- **The grid complex with numbered components is a filtered complex**: for signs that can
serve, the Maslov pieces, the Alexander filtration indexed by the numbers of the components and
the differential satisfy the laws of `Grid.IsFilteredComplex`, the variable of the column `c`
having as degree the basis vector of the number of the component of that column. -/
theorem isFilteredComplex_labelled (G : Diagram n) (e : G.Component ≃ Fin l)
    {S : EmptyRectB n → ℤˣ} (hS : IsSignFunction k S) :
    IsFilteredComplex (fun c : Fin n => Pi.single (e (G.comp c)) (1 : ℚ))
      (fun d => (G.maslovPiece k d).toAddSubgroup)
      (fun s : Fin l → ℚ => G.alexanderFiltration k (fun c => s (e c)))
      (G.differential k S) := by
  have h := G.isFilteredComplex_of_comp_eq_zero k S
    (G.differential_comp_differential_of_isSignFunction hS)
  refine ⟨fun _ => Pi.single_nonneg.2 zero_le_one, h.grade_isInternal, h.C_smul_mem_grade,
    h.X_smul_mem_grade, fun s t hst => h.level_mono _ _ fun c => hst (e c), fun i s x hx => ?_,
    ?_, fun s => h.level_le_iSup_inf_grade _, fun s x hx => h.d_mem_level _ x hx, h.d_mem_grade,
    h.d_comp_d⟩
  · have h1 := h.X_smul_mem_level i _ x hx
    have h2 : ((fun c => s (e c)) - Pi.single (G.comp i) (1 : ℚ)) =
        fun c => (s - Pi.single (e (G.comp i)) (1 : ℚ) : Fin l → ℚ) (e c) := by
      funext c
      by_cases hc : c = G.comp i
      · subst hc
        simp
      · have hc' : e c ≠ e (G.comp i) := fun h' => hc (e.injective h')
        simp [Pi.single_eq_of_ne hc, Pi.single_eq_of_ne hc']
    rw [h2] at h1
    exact h1
  · obtain ⟨s₀, hs₀⟩ := h.exists_level_eq_top
    refine ⟨fun i => s₀ (e.symm i), fun s hs => hs₀ _ fun c => ?_⟩
    have := hs (e c)
    simpa using this

variable (k) in
/-- A validly marked diagram, with signs that can serve, has a grid complex quasi-isomorphic to
itself. -/
theorem FilteredEquiv.refl (G : Diagram n) (m : Fin l → Fin n) (e : G.Component ≃ Fin l)
    (hme : ∀ i, e (G.comp (m i)) = i) {S : EmptyRectB n → ℤˣ} (hS : IsSignFunction k S) :
    G.FilteredEquiv k G m m e e S S :=
  FilteredQuasiIsomorphicAlong.of_map (G.isFilteredComplex_labelled e hS)
    (fun i => by rw [hme]) (AddMonoidHom.id _) (fun _ _ => rfl) (fun _ _ h => h)
    (fun _ _ h => h) (fun _ => rfl)
    (fun _ a _ _ ⟨b, hb, hba⟩ => ⟨b, hb, hba⟩)
    (fun _ b hb hdb => ⟨b, hb, hdb, 0, zero_mem _, by simp⟩)

/-- The relation `FilteredEquiv` is symmetric. -/
theorem FilteredEquiv.symm {G : Diagram n} {G' : Diagram n'} {m : Fin l → Fin n}
    {m' : Fin l → Fin n'} {e : G.Component ≃ Fin l} {e' : G'.Component ≃ Fin l}
    {S : EmptyRectB n → ℤˣ} {S' : EmptyRectB n' → ℤˣ} (h : G.FilteredEquiv k G' m m' e e' S S') :
    G'.FilteredEquiv k G m' m e' e S' S :=
  FilteredQuasiIsomorphicAlong.symm h

/-- The relation `FilteredEquiv` is transitive, through a validly marked diagram with signs that
can serve. -/
theorem FilteredEquiv.trans {G : Diagram n} {G' : Diagram n'} {G'' : Diagram n''}
    {m : Fin l → Fin n} {m' : Fin l → Fin n'} {m'' : Fin l → Fin n''}
    {e : G.Component ≃ Fin l} {e' : G'.Component ≃ Fin l} {e'' : G''.Component ≃ Fin l}
    {S : EmptyRectB n → ℤˣ} {S' : EmptyRectB n' → ℤˣ} {S'' : EmptyRectB n'' → ℤˣ}
    (h : G.FilteredEquiv k G' m m' e e' S S') (h' : G'.FilteredEquiv k G'' m' m'' e' e'' S' S'')
    (hme' : ∀ i, e' (G'.comp (m' i)) = i) (hS' : IsSignFunction k S') :
    G.FilteredEquiv k G'' m m'' e e'' S S'' :=
  FilteredQuasiIsomorphicAlong.trans (fun i => by rw [hme']) (G'.isFilteredComplex_labelled e' hS')
    h h'

/-- A map of the free modules on the generators `U^m x` that carries the generators of `G` into
combinations of generators of `G'` of the same Maslov grading and of labelled Alexander
multi-grading at most theirs carries the span of the generators of a Maslov grading, or of
Alexander multi-grading at most `s`, into the corresponding span. -/
private theorem map_mem_supported {G : Diagram n} {G' : Diagram n'} (e : G.Component ≃ Fin l)
    (e' : G'.Component ≃ Fin l)
    (φ : ((Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k) →ₗ[k]
      ((Equiv.Perm (Fin n') × (Fin n' → ℕ)) →₀ k))
    (hφ : ∀ g : Equiv.Perm (Fin n) × (Fin n → ℕ), φ (Finsupp.single g 1) ∈
      Finsupp.supported k k {g' | (G'.labelledDegree e' g').1 = (G.labelledDegree e g).1 ∧
        (G'.labelledDegree e' g').2 ≤ (G.labelledDegree e g).2})
    (v : (Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k) :
    (∀ d : ℤ, v ∈ Finsupp.supported k k {g | (G.generatorDegree g).1 = d} →
      φ v ∈ Finsupp.supported k k {g | (G'.generatorDegree g).1 = d}) ∧
    ∀ s : Fin l → ℚ, v ∈ Finsupp.supported k k {g | (G.labelledDegree e g).2 ≤ s} →
      φ v ∈ Finsupp.supported k k {g | (G'.labelledDegree e' g).2 ≤ s} := by
  refine ⟨fun d hd => map_mem_supported_of_forall_single φ (fun g hg => ?_) hd,
    fun s hs => map_mem_supported_of_forall_single φ (fun g hg => ?_) hs⟩
  · exact Finsupp.supported_mono (fun g' hg' => hg'.1.trans hg) (hφ g)
  · exact Finsupp.supported_mono (fun g' hg' => hg'.2.trans hg) (hφ g)

/-- The criterion `Grid.Diagram.filteredEquiv_of_gradedQuasiIso`, with an automorphism `τ` of
the grid complex of `G` that commutes with the differential up to the sign `ε` and preserves
the Maslov gradings and the levels of the Alexander filtration. -/
private theorem filteredEquiv_of_gradedQuasiIso_aux {G : Diagram n} {G' : Diagram n'}
    {m : Fin l → Fin n} {m' : Fin l → Fin n'} (e : G.Component ≃ Fin l)
    (e' : G'.Component ≃ Fin l)
    (hme : ∀ i, e (G.comp (m i)) = i)
    {S : EmptyRectB n → ℤˣ} {S' : EmptyRectB n' → ℤˣ}
    (hS : IsSignFunction k S) (hS' : IsSignFunction k S')
    (φ φ₀ : ((Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k) →ₗ[k]
      ((Equiv.Perm (Fin n') × (Fin n' → ℕ)) →₀ k)) (ε : ℤˣ)
    (τ : (Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) k) ≃ₗ[MvPolynomial (Fin n) k]
      (Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) k))
    (hτd : ∀ c, τ (G.differential k S c) = (ε : ℤ) • G.differential k S (τ c))
    (hτM : ∀ (d : ℤ) c, τ c ∈ G.maslovPiece k d ↔ c ∈ G.maslovPiece k d)
    (hτA : ∀ (s : G.Component → ℚ) c,
      τ c ∈ G.alexanderFiltration k s ↔ c ∈ G.alexanderFiltration k s)
    (hφd : φ ∘ₗ G.rectOp k S ∅ = ((ε : ℤ) : k) • (G'.rectOp k S' ∅ ∘ₗ φ))
    (hφU : ∀ i, φ ∘ₗ mulVar k (Equiv.Perm (Fin n)) (m i) =
      mulVar k (Equiv.Perm (Fin n')) (m' i) ∘ₗ φ)
    (hφ₀deg : ∀ g : Equiv.Perm (Fin n) × (Fin n → ℕ), φ₀ (Finsupp.single g 1) ∈
      Finsupp.supported k k {g' | G'.labelledDegree e' g' = G.labelledDegree e g})
    (hφdeg : ∀ g : Equiv.Perm (Fin n) × (Fin n → ℕ), (φ - φ₀) (Finsupp.single g 1) ∈
      Finsupp.supported k k {g' | (G'.labelledDegree e' g').1 = (G.labelledDegree e g).1 ∧
        (G'.labelledDegree e' g').2 < (G.labelledDegree e g).2})
    (hφ₀d : φ₀ ∘ₗ G.blockedBoundary k S ∅ = ((ε : ℤ) : k) • (G'.blockedBoundary k S' ∅ ∘ₗ φ₀))
    (hinj : ∀ c, G.blockedBoundary k S ∅ c = 0 →
      φ₀ c ∈ LinearMap.range (G'.blockedBoundary k S' ∅) →
        c ∈ LinearMap.range (G.blockedBoundary k S ∅))
    (hsurj : ∀ c', G'.blockedBoundary k S' ∅ c' = 0 →
      ∃ c, G.blockedBoundary k S ∅ c = 0 ∧
        c' - φ₀ c ∈ LinearMap.range (G'.blockedBoundary k S' ∅)) :
    G.FilteredEquiv k G' m m' e e' S S' := by
  classical
  have hεε : (ε : ℤ) * (ε : ℤ) = 1 := by
    rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
  have hεk : (((ε : ℤ) : k)) * (((ε : ℤ) : k)) = 1 := by
    rw [← Int.cast_mul, hεε, Int.cast_one]
  -- the generators of `G'` in the image of a generator of `G`
  have hφgen : ∀ g : Equiv.Perm (Fin n) × (Fin n → ℕ), φ (Finsupp.single g 1) ∈
      Finsupp.supported k k {g' | (G'.labelledDegree e' g').1 = (G.labelledDegree e g).1 ∧
        (G'.labelledDegree e' g').2 ≤ (G.labelledDegree e g).2} := fun g => by
    have h : φ (Finsupp.single g 1) = φ₀ (Finsupp.single g 1) + (φ - φ₀) (Finsupp.single g 1) := by
      rw [LinearMap.sub_apply, add_sub_cancel]
    rw [h]
    refine Submodule.add_mem _ (Finsupp.supported_mono ?_ (hφ₀deg g))
      (Finsupp.supported_mono ?_ (hφdeg g))
    · intro g' hg'
      have hg'' : G'.labelledDegree e' g' = G.labelledDegree e g := hg'
      exact ⟨congrArg Prod.fst hg'', (congrArg Prod.snd hg'').le⟩
    · intro g' hg'
      exact ⟨hg'.1, hg'.2.le⟩
  have hφ₀gen : ∀ g : Equiv.Perm (Fin n) × (Fin n → ℕ), φ₀ (Finsupp.single g 1) ∈
      Finsupp.supported k k {g' | (G'.labelledDegree e' g').1 = (G.labelledDegree e g).1 ∧
        (G'.labelledDegree e' g').2 = (G.labelledDegree e g).2} := fun g => by
    refine Finsupp.supported_mono ?_ (hφ₀deg g)
    intro g' hg'
    have hg'' : G'.labelledDegree e' g' = G.labelledDegree e g := hg'
    exact ⟨congrArg Prod.fst hg'', congrArg Prod.snd hg''⟩
  -- the levels in the two models
  have hlev : ∀ (s : Fin l → ℚ) (v : (Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k),
      monomialEquiv n k v ∈ G.alexanderFiltration k (fun c => s (e c)) ↔
        v ∈ Finsupp.supported k k {g | (G.labelledDegree e g).2 ≤ s} := fun s v => by
    rw [G.monomialEquiv_mem_alexanderFiltration_iff, G.setOf_labelledDegree_snd_le]
  have hlev' : ∀ (s : Fin l → ℚ) (v : (Equiv.Perm (Fin n') × (Fin n' → ℕ)) →₀ k),
      monomialEquiv n' k v ∈ G'.alexanderFiltration k (fun c => s (e' c)) ↔
        v ∈ Finsupp.supported k k {g | (G'.labelledDegree e' g).2 ≤ s} := fun s v => by
    rw [G'.monomialEquiv_mem_alexanderFiltration_iff, G'.setOf_labelledDegree_snd_le]
  -- the differential through the sign twist
  have hdτ : ∀ c, G.differential k S (τ c) = (ε : ℤ) • τ (G.differential k S c) := fun c => by
    rw [hτd, smul_smul, hεε, one_smul]
  have hdτs : ∀ c, G.differential k S (τ.symm c) = (ε : ℤ) • τ.symm (G.differential k S c) :=
    fun c => by
      apply τ.injective
      rw [map_zsmul, LinearEquiv.apply_symm_apply, hτd, LinearEquiv.apply_symm_apply]
  -- the abstract lemma
  have key := FilteredBasis.quasiIso_level_of_graded (k := k)
    (fun g => (G.labelledDegree e g).1) (fun g => (G.labelledDegree e g).2)
    (fun g => (G'.labelledDegree e' g).1) (fun g => (G'.labelledDegree e' g).2)
    G.finite_setOf_generatorDegree_fst_eq G'.finite_setOf_generatorDegree_fst_eq
    (G.rectOp k S ∅) (G.blockedBoundary k S ∅) (G'.rectOp k S' ∅) (G'.blockedBoundary k S' ∅)
    φ φ₀ (G.blockedBoundary_single_mem_supported e S)
    (G.rectOp_sub_blockedBoundary_single_mem e S)
    (G'.blockedBoundary_single_mem_supported e' S')
    (G'.rectOp_sub_blockedBoundary_single_mem e' S')
    hφ₀gen hφdeg (G.rectOp_comp_rectOp_of_isSignFunction hS)
    (G'.rectOp_comp_rectOp_of_isSignFunction hS')
    hεk hφd hφ₀d hinj hsurj
  -- the map of the grid complexes
  let Φ : (Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) k) →+
      (Equiv.Perm (Fin n') →₀ MvPolynomial (Fin n') k) :=
    AddMonoidHom.mk' (fun a => monomialEquiv n' k (φ ((monomialEquiv n k).symm (τ a))))
      (fun a b => by rw [map_add, map_add, map_add, map_add])
  have hΦ : ∀ a, Φ a = monomialEquiv n' k (φ ((monomialEquiv n k).symm (τ a))) := fun _ => rfl
  have hEd : ∀ c, (monomialEquiv n k).symm (G.differential k S c) =
      G.rectOp k S ∅ ((monomialEquiv n k).symm c) := fun c => by
    apply (monomialEquiv n k).injective
    rw [LinearEquiv.apply_symm_apply, G.monomialEquiv_rectOp, LinearEquiv.apply_symm_apply]
  have hEd' : ∀ c, (monomialEquiv n' k).symm (G'.differential k S' c) =
      G'.rectOp k S' ∅ ((monomialEquiv n' k).symm c) := fun c => by
    apply (monomialEquiv n' k).injective
    rw [LinearEquiv.apply_symm_apply, G'.monomialEquiv_rectOp, LinearEquiv.apply_symm_apply]
  have hφD : ∀ v, φ (G.rectOp k S ∅ v) = ((ε : ℤ) : k) • G'.rectOp k S' ∅ (φ v) := fun v =>
    LinearMap.congr_fun hφd v
  have hzk : ∀ (z : ℤ) (v : (Equiv.Perm (Fin n') × (Fin n' → ℕ)) →₀ k), z • v = (z : k) • v :=
    fun z v => (Int.cast_smul_eq_zsmul k z v).symm
  refine FilteredQuasiIsomorphicAlong.of_map (G.isFilteredComplex_labelled e hS)
    (fun i => by rw [hme]) Φ ?_ ?_ ?_ ?_ ?_ ?_
  · -- the variables
    intro p a
    rw [hΦ, hΦ, map_smul]
    generalize τ a = c
    induction p using MvPolynomial.induction_on generalizing c with
    | C a =>
      rw [MvPolynomial.rename_C, MvPolynomial.rename_C]
      have h1 : (MvPolynomial.C a : MvPolynomial (Fin n) k) • c = a • c := by
        rw [← MvPolynomial.algebraMap_eq, algebraMap_smul]
      have h2 : ∀ c' : Equiv.Perm (Fin n') →₀ MvPolynomial (Fin n') k,
          (MvPolynomial.C a : MvPolynomial (Fin n') k) • c' = a • c' := fun c' => by
        rw [← MvPolynomial.algebraMap_eq, algebraMap_smul]
      rw [h1, h2, map_smul, map_smul, map_smul]
    | add p q hp hq => rw [map_add, map_add, add_smul, add_smul, map_add, map_add, map_add, hp, hq]
    | mul_X p i hp =>
      rw [map_mul, map_mul, MvPolynomial.rename_X, MvPolynomial.rename_X, mul_smul, mul_smul, hp]
      congr 1
      have h1 : (monomialEquiv n k).symm ((MvPolynomial.X (m i) : MvPolynomial (Fin n) k) • c) =
          mulVar k (Equiv.Perm (Fin n)) (m i) ((monomialEquiv n k).symm c) := by
        apply (monomialEquiv n k).injective
        rw [LinearEquiv.apply_symm_apply, monomialEquiv_mulVar, LinearEquiv.apply_symm_apply]
      have h2 := LinearMap.congr_fun (hφU i) ((monomialEquiv n k).symm c)
      simp only [LinearMap.comp_apply] at h2
      rw [h1, h2, monomialEquiv_mulVar]
  · -- the Maslov grading
    intro d a ha
    change Φ a ∈ G'.maslovPiece k d
    have ha' : a ∈ G.maslovPiece k d := ha
    rw [hΦ, G'.monomialEquiv_mem_maslovPiece_iff]
    refine (map_mem_supported e e' φ hφgen _).1 d ?_
    rw [← G.monomialEquiv_mem_maslovPiece_iff, LinearEquiv.apply_symm_apply]
    exact (hτM d a).2 ha'
  · -- the levels
    intro s a ha
    rw [hΦ, hlev']
    refine (map_mem_supported e e' φ hφgen _).2 s ?_
    rw [← hlev, LinearEquiv.apply_symm_apply]
    exact (hτA _ a).2 ha
  · -- the differentials
    intro a
    rw [hΦ, hΦ, hτd, map_zsmul, hEd, map_zsmul, hφD, ← G'.monomialEquiv_rectOp, hzk, smul_smul,
      hεk, one_smul]
  · -- injectivity on the homology of the levels
    intro s a ha hda ⟨b, hb, hdb⟩
    have hc : (monomialEquiv n k).symm (τ a) ∈
        Finsupp.supported k k {g | (G.labelledDegree e g).2 ≤ s} := by
      rw [← hlev, LinearEquiv.apply_symm_apply]
      exact (hτA _ a).2 ha
    have hDc : G.rectOp k S ∅ ((monomialEquiv n k).symm (τ a)) = 0 := by
      rw [← hEd, hdτ, hda, map_zero, smul_zero, map_zero]
    have hc' : (monomialEquiv n' k).symm b ∈
        Finsupp.supported k k {g | (G'.labelledDegree e' g).2 ≤ s} := by
      rw [← hlev', LinearEquiv.apply_symm_apply]
      exact hb
    have hDc' : G'.rectOp k S' ∅ ((monomialEquiv n' k).symm b) =
        φ ((monomialEquiv n k).symm (τ a)) := by
      rw [← hEd', hdb, hΦ, LinearEquiv.symm_apply_apply]
    obtain ⟨a₁, ha₁, hDa₁⟩ := (key s).1 _ hc hDc ⟨_, hc', hDc'⟩
    refine ⟨(ε : ℤ) • τ.symm (monomialEquiv n k a₁), ?_, ?_⟩
    · refine Submodule.smul_of_tower_mem _ _ ?_
      rw [← hτA, LinearEquiv.apply_symm_apply, hlev]
      exact ha₁
    · rw [map_zsmul, hdτs, smul_smul, hεε, one_smul, ← G.monomialEquiv_rectOp, hDa₁,
        LinearEquiv.apply_symm_apply, LinearEquiv.symm_apply_apply]
  · -- surjectivity on the homology of the levels
    intro s b hb hdb
    have hc' : (monomialEquiv n' k).symm b ∈
        Finsupp.supported k k {g | (G'.labelledDegree e' g).2 ≤ s} := by
      rw [← hlev', LinearEquiv.apply_symm_apply]
      exact hb
    have hDc' : G'.rectOp k S' ∅ ((monomialEquiv n' k).symm b) = 0 := by
      rw [← hEd', hdb, map_zero]
    obtain ⟨c, hc, hDc, b₁, hb₁, hDb₁⟩ := (key s).2 _ hc' hDc'
    refine ⟨τ.symm (monomialEquiv n k c), ?_, ?_, monomialEquiv n' k b₁, ?_, ?_⟩
    · rw [← hτA, LinearEquiv.apply_symm_apply, hlev]
      exact hc
    · rw [hdτs, ← G.monomialEquiv_rectOp, hDc, map_zero, map_zero, smul_zero]
    · rw [hlev']
      exact hb₁
    · rw [← G'.monomialEquiv_rectOp, hDb₁, hΦ, LinearEquiv.apply_symm_apply,
        LinearEquiv.symm_apply_apply, map_sub, LinearEquiv.apply_symm_apply]

/-- **The criterion.**  Let `φ` be a linear map from the free module on the generators `U^m x`
of `G` to that of `G'` which commutes or anticommutes with the counts of all empty rectangles
and carries multiplication by the variable of the marked column `m i` to multiplication by the
variable of `m' i`.  Let `φ₀` be a linear map that preserves the labelled bidegrees, such that
`φ - φ₀` preserves the Maslov grading and strictly lowers the labelled Alexander multi-grading,
and such that `φ₀` commutes or anticommutes with the differentials of the associated graded
complexes and is bijective on their homology.  Then the two marked diagrams have
quasi-isomorphic grid complexes. -/
theorem filteredEquiv_of_gradedQuasiIso {G : Diagram n} {G' : Diagram n'} {m : Fin l → Fin n}
    {m' : Fin l → Fin n'} (e : G.Component ≃ Fin l) (e' : G'.Component ≃ Fin l)
    (hme : ∀ i, e (G.comp (m i)) = i)
    {S : EmptyRectB n → ℤˣ} {S' : EmptyRectB n' → ℤˣ}
    (hS : IsSignFunction k S) (hS' : IsSignFunction k S')
    (φ φ₀ : ((Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k) →ₗ[k]
      ((Equiv.Perm (Fin n') × (Fin n' → ℕ)) →₀ k)) (ε : ℤˣ)
    (hφd : φ ∘ₗ G.rectOp k S ∅ = ((ε : ℤ) : k) • (G'.rectOp k S' ∅ ∘ₗ φ))
    (hφU : ∀ i, φ ∘ₗ mulVar k (Equiv.Perm (Fin n)) (m i) =
      mulVar k (Equiv.Perm (Fin n')) (m' i) ∘ₗ φ)
    (hφ₀deg : ∀ g : Equiv.Perm (Fin n) × (Fin n → ℕ), φ₀ (Finsupp.single g 1) ∈
      Finsupp.supported k k {g' | G'.labelledDegree e' g' = G.labelledDegree e g})
    (hφdeg : ∀ g : Equiv.Perm (Fin n) × (Fin n → ℕ), (φ - φ₀) (Finsupp.single g 1) ∈
      Finsupp.supported k k {g' | (G'.labelledDegree e' g').1 = (G.labelledDegree e g).1 ∧
        (G'.labelledDegree e' g').2 < (G.labelledDegree e g).2})
    (hφ₀d : φ₀ ∘ₗ G.blockedBoundary k S ∅ = ((ε : ℤ) : k) • (G'.blockedBoundary k S' ∅ ∘ₗ φ₀))
    (hinj : ∀ c, G.blockedBoundary k S ∅ c = 0 →
      φ₀ c ∈ LinearMap.range (G'.blockedBoundary k S' ∅) →
        c ∈ LinearMap.range (G.blockedBoundary k S ∅))
    (hsurj : ∀ c', G'.blockedBoundary k S' ∅ c' = 0 →
      ∃ c, G.blockedBoundary k S ∅ c = 0 ∧
        c' - φ₀ c ∈ LinearMap.range (G'.blockedBoundary k S' ∅)) :
    G.FilteredEquiv k G' m m' e e' S S' := by
  rcases Int.units_eq_one_or ε with rfl | rfl
  · refine filteredEquiv_of_gradedQuasiIso_aux e e' hme hS hS' φ φ₀ 1 (LinearEquiv.refl _ _)
      (fun c => ?_) (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl) hφd hφU hφ₀deg hφdeg hφ₀d hinj hsurj
    rw [Units.val_one, one_smul]
    rfl
  · have hsign : ∀ c, signEquiv n k (fun x => Equiv.Perm.sign x) (G.differential k S c) =
        ((-1 : ℤˣ) : ℤ) • G.differential k S (signEquiv n k (fun x => Equiv.Perm.sign x) c) := by
      intro c
      have h1 := G.signEquiv_differential (k := k) (S₁ := S) (S₂ := fun r => -S r)
        (f := fun x => Equiv.Perm.sign x) (fun r => by
          rw [r.sign_tgt, mul_neg, mul_neg, neg_mul, neg_neg, Int.units_mul_self, one_mul]) c
      rw [h1, Units.val_neg, Units.val_one, neg_one_smul]
      generalize signEquiv n k (fun x => Equiv.Perm.sign x) c = c'
      induction c' using Finsupp.induction_linear with
      | zero => rw [map_zero, map_zero, neg_zero]
      | add a b ha hb => rw [map_add, map_add, ha, hb, neg_add]
      | single x p =>
        rw [G.differential_single, G.differential_single, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Units.val_neg, Int.cast_neg, neg_mul, mul_neg, Finsupp.single_neg]
    refine filteredEquiv_of_gradedQuasiIso_aux e e' hme hS hS' φ φ₀ (-1)
      (signEquiv n k (fun x => Equiv.Perm.sign x)) hsign (fun d c => ⟨fun h => ?_,
        G.signEquiv_mem_maslovPiece _⟩) (fun s c => ⟨fun h => ?_,
        G.signEquiv_mem_alexanderFiltration _⟩) hφd hφU hφ₀deg hφdeg hφ₀d hinj hsurj
    · rw [← signEquiv_signEquiv (fun x => Equiv.Perm.sign x) c]
      exact G.signEquiv_mem_maslovPiece _ h
    · rw [← signEquiv_signEquiv (fun x => Equiv.Perm.sign x) c]
      exact G.signEquiv_mem_alexanderFiltration _ h

end Diagram

end Grid
