/-
Cluster families under labelled grid moves.
-/
import Canon.Lemmas.Grid.Concordance.Saddle
import Canon.Lemmas.Grid.Concordance.Transport
import Canon.Lemmas.Grid.FilteredMoves
import Canon.Lemmas.Grid.MoveInvariantGlue

/-!
# Cluster families under grid moves

The maps of the commutations and stabilizations split off a part preserving the Alexander
multi-gradings that is a quasi-isomorphism of the associated graded complexes; so they split off
one preserving the total Alexander grading, and are quasi-isomorphisms of the levels of the total
filtration.  Cyclic permutations and the reflection in the diagonal are isomorphisms of all
levels, and a mark is moved along its component by a homotopy.  So labelled grid moves keep the
levels of the cluster, minus and weight families.

## Main results

* `Grid.Diagram.GradedQuasiIso.exists_isLevelQuasiIso`: the levels of the total filtration.
* `Grid.Diagram.hasClusterFamily_iff_of_lMoveEquiv`: labelled moves keep the cluster families.
* `Grid.isFamilyKind_hasClusterFamily`, `Grid.isFamilyKind_hasMinusFamily`,
  `Grid.isFamilyKind_hasWeightFamily`: the three kinds.
-/

open MonomialGenerators

namespace Grid

namespace Diagram

variable {n n' l : ℕ}

/-- A combination of generators with one property is one of generators with a weaker property. -/
private theorem supported_imp {B : Type*} {P Q : B → Prop} {v : B →₀ ZMod 2}
    (h : ∀ b, P b → Q b) (hv : v ∈ Finsupp.supported (ZMod 2) (ZMod 2) {b | P b}) :
    v ∈ Finsupp.supported (ZMod 2) (ZMod 2) {b | Q b} :=
  Finsupp.supported_mono (fun b hb => h b hb) hv

/-- The sum of the Alexander gradings of a generator. -/
private theorem sum_labelledDegree (G : Diagram n) (e : G.Component ≃ Fin l)
    (g : Equiv.Perm (Fin n) × (Fin n → ℕ)) :
    ∑ a, (G.labelledDegree e g).2 a = ((G.totalAlexander g.1 - ∑ i, (g.2 i : ℤ) : ℤ) : ℚ) := by
  classical
  unfold labelledDegree
  rw [e.symm.sum_comp (fun c => (G.generatorDegree g).2 c)]
  simp only [generatorDegree, Finset.sum_sub_distrib]
  push_cast
  rw [G.totalAlexander_cast, ← Finset.sum_fiberwise Finset.univ G.comp fun i => (g.2 i : ℚ)]
  rfl

/-- The levels of the total filtration on the generators `U^m x`. -/
private theorem monomialEquiv_mem_totalLevel (G : Diagram n) (e : G.Component ≃ Fin l) (K : ℤ)
    (v : (Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ ZMod 2) :
    monomialEquiv n (ZMod 2) v ∈ G.totalLevel K ↔ v ∈ Finsupp.supported (ZMod 2) (ZMod 2)
      {g | (fun _ : Unit => ∑ a, (G.labelledDegree e g).2 a) ≤ fun _ => (K : ℚ)} := by
  rw [G.mem_totalLevel_iff, Finsupp.mem_supported]
  constructor
  · rintro h ⟨x, m⟩ hg _
    have hm : Finsupp.equivFunOnFinite.symm m ∈ (monomialEquiv n (ZMod 2) v x).support := by
      rw [MvPolynomial.mem_support_iff, coeff_monomialEquiv]
      exact Finsupp.mem_support_iff.1 hg
    rw [sum_labelledDegree, Int.cast_le]
    exact h x _ hm
  · intro h x m hm
    have hg : (x, ⇑m) ∈ v.support := by
      rw [Finsupp.mem_support_iff, ← coeff_monomialEquiv]
      exact MvPolynomial.mem_support_iff.1 hm
    have h' := h hg ()
    rw [sum_labelledDegree, Int.cast_le] at h'
    exact h'

/-- The part of degree `e + 1` of a chain with a boundary of degree `e` has the same boundary. -/
private theorem map_filter_eq {B : Type*} (M : B → ℤ) {D : (B →₀ ZMod 2) →ₗ[ZMod 2] (B →₀ ZMod 2)}
    (hD : ∀ b, D (Finsupp.single b 1) ∈
      Finsupp.supported (ZMod 2) (ZMod 2) {b' | M b' = M b - 1})
    {e : ℤ} {a c : B →₀ ZMod 2} (hc : c ∈ Finsupp.supported (ZMod 2) (ZMod 2) {b | M b = e})
    (h : D a = c) : D (a.filter fun b => M b = e + 1) = c := by
  classical
  have h1 : D (a.filter fun b => M b = e + 1) ∈
      Finsupp.supported (ZMod 2) (ZMod 2) {b | M b = e} := by
    refine FilteredBasis.map_mem_supported D (T := {b | M b = e + 1}) (fun b hb =>
      supported_imp (fun b' hb' => ?_) (hD b)) ?_
    · have h1 : M b' = M b - 1 := hb'
      have h2 : M b = e + 1 := hb
      change M b' = e
      omega
    · rw [Finsupp.mem_supported']
      exact fun b hb => Finsupp.filter_apply_neg _ _ hb
  have h2 : D (a.filter fun b => ¬ M b = e + 1) ∈
      Finsupp.supported (ZMod 2) (ZMod 2) {b | M b ≠ e} := by
    refine FilteredBasis.map_mem_supported D (T := {b | M b ≠ e + 1}) (fun b hb =>
      supported_imp (fun b' hb' => ?_) (hD b)) ?_
    · have h1 : M b' = M b - 1 := hb'
      have h2 : M b ≠ e + 1 := hb
      change M b' ≠ e
      omega
    · rw [Finsupp.mem_supported']
      exact fun b hb => Finsupp.filter_apply_neg _ _ hb
  have hsum : c - D (a.filter fun b => M b = e + 1) = D (a.filter fun b => ¬ M b = e + 1) := by
    rw [sub_eq_iff_eq_add', ← map_add, Finsupp.filter_add_filter_not, h]
  exact (sub_eq_zero.1 (FilteredBasis.eq_zero_of_mem_supported_of_mem_supported
    (T := {b | M b = e}) (T' := {b | M b ≠ e})
    (fun b hb hb' => hb' hb) (sub_mem hc h1) (hsum ▸ h2))).symm

/-- A strictly smaller multi-degree has a strictly smaller sum. -/
private theorem sum_lt_sum {a b : Fin l → ℚ} (h : a < b) :
    (fun _ : Unit => ∑ i, a i) < fun _ => ∑ i, b i := by
  obtain ⟨hle, i, hi⟩ := Pi.lt_def.1 h
  have h1 := Finset.sum_lt_sum (fun j _ => hle j) ⟨i, Finset.mem_univ i, hi⟩
  exact Pi.lt_def.2 ⟨fun _ => h1.le, (), h1⟩

/-- A graded quasi-isomorphism gives a quasi-isomorphism of the levels of the total
filtration. -/
theorem GradedQuasiIso.exists_isLevelQuasiIso {G : Diagram n} {G' : Diagram n'}
    {m : Fin l → Fin n} {m' : Fin l → Fin n'} {e : G.Component ≃ Fin l}
    {e' : G'.Component ≃ Fin l} {S : EmptyRectB n → ℤˣ} {S' : EmptyRectB n' → ℤˣ}
    (h : G.GradedQuasiIso (ZMod 2) G' m m' e e' S S') :
    ∃ f, IsLevelQuasiIso G G' m m' f := by
  classical
  obtain ⟨φ, φ₀, ε, hd, hU, h₀, hlt, hd₀, hinj, hsurj⟩ := h
  rw [intCast_units_eq_one_of_two_eq_zero (rfl : (2 : ZMod 2) = 0)] at hd hd₀
  have hS : IsSignFunction (ZMod 2) S := isSignFunction_of_two_eq_zero rfl S
  have hS' : IsSignFunction (ZMod 2) S' := isSignFunction_of_two_eq_zero rfl S'
  let E := monomialEquiv n (ZMod 2)
  let E' := monomialEquiv n' (ZMod 2)
  let M := fun g => (G.labelledDegree e g).1
  let M' := fun g => (G'.labelledDegree e' g).1
  let T := fun g (_ : Unit) => ∑ a, (G.labelledDegree e g).2 a
  let T' := fun g (_ : Unit) => ∑ a, (G'.labelledDegree e' g).2 a
  have hφ₀ : ∀ g, φ₀ (Finsupp.single g 1) ∈
      Finsupp.supported (ZMod 2) (ZMod 2) {g' | M' g' = M g ∧ T' g' = T g} := fun g => by
    refine supported_imp (fun g' hg' => ?_) (h₀ g)
    have hg'' : G'.labelledDegree e' g' = G.labelledDegree e g := hg'
    exact ⟨congrArg Prod.fst hg'', funext fun _ => by simp only [T, T', hg'']⟩
  have hφ : ∀ g, (φ - φ₀) (Finsupp.single g 1) ∈
      Finsupp.supported (ZMod 2) (ZMod 2) {g' | M' g' = M g ∧ T' g' < T g} := fun g =>
    supported_imp (fun g' hg' => ⟨hg'.1, sum_lt_sum hg'.2⟩) (hlt g)
  have key := fun K : ℤ => FilteredBasis.quasiIso_level_of_graded (k := ZMod 2) M T M' T'
    G.finite_setOf_generatorDegree_fst_eq G'.finite_setOf_generatorDegree_fst_eq
    (G.rectOp (ZMod 2) S ∅) (G.blockedBoundary (ZMod 2) S ∅)
    (G'.rectOp (ZMod 2) S' ∅) (G'.blockedBoundary (ZMod 2) S' ∅) φ φ₀
    (fun g => supported_imp
      (fun g' hg' => ⟨hg'.1, funext fun _ => by simp only [T, hg'.2]⟩)
      (G.blockedBoundary_single_mem_supported e S g))
    (fun g => supported_imp (fun g' hg' => ⟨hg'.1, sum_lt_sum hg'.2⟩)
      (G.rectOp_sub_blockedBoundary_single_mem e S g))
    (fun g => supported_imp
      (fun g' hg' => ⟨hg'.1, funext fun _ => by simp only [T', hg'.2]⟩)
      (G'.blockedBoundary_single_mem_supported e' S' g))
    (fun g => supported_imp (fun g' hg' => ⟨hg'.1, sum_lt_sum hg'.2⟩)
      (G'.rectOp_sub_blockedBoundary_single_mem e' S' g))
    hφ₀ hφ (G.rectOp_comp_rectOp_of_isSignFunction hS)
    (G'.rectOp_comp_rectOp_of_isSignFunction hS') (one_mul 1) hd hd₀ hinj hsurj fun _ => (K : ℚ)
  have hDM : ∀ g, G.rectOp (ZMod 2) S ∅ (Finsupp.single g 1) ∈
      Finsupp.supported (ZMod 2) (ZMod 2) {g' | M g' = M g - 1} := fun g => by
    rw [← sub_add_cancel (G.rectOp (ZMod 2) S ∅) (G.blockedBoundary (ZMod 2) S ∅),
      LinearMap.add_apply]
    exact add_mem (supported_imp (fun g' hg' => hg'.1)
      (G.rectOp_sub_blockedBoundary_single_mem e S g)) (supported_imp
      (fun g' hg' => hg'.1) (G.blockedBoundary_single_mem_supported e S g))
  have hDM' : ∀ g, G'.rectOp (ZMod 2) S' ∅ (Finsupp.single g 1) ∈
      Finsupp.supported (ZMod 2) (ZMod 2) {g' | M' g' = M' g - 1} := fun g => by
    rw [← sub_add_cancel (G'.rectOp (ZMod 2) S' ∅) (G'.blockedBoundary (ZMod 2) S' ∅),
      LinearMap.add_apply]
    exact add_mem (supported_imp (fun g' hg' => hg'.1)
      (G'.rectOp_sub_blockedBoundary_single_mem e' S' g)) (supported_imp
      (fun g' hg' => hg'.1) (G'.blockedBoundary_single_mem_supported e' S' g))
  have hφT : ∀ g, φ (Finsupp.single g 1) ∈
      Finsupp.supported (ZMod 2) (ZMod 2) {g' | M' g' = M g ∧ T' g' ≤ T g} := fun g => by
    rw [← sub_add_cancel φ φ₀, LinearMap.add_apply]
    exact add_mem (supported_imp (fun g' hg' => ⟨hg'.1, hg'.2.le⟩) (hφ g))
      (supported_imp (fun g' hg' => ⟨hg'.1, hg'.2.le⟩) (hφ₀ g))
  let f := ((E'.toLinearMap ∘ₗ φ) ∘ₗ E.symm.toLinearMap).toAddMonoidHom
  have hf : ∀ v, f (E v) = E' (φ v) := fun v => congrArg (E' ∘ φ) (E.symm_apply_apply v)
  have hDE : ∀ v, G.differential (ZMod 2) (fun _ => 1) (E v) =
      E (G.rectOp (ZMod 2) S ∅ v) := fun v => by
    rw [G.monomialEquiv_rectOp, G.differential_eq_of_two_eq_zero rfl S fun _ => 1]
  have hDE' : ∀ v, G'.differential (ZMod 2) (fun _ => 1) (E' v) =
      E' (G'.rectOp (ZMod 2) S' ∅ v) := fun v => by
    rw [G'.monomialEquiv_rectOp, G'.differential_eq_of_two_eq_zero rfl S' fun _ => 1]
  refine ⟨f, ⟨fun t v => ?_, fun v => ?_, fun d v hv => ?_, fun K v hv => ?_,
    fun K d a ha had hda hb => ?_, fun K d b hb hbd hdb => ?_⟩⟩
  · obtain ⟨v, rfl⟩ := E.surjective v
    rw [← monomialEquiv_mulVar, hf, hf, ← monomialEquiv_mulVar]
    exact congrArg E' (LinearMap.congr_fun (hU t) v)
  · obtain ⟨v, rfl⟩ := E.surjective v
    rw [hDE, hf, hf, hDE']
    have h1 := LinearMap.congr_fun hd v
    rw [one_smul] at h1
    exact congrArg E' h1
  · obtain ⟨v, rfl⟩ := E.surjective v
    rw [hf, G'.monomialEquiv_mem_maslovPiece_iff]
    rw [G.monomialEquiv_mem_maslovPiece_iff] at hv
    exact map_mem_supported_of_forall_single φ
      (fun g hg => supported_imp (fun g' hg' => hg'.1.trans hg) (hφT g)) hv
  · obtain ⟨v, rfl⟩ := E.surjective v
    rw [hf, G'.monomialEquiv_mem_totalLevel e']
    rw [G.monomialEquiv_mem_totalLevel e] at hv
    exact map_mem_supported_of_forall_single φ
      (fun g hg => supported_imp (fun g' hg' => hg'.2.trans hg) (hφT g)) hv
  · obtain ⟨a, rfl⟩ := E.surjective a
    obtain ⟨b, hb, -, hdb⟩ := hb
    obtain ⟨b, rfl⟩ := E'.surjective b
    rw [hDE', hf] at hdb
    rw [hDE, LinearEquiv.map_eq_zero_iff] at hda
    obtain ⟨c, hc, hdc⟩ := (key K).1 a ((G.monomialEquiv_mem_totalLevel e K a).1 ha) hda
      ⟨b, (G'.monomialEquiv_mem_totalLevel e' K b).1 hb, E'.injective hdb⟩
    refine ⟨E (c.filter fun g => M g = d + 1), (G.monomialEquiv_mem_totalLevel e K _).2 ?_,
      (G.monomialEquiv_mem_maslovPiece_iff _ _).2 ?_, ?_⟩
    · rw [Finsupp.mem_supported']
      intro g hg
      rw [Finsupp.filter_apply]
      split_ifs
      · exact (Finsupp.mem_supported' _ c).1 hc g hg
      · rfl
    · rw [Finsupp.mem_supported']
      exact fun g hg => Finsupp.filter_apply_neg _ _ hg
    · rw [hDE, map_filter_eq M hDM ((G.monomialEquiv_mem_maslovPiece_iff _ _).1 had) hdc]
  · obtain ⟨b, rfl⟩ := E'.surjective b
    rw [hDE', LinearEquiv.map_eq_zero_iff] at hdb
    obtain ⟨c, hc, hdc, c', hc', hdc'⟩ :=
      (key K).2 b ((G'.monomialEquiv_mem_totalLevel e' K b).1 hb) hdb
    have hbM := (G'.monomialEquiv_mem_maslovPiece_iff _ _).1 hbd
    have hcd : c.filter (fun g => M g = d) ∈
        Finsupp.supported (ZMod 2) (ZMod 2) {g | M g = d} := by
      rw [Finsupp.mem_supported']
      exact fun g hg => Finsupp.filter_apply_neg _ _ hg
    -- the part of degree `d` of the preimage is a cycle
    have hdc₀ : G.rectOp (ZMod 2) S ∅ (c.filter fun g => M g = d) = 0 := by
      have h0 : (0 : (Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ ZMod 2) ∈
          Finsupp.supported (ZMod 2) (ZMod 2) {g | M g = d - 1} := zero_mem _
      simpa using map_filter_eq M hDM h0 hdc
    -- and its image differs from `b` by a boundary
    have hbd₁ : G'.rectOp (ZMod 2) S' ∅ (c'.filter fun g => M' g = d + 1) =
        φ (c.filter fun g => M g = d) - b := by
      have hrest : φ (c.filter fun g => ¬ M g = d) ∈
          Finsupp.supported (ZMod 2) (ZMod 2) {g | M' g ≠ d} := by
        refine map_mem_supported_of_forall_single φ (T := {g | M g ≠ d}) (fun g hg =>
          supported_imp (fun g' hg' => ?_) (hφT g)) ?_
        · exact fun h => hg (hg'.1.symm.trans h)
        · rw [Finsupp.mem_supported']
          exact fun g hg => Finsupp.filter_apply_neg _ _ hg
      have hmain : φ (c.filter fun g => M g = d) - b ∈
          Finsupp.supported (ZMod 2) (ZMod 2) {g | M' g = d} :=
        sub_mem (map_mem_supported_of_forall_single φ (fun g hg =>
          supported_imp (fun g' hg' => hg'.1.trans hg) (hφT g)) hcd) hbM
      have hout : G'.rectOp (ZMod 2) S' ∅ (c'.filter fun g => ¬ M' g = d + 1) ∈
          Finsupp.supported (ZMod 2) (ZMod 2) {g | M' g ≠ d} := by
        refine FilteredBasis.map_mem_supported _ (T := {g | M' g ≠ d + 1}) (fun g hg =>
          supported_imp (fun g' hg' => ?_) (hDM' g)) ?_
        · have h1 : M' g' = M' g - 1 := hg'
          have h2 : M' g ≠ d + 1 := hg
          change M' g' ≠ d
          omega
        · rw [Finsupp.mem_supported']
          exact fun g hg => Finsupp.filter_apply_neg _ _ hg
      have hin : G'.rectOp (ZMod 2) S' ∅ (c'.filter fun g => M' g = d + 1) ∈
          Finsupp.supported (ZMod 2) (ZMod 2) {g | M' g = d} := by
        refine FilteredBasis.map_mem_supported _ (T := {g | M' g = d + 1}) (fun g hg =>
          supported_imp (fun g' hg' => ?_) (hDM' g)) ?_
        · have h1 : M' g' = M' g - 1 := hg'
          have h2 : M' g = d + 1 := hg
          change M' g' = d
          omega
        · rw [Finsupp.mem_supported']
          exact fun g hg => Finsupp.filter_apply_neg _ _ hg
      refine sub_eq_zero.1 (FilteredBasis.eq_zero_of_mem_supported_of_mem_supported
        (T := {g | M' g = d}) (T' := {g | M' g ≠ d}) (fun g hg hg' => hg' hg)
        (sub_mem hin hmain) ?_)
      have heq : G'.rectOp (ZMod 2) S' ∅ (c'.filter fun g => M' g = d + 1) -
          (φ (c.filter fun g => M g = d) - b) = φ (c.filter fun g => ¬ M g = d) -
            G'.rectOp (ZMod 2) S' ∅ (c'.filter fun g => ¬ M' g = d + 1) := by
        have h1 := hdc'
        rw [← Finsupp.filter_add_filter_not c' (fun g => M' g = d + 1),
          ← Finsupp.filter_add_filter_not c (fun g => M g = d), map_add, map_add] at h1
        linear_combination (norm := abel) h1
      rw [heq]
      exact sub_mem hrest hout
    refine ⟨E (c.filter fun g => M g = d), (G.monomialEquiv_mem_totalLevel e K _).2 ?_,
      (G.monomialEquiv_mem_maslovPiece_iff _ _).2 hcd, by rw [hDE, hdc₀, map_zero],
      E' (c'.filter fun g => M' g = d + 1), (G'.monomialEquiv_mem_totalLevel e' K _).2 ?_,
      (G'.monomialEquiv_mem_maslovPiece_iff _ _).2 ?_, ?_⟩
    · rw [Finsupp.mem_supported']
      intro g hg
      rw [Finsupp.filter_apply]
      split_ifs
      · exact (Finsupp.mem_supported' _ c).1 hc g hg
      · rfl
    · rw [Finsupp.mem_supported']
      intro g hg
      rw [Finsupp.filter_apply]
      split_ifs
      · exact (Finsupp.mem_supported' _ c').1 hc' g hg
      · rfl
    · rw [Finsupp.mem_supported']
      exact fun g hg => Finsupp.filter_apply_neg _ _ hg
    · rw [hDE', hbd₁, hf, map_sub]

/-- An isomorphism of the grid complexes that matches the marks, the Maslov pieces and the levels
is a quasi-isomorphism of the levels. -/
private theorem isLevelQuasiIso_of_equiv {G : Diagram n} {G' : Diagram n'} {m : Fin l → Fin n}
    {m' : Fin l → Fin n'}
    (Φ : (Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2)) ≃ₗ[ZMod 2]
      (Equiv.Perm (Fin n') →₀ MvPolynomial (Fin n') (ZMod 2)))
    (hX : ∀ t v, Φ ((MvPolynomial.X (m t) : MvPolynomial (Fin n) (ZMod 2)) • v) =
      (MvPolynomial.X (m' t) : MvPolynomial (Fin n') (ZMod 2)) • Φ v)
    (hd : ∀ v, Φ (G.differential (ZMod 2) (fun _ => 1) v) =
      G'.differential (ZMod 2) (fun _ => 1) (Φ v))
    (hM : ∀ d v, Φ v ∈ G'.maslovPiece (ZMod 2) d ↔ v ∈ G.maslovPiece (ZMod 2) d)
    (hT : ∀ K v, Φ v ∈ G'.totalLevel K ↔ v ∈ G.totalLevel K) :
    IsLevelQuasiIso G G' m m' Φ.toLinearMap.toAddMonoidHom where
  map_X_smul := hX
  map_differential := hd
  map_maslovPiece d v := (hM d v).2
  map_totalLevel K v := (hT K v).2
  exists_boundary := by
    rintro K d a - - - ⟨b, hb, hbd, hdb⟩
    refine ⟨Φ.symm b, (hT _ _).1 (by rwa [Φ.apply_symm_apply]),
      (hM _ _).1 (by rwa [Φ.apply_symm_apply]), Φ.injective ?_⟩
    rw [hd, Φ.apply_symm_apply]
    exact hdb
  exists_preimage := by
    intro K d b hb hbd hdb
    refine ⟨Φ.symm b, (hT _ _).1 (by rwa [Φ.apply_symm_apply]),
      (hM _ _).1 (by rwa [Φ.apply_symm_apply]), Φ.injective ?_, 0, zero_mem _, zero_mem _, ?_⟩
    · rw [hd, Φ.apply_symm_apply, hdb, map_zero]
    · rw [map_zero]
      exact (sub_eq_zero.2 (Φ.apply_symm_apply b)).symm

/-- An additive map that matches the levels of the multi-filtrations carries the total levels
into the total levels. -/
private theorem map_totalLevel {G : Diagram n} {G' : Diagram n'} (e : G.Component ≃ Fin l)
    (e' : G'.Component ≃ Fin l)
    (f : (Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2)) →ₗ[ZMod 2]
      (Equiv.Perm (Fin n') →₀ MvPolynomial (Fin n') (ZMod 2)))
    (hA : ∀ (s : Fin l → ℚ) v, v ∈ G.alexanderFiltration (ZMod 2) (fun c => s (e c)) →
      f v ∈ G'.alexanderFiltration (ZMod 2) (fun c => s (e' c)))
    {K : ℤ} {v : Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2)}
    (hv : v ∈ G.totalLevel K) : f v ∈ G'.totalLevel K := by
  obtain ⟨w, rfl⟩ := (monomialEquiv n (ZMod 2)).surjective v
  obtain ⟨z, hz⟩ : ∃ z, monomialEquiv n' (ZMod 2) z = f (monomialEquiv n (ZMod 2) w) :=
    (monomialEquiv n' (ZMod 2)).surjective _
  rw [G.monomialEquiv_mem_totalLevel e] at hv
  rw [← hz, G'.monomialEquiv_mem_totalLevel e']
  have h := map_mem_supported_of_forall_single
    (((monomialEquiv n' (ZMod 2)).symm.toLinearMap ∘ₗ f) ∘ₗ (monomialEquiv n (ZMod 2)).toLinearMap)
    (T' := {g | (fun _ : Unit => ∑ a, (G'.labelledDegree e' g).2 a) ≤ fun _ => (K : ℚ)})
    (fun g hg => ?_) hv
  · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, ← hz,
      LinearEquiv.symm_apply_apply] at h
    exact h
  have h1 := hA (G.labelledDegree e g).2 (monomialEquiv n (ZMod 2) (Finsupp.single g 1)) (by
    rw [G.monomialEquiv_mem_alexanderFiltration_iff, ← G.setOf_labelledDegree_snd_le]
    exact Finsupp.single_mem_supported _ _ (le_refl (G.labelledDegree e g).2))
  rw [← (monomialEquiv n' (ZMod 2)).apply_symm_apply (f _),
    G'.monomialEquiv_mem_alexanderFiltration_iff, ← G'.setOf_labelledDegree_snd_le] at h1
  refine supported_imp (fun g' hg' _ => ?_) h1
  exact (Finset.sum_le_sum fun a _ => hg' a).trans (hg ())

/-- The multi-filtrations determine the total levels. -/
private theorem totalLevel_iff {G : Diagram n} {G' : Diagram n'} (e : G.Component ≃ Fin l)
    (e' : G'.Component ≃ Fin l)
    (Φ : (Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2)) ≃ₗ[ZMod 2]
      (Equiv.Perm (Fin n') →₀ MvPolynomial (Fin n') (ZMod 2)))
    (hA : ∀ (s : Fin l → ℚ) v, Φ v ∈ G'.alexanderFiltration (ZMod 2) (fun c => s (e' c)) ↔
      v ∈ G.alexanderFiltration (ZMod 2) (fun c => s (e c))) (K : ℤ)
    (v : Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2)) :
    Φ v ∈ G'.totalLevel K ↔ v ∈ G.totalLevel K := by
  refine ⟨fun h => ?_, map_totalLevel e e' Φ.toLinearMap fun s w => (hA s w).2⟩
  have h1 := map_totalLevel e' e Φ.symm.toLinearMap
    (fun s w hw => (hA s _).1 (by rwa [LinearEquiv.coe_coe, Φ.apply_symm_apply])) h
  rwa [LinearEquiv.coe_coe, Φ.symm_apply_apply] at h1

/-- Negating the variables does nothing over the field with two elements. -/
private theorem negVars_zmod_two (p : MvPolynomial (Fin n) (ZMod 2)) :
    negVars (Fin n) (ZMod 2) p = p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, hp, hq]
  | mul_X p i hp => rw [map_mul, hp, negVars_X, CharTwo.neg_eq]

variable {P : ∀ {n l : ℕ}, Diagram n → (Fin l → Fin n) → (Fin l → ℕ) → ℤ → Prop}

variable (P) in
/-- Two marked diagrams have the property in common for all clusters and levels. -/
private def SameFamilies {n n' l : ℕ} (G : Diagram n) (G' : Diagram n') (m : Fin l → Fin n)
    (m' : Fin l → Fin n') : Prop :=
  ∀ cl L, P G m cl L ↔ P G' m' cl L

variable (P) in
/-- Quasi-isomorphisms of the levels do not change the property. -/
private def IsQuasiIsoInvariant : Prop :=
  ∀ ⦃n n' l : ℕ⦄ ⦃G : Diagram n⦄ ⦃G' : Diagram n'⦄ ⦃m : Fin l → Fin n⦄ ⦃m' : Fin l → Fin n'⦄
    ⦃f : (Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2)) →+
      (Equiv.Perm (Fin n') →₀ MvPolynomial (Fin n') (ZMod 2))⦄,
    IsLevelQuasiIso G G' m m' f → 2 ≤ n → 2 ≤ n' → SameFamilies P G G' m m'

variable (P) in
/-- A change of a mark along its component keeps the property. -/
private def IsMarkInvariant : Prop :=
  ∀ ⦃n l : ℕ⦄ ⦃G : Diagram n⦄ ⦃m m' : Fin l → Fin n⦄ ⦃cl : Fin l → ℕ⦄ ⦃L : ℤ⦄
    ⦃Φ : (Finset (Fin l) → Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2)) →
      Finset (Fin l) → Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2)⦄,
    IsFamilyMap G G m m' cl cl 0 Φ → P G m cl L → P G m' cl L

/-- Having the property in common is symmetric. -/
private theorem SameFamilies.symm {G : Diagram n} {G' : Diagram n'} {m : Fin l → Fin n}
    {m' : Fin l → Fin n'} (h : SameFamilies P G G' m m') : SameFamilies P G' G m' m :=
  fun cl L => (h cl L).symm

/-- Having the property in common is transitive. -/
private theorem SameFamilies.trans {n'' : ℕ} {G : Diagram n} {G' : Diagram n'} {G'' : Diagram n''}
    {m : Fin l → Fin n} {m' : Fin l → Fin n'} {m'' : Fin l → Fin n''}
    (h : SameFamilies P G G' m m') (h' : SameFamilies P G' G'' m' m'') :
    SameFamilies P G G'' m m'' :=
  fun cl L => (h cl L).trans (h' cl L)

/-- A diagram and its transpose have the same families. -/
private theorem sameFamilies_transpose (hq : IsQuasiIsoInvariant P) (G : Diagram n)
    (m : Fin l → Fin n)
    (e : G.Component ≃ Fin l) (eT : G.transpose.Component ≃ Fin l)
    (heT : ∀ c, eT (G.transpose.comp (G.O c)) = e (G.comp c)) :
    SameFamilies P G G.transpose m (G.O ∘ m) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain ⟨O, X, hOX⟩ := G
    have h1 : (⟨O, X, hOX⟩ : Diagram 0).transpose = ⟨O, X, hOX⟩ := by
      unfold transpose
      congr 1 <;> exact Subsingleton.elim _ _
    rw [h1, show (O : Fin 0 → Fin 0) ∘ m = m from funext fun t => (m t).elim0]
    exact fun _ _ => Iff.rfl
  have h2 := G.two_le_of_column ⟨0, hn⟩
  obtain ⟨A⟩ := nonempty_signAssignment n
  obtain ⟨Φ, hsmul, hd, hM, hA⟩ :=
    exists_linearEquiv_of_inv (ZMod 2) (G := G) (G' := G.transpose) rfl rfl A A
  refine hq (isLevelQuasiIso_of_equiv Φ (fun t v => ?_) (fun v => ?_)
    hM (totalLevel_iff e eT Φ fun s v => hA _ _ (fun i => ?_) v)) h2 h2
  · rw [hsmul, negVars_zmod_two, MvPolynomial.rename_X]
    rfl
  · rw [G.differential_eq_of_two_eq_zero rfl (fun _ => 1) A.sign,
      G.transpose.differential_eq_of_two_eq_zero rfl (fun _ => 1) A.sign, hd]
  · rw [heT]

/-- A marking may be replaced by another one that marks the same components. -/
private theorem sameFamilies_of_comp_eq (hm : IsMarkInvariant P) {G : Diagram n}
    {m m₂ : Fin l → Fin n} (hc : ∀ i, G.comp (m i) = G.comp (m₂ i)) :
    SameFamilies P G G m m₂ := by
  have key : ∀ (T : Finset (Fin l)) (μ μ₂ : Fin l → Fin n), (∀ i, G.comp (μ i) = G.comp (μ₂ i)) →
      ∀ cl L, P G μ cl L → P G (T.piecewise μ₂ μ) cl L := by
    intro T μ μ₂ hμ cl L h
    induction T using Finset.induction_on with
    | empty => simpa [Finset.piecewise_empty] using h
    | insert i₀ T hi ih =>
      rw [Finset.piecewise_insert]
      obtain ⟨Φ, hΦ⟩ := exists_familyMap_change_mark (G := G) (m := T.piecewise μ₂ μ) (cl := cl)
        i₀ (q := μ₂ i₀) (by rw [Finset.piecewise_eq_of_notMem _ _ _ hi, hμ])
      exact hm hΦ ih
  intro cl L
  have h1 := key Finset.univ m m₂ hc cl L
  have h2 := key Finset.univ m₂ m (fun i => (hc i).symm) cl L
  simp only [Finset.piecewise_univ] at h1 h2
  exact ⟨h1, h2⟩

/-- Having the families of all clusters and levels in common is invariant under the grid
moves. -/
private theorem isMoveInvariant_sameFamilies (hm : IsMarkInvariant P)
    (hq : IsQuasiIsoInvariant P) : IsMoveInvariant (l := l) (ZMod 2)
    (fun G G' m m' _ _ _ _ => SameFamilies P G G' m m') where
  symm h := h.symm
  trans h h' _ _ := h.trans h'
  of_isSignFunction _ _ _ _ _ _ _ _ _ _ := Iff.rfl
  of_comp_eq G m m₂ e hme hme₂ _ _ :=
    sameFamilies_of_comp_eq hm fun i => e.injective ((hme i).trans (hme₂ i).symm)
  of_transpose {_ _ G G' m m'} e e' eT eT' heT heT' _ _ _ _ _ _ _ _ _ _ h :=
    ((sameFamilies_transpose hq G m e eT heT).trans h).trans
      (sameFamilies_transpose hq G' m' e' eT' heT').symm
  of_finCycle {n G G'} a b hO hX m e e' hee' _ _ _ _ _ := by
    have h2 := G.two_le_of_column a
    obtain ⟨A⟩ := nonempty_signAssignment n
    obtain ⟨Φ, hsmul, hd, -, hM, hA, -⟩ := exists_linearEquiv_of_finCycle (ZMod 2) hO hX A A
    refine hq (isLevelQuasiIso_of_equiv Φ (fun t v => ?_)
      (fun v => ?_) hM (totalLevel_iff e e' Φ fun s v => hA _ _ (fun i => ?_) v)) h2 h2
    · rw [hsmul, MvPolynomial.rename_X]
      rfl
    · rw [G.differential_eq_of_two_eq_zero rfl (fun _ => 1) A.sign,
        G'.differential_eq_of_two_eq_zero rfl (fun _ => 1) A.sign, hd]
    · rw [hee']
  of_swap {n G G' i j} hij harc hO hX m e e' hee' _ _ _ _ _ := by
    obtain ⟨f, hf⟩ := (gradedQuasiIso_of_swap (k := ZMod 2) (m := m) hij harc hO hX e e' hee'
      (isSignFunction_of_two_eq_zero rfl fun _ => 1)).exists_isLevelQuasiIso
    exact hq hf (G.two_le_of_column i) (G.two_le_of_column i)
  of_stabilizationX {n G G' j p rO rX} hr hc hO hX hOp hXp m e e' hee' _ _ _ _ _ := by
    have h : G.StabX G' j p rO rX := StabX.of_exists_column hr hc hO hX hOp hXp
    obtain ⟨T, T', hTT', hT₁, hT₂⟩ :=
      exists_signAssignment_isSignRestriction_three n (G.X.symm j).succ j.succ
    have h2 := G.two_le_of_column j
    rcases h.gradedQuasiIso (k := ZMod 2) (m := m) e e' hee' (T'.isSignFunction (ZMod 2)) hTT'
      hT₁ hT₂ with hg | hg <;> obtain ⟨f, hf⟩ := hg.exists_isLevelQuasiIso
    · exact (hq hf (Nat.le_succ_of_le h2) h2).symm
    · exact hq hf h2 (Nat.le_succ_of_le h2)

/-- Labelled moves carry a valid labelling to a valid labelling. -/
private theorem LMoveEquiv.exists_equiv {G : Diagram n} {G' : Diagram n'} {lab : Fin n → Fin l}
    {lab' : Fin n' → Fin l} (h : G.LMoveEquiv lab G' lab') (e : G.Component ≃ Fin l)
    (he : ∀ c, e (G.comp c) = lab c) :
    ∃ e' : G'.Component ≃ Fin l, ∀ c, e' (G'.comp c) = lab' c := by
  have key : ∀ a b : (k : ℕ) × Diagram k × (Fin k → Fin l), Relation.ReflTransGen (LMove l) a b →
      (∃ u : a.2.1.Component ≃ Fin l, ∀ c, u (a.2.1.comp c) = a.2.2 c) →
      ∃ u : b.2.1.Component ≃ Fin l, ∀ c, u (b.2.1.comp c) = b.2.2 c := by
    intro a b hab ha
    induction hab with
    | refl => exact ha
    | tail _ hbc ih =>
      obtain ⟨u, hu⟩ := ih
      exact hbc.exists_equiv u hu
  exact key ⟨n, G, lab⟩ ⟨n', G', lab'⟩ h ⟨e, he⟩

/-- Labelled grid moves keep a property of this kind. -/
private theorem sameFamilies_of_lMoveEquiv (hmark : IsMarkInvariant P)
    (hq : IsQuasiIsoInvariant P) {n n'' l : ℕ} {G : Diagram n} {G'' : Diagram n''}
    {lab : Fin n → Fin l} {lab'' : Fin n'' → Fin l} (h : G.LMoveEquiv lab G'' lab'')
    (e : G.Component ≃ Fin l) (he : ∀ c, e (G.comp c) = lab c)
    {m : Fin l → Fin n} (hm : ∀ i, lab (m i) = i)
    {m'' : Fin l → Fin n''} (hm'' : ∀ i, lab'' (m'' i) = i) : SameFamilies P G G'' m m'' := by
  obtain ⟨e'', he''⟩ := h.exists_equiv e he
  exact (isMoveInvariant_sameFamilies hmark hq).of_lMoveEquiv h e he e'' he'' m hm m'' hm''
    (isSignFunction_of_two_eq_zero rfl fun _ => 1) (isSignFunction_of_two_eq_zero rfl fun _ => 1)

/-- **Labelled grid moves keep the cluster families**, for all markings by columns of the labels
`0, …, l - 1`, all clusters and all levels. -/
theorem hasClusterFamily_iff_of_lMoveEquiv {n n'' l : ℕ} {G : Diagram n} {G'' : Diagram n''}
    {lab : Fin n → Fin l} {lab'' : Fin n'' → Fin l} (h : G.LMoveEquiv lab G'' lab'')
    (e : G.Component ≃ Fin l) (he : ∀ c, e (G.comp c) = lab c)
    {m : Fin l → Fin n} (hm : ∀ i, lab (m i) = i)
    {m'' : Fin l → Fin n''} (hm'' : ∀ i, lab'' (m'' i) = i) (cl : Fin l → ℕ) (L : ℤ) :
    G.HasClusterFamily m cl L ↔ G''.HasClusterFamily m'' cl L :=
  sameFamilies_of_lMoveEquiv (P := @HasClusterFamily) (fun _ _ _ _ _ _ _ _ hΦ hF =>
    by simpa using hΦ.hasClusterFamily hF)
    (fun _ _ _ _ _ _ _ _ hf hn hn' cl L => hf.hasClusterFamily_iff hn hn' cl L) h e he hm hm'' cl L

end Diagram

/-- A property carried by maps of families and kept by quasi-isomorphisms of the levels is of
the kind of having a family. -/
theorem IsFamilyKind.of_levelQuasiIso
    {P : ∀ {n l : ℕ}, Diagram n → (Fin l → Fin n) → (Fin l → ℕ) → ℤ → Prop}
    (hmap : ∀ {n n' l l' : ℕ} {G : Diagram n} {G' : Diagram n'} {m : Fin l → Fin n}
      {m' : Fin l' → Fin n'} {cl : Fin l → ℕ} {cl' : Fin l' → ℕ} {δ L : ℤ}
      {Φ : (Finset (Fin l) → Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2)) →
        Finset (Fin l') → Equiv.Perm (Fin n') →₀ MvPolynomial (Fin n') (ZMod 2)},
      Diagram.IsFamilyMap G G' m m' cl cl' δ Φ → P G m cl L → P G' m' cl' (L + δ))
    (hqi : ∀ {n n' l : ℕ} {G : Diagram n} {G' : Diagram n'} {m : Fin l → Fin n}
      {m' : Fin l → Fin n'} {f : (Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2)) →+
        (Equiv.Perm (Fin n') →₀ MvPolynomial (Fin n') (ZMod 2))},
      Diagram.IsLevelQuasiIso G G' m m' f → 2 ≤ n → 2 ≤ n' →
        ∀ cl L, P G m cl L ↔ P G' m' cl L) :
    IsFamilyKind P where
  map := hmap
  lMove h e he _ hm _ hm' cl L :=
    Diagram.sameFamilies_of_lMoveEquiv (P := P)
      (fun _ _ _ _ _ _ _ _ hΦ hF => by simpa using hmap hΦ hF)
      (fun _ _ _ _ _ _ _ _ hf => hqi hf)
      h e he hm hm' cl L

/-- Having a cluster family is a property of the kind of having a family. -/
theorem isFamilyKind_hasClusterFamily : IsFamilyKind @Diagram.HasClusterFamily :=
  .of_levelQuasiIso (fun h hF => h.hasClusterFamily hF)
    fun hf hn hn' cl L => hf.hasClusterFamily_iff hn hn' cl L

/-- Having a minus family is a property of the kind of having a family. -/
theorem isFamilyKind_hasMinusFamily : IsFamilyKind @Diagram.HasMinusFamily :=
  .of_levelQuasiIso (fun h hF => h.hasMinusFamily hF)
    fun hf hn hn' cl L => hf.hasMinusFamily_iff hn hn' cl L

/-- Having a weight family of increasing offsets is a property of the kind of having a family. -/
theorem isFamilyKind_hasWeightFamily (p : ℕ) {j : ℕ → ℤ} (hj : ∀ k, j k + 1 ≤ j (k + 1)) :
    IsFamilyKind fun {_n _l} G m cl L => Diagram.HasWeightFamily G m cl p j L :=
  .of_levelQuasiIso (fun h hF => h.hasWeightFamily hF)
    fun hf hn hn' cl L => hf.hasWeightFamily_iff hn hn' hj cl L

end Grid
