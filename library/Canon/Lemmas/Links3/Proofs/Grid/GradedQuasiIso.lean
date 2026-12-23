import Canon.Grid.Filtered
import Canon.Lemmas.Grid.GradedQuasiIso
import Canon.Lemmas.Links3.Proofs.Grid.GradedLevels

/-!
# Graded quasi-isomorphisms of grid complexes

`Grid.Diagram.IsGradedQuasiIso` speaks of a map `φ` of the free modules on the generators `U^m x` of
two grid diagrams and of its part `φ₀` that preserves the bidegrees.  It says that `φ` is a filtered
quasi-isomorphism of the grid complexes in the sense of `Grid.IsFilteredQuasiIso`, where
the second differential carries a sign.  `Grid.Diagram.GradedQuasiIso` says that the grid complexes
have a filtered quasi-isomorphism.

## Main results

* `Published3.Links.GradedQuasiIso.isGradedQuasiIso_iff`
* `Published3.Links.GradedQuasiIso.gradedQuasiIso_iff`
-/

open Finsupp Grid Grid.Diagram MonomialGenerators

namespace Published3.Links.GradedQuasiIso

variable {n n' l : ℕ} {k : Type*} [CommRing k]

/-- The module of the grid complex of size `n` as a module over `k[U_1, …, U_l]`, where the variable
number `i` acts as the variable of the column `m i`. -/
abbrev Chains (k : Type*) [CommRing k] {n l : ℕ} (m : Fin l → Fin n) : Type _ :=
  Renamed m (Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) k)

/-- The elements of the grid complex as combinations of the generators `U^m x`. -/
noncomputable def generators (m : Fin l → Fin n) :
    ((Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k) ≃+ Chains k m :=
  (monomialEquiv n k).toAddEquiv

variable {G : Diagram n} {G' : Diagram n'} {m : Fin l → Fin n} {m' : Fin l → Fin n'}
  {e : G.Component ≃ Fin l} {e' : G'.Component ≃ Fin l} {S : EmptyRectB n → ℤˣ}
  {S' : EmptyRectB n' → ℤˣ}

variable (k) in
/-- The pieces of the grid complex of `G` for the Maslov grading. -/
noncomputable abbrev pieces (G : Diagram n) (m : Fin l → Fin n) (d : ℤ) :
    AddSubgroup (Chains k m) :=
  (G.maslovPiece k d).toAddSubgroup

variable (k) in
/-- The levels of the Alexander filtration of the grid complex of `G`, whose components are numbered
by `e`. -/
noncomputable abbrev levels (G : Diagram n) (m : Fin l → Fin n) (e : G.Component ≃ Fin l)
    (s : Fin l → ℚ) : Submodule (MvPolynomial (Fin l) k) (Chains k m) :=
  Renamed.level k m (G.alexanderFiltration k fun c => s (e c))

variable (k) in
/-- The differential of the grid complex of `G`. -/
noncomputable abbrev boundary (G : Diagram n) (m : Fin l → Fin n) (S : EmptyRectB n → ℤˣ) :
    Chains k m →ₗ[MvPolynomial (Fin l) k] Chains k m :=
  Renamed.map k m (G.differential k S)

/-- The levels of the Alexander filtration in terms of the generators. -/
theorem generators_mem_level (G : Diagram n) (m : Fin l → Fin n) (e : G.Component ≃ Fin l)
    (s : Fin l → ℚ) (v : (Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k) :
    generators m v ∈ Renamed.level k m (G.alexanderFiltration k fun c => s (e c)) ↔
      v ∈ supported k k {g | (G.labelledDegree e g).2 ≤ s} := by
  rw [G.setOf_labelledDegree_snd_le]
  exact G.monomialEquiv_mem_alexanderFiltration_iff _ _

/-- The pieces of one Maslov grading in terms of the generators. -/
theorem generators_mem_piece (G : Diagram n) (m : Fin l → Fin n) (e : G.Component ≃ Fin l) (d : ℤ)
    (v : (Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k) :
    generators m v ∈ ((G.maslovPiece k d).toAddSubgroup : AddSubgroup (Chains k m)) ↔
      v ∈ supported k k {g | (G.labelledDegree e g).1 = d} :=
  G.monomialEquiv_mem_maslovPiece_iff _ _

/-- The differential in terms of the generators. -/
theorem map_differential_generators (G : Diagram n) (m : Fin l → Fin n) (S : EmptyRectB n → ℤˣ)
    (v : (Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k) :
    Renamed.map k m (G.differential k S) (generators m v) = generators m (G.rectOp k S ∅ v) :=
  (G.monomialEquiv_rectOp S v).symm

/-- The variable number `i` acts on the generators as the variable of the column `m i`. -/
theorem X_smul_generators (m : Fin l → Fin n) (i : Fin l)
    (v : (Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k) :
    (MvPolynomial.X i : MvPolynomial (Fin l) k) • generators m v =
      generators m (mulVar k (Equiv.Perm (Fin n)) (m i) v) := by
  have h := monomialEquiv_mulVar (k := k) (m i) v
  rw [← MvPolynomial.rename_X (R := k) m] at h
  exact h.symm

/-- A constant acts on the generators by scalar multiplication. -/
theorem C_smul_generators (m : Fin l → Fin n) (r : k)
    (v : (Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k) :
    (MvPolynomial.C r : MvPolynomial (Fin l) k) • generators m v = generators m (r • v) := by
  have h := (monomialEquiv n k).map_smul r v
  have h' : (MvPolynomial.C r : MvPolynomial (Fin n) k) • monomialEquiv n k v =
      r • monomialEquiv n k v := by
    rw [← MvPolynomial.algebraMap_eq, algebraMap_smul]
  rw [← h', ← MvPolynomial.rename_C (R := k) m] at h
  exact h.symm

/-- A map of the generators is linear over the polynomial ring exactly when it carries the marked
variables to each other. -/
theorem exists_linearMap_iff (φ : ((Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k) →ₗ[k]
      ((Equiv.Perm (Fin n') × (Fin n' → ℕ)) →₀ k)) :
    (∃ ψ : Chains k m →ₗ[MvPolynomial (Fin l) k] Chains k m',
        ∀ v, ψ (generators m v) = generators m' (φ v)) ↔
      ∀ i, φ ∘ₗ mulVar k (Equiv.Perm (Fin n)) (m i) =
        mulVar k (Equiv.Perm (Fin n')) (m' i) ∘ₗ φ := by
  constructor
  · rintro ⟨ψ, hψ⟩ i
    refine LinearMap.ext fun v => (generators (l := l) m').injective ?_
    have h := ψ.map_smul (MvPolynomial.X i) (generators m v)
    rwa [X_smul_generators, hψ, hψ, X_smul_generators] at h
  · intro h
    refine ⟨{ toFun := fun a => generators m' (φ ((generators m).symm a))
              map_add' := fun a b => by rw [map_add, map_add, map_add]
              map_smul' := fun p a => ?_ }, fun v => ?_⟩
    · obtain ⟨v, rfl⟩ := (generators m).surjective a
      rw [RingHom.id_apply]
      induction p using MvPolynomial.induction_on generalizing v with
      | C r =>
        rw [C_smul_generators, AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply, map_smul,
          C_smul_generators]
      | add p q hp hq => rw [add_smul, map_add, map_add, map_add, hp, hq, add_smul]
      | mul_X p i hp =>
        rw [mul_smul, X_smul_generators, hp, mul_smul, AddEquiv.symm_apply_apply,
          AddEquiv.symm_apply_apply, X_smul_generators]
        exact congrArg (fun w => p • generators m' w) (LinearMap.congr_fun (h i) v)
    · exact congrArg (fun w => generators m' (φ w)) ((generators m).symm_apply_apply v)

/-- Filtered quasi-isomorphisms of the grid complexes in terms of the generators. -/
theorem isFilteredQuasiIso_iff (φ : ((Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k) →ₗ[k]
      ((Equiv.Perm (Fin n') × (Fin n' → ℕ)) →₀ k)) (ε : ℤˣ)
    {ψ : Chains k m →ₗ[MvPolynomial (Fin l) k] Chains k m'}
    (hψ : ∀ v, ψ (generators m v) = generators m' (φ v)) :
    Grid.IsFilteredQuasiIso (pieces k G m) (levels k G m e) (boundary k G m S)
        (pieces k G' m') (levels k G' m' e') ((ε : ℤ) • boundary k G' m' S') ψ ↔
      (∀ d, ∀ v ∈ supported k k {g | (G.labelledDegree e g).1 = d},
        φ v ∈ supported k k {g | (G'.labelledDegree e' g).1 = d}) ∧
      (∀ s, ∀ v ∈ supported k k {g | (G.labelledDegree e g).2 ≤ s},
        φ v ∈ supported k k {g | (G'.labelledDegree e' g).2 ≤ s}) ∧
      φ ∘ₗ G.rectOp k S ∅ = ((ε : ℤ) : k) • (G'.rectOp k S' ∅ ∘ₗ φ) ∧
      ∀ s, (∀ c ∈ supported k k {g | (G.labelledDegree e g).2 ≤ s}, G.rectOp k S ∅ c = 0 →
        (∃ c' ∈ supported k k {g | (G'.labelledDegree e' g).2 ≤ s}, G'.rectOp k S' ∅ c' = φ c) →
          ∃ a ∈ supported k k {g | (G.labelledDegree e g).2 ≤ s}, G.rectOp k S ∅ a = c) ∧
        ∀ c' ∈ supported k k {g | (G'.labelledDegree e' g).2 ≤ s}, G'.rectOp k S' ∅ c' = 0 →
          ∃ c ∈ supported k k {g | (G.labelledDegree e g).2 ≤ s}, G.rectOp k S ∅ c = 0 ∧
            ∃ b' ∈ supported k k {g | (G'.labelledDegree e' g).2 ≤ s},
              G'.rectOp k S' ∅ b' = φ c - c' := by
  have hε : ((ε : ℤ) : k) * ((ε : ℤ) : k) = 1 := by
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
  have hdB : ∀ w, ((ε : ℤ) • Renamed.map k m' (G'.differential k S')) (generators m' w) =
      generators m' (((ε : ℤ) : k) • G'.rectOp k S' ∅ w) := fun w => by
    rw [LinearMap.smul_apply, map_differential_generators, ← map_zsmul, Int.cast_smul_eq_zsmul]
  have h0 : ∀ w : (Equiv.Perm (Fin n') × (Fin n' → ℕ)) →₀ k, ((ε : ℤ) : k) • w = 0 ↔ w = 0 :=
    fun w => ⟨fun h => by rw [← one_smul k w, ← hε, mul_smul, h, smul_zero], fun h => by
      rw [h, smul_zero]⟩
  have hex : ∀ (s : Fin l → ℚ) (u : (Equiv.Perm (Fin n') × (Fin n' → ℕ)) →₀ k),
      (∃ b ∈ Renamed.level k m' (G'.alexanderFiltration k fun c => s (e' c)),
        ((ε : ℤ) • Renamed.map k m' (G'.differential k S')) b = generators m' u) ↔
      ∃ c' ∈ supported k k {g | (G'.labelledDegree e' g).2 ≤ s}, G'.rectOp k S' ∅ c' = u := by
    refine fun s u => ⟨fun ⟨b, hb, hdb⟩ => ?_, fun ⟨w, hw, hdw⟩ => ⟨generators m'
      (((ε : ℤ) : k) • w), (generators_mem_level G' m' e' s _).2 (Submodule.smul_mem _ _ hw), ?_⟩⟩
    · obtain ⟨w, rfl⟩ := (generators m').surjective b
      rw [hdB, (generators m').injective.eq_iff] at hdb
      exact ⟨((ε : ℤ) : k) • w, Submodule.smul_mem _ _ ((generators_mem_level G' m' e' s w).1 hb),
        by rw [map_smul, hdb]⟩
    · rw [hdB, (G'.rectOp k S' ∅).map_smul, smul_smul, hε, one_smul, hdw]
  refine and_congr ?_ (and_congr ?_ (and_congr ?_ (forall_congr' fun s => and_congr ?_ ?_)))
  · refine forall_congr' fun d => (generators m).surjective.forall.trans (forall_congr' fun v => ?_)
    rw [hψ]
    exact imp_congr (generators_mem_piece G m e d v) (generators_mem_piece G' m' e' d _)
  · refine forall_congr' fun s => (generators m).surjective.forall.trans (forall_congr' fun v => ?_)
    rw [hψ]
    exact imp_congr (generators_mem_level G m e s v) (generators_mem_level G' m' e' s _)
  · rw [LinearMap.ext_iff]
    refine (generators m).surjective.forall.trans (forall_congr' fun v => ?_)
    rw [map_differential_generators, hψ, hψ, hdB]
    exact (generators m').injective.eq_iff
  · refine (generators m).surjective.forall.trans (forall_congr' fun v => ?_)
    rw [map_differential_generators, hψ, map_eq_zero_iff _ (generators m).injective]
    refine imp_congr (generators_mem_level G m e s v) (imp_congr_right fun _ =>
      imp_congr (hex s _) ((generators m).surjective.exists.trans (exists_congr fun w => and_congr
        (generators_mem_level G m e s w) ?_)))
    rw [map_differential_generators, (generators m).injective.eq_iff]
  · refine (generators m').surjective.forall.trans (forall_congr' fun v => ?_)
    rw [hdB, map_eq_zero_iff _ (generators m').injective, h0]
    refine imp_congr (generators_mem_level G' m' e' s v) (imp_congr_right fun _ =>
      (generators m).surjective.exists.trans (exists_congr fun w => and_congr
        (generators_mem_level G m e s w) (and_congr ?_ ?_)))
    · rw [map_differential_generators, map_eq_zero_iff _ (generators m).injective]
    · rw [hψ, ← map_sub]
      exact hex s _

/-- The map `φ` of the generators `U^m x` and a map `φ₀` are a graded quasi-isomorphism exactly when
`φ₀` is the part of `φ` that preserves the bidegrees and `φ` is a filtered quasi-isomorphism of the
grid complexes. -/
theorem isGradedQuasiIso_iff (hS : IsSignFunction k S) (hS' : IsSignFunction k S')
    (φ φ₀ : ((Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k) →ₗ[k]
      ((Equiv.Perm (Fin n') × (Fin n' → ℕ)) →₀ k)) (ε : ℤˣ) :
    G.IsGradedQuasiIso k G' m m' e e' S S' φ φ₀ ε ↔
      (∀ g, φ₀ (single g 1) =
        (φ (single g 1)).filter fun g' => G'.labelledDegree e' g' = G.labelledDegree e g) ∧
      ∃ ψ : Chains k m →ₗ[MvPolynomial (Fin l) k] Chains k m',
        (∀ v, ψ (generators m v) = generators m' (φ v)) ∧
          Grid.IsFilteredQuasiIso (pieces k G m) (levels k G m e) (boundary k G m S)
            (pieces k G' m') (levels k G' m' e') ((ε : ℤ) • boundary k G' m' S') ψ := by
  have hε : ((ε : ℤ) : k) * ((ε : ℤ) : k) = 1 := by
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
  have hdd := G.rectOp_comp_rectOp_of_isSignFunction hS
  have hdd' := G'.rectOp_comp_rectOp_of_isSignFunction hS'
  constructor
  · rintro ⟨hd, hU, h₀, hlt, hd₀, hinj, hsurj⟩
    have hφ : ∀ g, φ (single g 1) = φ₀ (single g 1) + (φ - φ₀) (single g 1) := fun g => by
      rw [LinearMap.sub_apply, add_sub_cancel]
    refine ⟨fun g => ?_, ?_⟩
    · rw [hφ, filter_add, (filter_eq_self_iff _ _).2, (filter_eq_zero_iff _ _).2, add_zero]
      · intro g' hg'
        exact (mem_supported' k _).1 (hlt g) g' fun h => (hg' ▸ h.2).ne rfl
      · exact fun g' hg' => (mem_supported k _).1 (h₀ g) (mem_support_iff.2 hg')
    · obtain ⟨ψ, hψ⟩ := (exists_linearMap_iff φ).2 hU
      refine ⟨ψ, hψ, (isFilteredQuasiIso_iff φ ε hψ).2 ⟨fun d v hv => GradedLevels.apply_mem hv φ
        fun g hg => ?_, fun s v hv => GradedLevels.apply_mem hv φ fun g hg => ?_, hd, ?_⟩⟩
      · rw [hφ]
        exact add_mem (GradedLevels.mono (h₀ g) fun g' h => (congrArg Prod.fst h).trans hg)
          (GradedLevels.mono (hlt g) fun g' h => h.1.trans hg)
      · rw [hφ]
        exact add_mem (GradedLevels.mono (h₀ g) fun g' h => (congrArg Prod.snd h).le.trans hg)
          (GradedLevels.mono (hlt g) fun g' h => h.2.le.trans hg)
      · exact FilteredBasis.quasiIso_level_of_graded (fun g => (G.labelledDegree e g).1)
          (fun g => (G.labelledDegree e g).2) (fun g => (G'.labelledDegree e' g).1)
          (fun g => (G'.labelledDegree e' g).2) G.finite_setOf_generatorDegree_fst_eq
          G'.finite_setOf_generatorDegree_fst_eq _ _ _ _ φ φ₀
          (G.blockedBoundary_single_mem_supported e S)
          (G.rectOp_sub_blockedBoundary_single_mem e S)
          (G'.blockedBoundary_single_mem_supported e' S')
          (G'.rectOp_sub_blockedBoundary_single_mem e' S')
          (fun g => GradedLevels.mono (h₀ g) fun g' h => Prod.ext_iff.1 h) hlt hdd hdd' hε hd hd₀
          hinj hsurj
  · rintro ⟨h₀, ψ, hψ, h⟩
    obtain ⟨hM, hA, hd, hlev⟩ := (isFilteredQuasiIso_iff φ ε hψ).1 h
    have h₀' : ∀ g, φ₀ (single g 1) ∈
        supported k k {g' | G'.labelledDegree e' g' = G.labelledDegree e g} := fun g => by
      rw [h₀]
      exact GradedLevels.filter_mem _ _
    have hφA : ∀ g, φ (single g 1) ∈
        supported k k {g' | (G'.labelledDegree e' g').2 ≤ (G.labelledDegree e g).2} := fun g =>
      hA _ _ (single_mem_supported k 1 (le_refl (G.labelledDegree e g).2))
    have hlt : ∀ g, (φ - φ₀) (single g 1) ∈
        supported k k {g' | (G'.labelledDegree e' g').1 = (G.labelledDegree e g).1 ∧
          (G'.labelledDegree e' g').2 < (G.labelledDegree e g).2} := fun g => by
      rw [LinearMap.sub_apply, h₀, mem_supported']
      intro g' hg'
      rw [sub_apply, filter_apply]
      split_ifs with h
      · exact sub_self _
      · rw [sub_zero]
        by_contra hne
        have h1 := (mem_supported k _).1 (hM _ _ (single_mem_supported k 1 rfl))
          (mem_support_iff.2 hne)
        have h2 := (mem_supported k _).1 (hφA g) (mem_support_iff.2 hne)
        exact hg' ⟨h1, lt_of_le_of_ne h2 fun h3 => h (Prod.ext h1 h3)⟩
    have hd₀ : φ₀ ∘ₗ G.blockedBoundary k S ∅ =
        ((ε : ℤ) : k) • (G'.blockedBoundary k S' ∅ ∘ₗ φ₀) := by
      refine lhom_ext' fun g => LinearMap.ext_ring (sub_eq_zero.1 ?_)
      simp only [LinearMap.comp_apply, LinearMap.smul_apply, lsingle_apply]
      obtain ⟨a, ha⟩ : ∃ a, a = (G.labelledDegree e g).2 := ⟨_, rfl⟩
      have hD₀ := G.blockedBoundary_single_mem_supported (k := k) e S g
      have hD := G.rectOp_sub_blockedBoundary_single_mem (k := k) e S g
      refine FilteredBasis.eq_zero_of_mem_supported_of_mem_supported
        (T := {g' | (G'.labelledDegree e' g').2 = a}) (T' := {g' | (G'.labelledDegree e' g').2 < a})
        (fun b hb hb' => (ne_of_lt hb') hb) (sub_mem ?_ (Submodule.smul_mem _ _ ?_)) ?_
      · exact GradedLevels.apply_mem hD₀ φ₀ fun b hb => GradedLevels.mono (h₀' b) fun b' hb' =>
          (congrArg Prod.snd hb').trans (hb.2.trans ha.symm)
      · exact GradedLevels.apply_mem (h₀' g) _ fun b hb => GradedLevels.mono
          (G'.blockedBoundary_single_mem_supported e' S' b) fun b' hb' =>
            hb'.2.trans ((congrArg Prod.snd hb).trans ha.symm)
      · have h1 := LinearMap.congr_fun hd (single g 1)
        simp only [LinearMap.comp_apply, LinearMap.smul_apply] at h1
        have h2 : φ₀ (G.blockedBoundary k S ∅ (single g 1)) -
            ((ε : ℤ) : k) • G'.blockedBoundary k S' ∅ (φ₀ (single g 1)) =
            ((ε : ℤ) : k) • (G'.blockedBoundary k S' ∅ ((φ - φ₀) (single g 1)) +
              (G'.rectOp k S' ∅ - G'.blockedBoundary k S' ∅) (φ (single g 1))) -
            ((φ - φ₀) (G.blockedBoundary k S ∅ (single g 1)) +
              φ ((G.rectOp k S ∅ - G.blockedBoundary k S ∅) (single g 1))) := by
          simp only [LinearMap.sub_apply, map_sub, smul_add, smul_sub, h1]
          abel
        rw [h2]
        refine sub_mem (Submodule.smul_mem _ _ (add_mem ?_ ?_)) (add_mem ?_ ?_)
        · exact GradedLevels.apply_mem (hlt g) _ fun b hb => GradedLevels.mono
            (G'.blockedBoundary_single_mem_supported e' S' b) fun b' hb' =>
              (hb'.2.trans_lt hb.2).trans_eq ha.symm
        · exact GradedLevels.apply_mem (hφA g) _ fun b hb => GradedLevels.mono
            (G'.rectOp_sub_blockedBoundary_single_mem e' S' b) fun b' hb' =>
              (hb'.2.trans_le hb).trans_eq ha.symm
        · exact GradedLevels.apply_mem hD₀ _ fun b hb => GradedLevels.mono (hlt b) fun b' hb' =>
            hb'.2.trans_eq (hb.2.trans ha.symm)
        · exact GradedLevels.apply_mem hD _ fun b hb => GradedLevels.mono (hφA b) fun b' hb' =>
            (LE.le.trans_lt hb' hb.2).trans_eq ha.symm
    obtain ⟨hinj, hsurj⟩ := GradedLevels.graded_of_quasiIso_level
      (fun g => (G.labelledDegree e g).2) (fun g => (G'.labelledDegree e' g).2) _ _ _ _ φ φ₀
      (fun g => GradedLevels.mono (G.blockedBoundary_single_mem_supported e S g) fun _ h => h.2)
      (fun g => GradedLevels.mono (G.rectOp_sub_blockedBoundary_single_mem e S g) fun _ h => h.2)
      (fun g => GradedLevels.mono (G'.blockedBoundary_single_mem_supported e' S' g) fun _ h => h.2)
      (fun g => GradedLevels.mono (G'.rectOp_sub_blockedBoundary_single_mem e' S' g) fun _ h => h.2)
      (fun g => GradedLevels.mono (h₀' g) fun _ h => congrArg Prod.snd h)
      (fun g => GradedLevels.mono (hlt g) fun _ h => h.2) hdd hdd' hε hd hlev
    exact ⟨hd, (exists_linearMap_iff φ).1 ⟨ψ, hψ⟩, h₀', hlt, hd₀, hinj, hsurj⟩

/-- The change of the signs of the states anticommutes with the differential. -/
theorem signEquiv_differential (G : Diagram n) (S : EmptyRectB n → ℤˣ)
    (c : Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) k) :
    signEquiv n k (fun x => Equiv.Perm.sign x) (G.differential k S c) =
      -G.differential k S (signEquiv n k (fun x => Equiv.Perm.sign x) c) := by
  rw [G.signEquiv_differential (k := k) (S₁ := S) (S₂ := fun r => -S r)
    (f := fun x => Equiv.Perm.sign x) fun r => by
      rw [r.sign_tgt, mul_neg, mul_neg, neg_mul, neg_neg, Int.units_mul_self, one_mul]]
  generalize signEquiv n k (fun x => Equiv.Perm.sign x) c = c'
  induction c' using Finsupp.induction_linear with
  | zero => rw [map_zero, map_zero, neg_zero]
  | add a b ha hb => rw [map_add, map_add, ha, hb, neg_add]
  | single x p =>
    rw [G.differential_single, G.differential_single, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Units.val_neg, Int.cast_neg, neg_mul, mul_neg, Finsupp.single_neg]

/-- A filtered quasi-isomorphism that anticommutes with the differentials gives one that commutes
with them. -/
theorem exists_isFilteredQuasiIso {ε : ℤˣ} {ψ : Chains k m →ₗ[MvPolynomial (Fin l) k] Chains k m'}
    (h : Grid.IsFilteredQuasiIso (pieces k G m) (levels k G m e) (boundary k G m S)
      (pieces k G' m') (levels k G' m' e') ((ε : ℤ) • boundary k G' m' S') ψ) :
    ∃ ψ : Chains k m →ₗ[MvPolynomial (Fin l) k] Chains k m',
      Grid.IsFilteredQuasiIso (pieces k G m) (levels k G m e) (boundary k G m S)
        (pieces k G' m') (levels k G' m' e') (boundary k G' m' S') ψ := by
  rcases Int.units_eq_one_or ε with rfl | rfl
  · rw [Units.val_one, one_smul] at h
    exact ⟨ψ, h⟩
  let τ : Chains k m →ₗ[MvPolynomial (Fin l) k] Chains k m :=
    Renamed.map k m (signEquiv n k fun x => Equiv.Perm.sign x).toLinearMap
  have hττ : ∀ a, τ (τ a) = a := fun a => signEquiv_signEquiv (k := k) _ (Renamed.out k m a)
  have hτd : ∀ a, τ (Renamed.map k m (G.differential k S) a) =
      -Renamed.map k m (G.differential k S) (τ a) := fun a =>
    signEquiv_differential G S (Renamed.out k m a)
  have hτA : ∀ (s : Fin l → ℚ) a,
      a ∈ Renamed.level k m (G.alexanderFiltration k fun c => s (e c)) →
        τ a ∈ Renamed.level k m (G.alexanderFiltration k fun c => s (e c)) := fun s a ha =>
    G.signEquiv_mem_alexanderFiltration _ ha
  obtain ⟨hM, hA, hd, hlev⟩ := h
  simp only [Units.val_neg, Units.val_one, neg_smul, one_smul, LinearMap.neg_apply] at hd hlev
  have hτ0 : ∀ a, Renamed.map k m (G.differential k S) a = 0 →
      Renamed.map k m (G.differential k S) (τ a) = 0 := fun a ha => by
    rw [← neg_eq_zero, ← hτd, ha, map_zero]
  refine ⟨ψ ∘ₗ τ, fun d a ha => hM d _ (G.signEquiv_mem_maslovPiece _ ha),
    fun s a ha => hA s _ (hτA s a ha), fun a => ?_, fun s => ⟨fun a ha hda ⟨b, hb, hdb⟩ => ?_,
      fun b hb hdb => ?_⟩⟩
  · rw [LinearMap.comp_apply, hτd, map_neg, hd, neg_neg]
    rfl
  · obtain ⟨a₁, ha₁, hda₁⟩ := (hlev s).1 (τ a) (hτA s a ha) (hτ0 a hda)
      ⟨-b, neg_mem hb, by rw [map_neg, neg_neg]; exact hdb⟩
    exact ⟨-τ a₁, neg_mem (hτA s a₁ ha₁), by rw [map_neg, ← hτd, hda₁, hττ]⟩
  · obtain ⟨a, ha, hda, b', hb', hdb'⟩ := (hlev s).2 b hb (by rw [hdb, neg_zero])
    refine ⟨τ a, hτA s a ha, hτ0 a hda, -b', neg_mem hb', ?_⟩
    rw [map_neg, hdb', LinearMap.comp_apply, hττ]

/-- The grid complexes of two marked diagrams have a graded quasi-isomorphism exactly when they have
a filtered quasi-isomorphism. -/
theorem gradedQuasiIso_iff (hS : IsSignFunction k S) (hS' : IsSignFunction k S') :
    G.GradedQuasiIso k G' m m' e e' S S' ↔
      ∃ ψ : Chains k m →ₗ[MvPolynomial (Fin l) k] Chains k m',
        Grid.IsFilteredQuasiIso (pieces k G m) (levels k G m e) (boundary k G m S)
          (pieces k G' m') (levels k G' m' e') (boundary k G' m' S') ψ := by
  constructor
  · rintro ⟨φ, φ₀, ε, h⟩
    obtain ⟨-, ψ, -, h⟩ := (isGradedQuasiIso_iff hS hS' φ φ₀ ε).1 h
    exact exists_isFilteredQuasiIso h
  · rintro ⟨ψ, h⟩
    let φ : ((Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k) →ₗ[k]
        ((Equiv.Perm (Fin n') × (Fin n' → ℕ)) →₀ k) :=
      { toFun := fun v => (generators m').symm (ψ (generators m v))
        map_add' := fun v w => by rw [map_add, map_add, map_add]
        map_smul' := fun r v => by
          rw [← C_smul_generators, map_smul, RingHom.id_apply, AddEquiv.symm_apply_eq,
            ← C_smul_generators, AddEquiv.apply_symm_apply] }
    refine ⟨φ, linearCombination k fun g => (φ (single g 1)).filter fun g' =>
      G'.labelledDegree e' g' = G.labelledDegree e g, 1, (isGradedQuasiIso_iff hS hS' φ _ 1).2
        ⟨fun g => by rw [linearCombination_single, one_smul], ψ, fun v => ?_,
          by rwa [Units.val_one, one_smul]⟩⟩
    exact ((generators m').apply_symm_apply _).symm

end Published3.Links.GradedQuasiIso
