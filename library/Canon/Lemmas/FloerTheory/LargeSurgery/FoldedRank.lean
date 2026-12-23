/-
The number of towers in the plus homology is the rank of the folded homology.
-/
import Canon.Lemmas.HeegaardFloer.FoldedInfinity
import Canon.Lemmas.NegativeDefiniteFilling.TowerIndex

/-!
# Towers and folded classes

Above the largest degree of a generator the plus complex is the infinity complex, so two
consecutive degrees there hold the folded complex once.  The classes below are finitely many, and
`U` carries each degree above onto the one two below.  So over a field the index of `U` on `HF⁺`,
the number of its towers, is the dimension of the folded homology, for any number of towers.

## Main results

* `FloerTheory.LargeSurgery.hasFiniteIndex_and_index_eq_folded`: the index of `U` on `HF⁺`.
-/

open scoped Polynomial
open Polynomial Module Function HeegaardFloer HeegaardFloer.PolynomialHomology FloerAnalysis
  FloerAnalysis.GradedTower FloerAnalysis.FlavourLevels FloerAnalysis.PolynomialHomology
  FloerAnalysis.IndexAdditivity

noncomputable section

namespace FloerTheory.LargeSurgery

variable {R : Type*} [CommRing R]

/-- An endomorphism of degree minus one on combinations of a set of degrees. -/
theorem lowersByOne_mem {B : Type*} {δ : Module.End R (B →₀ R)} {gr : B → ℤ}
    (hδ : LowersByOne δ gr) {s : Set ℤ} {v : B →₀ R}
    (hv : v ∈ Finsupp.supported R R {b | gr b ∈ s}) :
    δ v ∈ Finsupp.supported R R {b | gr b + 1 ∈ s} := by
  refine (Finsupp.mem_supported' R _).2 fun b hb => ?_
  rw [← Finsupp.sum_single v, map_finsuppSum, Finsupp.sum_apply]
  refine Finset.sum_eq_zero fun a ha => ?_
  dsimp only
  rw [← Finsupp.smul_single_one, map_smul, Finsupp.smul_apply]
  by_contra h
  have he := hδ a b fun h0 => h (by rw [h0, smul_zero])
  exact hb (show gr b + 1 ∈ s by rw [he, sub_add_cancel]; exact hv ha)

/-- An endomorphism of degree minus one on the part of a set of degrees. -/
theorem lowersByOne_filter {B : Type*} {δ : Module.End R (B →₀ R)} {gr : B → ℤ}
    (hδ : LowersByOne δ gr) (s : Set ℤ) (v : B →₀ R) [DecidablePred fun b => gr b ∈ s]
    [DecidablePred fun b => gr b + 1 ∈ s] :
    δ (v.filter fun b => gr b ∈ s) = (δ v).filter fun b => gr b + 1 ∈ s := by
  have h₁ := lowersByOne_mem hδ (s := s) (v := v.filter fun b => gr b ∈ s)
    ((Finsupp.mem_supported' R _).2 fun b hb => Finsupp.filter_apply_neg _ _ hb)
  have h₂ := lowersByOne_mem hδ (s := sᶜ) (v := v.filter fun b => ¬ gr b ∈ s)
    ((Finsupp.mem_supported' R _).2 fun b hb => Finsupp.filter_apply_neg _ _ hb)
  conv_rhs => rw [← Finsupp.filter_add_filter_not v fun b => gr b ∈ s, map_add, Finsupp.filter_add]
  rw [(Finsupp.filter_eq_self_iff (fun b => gr b + 1 ∈ s) _).2 fun b hb =>
      h₁ (Finsupp.mem_support_iff.2 hb),
    (Finsupp.filter_eq_zero_iff (fun b => gr b + 1 ∈ s) _).2 fun b hb =>
      (Finsupp.mem_supported' R _).1 h₂ b fun h => h hb, add_zero]

/-- The index of an endomorphism from a finite dimensional invariant part: modulo it the
endomorphism is onto, and a map `f` into the space covers its kernel there. -/
theorem hasFiniteIndex_and_index_of_modulo {K A V : Type*} [Field K] [AddCommGroup A] [Module K A]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] {W : Submodule K V} {u : Module.End K A}
    {L : Submodule K A} [FiniteDimensional K L] {f : W →ₗ[K] A} (hinv : ∀ a ∈ L, u a ∈ L)
    (honto : ∀ a, ∃ a', a - u a' ∈ L) (hf : ∀ w, u (f w) ∈ L)
    (hcover : ∀ a, u a ∈ L → ∃ w, f w - a ∈ L) :
    HasFiniteIndex u ∧ u.index + finrank K (L.comap f) = finrank K W := by
  let uQ : Module.End K (A ⧸ L) := Submodule.mapQ L L u hinv
  have hsurj : Surjective uQ := fun q => by
    obtain ⟨a, rfl⟩ := Submodule.mkQ_surjective L q
    obtain ⟨a', ha'⟩ := honto a
    exact ⟨L.mkQ a', ((Submodule.Quotient.eq L).2 ha').symm⟩
  have hrange : LinearMap.range (L.mkQ ∘ₗ f) = LinearMap.ker uQ := by
    refine le_antisymm ?_ fun q hq => ?_
    · rintro _ ⟨w, rfl⟩
      exact (Submodule.Quotient.mk_eq_zero L).2 (hf w)
    obtain ⟨a, rfl⟩ := Submodule.mkQ_surjective L q
    obtain ⟨w, hw⟩ := hcover a ((Submodule.Quotient.mk_eq_zero L).1 hq)
    exact ⟨w, (Submodule.Quotient.eq L).2 hw⟩
  have : FiniteDimensional K (LinearMap.ker uQ) :=
    hrange ▸ LinearMap.finiteDimensional_range _
  have hQfin : HasFiniteIndex uQ :=
    ⟨inferInstance, by rw [LinearMap.range_eq_top.2 hsurj]; infer_instance⟩
  have hfin : HasFiniteIndex u := by
    constructor
    · let q : LinearMap.ker u →ₗ[K] LinearMap.ker uQ :=
        L.mkQ.restrict fun a ha => by
          change L.mkQ (u a) = 0
          rw [LinearMap.mem_ker.1 ha, map_zero]
      let r : LinearMap.ker q →ₗ[K] L :=
        { toFun := fun x => ⟨x.1.1,
            (Submodule.Quotient.mk_eq_zero L).1 (congrArg Subtype.val x.2)⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      have : FiniteDimensional K (LinearMap.ker q) :=
        FiniteDimensional.of_injective r fun x y h =>
          Subtype.ext (Subtype.ext (congrArg (fun z : L => z.1) h))
      have : FiniteDimensional K (LinearMap.ker u ⧸ LinearMap.ker q) :=
        Module.Finite.equiv q.quotKerEquivRange.symm
      exact Module.Finite.of_submodule_quotient (LinearMap.ker q)
    · refine Module.Finite.of_surjective ((LinearMap.range u).mkQ ∘ₗ L.subtype) fun y => ?_
      obtain ⟨a, rfl⟩ := Submodule.mkQ_surjective _ y
      obtain ⟨a', ha'⟩ := honto a
      exact ⟨⟨_, ha'⟩, (Submodule.Quotient.eq _).2 ⟨-a', by simp⟩⟩
  refine ⟨hfin, ?_⟩
  let uL : Module.End K L := u.restrict hinv
  have hidx := index_eq_add (u := uL) (v := u) (w := uQ) ⟨inferInstance, inferInstance⟩ hfin hQfin
    (i := L.subtype) (p := L.mkQ) Subtype.val_injective (Submodule.mkQ_surjective _)
    (LinearMap.exact_subtype_mkQ _) rfl (Submodule.mapQ_mkQ L L u).symm
  rw [index_eq_zero uL, zero_add, LinearMap.index_of_surjective hsurj, ← hrange] at hidx
  have hdim := (L.mkQ ∘ₗ f).finrank_range_add_finrank_ker
  rw [LinearMap.ker_comp, Submodule.ker_mkQ] at hdim
  rw [hidx]
  exact_mod_cast hdim

variable {G : Type*} {M : G → ℤ}

variable (R G) in
open Classical in
/-- The map that sends `[x, i]` to `[x, i + e]`, or to zero when that is no level of the target. -/
private def levelShift (e : ℤ) (L L' : Set ℤ) : (G × L →₀ R) →ₗ[R] (G × L' →₀ R) :=
  Finsupp.linearCombination R fun p : G × L =>
    if h : (p.2 : ℤ) + e ∈ L' then Finsupp.single (p.1, ⟨(p.2 : ℤ) + e, h⟩) 1 else 0

open Classical in
/-- A coordinate of a shifted chain. -/
private theorem levelShift_apply {L L' : Set ℤ} (e : ℤ) (v : G × L →₀ R) (x : G) (k : L') :
    levelShift R G e L L' v (x, k) =
      if h : (k : ℤ) - e ∈ L then v (x, ⟨(k : ℤ) - e, h⟩) else 0 := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, Finsupp.add_apply, ha, hb]; split_ifs <;> simp
  | single p r =>
    obtain ⟨u, i⟩ := p
    simp only [levelShift, Finsupp.linearCombination_single]
    by_cases he : (i : ℤ) + e = k
    · have hk : (k : ℤ) - e ∈ L := by rw [← he, add_sub_cancel_right]; exact i.2
      have hi : (i : ℤ) + e ∈ L' := he ▸ k.2
      have e₁ : (⟨(i : ℤ) + e, hi⟩ : L') = k := Subtype.ext he
      have e₂ : (⟨(k : ℤ) - e, hk⟩ : L) = i := Subtype.ext (show (k : ℤ) - e = i by omega)
      rw [dif_pos hi, dif_pos hk, e₁, e₂, Finsupp.smul_single, smul_eq_mul, mul_one]
      simp [Finsupp.single_apply]
    · refine Eq.trans (b := 0) ?_ (Eq.symm ?_)
      · split_ifs with h
        · rw [Finsupp.smul_single, Finsupp.single_apply]
          refine if_neg fun h' => ?_
          have h2 := congrArg (fun q : G × L' => (q.2 : ℤ)) h'
          exact he h2
        · simp
      · by_cases h : (k : ℤ) - e ∈ L
        · rw [dif_pos h, Finsupp.single_apply]
          refine if_neg fun h' => he ?_
          have h2 := congrArg (fun q : G × L => (q.2 : ℤ)) h'
          replace h2 : (i : ℤ) = (k : ℤ) - e := h2
          omega
        · exact dif_neg h

/-- `U` is the shift by minus one. -/
private theorem lowerLevel_eq {L : Set ℤ} : lowerLevel R G L = levelShift R G (-1) L L := by
  refine Finsupp.lhom_ext fun p r => ?_
  simp only [lowerLevel, levelShift, Finsupp.linearCombination_single]
  by_cases h : (p.2 : ℤ) - 1 ∈ L
  · rw [dif_pos h, dif_pos (show (p.2 : ℤ) + -1 ∈ L by rwa [← sub_eq_add_neg])]
    rfl
  · rw [dif_neg h, dif_neg (show (p.2 : ℤ) + -1 ∉ L by rwa [← sub_eq_add_neg])]

/-- A lift lies in two consecutive degrees. -/
theorem liftDegree_mem (k : ℤ) (w : G →₀ R) :
    liftDegree M k w ∈ Finsupp.supported R R {p | levelDegree M p ∈ Set.Icc (k - 1) k} := by
  classical
  intro p hp
  obtain ⟨x, -, rfl⟩ :=
    Finset.mem_image.1 (Finsupp.mapDomain_support (by simpa [liftDegree] using hp))
  simp only [Set.mem_ofPred_eq, levelDegree, Set.mem_Icc]
  omega

/-- On two consecutive degrees lifting undoes folding. -/
theorem liftDegree_fold {k : ℤ} {z : G × Flavour.infinity.levels →₀ R}
    (hz : z ∈ Finsupp.supported R R {p | levelDegree M p ∈ Set.Icc (k - 1) k}) :
    liftDegree M k (Finsupp.lmapDomain R R (Prod.fst : G × Flavour.infinity.levels → G) z) = z := by
  simp only [liftDegree, Finsupp.lmapDomain_apply, ← Finsupp.mapDomain_comp]
  conv_rhs => rw [← Finsupp.mapDomain_id (v := z)]
  refine Finsupp.mapDomain_congr fun p hp => ?_
  have := hz hp
  simp only [Set.mem_ofPred_eq, levelDegree, Set.mem_Icc] at this
  exact Prod.ext rfl (Subtype.ext (show (k - M p.1) / 2 = p.2 by omega))

/-- Above the generators a chain is known by its image in the plus complex. -/
theorem eq_zero_of_projection {b : ℤ} (hb : ∀ x, M x ≤ b)
    {v : G × Flavour.infinity.levels →₀ R}
    (hv : v ∈ Finsupp.supported R R {p | levelDegree M p ∈ Set.Ici b})
    (h : plusProjection R G v = 0) : v = 0 := by
  refine Finsupp.ext fun ⟨x, i⟩ => ?_
  by_cases hi : 0 ≤ (i : ℤ)
  · have := DFunLike.congr_fun h (x, ⟨(i : ℤ), hi⟩)
    rwa [projection_apply] at this
  · refine (Finsupp.mem_supported' R _).1 hv _ fun e => hi ?_
    have := hb x
    simp only [levelDegree, Set.mem_ofPred_eq, Set.mem_Ici] at e
    omega

/-- Above the generators `U` kills nothing. -/
theorem eq_zero_of_lowerLevel {b : ℤ} (hb : ∀ x, M x < b) {v : G × Flavour.plus.levels →₀ R}
    (hv : v ∈ Finsupp.supported R R {p | levelDegree M p ∈ Set.Ici b})
    (h : lowerLevel R G Flavour.plus.levels v = 0) : v = 0 := by
  refine Finsupp.ext fun ⟨x, i, hi⟩ => ?_
  have hi' : (0 : ℤ) ≤ i := hi
  by_cases h1 : 1 ≤ i
  · have hm : i - 1 - -1 ∈ Flavour.plus.levels := show (0 : ℤ) ≤ _ by omega
    have := DFunLike.congr_fun h (x, ⟨i - 1, show (0 : ℤ) ≤ _ by omega⟩)
    rw [lowerLevel_eq, levelShift_apply, dif_pos hm] at this
    simpa using this
  · refine (Finsupp.mem_supported' R _).1 hv _ fun e => ?_
    have := hb x
    simp only [levelDegree, Set.mem_ofPred_eq, Set.mem_Ici] at e
    omega

/-- `U` lowers the degrees by two. -/
theorem lowerLevel_mem {s : Set ℤ} {v : G × Flavour.plus.levels →₀ R}
    (hv : v ∈ Finsupp.supported R R {p | levelDegree M p ∈ s}) :
    lowerLevel R G Flavour.plus.levels v ∈
      Finsupp.supported R R {p | levelDegree M p + 2 ∈ s} := by
  refine (Finsupp.mem_supported' R _).2 fun ⟨x, i⟩ hp => ?_
  rw [lowerLevel_eq, levelShift_apply]
  split_ifs
  · refine (Finsupp.mem_supported' R _).1 hv _ fun e => hp ?_
    simp only [levelDegree, Set.mem_ofPred_eq] at e ⊢
    convert e using 1
    ring
  · rfl

/-- One level up is a right inverse of `U`. -/
theorem lowerLevel_levelShift (v : G × Flavour.plus.levels →₀ R) :
    lowerLevel R G Flavour.plus.levels
      (levelShift R G 1 Flavour.plus.levels Flavour.plus.levels v) = v := by
  refine Finsupp.ext fun ⟨x, i, hi⟩ => ?_
  have hi' : (0 : ℤ) ≤ i := hi
  rw [lowerLevel_eq, levelShift_apply,
    dif_pos (show i - -1 ∈ Flavour.plus.levels from show (0 : ℤ) ≤ _ by omega), levelShift_apply,
    dif_pos (show i - -1 - 1 ∈ Flavour.plus.levels from show (0 : ℤ) ≤ _ by omega)]
  simp

/-- One level up raises the degrees by two. -/
theorem levelShift_mem {s : Set ℤ} {v : G × Flavour.plus.levels →₀ R}
    (hv : v ∈ Finsupp.supported R R {p | levelDegree M p ∈ s}) :
    levelShift R G 1 Flavour.plus.levels Flavour.plus.levels v ∈
      Finsupp.supported R R {p | levelDegree M p - 2 ∈ s} := by
  refine (Finsupp.mem_supported' R _).2 fun ⟨x, i⟩ hp => ?_
  rw [levelShift_apply]
  split_ifs
  · refine (Finsupp.mem_supported' R _).1 hv _ fun e => hp ?_
    simp only [levelDegree, Set.mem_ofPred_eq] at e ⊢
    convert e using 1
    ring
  · rfl

/-- The part of a set of degrees lies in these degrees. -/
theorem filter_mem {L : Set ℤ} (v : G × L →₀ R) (s : Set ℤ)
    [DecidablePred fun p : G × L => levelDegree M p ∈ s] :
    (v.filter fun p => levelDegree M p ∈ s) ∈
      Finsupp.supported R R {p | levelDegree M p ∈ s} :=
  (Finsupp.mem_supported' R _).2 fun _ hp => Finsupp.filter_apply_neg _ _ hp

/-- `U` takes the part of some degrees to the part of those two below. -/
theorem lowerLevel_filterDegrees (v : G × Flavour.plus.levels →₀ R) (s t : Set ℤ)
    (hst : ∀ j, j + 2 ∈ s ↔ j + 1 ∈ t)
    [DecidablePred fun p : G × Flavour.plus.levels => levelDegree M p ∈ s]
    [DecidablePred fun p : G × Flavour.plus.levels => levelDegree M p + 1 ∈ t] :
    lowerLevel R G Flavour.plus.levels (v.filter fun p => levelDegree M p ∈ s) =
      (lowerLevel R G Flavour.plus.levels v).filter fun p => levelDegree M p + 1 ∈ t := by
  refine Finsupp.ext fun ⟨x, i, hi⟩ => ?_
  have hi' : (0 : ℤ) ≤ i := hi
  have hm : i - -1 ∈ Flavour.plus.levels := show (0 : ℤ) ≤ _ by omega
  rw [Finsupp.filter_apply, lowerLevel_eq, levelShift_apply, dif_pos hm, levelShift_apply,
    dif_pos hm, Finsupp.filter_apply]
  refine if_congr ?_ rfl rfl
  rw [← hst]
  simp only [levelDegree]
  ring_nf

/-- The quotient to the plus complex keeps the degrees. -/
theorem projection_mem {s : Set ℤ} {v : G × Flavour.infinity.levels →₀ R}
    (hv : v ∈ Finsupp.supported R R {p | levelDegree M p ∈ s}) :
    plusProjection R G v ∈ Finsupp.supported R R {p | levelDegree M p ∈ s} :=
  (Finsupp.mem_supported' R _).2 fun ⟨x, i⟩ hp => by
    rw [projection_apply]
    exact (Finsupp.mem_supported' R _).1 hv _ fun e => hp (by simpa [levelDegree] using e)

/-- A plus chain extended by zero below level zero. -/
theorem exists_projection_eq {s : Set ℤ} {v : G × Flavour.plus.levels →₀ R}
    (hv : v ∈ Finsupp.supported R R {p | levelDegree M p ∈ s}) :
    ∃ z ∈ Finsupp.supported R R {p : G × Flavour.infinity.levels | levelDegree M p ∈ s},
      plusProjection R G z = v := by
  refine ⟨levelShift R G 0 Flavour.plus.levels Flavour.infinity.levels v,
    (Finsupp.mem_supported' R _).2 fun ⟨x, i⟩ hp => ?_, Finsupp.ext fun ⟨x, i⟩ => ?_⟩
  · simp only [levelShift_apply, sub_zero]
    split_ifs
    · exact (Finsupp.mem_supported' R _).1 hv _ fun e => hp (by simpa [levelDegree] using e)
    · rfl
  · rw [projection_apply, levelShift_apply,
      dif_pos (show (i : ℤ) - 0 ∈ Flavour.plus.levels by rw [sub_zero]; exact i.2)]
    simp

variable [Finite G]

/-- The differential of a lift is the lift of the folded one. -/
theorem differential_liftDegree {c : G → G → ℤ → R} (H : IsGradedBy c M) (k : ℤ) (w : G →₀ R) :
    levelDifferential c Flavour.infinity.levels (liftDegree M k w) =
      liftDegree M (k - 1) (foldedDifferential c w) := by
  have h := lowersByOne_mem (H.lowersByOne _) (liftDegree_mem (R := R) (M := M) k w)
  have h' : levelDifferential c Flavour.infinity.levels (liftDegree M k w) ∈
      Finsupp.supported R R {p | levelDegree M p ∈ Set.Icc (k - 1 - 1) (k - 1)} :=
    Finsupp.supported_mono (fun p hp => by
      simp only [Set.mem_ofPred_eq, Set.mem_Icc] at hp ⊢
      omega) h
  rw [← liftDegree_fold h', mapDomain_fst_levelDifferential H, fold_lift]

variable {K : Type*} [Field K] {c : G → G → ℤ → K}

/-- The part of some degrees of a cycle is a cycle. -/
theorem filter_cycle (H : IsGradedBy c M) (s : Set ℤ) {v : G × Flavour.plus.levels →₀ K}
    (hv : v ∈ LinearMap.ker (levelDifferential c Flavour.plus.levels))
    [DecidablePred fun p : G × Flavour.plus.levels => levelDegree M p ∈ s] :
    (v.filter fun p => levelDegree M p ∈ s) ∈
      LinearMap.ker (levelDifferential c Flavour.plus.levels) := by
  classical
  rw [LinearMap.mem_ker, lowersByOne_filter (H.lowersByOne _), LinearMap.mem_ker.1 hv,
    Finsupp.filter_zero]

/-- The cycles below a degree. -/
def lowCycles (c : G → G → ℤ → K) (M : G → ℤ) (b : ℤ) :
    Submodule K (G × Flavour.plus.levels →₀ K) :=
  Finsupp.supported K K {p : G × Flavour.plus.levels | levelDegree M p ∈ Set.Iio b} ⊓
    LinearMap.ker (levelDifferential c Flavour.plus.levels)

/-- The cycles below a degree are finite dimensional. -/
theorem finiteDimensional_lowCycles (b : ℤ) : FiniteDimensional K (lowCycles c M b) := by
  obtain ⟨m, hm⟩ := (Set.finite_range M).bddBelow
  set S : Set (G × Flavour.plus.levels) := {p | levelDegree M p ∈ Set.Iio b}
  have hS : S.Finite := by
    refine (((Set.finite_univ (α := G)).prod (Set.finite_Ico m b)).preimage
      (f := fun q : G × Flavour.plus.levels => (q.1, levelDegree M q)) ?_).subset ?_
    · rintro ⟨x, i⟩ _ ⟨y, j⟩ _ he
      simp only [levelDegree, Prod.mk.injEq] at he
      obtain ⟨rfl, he⟩ := he
      exact Prod.ext rfl (Subtype.ext (show (i : ℤ) = j by omega))
    · rintro ⟨x, i, hi⟩ hq
      have hi' : (0 : ℤ) ≤ i := hi
      have := hm ⟨x, rfl⟩
      exact ⟨trivial, show m ≤ M x + 2 * i by omega, hq⟩
  have : Finite S := hS.to_subtype
  have : FiniteDimensional K (Finsupp.supported K K S) :=
    (Finsupp.supportedEquivFinsupp (R := K) (M := K) S).symm.finiteDimensional
  exact Submodule.finiteDimensional_of_le inf_le_left

variable {A : Type*} [AddCommGroup A] [Module K A]

/-- A space with the classes of the plus cycles and the action of `U`: a copy of `HF⁺`. -/
structure IsPlusClasses (c : G → G → ℤ → K) (u : Module.End K A)
    (cl : LinearMap.ker (levelDifferential c Flavour.plus.levels) →ₗ[K] A) : Prop where
  /-- Every element is a class. -/
  surjective : Surjective cl
  /-- Two cycles have one class exactly when they differ by a boundary. -/
  eq_iff : ∀ z z', cl z = cl z' ↔
    z.1 - z'.1 ∈ LinearMap.range (levelDifferential c Flavour.plus.levels)
  /-- The variable acts through the cycles. -/
  apply_eq : ∀ (z : LinearMap.ker (levelDifferential c Flavour.plus.levels))
    (h : lowerLevel K G Flavour.plus.levels z.1 ∈
      LinearMap.ker (levelDifferential c Flavour.plus.levels)),
    u (cl z) = cl ⟨lowerLevel K G Flavour.plus.levels z.1, h⟩

variable {u : Module.End K A}
  {cl : LinearMap.ker (levelDifferential c Flavour.plus.levels) →ₗ[K] A}

/-- `U` of a plus cycle is a cycle. -/
theorem lowerLevel_cycle (H : IsGradedBy c M) {v : G × Flavour.plus.levels →₀ K}
    (hv : v ∈ LinearMap.ker (levelDifferential c Flavour.plus.levels)) :
    lowerLevel K G Flavour.plus.levels v ∈
      LinearMap.ker (levelDifferential c Flavour.plus.levels) := by
  simpa [LinearMap.mem_ker] using
    pow_apply_cycle (H.commute Flavour.plus) (LinearMap.mem_ker.1 hv) 1

/-- The classes of the cycles below a degree. -/
def lowClasses (cl : LinearMap.ker (levelDifferential c Flavour.plus.levels) →ₗ[K] A) (M : G → ℤ)
    (b : ℤ) : Submodule K A :=
  LinearMap.range (cl ∘ₗ Submodule.inclusion (inf_le_right : lowCycles c M b ≤ _))

omit [Finite G] in
/-- The class of a cycle below a degree is low. -/
theorem mem_lowClasses {b : ℤ} {v : G × Flavour.plus.levels →₀ K}
    (hv : v ∈ LinearMap.ker (levelDifferential c Flavour.plus.levels))
    (hs : v ∈ Finsupp.supported K K {p | levelDegree M p ∈ Set.Iio b}) :
    cl ⟨v, hv⟩ ∈ lowClasses cl M b :=
  ⟨⟨v, hs, hv⟩, rfl⟩

/-- The low classes form a finite dimensional space. -/
theorem finiteDimensional_lowClasses (b : ℤ) : FiniteDimensional K (lowClasses cl M b) := by
  have : Module.Finite K ↥(Finsupp.supported K K
      {p : G × Flavour.plus.levels | levelDegree M p ∈ Set.Iio b} ⊓
        LinearMap.ker (levelDifferential c Flavour.plus.levels)) :=
    finiteDimensional_lowCycles b
  exact Module.Finite.range _

/-- `U` keeps the low classes. -/
theorem apply_mem_lowClasses (H : IsGradedBy c M) (hA : IsPlusClasses c u cl) {b : ℤ} {a : A}
    (ha : a ∈ lowClasses cl M b) : u a ∈ lowClasses cl M b := by
  obtain ⟨⟨v, hs, hv⟩, rfl⟩ := ha
  change u (cl ⟨v, hv⟩) ∈ _
  rw [hA.apply_eq ⟨v, hv⟩ (lowerLevel_cycle H hv)]
  refine mem_lowClasses _ (Finsupp.supported_mono (fun p hp => ?_) (lowerLevel_mem hs))
  simp only [Set.mem_ofPred_eq, Set.mem_Iio] at hp ⊢
  omega

/-- **`U` is onto modulo the low classes.** -/
theorem exists_sub_mem_lowClasses (H : IsGradedBy c M) (hA : IsPlusClasses c u cl) {b : ℤ}
    (hb : ∀ x, M x < b) (a : A) : ∃ a', a - u a' ∈ lowClasses cl M b := by
  classical
  have hC := H.commute (R := K) Flavour.plus
  obtain ⟨⟨v, hv⟩, rfl⟩ := hA.surjective a
  set w := v.filter fun p => levelDegree M p ∈ Set.Ici b with hw
  set w' := levelShift K G 1 Flavour.plus.levels Flavour.plus.levels w
  have hw' : w' ∈ LinearMap.ker (levelDifferential c Flavour.plus.levels) := by
    have hmem := lowersByOne_mem (s := {j | j - 2 ∈ Set.Ici b})
      (H.lowersByOne Flavour.plus.levels) (levelShift_mem (filter_mem (M := M) v (Set.Ici b)))
    rw [LinearMap.mem_ker]
    refine eq_zero_of_lowerLevel hb (Finsupp.supported_mono (fun p hp => ?_) hmem) ?_
    · simp only [Set.mem_ofPred_eq, Set.mem_Ici] at hp ⊢
      omega
    · rw [← Module.End.mul_apply, hC.eq, Module.End.mul_apply, lowerLevel_levelShift]
      exact LinearMap.mem_ker.1 (filter_cycle H _ hv)
  refine ⟨cl ⟨w', hw'⟩, ?_⟩
  rw [hA.apply_eq ⟨w', hw'⟩ (lowerLevel_cycle H hw'), ← map_sub]
  refine mem_lowClasses _ ((Finsupp.mem_supported' K _).2 fun p hp => ?_)
  change v p - lowerLevel K G Flavour.plus.levels w' p = 0
  rw [lowerLevel_levelShift, hw, Finsupp.filter_apply,
    if_pos (show levelDegree M p ∈ Set.Ici b by simpa using hp), sub_self]

/-- Two degrees above the generators hold a copy of the folded chains. -/
def topLift (M : G → ℤ) (b : ℤ) : (G →₀ K) →ₗ[K] (G × Flavour.plus.levels →₀ K) :=
  plusProjection K G ∘ₗ liftDegree M (b + 1)

/-- The copy of a folded cycle is a cycle. -/
theorem topLift_cycle (H : IsGradedBy c M) (b : ℤ) {w : G →₀ K}
    (hw : w ∈ LinearMap.ker (foldedDifferential c)) :
    topLift M b w ∈ LinearMap.ker (levelDifferential c Flavour.plus.levels) := by
  rw [LinearMap.mem_ker, topLift, LinearMap.comp_apply, ← projection_differential H,
    differential_liftDegree H, LinearMap.mem_ker.1 hw, map_zero, map_zero]

/-- **The folded cycles that give a low class are the boundaries.** -/
theorem topLift_mem_lowClasses_iff (H : IsGradedBy c M) (hA : IsPlusClasses c u cl) {b : ℤ}
    (hb : ∀ x, M x < b) {w : G →₀ K} (hw : w ∈ LinearMap.ker (foldedDifferential c)) :
    cl ⟨topLift M b w, topLift_cycle H b hw⟩ ∈ lowClasses cl M b ↔
      w ∈ LinearMap.range (foldedDifferential c) := by
  classical
  have hmem : topLift M b w ∈ Finsupp.supported K K
      {p : G × Flavour.plus.levels | levelDegree M p ∈ Set.Icc (b + 1 - 1) (b + 1)} :=
    projection_mem (liftDegree_mem _ w)
  constructor
  · rintro ⟨⟨z, hzs, hz⟩, he⟩
    obtain ⟨e, hde⟩ := (hA.eq_iff _ ⟨z, hz⟩).1 he.symm
    replace hde : levelDifferential c Flavour.plus.levels e = topLift M b w - z := hde
    set e' := e.filter fun p => levelDegree M p ∈ Set.Icc (b + 1) (b + 2) with he'def
    have he' : levelDifferential c Flavour.plus.levels e' = topLift M b w := by
      rw [he'def, lowersByOne_filter (H.lowersByOne _), hde, Finsupp.filter_sub,
        (Finsupp.filter_eq_self_iff _ (topLift M b w)).2 fun p hp => ?_,
        (Finsupp.filter_eq_zero_iff _ z).2 fun p hp => ?_, sub_zero]
      · refine (Finsupp.mem_supported' K _).1 hzs p fun h => ?_
        simp only [Set.mem_ofPred_eq, Set.mem_Iio, Set.mem_Icc] at h hp
        omega
      · have := hmem (Finsupp.mem_support_iff.2 hp)
        simp only [Set.mem_ofPred_eq, Set.mem_Icc] at this ⊢
        omega
    obtain ⟨f, hfs, hf⟩ :=
      exists_projection_eq (filter_mem e (Set.Icc (b + 1) (b + 2)) (M := M))
    refine ⟨Finsupp.lmapDomain K K Prod.fst f, ?_⟩
    have hlift : levelDifferential c Flavour.infinity.levels f = liftDegree M (b + 1) w := by
      refine sub_eq_zero.1 (eq_zero_of_projection (M := M) (b := b) (fun x => (hb x).le)
        (sub_mem ?_ ?_) ?_)
      · refine Finsupp.supported_mono (fun p hp => ?_) (lowersByOne_mem (H.lowersByOne _) hfs)
        simp only [Set.mem_ofPred_eq, Set.mem_Icc, Set.mem_Ici] at hp ⊢
        omega
      · refine Finsupp.supported_mono (fun p hp => ?_) (liftDegree_mem _ w)
        simp only [Set.mem_ofPred_eq, Set.mem_Icc, Set.mem_Ici] at hp ⊢
        omega
      · rw [map_sub, projection_differential H, hf, sub_eq_zero]
        exact he'
    rw [← mapDomain_fst_levelDifferential H, hlift, fold_lift]
  · rintro ⟨e, rfl⟩
    have h : cl ⟨topLift M b (foldedDifferential c e), topLift_cycle H b hw⟩ = cl 0 := by
      refine (hA.eq_iff _ _).2 ⟨plusProjection K G (liftDegree M (b + 2) e), ?_⟩
      rw [← projection_differential H, differential_liftDegree H, show b + 2 - 1 = b + 1 by ring,
        ZeroMemClass.coe_zero, sub_zero]
      rfl
    rw [h, map_zero]
    exact zero_mem _

/-- Above the two degrees a cycle that `U` sends to a low class bounds. -/
theorem filter_mem_range_of_lowerLevel (H : IsGradedBy c M) {b : ℤ} (hb : ∀ x, M x < b)
    {v z e : G × Flavour.plus.levels →₀ K}
    (hzs : z ∈ Finsupp.supported K K {p | levelDegree M p ∈ Set.Iio b})
    (hde : levelDifferential c Flavour.plus.levels e = lowerLevel K G Flavour.plus.levels v - z)
    [DecidablePred fun p : G × Flavour.plus.levels => levelDegree M p ∈ Set.Ici (b + 2)] :
    (v.filter fun p => levelDegree M p ∈ Set.Ici (b + 2)) ∈
      LinearMap.range (levelDifferential c Flavour.plus.levels) := by
  classical
  have hC := H.commute (R := K) Flavour.plus
  have hmem := lowersByOne_mem (s := {j | j - 2 ∈ Set.Ici (b + 1)})
    (H.lowersByOne Flavour.plus.levels) (levelShift_mem (filter_mem (M := M) e (Set.Ici (b + 1))))
  refine ⟨levelShift K G 1 Flavour.plus.levels Flavour.plus.levels
    (e.filter fun p => levelDegree M p ∈ Set.Ici (b + 1)), sub_eq_zero.1
      (eq_zero_of_lowerLevel (M := M) (b := b) hb (sub_mem ?_ ?_) ?_)⟩
  · refine Finsupp.supported_mono (fun p hp => ?_) hmem
    simp only [Set.mem_ofPred_eq, Set.mem_Ici] at hp ⊢
    omega
  · refine Finsupp.supported_mono (fun p hp => ?_) (filter_mem (M := M) v (Set.Ici (b + 2)))
    simp only [Set.mem_ofPred_eq, Set.mem_Ici] at hp ⊢
    omega
  · rw [map_sub, ← Module.End.mul_apply, hC.eq, Module.End.mul_apply, lowerLevel_levelShift,
      lowersByOne_filter (H.lowersByOne _), hde, Finsupp.filter_sub,
      (Finsupp.filter_eq_zero_iff _ z).2 fun p hp => ?_, sub_zero, sub_eq_zero]
    · convert (lowerLevel_filterDegrees (M := M) v (Set.Ici (b + 2)) (Set.Ici (b + 1))
        fun j => by simp only [Set.mem_Ici]; omega).symm
    · refine (Finsupp.mem_supported' K _).1 hzs p fun h => ?_
      simp only [Set.mem_ofPred_eq, Set.mem_Iio, Set.mem_Ici] at h hp
      omega

/-- **A class that `U` sends to a low one comes from a folded cycle.** -/
theorem exists_sub_topLift_mem (H : IsGradedBy c M) (hA : IsPlusClasses c u cl) {b : ℤ}
    (hb : ∀ x, M x + 1 < b) {a : A} (ha : u a ∈ lowClasses cl M b) :
    ∃ w, ∃ hw : w ∈ LinearMap.ker (foldedDifferential c),
      cl ⟨topLift M b w, topLift_cycle H b hw⟩ - a ∈ lowClasses cl M b := by
  classical
  obtain ⟨⟨v, hv⟩, rfl⟩ := hA.surjective a
  rw [hA.apply_eq ⟨v, hv⟩ (lowerLevel_cycle H hv)] at ha
  obtain ⟨⟨z, hzs, hz⟩, he⟩ := ha
  obtain ⟨e, hde⟩ := (hA.eq_iff _ ⟨z, hz⟩).1 he.symm
  have hbound := filter_mem_range_of_lowerLevel H (v := v) (fun x => by have := hb x; omega)
    hzs hde
  set v'' := v.filter fun p => levelDegree M p ∈ Set.Icc b (b + 1) with hv''
  set v₀ := v.filter fun p => levelDegree M p ∈ Set.Iio b with hv₀
  obtain ⟨f, hfs, hf⟩ := exists_projection_eq (filter_mem v (Set.Icc b (b + 1)) (M := M))
  have hfc : levelDifferential c Flavour.infinity.levels f = 0 := by
    refine eq_zero_of_projection (M := M) (b := b - 1) (fun x => by have := hb x; omega) ?_ ?_
    · refine Finsupp.supported_mono (fun p hp => ?_) (lowersByOne_mem (H.lowersByOne _) hfs)
      simp only [Set.mem_ofPred_eq, Set.mem_Icc, Set.mem_Ici] at hp ⊢
      omega
    · rw [projection_differential H, hf]
      exact LinearMap.mem_ker.1 (filter_cycle H _ hv)
  have hw : Finsupp.lmapDomain K K Prod.fst f ∈ LinearMap.ker (foldedDifferential c) := by
    rw [LinearMap.mem_ker, ← mapDomain_fst_levelDifferential H, hfc, map_zero]
  refine ⟨_, hw, ?_⟩
  have htop : topLift M b (Finsupp.lmapDomain K K Prod.fst f) = v'' := by
    rw [topLift, LinearMap.comp_apply, liftDegree_fold (by rwa [add_sub_cancel_right]), hf]
  have hdec : cl ⟨v, hv⟩ = cl ⟨topLift M b _, topLift_cycle H b hw⟩ +
      cl ⟨v₀, filter_cycle H _ hv⟩ := by
    rw [← map_add]
    refine (hA.eq_iff _ _).2 ?_
    change v - (topLift M b _ + v₀) ∈ _
    convert hbound using 1
    rw [htop]
    refine Finsupp.ext fun p => ?_
    simp only [hv'', hv₀, Finsupp.sub_apply, Finsupp.add_apply, Finsupp.filter_apply,
      Set.mem_Icc, Set.mem_Iio, Set.mem_Ici]
    split_ifs <;> first | omega | simp
  rw [hdec, sub_add_cancel_left]
  exact neg_mem (mem_lowClasses _ (filter_mem v _))

/-- `U` sends the copy of a folded cycle to a low class. -/
theorem apply_topLift_mem (H : IsGradedBy c M) (hA : IsPlusClasses c u cl) (b : ℤ) {w : G →₀ K}
    (hw : w ∈ LinearMap.ker (foldedDifferential c)) :
    u (cl ⟨topLift M b w, topLift_cycle H b hw⟩) ∈ lowClasses cl M b := by
  rw [hA.apply_eq ⟨_, topLift_cycle H b hw⟩ (lowerLevel_cycle H (topLift_cycle H b hw))]
  have hmem : lowerLevel K G Flavour.plus.levels (topLift M b w) ∈ Finsupp.supported K K
      {p : G × Flavour.plus.levels | levelDegree M p ∈ Set.Iio b} := by
    refine Finsupp.supported_mono (fun p hp => ?_) 
      (lowerLevel_mem (s := Set.Icc (b + 1 - 1) (b + 1))
      (projection_mem (liftDegree_mem (b + 1) w)))
    simp only [Set.mem_ofPred_eq, Set.mem_Icc, Set.mem_Iio] at hp ⊢
    omega
  exact mem_lowClasses _ hmem

/-- **The index of `U` on a copy of `HF⁺` is the dimension of the folded homology.** -/
theorem IsPlusClasses.hasFiniteIndex_and_index_eq (H : IsGradedBy c M)
    (hA : IsPlusClasses c u cl)
    (hsq : ∀ v, foldedDifferential c (foldedDifferential c v) = 0) :
    HasFiniteIndex u ∧
      u.index + finrank K (LinearMap.range (foldedDifferential c)) =
        finrank K (LinearMap.ker (foldedDifferential c)) := by
  obtain ⟨m, hm⟩ := (Set.finite_range M).bddAbove
  set b := m + 2
  have hb : ∀ x, M x + 1 < b := fun x => by
    have := hm ⟨x, rfl⟩
    omega
  have hb' : ∀ x, M x < b := fun x => by have := hb x; omega
  have := finiteDimensional_lowClasses (cl := cl) (M := M) b
  let f : LinearMap.ker (foldedDifferential c) →ₗ[K] A :=
    cl ∘ₗ (topLift M b).restrict fun _ hw => topLift_cycle H b hw
  have hf : ∀ w, u (f w) ∈ lowClasses cl M b := fun w => apply_topLift_mem H hA b w.2
  have hcover : ∀ a, u a ∈ lowClasses cl M b → ∃ w, f w - a ∈ lowClasses cl M b := fun a ha => by
    obtain ⟨w, hw, h⟩ := exists_sub_topLift_mem H hA hb ha
    exact ⟨⟨w, hw⟩, h⟩
  obtain ⟨hfin, hidx⟩ := hasFiniteIndex_and_index_of_modulo (V := G →₀ K)
    (W := LinearMap.ker (foldedDifferential c)) (L := lowClasses cl M b) (f := f)
    (fun a => apply_mem_lowClasses H hA) (exists_sub_mem_lowClasses H hA hb') hf hcover
  refine ⟨hfin, ?_⟩
  rwa [show (lowClasses cl M b).comap f =
      (LinearMap.range (foldedDifferential c)).comap (LinearMap.ker _).subtype from
    Submodule.ext fun w => topLift_mem_lowClasses_iff H hA hb' w.2,
    (Submodule.comapSubtypeEquivOfLe
      (LinearMap.range_le_ker_iff.2 (LinearMap.ext hsq))).finrank_eq] at hidx

/-- **The index of `U` on `HF⁺` is the dimension of the folded homology.** -/
theorem hasFiniteIndex_and_index_eq_folded (H : IsGradedBy c M)
    [Module K (levelHomology c Flavour.plus.levels)]
    [IsScalarTower K K[X] (levelHomology c Flavour.plus.levels)]
    (hsq : ∀ v, foldedDifferential c (foldedDifferential c v) = 0) :
    HasFiniteIndex (plusVariable c) ∧
      (plusVariable c).index + finrank K (LinearMap.range (foldedDifferential c)) =
        finrank K (LinearMap.ker (foldedDifferential c)) := by
  have hC := H.commute (R := K) Flavour.plus
  let cl : LinearMap.ker (levelDifferential c Flavour.plus.levels) →
      levelHomology c Flavour.plus.levels := fun z => cycleClass hC z.1 z.2
  let cls : LinearMap.ker (levelDifferential c Flavour.plus.levels) →ₗ[K]
      levelHomology c Flavour.plus.levels :=
    { toFun := cl
      map_add' := fun z z' => cycleClass_add hC z.1 z'.1 z.2 z'.2
      map_smul' := fun r z => (C_smul_cycleClass hC r z.1 z.2).symm.trans
        (algebraMap_smul K[X] r (cl z)) }
  refine IsPlusClasses.hasFiniteIndex_and_index_eq (cl := cls) H ⟨fun a => ?_, fun z z' => ?_,
    fun z h => ?_⟩ hsq
  · obtain ⟨v, hv, e⟩ := exists_cycleClass_eq hC a
    exact ⟨⟨v, hv⟩, e⟩
  · exact ⟨sub_mem_range hC (hv := z.2) (hw := z'.2), cycleClass_eq hC (hv := z.2) (hw := z'.2)⟩
  · exact X_smul_cycleClass hC z.1 z.2

end FloerTheory.LargeSurgery

end
