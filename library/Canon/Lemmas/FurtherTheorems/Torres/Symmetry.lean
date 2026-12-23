/-
The symmetry of the order of the Alexander module of a surgered closed braid.
-/
import Canon.Lemmas.FurtherTheorems.Torres.Reduction
import Canon.Lemmas.FurtherTheorems.Torres.WindingWord
import Canon.Lemmas.FurtherTheorems.TorresFormula.FreeHomology
import Canon.Lemmas.StandardForms.Torres.Cofactor

/-!
# The symmetry under inversion of the variables

Let a group be presented by the Artin relators of a braid word and the loop words at some slots, as
the group of a link in a manifold obtained by surgery on the other components of the closed braid,
and let it be mapped onto `ℤⁿ`.  Inverting the variables changes the order of its Alexander module
by a unit.

When no strand is sent to zero, this is the symmetry of a cofactor of one minus the coloured Burau
matrix.  Otherwise one more strand is added, which closes up on its own and winds around the others
so that all their values, with one more coordinate, become non-zero.  Setting its variable to one
removes it again.

## Main results

* `FurtherTheorems.Torres.associated_mapDomain_neg_of_forall_ne`: no strand is sent to zero.
* `FurtherTheorems.Torres.associated_mapDomain_neg_of_single`: the general case.
-/

open AddMonoidAlgebra Alexander Burau FurtherTheorems.TorresFormula
open scoped Matrix

namespace FurtherTheorems.Torres

variable {N k n : ℕ}

/-- A symmetric factor may be cancelled from a symmetric product. -/
theorem associated_mapDomain_neg_of_mul {p q : AddMonoidAlgebra ℤ (Fin n → ℤ)}
    (hp : Associated (mapDomain (fun s => -s) p) p) (hp0 : p ≠ 0)
    (h : Associated (mapDomain (fun s => -s) (p * q)) (p * q)) :
    Associated (mapDomain (fun s => -s) q) q := by
  have hmul : mapDomain (fun s => -s) (p * q) =
      mapDomain (fun s => -s) p * mapDomain (fun s => -s) q :=
    map_mul (mapDomainRingHom ℤ (negAddMonoidHom : (Fin n → ℤ) →+ (Fin n → ℤ))) p q
  rw [hmul] at h
  exact h.of_mul_left hp (hp.ne_zero_iff.2 hp0)

section Cofactor

variable {w : List (Fin (N - 1) × Bool)} {f : Fin k → Fin N}
  {χ : FreeGroup (Fin N) →* Multiplicative (Fin n → ℤ)}
  (hχ : ∀ r, χ (Braid.artinRelator w r) = 1)

include hχ

/-- **The symmetry of the cofactors of a closed braid.**  When no colour is trivial, inverting the
variables changes a principal cofactor of one minus the matrix of the word by a unit. -/
theorem associated_mapDomain_neg_adjugate (hne : ∀ r, χ (FreeGroup.of r) ≠ 1) (q : Fin N) :
    Associated (mapDomain (fun s => -s) ((1 - foxMatrix w χ).adjugate q q))
      ((1 - foxMatrix w χ).adjugate q q) := by
  let σ : AddMonoidAlgebra ℤ (Fin n → ℤ) →+* AddMonoidAlgebra ℤ (Fin n → ℤ) :=
    mapDomainRingHom ℤ (negAddMonoidHom : (Fin n → ℤ) →+ (Fin n → ℤ))
  let c : Fin N → (AddMonoidAlgebra ℤ (Fin n → ℤ))ˣ := fun r => monomialUnit (χ (FreeGroup.of r))
  have hfox : foxMatrix w χ = colBurau w c := by
    rw [foxMatrix_eq_colBurau]
    exact congrArg _ (funext fun r => congrArg monomialUnit
      (DFunLike.congr_fun (comp_artinWordEquiv_eq_self w χ hχ) (FreeGroup.of r)))
  have hc : c ∘ ⇑(Braid.strandPerm w)⁻¹ = c := funext fun r => by
    have h := Lescop.apply_strandPerm hχ ((Braid.strandPerm w)⁻¹ r)
    rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at h
    exact (congrArg monomialUnit h).symm
  have hc1 : ∀ r, (c r : AddMonoidAlgebra ℤ (Fin n → ℤ)) ≠ 1 := fun r h => hne r
    (Multiplicative.toAdd.injective ((single_left_inj (one_ne_zero (α := ℤ))).1 h))
  have hinv : σ.mapMatrix (1 - colBurau w c) = 1 - colBurau w fun r => (c r)⁻¹ := by
    rw [map_sub, map_one, RingHom.mapMatrix_apply, colBurau_map]
    exact congrArg (1 - colBurau w ·) (funext fun r => Units.ext
      (mapDomain_single.trans (monomialUnit_inv_val _).symm))
  have h := StandardForms.Torres.det_mul_adjugate_inv_eq w c hc
    (fun r h => hc1 r (by rw [← Units.val_one, Units.val_inj, inv_eq_one] at h; rw [h]; rfl)) q
  rw [← hinv, ← RingHom.map_adjugate, RingHom.mapMatrix_apply, Matrix.map_apply] at h
  have hfix : ∀ d : Fin N → (AddMonoidAlgebra ℤ (Fin n → ℤ))ˣ, IsUnit (colFixedVec d q) :=
    fun d => IsUnit.prod_iff.2 fun r _ => (d r).isUnit
  have hdet : IsUnit (colBurau w c).det := by
    rw [StandardForms.Torres.det_colBurau]
    exact (isUnit_one.neg.pow _).mul (Units.isUnit _)
  have hsub : (((c q)⁻¹ : (AddMonoidAlgebra ℤ (Fin n → ℤ))ˣ) : AddMonoidAlgebra ℤ (Fin n → ℤ)) - 1 =
      -((c q)⁻¹ : (AddMonoidAlgebra ℤ (Fin n → ℤ))ˣ) * (c q - 1) := by
    linear_combination (Units.inv_mul (c q))
  change Associated (σ ((1 - foxMatrix w χ).adjugate q q)) _
  rw [hfox]
  refine Associated.of_mul_left ?_ (Associated.refl ((c q : AddMonoidAlgebra ℤ (Fin n → ℤ)) - 1))
    (sub_ne_zero.2 (hc1 q))
  have hinvs : IsUnit (∏ r, (((c r)⁻¹ : (AddMonoidAlgebra ℤ (Fin n → ℤ))ˣ) :
      AddMonoidAlgebra ℤ (Fin n → ℤ))) := IsUnit.prod_iff.2 fun r _ => ((c r)⁻¹).isUnit
  refine (associated_unit_mul_left _ _ ((hdet.mul (hfix c)).mul hinvs)).symm.trans
    (Associated.trans (Associated.of_eq ?_) (associated_unit_mul_left _ _
      (((isUnit_one.neg.pow N).mul (hfix fun r => (c r)⁻¹)).mul ((c q)⁻¹).isUnit.neg)))
  rw [hsub] at h
  linear_combination h

/-- The rows at the slots may be exchanged back: a principal cofactor of the matrix of a closed
braid with some parallels killed, times one minus the colours of the slots, is a cofactor of one
minus the matrix of the word. -/
theorem associated_prod_mul_adjugate_loopMatrix
    (hf : ∀ i i', (Braid.strandPerm w).SameCycle (f i) (f i') → i = i')
    (hB : ∀ i, χ (Dichromatic.loopWord w (f i)) = 1) {a : Fin N}
    (ha : ∀ i, ¬ (Braid.strandPerm w).SameCycle (f i) a) :
    Associated ((∏ i, (1 - single (χ (FreeGroup.of (f i))).toAdd (1 : ℤ))) *
      (loopMatrix w f χ).adjugate a a) ((1 - foxMatrix w χ).adjugate a a) := by
  have hinj : Function.Injective f := fun i i' h => hf i i' (h ▸ Equiv.Perm.SameCycle.refl _ _)
  rw [Matrix.adjugate_apply, Matrix.adjugate_apply]
  exact Lescop.associated_det_replaceRows hinj (fun i h => ha i (h ▸ Equiv.Perm.SameCycle.refl _ _))
    (smul_multiRow_loopWord hχ hB) isUnit_slotCoeff_self
    (fun i i' h => slotCoeff_eq_zero fun h' => h (hf i i' h')) (fun i => slotCoeff_eq_zero (ha i)) _

end Cofactor

section Order

variable {w : List (Fin (N + 1 - 1) × Bool)} {f : Fin k → Fin (N + 1)} {G : Type*} [Group G]
  {π : FreeGroup (Fin (N + 1)) →* G} {ψ : G →* Multiplicative (Fin n → ℤ)}

/-- **The symmetry when no colour is trivial.**  Here `a` and `a'` are strands of two components
that are not killed. -/
theorem associated_mapDomain_neg_of_forall_ne
    (hf : ∀ i i', (Braid.strandPerm w).SameCycle (f i) (f i') → i = i')
    (hπ : Function.Surjective π)
    (hker : π.ker = Subgroup.normalClosure
      (Set.range (Sum.elim (Braid.artinRelator w) fun i => Dichromatic.loopWord w (f i))))
    (hψ : Function.Surjective ψ) (hne : ∀ r, ψ (π (FreeGroup.of r)) ≠ 1) {a a' : Fin (N + 1)}
    (ha : ∀ i, ¬ (Braid.strandPerm w).SameCycle (f i) a)
    (hrel : IsRelPrime
      (single (ψ (π (FreeGroup.of a))).toAdd 1 - 1 : AddMonoidAlgebra ℤ (Fin n → ℤ))
      (single (ψ (π (FreeGroup.of a'))).toAdd 1 - 1))
    {Δ : AddMonoidAlgebra ℤ (Fin n → ℤ)}
    (hΔ : Module.IsOrderB (AddMonoidAlgebra ℤ (Fin n → ℤ)) (MultiModule ψ hψ) Δ) :
    Associated (mapDomain (fun s => -s) Δ) Δ := by
  have := isGCDMonoid_int_pi n
  have := isNoetherianRing_int_pi n
  have hr := comp_relator_eq_one _ π ψ hker
  have hχ : ∀ r, (ψ.comp π) (Braid.artinRelator w r) = 1 := fun r => hr (Sum.inl r)
  have hB : ∀ i, (ψ.comp π) (Dichromatic.loopWord w (f i)) = 1 := fun i => hr (Sum.inr i)
  obtain ⟨l, hl, hla⟩ := exists_vecMul_loopMatrix_eq_zero hf hχ hB ha
  have h1 := associated_adjugate_of_isRelPrime hπ hker hψ (multiRel_eq_span_loopMatrix hf hχ hB)
    hl hla hrel hΔ
  have h2 := (h1.mul_left _).symm.trans (associated_prod_mul_adjugate_loopMatrix hχ hf hB ha)
  have h3 := ((h2.map (mapDomainRingHom ℤ (negAddMonoidHom : (Fin n → ℤ) →+ (Fin n → ℤ)))).trans
    (associated_mapDomain_neg_adjugate hχ hne a)).trans h2.symm
  have hne0 : ∀ r, (single (ψ (π (FreeGroup.of r))).toAdd 1 - 1 : AddMonoidAlgebra ℤ (Fin n → ℤ)) ≠
      0 := fun r h => hne r
    (Multiplicative.toAdd.injective ((single_left_inj (one_ne_zero (α := ℤ))).1 (sub_eq_zero.1 h)))
  refine associated_mapDomain_neg_of_mul (associated_mapDomain_neg_single_sub_one _) (hne0 a)
    (associated_mapDomain_neg_of_mul ?_ ?_ h3)
  · refine (Associated.of_eq (map_prod (mapDomainRingHom ℤ
      (negAddMonoidHom : (Fin n → ℤ) →+ (Fin n → ℤ))) _ _)).trans
        (Associated.prod _ _ _ fun i _ => ?_)
    rw [← neg_sub, map_neg, Associated.neg_left_iff, Associated.neg_right_iff]
    exact associated_mapDomain_neg_single_sub_one _
  · exact Finset.prod_ne_zero_iff.2 fun i _ => by
      rw [← neg_sub]
      exact neg_ne_zero.2 (hne0 (f i))

end Order

section NewStrand

/-- **A presentation with one more generator.**  When relators on one more generator become those of
a group with the new generator set to one, that group is the quotient of the group they present by
the new generator. -/
theorem exists_monoidHom_presentedGroup {m : ℕ} {ι ι' G : Type*} [Group G]
    {r : ι → FreeGroup (Fin m)} {r' : ι' → FreeGroup (Fin (m + 1))} {π : FreeGroup (Fin m) →* G}
    (hπ : Function.Surjective π) (hker : π.ker = Subgroup.normalClosure (Set.range r))
    (h : ∀ i, ∃ i', keepGen Fin.castSucc (r' i') = r i)
    (h' : ∀ i', π (keepGen Fin.castSucc (r' i')) = 1) :
    ∃ j : PresentedGroup (Set.range r') →* G,
      (∀ y, j (PresentedGroup.mk _ y) = π (keepGen Fin.castSucc y)) ∧ Function.Surjective j ∧
        j.ker = Subgroup.normalClosure {PresentedGroup.mk _ (FreeGroup.of (Fin.last m))} := by
  let j : PresentedGroup (Set.range r') →* G := QuotientGroup.lift _ (π.comp (keepGen Fin.castSucc))
    (Subgroup.normalClosure_le_normal (N := (π.comp (keepGen Fin.castSucc)).ker)
      (by rintro _ ⟨i', rfl⟩; exact h' i'))
  have hj : ∀ y, j (PresentedGroup.mk _ y) = π (keepGen Fin.castSucc y) := fun y => rfl
  refine ⟨j, hj, fun g => ?_, le_antisymm (fun x hx => ?_) (Subgroup.normalClosure_le_normal ?_)⟩
  · obtain ⟨y, rfl⟩ := hπ g
    exact ⟨PresentedGroup.mk _ (FreeGroup.map Fin.castSucc y), by rw [hj, keepGen_map_castSucc]⟩
  · obtain ⟨y, rfl⟩ := PresentedGroup.mk_surjective _ x
    let Q := (QuotientGroup.mk' (Subgroup.normalClosure
      {PresentedGroup.mk (Set.range r') (FreeGroup.of (Fin.last m))})).comp (PresentedGroup.mk _)
    have hlast : Q (FreeGroup.of (Fin.last m)) = 1 :=
      (QuotientGroup.eq_one_iff (PresentedGroup.mk (Set.range r') (FreeGroup.of (Fin.last m)))).2
        (Subgroup.subset_normalClosure rfl)
    have hQ : ∀ y, Q (FreeGroup.map Fin.castSucc (keepGen Fin.castSucc y)) = Q y := fun y =>
      DFunLike.congr_fun (FreeGroup.ext_hom (Q.comp ((FreeGroup.map Fin.castSucc).comp
        (keepGen Fin.castSucc))) Q fun k => by
          change Q (FreeGroup.map Fin.castSucc (keepGen Fin.castSucc (FreeGroup.of k))) = _
          induction k using Fin.lastCases with
          | last =>
            rw [keepGen_of_notMem (by simp), map_one, map_one, hlast]
          | cast k => rw [keepGen_of_apply (Fin.castSucc_injective m), FreeGroup.map.of]) y
    have hle : π.ker ≤ (Q.comp (FreeGroup.map Fin.castSucc)).ker := by
      rw [hker]
      refine Subgroup.normalClosure_le_normal ?_
      rintro _ ⟨i, rfl⟩
      obtain ⟨i', hi'⟩ := h i
      rw [← hi', SetLike.mem_coe, MonoidHom.mem_ker, MonoidHom.comp_apply, hQ]
      have h1 : PresentedGroup.mk (Set.range r') (r' i') = 1 :=
        PresentedGroup.mk_eq_one_iff.2 (Subgroup.subset_normalClosure ⟨i', rfl⟩)
      exact (congrArg (QuotientGroup.mk' _) h1).trans (map_one _)
    have hy : keepGen Fin.castSucc y ∈ π.ker := hx
    exact (QuotientGroup.eq_one_iff _).1 ((hQ y).symm.trans (hle hy))
  · rw [Set.singleton_subset_iff, SetLike.mem_coe, MonoidHom.mem_ker, hj,
      keepGen_of_notMem (by simp), map_one]

variable {w : List (Fin (N + 1 - 1) × Bool)} {f : Fin k → Fin (N + 1)} {G : Type*} [Group G]
  {π : FreeGroup (Fin (N + 1)) →* G} {ψ : G →* Multiplicative (Fin n → ℤ)}

/-- **The symmetry, with any colours of the killed components.**  Here `e₀` and `e₁` are strands of
two components that are not killed. -/
theorem associated_mapDomain_neg_of_single
    (hf : ∀ i i', (Braid.strandPerm w).SameCycle (f i) (f i') → i = i')
    (hπ : Function.Surjective π)
    (hker : π.ker = Subgroup.normalClosure
      (Set.range (Sum.elim (Braid.artinRelator w) fun i => Dichromatic.loopWord w (f i))))
    (hψ : Function.Surjective ψ) {e₀ e₁ : Fin (N + 1)} {i₀ i₁ : Fin n} (hi : i₀ ≠ i₁)
    (he₀ : ψ (π (FreeGroup.of e₀)) = Multiplicative.ofAdd (-Pi.single i₀ 1))
    (he₁ : ψ (π (FreeGroup.of e₁)) = Multiplicative.ofAdd (-Pi.single i₁ 1))
    (hfe : ∀ i, ¬ (Braid.strandPerm w).SameCycle (f i) e₀)
    {Δ : AddMonoidAlgebra ℤ (Fin n → ℤ)}
    (hΔ : Module.IsOrderB (AddMonoidAlgebra ℤ (Fin n → ℤ)) (MultiModule ψ hψ) Δ) :
    Associated (mapDomain (fun s => -s) Δ) Δ := by
  classical
  have hinj : Function.Injective f := fun i i' h => hf i i' (h ▸ Equiv.Perm.SameCycle.refl _ _)
  have hr := comp_relator_eq_one _ π ψ hker
  set χ : Fin (N + 1) → Multiplicative (Fin n → ℤ) := fun r => ψ (π (FreeGroup.of r)) with hχ
  have hχσ : ∀ r, χ (Braid.strandPerm w r) = χ r := fun r =>
    Lescop.apply_strandPerm (χ := ψ.comp π) (fun r => hr (Sum.inl r)) r
  -- the new variable, and how often the new strand winds around the others
  let p : Fin (N + 1) → Multiplicative ℤ := fun r => if χ r = 1 then Multiplicative.ofAdd 1 else 1
  let P : Fin k → ℤ := fun i => (FreeGroup.lift p (Dichromatic.loopWord w (f i))).toAdd
  obtain ⟨z, hz⟩ : ∃ z : ℤ, ∏ r, χ r ^ (Function.extend f P 0 r +
      (Pi.single e₀ z : Fin (N + 1) → ℤ) r) ≠ 1 := by
    have hsplit : ∀ z : ℤ, ∏ r, χ r ^ (Function.extend f P 0 r +
        (Pi.single e₀ z : Fin (N + 1) → ℤ) r) =
          (∏ r, χ r ^ Function.extend f P 0 r) * χ e₀ ^ z := fun z => by
      simp_rw [zpow_add, Finset.prod_mul_distrib]
      rw [Finset.prod_eq_single e₀ (f := fun r => χ r ^ (Pi.single e₀ z : Fin (N + 1) → ℤ) r)
        (fun r _ h => by rw [Pi.single_eq_of_ne h, zpow_zero])
        (fun h => (h (Finset.mem_univ _)).elim), Pi.single_eq_same]
    by_cases h0 : ∏ r, χ r ^ Function.extend f P 0 r = 1
    · refine ⟨1, fun h => ?_⟩
      rw [hsplit, h0, one_mul, zpow_one, hχ] at h
      have := congrFun (congrArg Multiplicative.toAdd (he₀.symm.trans h)) i₀
      simp at this
    · exact ⟨0, by rwa [hsplit, zpow_zero, mul_one]⟩
  set a : Fin (N + 1) → ℤ := fun r => Function.extend f P 0 r +
    (Pi.single e₀ z : Fin (N + 1) → ℤ) r with ha
  obtain ⟨w', hσ, hrel, hrel0, hloop, hcol⟩ := exists_windingWord w a
  let c : Fin (N + 1 + 1) → Multiplicative (Fin n → ℤ) × Multiplicative ℤ :=
    Fin.lastCases (1, Multiplicative.ofAdd (-1)) fun r => (χ r, p r)
  have hclast : c (Fin.last (N + 1)) = (1, Multiplicative.ofAdd (-1)) := Fin.lastCases_last
  have hcast : ∀ r : Fin (N + 1), c r.castSucc = (χ r, p r) := fun r => Fin.lastCases_castSucc r
  have hcσ : ∀ r, c (Braid.strandPerm w' r) = c r := fun r => by
    rw [hσ]
    induction r using Fin.lastCases with
    | last => rw [Braid.strandPerm_map_liftLetter_last]
    | cast r =>
      rw [Braid.strandPerm_map_liftLetter_castSucc, hcast, hcast, hχσ]
      simp only [p, hχσ]
  have hrelc : ∀ r, FreeGroup.lift c (Braid.artinRelator w' r) = 1 := fun r => by
    rw [Braid.artinRelator, map_mul, map_inv, Braid.lift_artinWordEquiv_of_comm,
      FreeGroup.lift_apply_of, FreeGroup.lift_apply_of, Function.comp_apply, hcσ, inv_mul_cancel]
  have hprod : FreeGroup.lift (c ∘ Fin.castSucc) = (ψ.comp π).prod (FreeGroup.lift p) :=
    FreeGroup.ext_hom _ _ fun r => by
      rw [FreeGroup.lift_apply_of, Function.comp_apply, hcast, MonoidHom.prod_apply,
        FreeGroup.lift_apply_of]
      rfl
  have hloopc : ∀ i, FreeGroup.lift c (Dichromatic.loopWord w' (f i).castSucc) = 1 := fun i => by
    have hB : (ψ.comp π) (Dichromatic.loopWord w (f i)) = 1 := hr (Sum.inr i)
    have hfi : a (f i) = P i := by
      rw [ha]
      show Function.extend f P 0 (f i) + (Pi.single e₀ z : Fin (N + 1) → ℤ) (f i) = P i
      rw [hinj.extend_apply, Pi.single_eq_of_ne fun h : f i = e₀ => hfe i (h ▸
        Equiv.Perm.SameCycle.refl _ _), add_zero]
    rw [(hcol c).1, ← prod_filter_sameCycle _ _ fun r => c (Fin.last (N + 1)) ^ a r,
      Finset.prod_eq_single (f i), hprod, MonoidHom.prod_apply, hB, hclast, hfi]
    · refine Prod.ext ((one_mul _).trans (one_zpow _)) (Multiplicative.toAdd.injective ?_)
      simp [P]
    · intro r hr hri
      have hr' := (Finset.mem_filter.1 hr).2
      have h0 : a r = 0 := by
        rw [ha]
        show Function.extend f P 0 r + (Pi.single e₀ z : Fin (N + 1) → ℤ) r = 0
        rw [Function.extend_apply' _ _ _ fun ⟨i', hi'⟩ => hri (by rw [← hi', hf i i' (hi' ▸ hr')]),
          Pi.single_eq_of_ne (by rintro rfl; exact hfe i hr'), add_zero]
        rfl
      rw [h0, zpow_zero]
    · exact fun h => (h (Finset.mem_filter.2
        ⟨Finset.mem_univ _, Equiv.Perm.SameCycle.refl _ _⟩)).elim
  -- the group with the new strand
  have hπr : ∀ i, π (Sum.elim (Braid.artinRelator w) (fun i => Dichromatic.loopWord w (f i)) i) =
      1 := fun i => by
    rw [← MonoidHom.mem_ker, hker]
    exact Subgroup.subset_normalClosure ⟨i, rfl⟩
  set r' : Fin (N + 1 + 1) ⊕ Fin k → FreeGroup (Fin (N + 1 + 1)) :=
    Sum.elim (Braid.artinRelator w') fun i => Dichromatic.loopWord w' (f i).castSucc with hr'
  obtain ⟨j, hj, hjs, hjker⟩ := exists_monoidHom_presentedGroup (r' := r') hπ hker
    (by
      rintro (r | i)
      · exact ⟨Sum.inl r.castSucc, hrel r⟩
      · exact ⟨Sum.inr i, hloop (f i)⟩)
    (by
      rintro (r | i)
      · induction r using Fin.lastCases with
        | last => exact (congrArg π hrel0).trans (map_one π)
        | cast r => exact (congrArg π (hrel r)).trans (hπr (Sum.inl r))
      · exact (congrArg π (hloop (f i))).trans (hπr (Sum.inr i)))
  -- its colours
  let K : Multiplicative (Fin n → ℤ) × Multiplicative ℤ →* Multiplicative (Fin (n + 1) → ℤ) :=
    MonoidHom.mk' (fun x => Multiplicative.ofAdd
      (Fin.snoc (α := fun _ => ℤ) x.1.toAdd x.2.toAdd)) fun x y => by
        refine Multiplicative.toAdd.injective (funext fun i => ?_)
        induction i using Fin.lastCases <;> simp
  let F : (Fin (n + 1) → ℤ) →+ (Fin n → ℤ) :=
    AddMonoidHom.pi fun i => Pi.evalAddMonoidHom (fun _ : Fin (n + 1) => ℤ) i.castSucc
  have hFK : ∀ x, F (K x).toAdd = x.1.toAdd := fun x => funext fun i =>
    Fin.snoc_castSucc (α := fun _ => ℤ) _ _ i
  let ψ' : PresentedGroup (Set.range r') →* Multiplicative (Fin (n + 1) → ℤ) :=
    K.comp (PresentedGroup.toGroup (f := c) (by
      rintro _ ⟨r | i, rfl⟩
      · exact hrelc r
      · exact hloopc i))
  have hψ'mk : ∀ y, ψ' (PresentedGroup.mk _ y) = K (FreeGroup.lift c y) := fun y => rfl
  have hKlast : ∀ x, (K x).toAdd (Fin.last n) = x.2.toAdd := fun x =>
    Fin.snoc_last (α := fun _ => ℤ) _ _
  have hK1 : ∀ x, K x = 1 → x = 1 := fun x hx => Prod.ext
    (Multiplicative.toAdd.injective ((hFK x).symm.trans (by rw [hx]; exact map_zero F)))
    (Multiplicative.toAdd.injective ((hKlast x).symm.trans (by rw [hx]; rfl)))
  have hψ' : Function.Surjective ψ' := fun y => by
    obtain ⟨g, hg⟩ := hψ (Multiplicative.ofAdd (F y.toAdd))
    obtain ⟨x, rfl⟩ := hπ g
    refine ⟨PresentedGroup.mk _ (FreeGroup.map Fin.castSucc x * FreeGroup.of (Fin.last (N + 1)) ^
      ((FreeGroup.lift p x).toAdd - y.toAdd (Fin.last n))), ?_⟩
    have h1 : FreeGroup.lift c (FreeGroup.map Fin.castSucc x) =
        (Multiplicative.ofAdd (F y.toAdd), FreeGroup.lift p x) := by
      rw [FreeGroup.lift_eq_prod_map, FreeGroup.map.comp, ← FreeGroup.lift_eq_prod_map, hprod,
        MonoidHom.prod_apply, MonoidHom.comp_apply, hg]
    rw [hψ'mk, map_mul, h1, map_zpow, FreeGroup.lift_apply_of, hclast]
    refine Multiplicative.toAdd.injective (funext fun i => ?_)
    induction i using Fin.lastCases with
    | last =>
      rw [hKlast]
      simp
    | cast i =>
      refine (congrFun (hFK _) i).trans ?_
      simp [F]
  have hcomp : ψ.comp j = (AddMonoidHom.toMultiplicative F).comp ψ' := by
    refine PresentedGroup.ext fun r => ?_
    refine Eq.trans ?_ (congrArg Multiplicative.ofAdd (hFK (FreeGroup.lift c (.of r)))).symm
    rw [FreeGroup.lift_apply_of]
    refine (congrArg ψ (hj (FreeGroup.of r))).trans ?_
    induction r using Fin.lastCases with
    | last =>
      rw [keepGen_of_notMem (by simp), map_one, map_one, hclast]
      rfl
    | cast r =>
      rw [keepGen_of_apply (Fin.castSucc_injective _), hcast]
      rfl
  have hne : ∀ r, ψ' (PresentedGroup.mk _ (FreeGroup.of r)) ≠ 1 := fun r h => by
    have h1 : FreeGroup.lift c (FreeGroup.of r) = 1 := hK1 _ h
    rw [FreeGroup.lift_apply_of] at h1
    induction r using Fin.lastCases with
    | last =>
      rw [hclast] at h1
      have := congrArg Multiplicative.toAdd (congrArg Prod.snd h1)
      simp at this
    | cast r =>
      rw [hcast] at h1
      have h2 : χ r = 1 := congrArg Prod.fst h1
      have h3 : p r = 1 := congrArg Prod.snd h1
      simp [p, h2] at h3
  have hsingle : ∀ (e : Fin (N + 1)) (i : Fin n),
      ψ (π (FreeGroup.of e)) = Multiplicative.ofAdd (-Pi.single i 1) →
        (ψ' (PresentedGroup.mk _ (FreeGroup.of e.castSucc))).toAdd = -Pi.single i.castSucc 1 := by
    intro e i he
    have he' : χ e ≠ 1 := fun h => by
      have := congrFun (congrArg Multiplicative.toAdd (he.symm.trans h)) i
      simp at this
    rw [hψ'mk, FreeGroup.lift_apply_of, hcast]
    funext l
    induction l using Fin.lastCases with
    | last =>
      rw [hKlast]
      simp [p, he']
    | cast l =>
      refine (congrFun (hFK _) l).trans ?_
      rw [show χ e = _ from he]
      simp [Pi.single_apply, Fin.castSucc_inj]
  -- the symmetry with the new strand, and without it
  have := isGCDMonoid_int_pi n
  have := isNoetherianRing_int_pi n
  have := isGCDMonoid_int_pi (n + 1)
  have := isNoetherianRing_int_pi (n + 1)
  obtain ⟨Δ', hΔ'⟩ := Module.exists_isOrder (R := AddMonoidAlgebra ℤ (Fin (n + 1) → ℤ))
    (M := MultiModule ψ' hψ')
  have hcyc : ∀ r s : Fin (N + 1), (Braid.strandPerm w').SameCycle r.castSucc s.castSucc →
      (Braid.strandPerm w).SameCycle r s := fun r s h =>
    (Braid.sameCycle_map_liftLetter_castSucc w r s).1 (hσ ▸ h)
  have hlast : ∀ r : Fin (N + 1), ¬ (Braid.strandPerm w').SameCycle (Fin.last (N + 1)) r.castSucc :=
    fun r h => (Fin.castSucc_lt_last r).ne' ((Braid.sameCycle_map_liftLetter_last w).1 (hσ ▸ h))
  have hmk : (PresentedGroup.mk (Set.range r')).ker = Subgroup.normalClosure (Set.range r') :=
    QuotientGroup.ker_mk' _
  have hrelp : IsRelPrime
      (single (ψ' (PresentedGroup.mk _ (FreeGroup.of e₀.castSucc))).toAdd 1 - 1 :
        AddMonoidAlgebra ℤ (Fin (n + 1) → ℤ))
      (single (ψ' (PresentedGroup.mk _ (FreeGroup.of e₁.castSucc))).toAdd 1 - 1) := by
    rw [hsingle e₀ i₀ he₀, hsingle e₁ i₁ he₁]
    exact isRelPrime_single_neg_sub_one fun h => hi (Fin.castSucc_injective n h)
  have hsym := associated_mapDomain_neg_of_forall_ne (fun i i' h => hf i i' (hcyc _ _ h))
    (PresentedGroup.mk_surjective _) hmk hψ' hne (fun i h => hfe i (hcyc _ _ h)) hrelp hΔ'
  have hψ'last : (ψ' (PresentedGroup.mk _ (FreeGroup.of (Fin.last (N + 1))))).toAdd =
      -Pi.single (Fin.last n) 1 := by
    rw [hψ'mk, FreeGroup.lift_apply_of, hclast]
    funext l
    induction l using Fin.lastCases with
    | last =>
      rw [hKlast]
      simp
    | cast l =>
      refine (congrFun (hFK _) l).trans ?_
      simp
  have hψj : ∀ r : Fin (N + 1), ψ (j (PresentedGroup.mk _ (FreeGroup.of r.castSucc))) =
      ψ (π (FreeGroup.of r)) := fun r => by rw [hj, keepGen_of_apply (Fin.castSucc_injective _)]
  have hred := associated_mapDomain_of_isRelPrime (fun i i' h => hf i i' (hcyc _ _ h))
    (PresentedGroup.mk_surjective _) hmk (b := Fin.last (N + 1)) (fun i h => hlast (f i) h.symm) hjs
    hjker hψ' hψ hcomp (a := e₀.castSucc) (a' := e₁.castSucc) (fun i h => hfe i (hcyc _ _ h))
    (hlast e₀) (hlast e₁) (by
      rw [hsingle e₀ i₀ he₀, hψ'last]
      exact isRelPrime_single_neg_sub_one (Fin.castSucc_lt_last i₀).ne) (by
      rw [hψj, hψj, he₀, he₁]
      exact isRelPrime_single_neg_sub_one hi) (by
      rw [hψj, he₀]
      intro h
      have := congrFun ((single_left_inj (one_ne_zero (α := ℤ))).1 (sub_eq_zero.1 h)) i₀
      simp at this) hΔ' hΔ
  have hl : ψ (j (PresentedGroup.mk _ (Dichromatic.loopWord w' (Fin.last (N + 1))))) ≠ 1 := by
    have h : ψ (j (PresentedGroup.mk _ (Dichromatic.loopWord w' (Fin.last (N + 1))))) =
        (FreeGroup.lift c (Dichromatic.loopWord w' (Fin.last (N + 1)))).1 :=
      (DFunLike.congr_fun hcomp _).trans (congrArg Multiplicative.ofAdd (hFK _))
    rw [h, (hcol c).2, Prod.fst_prod]
    simp only [hcast, hχσ, Prod.pow_fst]
    exact hz
  refine associated_mapDomain_neg_of_mul (associated_mapDomain_neg_single_sub_one _) (fun h => hl
    (Multiplicative.toAdd.injective ((single_left_inj (one_ne_zero (α := ℤ))).1
      (sub_eq_zero.1 h)))) ?_
  refine ((hred.symm.map (mapDomainRingHom ℤ
    (negAddMonoidHom : (Fin n → ℤ) →+ (Fin n → ℤ)))).trans (Associated.of_eq ?_)).trans
      ((hsym.map (mapDomainRingHom ℤ F)).trans hred)
  exact (mapDomain_mapDomain' _ _ _).trans ((congrArg (mapDomain · Δ')
    (funext fun s => (map_neg F s).symm)).trans (mapDomain_mapDomain' _ _ _).symm)

end NewStrand

end FurtherTheorems.Torres
