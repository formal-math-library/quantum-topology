/-
Kashiwara's crystals `B(∞)` and `B(λ)` in the two parts of the library.
-/
import Canon.Lemmas.Crystal.BasisCrystal
import Canon.Lemmas.Crystal.Transport
import Canon.Lemmas.Links3.Proofs.Crystal.Basic
import Canon.Lemmas.Links3.Proofs.Crystal.HighestWeightCrystal
import Canon.Lemmas.Links3.Proofs.Crystal.HighestWeightPart
import Canon.Other.Proofs.QuantumGroup.Crystal.Global
import Canon.Published3.Crystal.KashiwaraCrystal

/-!
# Kashiwara's crystals `B(∞)` and `B(λ)` in the two parts of the library

`Canon.Crystal.IsInfinityCrystal` says that a crystal on the set `B(∞)` of classes in
`L(∞) / q L(∞)` is Kashiwara's crystal `B(∞)`; `Published3.IsInfinityCrystal` says this of a crystal
on any set.  For the simple roots and coroots of a weight lattice, the second holds for the crystals
that are isomorphic to one with the first.  The same is true for the crystals `B(λ)` of the
highest weight modules.

## Main results

* `Published3.Links.KashiwaraCrystal.isInfinityCrystal_iff`: the crystal `B(∞)`.
* `Published3.Links.KashiwaraCrystal.isModuleCrystal_iff`: the crystals `B(λ)`.
-/

noncomputable section

namespace Published3.Links.KashiwaraCrystal

open QuantumGroup Canon.CrystalLattice
open scoped Pointwise

section Induced

variable {I P : Type*} [AddCommGroup P] {α : I → P} {h : I → P →+ ℤ}
  {V : Type*} [AddCommGroup V] [Module (RatFunc ℚ) V] {e f : I → Module.End (RatFunc ℚ) V}
  {L : Submodule Crystal.regularAtZero V}

/-! ### Crystals induced by operators -/

/-- A crystal that is isomorphic to one induced by operators is induced by them. -/
theorem isInducedBy_comp_symm {B B' : Type*} {K : AbstractCrystal α h B}
    {K' : AbstractCrystal α h B'}
    {S : Set (↥L ⧸ Submodule.comap L.subtype ((RatFunc.X : RatFunc ℚ) • L))}
    {ψ : B → ↥L ⧸ Submodule.comap L.subtype ((RatFunc.X : RatFunc ℚ) • L)} {θ : B ≃ B'}
    (hθ : K.IsIso K' θ) (hψ : IsInducedBy K e f L S ψ) :
    IsInducedBy K' e f L S (ψ ∘ θ.symm) := by
  have key (o : Option B) : (o.map θ).elim 0 (ψ ∘ θ.symm) = o.elim 0 ψ := by
    cases o <;> simp
  refine ⟨hψ.1.comp θ.symm.injective, (θ.symm.surjective.range_comp ψ).trans hψ.2.1,
    fun i b x hx => ?_⟩
  have he := hθ.2.2.2.1 i (θ.symm b)
  have hf := hθ.2.2.2.2 i (θ.symm b)
  rw [θ.apply_symm_apply] at he hf
  rw [he, hf, key, key]
  exact hψ.2.2 i (θ.symm b) x hx

/-- A crystal can be carried over to every set with an injective map that has the same range as a
given injective map of the crystal. -/
theorem exists_isIso_comp_symm_eq {B B' Y : Type*} (K : AbstractCrystal α h B) {ψ : B → Y}
    (hψ : Function.Injective ψ) {r : B' → Y} (hr : Function.Injective r)
    (hrange : Set.range r = Set.range ψ) :
    ∃ (K' : AbstractCrystal α h B') (θ : B ≃ B'), K.IsIso K' θ ∧ ψ ∘ θ.symm = r :=
  let θ := (Equiv.ofInjective r hr).trans
    ((Equiv.setCongr hrange).trans (Equiv.ofInjective ψ hψ).symm)
  ⟨K.ofEquiv θ, θ.symm, (K.isIso_ofEquiv θ).symm,
    funext fun _ => Equiv.apply_ofInjective_symm hψ _⟩

/-! ### Weights of classes -/

/-- Let a lattice be spanned by the vectors `f i₁ ⋯ f iᵣ v`, each of them in a member of an
independent family `U` of subspaces.  The nonzero class `b` of such a vector contains a vector of a
subspace `U ν` with `g ν = p` exactly when `g ν = p` for every vector of a subspace `U ν` that it
contains. -/
theorem exists_mem_iff {ω Q : Type*} {U : ω → Submodule (RatFunc ℚ) V} (hU : iSupIndep U) {v : V}
    {d : List I → ω} (hd : ∀ w, (w.map f).prod v ∈ U (d w))
    (hL : L = Submodule.span Crystal.regularAtZero (Set.range fun w : List I => (w.map f).prod v))
    {b : ↥L ⧸ Submodule.comap L.subtype ((RatFunc.X : RatFunc ℚ) • L)} (h0 : b ≠ 0)
    (hb : ∃ w : List I, ∃ x : L, (x : V) = (w.map f).prod v ∧ Submodule.Quotient.mk x = b)
    (g : ω → Q) (p : Q) :
    (∃ ν, g ν = p ∧ ∃ x : L, (x : V) ∈ U ν ∧ Submodule.Quotient.mk x = b) ↔
      ∀ (x : L) (ν : ω), Submodule.Quotient.mk x = b → (x : V) ∈ U ν → p = g ν := by
  have hL' : L ≤ ⨆ ν, L ⊓ (U ν).restrictScalars Crystal.regularAtZero := by
    refine hL.le.trans (Submodule.span_le.2 ?_)
    rintro _ ⟨w, rfl⟩
    exact Submodule.mem_iSup_of_mem (d w) ⟨hL ▸ Submodule.subset_span ⟨w, rfl⟩, hd w⟩
  constructor
  · rintro ⟨μ, rfl, x, hx, rfl⟩ y ν hy hν
    exact congrArg g (Crystal.eq_of_mk_eq_of_mem hU hL' hx hν
      ((Crystal.mk_eq_mk_iff _ _).1 hy.symm) (mt (Crystal.mk_eq_zero_iff x).2 h0))
  · obtain ⟨w, x, hx, rfl⟩ := hb
    exact fun h => ⟨d w, (h x _ rfl (hx ▸ hd w)).symm, x, hx ▸ hd w, rfl⟩

/-! ### Maps of classes induced by operators -/

variable {M : Type*} [AddCommGroup M] [Module (RatFunc ℚ) M]
  {L₀ : Submodule Canon.regularAtZero M} (E : M ≃ₗ[RatFunc ℚ] V) (lat : L₀ ≃ L)
  (red : Reduction L₀ ≃+ (↥L ⧸ Submodule.comap L.subtype ((RatFunc.X : RatFunc ℚ) • L)))
  (hlat : ∀ x, (lat x : V) = E x) (hred : ∀ x, red (reduce x) = Submodule.Quotient.mk (lat x))
  {S : Set (Reduction L₀)}
include hlat hred

/-- A map of classes is induced by an operator on one of two isomorphic lattices exactly when it is
induced by the corresponding operator on the other. -/
theorem isInducedMap_iff {φ : M →ₗ[RatFunc ℚ] M} {Φ : Module.End (RatFunc ℚ) V}
    (hφ : ∀ x, E (φ x) = Φ (E x)) (o : S → Option S) :
    IsInducedMap φ L₀ S o ↔ ∀ (b : S) (x : L), Submodule.Quotient.mk x = red b →
      ∃ y : L, (y : V) = Φ x ∧ (o b).elim 0 (fun c => red c) = Submodule.Quotient.mk y := by
  have ho (b : S) : (o b).elim 0 (fun c => red c) = red ((o b).elim 0 Subtype.val) := by
    cases o b with
    | none => exact (map_zero red).symm
    | some c => rfl
  refine forall_congr' fun b => lat.forall_congr fun {x} => ?_
  rw [← hred, red.injective.eq_iff, ho, hlat, ← hφ]
  refine imp_congr_right fun _ => ⟨fun ⟨h, hb⟩ => ⟨lat ⟨φ x, h⟩, hlat _, by rw [← hred, hb]⟩,
    fun ⟨y, hy, hb⟩ => ?_⟩
  obtain ⟨y, rfl⟩ := lat.surjective y
  have hyx : φ x = y := E.injective (hy.symm.trans (hlat y))
  exact ⟨hyx ▸ y.2, (red.injective ((hb.trans (hred y).symm))).symm ▸ congrArg _ (Subtype.ext hyx)⟩

/-- A crystal on a set of classes is induced by operators exactly when its operators are the induced
maps. -/
theorem isInducedBy_iff {φe φf : I → M →ₗ[RatFunc ℚ] M} (he : ∀ i x, E (φe i x) = e i (E x))
    (hf : ∀ i x, E (φf i x) = f i (E x))
    {S' : Set (↥L ⧸ Submodule.comap L.subtype ((RatFunc.X : RatFunc ℚ) • L))} (hS : red '' S = S')
    (K : AbstractCrystal α h S) :
    IsInducedBy K e f L S' (fun b => red b) ↔
      (∀ i, IsInducedMap (φe i) L₀ S (K.e i)) ∧ ∀ i, IsInducedMap (φf i) L₀ S (K.f i) := by
  simp only [isInducedMap_iff E lat red hlat hred (he _),
    isInducedMap_iff E lat red hlat hred (hf _)]
  exact ⟨fun h => ⟨fun i b x hx => (h.2.2 i b x hx).1, fun i b x hx => (h.2.2 i b x hx).2⟩,
    fun h => ⟨red.injective.comp Subtype.val_injective, (Set.image_eq_range _ _).symm.trans hS,
      fun i b x hx => ⟨h.1 i b x hx, h.2 i b x hx⟩⟩⟩

end Induced

variable {I : Type*} {C : CartanDatum I} {P : Type*} [AddCommGroup P] (W : WeightLattice C P)
variable {B : Type*} {K : AbstractCrystal W.root W.coroot B}

/-! ### The crystal `B(∞)` -/

/-- A nonzero vector of the part of weight `μ` of the negative half has a degree `ν` with
`-∑ i, ν i • α_i = μ`. -/
theorem mem_negativeHalfWeightPart_iff {x : Canon.NegativeHalf C.toOther} (hx : x ≠ 0) (μ : P) :
    x ∈ (HighestWeightCrystal.rootDatum W).negativeHalfWeightPart μ ↔
      ∃ ν : I →₀ ℕ, (-ν.sum fun i n => n • W.root i) = μ ∧
        x ∈ Canon.NegativeHalf.weightSpace ν := by
  have hg (ν : I →₀ ℕ) : (HighestWeightCrystal.rootDatum W).natRootHom ν =
      ν.sum fun i n => n • W.root i := by
    rw [Canon.RootDatum.natRootHom, Canon.RootDatum.rootHom, Finsupp.linearCombination_apply,
      Finsupp.sum_mapRange_index (by simp)]
    simp
  simp only [← hg]
  refine ⟨fun h => ?_, fun ⟨ν, hν, h⟩ =>
    Submodule.mem_iSup_of_mem ν (Submodule.mem_iSup_of_mem hν h)⟩
  by_cases h' : ∃ ν, -(HighestWeightCrystal.rootDatum W).natRootHom ν = μ
  · obtain ⟨ν, hν⟩ := h'
    refine ⟨ν, hν, (iSup₂_le fun ν' h' => ?_ : _ ≤ Canon.NegativeHalf.weightSpace ν) h⟩
    rw [Canon.RootDatum.natRootHom_injective _ W.linearIndependent_root
      (neg_injective (h'.trans hν.symm))]
  · exact absurd ((Submodule.mem_bot (RatFunc ℚ)).1
      ((iSup₂_le fun ν hν => absurd ⟨ν, hν⟩ h' : _ ≤ (⊥ : Submodule _ _)) h)) hx

/-- An element of `B(∞)` is the class of a vector of weight `μ` exactly when `μ` is the weight of
every homogeneous vector of its class. -/
theorem exists_mem_negativeHalfWeightPart_iff (b : Canon.NegativeHalf.crystalSet C.toOther)
    (μ : P) :
    (∃ x : Canon.NegativeHalf.crystalLattice C.toOther, (x : Canon.NegativeHalf C.toOther) ∈
      (HighestWeightCrystal.rootDatum W).negativeHalfWeightPart μ ∧ reduce x = b) ↔
    ∀ (x : LusztigAlgebraB.crystalLattice C) (ν : I →₀ ℕ),
      Submodule.Quotient.mk x = NegativeCrystal.reductionEquiv C b →
        (x : LusztigAlgebraB C) ∈ LusztigAlgebraB.weightSpace C ν →
          μ = -ν.sum fun i n => n • W.root i := by
  classical
  have hb := (NegativeCrystal.image_crystalSet C).le ⟨b.1, b.2, rfl⟩
  refine Iff.trans ?_ (exists_mem_iff
    (LusztigAlgebraB.isInternal_weightSpace C).submodule_iSupIndep
    (LusztigAlgebraB.kashiwaraF_monomial_mem_weightSpace C) rfl hb.1 hb.2 _ _)
  have h0 (x : Canon.NegativeHalf.crystalLattice C.toOther) (hx : reduce x = b) :
      (x : Canon.NegativeHalf C.toOther) ≠ 0 := fun h0 =>
    b.2.1 (hx.symm.trans (congrArg reduce (Subtype.ext h0)))
  constructor
  · rintro ⟨x, hx, hxb⟩
    obtain ⟨ν, hν, hx⟩ := (mem_negativeHalfWeightPart_iff W (h0 x hxb) _).1 hx
    exact ⟨ν, hν, NegativeCrystal.latticeEquiv C x,
      (CanonicalBasis.ofOther_mem_weightSpace_iff C ν _).2 hx,
      (NegativeCrystal.reductionEquiv_reduce C x).symm.trans (congrArg _ hxb)⟩
  · rintro ⟨ν, hν, x, hx, hxb⟩
    obtain ⟨x, rfl⟩ := (NegativeCrystal.latticeEquiv C).surjective x
    have hxb := (NegativeCrystal.reductionEquiv C).injective
      ((NegativeCrystal.reductionEquiv_reduce C x).trans hxb)
    exact ⟨x, (mem_negativeHalfWeightPart_iff W (h0 x hxb) _).2
      ⟨ν, hν, (CanonicalBasis.ofOther_mem_weightSpace_iff C ν _).1 hx⟩, hxb⟩

/-- A crystal on the set `B(∞)` has the property `Canon.Crystal.IsInfinityCrystal` exactly when it
is the official crystal `B(∞)` for the isomorphism of the quotients `L(∞) / q L(∞)`. -/
theorem isInfinityCrystal_equivAbstract_iff (K : Canon.Crystal (HighestWeightCrystal.rootDatum W)
      (Canon.NegativeHalf.crystalSet C.toOther)) :
    K.IsInfinityCrystal ↔ (Crystal.equivAbstract K).IsUpperNormal ∧
      IsInducedBy (Crystal.equivAbstract K) (LusztigAlgebraB.kashiwaraE C)
        (LusztigAlgebraB.kashiwaraF C) (LusztigAlgebraB.crystalLattice C)
        (LusztigAlgebraB.crystal C) (fun b => NegativeCrystal.reductionEquiv C b) ∧
      ∀ (b : Canon.NegativeHalf.crystalSet C.toOther) (x : LusztigAlgebraB.crystalLattice C)
        (ν : I →₀ ℕ), Submodule.Quotient.mk x = NegativeCrystal.reductionEquiv C b →
          (x : LusztigAlgebraB C) ∈ LusztigAlgebraB.weightSpace C ν →
            K.wt b = -ν.sum fun i n => n • W.root i := by
  have hw b := exists_mem_negativeHalfWeightPart_iff W b (K.wt b)
  have hi := isInducedBy_iff (LusztigAlgebraB.ofOther C).toLinearEquiv
    (NegativeCrystal.latticeEquiv C).toEquiv (NegativeCrystal.reductionEquiv C) (fun _ => rfl)
    (NegativeCrystal.reductionEquiv_reduce C) (KashiwaraHalf.ofOther_kashiwaraE C)
    (KashiwaraHalf.ofOther_kashiwaraF C) (NegativeCrystal.image_crystalSet C)
    (Crystal.equivAbstract K)
  have hε : (∀ i b, ∃ k : ℕ, K.eps i b = ((k : ℤ) : WithBot ℤ) ∧
      IsGreatest {m | K.ePow i m b ≠ none} k) ↔ (Crystal.equivAbstract K).IsUpperNormal := by
    simp only [Crystal.exists_isGreatest_iff, Set.mem_ofPred_eq, Crystal.ePow_eq]
    rfl
  exact ⟨fun ⟨_, h, he, hf, h'⟩ => ⟨hε.1 h', hi.2 ⟨he, hf⟩, fun b => (hw b).1 (h b)⟩,
    fun ⟨h', h, h₀⟩ => ⟨W.linearIndependent_root, fun b => (hw b).2 (h₀ b), (hi.1 h).1, (hi.1 h).2,
      hε.2 h'⟩⟩

/-- **The crystal `B(∞)`.**  The official crystals `B(∞)` of a weight lattice are the crystals that
are isomorphic to one on the set `B(∞)` with the property `Canon.Crystal.IsInfinityCrystal`. -/
theorem isInfinityCrystal_iff :
    IsInfinityCrystal W K ↔ ∃ K₀ : Canon.Crystal (HighestWeightCrystal.rootDatum W)
      (Canon.NegativeHalf.crystalSet C.toOther),
        K₀.IsInfinityCrystal ∧ ∃ θ, (Crystal.equivAbstract K₀).IsIso K θ := by
  constructor
  · rintro ⟨hn, ψ, hψ, hw⟩
    obtain ⟨K', θ, hθ, hr⟩ := exists_isIso_comp_symm_eq K hψ.1
      (r := fun b : Canon.NegativeHalf.crystalSet C.toOther => NegativeCrystal.reductionEquiv C b)
      ((NegativeCrystal.reductionEquiv C).injective.comp Subtype.val_injective)
      ((Set.image_eq_range _ _).symm.trans
        ((NegativeCrystal.image_crystalSet C).trans hψ.2.1.symm))
    exact ⟨Crystal.equivAbstract.symm K', (isInfinityCrystal_equivAbstract_iff W _).2
      ⟨hθ.isUpperNormal hn, hr ▸ isInducedBy_comp_symm hθ hψ, fun b x ν hx hν =>
        (hθ.symm.1 b).symm.trans (hw _ x ν (hx.trans (congrFun hr b).symm) hν)⟩, _, hθ.symm⟩
  · rintro ⟨K₀, h₀, θ, hθ⟩
    obtain ⟨hn, hψ, hw⟩ := (isInfinityCrystal_equivAbstract_iff W _).1 h₀
    exact ⟨hθ.isUpperNormal hn, _, isInducedBy_comp_symm hθ hψ, fun b x ν hx hν =>
      (hθ.symm.1 b).symm.trans (hw _ x ν hx hν)⟩

/-! ### The crystals `B(λ)` -/

variable (lam : P) (hlam : W.IsDominant lam)

/-- An element of `B(lam)` is the class of a vector of weight `μ` exactly when `μ` is the weight of
every weight vector of its class. -/
theorem exists_mem_highestWeightPart_iff
    (b : Canon.QuantumGroup.highestWeightCrystalSet C.toOther (IntegrableModule.labels W lam))
    (μ : P) :
    (∃ x : HighestWeightCrystal.otherLattice W lam, (x :
        Canon.QuantumGroup.HighestWeightModule C.toOther (IntegrableModule.labels W lam)) ∈
      (HighestWeightCrystal.rootDatum W).highestWeightPart ⟨lam, hlam⟩ μ ∧ reduce x = b) ↔
    ∀ (x : IntegrableModule.crystalLattice W lam hlam) (ν : P),
      Submodule.Quotient.mk x = HighestWeightCrystal.reductionEquiv W lam hlam b →
        (x : IntegrableModule W lam hlam) ∈
          weightSpace (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum
            (IntegrableModule W lam hlam) (AddMonoidHom.eval ν) →
          μ = ν := by
  have hb := (HighestWeightCrystal.image_highestWeightCrystalSet W lam hlam).le ⟨b.1, b.2, rfl⟩
  have hU : iSupIndep fun μ : P => weightSpace
      (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum
        (IntegrableModule W lam hlam) (AddMonoidHom.eval μ) :=
    (iSupIndep_weightSpace IntegrableModule.mk0_X_pow_ne_one).comp fun x y hxy => by
      have := W.free
      by_contra hne
      obtain ⟨h, hh⟩ := WeightLattice.exists_apply_ne_zero (sub_ne_zero.2 hne)
      exact hh (by rw [map_sub, sub_eq_zero]; exact DFunLike.congr_fun hxy h)
  refine Iff.trans ?_ (exists_mem_iff hU
    (HighestWeightCrystal.prod_kashiwaraF_mem_weightSpace W lam hlam) rfl hb.1 hb.2 id _)
  simp only [id, exists_eq_left]
  refine (HighestWeightCrystal.latticeEquiv W lam hlam).toEquiv.exists_congr fun x =>
    and_congr ?_ (HighestWeightCrystal.reductionEquiv W lam hlam).injective.eq_iff.symm
  rw [← HighestWeightPart.map_highestWeightPart_weightLattice]
  exact (HighestWeightLattice.ofOther W lam hlam).injective.mem_set_image.symm

/-- A crystal on the set `B(lam)` has the property `Canon.Crystal.IsHighestWeightBasisCrystal`
exactly when it is the official crystal `B(lam)` for the isomorphism of the quotients
`L(lam) / q L(lam)`. -/
theorem isModuleCrystal_equivAbstract_iff (K : Canon.Crystal (HighestWeightCrystal.rootDatum W)
      (Canon.QuantumGroup.highestWeightCrystalSet C.toOther
        ((HighestWeightCrystal.rootDatum W).dominantValues ⟨lam, hlam⟩))) :
    K.IsHighestWeightBasisCrystal (R := HighestWeightCrystal.rootDatum W) ⟨lam, hlam⟩ ↔
      (Crystal.equivAbstract K).IsNormal ∧
      IsInducedBy (Crystal.equivAbstract K) (W.kashiwaraE (IntegrableModule W lam hlam))
        (W.kashiwaraF (IntegrableModule W lam hlam)) (IntegrableModule.crystalLattice W lam hlam)
        (IntegrableModule.crystal W lam hlam)
        (fun b : Canon.QuantumGroup.highestWeightCrystalSet C.toOther
          (IntegrableModule.labels W lam) => HighestWeightCrystal.reductionEquiv W lam hlam b) ∧
      ∀ (b : Canon.QuantumGroup.highestWeightCrystalSet C.toOther (IntegrableModule.labels W lam))
        (x : IntegrableModule.crystalLattice W lam hlam) (μ : P),
        Submodule.Quotient.mk x = HighestWeightCrystal.reductionEquiv W lam hlam b →
          (x : IntegrableModule W lam hlam) ∈
            weightSpace (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum
              (IntegrableModule W lam hlam) (AddMonoidHom.eval μ) →
            K.wt b = μ := by
  have hw b := exists_mem_highestWeightPart_iff W lam hlam b (K.wt b)
  have hi := isInducedBy_iff (HighestWeightLattice.ofOther W lam hlam)
    (HighestWeightCrystal.latticeEquiv W lam hlam).toEquiv
    (HighestWeightCrystal.reductionEquiv W lam hlam) (fun _ => rfl) (fun _ => rfl)
    (HighestWeightLattice.ofOther_kashiwaraE W lam hlam)
    (HighestWeightLattice.ofOther_kashiwaraF W lam hlam)
    (HighestWeightCrystal.image_highestWeightCrystalSet W lam hlam) (Crystal.equivAbstract K)
  exact ⟨fun ⟨_, h, he, hf, hε⟩ => ⟨(Crystal.isSeminormal_iff K).1 hε, hi.2 ⟨he, hf⟩,
    fun b => (hw b).1 (h b)⟩, fun ⟨hε, h, h'⟩ => ⟨W.linearIndependent_root,
      fun b => (hw b).2 (h' b), (hi.1 h).1, (hi.1 h).2, (Crystal.isSeminormal_iff K).2 hε⟩⟩

/-- **The crystals `B(λ)`.**  The official crystals `B(lam)` of a dominant weight of a weight
lattice are the crystals that are isomorphic to one on the set `B(lam)` with the property
`Canon.Crystal.IsHighestWeightBasisCrystal`. -/
theorem isModuleCrystal_iff :
    IsModuleCrystal W lam hlam K ↔ ∃ K₀ : Canon.Crystal (HighestWeightCrystal.rootDatum W)
      (Canon.QuantumGroup.highestWeightCrystalSet C.toOther
        ((HighestWeightCrystal.rootDatum W).dominantValues ⟨lam, hlam⟩)),
        K₀.IsHighestWeightBasisCrystal (R := HighestWeightCrystal.rootDatum W) ⟨lam, hlam⟩ ∧
          ∃ θ, (Crystal.equivAbstract K₀).IsIso K θ := by
  constructor
  · rintro ⟨hn, ψ, hψ, hw⟩
    obtain ⟨K', θ, hθ, hr⟩ := exists_isIso_comp_symm_eq K hψ.1
      (r := fun b : Canon.QuantumGroup.highestWeightCrystalSet C.toOther
        (IntegrableModule.labels W lam) => HighestWeightCrystal.reductionEquiv W lam hlam b)
      ((HighestWeightCrystal.reductionEquiv W lam hlam).injective.comp Subtype.val_injective)
      ((Set.image_eq_range _ _).symm.trans
        ((HighestWeightCrystal.image_highestWeightCrystalSet W lam hlam).trans hψ.2.1.symm))
    exact ⟨Crystal.equivAbstract.symm K', (isModuleCrystal_equivAbstract_iff W lam hlam _).2
      ⟨hθ.isNormal hn, hr ▸ isInducedBy_comp_symm hθ hψ, fun b x ν hx hν =>
        (hθ.symm.1 b).symm.trans (hw _ x ν (hx.trans (congrFun hr b).symm) hν)⟩, _, hθ.symm⟩
  · rintro ⟨K₀, h₀, θ, hθ⟩
    obtain ⟨hn, hψ, hw⟩ := (isModuleCrystal_equivAbstract_iff W lam hlam _).1 h₀
    exact ⟨hθ.isNormal hn, _, isInducedBy_comp_symm hθ hψ, fun b x ν hx hν =>
      (hθ.symm.1 b).symm.trans (hw _ x ν hx hν)⟩

end Published3.Links.KashiwaraCrystal
