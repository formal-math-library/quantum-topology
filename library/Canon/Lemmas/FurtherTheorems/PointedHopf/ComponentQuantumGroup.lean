import Canon.Lemmas.FurtherTheorems.PointedHopf.Subword
import Canon.Lemmas.QuantumGroup.DeConciniKacSpecialization
import Canon.Lemmas.QuantumGroup.HighestWeight.RootLattice
import Canon.Lemmas.QuantumGroup.PBW.BraidImages
import Canon.Lemmas.QuantumGroup.Presentation

/-!
# The quantum group of a component

Let a set of vertices of a Cartan datum have no edges to the other vertices.  The quantized
enveloping algebra for the Cartan datum of these vertices maps to that of the whole datum and is a
retract of it.  The same holds for the values of the De Concini–Kac forms.

## Main statements

* `FurtherTheorems.PointedHopf.exists_uqRestr`, `exists_uqIncl`: the retraction and the inclusion.
* `FurtherTheorems.PointedHopf.exists_specRestr`, `exists_specIncl`: those of the De Concini–Kac forms.
-/

noncomputable section

open QuantumGroup QuantumGroup.Uq

namespace FurtherTheorems.PointedHopf

section Map

variable {ι κ : Type*} {C : CartanDatum ι} {C' : CartanDatum κ} (k : Type*) [Field k] (ζ : kˣ)

/-- A homomorphism of quantized enveloping algebras over `k(v)` that keeps the De Concini–Kac forms
gives one of their values at `ζ`. -/
theorem exists_specMap
    (φ : Uq (RatFunc k) (genericParameter k) (RootDatum.rootLattice C) →ₐ[RatFunc k]
      Uq (RatFunc k) (genericParameter k) (RootDatum.rootLattice C'))
    (hE : ∀ i, φ (Uq.E _ _ _ i) ∈ Uq.deConciniKacForm k k (RootDatum.rootLattice C'))
    (hF : ∀ i, φ (Uq.F _ _ _ i) ∈ Uq.deConciniKacForm k k (RootDatum.rootLattice C'))
    (hK : ∀ μ, φ (Uq.K _ _ _ μ) ∈ Uq.deConciniKacForm k k (RootDatum.rootLattice C')) :
    ∃ f : deConciniKacSpecialization k C ζ →ₐ[k] deConciniKacSpecialization k C' ζ,
      ∀ x y, φ (Subtype.val x) = Subtype.val y →
        f (deConciniKacSpecialization.mk k C ζ x) = deConciniKacSpecialization.mk k C' ζ y := by
  have hφ : ∀ x ∈ Uq.deConciniKacForm k k (RootDatum.rootLattice C),
      φ x ∈ Uq.deConciniKacForm k k (RootDatum.rootLattice C') := fun x hx => by
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      obtain (⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨μ, rfl⟩ := hx
      exacts [hE i, hF i, hK μ]
    | algebraMap r =>
      rw [IsScalarTower.algebraMap_apply _ (RatFunc k) (Uq _ _ _), φ.commutes]
      exact (Uq.deConciniKacForm k k (RootDatum.rootLattice C')).algebraMap_mem r
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy
  let ψ : deConciniKacFormBase k (RootDatum.rootLattice C) →ₐ[k]
      deConciniKacFormBase k (RootDatum.rootLattice C') :=
    ((φ.restrictScalars k).comp (deConciniKacFormBase k _).val).codRestrict _ fun x => hφ x x.2
  have hψ (x y) (h : φ (Subtype.val x) = Subtype.val y) : ψ x = y := Subtype.ext h
  obtain ⟨f, hf, -⟩ := deConciniKacSpecialization.existsUnique_lift k C ζ
    ((deConciniKacSpecialization.mk k C' ζ).comp ψ)
    ((congrArg (deConciniKacSpecialization.mk k C' ζ)
      (hψ _ (deConciniKacParameter k _) (φ.commutes _))).trans
        (deConciniKacSpecialization.mk_parameter k C' ζ))
  exact ⟨f, fun x y h => (DFunLike.congr_fun hf x).trans
    (congrArg (deConciniKacSpecialization.mk k C' ζ) (hψ x y h))⟩

end Map

variable {ι : Type*} {p : ι → Prop} {C : CartanDatum ι}

/-- The part of a basis element on the vertices with a property. -/
theorem subtypeDomain_single [DecidablePred p] (j : ι) (n : ℤ) :
    (Finsupp.single j n).subtypeDomain p =
      if h : p j then Finsupp.single ⟨j, h⟩ n else 0 := by
  classical
  by_cases h : p j
  · rw [dif_pos h]
    refine Finsupp.ext fun a => ?_
    rw [Finsupp.subtypeDomain_apply, Finsupp.single_apply, Finsupp.single_apply]
    exact if_congr ⟨fun e => Subtype.ext e, fun e => congrArg Subtype.val e⟩ rfl rfl
  · rw [dif_neg h]
    refine Finsupp.ext fun a => ?_
    have hne : (a : ι) ≠ j := fun e => h (e ▸ a.2)
    rw [Finsupp.subtypeDomain_apply, Finsupp.single_eq_of_ne hne]
    rfl

variable [DecidablePred p] (hp : ∀ i j, p i → ¬p j → C.cartan i j = 0)
include hp

/-- The pairings on the vertices with the property only see these vertices. -/
theorem pairing_subtypeDomain (i : {i // p i}) (μ : ι →₀ ℤ) :
    (RootDatum.rootLattice (restrictCartan C p)).pairing i (μ.subtypeDomain p) =
      (RootDatum.rootLattice C).pairing i μ := by
  refine DFunLike.congr_fun (f := ((RootDatum.rootLattice (restrictCartan C p)).pairing i).comp
    (Finsupp.subtypeDomainAddMonoidHom (M := ℤ) (p := p))) (Finsupp.addHom_ext fun j n => ?_) μ
  change (RootDatum.rootLattice _).pairing i ((Finsupp.single j n).subtypeDomain p) = _
  rw [subtypeDomain_single, rootLattice_pairing_single]
  by_cases hj : p j
  · rw [dif_pos hj, rootLattice_pairing_single]
    rfl
  · rw [dif_neg hj, map_zero, C.cartan_eq_zero_symm (hp i j i.2 hj), mul_zero, mul_zero]

variable (K : Type*) [Field K] (q : Kˣ)

/-- The quantum group retracts onto that of the vertices with the property. -/
theorem exists_uqRestr : ∃ f : Uq K q (RootDatum.rootLattice C) →ₐ[K]
      Uq K q (RootDatum.rootLattice (restrictCartan C p)),
    (∀ i, f (Uq.E K q _ i) = if h : p i then Uq.E K q _ ⟨i, h⟩ else 0) ∧
    (∀ i, f (Uq.F K q _ i) = if h : p i then Uq.F K q _ ⟨i, h⟩ else 0) ∧
    ∀ μ, f (Uq.K K q _ μ) = Uq.K K q _ (μ.subtypeDomain p) := by
  have hserre : ∀ (x : {i // p i} → Uq K q (RootDatum.rootLattice (restrictCartan C p))),
      (∀ i j, i ≠ j → qSerre K (q ^ (restrictCartan C p).d i) ((restrictCartan C p).serreExp i j)
        (x i) (x j) = 0) →
      ∀ i j, i ≠ j → qSerre K (q ^ C.d i) (C.serreExp i j) (if h : p i then x ⟨i, h⟩ else 0)
        (if h : p j then x ⟨j, h⟩ else 0) = 0 := by
    intro x hx i j hij
    by_cases hj : p j
    · by_cases hi : p i
      · have h := hx ⟨i, hi⟩ ⟨j, hj⟩ fun e => hij (congrArg Subtype.val e)
        rw [restrictCartan_d, CartanDatum.serreExp, restrictCartan_cartan] at h
        rw [dif_pos hi, dif_pos hj]
        exact h
      · have h0 := C.cartan_eq_zero_symm (hp j i hj hi)
        simp [qSerre, CartanDatum.serreExp, h0, hi, Finset.sum_range_succ]
    · simp [qSerre, hj]
  refine ⟨Uq.lift (fun i => if h : p i then Uq.E K q _ ⟨i, h⟩ else 0)
    (fun i => if h : p i then Uq.F K q _ ⟨i, h⟩ else 0) (fun μ => Uq.K K q _ (μ.subtypeDomain p))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_, ?_, ?_, ?_⟩
  · rw [Finsupp.subtypeDomain_zero, K_zero]
  · intro μ ν
    rw [K_mul_K, ← Finsupp.subtypeDomain_add]
  · intro μ i
    by_cases hi : p i
    · rw [dif_pos hi, K_mul_E, pairing_subtypeDomain hp ⟨i, hi⟩]
    · rw [dif_neg hi, mul_zero, zero_mul, smul_zero]
  · intro μ i
    by_cases hi : p i
    · rw [dif_pos hi, K_mul_F, pairing_subtypeDomain hp ⟨i, hi⟩]
    · rw [dif_neg hi, mul_zero, zero_mul, smul_zero]
  · intro i
    rw [LatticeDatum.rootLattice_root, ← Finsupp.single_neg, subtypeDomain_single,
      subtypeDomain_single]
    by_cases hi : p i
    · simp only [dif_pos hi]
      have h := Uq.E_mul_F_sub (k := K) (q := q) (R := RootDatum.rootLattice (restrictCartan C p))
        ⟨i, hi⟩
      rw [LatticeDatum.rootLattice_root, ← Finsupp.single_neg, restrictCartan_d] at h
      exact h
    · simp [hi]
  · intro i j hij
    by_cases hi : p i
    · by_cases hj : p j
      · rw [dif_pos hi, dif_pos hj]
        exact Uq.E_mul_F_comm fun e => hij (congrArg Subtype.val e)
      · rw [dif_neg hj, mul_zero, zero_mul]
    · rw [dif_neg hi, mul_zero, zero_mul]
  · exact hserre _ fun i j hij => Uq.qSerre_E hij
  · exact hserre _ fun i j hij => Uq.qSerre_F hij
  · intro i; rw [lift_E]
  · intro i; rw [lift_F]
  · intro μ; rw [lift_K]

/-- The quantum group of the vertices with the property maps to that of the whole datum. -/
theorem exists_uqIncl : ∃ f : Uq K q (RootDatum.rootLattice (restrictCartan C p)) →ₐ[K]
      Uq K q (RootDatum.rootLattice C),
    (∀ i, f (Uq.E K q _ i) = Uq.E K q _ (i : ι)) ∧ (∀ i, f (Uq.F K q _ i) = Uq.F K q _ (i : ι)) ∧
    ∀ μ, f (Uq.K K q _ μ) = Uq.K K q _ (μ.mapDomain Subtype.val) := by
  have hpair : ∀ (μ : {i // p i} →₀ ℤ) (i : {i // p i}),
      (RootDatum.rootLattice C).pairing i (μ.mapDomain Subtype.val) =
        (RootDatum.rootLattice (restrictCartan C p)).pairing i μ := fun μ i => by
    rw [← pairing_subtypeDomain hp]
    congr 1
    exact Finsupp.ext fun a => by
      rw [Finsupp.subtypeDomain_apply, Finsupp.mapDomain_apply Subtype.val_injective]
  refine ⟨Uq.lift (fun i => Uq.E K q _ (i : ι)) (fun i => Uq.F K q _ (i : ι))
    (fun μ => Uq.K K q _ (μ.mapDomain Subtype.val)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_, ?_, ?_, ?_⟩
  · rw [Finsupp.mapDomain_zero, K_zero]
  · intro μ ν
    rw [K_mul_K, ← Finsupp.mapDomain_add]
  · intro μ i
    rw [K_mul_E, hpair]
  · intro μ i
    rw [K_mul_F, hpair]
  · intro i
    rw [LatticeDatum.rootLattice_root, ← Finsupp.single_neg, Finsupp.mapDomain_single,
      Finsupp.mapDomain_single, restrictCartan_d]
    have h := Uq.E_mul_F_sub (k := K) (q := q) (R := RootDatum.rootLattice C) i
    rwa [LatticeDatum.rootLattice_root, ← Finsupp.single_neg] at h
  · intro i j hij
    exact Uq.E_mul_F_comm (Subtype.coe_injective.ne hij)
  · intro i j hij
    rw [restrictCartan_d, CartanDatum.serreExp, restrictCartan_cartan]
    exact Uq.qSerre_E (Subtype.coe_injective.ne hij)
  · intro i j hij
    rw [restrictCartan_d, CartanDatum.serreExp, restrictCartan_cartan]
    exact Uq.qSerre_F (Subtype.coe_injective.ne hij)
  · intro i; rw [lift_E]
  · intro i; rw [lift_F]
  · intro μ; rw [lift_K]

variable {k : Type*} [Field k] (ζ : kˣ)

/-- The specialised form of the vertices with the property is a retract of that of the whole
datum. -/
theorem exists_specRestr : ∃ f : deConciniKacSpecialization k C ζ →ₐ[k]
      deConciniKacSpecialization k (restrictCartan C p) ζ,
    (∀ i : {i // p i}, f (deConciniKacSpecialization.E k C ζ i) =
      deConciniKacSpecialization.E k (restrictCartan C p) ζ i) ∧
    (∀ i : {i // p i}, f (deConciniKacSpecialization.F k C ζ i) =
      deConciniKacSpecialization.F k (restrictCartan C p) ζ i) ∧
    ∀ μ, f (deConciniKacSpecialization.K k C ζ μ) =
      deConciniKacSpecialization.K k (restrictCartan C p) ζ (μ.subtypeDomain p) := by
  obtain ⟨φ, hE, hF, hK⟩ := exists_uqRestr hp (RatFunc k) (genericParameter k)
  obtain ⟨f, hf⟩ := exists_specMap k ζ φ
    (fun i => by
      rw [hE]
      split_ifs
      exacts [E_mem_deConciniKacFormBase k _ _, zero_mem _])
    (fun i => by
      rw [hF]
      split_ifs
      exacts [F_mem_deConciniKacFormBase k _ _, zero_mem _])
    fun μ => hK μ ▸ K_mem_deConciniKacFormBase k _ _
  exact ⟨f, fun i => hf _ _ ((hE i).trans (dif_pos i.2)),
    fun i => hf _ _ ((hF i).trans (dif_pos i.2)), fun μ => hf _ _ (hK μ)⟩

/-- The specialised form of the vertices with the property maps to that of the whole datum. -/
theorem exists_specIncl : ∃ f : deConciniKacSpecialization k (restrictCartan C p) ζ →ₐ[k]
      deConciniKacSpecialization k C ζ,
    (∀ i, f (deConciniKacSpecialization.E k (restrictCartan C p) ζ i) =
      deConciniKacSpecialization.E k C ζ i) ∧
    (∀ i, f (deConciniKacSpecialization.F k (restrictCartan C p) ζ i) =
      deConciniKacSpecialization.F k C ζ i) ∧
    ∀ μ, f (deConciniKacSpecialization.K k (restrictCartan C p) ζ μ) =
      deConciniKacSpecialization.K k C ζ (μ.mapDomain Subtype.val) := by
  obtain ⟨φ, hE, hF, hK⟩ := exists_uqIncl hp (RatFunc k) (genericParameter k)
  obtain ⟨f, hf⟩ := exists_specMap k ζ φ (fun i => hE i ▸ E_mem_deConciniKacFormBase k _ _)
    (fun i => hF i ▸ F_mem_deConciniKacFormBase k _ _)
    fun μ => hK μ ▸ K_mem_deConciniKacFormBase k _ _
  exact ⟨f, fun i => hf _ _ (hE i), fun i => hf _ _ (hF i), fun μ => hf _ _ (hK μ)⟩

end FurtherTheorems.PointedHopf
