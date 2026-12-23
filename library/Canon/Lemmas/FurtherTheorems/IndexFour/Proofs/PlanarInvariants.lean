import Canon.Lemmas.FurtherTheorems.IndexFour.PlanarPresentation
import Canon.Lemmas.Subfactor.TowerPresentationUnique
import Canon.Lemmas.Subfactor.TowerRotationExpectation
import Canon.Subfactor.SmallIndex.Proofs.GroupSpin.LatticeTransfer
import Canon.Subfactor.SmallIndex.Proofs.IndexFiveQuarter.FreeComposition.Rank
import Canon.Subfactor.SmallIndex.Proofs.IndexFiveQuarter.FreeCompositionSeparation
import Canon.Subfactor.SmallIndex.Proofs.StandardInvariant
import Canon.Subfactor.TowerPlanarAlgebra

/-!
# Standard invariants and planar algebras

The standard invariants of two extremal inclusions are isomorphic exactly when the planar algebras
of their Jones towers are.

## Main results

* `FurtherTheorems.IndexFour.haveIsomorphicStandardInvariants_iff`.
-/

namespace FurtherTheorems.IndexFour

open PlanarAlgebraB Subfactor
open Subfactor.Tower (relativeCommutantUnion lattice cexp lexp)

section Union

variable {R B B' : Type*} [CommRing R] [StarRing R] [Ring B] [StarRing B] [Algebra R B]
  [StarModule R B] [Ring B'] [StarRing B'] [Algebra R B'] [StarModule R B']

/-- Isomorphisms of the terms of two increasing sequences of star-subalgebras, each extending the
one before, are restrictions of an isomorphism of the unions. -/
theorem exists_starAlgEquiv_iSup {S : ℕ → StarSubalgebra R B} {S' : ℕ → StarSubalgebra R B'}
    (hS : Monotone S) (hS' : Monotone S') (θ : ∀ k, S k ≃⋆ₐ[R] S' k)
    (hθ : ∀ k (x : S k) (y : S (k + 1)), (y : B) = x → (θ (k + 1) y : B') = θ k x) :
    ∃ φ : (⨆ k, S k : StarSubalgebra R B) ≃⋆ₐ[R] (⨆ k, S' k : StarSubalgebra R B'),
      ∀ k (z : (⨆ k, S k : StarSubalgebra R B)) (x : S k), (z : B) = x → (φ z : B') = θ k x := by
  have hcoh : ∀ k l, k ≤ l → ∀ (x : S k) (y : S l), (y : B) = x → (θ l y : B') = θ k x := by
    intro k l hkl
    induction l, hkl using Nat.le_induction with
    | base => exact fun x y hxy => by rw [Subtype.ext hxy]
    | succ l hkl ih =>
      exact fun x y hxy => (hθ l ⟨x, hS hkl x.2⟩ y hxy).trans (ih x _ rfl)
  have hmem : ∀ x : (⨆ k, S k : StarSubalgebra R B), ∃ k, (x : B) ∈ S k := fun x => by
    simpa [← SetLike.mem_coe, StarSubalgebra.coe_iSup_of_directed hS.directed_le] using x.2
  have hmem' : ∀ x : (⨆ k, S' k : StarSubalgebra R B'), ∃ k, (x : B') ∈ S' k := fun x => by
    simpa [← SetLike.mem_coe, StarSubalgebra.coe_iSup_of_directed hS'.directed_le] using x.2
  let K : ℕ → Subalgebra R B := fun k => (S k).toSubalgebra
  have hK : Monotone K := fun _ _ h => hS h
  let ψ : (⨆ k, S k : StarSubalgebra R B) →ₐ[R] B' :=
    Subalgebra.iSupLift K hK.directed_le
      (fun k => ((S' k).subtype.comp (θ k : S k →⋆ₐ[R] S' k)).toAlgHom)
      (fun i j h => AlgHom.ext fun x => by
        rcases le_total i j with hij | hij
        · exact (hcoh i j hij x ⟨x, h x.2⟩ rfl).symm
        · exact hcoh j i hij ⟨x, h x.2⟩ x rfl)
      (⨆ k, S k : StarSubalgebra R B).toSubalgebra fun x hx => by
        obtain ⟨k, hk⟩ := hmem ⟨x, hx⟩
        exact le_iSup K k hk
  have hψ : ∀ k (z : (⨆ k, S k : StarSubalgebra R B)) (x : S k), (z : B) = x → ψ z = θ k x := by
    intro k z x hx
    have hzk : (z : B) ∈ K k := hx ▸ x.2
    exact (Subalgebra.iSupLift_of_mem (K := K) z hzk).trans
      (congrArg (fun y => (θ k y : B')) (Subtype.ext hx))
  let φ : (⨆ k, S k : StarSubalgebra R B) →⋆ₐ[R] (⨆ k, S' k : StarSubalgebra R B') :=
    { ψ.codRestrict (⨆ k, S' k : StarSubalgebra R B').toSubalgebra fun z => by
        obtain ⟨k, hk⟩ := hmem z
        rw [hψ k z ⟨z, hk⟩ rfl]
        exact le_iSup S' k (θ k ⟨z, hk⟩).2 with
      map_star' := fun z => Subtype.ext (by
        obtain ⟨k, hk⟩ := hmem z
        show ψ (star z) = star (ψ z)
        rw [hψ k z ⟨z, hk⟩ rfl, hψ k (star z) (star ⟨z, hk⟩) rfl, map_star]
        rfl) }
  refine ⟨StarAlgEquiv.ofBijective φ ⟨(injective_iff_map_eq_zero φ).2 fun z hz => ?_,
    fun w => ?_⟩, hψ⟩
  · obtain ⟨k, hk⟩ := hmem z
    have h1 : (θ k ⟨z, hk⟩ : B') = 0 := (hψ k z ⟨z, hk⟩ rfl).symm.trans (congrArg Subtype.val hz)
    have h2 : (⟨z, hk⟩ : S k) = 0 := (θ k).injective ((Subtype.ext h1).trans (map_zero _).symm)
    exact Subtype.ext (congrArg (fun y : S k => (y : B)) h2)
  · obtain ⟨k, hk⟩ := hmem' w
    let x : S k := (θ k).symm ⟨w, hk⟩
    exact ⟨⟨x, le_iSup S k x.2⟩, Subtype.ext ((hψ k _ x rfl).trans
      (congrArg Subtype.val ((θ k).apply_symm_apply ⟨w, hk⟩)))⟩

end Union

universe u v u' v'

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N M : VonNeumannAlgebra H} {δ : ℝ}
  {B : Type v} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
  {T : ℕ → StarSubalgebra ℂ B} {e : ℕ → B} {tr : B →ₗ[ℂ] ℂ}
  {incl : ∀ k, relativeCommutant (T 0) (T k) →ₐ[ℂ] relativeCommutant (T 0) (T (k + 1))}
  {Ψ : Presentation ℂ (fun k => relativeCommutant (T 0) (T k))
    (fun k => relativeCommutant (T 0) (T k)) incl}
  {K : Type u'} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {P Q : VonNeumannAlgebra K}
  {B' : Type v'} [Ring B'] [StarRing B'] [Algebra ℂ B'] [StarModule ℂ B']
  {T' : ℕ → StarSubalgebra ℂ B'} {e' : ℕ → B'} {tr' : B' →ₗ[ℂ] ℂ}
  {incl' : ∀ k, relativeCommutant (T' 0) (T' k) →ₐ[ℂ] relativeCommutant (T' 0) (T' (k + 1))}
  {Ψ' : Presentation ℂ (fun k => relativeCommutant (T' 0) (T' k))
    (fun k => relativeCommutant (T' 0) (T' k)) incl'}

/-- Two inclusions have isomorphic standard invariants exactly when the lattices of relative
commutants of their Jones towers are isomorphic. -/
theorem haveIsomorphicStandardInvariants_iff_lattice (hJ : IsJonesTower N M T e tr)
    (hJ' : IsJonesTower P Q T' e' tr') :
    HaveIsomorphicStandardInvariants N M P Q ↔ (lattice hJ).Isomorphic (lattice hJ') := by
  refine ⟨FarTopology.Subfactor.FreeComposition.isomorphic_lattice_of_haveIsomorphic hJ hJ',
    fun h => ?_⟩
  obtain ⟨𝔄, i₁, i₂, i₃, i₄, G, hG⟩ := SmallIndexSubfactors.exists_standardInvariant
    hJ.isIIOneFactor_fst hJ.isIIOneFactor_snd hJ.le hJ.index_ne_top
  obtain ⟨𝔅, j₁, j₂, j₃, j₄, G', hG'⟩ := SmallIndexSubfactors.exists_standardInvariant
    hJ'.isIIOneFactor_fst hJ'.isIIOneFactor_snd hJ'.le hJ'.index_ne_top
  exact ⟨𝔄, 𝔅, i₁, i₂, i₃, i₄, j₁, j₂, j₃, j₄, G, G', hG, hG',
    ((FarTopology.Subfactor.FreeComposition.isomorphic_lattice_of_isStandardInvariant
      hJ hG).symm.trans h).trans
      (FarTopology.Subfactor.FreeComposition.isomorphic_lattice_of_isStandardInvariant hJ' hG')⟩

/-- Closing the last string in the planar algebra of a tower is `δ` times the conditional
expectation of the tower. -/
theorem toFun_closeRight_eq_cexp (hΨ : IsTowerPlanarAlgebra N M δ T e tr Ψ) {k : ℕ}
    (S : TangleB (fun k => relativeCommutant (T 0) (T k)) false (k + 1) (k + 1)) :
    (Ψ.toFun k (MonoidAlgebra.of ℂ _ S.closeRight) : B) =
      (δ : ℂ) • cexp T tr k (Ψ.toFun (k + 1) (MonoidAlgebra.of ℂ _ S)) := by
  obtain ⟨⟨hJ, -⟩, -, hbox, -, E', E, -, hE, hval⟩ := hΨ
  rw [IsAlgebraicJonesTower.toFun_closeRight Ψ (fun k x => (hbox k x).1)
    (fun k x => (hval k x).2), Tower.apply_eq_cexp hJ.isAlgebraic (hE k)
    (Tower.mem_of_mem_relativeCommutant (Ψ.toFun (k + 1) (MonoidAlgebra.of ℂ _ S)).2)]

/-- Closing the first string in the planar algebra of a tower is `δ` times the first vertical
expectation of the tower. -/
theorem toFun_capLeft_eq_lexp (hΨ : IsTowerPlanarAlgebra N M δ T e tr Ψ) {k : ℕ}
    (S : TangleB (fun k => relativeCommutant (T 0) (T k)) false (k + 1) (k + 1)) :
    (Ψ.toFun (k + 1) (MonoidAlgebra.of ℂ _ S.capLeft) : B) =
      (δ : ℂ) • lexp T e tr 0 (Ψ.toFun (k + 1) (MonoidAlgebra.of ℂ _ S)) := by
  obtain ⟨⟨hJ, hext, -⟩, -, hbox, -, E', E, hE', -, hval⟩ := hΨ
  have h := hJ.isAlgebraic
  set x := Ψ.toFun (k + 1) (MonoidAlgebra.of ℂ _ S) with hx
  have hx0 := (Tower.mem_relativeCommutant_iff.1 x.2).2
  have hl := Tower.lexp_mem_relativeCommutant h (Nat.le_add_left 1 k) x.2
  rw [Ψ.toFun_capLeft_congr (hx.symm.trans (hbox (k + 1) x).1.symm), (hval k x).1,
    (hE' (k + 1)).apply_eq_of_forall_tr_mul x.2 hl fun z hz => ?_]
  have hz1 := (Tower.mem_relativeCommutant_iff.1 hz).2
  rw [← Tower.lexp_mul_left h hz1 hx0, Tower.tr_lexp_of_isExtremal hJ hext 0
    (mul_mem (Tower.mem_relativeCommutant_of_le (h.mono 0) le_rfl hz) x.2)]

/-- Extremal inclusions with isomorphic lattices of relative commutants have isomorphic planar
algebras. -/
theorem arePlanarIsomorphic_of_lattice (hΨ : IsTowerPlanarAlgebra N M δ T e tr Ψ)
    (hΨ' : IsTowerPlanarAlgebra P Q δ T' e' tr' Ψ')
    (h : (lattice hΨ.1.1).Isomorphic (lattice hΨ'.1.1)) : ArePlanarIsomorphic Ψ Ψ' := by
  have hT := hΨ.1.1.isAlgebraic
  have hT' := hΨ'.1.1.isAlgebraic
  obtain ⟨φ, hmem, he, hR, hL⟩ := h
  have hle : ∀ k, relativeCommutant (T 0) (T k) ≤ relativeCommutantUnion T :=
    Tower.relativeCommutant_le_iSup hT 0
  have hle' : ∀ k, relativeCommutant (T' 0) (T' k) ≤ relativeCommutantUnion T' :=
    Tower.relativeCommutant_le_iSup hT' 0
  let κ₀ : ∀ k, relativeCommutant (T 0) (T k) →⋆ₐ[ℂ] relativeCommutant (T' 0) (T' k) := fun k =>
    (((StarSubalgebra.subtype _).comp (φ : _ →⋆ₐ[ℂ] relativeCommutantUnion T')).comp
      (StarSubalgebra.inclusion (hle k))).codRestrict _ fun x => (hmem 0 k _).1 x.2
  have hκ₀ : ∀ k, Function.Bijective (κ₀ k) := fun k => by
    refine ⟨fun x y hxy => ?_, fun y => ?_⟩
    · have h1 : φ (StarSubalgebra.inclusion (hle k) x) = φ (StarSubalgebra.inclusion (hle k) y) :=
        Subtype.ext (congrArg (fun w : relativeCommutant (T' 0) (T' k) => (w : B')) hxy)
      exact Subtype.ext
        (congrArg (fun z : relativeCommutantUnion T => (z : B)) (φ.injective h1))
    · have h1 := φ.apply_symm_apply ⟨y, hle' k y.2⟩
      exact ⟨⟨φ.symm ⟨y, hle' k y.2⟩, (hmem 0 k _).2 (by rw [h1]; exact y.2)⟩,
        Subtype.ext (congrArg (fun z : relativeCommutantUnion T' => (z : B')) h1)⟩
  let κ : ∀ k, relativeCommutant (T 0) (T k) ≃⋆ₐ[ℂ] relativeCommutant (T' 0) (T' k) := fun k =>
    StarAlgEquiv.ofBijective (κ₀ k) (hκ₀ k)
  have hκ : ∀ k (x : relativeCommutant (T 0) (T k)) (z : relativeCommutantUnion T),
      (z : B) = x → (κ k x : B') = φ z := by
    rintro k x ⟨z, hz⟩ rfl
    rfl
  have hδ : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hΨ.1.2.2.1.ne'
  refine ⟨κ, fun k x => (hΨ'.2.2.1 k x).1, fun k S => ?_⟩
  have key := Ψ'.map_toFun_relabel Ψ (fun k => (κ k).toAlgEquiv) (fun k => (κ k).symm)
    (fun k l => ?_) (fun k i hi hik => Subtype.ext ?_) (fun k x => Subtype.ext ?_)
    (fun k S S' hS => Subtype.ext ?_) (fun k S S' hS => Subtype.ext ?_) (fun k q hq => ?_) k
    (TangleB.relabel (fun j x => κ j x) S)
  · simp only [(hΨ.2.2.1 _ _).1]
    rw [TangleB.relabel_relabel] at key
    simp only [StarAlgEquiv.symm_apply_apply, TangleB.relabel_id] at key
    exact key
  · rw [(hΨ.2.2.1 _ _).1, (hΨ'.2.2.1 _ _).1]
    exact (κ k).apply_symm_apply l
  · rw [hΨ'.2.2.2.1 k i hi hik]
    refine (hκ k _ ((δ : ℂ) • (lattice hΨ.1.1).e i) (hΨ.2.2.2.1 k i hi hik).symm).trans ?_
    rw [map_smul, he]
    rfl
  · rw [(hΨ'.2.2.1 _ _).2.1]
    exact (hκ (k + 1) _ ⟨x, hle k x.2⟩ (hΨ.2.2.1 k x).2.1.symm).trans (hκ k x _ rfl).symm
  · rw [toFun_closeRight_eq_cexp hΨ', ← hS]
    let a := Ψ.toFun (k + 1) (MonoidAlgebra.of ℂ _ S)
    let x : (lattice hΨ.1.1).alg 0 (k + 1) := ⟨⟨a, hle _ a.2⟩, a.2⟩
    refine (hκ k _ ((δ : ℂ) • (lattice hΨ.1.1).condR 0 k x)
      (toFun_closeRight_eq_cexp hΨ S).symm).trans ?_
    rw [map_smul, hR 0 k x ⟨φ x, (hmem 0 (k + 1) x).1 x.2⟩ rfl]
    rfl
  · rw [toFun_capLeft_eq_lexp hΨ', ← hS]
    let a := Ψ.toFun (k + 1) (MonoidAlgebra.of ℂ _ S)
    let x : (lattice hΨ.1.1).alg 0 (k + 1) := ⟨⟨a, hle _ a.2⟩, a.2⟩
    refine (hκ (k + 1) _ ((δ : ℂ) • (lattice hΨ.1.1).condL 0 (k + 1) x)
      (toFun_capLeft_eq_lexp hΨ S).symm).trans ?_
    rw [map_smul, hL 0 (k + 1) x ⟨φ x, (hmem 0 (k + 1) x).1 x.2⟩ rfl]
    rfl
  · have h1 : Ψ'.toFun k (MonoidAlgebra.of ℂ _
        (1 : TangleB (fun k => relativeCommutant (T' 0) (T' k)) false (k + 1) (k + 1)).closeRight) =
        (δ : ℂ) • 1 := by
      refine Subtype.ext ((toFun_closeRight_eq_cexp hΨ' 1).trans ?_)
      rw [Ψ'.toFun_of_one]
      exact congrArg ((δ : ℂ) • ·) (Tower.cexp_of_mem hT' (one_mem _))
    rw [h1, smul_mul_assoc, one_mul] at hq
    exact (smul_eq_zero.1 hq).resolve_left hδ

/-- Extremal inclusions with isomorphic planar algebras have isomorphic lattices of relative
commutants. -/
theorem isomorphic_lattice_of_arePlanarIsomorphic (hΨ : IsTowerPlanarAlgebra N M δ T e tr Ψ)
    (hΨ' : IsTowerPlanarAlgebra P Q δ T' e' tr' Ψ') (h : ArePlanarIsomorphic Ψ Ψ') :
    (lattice hΨ.1.1).Isomorphic (lattice hΨ'.1.1) := by
  have hT := hΨ.1.1.isAlgebraic
  have hT' := hΨ'.1.1.isAlgebraic
  have hδ : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hΨ.1.2.2.1.ne'
  obtain ⟨θ, -, hθ⟩ := h
  simp only [(hΨ.2.2.1 _ _).1] at hθ
  have hincl : ∀ k (x : relativeCommutant (T 0) (T k)) (y : relativeCommutant (T 0) (T (k + 1))),
      (y : B) = x → (θ (k + 1) y : B') = θ k x := fun k x y hxy => by
    have h1 := hθ (k + 1) (TangleB.box x).addStrand
    rw [TangleB.relabel_addStrand, TangleB.relabel_box, Ψ.map_addStrand, Ψ'.map_addStrand,
      (hΨ.2.2.1 k x).1, (hΨ'.2.2.1 k _).1] at h1
    rw [show y = incl k x from Subtype.ext (hxy.trans (hΨ.2.2.1 k x).2.1.symm)]
    exact (congrArg Subtype.val h1).trans (hΨ'.2.2.1 k _).2.1
  obtain ⟨φ, hφ⟩ := exists_starAlgEquiv_iSup
    (monotone_nat_of_le_succ fun k _ hx =>
      Tower.mem_relativeCommutant_of_le le_rfl (hT.mono k) hx)
    (monotone_nat_of_le_succ fun k _ hx =>
      Tower.mem_relativeCommutant_of_le le_rfl (hT'.mono k) hx) θ hincl
  have hmem : ∀ j x, x ∈ (lattice hΨ.1.1).alg 0 j ↔ φ x ∈ (lattice hΨ'.1.1).alg 0 j := by
    refine fun j x => ⟨fun hx => ?_, fun hx => ?_⟩
    · rw [Tower.mem_lattice_alg, hφ j x ⟨x, hx⟩ rfl]
      exact (θ j ⟨x, hx⟩).2
    · let y : relativeCommutant (T 0) (T j) := (θ j).symm ⟨φ x, hx⟩
      have h1 : φ ⟨y, Tower.relativeCommutant_le_iSup hT 0 j y.2⟩ = φ x :=
        Subtype.ext ((hφ j _ y rfl).trans
          (congrArg Subtype.val ((θ j).apply_symm_apply ⟨φ x, hx⟩)))
      exact φ.injective h1 ▸ y.2
  have hL : ∀ j (x : (lattice hΨ.1.1).alg 0 j) (y : (lattice hΨ'.1.1).alg 0 j), φ x = y →
      φ ((lattice hΨ.1.1).condL 0 j x) = (lattice hΨ'.1.1).condL 0 j y := by
    intro j x y hxy
    cases j with
    | zero =>
      rw [(lattice hΨ.1.1).condL_of_mem 0 0 x, (lattice hΨ'.1.1).condL_of_mem 0 0 y, hxy]
      · rw [(lattice hΨ'.1.1).alg_eq_bot 1 0 (Nat.zero_le 1),
          ← (lattice hΨ'.1.1).alg_eq_bot 0 0 le_rfl]
        exact y.2
      · rw [(lattice hΨ.1.1).alg_eq_bot 1 0 (Nat.zero_le 1),
          ← (lattice hΨ.1.1).alg_eq_bot 0 0 le_rfl]
        exact x.2
    | succ k =>
      let a : relativeCommutant (T 0) (T (k + 1)) := ⟨x, x.2⟩
      have ha : (θ (k + 1) a : B') = y := (hφ (k + 1) x a rfl).symm.trans (congrArg Subtype.val hxy)
      have h1 := congrArg Subtype.val (hθ (k + 1) (TangleB.box a).capLeft)
      rw [TangleB.relabel_capLeft, TangleB.relabel_box, toFun_capLeft_eq_lexp hΨ',
        (hΨ'.2.2.1 _ _).1] at h1
      have h2 := hφ (k + 1) ((δ : ℂ) • (lattice hΨ.1.1).condL 0 (k + 1) x)
        (Ψ.toFun (k + 1) (MonoidAlgebra.of ℂ _ (TangleB.box a).capLeft))
        (by rw [toFun_capLeft_eq_lexp hΨ, (hΨ.2.2.1 _ _).1]; rfl)
      rw [map_smul] at h2
      refine Subtype.ext (smul_right_injective B' hδ ((h2.trans h1).trans ?_))
      show (δ : ℂ) • lexp T' e' tr' 0 (θ (k + 1) a : B') = _
      rw [ha]
      rfl
  refine Tower.lattice_isomorphic_of_forall hΨ.1.1 hΨ'.1.1 φ (fun j => ?_) (fun i hi j x => ?_) hL
  · cases j with
    | zero => rw [(lattice hΨ.1.1).e_zero, (lattice hΨ'.1.1).e_zero, map_zero]
    | succ j =>
      have h1 := congrArg Subtype.val (hθ (j + 2) (TangleB.jonesE (j + 2) (j + 1)))
      rw [TangleB.relabel_jonesE, hΨ'.2.2.2.1 _ _ (by omega) (by omega)] at h1
      have h2 := hφ (j + 2) ((δ : ℂ) • (lattice hΨ.1.1).e (j + 1))
        (Ψ.toFun (j + 2) (MonoidAlgebra.of ℂ _ (TangleB.jonesE (j + 2) (j + 1))))
        (hΨ.2.2.2.1 _ _ (by omega) (by omega)).symm
      rw [map_smul] at h2
      exact Subtype.ext (smul_right_injective B' hδ (h2.trans h1))
  · obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · exact hmem j x
    · refine ⟨fun hx => ?_, fun hx => ?_⟩
      · have hx0 := (lattice hΨ.1.1).alg_mono 1 j 0 j (Nat.zero_le 1) le_rfl hx
        have h1 := hL j ⟨x, hx0⟩ ⟨φ x, (hmem j x).1 hx0⟩ rfl
        rw [(lattice hΨ.1.1).condL_of_mem 0 j _ hx] at h1
        exact h1 ▸ ((lattice hΨ'.1.1).condL 0 j _).2
      · have hx0 := (hmem j x).2 ((lattice hΨ'.1.1).alg_mono 1 j 0 j (Nat.zero_le 1) le_rfl hx)
        have h1 := hL j ⟨x, hx0⟩ ⟨φ x, (hmem j x).1 hx0⟩ rfl
        rw [(lattice hΨ'.1.1).condL_of_mem 0 j _ hx] at h1
        exact φ.injective h1 ▸ ((lattice hΨ.1.1).condL 0 j _).2

/-- **The standard invariant of an extremal inclusion is its planar algebra.** Two extremal
inclusions of the same index have isomorphic standard invariants exactly when the planar algebras
of their Jones towers are isomorphic. -/
theorem haveIsomorphicStandardInvariants_iff (hΨ : IsTowerPlanarAlgebra N M δ T e tr Ψ)
    (hΨ' : IsTowerPlanarAlgebra P Q δ T' e' tr' Ψ') :
    HaveIsomorphicStandardInvariants N M P Q ↔ ArePlanarIsomorphic Ψ Ψ' :=
  (haveIsomorphicStandardInvariants_iff_lattice hΨ.1.1 hΨ'.1.1).trans
    ⟨arePlanarIsomorphic_of_lattice hΨ hΨ', isomorphic_lattice_of_arePlanarIsomorphic hΨ hΨ'⟩

end FurtherTheorems.IndexFour
