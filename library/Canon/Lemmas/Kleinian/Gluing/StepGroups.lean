/-
The groups of matrices of the pieces and discs along one step of gluing.
-/
import Canon.Lemmas.Hyperbolic.Reflection.TileStabiliser
import Canon.Lemmas.Kleinian.Gluing.DenseAttracting
import Canon.Lemmas.Kleinian.Gluing.DiscAction
import Canon.Lemmas.Kleinian.Gluing.FrontierRigidity
import Canon.Lemmas.Kleinian.Gluing.MatrixLift
import Canon.Lemmas.Kleinian.Gluing.NormalisedStab

/-!
# The groups of one step

At every parameter the matrices over a group of the setting are carried by one injective
homomorphism to matrices over the deformed group.  A torsion-free normal subgroup of finite index
then gives a discrete torsion-free group in which the elements that bring a point of a deformed
disc back into it are those of the stabiliser of the disc.  This part of a stabiliser lies in the
stabiliser of no other translate of a disc.

## Main definitions

* `Kleinian.Gluing.Setup.matrices`, `Kleinian.Gluing.Setup.discMatrices`: the matrices over the
  groups and over the stabilisers of the discs.
* `Kleinian.Gluing.Setup.IsTorsionFreePart`: torsion-free normal subgroups of finite index.
* `Kleinian.Gluing.Setup.IsDeformationHom`: the homomorphism at a parameter.

## Main results

* `Kleinian.Gluing.Setup.IsNormalisation.exists_torsionFreePart`,
  `Kleinian.Gluing.Setup.exists_deformationHom`: their existence.
* `Kleinian.Gluing.Setup.IsNormalisation.exists_notMem`: it misses other translates.
-/

noncomputable section

open Complex Filter Function Hyperbolic MeasureTheory Set Topology
open scoped MatrixGroups OnePoint
open MeasurableRiemann Kleinian.Deformation Kleinian.Teichmueller

namespace Kleinian.Gluing.Setup

variable {I J : Type*} (S : Setup I J)

/-- The matrices over a group of the setting. -/
def matrices (i : I) : Subgroup SL(2, ℂ) :=
  (S.frame i).group.comap (QuotientGroup.mk' (Subgroup.center SL(2, ℂ)))

/-- The matrices over the stabiliser of a disc. -/
def discMatrices (j : J) : Subgroup SL(2, ℂ) :=
  (S.discStab j).comap (QuotientGroup.mk' (Subgroup.center SL(2, ℂ)))

variable {S}

variable (S) in
/-- A normal subgroup of finite index of the matrices over a group, discrete and torsion free. -/
structure IsTorsionFreePart (i : I) (K : Subgroup SL(2, ℂ)) : Prop where
  /-- The part lies over the group. -/
  le : K ≤ S.matrices i
  /-- It is normal. -/
  conj_mem : ∀ g ∈ S.matrices i, ∀ a ∈ K, g * a * g⁻¹ ∈ K
  /-- It has finite index. -/
  relIndex_ne_zero : K.relIndex (S.matrices i) ≠ 0
  /-- It has no torsion. -/
  torsionFree : ∀ a ∈ K, ∀ m : ℕ, 0 < m → a ^ m = 1 → a = 1
  /-- It is discrete. -/
  discrete : DiscreteTopology K

variable {i : I}

/-- The deformed matrices of a group: injective, conjugate to the group and odd. -/
structure IsDeformationHom (z : Deformation (S.frame i)) (r : S.matrices i →* SL(2, ℂ)) : Prop where
  /-- The homomorphism is injective. -/
  injective : Injective r
  /-- It follows the deformation. -/
  conjugates : ∀ a : S.matrices i, Conjugates z.map
    ((a : SL(2, ℂ)) : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ)
    (r a : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ)
  /-- It keeps the central element. -/
  map_neg : ∀ a b : S.matrices i, (b : SL(2, ℂ)) = -a → r b = -r a

/-- **The deformed matrices** exist at every parameter. -/
theorem exists_deformationHom (z : Deformation (S.frame i)) :
    ∃ r : S.matrices i →* SL(2, ℂ), IsDeformationHom z r := by
  obtain ⟨r, hinj, hr, hneg⟩ := exists_hom_deformation (K := S.matrices i) (fun _ hg => hg) z
  exact ⟨r, hinj, hr, hneg⟩

variable {z : Deformation (S.frame i)} {r : S.matrices i →* SL(2, ℂ)} {K : Subgroup SL(2, ℂ)}
  {j k : J}

/-- The deformed part is torsion free. -/
theorem IsDeformationHom.torsionFree (hr : IsDeformationHom z r) (hK : S.IsTorsionFreePart i K) :
    ∀ g ∈ (K.subgroupOf (S.matrices i)).map r, ∀ m : ℕ, 0 < m → g ^ m = 1 → g = 1 := by
  rintro _ ⟨a, ha, rfl⟩ m hm hpow
  rw [← map_pow, ← map_one r] at hpow
  have h : (a : SL(2, ℂ)) ^ m = 1 := by simpa using congrArg Subtype.val (hr.injective hpow)
  rw [show a = 1 from Subtype.ext (hK.torsionFree _ ha m hm h), map_one]

/-- The deformed part is discrete. -/
theorem IsDeformationHom.discreteTopology (hr : IsDeformationHom z r)
    (hK : S.IsTorsionFreePart i K) :
    DiscreteTopology ((K.subgroupOf (S.matrices i)).map r) := by
  have := hK.discrete
  have h := discreteTopology_range_of_conjugates hK.torsionFree
    (r := r.comp (Subgroup.inclusion hK.le)) fun g => hr.conjugates (Subgroup.inclusion hK.le g)
  refine DiscreteTopology.of_subset h ?_
  rintro _ ⟨a, ha, rfl⟩
  exact ⟨⟨a, ha⟩, rfl⟩

/-- The deformed part is invariant under the deformed matrices. -/
theorem IsTorsionFreePart.conj_mem_map (hK : S.IsTorsionFreePart i K) (g : S.matrices i)
    {b : SL(2, ℂ)} (hb : b ∈ (K.subgroupOf (S.matrices i)).map r) :
    r g * b * (r g)⁻¹ ∈ (K.subgroupOf (S.matrices i)).map r := by
  obtain ⟨a, ha, rfl⟩ := hb
  refine ⟨g * a * g⁻¹, hK.conj_mem g g.2 a ha, ?_⟩
  rw [map_mul, map_mul, map_inv]

/-- The deformed matrices lie over the deformed group. -/
theorem IsDeformationHom.mem_deformedGroup (hr : IsDeformationHom z r) (a : S.matrices i) :
    (r a : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) ∈ z.deformedGroup :=
  ⟨_, a.2, hr.conjugates a⟩

variable {ℋ : GluingData I J} {n : I → SL(2, ℂ)} {Φ : J → OnePoint ℂ ≃ₜ OnePoint ℂ}

/-- The matrices of the data go to those of the setting. -/
theorem IsNormalisation.conj_mem_matrices (hN : S.IsNormalisation ℋ n Φ) {A : SL(2, ℂ)} :
    n i * A * (n i)⁻¹ ∈ S.matrices i ↔ moebius A ∈ ℋ.G i :=
  hN.mem_group i A

/-- The stabilisers of the data go to those of the setting. -/
theorem IsNormalisation.conj_mem_discMatrices (hN : S.IsNormalisation ℋ n Φ) (hS : S.IsValid)
    (hv : ℋ.IsValid) (hj : S.piece j = i) {A : SL(2, ℂ)} :
    n i * A * (n i)⁻¹ ∈ S.discMatrices j ↔ moebius A ∈ ℋ.stab j := by
  subst hj
  exact hN.mem_glued_iff hS hv j A

/-- **Torsion-free parts exist** for finitely generated groups. -/
theorem IsNormalisation.exists_torsionFreePart (hN : S.IsNormalisation ℋ n Φ) (hv : ℋ.IsValid)
    (hop : ℋ.G i ≤ orientationPreserving) (hfg : (ℋ.G i).FG) :
    ∃ K, S.IsTorsionFreePart i K := by
  classical
  set f : SL(2, ℂ) →* SL(2, ℂ) := (MulAut.conj (n i)).toMonoidHom
  have hM : S.matrices i = ((ℋ.G i).comap moebius).map f := by
    ext B
    refine ⟨fun h => ⟨(n i)⁻¹ * B * n i, ?_, by simp [f, mul_assoc]⟩, ?_⟩
    · rw [SetLike.mem_coe, Subgroup.mem_comap, ← hN.conj_mem_matrices]
      simpa [mul_assoc] using h
    · rintro ⟨A, hA, rfl⟩
      exact hN.conj_mem_matrices.2 hA
  obtain ⟨N, -, hNi, hNtf⟩ := hv.virtuallyTorsionFree i
  set N' := N.map (ℋ.G i).subtype
  have hGr : ((ℋ.G i).comap moebius).map moebius = ℋ.G i := Subgroup.map_comap_eq_self hop
  have hidx : ((N'.comap moebius).map f).relIndex (S.matrices i) ≠ 0 := by
    rw [hM, Subgroup.relIndex_map_map_of_injective _ _ (MulAut.conj (n i)).injective,
      Subgroup.relIndex_comap, hGr]
    rw [Subgroup.relIndex, Subgroup.subgroupOf,
      Subgroup.comap_map_eq_self_of_injective (ℋ.G i).subtype_injective]
    exact hNi.index_ne_zero
  have hMfg : (S.matrices i).FG := by
    obtain ⟨T, hT⟩ := fg_comap_moebius hfg
    exact (Subgroup.fg_iff _).2 ⟨f '' T, by rw [hM, ← hT, MonoidHom.map_closure],
      T.finite_toSet.image _⟩
  obtain ⟨K₀, hK₀, hK₀i, hK₀t⟩ := exists_torsionFree_le
    hMfg hidx (by
      rintro _ ⟨A, ⟨g, hg, hgA⟩, rfl⟩ hfin
      have hgf : IsOfFinOrder g := by
        rw [← Submonoid.isOfFinOrder_coe, show (g : UpperHalfSpace ≃ᵢ UpperHalfSpace) = moebius A
          from hgA]
        have hA := (MulAut.conj (n i)).symm.toMonoidHom.isOfFinOrder hfin
        exact moebius.isOfFinOrder (by simpa [f, mul_assoc] using hA)
      have h1 : moebius A = 1 := by simp [← hgA, (hNtf g hg).2 hgf]
      rcases (moebius_eq_one_iff A).1 h1 with rfl | rfl <;> simp [f])
  have hfi : (K₀.subgroupOf (S.matrices i)).FiniteIndex := ⟨hK₀i⟩
  refine ⟨(K₀.subgroupOf (S.matrices i)).normalCore.map (S.matrices i).subtype,
    Subgroup.map_subtype_le _, fun g hg a ha => ?_, ?_, fun a ha => ?_, ?_⟩
  · obtain ⟨a, ha, rfl⟩ := ha
    refine ⟨(⟨g, hg⟩ : S.matrices i) * a * (⟨g, hg⟩ : S.matrices i)⁻¹,
      (Subgroup.normalCore_normal _).conj_mem a ha _, ?_⟩
    simp only [Subgroup.subtype_apply, Subgroup.coe_mul, Subgroup.coe_inv]
  · rw [Subgroup.relIndex, Subgroup.subgroupOf,
      Subgroup.comap_map_eq_self_of_injective (S.matrices i).subtype_injective]
    exact Subgroup.FiniteIndex.index_ne_zero
  · obtain ⟨a, ha, rfl⟩ := ha
    exact hK₀t _ ((Subgroup.normalCore_le (K₀.subgroupOf (S.matrices i))) ha)
  · have := hv.discrete i
    have h : DiscreteTopology (S.matrices i) := by
      have hmem : ∀ x : S.matrices i, (n i)⁻¹ * (x : SL(2, ℂ)) * n i ∈ (ℋ.G i).comap moebius :=
        fun x => by
          rw [Subgroup.mem_comap, ← hN.conj_mem_matrices]
          simp [mul_assoc]
      exact DiscreteTopology.of_continuous_injective
        (f := fun x : S.matrices i => (⟨_, hmem x⟩ : (ℋ.G i).comap moebius))
        (Continuous.subtype_mk
          ((continuous_const.mul continuous_subtype_val).mul continuous_const) _)
        fun x y e => Subtype.ext (mul_left_cancel (mul_right_cancel (congrArg Subtype.val e)))
    exact DiscreteTopology.of_subset h (Subgroup.map_subtype_le _)

/-- The part as a group of isometries, with its matrices. -/
theorem IsNormalisation.exists_part (hN : S.IsNormalisation ℋ n Φ)
    (hop : ℋ.G i ≤ orientationPreserving) (hK : S.IsTorsionFreePart i K) :
    ∃ (P : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)) (e : P ≃* K), P ≤ ℋ.G i ∧
      (∀ p : P, moebius ((n i)⁻¹ * e p * n i) = p) ∧
      (∀ g ∈ ℋ.G i, ∀ p ∈ P, g * p * g⁻¹ ∈ P) ∧ P.relIndex (ℋ.G i) ≠ 0 ∧
      P.relIndex (ℋ.G i) ≤ K.relIndex (S.matrices i) ∧
      ∀ p ∈ P, IsOfFinOrder p → p = 1 := by
  set c := moebius.comp (MulAut.conj (n i)⁻¹).toMonoidHom with hc
  have hca : ∀ B, c B = moebius ((n i)⁻¹ * B * n i) := fun B => by simp [hc]
  have hinv : ∀ A, c (n i * A * (n i)⁻¹) = moebius A := fun A => by
    rw [hca]
    group
  have hmem : ∀ B, B ∈ S.matrices i ↔ c B ∈ ℋ.G i := fun B => by
    rw [hca, ← hN.conj_mem_matrices]
    group
  have hker : c.ker ≤ S.matrices i := fun B hB => (hmem B).2 (by
    rw [MonoidHom.mem_ker.1 hB]; exact one_mem _)
  have hinj : Injective (c.comp K.subtype) := (injective_iff_map_eq_one _).2 fun a ha => by
    rw [MonoidHom.comp_apply, hca, moebius_eq_one_iff] at ha
    refine Subtype.ext (hK.torsionFree _ a.2 2 two_pos ?_)
    have e : (a : SL(2, ℂ)) = n i * ((n i)⁻¹ * a * n i) * (n i)⁻¹ := by group
    rcases ha with h | h <;> rw [e] <;> simp only [Subgroup.subtype_apply] at h <;> simp [h]
  have hG : (S.matrices i).map c = ℋ.G i := by
    refine le_antisymm (fun _ ⟨B, hB, e⟩ => e ▸ (hmem B).1 hB) fun g hg => ?_
    obtain ⟨A, rfl⟩ := hop hg
    exact ⟨n i * A * (n i)⁻¹, hN.conj_mem_matrices.2 hg, hinv A⟩
  have hrel : (K.map c).relIndex (ℋ.G i) ∣ K.relIndex (S.matrices i) := by
    rw [← hG, Subgroup.relIndex_map_map, sup_eq_left.2 hker]
    exact Subgroup.relIndex_dvd_of_le_left _ le_sup_left
  have hP : (c.comp K.subtype).range = K.map c := by
    rw [MonoidHom.range_comp, Subgroup.range_subtype]
  let e := MonoidHom.ofInjective hinj
  refine ⟨(c.comp K.subtype).range, e.symm, ?_, fun p => ?_, ?_, ?_, ?_, fun p hp hfin => ?_⟩
  · rintro _ ⟨a, rfl⟩
    exact (hmem _).1 (hK.le a.2)
  · rw [← hca]
    exact congrArg Subtype.val (e.apply_symm_apply p)
  · rintro g hg _ ⟨a, rfl⟩
    obtain ⟨A, rfl⟩ := hop hg
    refine ⟨⟨_, hK.conj_mem _ (hN.conj_mem_matrices.2 hg) _ a.2⟩, ?_⟩
    simp only [MonoidHom.comp_apply, Subgroup.subtype_apply]
    rw [map_mul c, map_mul c, map_inv c, hinv]
  · rw [hP]
    exact fun h => hK.relIndex_ne_zero (Nat.eq_zero_of_zero_dvd (h ▸ hrel))
  · rw [hP]
    exact Nat.le_of_dvd (Nat.pos_of_ne_zero hK.relIndex_ne_zero) hrel
  · obtain ⟨a, rfl⟩ := hp
    obtain ⟨m, hm, hpow⟩ := isOfFinOrder_iff_pow_eq_one.1 hfin
    rw [← map_pow, ← map_one (c.comp K.subtype)] at hpow
    rw [show a = 1 from Subtype.ext (hK.torsionFree _ a.2 m hm
      (by simpa using congrArg Subtype.val (hinj hpow))), map_one]

/-- **Another translate is not preserved** by all of the part of a stabiliser. -/
theorem IsNormalisation.exists_notMem (hN : S.IsNormalisation ℋ n Φ) (hS : S.IsValid)
    (hv : ℋ.IsValid) (hat : ℋ.IsAtoroidal) (hop : ℋ.G i ≤ orientationPreserving)
    (hj : S.piece j = i) (hk : S.piece k = i) (hK : S.IsTorsionFreePart i K) {g : SL(2, ℂ)}
    (hg : g ∈ S.matrices i)
    (hne : S.translate k (g : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) ≠
      S.translate j 1) :
    ∃ a ∈ K ⊓ S.discMatrices j, g * a * g⁻¹ ∉ S.discMatrices k := by
  by_contra hall
  push Not at hall
  obtain ⟨P, e, hPG, hPe, -, hPi, -, -⟩ := hN.exists_part hop hK
  obtain rfl := hj
  set m := n (S.piece j) with hm
  obtain ⟨A, rfl⟩ : ∃ A, g = m * A * m⁻¹ := ⟨m⁻¹ * g * m, by group⟩
  have hA : moebius A ∈ ℋ.G (ℋ.piece j) := hN.piece_eq j ▸ hN.conj_mem_matrices.1 hg
  set U' := sphereMap (moebius A)⁻¹ '' ℋ.U k with hU'
  have htr : S.translate k ((m * A * m⁻¹ : SL(2, ℂ)) :
      Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) = moebiusAtInfinity m '' U' := by
    ext u
    rw [show ∀ g, S.translate k g = S.translate k (1 * g) from fun g => by rw [one_mul],
      mem_translate_mul, hN.translate_one, hk, ← hm, sphereMoebius_mk, hU', image_image]
    simp only [mem_image, ← map_inv, sphereMap_moebius, moebiusAtInfinity_mul]
    refine exists_congr fun x => and_congr_right fun _ => ⟨fun h => ?_, fun h => ?_⟩
    · have := congrArg (fun v => moebiusAtInfinity m (moebiusAtInfinity A⁻¹
        (moebiusAtInfinity m⁻¹ v))) h
      simpa [← moebiusAtInfinity_mul, mul_assoc, moebiusAtInfinity_one] using this
    · rw [← h]
      simp [← moebiusAtInfinity_mul]
  have hne' : U' ≠ ℋ.U j := fun h => hne (by rw [htr, h, ← hN.translate_one])
  refine absurd (hat.relIndex_eq_zero j k (by rw [← hN.piece_eq, ← hN.piece_eq, hk]) _
    (inv_mem hA) hne') ?_
  have hle : P ⊓ ℋ.stab j ≤ setStabiliser U' := by
    rintro p ⟨hp, hps⟩
    obtain ⟨B, hB, hpB⟩ : ∃ B, m * B * m⁻¹ ∈ K ∧ moebius B = p :=
      ⟨m⁻¹ * e ⟨p, hp⟩ * m, by simp [mul_assoc], hPe ⟨p, hp⟩⟩
    subst hpB
    have h1 := hall _ ⟨hB, (hN.conj_mem_discMatrices hS hv rfl).2 hps⟩
    rw [show m * A * m⁻¹ * (m * B * m⁻¹) * (m * A * m⁻¹)⁻¹ = m * (A * B * A⁻¹) * m⁻¹ by group,
      hm, ← hk] at h1
    have h2 := ((hN.conj_mem_discMatrices hS hv rfl).1 h1).2
    rw [map_mul, map_mul, map_inv] at h2
    have h3 := (conj_mem_setStabiliser_image_iff (m := (moebius A)⁻¹)).2 h2
    rwa [inv_inv, show (moebius A)⁻¹ * (moebius A * moebius B * (moebius A)⁻¹) * moebius A =
      moebius B by group] at h3
  rw [hN.piece_eq] at hPi
  have hne0 : (P ⊓ ℋ.stab j).relIndex (ℋ.stab j) ≠ 0 := by
    rw [Subgroup.inf_relIndex_right]
    intro h
    exact hPi (Subgroup.relIndex_eq_zero_of_le_right inf_le_left h)
  exact fun h => hne0 (Nat.eq_zero_of_zero_dvd (h ▸ Subgroup.relIndex_dvd_of_le_left _ hle))

end Kleinian.Gluing.Setup
