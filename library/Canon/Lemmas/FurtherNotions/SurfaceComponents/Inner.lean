/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.ConjugationContinuity
import Canon.Lemmas.KTheory.FHT.BundlePush
import Canon.Lemmas.KTheory.StrongFamily
import Canon.Lemmas.FurtherNotions.CrossedProduct.SectionsStar
import Canon.Lemmas.FurtherNotions.CrossedProduct.SplitQuotient

/-!
# Inner automorphisms of a twisting

An automorphism of a twisting that moves the frames by an invariant family of unitary operators
conjugates the sections with a multiplier.  Pairs of multipliers that differ by a section are a
split extension by the sections, in which this conjugation is inner, so it fixes the classes.

## Main results

* `FurtherNotions.SurfaceComponents.map_conjMap_eq_self`: conjugation with an invariant unit.
* `FurtherNotions.SurfaceComponents.push_inner_eq_self`: **inner automorphisms fix all classes.**
-/

noncomputable section

open KTheory Topology KTheory.CompactOperatorBundle

namespace FurtherNotions.SurfaceComponents

section conj

variable {G R : Type*} [Group G] [TopologicalSpace G] [Ring R] [Algebra ℂ R]
  {σ : G →* (R →ₐ[ℂ] R)}

/-- Conjugation with a unit. -/
def conjMap {w w' : R} (h₁ : w' * w = 1) (h₂ : w * w' = 1) : R →ₐ[ℂ] R where
  toFun r := w * r * w'
  map_one' := by rw [mul_one, h₂]
  map_mul' r r' := by
    calc w * (r * r') * w' = w * r * 1 * r' * w' := by simp only [mul_assoc, mul_one]
      _ = _ := by simp only [← h₁, mul_assoc]
  map_zero' := by rw [mul_zero, zero_mul]
  map_add' r r' := by rw [mul_add, add_mul]
  commutes' c := by rw [← Algebra.commutes, mul_assoc, h₂, mul_one]

omit [TopologicalSpace G] in
/-- Conjugation with an invariant unit commutes with the action. -/
theorem conjMap_action {w w' : R} (h₁ : w' * w = 1) (h₂ : w * w' = 1) (hw : ∀ g, σ g w = w)
    (hw' : ∀ g, σ g w' = w') (g : G) (r : R) : conjMap h₁ h₂ (σ g r) = σ g (conjMap h₁ h₂ r) := by
  change w * σ g r * w' = σ g (w * r * w')
  rw [map_mul, map_mul, hw, hw']

/-- **Conjugation with an invariant unit** fixes all classes. -/
theorem map_conjMap_eq_self {w w' : R} (h₁ : w' * w = 1) (h₂ : w * w' = 1) (hw : ∀ g, σ g w = w)
    (hw' : ∀ g, σ g w' = w') (z : equivariantK0 σ) :
    equivariantK0.map (conjMap h₁ h₂) (conjMap_action h₁ h₂ hw hw') z = z := by
  refine DFunLike.congr_fun (equivariantK0.hom_ext (ψ := AddMonoidHom.id _) fun e => ?_) z
  have hs : ∀ {v : R}, (∀ g, σ g v = v) →
      Intertwines σ e.rep e.rep (Matrix.scalar (Fin e.rank) v) := fun {v} hv g => by
    refine Matrix.ext fun i j => ?_
    simp only [Matrix.scalar_apply, Matrix.diagonal_map (map_zero (σ g)), hv g,
      Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.map_apply]
    exact Algebra.commutes _ _
  have heq : Intertwines σ e.rep e.rep e.matrix := e.equivariant
  have he : idemClass σ e.rep e.continuous_rep e.matrix e.isIdempotentElem heq =
    equivariantK0.of e := idemClass_matrix e
  rw [← he, map_idemClass, AddMonoidHom.id_apply]
  refine (idemClass_congr _ _ e.isIdempotentElem _ heq _ (IdemEquiv.of_conj (hs hw)
    (hs hw') ?_ ?_ e.isIdempotentElem heq ?_)).symm
  · rw [← map_mul, h₁, map_one]
  · rw [← map_mul, h₂, map_one]
  · refine Matrix.ext fun i j => ?_
    simp only [Matrix.scalar_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.map_apply]
    change _ = w * e.matrix i j * w' * w
    rw [mul_assoc _ w', h₁, mul_one]

/-- An endomorphism of an ideal that is conjugation with an invariant unit fixes all classes. -/
theorem map_eq_self_of_conj {S J : Type*} [Ring S] [Nontrivial S] [Algebra ℂ S] [Ring J]
    [Algebra ℂ J]
    {σS : G →* (S →ₐ[ℂ] S)} {σJ : G →* (J →ₐ[ℂ] J)} {p : R →ₐ[ℂ] S} {s : S →ₐ[ℂ] R} {i : J →ₐ[ℂ] R}
    {ε : J →ₐ[ℂ] ℂ} (h : CrossedProduct.IsSplitQuotient σ σS σJ p s i ε) {w w' : R}
    (h₁ : w' * w = 1) (h₂ : w * w' = 1) (hw : ∀ g, σ g w = w) (hw' : ∀ g, σ g w' = w')
    {φ : J →ₐ[ℂ] J} (hφ : ∀ g r, φ (σJ g r) = σJ g (φ r)) (hi : ∀ r, i (φ r) = conjMap h₁ h₂ (i r))
    (hε : ∀ r, ε (φ r) = ε r) (z : equivariantK0 σJ) : equivariantK0.map φ hφ z = z := by
  have hc : ∀ g x, ((conjMap h₁ h₂).comp i) (σJ g x) = σ g (((conjMap h₁ h₂).comp i) x) :=
    fun g x => (congrArg (conjMap h₁ h₂) (h.map_incl g x)).trans (conjMap_action h₁ h₂ hw hw' g _)
  refine sub_eq_zero.1 (h.eq_zero_of_map_eq_zero ?_ ?_)
  · rw [map_sub, k0_map_map_eq _ hφ _ h.map_aug _ h.map_aug hε, sub_self]
  · rw [map_sub, k0_map_map_eq _ hφ _ h.map_incl _ hc hi,
      ← k0_map_map _ h.map_incl _ (conjMap_action h₁ h₂ hw hw') hc,
      map_conjMap_eq_self h₁ h₂ hw hw', sub_self]

end conj

section multipliers

variable {G X H P : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace X] [MulAction G X]
  [ContinuousSMul G X] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Nontrivial H] [TopologicalSpace P] [MulAction G P] (τ : CompactOperatorBundle G X H P)

/-- The **multipliers** of the sections: the functions on the frames whose products with sections
are sections. -/
def multipliers : Subalgebra ℂ (P → H →L[ℂ] H) where
  carrier := {m | ∀ a ∈ τ.sectionAlgebra, m * a ∈ τ.sectionAlgebra ∧ a * m ∈ τ.sectionAlgebra}
  mul_mem' {m m'} h h' a ha :=
    ⟨mul_assoc m m' a ▸ (h _ (h' a ha).1).1, (mul_assoc a m m').symm ▸ (h' _ (h a ha).2).2⟩
  add_mem' {m m'} h h' a ha := ⟨add_mul m m' a ▸ add_mem (h a ha).1 (h' a ha).1,
    mul_add a m m' ▸ add_mem (h a ha).2 (h' a ha).2⟩
  algebraMap_mem' c a ha := by
    rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, mul_smul_comm, mul_one]
    exact ⟨SMulMemClass.smul_mem c ha, SMulMemClass.smul_mem c ha⟩

/-- The translates of a multiplier are multipliers. -/
def translateMultiplier (g : G) : multipliers τ →ₐ[ℂ] multipliers τ where
  toFun m := ⟨fun p => m.1 (g⁻¹ • p), fun a ha => by
    have h := m.2 _ (τ.translate g⁻¹ ⟨a, ha⟩).2
    have h₁ := (τ.translate g ⟨_, h.1⟩).2
    have h₂ := (τ.translate g ⟨_, h.2⟩).2
    simp only [CompactOperatorBundle.translate, NonUnitalAlgHom.coe_mk, Pi.mul_def, inv_inv,
      smul_inv_smul] at h₁ h₂
    exact ⟨h₁, h₂⟩⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

/-- The action of the group on the multipliers. -/
def multiplierAction : G →* (multipliers τ →ₐ[ℂ] multipliers τ) where
  toFun := translateMultiplier τ
  map_one' := AlgHom.ext fun m => Subtype.ext (funext fun p => by
    change m.1 ((1 : G)⁻¹ • p) = m.1 p
    rw [inv_one, one_smul])
  map_mul' g g' := AlgHom.ext fun m => Subtype.ext (funext fun p => by
    change m.1 ((g * g')⁻¹ • p) = m.1 (g'⁻¹ • g⁻¹ • p)
    rw [mul_inv_rev, mul_smul])

/-- The pairs of multipliers that differ by a section. -/
def multiplierPairs : Subalgebra ℂ (multipliers τ × multipliers τ) where
  carrier := {r | r.1.1 - r.2.1 ∈ τ.sectionAlgebra}
  mul_mem' {r r'} h h' := by
    have e : (r * r').1.1 - (r * r').2.1 =
        r.1.1 * (r'.1.1 - r'.2.1) + (r.1.1 - r.2.1) * r'.2.1 := by
      rw [mul_sub, sub_mul, sub_add_sub_cancel]
      rfl
    exact (congrArg (· ∈ τ.sectionAlgebra) e).mpr (add_mem (r.1.2 _ h').1 (r'.2.2 _ h).2)
  add_mem' {r r'} h h' := by
    have e : (r + r').1.1 - (r + r').2.1 = (r.1.1 - r.2.1) + (r'.1.1 - r'.2.1) :=
      add_sub_add_comm _ _ _ _
    exact (congrArg (· ∈ τ.sectionAlgebra) e).mpr (add_mem h h')
  algebraMap_mem' c := by
    have e : (algebraMap ℂ (multipliers τ × multipliers τ) c).1.1 -
      (algebraMap ℂ (multipliers τ × multipliers τ) c).2.1 = 0 := sub_self _
    exact (congrArg (· ∈ τ.sectionAlgebra) e).mpr (zero_mem _)

instance : Ring (multiplierPairs τ) :=
  Subalgebra.toRing (A := multipliers τ × multipliers τ) (multiplierPairs τ)

/-- The action of the group on the pairs. -/
def pairAction : G →* (multiplierPairs τ →ₐ[ℂ] multiplierPairs τ) where
  toFun g := (((multiplierAction τ g).prodMap (multiplierAction τ g)).comp
    (multiplierPairs τ).val).codRestrict _ fun r => (τ.translate g ⟨_, r.2⟩).2
  map_one' := AlgHom.ext fun _ => Subtype.ext (Prod.ext
    (DFunLike.congr_fun (map_one (multiplierAction τ)) _)
    (DFunLike.congr_fun (map_one (multiplierAction τ)) _))
  map_mul' g g' := AlgHom.ext fun _ => Subtype.ext (Prod.ext
    (DFunLike.congr_fun (map_mul (multiplierAction τ) g g') _)
    (DFunLike.congr_fun (map_mul (multiplierAction τ) g g') _))

/-- A section with a unit adjoined as a pair of multipliers. -/
def pairOfSection : Unitization ℂ τ.sectionAlgebra →ₐ[ℂ] multiplierPairs τ :=
  Unitization.lift
    { toFun := fun a => ⟨(⟨a.1, fun b hb => ⟨mul_mem a.2 hb, mul_mem hb a.2⟩⟩, 0), by
        have e : a.1 - (0 : multipliers τ).1 = a.1 := sub_zero _
        exact (congrArg (· ∈ τ.sectionAlgebra) e).mpr a.2⟩
      map_smul' := fun c a => Subtype.ext (Prod.ext rfl (smul_zero c).symm)
      map_zero' := rfl
      map_add' := fun a b => Subtype.ext (Prod.ext rfl (add_zero _).symm)
      map_mul' := fun a b => Subtype.ext (Prod.ext rfl (mul_zero _).symm) }

/-- A multiplier as a pair. -/
def diagonalPair : multipliers τ →ₐ[ℂ] multiplierPairs τ :=
  ((AlgHom.id ℂ (multipliers τ)).prod (AlgHom.id ℂ (multipliers τ))).codRestrict _ fun m => by
    have e : m.1 - m.1 = 0 := sub_self _
    exact (congrArg (· ∈ τ.sectionAlgebra) e).mpr (zero_mem _)

/-- The values of a section with a unit adjoined. -/
theorem coe_pairOfSection (x : Unitization ℂ τ.sectionAlgebra) :
    ((pairOfSection τ x).1.1.1 = algebraMap ℂ _ x.fst + x.snd.1) ∧
      (pairOfSection τ x).1.2 = algebraMap ℂ _ x.fst := by
  constructor
  · rfl
  · exact add_zero _

/-- The pairs of multipliers are a split extension by the sections. -/
theorem isSplitQuotient_pairs [Nonempty P] : CrossedProduct.IsSplitQuotient (pairAction τ)
    (multiplierAction τ) τ.action ((AlgHom.snd ℂ _ _).comp (multiplierPairs τ).val)
    (diagonalPair τ) (pairOfSection τ) (Unitization.fstHom ℂ τ.sectionAlgebra) where
  map_proj _ _ := rfl
  map_sec _ _ := rfl
  map_incl g x := DFunLike.congr_fun (Unitization.algHom_ext''
    (φ := (pairOfSection τ).comp (τ.action g)) (ψ := (pairAction τ g).comp (pairOfSection τ))
    fun a => by
      have e : τ.action g a = ((τ.translate g a : τ.sectionAlgebra) :
          Unitization ℂ τ.sectionAlgebra) := by
        simp [CompactOperatorBundle.action]
      rw [AlgHom.comp_apply, e]
      simp [pairOfSection]
      rfl) x
  map_aug := τ.fstHom_action
  proj_sec _ := rfl
  proj_incl x := (coe_pairOfSection τ x).2
  injective := (injective_iff_map_eq_zero _).2 fun x hx => by
    have h₂ : algebraMap ℂ (multipliers τ) x.fst = 0 :=
      (coe_pairOfSection τ x).2.symm.trans (congrArg (fun r => r.1.2) hx)
    have hc : x.fst = 0 := (map_eq_zero_iff _ (algebraMap ℂ (multipliers τ)).injective).1 h₂
    have h₁ := (coe_pairOfSection τ x).1.symm.trans (congrArg (fun r => r.1.1.1) hx)
    rw [hc, map_zero, zero_add] at h₁
    exact Unitization.ext hc (Subtype.ext h₁)
  exists_incl_eq r c h := by
    refine ⟨Unitization.inl c + Unitization.inr ⟨r.1.1.1 - r.1.2.1, r.2⟩, ?_⟩
    have h' : r.1.2 = algebraMap ℂ _ c := h
    refine Subtype.ext (Prod.ext (Subtype.ext ((coe_pairOfSection τ _).1.trans ?_))
      ((coe_pairOfSection τ _).2.trans ?_))
    · rw [Unitization.fst_add, Unitization.snd_add, Unitization.fst_inl, Unitization.fst_inr,
        Unitization.snd_inl, Unitization.snd_inr, add_zero, zero_add]
      change algebraMap ℂ (P → H →L[ℂ] H) c + (r.1.1.1 - r.1.2.1) = r.1.1.1
      rw [h']
      exact add_sub_cancel _ _
    · rw [Unitization.fst_add, Unitization.fst_inl, Unitization.fst_inr, add_zero, h']

variable {τ} {W : P → unitary (H →L[ℂ] H)}

/-- A strongly continuous equivariant family of unitary operators multiplies sections from the
left. -/
theorem isSection_mul (hW : IsStrongOn W Set.univ)
    (hWa : ∀ p u, W (τ.act p u) = star u * W p * u) {a : P → H →L[ℂ] H} (ha : τ.IsSection a) :
    τ.IsSection fun p => (W p : H →L[ℂ] H) * a p := by
  refine ⟨continuous_iff_continuousAt.2 fun p₀ => ?_, fun p => (ha.2.1 p).clm_comp (W p).1,
    fun p u => ?_, fun ε hε => (ha.2.2.2 ε hε).imp fun K hK => ⟨hK.1, fun p hp =>
      (CStarRing.norm_coe_unitary_mul (W p) (a p)).trans_lt (hK.2 p hp)⟩⟩
  · have h₁ := tendsto_iff_norm_sub_tendsto_zero.1 (ha.1.tendsto p₀)
    have h₂ := tendsto_iff_norm_sub_tendsto_zero.1 ((continuous_mul_of_isCompactOperator
      (fun p => norm_coe_unitary_le_one (W p)) (fun v => continuousOn_univ.1 (hW v))
        (ha.2.1 p₀)).tendsto p₀)
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun p => ?_)
      (by simpa using h₁.add h₂))
    refine (norm_sub_le_norm_sub_add_norm_sub _ ((W p : H →L[ℂ] H) * a p₀) _).trans
      (add_le_add (le_of_eq ?_) le_rfl)
    rw [← mul_sub, CStarRing.norm_coe_unitary_mul]
  · have hu : (u : H →L[ℂ] H) * star (u : H →L[ℂ] H) = 1 := Unitary.mul_star_self_of_mem u.2
    beta_reduce
    rw [hWa, ha.2.2.1, Submonoid.coe_mul, Submonoid.coe_mul, Unitary.coe_star]
    calc star (u : H →L[ℂ] H) * W p * u * (star (u : H →L[ℂ] H) * a p * u)
        = star (u : H →L[ℂ] H) * W p * (u * star (u : H →L[ℂ] H)) * a p * u := by
          simp only [mul_assoc]
      _ = _ := by rw [hu, mul_one, mul_assoc _ _ (a p)]

/-- Such a family is a multiplier. -/
theorem coe_mem_multipliers (hW : IsStrongOn W Set.univ)
    (hWa : ∀ p u, W (τ.act p u) = star u * W p * u) :
    (fun p => (W p : H →L[ℂ] H)) ∈ multipliers τ := fun a ha => by
  refine ⟨isSection_mul hW hWa ha, ?_⟩
  have h := (isSection_mul (W := fun p => star (W p)) (fun v => hW.star v) (fun p u => by
    rw [hWa, star_mul, star_mul, star_star, mul_assoc]) ha.star).star
  simp only [star_mul, star_star, Unitary.coe_star] at h
  exact h

/-- Conjugation of sections with a multiplier, as conjugation of pairs. -/
theorem pairOfSection_sectionUnitMap {w w' : multipliers τ}
    (h₁ : diagonalPair τ w' * diagonalPair τ w = 1) (h₂ : diagonalPair τ w * diagonalPair τ w' = 1)
    {φ : τ.sectionAlgebra →ₙₐ[ℂ] τ.sectionAlgebra} (hφ : ∀ a, (φ a).1 = w.1 * a.1 * w'.1)
    (x : Unitization ℂ τ.sectionAlgebra) :
    pairOfSection τ (sectionUnitMap φ x) = conjMap h₁ h₂ (pairOfSection τ x) := by
  refine DFunLike.congr_fun (Unitization.algHom_ext'' (φ := (pairOfSection τ).comp
    (sectionUnitMap φ)) (ψ := (conjMap h₁ h₂).comp (pairOfSection τ)) fun a => ?_) x
  have e : sectionUnitMap φ a = (φ a : Unitization ℂ τ.sectionAlgebra) := by
    simp [sectionUnitMap]
  have ha := coe_pairOfSection τ a
  have hb := coe_pairOfSection τ (φ a)
  rw [Unitization.fst_inr, map_zero, map_zero, zero_add, Unitization.snd_inr] at ha hb
  have hc : (conjMap h₁ h₂ (pairOfSection τ a)).1 =
    (w * (pairOfSection τ a).1.1 * w', w * (pairOfSection τ a).1.2 * w') := rfl
  refine (congrArg (pairOfSection τ) e).trans (Subtype.ext (Eq.trans ?_ hc.symm))
  refine Prod.ext (Subtype.ext ?_) ?_
  · rw [hb.1, hφ, Subalgebra.coe_mul, Subalgebra.coe_mul, ha.1]
  · rw [hb.2, ha.2, mul_zero, zero_mul]

/-- **Inner automorphisms fix all classes.** -/
theorem push_inner_eq_self [IsTopologicalGroup G] [CompactSpace G] [T2Space X] [Nonempty P]
    (hW : IsStrongOn W Set.univ) (hWa : ∀ p u, W (τ.act p u) = star u * W p * u)
    (hWg : ∀ (g : G) p, W (g • p) = W p) {F : P → P} (hF : ∀ p, τ.act p (W p) = F p)
    (hb : CompactOperatorBundle.IsBundleMap τ τ id F) (z : equivariantK0 τ.action) :
    hb.push IsOpenEmbedding.id z = z := by
  have hs : IsStrongOn (fun p => star (W p)) Set.univ := fun v => hW.star v
  have hsa : ∀ p u, star (W (τ.act p u)) = star u * star (W p) * u := fun p u => by
    rw [hWa, star_mul, star_mul, star_star, mul_assoc]
  let w : multipliers τ := ⟨_, coe_mem_multipliers hW hWa⟩
  let w' : multipliers τ := ⟨_, coe_mem_multipliers hs hsa⟩
  have hw₁ : w' * w = 1 := Subtype.ext (funext fun p => Unitary.star_mul_self_of_mem (W p).2)
  have hw₂ : w * w' = 1 := Subtype.ext (funext fun p => Unitary.mul_star_self_of_mem (W p).2)
  have hwg : ∀ g, multiplierAction τ g w = w := fun g => Subtype.ext (funext fun p =>
    congrArg Subtype.val (hWg g⁻¹ p))
  have hwg' : ∀ g, multiplierAction τ g w' = w' := fun g => Subtype.ext (funext fun p =>
    congrArg (fun u : unitary (H →L[ℂ] H) => (star u : unitary (H →L[ℂ] H)).1) (hWg g⁻¹ p))
  have h := isSplitQuotient_pairs τ
  have h₁ : diagonalPair τ w' * diagonalPair τ w = 1 := by rw [← map_mul, hw₁, map_one]
  have h₂ : diagonalPair τ w * diagonalPair τ w' = 1 := by rw [← map_mul, hw₂, map_one]
  have hg : ∀ g, pairAction τ g (diagonalPair τ w) = diagonalPair τ w := fun g => by
    rw [← h.map_sec, hwg]
  have hg' : ∀ g, pairAction τ g (diagonalPair τ w') = diagonalPair τ w' := fun g => by
    rw [← h.map_sec, hwg']
  have hφ := pairOfSection_sectionUnitMap h₁ h₂ (φ := hb.extendSection IsOpenEmbedding.id)
    fun a => funext fun p => by
      have e := (hb.injective Function.injective_id).extend_apply a.1 0 p
      rw [← hF, ← hb.extendSection_val IsOpenEmbedding.id,
        (hb.extendSection IsOpenEmbedding.id a).2.2.2.1] at e
      have hu : (W p : H →L[ℂ] H) * star (W p : H →L[ℂ] H) = 1 :=
        Unitary.mul_star_self_of_mem (W p).2
      change _ = (W p : H →L[ℂ] H) * a.1 p * star (W p : H →L[ℂ] H)
      rw [← e, ← mul_assoc, ← mul_assoc, hu, one_mul, mul_assoc, hu, mul_one]
  exact map_eq_self_of_conj h h₁ h₂ hg hg' _ hφ (fun x => by
    simp [sectionUnitMap, Unitization.algebraMap_eq_inl]) z

end multipliers

end FurtherNotions.SurfaceComponents
