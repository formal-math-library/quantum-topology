import Canon.Lemmas.FurtherTheory.EquivariantSplitting.Nilpotent
import Canon.Lemmas.FurtherTheory.OblomkovRozansky.CochainMaps
import Canon.Lemmas.FurtherTheory.OblomkovRozansky.StrictRetract
import Canon.MatrixFactorization.Equivariant.Sections

/-!
# Equivalences from their leading parts

A map of factorizations is an isomorphism up to homotopy once there are a retraction and a
contraction onto its image that satisfy the identities of a deformation retract in the least degree
of the forms.  For a map with constant coefficients it is enough that the differentials without
corrections contract to its image, and this can be done in several steps.

## Main definitions

* `FurtherTheory.contracted`: the projection to which operators of degree `-1` contract.

## Main results

* `FurtherTheory.isIso_of_leading`: this criterion.
* `FurtherTheory.isIso_of_contracted`: the criterion for maps with constant coefficients.
* `FurtherTheory.exists_contracted_prod`: several contractions in succession.
-/

noncomputable section

open CategoryTheory MatrixFactorization MatrixFactorization.BorelSpace
open FurtherTheory.EquivariantSplitting

namespace FurtherTheory

/-- A retraction up to homotopy, from an invertible Laplacian. -/
theorem homotopy_retraction {C C' : Type*} [AddCommGroup C] [Module ℂ C] [AddCommGroup C']
    [Module ℂ C'] {DX : Module.End ℂ C} {DY ι R : Module.End ℂ C'} {i : C →ₗ[ℂ] C'}
    {p : C' →ₗ[ℂ] C} (hi : ∀ x, i (DX x) = DY (i x)) (hpi : ∀ x, p (i x) = x)
    (hιi : ∀ x, ι (i x) = 0) (hι : ∀ y, DY (DY (ι y)) = ι (DY (DY y)))
    (hR : ∀ y, R (DY (ι y) + ι (DY y) + i (p y)) = y)
    (hR' : ∀ y, DY (ι (R y)) + ι (DY (R y)) + i (p (R y)) = y) :
    (∀ x, p (R (i x)) = x) ∧ (∀ y, p (R (DY y)) = DX (p (R y))) ∧
      ∀ y, y - i (p (R y)) = DY (ι (R y)) + ι (R (DY y)) := by
  have hRi : ∀ x, R (i x) = i x := fun x => by
    have h := hR (i x)
    rwa [hιi, map_zero, ← hi, hιi, hpi, zero_add, zero_add] at h
  have hcomm : ∀ y, R (DY y) = DY (R y) + i (DX (p (R y)) - p (DY (R y))) := fun y => by
    have h := hR (DY (R y))
    rw [map_add, hRi, ← hι, add_comm (DY (ι _))] at h
    have h' := congrArg (fun x => R (DY x)) (hR' y)
    simp only [map_add DY, ← hi] at h'
    rw [map_add, hRi, eq_sub_of_add_eq h] at h'
    rw [← h', map_sub]
    abel
  refine ⟨fun x => by rw [hRi, hpi], fun y => ?_, fun y => ?_⟩
  · rw [hcomm, map_add, hpi]
    abel
  · rw [hcomm, map_add, hιi, add_zero]
    exact sub_eq_iff_eq_add.2 (hR' y).symm

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {S : BorelSpace G R₀ n ℓ}
  {F : S.Point → ℂ} {X Y : MixedFactorization S F}

/-- A map with a retraction and a contraction that form a deformation retract in the least degree of
the forms is an isomorphism up to homotopy. -/
theorem isIso_of_leading (hF : F ∈ S.ring) (f : X ⟶ Y)
    {p : S.cochains Y.carrier →ₗ[ℂ] S.cochains X.carrier}
    {ι : Module.End ℂ (S.cochains Y.carrier)} (hp : IsFormMap ⊤ 0 Y.rep Y.sign X.rep X.sign p)
    (hι : IsFormMap ⊤ (-1) Y.rep Y.sign Y.rep Y.sign ι) (hpf : ∀ m, p (cochainMap f m) = m)
    (hιf : ∀ m, ι (cochainMap f m) = 0)
    (h : ∀ v z, (cochainTotal Y (ι (constC v)) + ι (cochainTotal Y (constC v)) +
      cochainMap f (p (constC v))).1 ∅ z = v) :
    IsIso ((CategoryTheory.Quotient.functor EquivariantFactorization.homotopic).map f) := by
  let A : Module.End ℂ (S.cochains Y.carrier) :=
    cochainTotal Y ∘ₗ ι + ι ∘ₗ cochainTotal Y + cochainMap f ∘ₗ p
  have hY := isParityRep_rep Y
  have hA : IsFormMap ⊤ 0 Y.rep Y.sign Y.rep Y.sign A :=
    (hι.anticommutator hY (isHomogeneousFor_top Y.homogeneous)).add
      ((isFormMap_cochainMap f).comp hp)
  obtain ⟨κ, hκ, e⟩ := hA.exists_field hY hY
  have e' : actC Y.sign Y.sign κ hκ.regular = A := LinearMap.ext fun m => Subtype.ext (e m)
  have hb : Function.Bijective A := by
    rw [← e']
    refine bijective_actC (K := fun k => if k = 0 then ⊤ else ⊥) (N := 1) (L := 1) Y.sign_sign hκ
      (if_pos rfl) (if_neg one_ne_zero) (fun i j hij => ?_) Function.bijective_id
      (fun k w hw => ⟨w, hw, rfl⟩) (fun z k w hw => ?_) fun T hT z k w hw => ?_
    · rcases eq_or_ne i 0 with rfl | hi
      · simp
      · simp [hi, (Nat.lt_of_lt_of_le (Nat.pos_of_ne_zero hi) hij).ne']
    · rw [if_neg k.succ_ne_zero, Submodule.mem_bot]
      exact sub_eq_zero.2 ((congrFun (congrFun ((coe_actC_constC κ hκ.regular w).symm.trans
        (e (constC w))) ∅) z).trans (h w z))
    · rcases eq_or_ne k 0 with rfl | hk
      · simp
      · rw [if_neg hk, Submodule.mem_bot] at hw ⊢
        rw [hw, map_zero]
  let R := (LinearEquiv.ofBijective A hb).symm.toLinearMap
  have hR := hA.symm hb
  have hsq : ∀ m, cochainTotal Y (cochainTotal Y m) = mulC ⟨F, hF⟩ m := fun m =>
    Subtype.ext (cochainTotal_cochainTotal Y m)
  obtain ⟨h₁, h₂, h₃⟩ := homotopy_retraction (R := R) (cochainMap_cochainTotal f) hpf hιf
    (fun y => by rw [hsq, hsq, hι.map_mul]) (LinearEquiv.ofBijective A hb).symm_apply_apply
    (LinearEquiv.ofBijective A hb).apply_symm_apply
  let g : Y ⟶ X := homOfCochainMap (p ∘ₗ R) (hp.comp hR) h₂
  let q : MixedFactorization S F ⥤ _ :=
    CategoryTheory.Quotient.functor EquivariantFactorization.homotopic
  have hid : ∀ (Z : MixedFactorization S F) m, cochainMap (𝟙 Z) m = m := fun Z m =>
    Subtype.ext (act_idField Z.sign_sign m.1)
  refine ⟨q.map g, ?_, ?_⟩
  · rw [← Functor.map_comp, ← q.map_id]
    exact congrArg q.map (cochainMap_injective fun m => by
      rw [cochainMap_comp, cochainMap_homOfCochainMap, hid]
      exact h₁ m)
  · rw [← Functor.map_comp, ← q.map_id]
    refine (CategoryTheory.Quotient.sound _ ((homotopic_iff _ _).2
      ⟨ι ∘ₗ R, hι.comp hR, fun m => ?_⟩)).symm
    rw [cochainMap_comp, cochainMap_homOfCochainMap, hid]
    exact h₃ m

variable (Y) in
/-- Operators that depend regularly on the point, homogeneous of degree `p`. -/
structure IsPointwise (p : ℤ) (K : S.Point → Module.End ℂ Y.carrier) : Prop where
  regular : ∀ v, (fun z => K z v) ∈ regularMaps S.ring Y.carrier
  parity : ∀ z v, Y.sign (K z v) = (-1 : ℂ) ^ p • K z (Y.sign v)
  equivariant : ∀ s z v, K (strongIncl G n ℓ s • z) (Y.rep (strongIncl G n ℓ s) v) =
    (s.2.2.2 : ℂ) ^ p • Y.rep (strongIncl G n ℓ s) (K z v)

namespace IsPointwise

variable {p q : ℤ} {K K' : S.Point → Module.End ℂ Y.carrier}

theorem one : IsPointwise Y 0 fun _ => 1 where
  regular v := const_mem_regularMaps v
  parity z v := by simp
  equivariant s z v := by simp

theorem diff : IsPointwise Y 1 (Y.diff ∅) where
  regular := Y.homogeneous.regular ∅
  parity z v := by simpa using Y.homogeneous.parity ∅ z v
  equivariant s z v := by simpa using Y.homogeneous.equivariant s ∅ z v

theorem mul (hK : IsPointwise Y p K) (hK' : IsPointwise Y q K') :
    IsPointwise Y (p + q) fun z => K z * K' z where
  regular v := apply_mem_regularMaps hK.regular (hK'.regular v)
  parity z v := by
    rw [Module.End.mul_apply, hK.parity, hK'.parity, map_smul, smul_smul,
      ← zpow_add₀ (by norm_num)]
    rfl
  equivariant s z v := by
    rw [Module.End.mul_apply, hK'.equivariant, map_smul, hK.equivariant, smul_smul, mul_comm,
      ← zpow_add₀ (Units.ne_zero _)]
    rfl

theorem add (hK : IsPointwise Y p K) (hK' : IsPointwise Y p K') :
    IsPointwise Y p fun z => K z + K' z where
  regular v := add_mem (hK.regular v) (hK'.regular v)
  parity z v := by simp [hK.parity, hK'.parity]
  equivariant s z v := by simp [hK.equivariant, hK'.equivariant]

theorem sub (hK : IsPointwise Y p K) (hK' : IsPointwise Y p K') :
    IsPointwise Y p fun z => K z - K' z where
  regular v := sub_mem (hK.regular v) (hK'.regular v)
  parity z v := by simp [hK.parity, hK'.parity, smul_sub]
  equivariant s z v := by simp [hK.equivariant, hK'.equivariant, smul_sub]

end IsPointwise

variable (Y) in
/-- The projection that operators of degree `-1` contract to. -/
def contracted (K : S.Point → Module.End ℂ Y.carrier) (z : S.Point) : Module.End ℂ Y.carrier :=
  1 - (Y.diff ∅ z * K z + K z * Y.diff ∅ z)

theorem isPointwise_contracted {K : S.Point → Module.End ℂ Y.carrier} (hK : IsPointwise Y (-1) K) :
    IsPointwise Y 0 (contracted Y K) :=
  IsPointwise.one.sub ((IsPointwise.diff.mul hK).add (hK.mul IsPointwise.diff))

theorem diff_mul_diff_empty (z : S.Point) :
    (Y.diff ∅ z * Y.diff ∅ z : Module.End ℂ Y.carrier) = F z • 1 :=
  LinearMap.ext fun v => diff_diff_empty Y (const_mem_regularMaps v) z

theorem contracted_mul_diff (K : S.Point → Module.End ℂ Y.carrier) (z : S.Point) :
    contracted Y K z * Y.diff ∅ z = Y.diff ∅ z * contracted Y K z := by
  simp only [contracted, sub_mul, mul_sub, add_mul, mul_add, one_mul, mul_one, mul_assoc,
    diff_mul_diff_empty]
  simp only [← mul_assoc, diff_mul_diff_empty, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  abel

theorem one_sub_anticommutator_mul {R : Type*} [Ring R] {d k e : R} (he : 1 - (d * k + k * d) = e)
    (hc : e * d = d * e) (h : R) :
    1 - (d * (k + e * h) + (k + e * h) * d) = e * (1 - (d * h + h * d)) := by
  rw [mul_sub, mul_add e, ← mul_assoc e d, hc, mul_one]
  conv_rhs => enter [1]; rw [← he]
  noncomm_ring

/-- A product of projections to which operators contract is one too. -/
theorem exists_contracted_prod {ι : Type*} {K : ι → S.Point → Module.End ℂ Y.carrier}
    (hK : ∀ a, IsPointwise Y (-1) (K a)) (l : List ι) :
    ∃ H, IsPointwise Y (-1) H ∧ (∀ z v, (∀ a, K a z v = 0) → H z v = 0) ∧
      ∀ z, contracted Y H z = (l.map fun a => contracted Y (K a) z).prod := by
  induction l with
  | nil => exact ⟨fun _ => 0, ⟨fun _ => const_mem_regularMaps 0, by simp, by simp⟩,
      fun _ _ _ => rfl, fun z => by simp [contracted]⟩
  | cons a l ih =>
    obtain ⟨H, hH, h0, e⟩ := ih
    refine ⟨fun z => K a z + contracted Y (K a) z * H z,
      (hK a).add (zero_add (-1 : ℤ) ▸ (isPointwise_contracted (hK a)).mul hH), fun z v h => ?_,
      fun z => ?_⟩
    · simp [h, h0 z v h]
    · rw [List.map_cons, List.prod_cons, ← e]
      exact one_sub_anticommutator_mul rfl (contracted_mul_diff (K a) z) (H z)

/-- A map with constant coefficients is an isomorphism up to homotopy if operators contract to its
image. -/
theorem isIso_of_contracted (hF : F ∈ S.ring) {f : X ⟶ Y} {i : X.carrier →ₗ[ℂ] Y.carrier}
    (hf : f.field = Forms.single ∅ fun _ => i) (hi : Function.Injective i)
    {K : S.Point → Module.End ℂ Y.carrier} (hK : IsPointwise Y (-1) K) (hKi : ∀ z w, K z (i w) = 0)
    (hr : ∀ z v, contracted Y K z v ∈ LinearMap.range i) :
    IsIso ((CategoryTheory.Quotient.functor EquivariantFactorization.homotopic).map f) := by
  obtain ⟨j, hj⟩ := i.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hi)
  have hji : ∀ w, j (i w) = w := LinearMap.congr_fun hj
  have he := isPointwise_contracted hK
  let p : S.Point → Y.carrier →ₗ[ℂ] X.carrier := fun z => j ∘ₗ contracted Y K z
  have hip : ∀ z v, i (p z v) = contracted Y K z v := fun z v => by
    obtain ⟨w, hw⟩ := hr z v
    show i (j (contracted Y K z v)) = _
    rw [← hw, hji]
  have hfi : ∀ z w, f.field ∅ z w = i w := fun z w => by rw [hf, Forms.single_apply_self]
  have hei : ∀ z w, contracted Y K z (i w) = i w := fun z w => by
    have h : Y.diff ∅ z (i w) = i (X.diff ∅ z w) := by
      rw [← hfi z, ← hfi z]
      exact (field_diff_empty f (const_mem_regularMaps w) z).symm
    simp [contracted, h, hKi]
  have hsi : ∀ z w, i (X.sign w) = Y.sign (i w) := fun z w => by
    rw [← hfi z, ← hfi z]
    exact sign_field_empty f z w
  have hri : ∀ s (z : S.Point) w, i (X.rep (strongIncl G n ℓ s) w) =
      Y.rep (strongIncl G n ℓ s) (i w) := fun s z w => by
    rw [← hfi (strongIncl G n ℓ s • z), ← hfi z]
    simpa using f.homogeneous.equivariant s ∅ z w
  have hp : S.IsHomogeneous Y.rep Y.sign X.rep X.sign 0 (Forms.single ∅ p) :=
    isHomogeneous_single_empty (fun v => linearMap_comp_mem_regularMaps j (he.regular v))
      (fun z v => hi (by rw [hsi z, hip, he.parity, map_smul, hip]))
      fun s z v => hi (by rw [hip, he.equivariant, map_smul, hri s z, hip])
  have hκ : S.IsHomogeneous Y.rep Y.sign Y.rep Y.sign (-1) (Forms.single ∅ K) :=
    isHomogeneous_single_empty hK.regular hK.parity hK.equivariant
  have hf' : ∀ m : S.cochains X.carrier, (cochainMap f m).1 = fun T z => i (m.1 T z) := fun m => by
    refine (congrArg (fun k => S.act X.sign Y.sign k m.1) hf).trans ?_
    exact act_single_empty_of_even X.sign_sign (fun z w => (hsi z w).symm) m.1
  refine isIso_of_leading hF f (isFormMap_actC (isParityRep_rep Y) (isParityRep_rep X)
    (isHomogeneousFor_top hp)) (isFormMap_actC (isParityRep_rep Y) (isParityRep_rep Y)
      (isHomogeneousFor_top hκ)) (fun m => Subtype.ext ?_) (fun m => Subtype.ext ?_) fun v z => ?_
  · rw [coe_actC, hf', act_single_empty_of_even Y.sign_sign fun z v => by
      simpa [Forms.single_apply_self] using hp.parity ∅ z v]
    exact funext fun T => funext fun z => (congrArg j (hei z _)).trans (hji _)
  · rw [coe_actC, hf', act_single_empty Y.sign_sign fun z v => by simpa using hK.parity z v]
    exact funext fun T => funext fun z => by simp [Forms.signedMap, hKi]
  · have e : Y.total ((actC Y.sign Y.sign (Forms.single ∅ K) hκ.regular (constC v)).1) ∅ z +
        S.act Y.sign Y.sign (Forms.single ∅ K) (Y.total (constC v : S.cochains Y.carrier).1) ∅ z +
        S.act X.sign Y.sign f.field
          (actC Y.sign X.sign (Forms.single ∅ p) hp.regular (constC v)).1 ∅ z = v := by
      rw [total_apply_empty, act_apply_empty, act_apply_empty, total_apply_empty, hfi, coe_actC,
        coe_actC, act_apply_empty, act_apply_empty, coe_constC]
      simp only [Forms.single_apply_self, hip]
      simp [contracted]
    exact e

end FurtherTheory
