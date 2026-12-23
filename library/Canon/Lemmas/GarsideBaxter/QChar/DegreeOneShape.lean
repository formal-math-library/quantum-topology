import Canon.Lemmas.GarsideBaxter.QChar.TensorShape

/-!
# The coproduct of `x⁻_{i,1}` and `h_{i,1}` on modules over the Borel algebra

The shape of `e_0` spreads by the adjoint action of the `e_i` to `x⁻_{i,1}` and `h_{i,1}`: modulo
maps that raise the first factor, `x⁻_{i,1}` goes to `x⁻_{i,1} ⊗ 1 + k_i ⊗ x⁻_{i,1}` and `h_{i,1}`
to `h_{i,1} ⊗ 1 + 1 ⊗ h_{i,1} - ∑_a ε_a [a_ia]_{q_i} e_a ⊗ x⁻_{a,1}`.

## Main statements

* `GarsideBaxter.QChar.IsBorelTensor.x_one_sub_mem`, `h_one_sub_mem`.
-/

open Module TensorProduct QuantumGroup QuantumGroup.QuantumAffine
open QuantumAffine (endTensor endTensor_mul endTensor_mem endTensor_one tensorMaps tensorMaps_mono
  adRaise adLower adRaise_apply adLower_apply mem_adWeight inv_mul_smul)

namespace GarsideBaxter.QChar

open Borel (adE adF lowerWord toLoop_cHalf toLoop_foldr_wOperator)

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}

/-- The word of `e_0` has weight minus the sum of its roots. -/
theorem lowerWord_mem_loopWeight : ∀ (l : List I) (j : I),
    lowerWord C q l j ∈ loopWeight C q (-pathSum l j)
  | [], j => by
    have h : (-pathSum [] j : I → ℤ) = ((-1 : ℤˣ) : ℤ) • Pi.single j 1 := funext fun x => by
      rcases eq_or_ne x j with rfl | hne <;> simp [pathSum, *]
    rw [h]
    exact x_mem_loopWeight (-1) j 1
  | i :: l, j => by
    have h : (-pathSum (i :: l) j : I → ℤ) = -pathSum l j - Pi.single i 1 := funext fun x => by
      simp only [pathSum, List.count_cons, Pi.neg_apply, Pi.sub_apply, Pi.single_apply, beq_iff_eq]
      rcases eq_or_ne x i with rfl | hne
      · simp; ring
      · simp [hne, Ne.symm hne]
    rw [h]
    exact (chevalleyTriples (toLoop C q)).adLower_mem i (lowerWord_mem_loopWeight l j)

/-- `e_0` is the word times the monomial of minus the highest root. -/
theorem toLoop_eZero_eq (l : List I) (j : I) :
    toLoop C q (QuantumAffine.eZero C q l j) =
      lowerWord C q l j * loopKMon C q (-pathSum l j) := by
  rw [QuantumAffine.eZero, map_mul, toLoop_foldr_wOperator, loopKMon_val, kTheta, kWeight,
    show (fun x => ((-1 : ℤˣ) : ℤ) * pathSum l j x) = -pathSum l j from funext fun x => by simp]

omit [DecidableEq I] in
/-- A monomial moves past `f_a`. -/
theorem loopKMon_mul_f (μ : I → ℤ) (a : I) :
    (loopKMon C q μ : QuantumLoop C q) * toLoop C q (x C q (-1) a 0) =
      ((qPow C q a ^ (-C.toWeight μ a) : ℂˣ) : ℂ) •
        (toLoop C q (x C q (-1) a 0) * loopKMon C q μ) := by
  have h := congrArg (toLoop C q)
    (kMonomial_mul_x (C := C) (q := q) (Finsupp.equivFunOnFinite.symm μ) (-1) a 0)
  rw [map_smul, map_mul, map_mul, rootLattice_pairing_eq, Units.val_neg, Units.val_one, neg_one_mul,
    ← mul_neg, zpow_mul, zpow_natCast] at h
  exact h

omit [DecidableEq I] in
/-- A word killed by `ad f_a` gives an element commuting with `f_a`. -/
theorem commute_f_of_adF_eq_zero {μ : I → ℤ} {u : QuantumLoop C q}
    (hu : u ∈ loopWeight C q μ) {a : I} (h0 : adF C q a u = 0) :
    Commute (u * loopKMon C q μ) (toLoop C q (x C q (-1) a 0)) := by
  have hk : ((kImage (toLoop C q) a)⁻¹ : (QuantumLoop C q)ˣ) * u =
      ((qPow C q a ^ (-C.toWeight μ a) : ℂˣ) : ℂ) •
        (u * ((kImage (toLoop C q) a)⁻¹ : (QuantumLoop C q)ˣ)) := by
    rw [inv_mul_smul (mem_adWeight.1 hu a)]
    simp only [zpow_neg]
  rw [Borel.adF_eq, Borel.loopK, adLower_apply, sub_eq_zero, hk, smul_mul_assoc, mul_assoc,
    Units.inv_mul_cancel_left] at h0
  change u * loopKMon C q μ * toLoop C q (x C q (-1) a 0) = _
  rw [mul_assoc, loopKMon_mul_f, mul_smul_comm, ← mul_assoc, ← smul_mul_assoc, ← h0, mul_assoc]

omit [Fintype I] [DecidableEq I] in
/-- `h_{i,1}` lowered by `f_a`. -/
theorem loopF_h (i a : I) :
    loopF C q a (toLoop C q (h C q i ⟨1, one_ne_zero⟩)) =
      (-(((qPow C q a : ℂ) - ((qPow C q a)⁻¹ : ℂˣ)) * qInt (qPow C q i) (C.cartan i a))) •
        toLoop C q (x C q (-1) a 1) := by
  rw [loopF_apply, map_h_commutator_x (toLoop_cHalf (C := C) (q := q)), smul_smul]
  simp

namespace IsBorelTensor

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [Module (borel C q) V]
  [IsScalarTower ℂ (borel C q) V] [AddCommGroup W] [Module ℂ W]
  [Module (borel C q) W] [IsScalarTower ℂ (borel C q) W]
  {ρ : borel C q →ₐ[ℂ] End ℂ (V ⊗[ℂ] W)} {l : List I} {j : I}
  (H : IsBorelTensor C q ρ l j) {F : ℤ → Submodule ℂ (End ℂ V)} (hF : IsRootFiltration C q F)
  (hC : C.IsFiniteType) (hq : ∀ i, ¬ IsOfFinOrder (qPow C q i))
  (hlow : ∀ a, adF C q a (lowerWord C q l j) = 0)
  (hgen : ∀ S : Submodule ℂ (QuantumLoop C q), (∀ i, ∀ y ∈ S, adE C q i y ∈ S) →
    lowerWord C q l j ∈ S → ∀ m, toLoop C q (x C q (-1) m 1) ∈ S)
include H hF hC hq hlow hgen

/-- `x⁻_{m,1} k_m⁻¹` has the shape of `e_0`. -/
theorem x_one_mem_shapeSpace (m : I) :
    toLoop C q (x C q (-1) m 1) * toLoop C q (k C q (-1) m) ∈
      shapeSpace C q V W F ρ (-Pi.single m 1) := by
  set T : (I → ℤ) → Submodule ℂ (QuantumLoop C q) := fun μ =>
    (shapeSpace C q V W F ρ μ).comap (LinearMap.mulRight ℂ (loopKMon C q μ : QuantumLoop C q))
  have hTW : ∀ μ, T μ ≤ loopWeight C q μ := fun μ u hu => by
    have h := mul_mem_loopWeight (mem_shapeSpace.1 hu).1 
      (loopKMon_mem_loopWeight (C := C) (q := q) (-μ))
    rwa [add_zero, LinearMap.mulRight_apply, mul_assoc, ← Units.val_mul, ← loopKMon_add,
      add_neg_cancel, loopKMon_zero, Units.val_one, mul_one] at h
  have hstep : ∀ i μ, ∀ u ∈ T μ, adE C q i u ∈ T (μ + Pi.single i 1) := fun i μ u hu => by
    have hu' : u * (loopKMon C q μ : QuantumLoop C q) ∈ shapeSpace C q V W F ρ μ := hu
    have h := H.raise_mem_shapeSpace hF hq i hu'
    rw [mul_assoc u (loopKMon C q μ : QuantumLoop C q), ← mul_smul_comm,
      ← e_mul_loopKMon, ← mul_assoc, ← mul_assoc u, ← sub_mul] at h
    change adE C q i u * _ ∈ shapeSpace C q V W F ρ _
    rwa [Borel.adE_eq, Borel.loopK, adRaise_apply, add_comm μ, loopKMon_add, Units.val_mul,
      loopKMon_single,
      ← kImage_val, ← mul_assoc, Units.inv_mul_cancel_right, add_comm (Pi.single i 1)]
  have hbase : lowerWord C q l j ∈ T (-pathSum l j) := by
    change lowerWord C q l j * _ ∈ shapeSpace C q V W F ρ _
    rw [← toLoop_eZero_eq]
    refine H.eZero_mem_shapeSpace (fun a => ?_) ?_
    · rw [toLoop_eZero_eq]
      exact commute_f_of_adF_eq_zero (lowerWord_mem_loopWeight l j) (hlow a)
    · rw [toLoop_eZero_eq]
      simpa using mul_mem_loopWeight (lowerWord_mem_loopWeight l j) (loopKMon_mem_loopWeight _)
  have hstable : ∀ i, ∀ y ∈ ⨆ μ, T μ, adE C q i y ∈ ⨆ μ, T μ := fun i => by
    change ⨆ μ, T μ ≤ (⨆ μ, T μ).comap (adE C q i)
    exact iSup_le fun μ u hu => Submodule.mem_iSup_of_mem _ (hstep i μ u hu)
  have hx := hgen _ hstable (Submodule.mem_iSup_of_mem _ hbase) m
  rw [iSup_split_single T (-Pi.single m 1)] at hx
  obtain ⟨s, hs, r, hr, hsr⟩ := Submodule.mem_sup.1 hx
  have hxw : toLoop C q (x C q (-1) m 1) ∈ loopWeight C q (-Pi.single m 1) := by
    simpa using x_mem_loopWeight (C := C) (q := q) (-1) m 1
  have hr0 : r = 0 := Submodule.disjoint_def.1 (iSupIndep_loopWeight hC hq (-Pi.single m 1)) r
    ((Submodule.add_mem_iff_right _ (hTW _ hs)).1 (hsr ▸ hxw))
    ((iSup₂_mono fun μ _ => hTW μ) hr)
  rw [hr0, add_zero] at hsr
  have h : s * loopKMon C q (-Pi.single m 1) ∈ shapeSpace C q V W F ρ (-Pi.single m 1) := hs
  rwa [hsr, loopKMon_neg_single] at h

/-- `x⁻_{m,1}` lies in the Borel algebra. -/
theorem x_one_mem_borel (m : I) : toLoop C q (x C q (-1) m 1) ∈ borel C q := by
  have h := mul_mem (mem_shapeSpace.1 (H.x_one_mem_shapeSpace hF hC hq hlow hgen m)).2.1
    (Borel.toLoop_k_mem_borel (C := C) (q := q) 1 m)
  rwa [mul_assoc, ← map_mul (toLoop C q) (k C q (-1) m), show k C q (-1) m * k C q 1 m = 1 by
    simpa using k_mul_k_neg (C := C) (q := q) (-1) m, map_one, mul_one] at h

/-- `h_{m,1}` has the shape of weight zero. -/
theorem h_one_mem_shapeSpace (m : I) :
    toLoop C q (h C q m ⟨1, one_ne_zero⟩) ∈ shapeSpace C q V W F ρ 0 := by
  have h := H.raise_mem_shapeSpace hF hq m (H.x_one_mem_shapeSpace hF hC hq hlow hgen m)
  rw [← loopKMon_neg_single, mul_assoc (toLoop C q (x C q (-1) m 1)), ← mul_smul_comm,
    ← e_mul_loopKMon, ← mul_assoc, ← mul_assoc (toLoop C q (x C q (-1) m 1)),
    ← sub_mul, loopKMon_neg_single, neg_add_cancel] at h
  rwa [← adRaise_lowering (toLoop_cHalf (C := C) (q := q)) hq m, adRaise_apply, kImage_inv_val]

/-- `x⁻_{m,1}` modulo raising. -/
theorem x_one_sub_mem (m : I) :
    extendBorel ρ (toLoop C q (x C q (-1) m 1)) -
        (endTensor ℂ V W (loopAct C q V (toLoop C q (x C q (-1) m 1))) 1 +
          endTensor ℂ V W (loopAct C q V (toLoop C q (k C q 1 m)))
            (loopAct C q W (toLoop C q (x C q (-1) m 1)))) ∈
      tensorMaps (F 1) ⊤ := by
  obtain ⟨-, hb, -, hd⟩ := mem_shapeSpace.1 (H.x_one_mem_shapeSpace hF hC hq hlow hgen m)
  have hx := H.x_one_mem_borel hF hC hq hlow hgen m
  have hk := Borel.toLoop_k_mem_borel (C := C) (q := q) 1 m
  have hk' := Borel.toLoop_k_mem_borel (C := C) (q := q) (-1) m
  have hkk : toLoop C q (k C q (-1) m) * toLoop C q (k C q 1 m) = 1 := by
    rw [← map_mul, show k C q (-1) m * k C q 1 m = 1 by
      simpa using k_mul_k_neg (C := C) (q := q) (-1) m, map_one]
  have hxk : toLoop C q (x C q (-1) m 1) * toLoop C q (k C q (-1) m) * toLoop C q (k C q 1 m) =
      toLoop C q (x C q (-1) m 1) := by rw [mul_assoc, hkk, mul_one]
  have hΔk : extendBorel ρ (toLoop C q (k C q 1 m)) = endTensor ℂ V W
      (loopAct C q V (toLoop C q (k C q 1 m))) (loopAct C q W (toLoop C q (k C q 1 m))) := by
    rw [loopAct, loopAct, extendBorel_apply _ hk, extendBorel_apply _ hk, extendBorel_apply _ hk]
    exact H.kk 1 m
  have hk0 : loopAct C q V (toLoop C q (k C q 1 m)) ∈ F 0 := by
    simpa using hF.weight_mem 0 _ hk (mem_loopWeight_zero fun i => k_mul_k_comm i m)
  have hX : shapeDefect C q V W ρ (-Pi.single m 1)
        (toLoop C q (x C q (-1) m 1) * toLoop C q (k C q (-1) m)) +
      ∑ a, endTensor ℂ V W (loopAct C q V (toLoop C q (x C q 1 a 0)))
        (loopAct C q W (loopF C q a (toLoop C q (x C q (-1) m 1) * toLoop C q (k C q (-1) m)))) ∈
      tensorMaps (F 1) ⊤ :=
    add_mem (tensorMaps_mono (hF.anti (by norm_num)) le_rfl hd)
      (sum_mem fun a _ => endTensor_mem (hF.e_mem a) Submodule.mem_top)
  have h3 := hF.tensorMaps_mul (p := 1) (m := 1) (n := 0) (by norm_num) hX
    (hΔk.symm ▸ endTensor_mem hk0 Submodule.mem_top :
      extendBorel ρ (toLoop C q (k C q 1 m)) ∈ tensorMaps (F 0) (⊤ : Submodule ℂ (End ℂ W)))
  convert h3 using 1
  rw [shapeDefect_apply, loopKMon_neg_single]
  simp only [sub_mul, add_mul, ← extendBorel_mul _ hb hk, hxk]
  simp only [hΔk, endTensor_mul, one_mul, loopAct, ← extendBorel_mul _ hb hk,
    ← extendBorel_mul _ hk' hk, hkk, hxk, extendBorel_one]
  abel

/-- `h_{m,1}` modulo raising by two. -/
theorem h_one_sub_mem (m : I) :
    extendBorel ρ (toLoop C q (h C q m ⟨1, one_ne_zero⟩)) -
        (endTensor ℂ V W (loopAct C q V (toLoop C q (h C q m ⟨1, one_ne_zero⟩))) 1 +
          endTensor ℂ V W 1 (loopAct C q W (toLoop C q (h C q m ⟨1, one_ne_zero⟩))) +
          ∑ a, (-(((qPow C q a : ℂ) - ((qPow C q a)⁻¹ : ℂˣ)) * qInt (qPow C q m) (C.cartan m a))) •
            endTensor ℂ V W (loopAct C q V (toLoop C q (x C q 1 a 0)))
              (loopAct C q W (toLoop C q (x C q (-1) a 1)))) ∈
      tensorMaps (F 2) ⊤ := by
  obtain ⟨-, -, -, hd⟩ := mem_shapeSpace.1 (H.h_one_mem_shapeSpace hF hC hq hlow hgen m)
  rw [shapeDefect_apply, loopKMon_zero, Units.val_one] at hd
  simpa only [loopF_h, map_smul, loopAct, extendBorel_one] using hd

end IsBorelTensor

end GarsideBaxter.QChar
