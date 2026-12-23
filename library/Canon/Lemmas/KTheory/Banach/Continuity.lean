/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Banach.AlmostIdempotent
import Canon.Lemmas.KTheory.Banach.Average
import Canon.Lemmas.KTheory.Banach.Near

/-!
# Continuity of equivariant `K_0`

Let `B i` be a directed system of Banach algebras with actions of a compact group, with norm
decreasing transition maps, and `s i : B i → A` compatible equivariant maps such that the images
are dense and an element with small image becomes small in the system.  Then every class over
`A` comes from some `B i`, and a class over `B i` that dies over `A` dies over some `B j`.

Two cases are used: the algebras of finite corners in an algebra of compact operators, and the
sections over the neighbourhoods of a point with the restrictions to the point.

## Main results

* `KTheory.AlgAction.IsLimitCone`: the hypotheses.
* `KTheory.AlgAction.IsLimitCone.exists_k0Map_eq`: every class over `A` comes from the system.
* `KTheory.AlgAction.IsLimitCone.exists_k0Map_eq_zero`: a class that dies over `A` dies in it.
-/

open Matrix
open scoped Matrix.Norms.Operator Topology

namespace KTheory

namespace AlgAction

variable {G : Type*} [Group G] [TopologicalSpace G] {A B : Type*}
  [NonUnitalNormedRing A] [NormedSpace ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
  [NonUnitalNormedRing B] [NormedSpace ℂ B] [IsScalarTower ℂ B B] [SMulCommClass ℂ B B]
  {α : AlgAction G A} {β : AlgAction G B} {κ : Type*} [Fintype κ] [DecidableEq κ]

section L1

omit [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] in
/-- The part in the algebra of an entry is bounded by the norm of the matrix. -/
theorem norm_snd_le_norm_toL1 [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
    (M : Matrix κ κ (Unitization ℂ A)) (k l : κ) : ‖(M k l).snd‖ ≤ ‖toL1 M‖ := by
  have h1 : ‖(toL1 M) k l‖₊ ≤ ‖toL1 M‖₊ := by
    rw [linfty_opNNNorm_def]
    refine le_trans ?_ (Finset.le_sup (f := fun i => ∑ j, ‖(toL1 M) i j‖₊) (Finset.mem_univ k))
    exact Finset.single_le_sum (f := fun j => ‖(toL1 M) k j‖₊) (fun _ _ => zero_le)
      (Finset.mem_univ l)
  refine le_trans ?_ (NNReal.coe_le_coe.2 h1)
  rw [coe_nnnorm, WithLp.unitization_norm_def]
  exact le_add_of_nonneg_left (norm_nonneg _)

omit [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] in
/-- A matrix with scalar part zero has norm less than `c` when the parts in the algebra have
small norms in each row. -/
theorem norm_toL1_lt [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
    {M : Matrix κ κ (Unitization ℂ A)} {c : ℝ} (hc : 0 < c) (h0 : ∀ k l, (M k l).fst = 0)
    (h : ∀ k, ∑ l, ‖(M k l).snd‖ < c) : ‖toL1 M‖ < c := by
  lift c to NNReal using hc.le
  rw [← coe_nnnorm, NNReal.coe_lt_coe, linfty_opNNNorm_def, Finset.sup_lt_iff (by exact_mod_cast hc)]
  intro k _
  rw [← NNReal.coe_lt_coe]
  refine lt_of_eq_of_lt ?_ (h k)
  push_cast
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [WithLp.unitization_norm_def]
  show ‖(M k l).fst‖ + ‖(M k l).snd‖ = _
  rw [h0, norm_zero, zero_add]

/-- The map of the normed matrix algebras of an algebra map. -/
noncomputable def l1Map (f : A →ₙₐ[ℂ] B) :
    Matrix κ κ (WithLp 1 (Unitization ℂ A)) →ₐ[ℂ] Matrix κ κ (WithLp 1 (Unitization ℂ B)) :=
  ((toL1 (A := B)).toAlgHom.comp (unitMap f).mapMatrix).comp (toL1 (A := A)).symm.toAlgHom

/-- The map of normed matrix algebras is the entrywise map. -/
@[simp]
theorem l1Map_toL1 (f : A →ₙₐ[ℂ] B) (M : Matrix κ κ (Unitization ℂ A)) :
    l1Map f (toL1 M) = toL1 (M.map (unitMap f)) := by
  simp [l1Map]

/-- The map of normed matrix algebras of a continuous map is continuous. -/
theorem continuous_l1Map {f : A →ₙₐ[ℂ] B} (hf : Continuous f) :
    Continuous (l1Map (κ := κ) f) := by
  refine continuous_toL1 (fun i j => ?_) fun i j => ?_
  · exact (continuous_fst_symm_toL1 i j).congr fun M => (fst_unitMap f _).symm
  · exact (hf.comp (continuous_snd_symm_toL1 i j)).congr fun M => (snd_unitMap f _).symm

/-- The idempotent near an almost idempotent intertwiner is an intertwiner. -/
theorem intertwines_spectralIdempotent [CompleteSpace A] {ρ : G →* Matrix κ κ ℂ}
    {M : Matrix κ κ (Unitization ℂ A)} (hM : Intertwines α.unitAction ρ ρ M)
    (h : IsAlmostIdempotent (toL1 M)) :
    Intertwines α.unitAction ρ ρ (toL1.symm (spectralIdempotent (toL1 M))) := by
  have : CompleteSpace (Matrix κ κ (WithLp 1 (Unitization ℂ A))) :=
    inferInstanceAs (CompleteSpace (κ → κ → WithLp 1 (Unitization ℂ A)))
  let S : Subalgebra ℂ (Matrix κ κ (WithLp 1 (Unitization ℂ A))) :=
    { carrier := {N | Intertwines α.unitAction ρ ρ (toL1.symm N)}
      mul_mem' := fun ha hb => by simpa using ha.mul hb
      add_mem' := fun ha hb => by simpa using ha.add hb
      algebraMap_mem' := fun r => by
        simp only [Set.mem_ofPred_eq, AlgEquiv.commutes]
        have hr : algebraMap ℂ (Matrix κ κ (Unitization ℂ A)) r =
            (r • (1 : Matrix κ κ ℂ)).map (algebraMap ℂ (Unitization ℂ A)) := by
          ext i j : 1
          rcases eq_or_ne i j with rfl | hij
          · simp [Matrix.algebraMap_matrix_apply]
          · simp [Matrix.algebraMap_matrix_apply, hij]
        rw [hr]
        exact intertwines_map_algebraMap fun g => by simp }
  have hS : IsClosed (S : Set (Matrix κ κ (WithLp 1 (Unitization ℂ A)))) :=
    isClosed_setOf_intertwines (α := α) (⇑ρ) (⇑ρ)
  have hMS : toL1 M ∈ S := by
    show Intertwines α.unitAction ρ ρ (toL1.symm (toL1 M))
    rwa [AlgEquiv.symm_apply_apply]
  have hhalf : (1 / 2 : ℂ) • (1 : Matrix κ κ (WithLp 1 (Unitization ℂ A))) ∈ S :=
    S.smul_mem S.one_mem _
  have hcorr : correction (toL1 M) ∈ S :=
    hS.mem_of_tendsto h.summable_norm.of_norm.hasSum (Filter.Eventually.of_forall fun t =>
      S.sum_mem fun k _ => S.smul_mem (S.pow_mem (S.sub_mem (S.mul_mem hMS hMS) hMS) k) _)
  exact S.add_mem hhalf (S.mul_mem (S.sub_mem hMS hhalf) hcorr)

omit [Fintype κ] [DecidableEq κ] in
/-- A matrix whose augmentation vanishes has scalar parts zero. -/
theorem fst_eq_zero_of_map_eq_zero {M : Matrix κ κ (Unitization ℂ A)}
    (h : M.map (Unitization.fstHom ℂ A) = 0) (k l : κ) : (M k l).fst = 0 :=
  congrFun (congrFun h k) l

/-- Twice a matrix minus one, in the normed algebra. -/
theorem two_mul_toL1_sub_one (M : Matrix κ κ (Unitization ℂ A)) :
    2 * toL1 M - 1 = toL1 (2 * M - 1) := by
  simp [two_mul]

/-- The norm of a matrix depends only on the norms of the two parts of its entries. -/
theorem norm_toL1_congr {M : Matrix κ κ (Unitization ℂ A)} {N : Matrix κ κ (Unitization ℂ B)}
    (h₁ : ∀ k l, (M k l).fst = (N k l).fst) (h₂ : ∀ k l, ‖(M k l).snd‖ = ‖(N k l).snd‖) :
    ‖toL1 M‖ = ‖toL1 N‖ := by
  rw [linfty_opNorm_def, linfty_opNorm_def]
  congr 1
  refine Finset.sup_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ext
  rw [coe_nnnorm, coe_nnnorm, WithLp.unitization_norm_def, WithLp.unitization_norm_def]
  exact congrArg₂ (· + ·) (congrArg _ (h₁ a b)) (h₂ a b)

omit [Fintype κ] [DecidableEq κ] in
/-- The image of a padded matrix is the padded image. -/
theorem map_pad {μ : Type*} [Fintype μ] [DecidableEq μ] (e : Matrix κ κ (Unitization ℂ A))
    (f : A →ₙₐ[ℂ] B) :
    (Matrix.fromBlocks (Matrix.fromBlocks e 0 0 (1 : Matrix μ μ (Unitization ℂ A))) 0 0
      (0 : Matrix (κ ⊕ μ) (κ ⊕ μ) (Unitization ℂ A))).map (unitMap f) =
    Matrix.fromBlocks (Matrix.fromBlocks (e.map (unitMap f)) 0 0 1) 0 0 0 := by
  rw [fromBlocks_map, fromBlocks_map, Matrix.map_one _ (map_zero _) (map_one _)]
  simp [Matrix.map_zero _ (map_zero (unitMap f))]

/-- Idempotents with the same matrix have the same class of rank zero. -/
theorem relClass_of_eq {ρ : G →* Matrix κ κ ℂ} (hρ : Continuous ρ)
    {e e' : Matrix κ κ (Unitization ℂ A)} (he : IsIdempotentElem e) (he' : IsIdempotentElem e')
    (heq : Intertwines α.unitAction ρ ρ e) (heq' : Intertwines α.unitAction ρ ρ e') (h : e = e') :
    relClass hρ he heq = relClass hρ he' heq' := by
  subst h
  rfl

/-- The class of the image of a padded idempotent is that of the image of the idempotent. -/
theorem relClass_map_pad {m : ℕ} {ρ : G →* Matrix κ κ ℂ} {θ : G →* Matrix (Fin m) (Fin m) ℂ}
    (hρ : Continuous ρ) (hθ : Continuous θ) {e : Matrix κ κ (Unitization ℂ A)}
    (f : A →ₙₐ[ℂ] B) {E : Matrix ((κ ⊕ Fin m) ⊕ (κ ⊕ Fin m)) ((κ ⊕ Fin m) ⊕ (κ ⊕ Fin m))
      (Unitization ℂ A)}
    (hE : E = Matrix.fromBlocks (Matrix.fromBlocks e 0 0 1) 0 0 0)
    (he : IsIdempotentElem (e.map (unitMap f)))
    (heq : Intertwines β.unitAction ρ ρ (e.map (unitMap f)))
    (hEi : IsIdempotentElem (E.map (unitMap f)))
    (hEq : Intertwines β.unitAction (blockRep (blockRep ρ θ) (blockRep ρ θ))
      (blockRep (blockRep ρ θ) (blockRep ρ θ)) (E.map (unitMap f))) :
    relClass (continuous_blockRep (continuous_blockRep hρ hθ) (continuous_blockRep hρ hθ))
      hEi hEq = relClass hρ he heq :=
  (relClass_of_eq _ _ _ _ _ (by rw [hE, map_pad])).trans (relClass_pad hρ hθ he heq)

end L1

section System

variable {ι : Type*} [Preorder ι] (Bs : ι → Type*) [∀ i, NonUnitalNormedRing (Bs i)]
  [∀ i, NormedSpace ℂ (Bs i)] [∀ i, IsScalarTower ℂ (Bs i) (Bs i)]
  [∀ i, SMulCommClass ℂ (Bs i) (Bs i)] (α : AlgAction G A) (βs : ∀ i, AlgAction G (Bs i))
  (t : ∀ {i j}, i ≤ j → Bs i →ₙₐ[ℂ] Bs j) (s : ∀ i, Bs i →ₙₐ[ℂ] A)

/-- A cone over a directed system of algebras with actions is a limit cone when the maps are
equivariant and compatible, the transition maps do not increase norms, the images of the
algebras of the system are dense and an element whose image is small becomes small in the
system. -/
structure IsLimitCone : Prop where
  /-- The index set is directed. -/
  directed : ∀ i j : ι, ∃ k, i ≤ k ∧ j ≤ k
  /-- The transition maps are equivariant. -/
  equivariant_map : ∀ {i j} (h : i ≤ j), (βs i).IsEquivariant (βs j) (t h)
  /-- The maps to the limit are equivariant. -/
  equivariant_cone : ∀ i, (βs i).IsEquivariant α (s i)
  /-- The maps to the limit are continuous. -/
  continuous_cone : ∀ i, Continuous (s i)
  /-- The transition maps compose. -/
  map_map : ∀ {i j k} (h : i ≤ j) (h' : j ≤ k) b, t h' (t h b) = t (h.trans h') b
  /-- The maps to the limit are compatible. -/
  cone_map : ∀ {i j} (h : i ≤ j) b, s j (t h b) = s i b
  /-- The transition maps do not increase the norm. -/
  norm_map_le : ∀ {i j} (h : i ≤ j) b, ‖t h b‖ ≤ ‖b‖
  /-- The images are dense. -/
  dense : ∀ a : A, ∀ ε : ℝ, 0 < ε → ∃ i b, ‖s i b - a‖ < ε
  /-- An element with small image becomes small. -/
  exists_norm_map_lt : ∀ i b (ε : ℝ), ‖s i b‖ < ε → ∃ j, ∃ h : i ≤ j, ‖t h b‖ < ε

variable {Bs α βs t s}

namespace IsLimitCone

omit [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [∀ i, IsScalarTower ℂ (Bs i) (Bs i)]
  [∀ i, SMulCommClass ℂ (Bs i) (Bs i)] in
/-- Finitely many elements are approximated from one index above a given one. -/
theorem exists_approx (hL : IsLimitCone Bs α βs t s) {X : Type*} [Finite X] (a : X → A) {ε : ℝ}
    (hε : 0 < ε) (i₀ : ι) : ∃ i, i₀ ≤ i ∧ ∃ b : X → Bs i, ∀ x, ‖s i (b x) - a x‖ < ε := by
  classical
  cases nonempty_fintype X
  choose j b hb using fun x => hL.dense (a x) ε hε
  have hup : ∀ F : Finset X, ∃ i, i₀ ≤ i ∧ ∀ x ∈ F, j x ≤ i := by
    intro F
    induction F using Finset.induction_on with
    | empty => exact ⟨i₀, le_rfl, by simp⟩
    | insert x F _ ih =>
      obtain ⟨i, hi, hF⟩ := ih
      obtain ⟨k, hk, hk'⟩ := hL.directed i (j x)
      exact ⟨k, hi.trans hk, fun y hy => by
        rcases Finset.mem_insert.1 hy with rfl | hy
        · exact hk'
        · exact (hF y hy).trans hk⟩
  obtain ⟨i, hi, h⟩ := hup Finset.univ
  exact ⟨i, hi, fun x => t (h x (Finset.mem_univ x)) (b x), fun x => by
    rw [hL.cone_map]; exact hb x⟩

omit [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [∀ i, IsScalarTower ℂ (Bs i) (Bs i)]
  [∀ i, SMulCommClass ℂ (Bs i) (Bs i)] in
/-- Finitely many elements become small together. -/
theorem exists_forall_norm_map_lt (hL : IsLimitCone Bs α βs t s) {X : Type*} [Finite X] {i : ι}
    (b : X → Bs i) (ε : X → ℝ) (h : ∀ x, ‖s i (b x)‖ < ε x) :
    ∃ j, ∃ hij : i ≤ j, ∀ x, ‖t hij (b x)‖ < ε x := by
  classical
  cases nonempty_fintype X
  have hup : ∀ F : Finset X, ∃ j, ∃ hij : i ≤ j, ∀ x ∈ F, ‖t hij (b x)‖ < ε x := by
    intro F
    induction F using Finset.induction_on with
    | empty => exact ⟨i, le_rfl, by simp⟩
    | insert x F _ ih =>
      obtain ⟨j, hij, hF⟩ := ih
      obtain ⟨k, hik, hk⟩ := hL.exists_norm_map_lt i (b x) (ε x) (h x)
      obtain ⟨m, hjm, hkm⟩ := hL.directed j k
      refine ⟨m, hij.trans hjm, fun y hy => ?_⟩
      rcases Finset.mem_insert.1 hy with rfl | hy
      · rw [← hL.map_map hik hkm]
        exact (hL.norm_map_le hkm _).trans_lt hk
      · rw [← hL.map_map hij hjm]
        exact (hL.norm_map_le hjm _).trans_lt (hF y hy)
  obtain ⟨j, hij, hj⟩ := hup Finset.univ
  exact ⟨j, hij, fun x => hj x (Finset.mem_univ x)⟩

/-- A matrix with scalar part zero and small image becomes small. -/
theorem exists_norm_toL1_lt (hL : IsLimitCone Bs α βs t s) {i : ι}
    {M : Matrix κ κ (Unitization ℂ (Bs i))} (h0 : ∀ k l, (M k l).fst = 0) {ε : ℝ} (hε : 0 < ε)
    (h : ‖toL1 (M.map (unitMap (s i)))‖ < ε) :
    ∃ j, ∃ hij : i ≤ j, ‖toL1 (M.map (unitMap (t hij)))‖ < ε := by
  set n := ‖toL1 (M.map (unitMap (s i)))‖
  set η : ℝ := (ε - n) / (Fintype.card κ + 1)
  have hη : 0 < η := div_pos (sub_pos.2 h) (by positivity)
  obtain ⟨j, hij, hj⟩ := hL.exists_forall_norm_map_lt (fun x : κ × κ => (M x.1 x.2).snd)
    (fun x => ‖s i (M x.1 x.2).snd‖ + η) fun x => lt_add_of_pos_right _ hη
  refine ⟨j, hij, norm_toL1_lt hε (fun k l => by simp [h0]) fun k => ?_⟩
  have hrow : ∑ l, ‖s i (M k l).snd‖ ≤ n := by
    have h1 : ∑ l, ‖(toL1 (M.map (unitMap (s i)))) k l‖₊ ≤
        ‖toL1 (M.map (unitMap (s i)))‖₊ := by
      rw [linfty_opNNNorm_def]
      exact Finset.le_sup (f := fun k => ∑ l, ‖(toL1 (M.map (unitMap (s i)))) k l‖₊)
        (Finset.mem_univ k)
    refine le_of_eq_of_le ?_ (NNReal.coe_le_coe.2 h1)
    push_cast
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [WithLp.unitization_norm_def]
    show _ = ‖((M.map (unitMap (s i))) k l).fst‖ + ‖((M.map (unitMap (s i))) k l).snd‖
    simp [h0]
  calc ∑ l, ‖((M.map (unitMap (t hij))) k l).snd‖
      ≤ ∑ l, (‖s i (M k l).snd‖ + η) := Finset.sum_le_sum fun l _ => by
        simpa using (hj (k, l)).le
    _ = (∑ l, ‖s i (M k l).snd‖) + Fintype.card κ * η := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ < n + (Fintype.card κ + 1) * η := by
        rw [add_mul, one_mul, ← add_assoc]
        exact (add_le_add hrow le_rfl).trans_lt (lt_add_of_pos_right _ hη)
    _ = ε := by simp only [η]; field_simp; ring

variable [IsTopologicalGroup G] [CompactSpace G] [CompleteSpace A] [∀ i, CompleteSpace (Bs i)]

/-- Every intertwiner over the limit is approximated by intertwiners with the same scalar part
over the system. -/
theorem exists_intertwiner_near (hL : IsLimitCone Bs α βs t s) {ρ : G →* Matrix κ κ ℂ}
    (hρ : Continuous ρ) {u : Matrix κ κ (Unitization ℂ A)}
    (hu : Intertwines α.unitAction ρ ρ u) {ε : ℝ} (hε : 0 < ε) (i₀ : ι) :
    ∃ i, i₀ ≤ i ∧ ∃ U : Matrix κ κ (Unitization ℂ (Bs i)),
      Intertwines (βs i).unitAction ρ ρ U ∧ (∀ k l, (U k l).fst = (u k l).fst) ∧
        ‖toL1 (U.map (unitMap (s i))) - toL1 u‖ < ε := by
  borelize G
  set u₀ : Matrix κ κ ℂ := u.map (Unitization.fstHom ℂ A) with hu₀
  have hu₀c : ∀ g, ρ g * u₀ = u₀ * ρ g := fun g => by
    have h1 : u₀.map ((1 : G →* (ℂ →ₐ[ℂ] ℂ)) g) = u₀ := Matrix.ext fun k l => by simp
    have h2 := hu.map_algHom (τ := (1 : G →* (ℂ →ₐ[ℂ] ℂ))) _ α.fstHom_unitAction g
    rw [h1] at h2
    simpa using h2
  set a : Matrix κ κ A := u.map fun x => x.snd with ha
  have hfix : ∀ g, α.twist ρ ρ g a = a := by
    refine (intertwines_map_inr_iff α ρ ρ a).1 fun g => ?_
    have h1 : (a.map fun x => (x : Unitization ℂ A)) =
        u - u₀.map (algebraMap ℂ (Unitization ℂ A)) := by
      ext k l <;> simp [ha, hu₀, Unitization.algebraMap_eq_inl, sub_eq_add_neg]
    rw [h1, Matrix.map_sub _ (map_sub (α.unitAction g)), Matrix.mul_sub, Matrix.sub_mul, hu g,
      intertwines_map_algebraMap (σ := α.unitAction) hu₀c g]
  set η : ℝ := ε / 2 / (Fintype.card κ + 1)
  have hη : 0 < η := by positivity
  have hnear : ∀ᶠ c in 𝓝 a, ∀ g : G, ∀ k l, ‖α.twist ρ ρ g c k l - a k l‖ < η := by
    refine (isCompact_univ.eventually_forall_of_forall_eventually (x₀ := a)
      (P := fun c g => ∀ k l, ‖α.twist ρ ρ g c k l - a k l‖ < η) fun g _ => ?_).mono
      fun c hc g => hc g (Set.mem_univ g)
    simp only [Filter.eventually_all]
    intro k l
    have hc : Continuous fun z : Matrix κ κ A × G => α.twist ρ ρ z.2 z.1 k l :=
      ((continuous_twist hρ hρ).comp
        (continuous_snd.prodMk continuous_fst)).matrix_elem k l
    exact ((hc.sub continuous_const).norm.tendsto' (a, g) 0 (by
      show ‖α.twist ρ ρ g a k l - a k l‖ = 0
      rw [hfix g, sub_self, norm_zero])).eventually
      (gt_mem_nhds hη)
  obtain ⟨r, hr, hball⟩ : ∃ r > 0, ∀ c : Matrix κ κ A, (∀ k l, ‖c k l - a k l‖ < r) →
      ∀ g : G, ∀ k l, ‖α.twist ρ ρ g c k l - a k l‖ < η := by
    have hnear' : ∀ᶠ c in 𝓝 (fun k l => a k l),
        ∀ g : G, ∀ k l, ‖α.twist ρ ρ g (Matrix.of c) k l - a k l‖ < η := hnear
    obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff.1 hnear'
    refine ⟨r, hr, fun c hc => h ((dist_pi_lt_iff hr).2 fun k => (dist_pi_lt_iff hr).2 fun l => ?_)⟩
    simpa [dist_eq_norm] using hc k l
  obtain ⟨i, hi, b, hb⟩ := hL.exists_approx (fun x : κ × κ => a x.1 x.2) (lt_min hr hη) i₀
  set c : Matrix κ κ (Bs i) := Matrix.of fun k l => b (k, l) with hc
  refine ⟨i, hi, u₀.map (algebraMap ℂ (Unitization ℂ (Bs i))) +
    ((βs i).average ρ ρ c).map (fun x => (x : Unitization ℂ (Bs i))),
    (intertwines_map_algebraMap hu₀c).add (intertwines_average hρ hρ c),
    fun k l => by simp [hu₀, Unitization.algebraMap_eq_inl], ?_⟩
  have hcs : ∀ k l, ‖(c.map (s i)) k l - a k l‖ < r ∧ ‖(c.map (s i)) k l - a k l‖ < η :=
    fun k l => lt_min_iff.1 (by simpa [hc] using hb (k, l))
  have hav : ∀ k l, ‖α.average ρ ρ (c.map (s i)) k l - a k l‖ ≤ η := fun k l => by
    have hint := integrable_twist (α := α) (π := ρ) (ρ := ρ) hρ hρ (c.map (s i)) k l
    rw [show a k l = ∫ _g, a k l ∂probHaar G by simp, average, Matrix.of_apply,
      ← MeasureTheory.integral_sub hint (MeasureTheory.integrable_const _)]
    refine (MeasureTheory.norm_integral_le_of_norm_le_const (C := η)
      (.of_forall fun g => (hball _ (fun k l => (hcs k l).1) g k l).le)).trans ?_
    simp
  rw [← map_sub]
  refine norm_toL1_lt hε (fun k l => by simp [hu₀, Unitization.algebraMap_eq_inl, sub_eq_add_neg]) fun k => ?_
  refine lt_of_le_of_lt (Finset.sum_le_sum (g := fun _ => η) fun l _ => ?_) ?_
  · have hm := congrFun (congrFun ((hL.equivariant_cone i).map_average (π := ρ) (ρ := ρ)
      (hL.continuous_cone i) hρ hρ c) k) l
    refine le_of_eq_of_le (congrArg _ ?_) (hav k l)
    rw [← hm]
    simp [ha, Unitization.algebraMap_eq_inl, sub_eq_add_neg]
  · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    calc (Fintype.card κ : ℝ) * η ≤ (Fintype.card κ + 1) * η := by
          exact mul_le_mul_of_nonneg_right (by linarith) hη.le
      _ = ε / 2 := by simp only [η]; field_simp
      _ < ε := half_lt_self hε

/-- Every class over the limit comes from an algebra of the system. -/
theorem exists_k0Map_eq [Nonempty ι] (hL : IsLimitCone Bs α βs t s) (x : α.k0) :
    ∃ i, ∃ y : (βs i).k0, k0Map (s i) (hL.equivariant_cone i) y = x := by
  obtain ⟨n, ρ, hρ, e, he, heq, rfl⟩ := exists_eq_relClass x
  have : CompleteSpace (Matrix (Fin n) (Fin n) (WithLp 1 (Unitization ℂ A))) :=
    inferInstanceAs (CompleteSpace (Fin n → Fin n → WithLp 1 (Unitization ℂ A)))
  have hee : toL1 e * toL1 e = toL1 e := by rw [← map_mul, he.eq]
  -- a bound within which the idempotent near the approximation is conjugate to `e`
  obtain ⟨ε, hε, hconj⟩ : ∃ ε > 0, ∀ q : Matrix (Fin n) (Fin n) (WithLp 1 (Unitization ℂ A)),
      ‖q - toL1 e‖ < ε → ‖q * q - q‖ < 1 / 8 ∧
        ‖spectralIdempotent q - toL1 e‖ * ‖2 * toL1 e - 1‖ < 1 := by
    have hsq : Filter.Tendsto (fun q => ‖q * q - q‖) (𝓝 (toL1 e)) (𝓝 0) :=
      ((continuous_id.mul continuous_id).sub continuous_id).norm.tendsto' _ _ (by simp [hee])
    have hbd : Filter.Tendsto (fun q => (‖q - (1 / 2 : ℂ) • 1‖ * (4 * ‖q * q - q‖ /
        (1 - 4 * ‖q * q - q‖)) + ‖q - toL1 e‖) * ‖2 * toL1 e - 1‖) (𝓝 (toL1 e)) (𝓝 0) := by
      have h1 := (((continuous_id.sub (continuous_const (y := (1 / 2 : ℂ) •
        (1 : Matrix (Fin n) (Fin n) (WithLp 1 (Unitization ℂ A)))))).norm.tendsto (toL1 e)).mul
        ((hsq.const_mul 4).div (tendsto_const_nhds.sub (hsq.const_mul 4)) (by norm_num :
          (1 : ℝ) - 4 * 0 ≠ 0))).add
        ((continuous_id.sub (continuous_const (y := toL1 e))).norm.tendsto' (toL1 e) 0 (by simp))
      simpa using h1.mul_const ‖2 * toL1 e - 1‖
    obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.1
      ((hsq.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 8 by norm_num))).and
        (hbd.eventually (gt_mem_nhds one_pos)))
    refine ⟨ε, hε, fun q hq => ?_⟩
    obtain ⟨h1, h2⟩ := h (show dist q (toL1 e) < ε by rwa [dist_eq_norm])
    refine ⟨h1, lt_of_le_of_lt (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)) h2⟩
    exact (norm_sub_le_norm_sub_add_norm_sub _ q _).trans
      (add_le_add (norm_spectralIdempotent_sub_le (by linarith)) le_rfl)
  obtain ⟨i, -, U, hU, hU0, hUe⟩ :=
    hL.exists_intertwiner_near hρ heq hε (Classical.arbitrary ι)
  obtain ⟨hsmall, hnear⟩ := hconj _ hUe
  have hfst : ∀ k l, ((U * U - U) k l).fst = 0 := fun k l => by
    have h1 : U.map (Unitization.fstHom ℂ (Bs i)) = e.map (Unitization.fstHom ℂ A) :=
      Matrix.ext fun k l => hU0 k l
    have h2 : (U * U - U).map (Unitization.fstHom ℂ (Bs i)) = 0 := by
      rw [Matrix.map_sub _ (map_sub _), Matrix.map_mul, h1, ← Matrix.map_mul, he.eq, sub_self]
    exact fst_eq_zero_of_map_eq_zero h2 k l
  obtain ⟨j, hij, hj⟩ := hL.exists_norm_toL1_lt hfst (show (0 : ℝ) < 1 / 8 by norm_num)
    (by
      rwa [Matrix.map_sub _ (map_sub (unitMap (s i))), Matrix.map_mul, map_sub toL1,
        map_mul toL1])
  set V := U.map (unitMap (t hij)) with hV
  have : CompleteSpace (Matrix (Fin n) (Fin n) (WithLp 1 (Unitization ℂ (Bs j)))) :=
    inferInstanceAs (CompleteSpace (Fin n → Fin n → WithLp 1 (Unitization ℂ (Bs j))))
  have hjV : ‖toL1 V * toL1 V - toL1 V‖ < 1 / 8 := by
    rwa [hV, ← map_mul, ← map_sub, ← Matrix.map_mul, ← Matrix.map_sub _ (map_sub _)]
  have hVa : IsAlmostIdempotent (toL1 V) :=
    isAlmostIdempotent_of_norm_pow_lt one_ne_zero (by rw [pow_one, pow_one]; linarith)
  have hVq : Intertwines (βs j).unitAction ρ ρ V :=
    hU.map_algHom _ (hL.equivariant_map hij).unitMap
  set d := toL1.symm (spectralIdempotent (toL1 V))
  have hd : IsIdempotentElem d := hVa.isIdempotentElem.map (toL1 (A := Bs j)).symm
  have hdq := intertwines_spectralIdempotent hVq hVa
  have himg : toL1 (d.map (unitMap (s j))) =
      spectralIdempotent (toL1 (U.map (unitMap (s i)))) := by
    rw [← l1Map_toL1, AlgEquiv.apply_symm_apply,
      map_spectralIdempotent hVa _ (continuous_l1Map (hL.continuous_cone j)), l1Map_toL1]
    congr 2
    ext k l <;> simp [hV, hL.cone_map]
  refine ⟨j, relClass hρ hd hdq, ?_⟩
  rw [k0Map_relClass]
  obtain ⟨w, w', hw, hw', h₁, h₂, hc⟩ := exists_conj_of_norm_lt he
    (isIdempotentElem_map_algHom hd _) heq
    (hdq.map_algHom _ (hL.equivariant_cone j).unitMap) (by rwa [himg])
  exact (relClass_congr hρ hρ _ _ _ _ (IdemEquiv.of_conj hw hw' h₁ h₂ he heq hc)).symm

/-- An invertible intertwiner over the limit is approximated, with the same scalar part, by
invertible intertwiners over the system. -/
theorem exists_inverse_near (hL : IsLimitCone Bs α βs t s) {ρ : G →* Matrix κ κ ℂ}
    (hρ : Continuous ρ) {w w' : Matrix κ κ (Unitization ℂ A)}
    (hw : Intertwines α.unitAction ρ ρ w) (hw' : Intertwines α.unitAction ρ ρ w')
    (h₁ : w' * w = 1) (h₂ : w * w' = 1) {ε : ℝ} (hε : 0 < ε) (i₀ : ι) :
    ∃ j, i₀ ≤ j ∧ ∃ W Z : Matrix κ κ (Unitization ℂ (Bs j)),
      Intertwines (βs j).unitAction ρ ρ W ∧ (∀ k l, (W k l).fst = (w k l).fst) ∧
        Z * W = 1 ∧ W * Z = 1 ∧ ‖toL1 (W.map (unitMap (s j))) - toL1 w‖ < ε := by
  have : CompleteSpace (Matrix κ κ (WithLp 1 (Unitization ℂ A))) :=
    inferInstanceAs (CompleteSpace (κ → κ → WithLp 1 (Unitization ℂ A)))
  obtain ⟨η, hη, hprod⟩ : ∃ η > 0, ∀ q q', ‖q - toL1 w‖ < η → ‖q' - toL1 w'‖ < η →
      ‖q' * q - 1‖ < 1 ∧ ‖q * q' - 1‖ < 1 := by
    have e1 : toL1 w' * toL1 w = 1 := by rw [← map_mul, h₁, map_one]
    have e2 : toL1 w * toL1 w' = 1 := by rw [← map_mul, h₂, map_one]
    have c1 : Continuous fun z : Matrix κ κ (WithLp 1 (Unitization ℂ A)) ×
        Matrix κ κ (WithLp 1 (Unitization ℂ A)) => ‖z.2 * z.1 - 1‖ :=
      ((continuous_snd.mul continuous_fst).sub continuous_const).norm
    have c2 : Continuous fun z : Matrix κ κ (WithLp 1 (Unitization ℂ A)) ×
        Matrix κ κ (WithLp 1 (Unitization ℂ A)) => ‖z.1 * z.2 - 1‖ :=
      ((continuous_fst.mul continuous_snd).sub continuous_const).norm
    have hev := ((c1.tendsto' (toL1 w, toL1 w') 0 (by simp [e1])).eventually
      (gt_mem_nhds one_pos)).and ((c2.tendsto' (toL1 w, toL1 w') 0 (by simp [e2])).eventually
      (gt_mem_nhds one_pos))
    obtain ⟨η, hη, h⟩ := Metric.eventually_nhds_iff.1 hev
    refine ⟨η, hη, fun q q' hq hq' => h (y := (q, q')) ?_⟩
    rw [Prod.dist_eq, max_lt_iff, dist_eq_norm, dist_eq_norm]
    exact ⟨hq, hq'⟩
  obtain ⟨i₁, hi₁, W₁, hW₁q, hW₁0, hW₁⟩ :=
    hL.exists_intertwiner_near hρ hw (lt_min hη hε) i₀
  obtain ⟨i₂, hi₂, W₂, hW₂q, hW₂0, hW₂⟩ := hL.exists_intertwiner_near hρ hw' hη i₁
  set W := W₁.map (unitMap (t hi₂))
  have hWs : W.map (unitMap (s i₂)) = W₁.map (unitMap (s i₁)) := by
    ext k l <;> simp [W, hL.cone_map]
  rw [← hWs] at hW₁
  obtain ⟨hp, hp'⟩ := hprod _ _ (hW₁.trans_le (min_le_left _ _)) hW₂
  have a1 : W₂.map (Unitization.fstHom ℂ (Bs i₂)) = w'.map (Unitization.fstHom ℂ A) :=
    Matrix.ext fun k l => hW₂0 k l
  have a2 : W.map (Unitization.fstHom ℂ (Bs i₂)) = w.map (Unitization.fstHom ℂ A) :=
    Matrix.ext fun k l => by simp [W, hW₁0 k l]
  have hfst₁ : (W₂ * W - 1).map (Unitization.fstHom ℂ (Bs i₂)) = 0 := by
    rw [Matrix.map_sub _ (map_sub _), Matrix.map_mul, a1, a2, ← Matrix.map_mul, h₁,
      Matrix.map_one _ (map_zero _) (map_one _), Matrix.map_one _ (map_zero _) (map_one _),
      sub_self]
  have hfst₂ : (W * W₂ - 1).map (Unitization.fstHom ℂ (Bs i₂)) = 0 := by
    rw [Matrix.map_sub _ (map_sub _), Matrix.map_mul, a1, a2, ← Matrix.map_mul, h₂,
      Matrix.map_one _ (map_zero _) (map_one _), Matrix.map_one _ (map_zero _) (map_one _),
      sub_self]
  obtain ⟨j₁, hj₁, hb₁⟩ := hL.exists_norm_toL1_lt
    (fst_eq_zero_of_map_eq_zero (M := W₂ * W - 1) hfst₁)
    one_pos (by
      rw [Matrix.map_sub _ (map_sub (unitMap (s i₂))), Matrix.map_mul,
        Matrix.map_one _ (map_zero (unitMap (s i₂))) (map_one (unitMap (s i₂))), map_sub toL1,
        map_mul toL1, map_one toL1]
      exact hp)
  obtain ⟨j₂, hj₂, hb₂⟩ := hL.exists_norm_toL1_lt
    (fst_eq_zero_of_map_eq_zero (M := W * W₂ - 1) hfst₂)
    one_pos (by
      rw [Matrix.map_sub _ (map_sub (unitMap (s i₂))), Matrix.map_mul,
        Matrix.map_one _ (map_zero (unitMap (s i₂))) (map_one (unitMap (s i₂))), map_sub toL1,
        map_mul toL1, map_one toL1]
      exact hp')
  obtain ⟨j, hj₁j, hj₂j⟩ := hL.directed j₁ j₂
  have hij : i₂ ≤ j := hj₁.trans hj₁j
  have hunit : ∀ {j'} (h : i₂ ≤ j') (h' : j' ≤ j) (X : Matrix κ κ (Unitization ℂ (Bs i₂))),
      ‖toL1 ((X - 1).map (unitMap (t h)))‖ < 1 → IsUnit (X.map (unitMap (t hij))) := by
    intro j' h h' X hX
    have : CompleteSpace (Matrix κ κ (WithLp 1 (Unitization ℂ (Bs j')))) :=
      inferInstanceAs (CompleteSpace (κ → κ → WithLp 1 (Unitization ℂ (Bs j'))))
    rw [Matrix.map_sub _ (map_sub (unitMap (t h))), Matrix.map_one _ (map_zero _) (map_one _),
      map_sub toL1, map_one toL1, ← norm_neg, neg_sub] at hX
    have h3 : IsUnit (toL1 (X.map (unitMap (t h)))) := by
      have := (Units.oneSub _ hX).isUnit
      rwa [Units.val_oneSub, sub_sub_cancel] at this
    have h4 := (h3.map (toL1 (A := Bs j')).symm).map (unitMap (t h')).mapMatrix
    rw [AlgEquiv.symm_apply_apply] at h4
    convert h4 using 1
    ext k l <;> simp [hL.map_map]
  obtain ⟨p, hp⟩ := hunit hj₁ hj₁j _ hb₁
  obtain ⟨p', hp'⟩ := hunit hj₂ hj₂j _ hb₂
  rw [Matrix.map_mul] at hp hp'
  have hl : ((↑p⁻¹ : Matrix κ κ (Unitization ℂ (Bs j))) * W₂.map (unitMap (t hij))) * W.map (unitMap (t hij)) = 1 := by
    rw [mul_assoc, ← hp, Units.inv_mul]
  have hr : W.map (unitMap (t hij)) * (W₂.map (unitMap (t hij)) * (↑p'⁻¹ : Matrix κ κ (Unitization ℂ (Bs j)))) = 1 := by
    rw [← mul_assoc, ← hp', Units.mul_inv]
  refine ⟨j, hi₁.trans (hi₂.trans hij), W.map (unitMap (t hij)),
    (↑p⁻¹ : Matrix κ κ (Unitization ℂ (Bs j))) * W₂.map (unitMap (t hij)), ?_, fun k l => ?_, hl, ?_, ?_⟩
  · exact (hW₁q.map_algHom _ (hL.equivariant_map hi₂).unitMap).map_algHom _
      (hL.equivariant_map hij).unitMap
  · simp [W, hW₁0 k l]
  · rw [left_inv_eq_right_inv hl hr]; exact hr
  · have h5 : (W.map (unitMap (t hij))).map (unitMap (s j)) = W.map (unitMap (s i₂)) := by
      ext k l <;> simp [hL.cone_map]
    rw [h5]
    exact hW₁.trans_le (min_le_right _ _)

omit [IsTopologicalGroup G] [CompactSpace G] [CompleteSpace A] in
/-- An idempotent intertwiner over the system whose image is near a scalar idempotent becomes
conjugate to that idempotent. -/
theorem exists_idemEquiv_scalarPart (hL : IsLimitCone Bs α βs t s) {ρ : G →* Matrix κ κ ℂ}
    {i : ι} {d : Matrix κ κ (Unitization ℂ (Bs i))} (hd : IsIdempotentElem d)
    (hdq : Intertwines (βs i).unitAction ρ ρ d)
    (h : ‖toL1 (d.map (unitMap (s i))) - toL1 ((scalarPart d).map (unitMap (s i)))‖ <
      (‖2 * toL1 ((scalarPart d).map (unitMap (s i))) - 1‖ + 1)⁻¹) :
    ∃ k, ∃ hik : i ≤ k, IdemEquiv (βs k).unitAction ρ ((scalarPart d).map (unitMap (t hik))) ρ
      (d.map (unitMap (t hik))) := by
  have hfst : ∀ k l, ((d - scalarPart d) k l).fst = 0 := fun k l => by
    simp [scalarPart, Algebra.ofId_apply, Unitization.algebraMap_eq_inl, sub_eq_add_neg]
  set c : ℝ := (‖2 * toL1 ((scalarPart d).map (unitMap (s i))) - 1‖ + 1)⁻¹
  have hc : 0 < c := by positivity
  obtain ⟨k, hik, hk⟩ := hL.exists_norm_toL1_lt hfst hc (by
    rwa [Matrix.map_sub _ (map_sub (unitMap (s i))), map_sub toL1])
  refine ⟨k, hik, ?_⟩
  have hnorm : ‖2 * toL1 ((scalarPart d).map (unitMap (t hik))) - 1‖ =
      ‖2 * toL1 ((scalarPart d).map (unitMap (s i))) - 1‖ := by
    rw [two_mul_toL1_sub_one, two_mul_toL1_sub_one]
    refine norm_toL1_congr (fun a b => ?_) fun a b => ?_
    all_goals rcases eq_or_ne a b with rfl | hab
    all_goals simp [*, two_mul, scalarPart, Algebra.ofId_apply, Unitization.algebraMap_eq_inl,
      sub_eq_add_neg]
  have hlt : ‖toL1 (d.map (unitMap (t hik))) - toL1 ((scalarPart d).map (unitMap (t hik)))‖ *
      ‖2 * toL1 ((scalarPart d).map (unitMap (t hik))) - 1‖ < 1 := by
    rw [← map_sub, ← Matrix.map_sub _ (map_sub _), hnorm]
    calc ‖toL1 ((d - scalarPart d).map (unitMap (t hik)))‖ *
          ‖2 * toL1 ((scalarPart d).map (unitMap (s i))) - 1‖
        ≤ c * ‖2 * toL1 ((scalarPart d).map (unitMap (s i))) - 1‖ :=
          mul_le_mul_of_nonneg_right hk.le (norm_nonneg _)
      _ < c * (‖2 * toL1 ((scalarPart d).map (unitMap (s i))) - 1‖ + 1) :=
          mul_lt_mul_of_pos_left (lt_add_one _) hc
      _ = 1 := inv_mul_cancel₀ (by positivity)
  have hP := isIdempotentElem_map_algHom (isIdempotentElem_scalarPart hd) (unitMap (t hik))
  have hPq := (intertwines_scalarPart hdq).map_algHom _ (hL.equivariant_map hik).unitMap
  obtain ⟨v, v', hv, hv', k₁, k₂, hvc⟩ := exists_conj_of_norm_lt hP
    (isIdempotentElem_map_algHom hd _) hPq
    (hdq.map_algHom _ (hL.equivariant_map hik).unitMap) hlt
  exact IdemEquiv.of_conj hv hv' k₁ k₂ hP hPq hvc

/-- An idempotent intertwiner over the system whose image is conjugate to its scalar part by
an intertwiner with scalar part one has class zero in the system. -/
theorem exists_relClass_eq_zero (hL : IsLimitCone Bs α βs t s) {ρ : G →* Matrix κ κ ℂ}
    (hρ : Continuous ρ) {i : ι} {E : Matrix κ κ (Unitization ℂ (Bs i))} (hE : IsIdempotentElem E)
    (hEq : Intertwines (βs i).unitAction ρ ρ E) {w w' : Matrix κ κ (Unitization ℂ A)}
    (hw : Intertwines α.unitAction ρ ρ w) (hw' : Intertwines α.unitAction ρ ρ w')
    (h₁ : w' * w = 1) (h₂ : w * w' = 1) (hw1 : scalarPart w = 1)
    (hconj : w * E.map (unitMap (s i)) = scalarPart (E.map (unitMap (s i))) * w) :
    ∃ k, ∃ hik : i ≤ k, relClass hρ (isIdempotentElem_map_algHom hE (unitMap (t hik)))
      (hEq.map_algHom _ (hL.equivariant_map hik).unitMap) = 0 := by
  have : CompleteSpace (Matrix κ κ (WithLp 1 (Unitization ℂ A))) :=
    inferInstanceAs (CompleteSpace (κ → κ → WithLp 1 (Unitization ℂ A)))
  set E₀ := toL1 (E.map (unitMap (s i)))
  set P := toL1 ((scalarPart E).map (unitMap (s i)))
  set c : ℝ := (‖2 * P - 1‖ + 1)⁻¹
  have hc : 0 < c := by positivity
  obtain ⟨ε, hε, hnear⟩ : ∃ ε > 0, ∀ q, ‖q - toL1 w‖ < ε →
      ‖q * E₀ * Ring.inverse q - P‖ < c := by
    obtain ⟨u, hu⟩ : IsUnit (toL1 w) :=
      ⟨⟨toL1 w, toL1 w', by rw [← map_mul, h₂, map_one], by rw [← map_mul, h₁, map_one]⟩, rfl⟩
    have hinv : Ring.inverse (toL1 w) = toL1 w' := by
      rw [← hu, Ring.inverse_unit]
      exact Units.inv_eq_of_mul_eq_one_right (by rw [hu, ← map_mul, h₂, map_one])
    have hct : ContinuousAt (fun q => q * E₀ * Ring.inverse q - P) (toL1 w) :=
      ((continuousAt_id.mul continuousAt_const).mul
        (by rw [← hu]; exact NormedRing.inverse_continuousAt u)).sub continuousAt_const
    have h0 : toL1 w * E₀ * Ring.inverse (toL1 w) - P = 0 := by
      rw [hinv, ← map_mul, hconj, ← map_mul, mul_assoc, h₂, mul_one, scalarPart_map_unitMap,
        sub_self]
    have htend := hct.norm.tendsto
    simp only [h0, norm_zero] at htend
    obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.1 (htend.eventually (gt_mem_nhds hc))
    exact ⟨ε, hε, fun q hq => h (by rwa [dist_eq_norm])⟩
  obtain ⟨j, hij, W, Z, hW, hW0, hZ₁, hZ₂, hWw⟩ :=
    hL.exists_inverse_near hρ hw hw' h₁ h₂ hε i
  have hZ : Intertwines (βs j).unitAction ρ ρ Z := hW.of_inverse hZ₁ hZ₂
  set Ej := E.map (unitMap (t hij))
  have hEj : IsIdempotentElem Ej := isIdempotentElem_map_algHom hE _
  have hEjq : Intertwines (βs j).unitAction ρ ρ Ej :=
    hEq.map_algHom _ (hL.equivariant_map hij).unitMap
  set d := W * Ej * Z
  have hd : IsIdempotentElem d := by
    show W * Ej * Z * (W * Ej * Z) = W * Ej * Z
    rw [show W * Ej * Z * (W * Ej * Z) = W * Ej * (Z * W) * Ej * Z by
      simp only [Matrix.mul_assoc], hZ₁, Matrix.mul_one, Matrix.mul_assoc W Ej Ej, hEj.eq]
  have hdq : Intertwines (βs j).unitAction ρ ρ d := (hW.mul hEjq).mul hZ
  have hWs : scalarPart W = 1 := by
    have h3 : (W.map (Unitization.fstHom ℂ (Bs j))) = w.map (Unitization.fstHom ℂ A) :=
      Matrix.ext fun k l => hW0 k l
    have h4 : w.map (Unitization.fstHom ℂ A) = 1 := by
      have := congrArg (fun M => M.map (Unitization.fstHom ℂ A)) hw1
      simp only [scalarPart, Matrix.map_one _ (map_zero _) (map_one _)] at this
      rw [← this]
      ext k l
      simp [Algebra.ofId_apply, Unitization.algebraMap_eq_inl]
    rw [scalarPart, h3, h4, Matrix.map_one _ (map_zero _) (map_one _)]
  have hZs : scalarPart Z = 1 := by
    have h5 := congrArg scalarPart hZ₁
    rwa [scalarPart_mul, hWs, mul_one, scalarPart_one] at h5
  have hds : scalarPart d = (scalarPart E).map (unitMap (t hij)) := by
    rw [scalarPart_mul, scalarPart_mul, hWs, hZs, one_mul, mul_one, scalarPart_map_unitMap]
  have hPs : ((scalarPart E).map (unitMap (t hij))).map (unitMap (s j)) =
      (scalarPart E).map (unitMap (s i)) := by
    ext a b <;> simp [hL.cone_map]
  have hEs : Ej.map (unitMap (s j)) = E.map (unitMap (s i)) := by
    ext a b <;> simp [Ej, hL.cone_map]
  have hq : Ring.inverse (toL1 (W.map (unitMap (s j)))) = toL1 (Z.map (unitMap (s j))) := by
    let v : (Matrix κ κ (WithLp 1 (Unitization ℂ A)))ˣ :=
      ⟨toL1 (W.map (unitMap (s j))), toL1 (Z.map (unitMap (s j))),
        by rw [← map_mul, ← Matrix.map_mul, hZ₂, Matrix.map_one _ (map_zero _) (map_one _),
          map_one],
        by rw [← map_mul, ← Matrix.map_mul, hZ₁, Matrix.map_one _ (map_zero _) (map_one _),
          map_one]⟩
    exact Ring.inverse_unit v
  have hdist : ‖toL1 (d.map (unitMap (s j))) - toL1 ((scalarPart d).map (unitMap (s j)))‖ < c := by
    have := hnear _ hWw
    rw [hq] at this
    rwa [hds, hPs, Matrix.map_mul, Matrix.map_mul, hEs, map_mul toL1, map_mul toL1]
  obtain ⟨k, hjk, hequiv⟩ := hL.exists_idemEquiv_scalarPart hd hdq (by
    rw [hds, hPs] at hdist ⊢
    exact hdist)
  refine ⟨k, hij.trans hjk, ?_⟩
  have hEk : E.map (unitMap (t (hij.trans hjk))) = Ej.map (unitMap (t hjk)) := by
    ext a b <;> simp [Ej, hL.map_map]
  have e₁ : IdemEquiv (βs k).unitAction ρ (E.map (unitMap (t (hij.trans hjk)))) ρ
      (d.map (unitMap (t hjk))) := by
    refine IdemEquiv.of_conj (w := W.map (unitMap (t hjk))) (w' := Z.map (unitMap (t hjk)))
      (hW.map_algHom _ (hL.equivariant_map _).unitMap)
      (hZ.map_algHom _ (hL.equivariant_map _).unitMap) ?_ ?_ (isIdempotentElem_map_algHom hE _)
      (hEq.map_algHom _ (hL.equivariant_map _).unitMap) ?_
    · rw [← Matrix.map_mul, hZ₁, Matrix.map_one _ (map_zero _) (map_one _)]
    · rw [← Matrix.map_mul, hZ₂, Matrix.map_one _ (map_zero _) (map_one _)]
    · rw [hEk, ← Matrix.map_mul, ← Matrix.map_mul, Matrix.mul_assoc (W * Ej) Z W, hZ₁,
        Matrix.mul_one]
  have hdk := isIdempotentElem_map_algHom hd (unitMap (t hjk))
  have hdkq := hdq.map_algHom _ (hL.equivariant_map hjk).unitMap
  have hPk := isIdempotentElem_map_algHom (isIdempotentElem_scalarPart hd) (unitMap (t hjk))
  have hPkq := (intertwines_scalarPart hdq).map_algHom _ (hL.equivariant_map hjk).unitMap
  rw [relClass_congr hρ hρ _ hdk _ hdkq e₁, ← relClass_congr hρ hρ hPk hdk hPkq hdkq hequiv]
  exact relClass_eq_zero_of_scalarPart_eq _ _ _
    (by rw [scalarPart_map_unitMap, scalarPart_scalarPart])

/-- A class over the system that dies over the limit dies over an algebra of the system. -/
theorem exists_k0Map_eq_zero (hL : IsLimitCone Bs α βs t s) {i : ι} (y : (βs i).k0)
    (hy : k0Map (s i) (hL.equivariant_cone i) y = 0) :
    ∃ j, ∃ h : i ≤ j, k0Map (t h) (hL.equivariant_map h) y = 0 := by
  obtain ⟨n, ρ, hρ, e, he, heq, rfl⟩ := exists_eq_relClass y
  rw [k0Map_relClass, relClass_eq_zero_iff] at hy
  obtain ⟨m, θ, hθ, w, w', hw, hw', h₁, h₂, hw1, hconj⟩ := hy
  have hE := isIdempotentElem_fromBlocks (isIdempotentElem_fromBlocks he (IsIdempotentElem.one
      (M := Matrix (Fin m) (Fin m) (Unitization ℂ (Bs i)))))
      (IsIdempotentElem.zero
        (M₀ := Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) (Unitization ℂ (Bs i))))
  have hEq : Intertwines (βs i).unitAction (blockRep (blockRep ρ θ) (blockRep ρ θ))
      (blockRep (blockRep ρ θ) (blockRep ρ θ))
      (Matrix.fromBlocks (Matrix.fromBlocks e 0 0 (1 : Matrix (Fin m) (Fin m) (Unitization ℂ (Bs i))))
        0 0 (0 : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) (Unitization ℂ (Bs i)))) :=
    (heq.fromBlocks intertwines_zero intertwines_zero intertwines_one).fromBlocks
      intertwines_zero intertwines_zero intertwines_zero
  obtain ⟨k, hik, hk⟩ := hL.exists_relClass_eq_zero
    (continuous_blockRep (continuous_blockRep hρ hθ) (continuous_blockRep hρ hθ)) hE hEq
    hw hw' h₁ h₂ hw1 (by rw [map_pad]; exact hconj)
  refine ⟨k, hik, ?_⟩
  rw [k0Map_relClass, ← relClass_map_pad hρ hθ (t hik) rfl (isIdempotentElem_map_algHom he _)
    (heq.map_algHom _ (hL.equivariant_map hik).unitMap) (isIdempotentElem_map_algHom hE _)
    (hEq.map_algHom _ (hL.equivariant_map hik).unitMap)]
  exact hk

end IsLimitCone

end System

end AlgAction

end KTheory
