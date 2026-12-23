/-
Values of two-point capped systems all of whose heights are regular.
-/
import Canon.Lemmas.Lasagna.GlTwo.Evaluation.SphereValue
import Mathlib.LinearAlgebra.PiTensorProduct.Basic

/-!
# Values without critical heights

Where every height of a family is regular the maps of its slabs are isomorphisms.  So if that
holds for all families of a system with two points, its value is, in all degrees together, the
Künneth isomorphism of the two sections followed by isomorphisms.

## Main results

* `SpaceTheory.pathMap_bijective_of_isRegular`: paths through regular parameters give isomorphisms.
* `CappedSystem.SphereEnds.sphereValue_bijective_of_regular`: the value is bijective.
-/

open Set Function
open scoped ContDiff TensorProduct DirectSum

noncomputable section

namespace Lasagna.GlTwo

/-- The profile that goes from `0` to `1` before the middle and back to `0` after it. -/
private def returnProfile (t : ℝ) : ℝ := restProfile (2 * t) * restProfile (2 - 2 * t)

private theorem contDiff_returnProfile : ContDiff ℝ ∞ returnProfile :=
  (contDiff_restProfile.comp (contDiff_const.mul contDiff_id)).mul
    (contDiff_restProfile.comp (contDiff_const.sub (contDiff_const.mul contDiff_id)))

private theorem returnProfile_mem_Icc (t : ℝ) : returnProfile t ∈ Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg (restProfile_mem_Icc _).1 (restProfile_mem_Icc _).1,
    mul_le_one₀ (restProfile_mem_Icc _).2 (restProfile_mem_Icc _).1 (restProfile_mem_Icc _).2⟩

private theorem restProfile_one_sub (t : ℝ) : restProfile (1 - t) = 1 - restProfile t := by
  simp only [restProfile, sub_sub_cancel]
  ring

namespace SpaceTheory

variable {k : Type} [Field k] (A : SpaceTheory k) {Q : Type*} [NormedAddCommGroup Q]
  [NormedSpace ℝ Q] {W : LevelFamily Q} {L M : SpaceLink}

private theorem isTransversal_restRegular {φ : ℝ → Q} (hφ : ContDiff ℝ ∞ φ)
    (hreg : ∀ r ∈ Icc (0 : ℝ) 1, W.IsRegular (φ r)) :
    W.IsTransversal fun t => φ (restProfile t) :=
  LevelFamily.isTransversal_of_isRegular (hφ.comp contDiff_restProfile)
    ⟨1 / 8, by norm_num,
      fun t ht => by simp only [restProfile_of_le ht.le,
        restProfile_of_le (show (0 : ℝ) ≤ 1 / 8 by norm_num)],
      fun t ht => by simp only [restProfile_of_ge (show 7 / 8 ≤ t by linarith),
        restProfile_of_ge (show (7 / 8 : ℝ) ≤ 1 by norm_num)]⟩
    fun t => hreg _ (restProfile_mem_Icc t)

private theorem pathMap_congr_path {γ γ' : ℝ → Q} (h : γ = γ') (hγ : W.IsTransversal γ)
    (hγ' : W.IsTransversal γ') (hL : W.IsLevelLink (γ 0) L) (hM : W.IsLevelLink (γ 1) M)
    (hL' : W.IsLevelLink (γ' 0) L) (hM' : W.IsLevelLink (γ' 1) M) (n : ℤ) :
    A.pathMap hγ hL hM n = A.pathMap hγ' hL' hM' n := by
  subst h
  rfl

/-- A path through regular parameters followed by the same path run backwards gives the
identity. -/
private theorem pathMap_back {φ ψ : ℝ → Q} (hψ : ∀ r, ψ r = φ (1 - r)) (hφ : ContDiff ℝ ∞ φ)
    (hreg : ∀ r ∈ Icc (0 : ℝ) 1, W.IsRegular (φ r))
    (h : W.IsTransversal fun t => φ (restProfile t))
    (h' : W.IsTransversal fun t => ψ (restProfile t))
    (hL : W.IsLevelLink (φ (restProfile 0)) L) (hM : W.IsLevelLink (φ (restProfile 1)) M)
    (hM' : W.IsLevelLink (ψ (restProfile 0)) M) (hL' : W.IsLevelLink (ψ (restProfile 1)) L)
    (n : ℤ) (x : A.space L n) : A.pathMap h' hM' hL' n (A.pathMap h hL hM n x) = x := by
  have r0 : ∀ {t : ℝ}, t ≤ 1 / 8 → restProfile t = 0 := fun ht => restProfile_of_le ht
  have r1 : ∀ {t : ℝ}, 7 / 8 ≤ t → restProfile t = 1 := fun ht => restProfile_of_ge ht
  have he : φ (restProfile 1) = ψ (restProfile 0) := by
    simp only [hψ, r0 (show (0 : ℝ) ≤ 1 / 8 by norm_num), r1 (show (7 / 8 : ℝ) ≤ 1 by norm_num),
      sub_zero]
  have hjoin : pathJoin (fun t => φ (restProfile t)) (fun t => ψ (restProfile t)) =
      fun t => φ (returnProfile t) := by
    funext t
    unfold pathJoin returnProfile
    split_ifs with ht
    · simp [r1 (show 7 / 8 ≤ 2 - 2 * t by linarith)]
    · show ψ (restProfile (2 * t - 1)) = _
      rw [hψ, r1 (show 7 / 8 ≤ 2 * t by linarith), one_mul]
      congr 1
      rcases le_or_gt (2 * t - 1) (1 / 8) with h8 | h8
      · rw [r0 h8, r1 (by linarith), sub_zero]
      rcases le_or_gt (7 / 8) (2 * t - 1) with h9 | h9
      · rw [r1 h9, r0 (by linarith), sub_self]
      rw [show 2 - 2 * t = 1 - (2 * t - 1) by ring, restProfile_one_sub]
  have hq : W.IsRegular (φ 0) := hreg 0 (left_mem_Icc.2 zero_le_one)
  set H : ℝ → ℝ → Q := fun u t => φ ((1 - Real.smoothTransition u) * returnProfile t)
  have hH : ContDiff ℝ ∞ fun p : ℝ × ℝ => H p.1 p.2 :=
    hφ.comp ((contDiff_const.sub (Real.smoothTransition.contDiff.comp contDiff_fst)).mul
      (contDiff_returnProfile.comp contDiff_snd))
  have hends : ∀ u t, (t < 1 / 16 → H u t = φ 0) ∧ (1 - 1 / 16 < t → H u t = φ 0) := fun u t =>
    ⟨fun ht => by simp [H, returnProfile, r0 (show 2 * t ≤ 1 / 8 by linarith)],
      fun ht => by simp [H, returnProfile, r0 (show 2 - 2 * t ≤ 1 / 8 by linarith)]⟩
  have hW : ∀ u ∈ Icc (0 : ℝ) 1, W.IsTransversal (H u) := fun u _ => by
    refine LevelFamily.isTransversal_of_isRegular
      (hH.comp (contDiff_const.prodMk contDiff_id)) ⟨1 / 16, by norm_num,
        fun t ht => ((hends u t).1 ht).trans ((hends u 0).1 (by norm_num)).symm,
        fun t ht => ((hends u t).2 ht).trans ((hends u 1).2 (by norm_num)).symm⟩ fun t => ?_
    have hs := returnProfile_mem_Icc t
    have hσ0 := Real.smoothTransition.nonneg u
    have hσ1 := Real.smoothTransition.le_one u
    exact hreg _ ⟨mul_nonneg (by linarith) hs.1, mul_le_one₀ (by linarith) hs.1 hs.2⟩
  obtain ⟨S, hS⟩ := LevelFamily.exists_pathCobordism h hL hM
  obtain ⟨S', hS'⟩ := LevelFamily.exists_pathCobordism h' hM' hL'
  have hst := hS.stack hS' h h' he
  rw [hjoin] at hst
  have hL0 : W.IsLevelLink (φ 0) L := by rwa [r0 (show (0 : ℝ) ≤ 1 / 8 by norm_num)] at hL
  have hiso := LevelFamily.isotopicB_of_homotopy hH hW
    ⟨1 / 16, by norm_num, fun u t =>
      ⟨fun ht => ((hends u t).1 ht).trans ((hends 0 0).1 (by norm_num)).symm,
        fun ht => ((hends u t).2 ht).trans ((hends 0 1).2 (by norm_num)).symm⟩⟩
    (L := L) (M := L) (S.stack S') (Knot.LinkCobordism.cylinder L.2)
    (by simpa [H, Real.smoothTransition.zero] using hst)
    (by simpa [H, Real.smoothTransition.one] using LevelFamily.isPathCobordism_cylinder hq hL0)
  rw [A.pathMap_eq _ _ _ hS, A.pathMap_eq _ _ _ hS']
  have e := congrFun (A.map_isotopic' (L := L) (M := L) _ _ hiso) n
  rw [A.map_stack', A.map_cylinder'] at e
  exact DFunLike.congr_fun e x

/-- **A path through regular parameters gives an isomorphism.** -/
theorem pathMap_bijective_of_isRegular {γ φ : ℝ → Q} (hγφ : ∀ t, γ t = φ (restProfile t))
    (hφ : ContDiff ℝ ∞ φ) (hreg : ∀ r ∈ Icc (0 : ℝ) 1, W.IsRegular (φ r))
    (hγ : W.IsTransversal γ) (hL : W.IsLevelLink (γ 0) L) (hM : W.IsLevelLink (γ 1) M) (n : ℤ) :
    Bijective (A.pathMap hγ hL hM n) := by
  obtain rfl : γ = fun t => φ (restProfile t) := funext hγφ
  set ψ : ℝ → Q := fun r => φ (1 - r) with hψd
  have hψ : ContDiff ℝ ∞ ψ := hφ.comp (contDiff_const.sub contDiff_id)
  have hregψ : ∀ r ∈ Icc (0 : ℝ) 1, W.IsRegular (ψ r) := fun r hr =>
    hreg _ ⟨by linarith [hr.2], by linarith [hr.1]⟩
  have h' := isTransversal_restRegular hψ hregψ
  have hM' : W.IsLevelLink (ψ (restProfile 0)) M := by
    simpa [ψ, restProfile_of_le (show (0 : ℝ) ≤ 1 / 8 by norm_num),
      restProfile_of_ge (show (7 / 8 : ℝ) ≤ 1 by norm_num)] using hM
  have hL' : W.IsLevelLink (ψ (restProfile 1)) L := by
    simpa [ψ, restProfile_of_le (show (0 : ℝ) ≤ 1 / 8 by norm_num),
      restProfile_of_ge (show (7 / 8 : ℝ) ≤ 1 by norm_num)] using hL
  exact bijective_iff_has_inverse.2 ⟨A.pathMap h' hM' hL' n,
    A.pathMap_back (fun r => rfl) hφ hreg hγ h' hL hM hM' hL' n,
    A.pathMap_back (φ := ψ) (ψ := φ) (fun r => by simp [ψ]) hψ hregψ h' hγ hM' hL' hL hM n⟩

/-- The comparison of two parametrisations of a level is an isomorphism. -/
theorem relabel_bijective {q : Q} (hq : W.IsRegular q) (hL : W.IsLevelLink q L)
    (hM : W.IsLevelLink q M) (n : ℤ) : Bijective (A.relabel hq hL hM n) :=
  bijective_iff_has_inverse.2 ⟨A.relabel hq hM hL n,
    fun x => DFunLike.congr_fun
      ((A.relabel_relabel hq hL hM hL n).trans (A.pathMap_const hq hL n)) x,
    fun x => DFunLike.congr_fun
      ((A.relabel_relabel hq hM hL hM n).trans (A.pathMap_const hq hM n)) x⟩

theorem castDeg_bijective {n m : ℤ} (e : n = m) : Bijective (A.castDeg (L := L) e) := by
  subst e
  exact bijective_id

end SpaceTheory

namespace BallProduct

variable {k : Type} [Field k] {A : SpaceTheory k} (B : BallProduct A) {L K : SpaceLink} {o : R3}
  {ρ : ℝ}

/-- **Inserting into a link with the homology of the empty one is an isomorphism.** -/
theorem mul_bijective_of_spans (hs : IsBallSplit L K o ρ) {x₀ : A.space L 0} (h0 : x₀ ≠ 0)
    (hspan : Submodule.span k {x₀} = ⊤) (hoth : ∀ h ≠ 0, Subsingleton (A.space L h)) {b c : ℤ}
    (e : 0 + b = c) : Bijective (B.mul hs e x₀) := by
  obtain rfl : b = c - 0 := by omega
  set f : A.space K (c - 0) →ₗ[k] ⨁ a : ℤ, A.space L a ⊗[k] A.space K (c - a) :=
    (DirectSum.lof k ℤ (fun a => A.space L a ⊗[k] A.space K (c - a)) 0).comp
      (TensorProduct.mk k _ _ x₀)
  have hf : Bijective f := by
    obtain ⟨g, hg⟩ := (LinearMap.toSpanSingleton k (A.space L 0) x₀).exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.2 (smul_left_injective k h0))
    have hg1 : g x₀ = 1 := by simpa using DFunLike.congr_fun hg (1 : k)
    constructor
    · intro y z hyz
      have := congrArg (fun w => (TensorProduct.lid k _).toLinearMap
        (LinearMap.rTensor _ g (DirectSum.component k ℤ _ 0 w))) hyz
      simpa [f, hg1, DirectSum.lof_apply] using this
    · rw [← LinearMap.range_eq_top, eq_top_iff]
      intro w _
      induction w using DirectSum.induction_on with
      | zero => exact zero_mem _
      | add u v hu hv => exact add_mem (hu trivial) (hv trivial)
      | of a w =>
        induction w using TensorProduct.induction_on with
        | zero => rw [map_zero]; exact zero_mem _
        | add u v hu hv => rw [map_add]; exact add_mem (hu trivial) (hv trivial)
        | tmul x y =>
          rcases eq_or_ne a 0 with rfl | ha
          · obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 (hspan ▸ Submodule.mem_top (x := x))
            refine ⟨r • y, ?_⟩
            rw [← hr, TensorProduct.smul_tmul]
            rfl
          · have := hoth a ha
            rw [Subsingleton.elim x 0, TensorProduct.zero_tmul, map_zero]
            exact zero_mem _
  have e' : ⇑(B.mul hs e x₀) =
      (DirectSum.toModule k ℤ (A.space (L.insert K hs) c) fun a =>
        TensorProduct.lift (B.mul hs (add_sub_cancel a c))) ∘ f :=
    funext fun y => by simp [f]
  rw [e']
  exact (B.mul_bijective' hs c).comp hf

end BallProduct

/-- The family of two elements. -/
private def boolPair {M : Bool → Type} (x : M false) (y : M true) : ∀ b, M b
  | false => x
  | true => y

private theorem update_boolPair_false {M : Bool → Type} (x x' : M false) (y : M true) :
    update (boolPair x y) false x' = boolPair x' y := by
  funext b
  cases b <;> simp [boolPair]

private theorem update_boolPair_true {M : Bool → Type} (x : M false) (y y' : M true) :
    update (boolPair x y) true y' = boolPair x y' := by
  funext b
  cases b <;> simp [boolPair]

/-- The tensor product over `Bool` as a tensor product of two modules. -/
private def boolTensor (k : Type) [Field k] (M : Bool → Type) [∀ b, AddCommGroup (M b)]
    [∀ b, Module k (M b)] : (⨂[k] b, M b) ≃ₗ[k] M false ⊗[k] M true :=
  LinearEquiv.ofLinearMap
    (PiTensorProduct.lift
      { toFun := fun v => v false ⊗ₜ[k] v true
        map_update_add' := fun v i x y => by
          cases i <;> simp [TensorProduct.add_tmul, TensorProduct.tmul_add]
        map_update_smul' := fun v i c x => by
          cases i <;> simp [TensorProduct.smul_tmul', TensorProduct.tmul_smul] })
    (TensorProduct.lift (LinearMap.mk₂ k
      (fun x y => PiTensorProduct.tprod k (boolPair x y))
      (fun x x' y => by
        have h := (PiTensorProduct.tprod k).map_update_add (boolPair x y) false x x'
        simpa only [update_boolPair_false] using h)
      (fun c x y => by
        have h := (PiTensorProduct.tprod k).map_update_smul (boolPair x y) false c x
        simpa only [update_boolPair_false] using h)
      (fun x y y' => by
        have h := (PiTensorProduct.tprod k).map_update_add (boolPair x y) true y y'
        simpa only [update_boolPair_true] using h)
      (fun c x y => by
        have h := (PiTensorProduct.tprod k).map_update_smul (boolPair x y) true c y
        simpa only [update_boolPair_true] using h)))
    (TensorProduct.ext' fun x y => by simp [boolPair])
    (PiTensorProduct.ext (MultilinearMap.ext fun v => by
      simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply,
        PiTensorProduct.lift.tprod, MultilinearMap.coe_mk, TensorProduct.lift.tmul,
        LinearMap.mk₂_apply, LinearMap.id_apply]
      congr 1
      funext b
      cases b <;> rfl))

@[simp]
private theorem boolTensor_tprod (k : Type) [Field k] (M : Bool → Type) [∀ b, AddCommGroup (M b)]
    [∀ b, Module k (M b)] (v : ∀ b, M b) :
    boolTensor k M (PiTensorProduct.tprod k v) = v false ⊗ₜ[k] v true := by
  simp [boolTensor]

theorem sum_cond (a m : ℤ) : ∑ b : Bool, cond b (m - a) a = m := by simp

namespace CappedSystem

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

omit [FiniteDimensional ℝ P] in
/-- Where the heights between are regular the map of a slab is an isomorphism. -/
theorem slab_bijective_of_regular {ι : Type} [DecidableEq ι] (X : CappedSystem P ι) {k : Type}
    [Field k] (A : SpaceTheory k) {J : Finset ι} {p : P} {a b : ℝ} (hab : a ≤ b)
    (ha : X.IsLevel J (p, a)) (hb : X.IsLevel J (p, b))
    (hreg : ∀ t ∈ Icc a b, (X.family J).IsRegular (p, t)) {L M : SpaceLink}
    (hL : (X.family J).IsLevelLink (slabPath p a b 0) L)
    (hM : (X.family J).IsLevelLink (slabPath p a b 1) M) (n : ℤ) :
    Bijective (A.pathMap (X.isTransversal_slabPath hab ha hb) hL hM n) := by
  refine A.pathMap_bijective_of_isRegular (φ := fun r => (p, a) + r • ((p, b) - (p, a)))
    (fun t => rfl) (contDiff_const.add (contDiff_id.smul contDiff_const)) (fun r hr => ?_) _ _ _ _
  rw [show (p, a) + r • ((p, b) - (p, a)) = (p, a + r * (b - a)) by simp]
  exact hreg _ ⟨by nlinarith [hr.1], by nlinarith [hr.2]⟩

/-- The composite of a schedule of two points, in any degrees that add up. -/
private theorem fold_pair {ι : Type} [DecidableEq ι] (X : CappedSystem P ι) {k : Type} [Field k]
    {A : SpaceTheory k} (B : BallProduct A) {p : P} {a : ι → ℝ}
    (ha : ∀ i, (p, a i) ∈ (X.sect i).dom) {d : ι → ℤ}
    (v : ∀ i, A.space (X.sectLink (ha i)) (d i)) {J : Finset ι} {i j : ι} {t τ : ℝ}
    (hs : X.IsSchedule p a J t [i, j] τ) {n z m : ℤ} (e : n + ([i, j].map d).sum = m)
    (e₀ : n + d i = z) (e₁ : z + d j = m) (x : A.space (X.link hs.start) n)
    (hτ : X.IsLevel ((J.erase i).erase j) (p, τ))
    (hL : (X.family ((J.erase i).erase j)).IsLevelLink (slabPath p (a j) τ 0)
      (X.link hs.2.2.2.2.2.2.2.2.2.2.2.2.1))
    (hM : (X.family ((J.erase i).erase j)).IsLevelLink (slabPath p (a j) τ 1) (X.link hs.finish)) :
    X.fold B ha v J t [i, j] τ hs e x =
      A.pathMap (X.isTransversal_slabPath hs.2.2.2.2.2.2.2.2.2.2.2.1
          hs.2.2.2.2.2.2.2.2.2.2.2.2.1 hτ) hL hM m
        (X.ins B hs.2.2.2.2.2.1 hs.2.2.2.2.2.2.2.2.1 hs.2.2.2.2.2.2.2.2.2.1 e₁ (v j)
          (X.slab A hs.2.2.2.2.2.2.1 hs.2.2.2.2.2.2.2.1 hs.2.2.2.2.2.2.2.2.1 z
            (X.ins B hs.1 hs.2.2.2.1 hs.2.2.2.2.1 e₀ (v i)
              (X.slab A hs.2.1 hs.2.2.1 hs.2.2.2.1 n x)))) := by
  subst e₀ e₁
  simp only [fold, LinearMap.comp_apply, SpaceTheory.castDeg_rfl]

namespace SphereEnds

variable {X : CappedSystem P Bool} {τ : ℝ} {K : Bool → RoundLink} {R : RoundLink}
  (E : X.SphereEnds τ K R) {k : Type} [Field k] {A : SpaceTheory k} (B : SphereTheory A)
  (Bp : BallProduct A) {p : P}

omit [FiniteDimensional ℝ P] in
theorem sectClass_bijective {i : Bool} {q : P × ℝ} (hq : q ∈ (X.sect i).dom) (n : ℤ) :
    Bijective (E.sectClass B hq n) :=
  LinearEquiv.bijective _

omit [FiniteDimensional ℝ P] in
theorem topClass_bijective (n : ℤ) : Bijective (E.topClass B p n) :=
  LinearEquiv.bijective _

/-- **Without critical heights the value of two points is the Künneth isomorphism.** -/
theorem sphereValue_bijective_of_regular
    (hreg : ∀ J t, (p, t) ∈ (X.family J).dom → (X.family J).IsRegular (p, t))
    (hh : X.height false p = X.height true p) {r : Bool → ℕ} (hr : Injective r) (m : ℤ) :
    Bijective (DirectSum.toModule k ℤ (B.space R m) fun a : ℤ =>
      PiTensorProduct.lift (E.sphereValue B Bp p r (d := fun b => cond b (m - a) a)
        (sum_cond a m))) := by
  classical
  set c := min (X.cap false p) (X.cap true p) with hc
  have hc0 : 0 < c := lt_min (X.cap_pos' _ p) (X.cap_pos' _ p)
  have hlev : ∀ J t, (p, t) ∈ (X.family J).dom → X.IsLevel J (p, t) := fun J t h => ⟨h, hreg J t h⟩
  have hτd := (E.isLevel' p).mem
  have hτ : ∀ i, X.height i p < τ := fun i =>
    ((X.dom_family' ∅ _).1 hτd).2 i (Finset.notMem_empty i)
  set s := min (c / 2) ((τ - X.height false p) / 2) with hsd
  have hs0 : 0 < s := lt_min (half_pos hc0) (by linarith [hτ false])
  have hsτ : X.height false p + s ≤ τ := by
    linarith [min_le_right (c / 2) ((τ - X.height false p) / 2), hτ false]
  have hsc : ∀ i, X.height false p + s < X.height i p + X.cap i p ∧
      X.height i p < X.height false p + s := fun i => by
    have h1 := min_le_left (c / 2) ((τ - X.height false p) / 2)
    have h2 : c ≤ X.cap i p := by
      cases i
      exacts [min_le_left _ _, min_le_right _ _]
    cases i
    · exact ⟨by linarith, by linarith⟩
    · exact ⟨by linarith, by linarith⟩
  set h₀ := X.height false p + s with hh₀
  let a : Bool → ℝ := fun _ => h₀
  have ha : ∀ i, (p, a i) ∈ (X.sect i).dom := fun i => by
    rw [X.dom_sect']
    exact ⟨(hsc i).2, (hsc i).1⟩
  have hmid : ∀ J, (p, h₀) ∈ (X.family J).dom := fun J =>
    (X.dom_family' J _).2 ⟨fun i _ => (hsc i).1, fun i _ => (hsc i).2⟩
  obtain ⟨U, hU, t₀, ht₀⟩ := X.exists_empty' p
  set t := min t₀ h₀
  have hlow : ∀ u ≤ h₀, (p, u) ∈ (X.family Finset.univ).dom := fun u hu =>
    (X.dom_family' _ _).2 ⟨fun i _ => lt_of_le_of_lt hu (hsc i).1,
      fun i hi => absurd (Finset.mem_univ i) hi⟩
  have hs : X.IsSchedule p a Finset.univ t [false, true] τ :=
    ⟨Finset.mem_univ _, min_le_right _ _, hlev _ _ (hlow t (min_le_right _ _)),
      hlev _ _ (hmid _), ha false, by simp, le_rfl, hlev _ _ (hmid _), hlev _ _ (hmid _), ha true,
      by decide, hsτ, hlev _ _ (hmid _), E.isLevel' p⟩
  have hrun : X.IsRun p τ a t [false, true] := ⟨hs, fun u hu x =>
    ht₀ p (mem_of_mem_nhds hU) u (hu.trans (min_le_left _ _)) _ x
      (hlow u (hu.trans (min_le_right _ _)))⟩
  -- the pieces of the composite
  set J₁ : Finset Bool := Finset.univ.erase false
  set J₂ : Finset Bool := J₁.erase true
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, hs2⟩ := hs
  obtain ⟨hJ₂, h11, h12, h13⟩ := id hs2
  set y₀ := X.slab A h2 h3 h4 0 (Bp.one _ hrun.link_fst_eq_zero)
  obtain ⟨-, hne, hspan, hoth⟩ := Bp.one_spans' _ hrun.link_fst_eq_zero
  have hb₀ : ∀ n, Bijective (X.slab A h2 h3 h4 n) := fun n =>
    X.slab_bijective_of_regular A h2 h3 h4 (fun u hu => hreg _ _ (hlow u hu.2)) _ _ n
  have hy₀ : y₀ ≠ 0 := fun e => hne ((hb₀ 0).1 (e.trans (map_zero _).symm))
  have hyspan : Submodule.span k {y₀} = ⊤ := by
    rw [← Set.image_singleton, ← Submodule.map_span, hspan, Submodule.map_top,
      LinearMap.range_eq_top]
    exact (hb₀ 0).2
  have hyoth : ∀ h ≠ 0, Subsingleton (A.space (X.link h4) h) := fun h hh' =>
    have := hoth h hh'
    (hb₀ h).2.subsingleton
  have hb₁ : ∀ n, Bijective (X.slab A h7 h8 h9 n) := fun n =>
    X.slab_bijective_of_regular A h7 h8 h9 (fun u hu => hreg _ _
      (X.mem_dom_of_between h8.mem h9.mem hu.1 hu.2)) _ _ n
  have hempty : ∀ u, h₀ ≤ u → (p, u) ∈ (X.family J₂).dom := fun u hu => by
    rw [show J₂ = ∅ from hJ₂]
    exact (X.dom_family' ∅ _).2 ⟨fun i hi => absurd hi (Finset.notMem_empty i),
      fun i _ => (hsc i).2.trans_le hu⟩
  -- the two factors
  let d : ℤ → Bool → ℤ := fun z b => cond b (m - z) z
  let sgn : ℤ → k := fun z => (-1 : k) ^ koszulExp (d z) r [false, true]
  let ins₀ : ∀ z, B.space (K false) (d z false) →ₗ[k] A.space (X.link (h4.erase h1 h5)) z :=
    fun z =>
    (sgn z • (LinearMap.applyₗ y₀).comp (X.ins Bp h1 h4 h5 (zero_add z))).comp
      (E.sectClass B (ha false) (d z false))
  have hins₀ : ∀ z, Bijective (ins₀ z) := fun z => by
    show Bijective (⇑(sgn z • (LinearMap.applyₗ y₀).comp (X.ins Bp h1 h4 h5 (zero_add z))) ∘
      ⇑(E.sectClass B (ha false) (d z false)))
    refine Bijective.comp ?_ (E.sectClass_bijective B (ha false) _)
    have hne : sgn z ≠ 0 := zpow_ne_zero _ (neg_ne_zero.2 one_ne_zero)
    have hbase : Bijective ((LinearMap.applyₗ y₀).comp (X.ins Bp h1 h4 h5 (zero_add z))) :=
      (A.relabel_bijective _ _ _ z).comp
        (Bp.mul_bijective_of_spans (X.isBallSplit h1 h4 h5) hy₀ hyspan hyoth (zero_add z))
    exact (LinearEquiv.smulOfNeZero k _ _ hne).bijective.comp hbase
  let fst : ∀ z, B.space (K false) (d z false) →ₗ[k] A.space (X.link h9) z := fun z =>
    (X.slab A h7 h8 h9 z).comp (ins₀ z)
  let pair : ∀ z, (⨂[k] b, B.space (K b) (d z b)) →ₗ[k]
      A.space (X.link h9) z ⊗[k] A.space (X.sectLink h10) (m - z) := fun z =>
    (TensorProduct.map (fst z) (E.sectClass B (ha true) (d z true))).comp
      (boolTensor k fun b => B.space (K b) (d z b)).toLinearMap
  have hpair : ∀ z, Bijective (pair z) := fun z =>
    (TensorProduct.congr (LinearEquiv.ofBijective (fst z)
      (show Bijective (⇑(X.slab A h7 h8 h9 z) ∘ ⇑(ins₀ z)) from (hb₁ z).comp (hins₀ z)))
      (LinearEquiv.ofBijective _ (E.sectClass_bijective B (ha true) _))).bijective.comp
      (boolTensor k fun b => B.space (K b) (d z b)).bijective
  -- from the product to the top
  have hJ₂' : X.IsLevel J₂ (p, τ) := hlev _ _ (hempty τ hsτ)
  let top : A.space ((X.link h9).insert (X.sectLink h10) (X.isBallSplit h6 h9 h10)) m →ₗ[k]
      B.space R m :=
    (E.topClass B p m) ∘ₗ (A.pathMap (X.isTransversal_slabPath h11 h12 hJ₂')
      (by rw [slabPath_zero]; exact X.isLevelLink_link h12)
      (by rw [slabPath_one, hJ₂]; exact X.isLevelLink_link h13) m) ∘ₗ
      A.relabel (h9.erase h6 h10).isRegular (X.isLevelLink_insert h6 h9 h10)
        (X.isLevelLink_link (h9.erase h6 h10)) m
  have htop : Bijective top :=
    (E.topClass_bijective B m).comp ((X.slab_bijective_of_regular A h11 h12 hJ₂'
      (fun u hu => hreg _ _ (hempty u hu.1)) _ _ m).comp (A.relabel_bijective _ _ _ m))
  have key : (DirectSum.toModule k ℤ (B.space R m) fun z =>
      PiTensorProduct.lift (E.sphereValue B Bp p r (d := d z) (sum_cond z m))) =
      top ∘ₗ (DirectSum.toModule k ℤ _ fun z =>
        TensorProduct.lift (Bp.mul (X.isBallSplit h6 h9 h10) (add_sub_cancel z m))) ∘ₗ
        DirectSum.lmap pair := by
    refine DirectSum.linearMap_ext k fun z => PiTensorProduct.ext (MultilinearMap.ext fun v => ?_)
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, DirectSum.toModule_lof,
      DirectSum.lmap_lof, PiTensorProduct.lift.tprod]
    rw [E.sphereValue_eq B Bp hr (sum_cond z m) ha v, X.value_eq Bp ha (E.isLevel' p) hr _ ha hrun]
    simp only [runValue, MultilinearMap.coe_mk, E.sectMove_sectClass B, top, pair, fst, ins₀, d, sgn]
    rw [X.fold_pair Bp ha _ hrun.1 _ (zero_add z) (add_sub_cancel z m) _ hJ₂'
      (by rw [slabPath_zero]; exact X.isLevelLink_link h12)
      (by rw [slabPath_one, hJ₂]; exact X.isLevelLink_link h13)]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, boolTensor_tprod,
      TensorProduct.map_tmul, TensorProduct.lift.tmul, LinearMap.smul_apply, map_smul,
      LinearMap.applyₗ_apply_apply, ins, LinearMap.flip_apply, LinearMap.compr₂_apply, y₀,
      cond_true, cond_false]
  rw [key]
  exact htop.comp ((Bp.mul_bijective' _ m).comp
    ⟨(DirectSum.lmap_injective pair).2 fun z => (hpair z).1,
      (DirectSum.lmap_surjective pair).2 fun z => (hpair z).2⟩)

end SphereEnds

end CappedSystem

end Lasagna.GlTwo

end
