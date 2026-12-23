import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughProjectives
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.Tactic.NoncommRing

/-!
# Local nilpotence passes to the dual module

Let `w` be an element of a Noetherian ring `D` with locally nilpotent commutator `ad w`. If `w`
acts locally nilpotently on a finitely generated left module `M`, every class in `Ext^n(M, D)` is
killed by a power of right multiplication by `w`. The induction runs over pairs of a module and an
operator `θ` with `θ (P m) = [w, P] m + P θ m`, which have free covers; on `Ext^n(M, D)` such a pair
acts by precomposition with `θ - w` plus right multiplication by `w`. For a module equivariant for
a unipotent group this makes the dual module satisfy the hypotheses of the bounds it satisfies.

## Main results

* `Semipurity.exists_pow_twistExt_eq_zero`: local nilpotence on all `Ext` groups.
* `Semipurity.exists_pow_comp_rightMul_eq_zero`: the case of the action of `w`.
-/

universe w u

open CategoryTheory Abelian

noncomputable section

namespace Semipurity

variable {D : Type u} [Ring D] (v : D)

/-- The commutator with an element, as an additive map. -/
def commutatorHom : AddMonoid.End D :=
  AddMonoidHom.mulLeft v - AddMonoidHom.mulRight v

theorem commutatorHom_apply (P : D) : commutatorHom v P = v * P - P * v :=
  rfl

/-- An operator on a module lifting the commutator with an element. -/
def IsTwisted {M : Type*} [AddCommGroup M] [Module D M] (θ : AddMonoid.End M) : Prop :=
  ∀ (P : D) (m : M), θ (P • m) = commutatorHom v P • m + P • θ m

/-- Right multiplication by an element. -/
def rightMulHom : ModuleCat.of D D ⟶ ModuleCat.of D D :=
  ModuleCat.ofHom (LinearMap.toSpanSingleton D D v)

variable {v} {M : Type u} [AddCommGroup M] [Module D M] {θ : AddMonoid.End M}

/-- A power of a twisted operator on a multiple, by the commutators and the powers. -/
theorem IsTwisted.pow_smul_mem (h : IsTwisted v θ) : ∀ (n : ℕ) (P : D) (m : M),
    (θ ^ n) (P • m) ∈ AddSubgroup.closure
      {y | ∃ i j, i + j = n ∧ y = (commutatorHom v ^ i) P • (θ ^ j) m}
  | 0, P, m => AddSubgroup.subset_closure ⟨0, 0, rfl, rfl⟩
  | n + 1, P, m => by
    rw [pow_succ]
    change (θ ^ n) (θ (P • m)) ∈ _
    rw [h, map_add]
    refine add_mem (AddSubgroup.closure_mono ?_ (h.pow_smul_mem n (commutatorHom v P) m))
      (AddSubgroup.closure_mono ?_ (h.pow_smul_mem n P (θ m)))
    · rintro _ ⟨i, j, hij, rfl⟩
      exact ⟨i + 1, j, by omega, by rw [pow_succ]; rfl⟩
    · rintro _ ⟨i, j, hij, rfl⟩
      exact ⟨i, j + 1, by omega, by rw [pow_succ _ j]; rfl⟩

/-- A power of an additive operator killing a vector kills it in all higher powers. -/
theorem pow_apply_eq_zero_of_le {N : Type*} [AddCommGroup N] (A : AddMonoid.End N) {a b : ℕ}
    (hab : a ≤ b) {m : N} (hm : (A ^ a) m = 0) : (A ^ b) m = 0 := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le' hab
  rw [pow_add]
  change (A ^ c) ((A ^ a) m) = 0
  rw [hm, map_zero]

/-- The vectors killed by a power of an additive operator form a subgroup. -/
def nilpotentVectors {N : Type*} [AddCommGroup N] (A : AddMonoid.End N) : AddSubgroup N where
  carrier := {m | ∃ a : ℕ, (A ^ a) m = 0}
  zero_mem' := ⟨0, map_zero _⟩
  add_mem' := fun {m m'} ⟨a, ha⟩ ⟨b, hb⟩ => ⟨max a b, by
    rw [map_add, pow_apply_eq_zero_of_le A (le_max_left a b) ha,
      pow_apply_eq_zero_of_le A (le_max_right a b) hb, add_zero]⟩
  neg_mem' := fun {m} ⟨a, ha⟩ => ⟨a, by rw [map_neg, ha, neg_zero]⟩

variable (had : ∀ P : D, P ∈ nilpotentVectors (commutatorHom v))

include had in
/-- A twisted operator is locally nilpotent once it is so on generators. -/
theorem IsTwisted.nilpotent_of_span (h : IsTwisted v θ) {s : Set M}
    (hs : Submodule.span D s = ⊤) (hgen : ∀ m ∈ s, m ∈ nilpotentVectors θ) (m : M) :
    m ∈ nilpotentVectors θ := by
  have hm : m ∈ Submodule.span D s := by rw [hs]; exact Submodule.mem_top
  induction hm using Submodule.closure_induction with
  | zero => exact zero_mem _
  | add x y _ _ hx hy => exact add_mem hx hy
  | smul_mem P x hx =>
    obtain ⟨a, ha⟩ := hgen x hx
    obtain ⟨b, hb⟩ := had P
    refine ⟨a + b, (AddSubgroup.closure_le (⊥ : AddSubgroup M)).2 ?_ (h.pow_smul_mem _ P x)⟩
    rintro _ ⟨i, j, hij, rfl⟩
    rcases le_or_gt b i with hbi | hbi
    · rw [pow_apply_eq_zero_of_le _ hbi hb, zero_smul]; exact zero_mem _
    · rw [pow_apply_eq_zero_of_le θ (show a ≤ j by omega) ha, smul_zero]; exact zero_mem _

/-- The linear difference between a twisted operator and the action of the element. -/
def IsTwisted.linearPart (h : IsTwisted v θ) : ModuleCat.of D M ⟶ ModuleCat.of D M :=
  ModuleCat.ofHom
    { toFun := fun m => θ m - v • m
      map_add' := fun m m' => by rw [map_add, smul_add]; abel
      map_smul' := fun P m => by
        rw [h, commutatorHom_apply, RingHom.id_apply, smul_sub, sub_smul, mul_smul, mul_smul]
        abel }

variable [HasExt.{w} (ModuleCat.{u} D)]

/-- The operator of a twisted pair on the extensions by the ring. -/
def twistExt (h : IsTwisted v θ) (n : ℕ) :
    AddMonoid.End (Ext.{w} (ModuleCat.of D M) (ModuleCat.of D D) n) :=
  AddMonoidHom.mk' (fun x => (Ext.mk₀ h.linearPart).comp x (zero_add n) +
    x.comp (Ext.mk₀ (rightMulHom v)) (add_zero n)) fun x y => by
      simp only [Ext.comp_add, Ext.add_comp]
      abel

theorem twistExt_apply (h : IsTwisted v θ) (n : ℕ)
    (x : Ext.{w} (ModuleCat.of D M) (ModuleCat.of D D) n) :
    twistExt h n x = (Ext.mk₀ h.linearPart).comp x (zero_add n) +
      x.comp (Ext.mk₀ (rightMulHom v)) (add_zero n) :=
  rfl

/-- In degree zero the operator is the difference of `θ` before and the commutator after. -/
theorem addEquiv₀_twistExt (h : IsTwisted v θ)
    (x : Ext.{w} (ModuleCat.of D M) (ModuleCat.of D D) 0) (m : M) :
    (Ext.addEquiv₀ (twistExt h 0 x)).hom m =
      (Ext.addEquiv₀ x).hom (θ m) - commutatorHom v ((Ext.addEquiv₀ x).hom m) := by
  obtain ⟨f, rfl⟩ := Ext.addEquiv₀.symm.surjective x
  rw [twistExt_apply, map_add, Ext.addEquiv₀_symm_apply, Ext.mk₀_comp_mk₀, Ext.mk₀_comp_mk₀,
    ← Ext.addEquiv₀_symm_apply, ← Ext.addEquiv₀_symm_apply, ← Ext.addEquiv₀_symm_apply,
    AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
  change f.hom (θ m - v • m) + (f.hom m : D) * v = _
  rw [map_sub, map_smul, commutatorHom_apply]
  simp only [smul_eq_mul]
  abel

/-- The values of a power of the operator in degree zero. -/
theorem addEquiv₀_pow_twistExt_mem (h : IsTwisted v θ)
    (x : Ext.{w} (ModuleCat.of D M) (ModuleCat.of D D) 0) : ∀ (n : ℕ) (m : M),
    (Ext.addEquiv₀ ((twistExt h 0 ^ n) x)).hom m ∈ AddSubgroup.closure
      {y | ∃ i j, i + j = n ∧ y = (commutatorHom v ^ i) ((Ext.addEquiv₀ x).hom ((θ ^ j) m))}
  | 0, m => AddSubgroup.subset_closure ⟨0, 0, rfl, rfl⟩
  | n + 1, m => by
    rw [pow_succ']
    change (Ext.addEquiv₀ (twistExt h 0 ((twistExt h 0 ^ n) x))).hom m ∈ _
    rw [addEquiv₀_twistExt]
    refine sub_mem (AddSubgroup.closure_mono ?_ (addEquiv₀_pow_twistExt_mem h x n (θ m)))
      ((AddSubgroup.closure_le ((AddSubgroup.closure _).comap (commutatorHom v))).2 ?_
        (addEquiv₀_pow_twistExt_mem h x n m))
    · rintro _ ⟨i, j, hij, rfl⟩
      exact ⟨i, j + 1, by omega, by rw [pow_succ θ j]; rfl⟩
    · rintro _ ⟨i, j, hij, rfl⟩
      exact AddSubgroup.subset_closure ⟨i + 1, j, by omega, by rw [pow_succ' _ i]; rfl⟩

include had in
/-- Local nilpotence in degree zero. -/
theorem exists_pow_twistExt_zero [Module.Finite D M] (h : IsTwisted v θ)
    (hnil : ∀ m, m ∈ nilpotentVectors θ)
    (x : Ext.{w} (ModuleCat.of D M) (ModuleCat.of D D) 0) :
    x ∈ nilpotentVectors (twistExt h 0) := by
  obtain ⟨r, g, hg⟩ := Module.Finite.exists_fin (R := D) (M := M)
  choose a ha using fun i => hnil (g i)
  let a₀ := Finset.univ.sup a
  choose b hb using fun (p : Fin r × Fin a₀) =>
    had ((Ext.addEquiv₀ x).hom ((θ ^ (p.2 : ℕ)) (g p.1)))
  let b₀ := Finset.univ.sup b
  refine ⟨a₀ + b₀, Ext.addEquiv₀.injective ?_⟩
  rw [map_zero]
  refine ModuleCat.hom_ext (LinearMap.ext_on hg ?_)
  rintro _ ⟨i, rfl⟩
  refine (AddSubgroup.closure_le (⊥ : AddSubgroup D)).2 ?_
    (addEquiv₀_pow_twistExt_mem h x (a₀ + b₀) (g i))
  rintro _ ⟨p, q, hpq, rfl⟩
  rw [SetLike.mem_coe, AddSubgroup.mem_bot]
  rcases lt_or_ge q a₀ with hq | hq
  · exact pow_apply_eq_zero_of_le _
      ((Finset.le_sup (f := b) (Finset.mem_univ (i, ⟨q, hq⟩))).trans (by omega)) (hb (i, ⟨q, hq⟩))
  · rw [pow_apply_eq_zero_of_le θ ((Finset.le_sup (f := a) (Finset.mem_univ i)).trans hq) (ha i)]
    exact (congrArg _ (map_zero _)).trans (map_zero _)

/-- The twisted operator of a free module with prescribed images of the basis. -/
def freeTwist {ι : Type} [Fintype ι] [DecidableEq ι] (v : D) (f : ι → ι → D) :
    AddMonoid.End (ι → D) :=
  AddMonoidHom.mk' (fun c => (fun i => commutatorHom v (c i)) + ∑ i, c i • f i) fun c c' => by
    funext i
    simp only [Pi.add_apply, map_add, add_smul, Finset.sum_add_distrib]
    abel

omit [HasExt.{w} (ModuleCat.{u} D)] in
theorem isTwisted_freeTwist {ι : Type} [Fintype ι] [DecidableEq ι] (f : ι → ι → D) :
    IsTwisted v (freeTwist v f) := fun P c => by
  change (fun i => commutatorHom v (P * c i)) + ∑ i, (P * c i) • f i =
    commutatorHom v P • c + P • ((fun i => commutatorHom v (c i)) + ∑ i, c i • f i)
  rw [smul_add, Finset.smul_sum, ← add_assoc]
  congr 1
  · funext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, commutatorHom_apply]
    noncomm_ring
  · simp only [mul_smul]

omit [HasExt.{w} (ModuleCat.{u} D)] in
theorem freeTwist_single {ι : Type} [Fintype ι] [DecidableEq ι] (f : ι → ι → D) (i : ι) :
    freeTwist v f (Pi.single (M := fun _ => D) i 1) = f i := by
  change (fun j => commutatorHom v (Pi.single (M := fun _ => D) i 1 j)) +
    ∑ j, Pi.single (M := fun _ => D) i 1 j • f j = _
  rw [Finset.sum_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj, zero_smul])
    fun hi => absurd (Finset.mem_univ i) hi, Pi.single_eq_same, one_smul]
  refine add_eq_right.2 (funext fun j => ?_)
  rcases eq_or_ne j i with rfl | hj
  · simp [commutatorHom_apply]
  · simp [Pi.single_eq_of_ne hj]

omit [HasExt.{w} (ModuleCat.{u} D)] in
include had in
/-- A locally nilpotent twisted pair is a quotient of a free one. -/
theorem exists_freeTwist_cover [Module.Finite D M] (h : IsTwisted v θ)
    (hnil : ∀ m, m ∈ nilpotentVectors θ) :
    ∃ (r : ℕ) (θ' : AddMonoid.End (Fin r → D)) (p : (Fin r → D) →ₗ[D] M),
      Function.Surjective p ∧ IsTwisted v θ' ∧ (∀ c, c ∈ nilpotentVectors θ') ∧
        ∀ c, p (θ' c) = θ (p c) := by
  classical
  obtain ⟨s, g, hg⟩ := Module.Finite.exists_fin (R := D) (M := M)
  choose a ha using fun i => hnil (g i)
  let N := Finset.univ.sup a + 1
  let e := (finProdFinEquiv : Fin s × Fin N ≃ Fin (s * N))
  let next : Fin (s * N) → Fin (s * N) → D := fun l =>
    if hl : ((e.symm l).2 : ℕ) + 1 < N then Pi.single (e ((e.symm l).1, ⟨_, hl⟩)) 1 else 0
  let img : Fin (s * N) → M := fun l => (θ ^ ((e.symm l).2 : ℕ)) (g (e.symm l).1)
  let p : (Fin (s * N) → D) →ₗ[D] M := Fintype.linearCombination D img
  have hp : ∀ l, p (Pi.single l 1) = img l := fun l =>
    (Fintype.linearCombination_apply_single D img l 1).trans (one_smul _ _)
  have htop : (θ ^ N) = θ * θ ^ (N - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel (Nat.le_add_left 1 _)]
  have hlast : ∀ i, (θ ^ N) (g i) = 0 := fun i =>
    pow_apply_eq_zero_of_le θ (le_trans (Finset.le_sup (f := a) (Finset.mem_univ i))
      (Nat.le_succ _)) (ha i)
  have hnext : ∀ l, p (next l) = θ (img l) := by
    intro l
    simp only [next, img]
    split_ifs with hl
    · rw [hp]
      simp only [img, Equiv.symm_apply_apply]
      rw [pow_succ']; rfl
    · have : ((e.symm l).2 : ℕ) = N - 1 := by have := (e.symm l).2.isLt; omega
      rw [map_zero, this]
      exact ((DFunLike.congr_fun htop _).symm.trans (hlast _)).symm
  have hbasis : Submodule.span D
      (Set.range fun l : Fin (s * N) => (Pi.single l 1 : _ → D)) = ⊤ := by
    rw [← (Pi.basisFun D (Fin (s * N))).span_eq]
    exact congrArg (fun f => Submodule.span D (Set.range f))
      (funext fun l => (Pi.basisFun_apply D (Fin (s * N)) l).symm)
  refine ⟨s * N, freeTwist v next, p, ?_, isTwisted_freeTwist next, ?_, ?_⟩
  · rw [← LinearMap.range_eq_top, eq_top_iff, ← hg, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    refine ⟨Pi.single (e (i, 0)) 1, ?_⟩
    rw [hp]
    simp only [img, Equiv.symm_apply_apply]
    rw [Fin.val_zero, pow_zero]
    rfl
  · refine fun c => (isTwisted_freeTwist next).nilpotent_of_span had hbasis ?_ c
    have key : ∀ (j : ℕ) (l : Fin (s * N)), N ≤ ((e.symm l).2 : ℕ) + j →
        (freeTwist v next ^ j) (Pi.single l 1) = 0 := by
      intro j
      induction j with
      | zero => intro l hl; have := (e.symm l).2.isLt; omega
      | succ j ih =>
        intro l hl
        rw [pow_succ]
        change (freeTwist v next ^ j) (freeTwist v next (Pi.single l 1)) = 0
        rw [freeTwist_single]
        simp only [next]
        split_ifs with hlt
        · refine ih _ ?_
          simp only [Equiv.symm_apply_apply]
          omega
        · exact map_zero _
    rintro _ ⟨l, rfl⟩
    exact ⟨N, key N l (Nat.le_add_left _ _)⟩
  · intro c
    have hc : c ∈ Submodule.span D
        (Set.range fun l : Fin (s * N) => (Pi.single l 1 : _ → D)) := by
      rw [hbasis]; exact Submodule.mem_top
    induction hc using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨l, rfl⟩ := hx
      simp only [freeTwist_single, hp, hnext]
    | zero => simp
    | add x y _ _ hx hy => simp only [map_add, hx, hy]
    | smul P x _ hx => simp only [isTwisted_freeTwist next P x, map_smul, map_add, h P (p x), hx]

/-- The connecting map of a cover compatible with twisted operators intertwines the operators on
the extensions by the ring. -/
theorem twistExt_extClass_comp {F : Type u} [AddCommGroup F] [Module D F] {p : F →ₗ[D] M}
    (hsurj : Function.Surjective p) (h : IsTwisted v θ) {θ' : AddMonoid.End F}
    (h' : IsTwisted v θ') {θK : AddMonoid.End (LinearMap.ker p)} (hK : IsTwisted v θK)
    (hp : ∀ c, p (θ' c) = θ (p c)) (hker : ∀ c : LinearMap.ker p, (θK c : F) = θ' c) (n : ℕ)
    (z : Ext.{w} (ModuleCat.of D (LinearMap.ker p)) (ModuleCat.of D D) n) :
    twistExt h (n + 1) ((LinearMap.shortExact_shortComplexKer hsurj).extClass.comp z
        (add_comm 1 n)) =
      (LinearMap.shortExact_shortComplexKer hsurj).extClass.comp (twistExt hK n z)
        (add_comm 1 n) := by
  have hS := LinearMap.shortExact_shortComplexKer hsurj
  let φ : p.shortComplexKer ⟶ p.shortComplexKer :=
    { τ₁ := hK.linearPart
      τ₂ := h'.linearPart
      τ₃ := h.linearPart
      comm₁₂ := ModuleCat.hom_ext (LinearMap.ext fun c => by
        change (θK c : F) - v • (c : F) = θ' c - v • (c : F)
        rw [hker])
      comm₂₃ := ModuleCat.hom_ext (LinearMap.ext fun c => by
        change p (θ' c - v • c) = θ (p c) - v • p c
        rw [map_sub, map_smul, hp]) }
  rw [twistExt_apply, twistExt_apply, Ext.comp_add, Ext.comp_assoc_of_third_deg_zero,
    ← Ext.comp_assoc_of_second_deg_zero (α := hS.extClass) (β := Ext.mk₀ hK.linearPart),
    show hS.extClass.comp (Ext.mk₀ hK.linearPart) (add_zero 1) =
      (Ext.mk₀ h.linearPart).comp hS.extClass (zero_add 1) from
        ShortComplex.ShortExact.extClass_naturality hS hS φ,
    Ext.comp_assoc (a₂₃ := n + 1) _ _ _ (zero_add 1) (add_comm 1 n) (by omega)]

include had in
/-- On all extensions by the ring the operator of a locally nilpotent twisted pair is locally
nilpotent. -/
theorem exists_pow_twistExt_eq_zero [IsNoetherianRing D] :
    ∀ (n : ℕ) {M : Type u} [AddCommGroup M] [Module D M] [Module.Finite D M]
      {θ : AddMonoid.End M} (h : IsTwisted v θ), (∀ m, m ∈ nilpotentVectors θ) →
      ∀ x : Ext.{w} (ModuleCat.of D M) (ModuleCat.of D D) n,
        x ∈ nilpotentVectors (twistExt h n)
  | 0, M, _, _, _, θ, h, hnil, x => exists_pow_twistExt_zero had h hnil x
  | n + 1, M, _, _, _, θ, h, hnil, x => by
    obtain ⟨r, θ', p, hsurj, h', hnil', hp⟩ := exists_freeTwist_cover had h hnil
    have hS := LinearMap.shortExact_shortComplexKer hsurj
    let θK : AddMonoid.End (LinearMap.ker p) := AddMonoidHom.mk'
      (fun c => ⟨θ' c, by rw [LinearMap.mem_ker, hp, c.2, map_zero]⟩)
      fun c d => Subtype.ext (map_add θ' _ _)
    have hK : IsTwisted v θK := fun P c => Subtype.ext (h' P c)
    have hpow : ∀ (a : ℕ) (c : LinearMap.ker p), ((θK ^ a) c : Fin r → D) = (θ' ^ a) c := by
      intro a
      induction a with
      | zero => exact fun c => rfl
      | succ a ih => exact fun c => by rw [pow_succ', pow_succ']; exact congrArg θ' (ih c)
    have hnilK : ∀ c, c ∈ nilpotentVectors θK := fun c => by
      obtain ⟨a, ha⟩ := hnil' c
      exact ⟨a, Subtype.ext ((hpow a c).trans ha)⟩
    have : Module.Finite D (LinearMap.ker p) :=
      Module.Finite.iff_fg.2 (IsNoetherian.noetherian _)
    have : Projective (ModuleCat.of D (Fin r → D)) :=
      (IsProjective.iff_projective _).1 (Module.Projective.of_free (R := D))
    obtain ⟨y, rfl⟩ := Ext.contravariant_sequence_exact₃ hS (ModuleCat.of D D) x
      (Ext.eq_zero_of_projective _) (add_comm 1 n)
    obtain ⟨a, ha⟩ := exists_pow_twistExt_eq_zero n hK hnilK y
    have hnat := twistExt_extClass_comp.{w} hsurj h h' hK hp (fun _ => rfl) n
    refine ⟨a, ?_⟩
    suffices hcomm : ∀ b, (twistExt h (n + 1) ^ b) (hS.extClass.comp y (add_comm 1 n)) =
        hS.extClass.comp ((twistExt hK n ^ b) y) (add_comm 1 n) by
      rw [hcomm, ha, Ext.comp_zero]
    intro b
    induction b with
    | zero => rfl
    | succ b ih =>
      rw [pow_succ', pow_succ']
      exact (congrArg (twistExt h (n + 1)) ih).trans (hnat _)

include had in
/-- If an element with locally nilpotent commutator acts locally nilpotently on a finitely
generated module, right multiplication by it is locally nilpotent on the extensions by the ring. -/
theorem exists_pow_comp_rightMul_eq_zero [IsNoetherianRing D] [Module.Finite D M]
    (hnil : ∀ m : M, ∃ a : ℕ, v ^ a • m = 0) (n : ℕ)
    (x : Ext.{w} (ModuleCat.of D M) (ModuleCat.of D D) n) :
    ∃ a : ℕ, ((fun y => y.comp (Ext.mk₀ (rightMulHom v)) (add_zero n))^[a]) x = 0 := by
  let θ : AddMonoid.End M := DistribSMul.toAddMonoidHom M v
  have h : IsTwisted v θ := fun P m => by
    change v • P • m = _ + P • v • m
    rw [commutatorHom_apply, sub_smul, mul_smul, mul_smul, sub_add_cancel]
  have hθ : ∀ (a : ℕ) (m : M), (θ ^ a) m = v ^ a • m := by
    intro a
    induction a with
    | zero => exact fun m => (one_smul D m).symm.trans (by rw [pow_zero])
    | succ a ih =>
      intro m
      rw [pow_succ', pow_succ', mul_smul]
      exact congrArg (v • ·) (ih m)
  have hlin : h.linearPart = 0 := ModuleCat.hom_ext (LinearMap.ext fun m => sub_self _)
  obtain ⟨a, ha⟩ := exists_pow_twistExt_eq_zero had n h
    (fun m => by obtain ⟨a, ha⟩ := hnil m; exact ⟨a, (hθ a m).trans ha⟩) x
  refine ⟨a, ?_⟩
  rw [← ha]
  have : ⇑(twistExt h n) = fun y => y.comp (Ext.mk₀ (rightMulHom v)) (add_zero n) := by
    funext y
    rw [twistExt_apply, hlin, Ext.mk₀_zero, Ext.zero_comp, zero_add]
  rw [← this]
  exact (congrFun (AddMonoid.End.coe_pow _ (twistExt h n) a) x).symm

end Semipurity
