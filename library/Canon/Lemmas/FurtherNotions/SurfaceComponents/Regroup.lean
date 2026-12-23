/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.PushForward.Powers
import Canon.Lemmas.FurtherProofs.PushForward.PowerMap
import Canon.Lemmas.FurtherProofs.PushForward.TorusFramesExists

/-!
# Circles in two groups

The exterior powers of a twisting of a group are built by adding one circle after the other.  Here
it is shown that the order does not matter: when the circles are divided into two groups, in any
way, the twisting of all circles is the product of those of the two groups, and the exterior product
of all classes is that of the exterior products of the two groups.

## Main definitions

* `FurtherNotions.SurfaceComponents.joinCircles`: connections on the circles of two groups are
  connections on all circles.

## Main results

* `FurtherNotions.SurfaceComponents.exists_insert`: one more circle, with any number.
* `FurtherNotions.SurfaceComponents.exists_regroup`: the circles of two groups.
-/

open Topology

noncomputable section

namespace FurtherNotions.SurfaceComponents

open KTheory KTheory.ConjugationTwisting CompactOperatorBundle

attribute [local instance high] CompactOperatorBundle.pullbackFramesAction

variable {G Γ : Type} [Group G] [TopologicalSpace G] [Group Γ] [TopologicalSpace Γ] {d : ℕ}

section insert

variable {k : ℕ} {φ₁ : Γ →ₜ* (Fin k → G)} {ψ : Γ →ₜ* G} {φ : Γ →ₜ* (Fin (k + 1) → G)}

variable (d) in
/-- The connections on `k` circles and on one more, which gets the number `j`. -/
def insertCircle (j : Fin (k + 1)) (h₁ : ∀ γ i, φ γ (j.succAbove i) = φ₁ γ i)
    (h₂ : ∀ γ, φ γ j = ψ γ) :
    EquivariantMap Γ (Along φ₁ (CirclePower G d k) × Along ψ (Suspended G (Conjugation G) d))
      (Along φ (CirclePower G d (k + 1))) :=
  ⟨⟨fun q => Along.mk φ (j.insertNth (α := fun _ => Suspended G (Conjugation G) d)
      q.2.out q.1.out), Continuous.finInsertNth j continuous_snd continuous_fst⟩, fun γ q =>
    funext fun c => by
      change
        j.insertNth (α := fun _ => Suspended G (Conjugation G) d) (γ • q).2.out (γ • q).1.out c =
        φ γ c • j.insertNth (α := fun _ => Suspended G (Conjugation G) d) q.2.out q.1.out c
      induction c using Fin.succAboveCases j with
      | x => rw [Fin.insertNth_apply_same, Fin.insertNth_apply_same, h₂]; rfl
      | p i => rw [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove, h₁]; rfl⟩

/-- The connection on the new circle. -/
theorem insertCircle_apply_same (j : Fin (k + 1)) (h₁ : ∀ γ i, φ γ (j.succAbove i) = φ₁ γ i)
    (h₂ : ∀ γ, φ γ j = ψ γ)
    (q : Along φ₁ (CirclePower G d k) × Along ψ (Suspended G (Conjugation G) d)) :
    ((insertCircle d j h₁ h₂).1 q).out j = q.2.out :=
  Fin.insertNth_apply_same (α := fun _ => Suspended G (Conjugation G) d) j _ _

/-- The connections on the other circles. -/
theorem insertCircle_apply_succAbove (j : Fin (k + 1))
    (h₁ : ∀ γ i, φ γ (j.succAbove i) = φ₁ γ i) (h₂ : ∀ γ, φ γ j = ψ γ)
    (q : Along φ₁ (CirclePower G d k) × Along ψ (Suspended G (Conjugation G) d)) (i : Fin k) :
    ((insertCircle d j h₁ h₂).1 q).out (j.succAbove i) = q.1.out i :=
  Fin.insertNth_apply_succAbove (α := fun _ => Suspended G (Conjugation G) d) j _ _ i

/-- The connections on the other circles, if the new circle is the last. -/
theorem insertCircle_last_apply_castSucc
    (h₁ : ∀ γ i, φ γ ((Fin.last k).succAbove i) = φ₁ γ i) (h₂ : ∀ γ, φ γ (Fin.last k) = ψ γ)
    (q : Along φ₁ (CirclePower G d k) × Along ψ (Suspended G (Conjugation G) d)) (i : Fin k) :
    ((insertCircle d (Fin.last k) h₁ h₂).1 q).out i.castSucc = q.1.out i :=
  (congrArg _ (Fin.succAbove_last_apply i).symm).trans (insertCircle_apply_succAbove _ h₁ h₂ q i)

/-- A connection is determined by those on the new circle and on the others. -/
theorem insertCircle_eq {j : Fin (k + 1)} (h₁ : ∀ γ i, φ γ (j.succAbove i) = φ₁ γ i)
    (h₂ : ∀ γ, φ γ j = ψ γ) {x : Along φ (CirclePower G d (k + 1))}
    {q : Along φ₁ (CirclePower G d k) × Along ψ (Suspended G (Conjugation G) d)}
    (h : ∀ i, x.out (j.succAbove i) = q.1.out i) (h' : x.out j = q.2.out) :
    (insertCircle d j h₁ h₂).1 q = x :=
  funext fun c => by
    induction c using Fin.succAboveCases j with
    | x => exact (insertCircle_apply_same j h₁ h₂ q).trans h'.symm
    | p i => exact (insertCircle_apply_succAbove j h₁ h₂ q i).trans (h i).symm

/-- Connections on `k + 1` circles are the pairs of one on `k` circles and one on a circle. -/
theorem isHomeomorph_insertCircle (j : Fin (k + 1)) (h₁ : ∀ γ i, φ γ (j.succAbove i) = φ₁ γ i)
    (h₂ : ∀ γ, φ γ j = ψ γ) : IsHomeomorph (insertCircle d j h₁ h₂).1 :=
  isHomeomorph_iff_exists_inverse.2 ⟨(insertCircle d j h₁ h₂).1.continuous,
    fun x => (Along.mk φ₁ fun i => x.out (j.succAbove i), Along.mk ψ (x.out j)),
    fun q => Prod.ext (funext fun i => insertCircle_apply_succAbove j h₁ h₂ q i)
      (insertCircle_apply_same j h₁ h₂ q),
    fun x => Fin.insertNth_self_removeNth (α := fun _ => Suspended G (Conjugation G) d) j x,
    (continuous_pi fun i => continuous_apply (j.succAbove i)).prodMk (continuous_apply j)⟩

end insert

/-- Removing an element of the source of a numbering. -/
theorem exists_equiv_succAbove {α β : Type*} [Fintype α] [Fintype β] {k : ℕ} (e : α ≃ Fin (k + 1))
    {f : β → α} {a : α} (hf : Function.Injective f) (ha : ∀ b, f b ≠ a)
    (hc : Fintype.card α = Fintype.card β + 1) :
    ∃ e' : β ≃ Fin k, ∀ b, (e a).succAbove (e' b) = e (f b) := by
  have h : ∀ b, ∃ c, (e a).succAbove c = e (f b) := fun b =>
    Fin.exists_succAbove_eq fun h => ha b (e.injective h)
  choose g hg using h
  have hk := Fintype.card_congr e
  refine ⟨Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).2
    ⟨fun b b' h => hf (e.injective ?_), ?_⟩), hg⟩
  · rw [← hg, ← hg, h]
  · rw [Fintype.card_fin] at hk ⊢
    omega

section join

variable {a b k : ℕ} (φ₁ : Γ →ₜ* (Fin a → G)) (φ₂ : Γ →ₜ* (Fin b → G)) (φ : Γ →ₜ* (Fin k → G))
  (e : Fin a ⊕ Fin b ≃ Fin k) (h₁ : ∀ γ i, φ γ (e (.inl i)) = φ₁ γ i)
  (h₂ : ∀ γ i, φ γ (e (.inr i)) = φ₂ γ i)

/-- The connections on `a` and on `b` circles are those on all of them, numbered by `e`. -/
def joinCircles : EquivariantMap Γ (Along φ₁ (CirclePower G d a) × Along φ₂ (CirclePower G d b))
    (Along φ (CirclePower G d k)) :=
  ⟨⟨fun q => Along.mk φ fun c => Sum.elim q.1.out q.2.out (e.symm c), continuous_pi fun c => by
    change Continuous fun q : Along φ₁ (CirclePower G d a) × Along φ₂ (CirclePower G d b) =>
      Sum.elim q.1.out q.2.out (e.symm c)
    rcases e.symm c with i | i
    · exact (continuous_apply i).comp continuous_fst
    · exact (continuous_apply i).comp continuous_snd⟩, fun γ q => funext fun c => by
    change Sum.elim (γ • q).1.out (γ • q).2.out (e.symm c) =
      φ γ c • Sum.elim q.1.out q.2.out (e.symm c)
    obtain ⟨i | i, rfl⟩ := e.surjective c
    · rw [e.symm_apply_apply, h₁]
      rfl
    · rw [e.symm_apply_apply, h₂]
      rfl⟩

/-- The connections on the circles of the first group. -/
theorem joinCircles_inl (q : Along φ₁ (CirclePower G d a) × Along φ₂ (CirclePower G d b))
    (i : Fin a) : ((joinCircles φ₁ φ₂ φ e h₁ h₂).1 q).out (e (.inl i)) = q.1.out i :=
  congrArg (Sum.elim q.1.out q.2.out) (e.symm_apply_apply _)

/-- The connections on the circles of the second group. -/
theorem joinCircles_inr (q : Along φ₁ (CirclePower G d a) × Along φ₂ (CirclePower G d b))
    (i : Fin b) : ((joinCircles φ₁ φ₂ φ e h₁ h₂).1 q).out (e (.inr i)) = q.2.out i :=
  congrArg (Sum.elim q.1.out q.2.out) (e.symm_apply_apply _)

/-- A connection is determined by those on the circles of the two groups. -/
theorem joinCircles_eq {x : Along φ (CirclePower G d k)}
    {q : Along φ₁ (CirclePower G d a) × Along φ₂ (CirclePower G d b)}
    (h : ∀ i, x.out (e (.inl i)) = q.1.out i) (h' : ∀ i, x.out (e (.inr i)) = q.2.out i) :
    (joinCircles φ₁ φ₂ φ e h₁ h₂).1 q = x :=
  funext fun c => by
    obtain ⟨i | i, rfl⟩ := e.surjective c
    · exact (joinCircles_inl φ₁ φ₂ φ e h₁ h₂ q i).trans (h i).symm
    · exact (joinCircles_inr φ₁ φ₂ φ e h₁ h₂ q i).trans (h' i).symm

/-- Connections on all circles are the pairs of connections on those of the two groups. -/
theorem isHomeomorph_joinCircles : IsHomeomorph (joinCircles (d := d) φ₁ φ₂ φ e h₁ h₂).1 :=
  isHomeomorph_iff_exists_inverse.2 ⟨(joinCircles φ₁ φ₂ φ e h₁ h₂).1.continuous,
    fun x => (Along.mk φ₁ fun i => x.out (e (.inl i)), Along.mk φ₂ fun i => x.out (e (.inr i))),
    fun q => Prod.ext (funext fun i => joinCircles_inl φ₁ φ₂ φ e h₁ h₂ q i)
      (funext fun i => joinCircles_inr φ₁ φ₂ φ e h₁ h₂ q i),
    fun _ => joinCircles_eq φ₁ φ₂ φ e h₁ h₂ (fun _ => rfl) fun _ => rfl,
    (continuous_pi fun i => continuous_apply (e (.inl i))).prodMk
      (continuous_pi fun i => continuous_apply (e (.inr i)))⟩

end join

variable [IsTopologicalGroup G] {K P : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [CompleteSpace K] [Nontrivial K] [TopologicalSpace P] [MulAction G P]
  {τ : CompactOperatorBundle G (Conjugation G) K P} (T : PowerSystem τ d)

/-- The pairing that adds a last circle. -/
theorem exists_snoc {k : ℕ} {φ₁ : Γ →ₜ* (Fin k → G)} {ψ : Γ →ₜ* G}
    {φ : Γ →ₜ* (Fin (k + 1) → G)} (h₁ : ∀ γ i, φ γ ((Fin.last k).succAbove i) = φ₁ γ i)
    (h₂ : ∀ γ, φ γ (Fin.last k) = ψ γ) :
    ∃ μ : Pairing ((T.twisting k).along φ₁) ((τ.suspension d).along ψ)
        ((T.twisting (k + 1)).along φ) (insertCircle d (Fin.last k) h₁ h₂),
      ∀ {x y z}, (T.pairing k).IsProduct ((T.twisting k).alongK0 _ x)
        ((τ.suspension d).alongK0 _ y) z → μ.IsProduct ((T.twisting k).alongK0 φ₁ x)
          ((τ.suspension d).alongK0 ψ y) ((T.twisting (k + 1)).alongK0 φ z) := by
  obtain rfl : φ₁ = (powerHom G (Fin.castSucc (n := k))).comp φ :=
    ContinuousMonoidHom.ext fun γ => funext fun i => (h₁ γ i).symm.trans
      (congrArg (φ γ) (Fin.succAbove_last_apply i))
  obtain rfl : ψ = (factorHom G (Fin.last k)).comp φ :=
    ContinuousMonoidHom.ext fun γ => (h₂ γ).symm
  have b₁ : IsBundleMapAlong φ.toMonoidHom
      ((T.twisting k).along ((powerHom G (Fin.castSucc (n := k))).comp φ))
      ((T.twisting k).along (powerHom G (Fin.castSucc (n := k))))
      (fun y => Along.mk _ y.out) fun p => Along.mk _ p.out :=
    ⟨continuous_id, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  have b₂ : IsBundleMapAlong φ.toMonoidHom
      ((τ.suspension d).along ((factorHom G (Fin.last k)).comp φ))
      ((τ.suspension d).along (factorHom G (Fin.last k)))
      (fun y => Along.mk _ y.out) fun p => Along.mk _ p.out :=
    ⟨continuous_id, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  have h : ∀ q, ((insertCircle d (Fin.last k) h₁ h₂).1 q).out =
      (snocMap k).1 (Along.mk _ q.1.out, Along.mk _ q.2.out) := fun q =>
    Fin.insertNth_last' (β := Suspended G (Conjugation G) d) _ _
  refine ⟨(T.pairing k).along b₁ b₂ h, fun {x y z} hz => ?_⟩
  exact hz.pullClass_eq (isHomeomorph_insertCircle _ _ _) rfl rfl (fun _ _ => rfl)
    (hψ := map_continuous φ) (h₁ := b₁) (hg₁ := isProperMap_id) (h₂ := b₂) (hg₂ := isProperMap_id)
    (h₀ := (T.twisting (k + 1)).isBundleMapAlong_along φ) (hg := isProperMap_id)
    ((b₁.pullClass_alongK0 _ ((T.twisting k).isBundleMapAlong_along _) isProperMap_id x).trans
      (pullClass_along _ _ _))
    ((b₂.pullClass_alongK0 _ ((τ.suspension d).isBundleMapAlong_along _) isProperMap_id y).trans
      (pullClass_along _ _ _)) (pullClass_along _ _ _)

variable [CompactSpace G]

/-- The twisting of no circles multiplied with itself. -/
theorem exists_regroup_zero {M : K →ₗ[ℂ] K →ₗ[ℂ] K}
    (hM : ∀ v v' w w', inner ℂ (M v w) (M v' w') = inner ℂ v v' * inner ℂ w w')
    (hd : (Submodule.span ℂ (Set.range fun q : K × K => M q.1 q.2)).topologicalClosure = ⊤)
    {φ₁ φ₂ φ : Γ →ₜ* (Fin 0 → G)} (f : EquivariantMap Γ (Along φ₁ (CirclePower G d 0) ×
      Along φ₂ (CirclePower G d 0)) (Along φ (CirclePower G d 0))) :
    ∃ μ : Pairing ((T.twisting 0).along φ₁) ((T.twisting 0).along φ₂) ((T.twisting 0).along φ) f,
      ∀ {x y z u v w}, T.IsPowerClass 0 x u → T.IsPowerClass 0 y v → T.IsPowerClass 0 z w →
        μ.IsProduct ((T.twisting 0).alongK0 φ₁ u.val) ((T.twisting 0).alongK0 φ₂ v.val)
          ((T.twisting 0).alongK0 φ w.val) := by
  obtain rfl : φ₁ = φ := ContinuousMonoidHom.ext fun γ => Subsingleton.elim _ _
  obtain rfl : φ₂ = φ₁ := ContinuousMonoidHom.ext fun γ => Subsingleton.elim _ _
  let i : EquivariantMap (Fin 0 → G) (CirclePower G d 0 × CirclePower G d 0) (CirclePower G d 0) :=
    EquivariantMap.fst
  have hi : IsHomeomorph i.1 := (Homeomorph.prodUnique _ _).isHomeomorph
  have hf : IsHomeomorph f.1 := isHomeomorph_iff_exists_inverse.2 ⟨f.1.continuous,
    fun x => (x, x), fun _ => Subsingleton.elim _ _, fun _ => Subsingleton.elim _ _,
    continuous_id.prodMk continuous_id⟩
  have hg : ∀ {S : Type} [MulAction (Fin 0 → G) S] (g : Fin 0 → G) (s : S), g • s = s :=
    fun g s => by rw [Subsingleton.elim g 1, one_smul]
  obtain ⟨R, _, _, σ, ⟨κ⟩⟩ := exists_pairing_of_tensor (T.twisting 0) (T.twisting 0) hM hd i hi
  obtain ⟨r, -⟩ := (T.twisting 0).surjective_proj default
  obtain ⟨F, hF, -⟩ := exists_isBundleMap_of_smul_eq σ (T.twisting 0) (q := κ.frame r r)
    (fun g => hg g _) (q' := r) (fun g => hg g _) id
  let ν : Pairing (T.twisting 0) (T.twisting 0) (T.twisting 0) i :=
    κ.mapTarget hF fun _ => Subsingleton.elim _ _
  refine ⟨ν.along ((T.twisting 0).isBundleMapAlong_along φ₂)
    ((T.twisting 0).isBundleMapAlong_along φ₂) fun _ => Subsingleton.elim _ _,
    fun {x y z u v w} hu hv hw => ?_⟩
  obtain ⟨c, hc, hc'⟩ := ν.exists_isProduct_one hi hu hv
  obtain rfl := ((T.twisting 0).existsUnique_isSplitRepresentationClass
    (1 : (Fin 0 → G) →* Matrix (Fin 1) (Fin 1) ℂ) continuous_const).unique hc' hw
  exact hc.pullClass_eq hf rfl rfl (fun _ _ => rfl) (hψ := map_continuous φ₂)
    (h₁ := (T.twisting 0).isBundleMapAlong_along φ₂) (hg₁ := isProperMap_id)
    (h₂ := (T.twisting 0).isBundleMapAlong_along φ₂) (hg₂ := isProperMap_id)
    (h₀ := (T.twisting 0).isBundleMapAlong_along φ₂) (hg := isProperMap_id)
    (pullClass_along _ _ _) (pullClass_along _ _ _) (pullClass_along _ _ _)

/-- A class of `k` circles is determined by its factors. -/
theorem isPowerClass_unique {k : ℕ} {x : Fin k → τ.TwistedKDegree d} {u v : T.CirclesK k}
    (hu : T.IsPowerClass k x u) (hv : T.IsPowerClass k x v) : u = v := by
  obtain ⟨M, hM⟩ := FurtherProofs.PushForward.exists_powerMultilinearMap T k
  exact ((hM _ _).1 hu).trans ((hM _ _).1 hv).symm

/-- Classes of `k` circles have an exterior product. -/
theorem exists_isPowerClass {k : ℕ} (x : Fin k → τ.TwistedKDegree d) :
    ∃ u, T.IsPowerClass k x u := by
  obtain ⟨M, hM⟩ := FurtherProofs.PushForward.exists_powerMultilinearMap T k
  exact ⟨M x, (hM _ _).2 rfl⟩

/-- One more circle in the last place. -/
theorem exists_insert_last {k : ℕ} {φ₁ : Γ →ₜ* (Fin k → G)} {ψ : Γ →ₜ* G}
    {φ : Γ →ₜ* (Fin (k + 1) → G)} (h₁ : ∀ γ i, φ γ ((Fin.last k).succAbove i) = φ₁ γ i)
    (h₂ : ∀ γ, φ γ (Fin.last k) = ψ γ) :
    ∃ μ : Pairing ((T.twisting k).along φ₁) ((τ.suspension d).along ψ)
        ((T.twisting (k + 1)).along φ) (insertCircle d (Fin.last k) h₁ h₂),
      ∀ {x z u w}, T.IsPowerClass k x u → T.IsPowerClass (k + 1) z w →
        (∀ i, z ((Fin.last k).succAbove i) = x i) → μ.IsProduct ((T.twisting k).alongK0 φ₁ u.val)
          ((τ.suspension d).alongK0 ψ (z (Fin.last k)).val)
          ((T.twisting (k + 1)).alongK0 φ w.val) := by
  obtain ⟨μ, hμ⟩ := exists_snoc T h₁ h₂
  refine ⟨μ, fun {x z u w} hu ⟨w', hw', hw⟩ h => ?_⟩
  obtain rfl : Fin.init z = x := funext fun i =>
    (congrArg z (Fin.succAbove_last_apply i).symm).trans (h i)
  obtain rfl := isPowerClass_unique T hu hw'
  exact hμ hw

/-- **One more circle** in any place. -/
theorem exists_insert {k : ℕ} (j : Fin (k + 1)) {φ₁ : Γ →ₜ* (Fin k → G)} {ψ : Γ →ₜ* G}
    {φ : Γ →ₜ* (Fin (k + 1) → G)} (h₁ : ∀ γ i, φ γ (j.succAbove i) = φ₁ γ i)
    (h₂ : ∀ γ, φ γ j = ψ γ) :
    ∃ μ : Pairing ((T.twisting k).along φ₁) ((τ.suspension d).along ψ)
        ((T.twisting (k + 1)).along φ) (insertCircle d j h₁ h₂),
      ∀ {x z u w}, T.IsPowerClass k x u → T.IsPowerClass (k + 1) z w →
        (∀ i, z (j.succAbove i) = x i) → μ.IsProduct ((T.twisting k).alongK0 φ₁ u.val)
          ((τ.suspension d).alongK0 ψ (z j).val) ((T.twisting (k + 1)).alongK0 φ w.val) := by
  induction k with
  | zero =>
    obtain rfl : j = Fin.last 0 := Subsingleton.elim (α := Fin 1) _ _
    exact exists_insert_last T h₁ h₂
  | succ k ih =>
    induction j using Fin.lastCases with
    | last => exact exists_insert_last T h₁ h₂
    | cast j =>
      have hl : j.castSucc.succAbove (Fin.last k) = Fin.last (k + 1) := by simp
      have hc : ∀ i : Fin k, j.castSucc.succAbove i.castSucc = (j.succAbove i).castSucc :=
        fun i => Fin.castSucc_succAbove_castSucc
      let φ₀ := (powerHom G (Fin.castSucc (n := k))).comp φ₁
      let χ := (factorHom G (Fin.last k)).comp φ₁
      let φ' := (powerHom G (Fin.castSucc (n := k + 1))).comp φ
      obtain ⟨μ₁, hμ₁⟩ := ih j (φ₁ := φ₀) (φ := φ')
        (fun γ i => (congrArg (φ γ) (hc i).symm).trans (h₁ γ i.castSucc)) h₂
      obtain ⟨μ₂, hμ₂⟩ := exists_snoc T (φ₁ := φ') (ψ := χ) (φ := φ)
        (fun γ i => congrArg (φ γ) (Fin.succAbove_last_apply i))
        (fun γ => (congrArg (φ γ) hl.symm).trans (h₁ γ (Fin.last k)))
      obtain ⟨μ₃, hμ₃⟩ := exists_snoc T (φ₁ := φ₀) (ψ := χ) (φ := φ₁)
        (fun γ i => congrArg (φ₁ γ) (Fin.succAbove_last_apply i)) fun γ => rfl
      obtain ⟨ν, hν⟩ := Pairing.exists_exchange μ₁ μ₂ μ₃ (g' := insertCircle d j.castSucc h₁ h₂)
        (isHomeomorph_insertCircle _ _ _) (isHomeomorph_insertCircle _ _ _)
        (isHomeomorph_insertCircle _ _ _) (isHomeomorph_insertCircle _ _ _) fun x₁ x₂ x₃ =>
          insertCircle_eq _ _ (fun i => by
            induction i using Fin.lastCases with
            | last =>
              exact (congrArg _ hl).trans ((insertCircle_apply_same _ _ _ _).trans
                (insertCircle_apply_same _ _ _ (x₁, x₃)).symm)
            | cast i =>
              exact (congrArg _ (hc i)).trans ((insertCircle_last_apply_castSucc _ _ _ _).trans
                ((insertCircle_apply_succAbove _ _ _ _ _).trans
                  (insertCircle_last_apply_castSucc _ _ (x₁, x₃) i).symm)))
            ((insertCircle_last_apply_castSucc _ _ _ _).trans (insertCircle_apply_same _ _ _ _))
      refine ⟨ν, fun {x z u w} ⟨u', hu', hu⟩ ⟨w', hw', hw⟩ h => ?_⟩
      have hz : z (Fin.last (k + 1)) = x (Fin.last k) := (congrArg z hl.symm).trans (h _)
      have e₁ := hμ₁ hu' hw' fun i => (congrArg z (hc i).symm).trans (h i.castSucc)
      rw [hz] at hw
      exact hν e₁ (hμ₂ hw) (hμ₃ hu)

/-- **Circles in two groups**: the products of the classes of the circles of two groups have as
product that of all, however the circles are numbered. -/
theorem exists_regroup {M : K →ₗ[ℂ] K →ₗ[ℂ] K}
    (hM : ∀ v v' w w', inner ℂ (M v w) (M v' w') = inner ℂ v v' * inner ℂ w w')
    (hd : (Submodule.span ℂ (Set.range fun q : K × K => M q.1 q.2)).topologicalClosure = ⊤)
    {a b k : ℕ} (φ₁ : Γ →ₜ* (Fin a → G)) (φ₂ : Γ →ₜ* (Fin b → G)) (φ : Γ →ₜ* (Fin k → G))
    (e : Fin a ⊕ Fin b ≃ Fin k) (h₁ : ∀ γ i, φ γ (e (.inl i)) = φ₁ γ i)
    (h₂ : ∀ γ i, φ γ (e (.inr i)) = φ₂ γ i) :
    ∃ μ : Pairing ((T.twisting a).along φ₁) ((T.twisting b).along φ₂) ((T.twisting k).along φ)
        (joinCircles φ₁ φ₂ φ e h₁ h₂),
      ∀ {x y z u v w}, T.IsPowerClass a x u → T.IsPowerClass b y v → T.IsPowerClass k z w →
        (∀ i, z (e (.inl i)) = x i) → (∀ i, z (e (.inr i)) = y i) →
          μ.IsProduct ((T.twisting a).alongK0 φ₁ u.val) ((T.twisting b).alongK0 φ₂ v.val)
            ((T.twisting k).alongK0 φ w.val) := by
  induction b generalizing k with
  | succ b ihb =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero fun h : k = 0 =>
      (Fin.cast h (e (.inr 0))).elim0
    obtain ⟨e', he'⟩ := exists_equiv_succAbove e (f := Sum.map id Fin.castSucc)
      (a := .inr (Fin.last b)) (Function.injective_id.sumMap (Fin.castSucc_injective b))
      (by simp) (by simp [add_assoc])
    let φ₂' := (powerHom G (Fin.castSucc (n := b))).comp φ₂
    let χ := (factorHom G (Fin.last b)).comp φ₂
    let φ' := (powerHom G (e (.inr (Fin.last b))).succAbove).comp φ
    obtain ⟨μ₁, hμ₁⟩ := ihb φ₂' φ' e' (fun γ i => (congrArg (φ γ) (he' (.inl i))).trans (h₁ γ i))
      fun γ i => (congrArg (φ γ) (he' (.inr i))).trans (h₂ γ i.castSucc)
    obtain ⟨μ₂, hμ₂⟩ := exists_insert T (e (.inr (Fin.last b))) (φ₁ := φ') (ψ := χ) (φ := φ)
      (fun _ _ => rfl) fun γ => h₂ γ (Fin.last b)
    obtain ⟨μ₃, hμ₃⟩ := exists_snoc T (φ₁ := φ₂') (ψ := χ) (φ := φ₂)
      (fun γ i => congrArg (φ₂ γ) (Fin.succAbove_last_apply i)) fun _ => rfl
    obtain ⟨ν, hν⟩ := Pairing.exists_isAssociated μ₁ μ₂ μ₃ (g' := joinCircles φ₁ φ₂ φ e h₁ h₂)
      (isHomeomorph_insertCircle _ _ _) fun x₁ x₂ x₃ => joinCircles_eq _ _ _ _ _ _
        (fun i => (congrArg _ (he' (.inl i)).symm).trans
          ((insertCircle_apply_succAbove _ _ _ _ _).trans (joinCircles_inl _ _ _ _ _ _ (x₁, x₂) i)))
        fun i => by
          induction i using Fin.lastCases with
          | last =>
            exact (insertCircle_apply_same _ _ _ _).trans
              (insertCircle_apply_same _ _ _ (x₂, x₃)).symm
          | cast i =>
            exact (congrArg _ (he' (.inr i)).symm).trans
              ((insertCircle_apply_succAbove _ _ _ _ _).trans
                ((joinCircles_inr _ _ _ _ _ _ (x₁, x₂) i).trans
                  (insertCircle_last_apply_castSucc _ _ (x₂, x₃) i).symm))
    refine ⟨ν, fun {x y z u v w} hu ⟨v', hv', hv⟩ hw hx hy => ?_⟩
    obtain ⟨w', hw'⟩ := exists_isPowerClass T fun i => z ((e (.inr (Fin.last b))).succAbove i)
    have p₁ := hμ₁ hu hv' hw' (fun i => (congrArg z (he' (.inl i))).trans (hx i))
      fun i => (congrArg z (he' (.inr i))).trans (hy i.castSucc)
    have p₂ := hμ₂ hw' hw fun _ => rfl
    rw [hy] at p₂
    exact Pairing.IsProduct.assoc hν (isHomeomorph_joinCircles _ _ _ _ _ _) p₁ (hμ₃ hv) p₂
  | zero =>
    induction a generalizing k with
    | zero =>
      obtain rfl : k = 0 := by simpa using (Fintype.card_congr e).symm
      obtain ⟨μ, hμ⟩ := exists_regroup_zero T hM hd (joinCircles φ₁ φ₂ φ e h₁ h₂)
      exact ⟨μ, fun hu hv hw _ _ => hμ hu hv hw⟩
    | succ a iha =>
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero fun h : k = 0 =>
        (Fin.cast h (e (.inl 0))).elim0
      obtain ⟨e', he'⟩ := exists_equiv_succAbove e (f := Sum.map Fin.castSucc id)
        (a := .inl (Fin.last a)) ((Fin.castSucc_injective a).sumMap Function.injective_id)
        (by simp) (by simp)
      let φ₁' := (powerHom G (Fin.castSucc (n := a))).comp φ₁
      let χ := (factorHom G (Fin.last a)).comp φ₁
      let φ' := (powerHom G (e (.inl (Fin.last a))).succAbove).comp φ
      obtain ⟨μ₁, hμ₁⟩ := iha φ₁' φ' e'
        (fun γ i => (congrArg (φ γ) (he' (.inl i))).trans (h₁ γ i.castSucc)) fun _ i => i.elim0
      obtain ⟨μ₂, hμ₂⟩ := exists_insert T (e (.inl (Fin.last a))) (φ₁ := φ') (ψ := χ) (φ := φ)
        (fun _ _ => rfl) fun γ => h₁ γ (Fin.last a)
      obtain ⟨μ₃, hμ₃⟩ := exists_snoc T (φ₁ := φ₁') (ψ := χ) (φ := φ₁)
        (fun γ i => congrArg (φ₁ γ) (Fin.succAbove_last_apply i)) fun _ => rfl
      obtain ⟨ν, hν⟩ := Pairing.exists_exchange μ₁ μ₂ μ₃ (g' := joinCircles φ₁ φ₂ φ e h₁ h₂)
        (isHomeomorph_joinCircles _ _ _ _ _ _) (isHomeomorph_insertCircle _ _ _)
        (isHomeomorph_insertCircle _ _ _) (isHomeomorph_joinCircles _ _ _ _ _ _)
        fun x₁ x₂ x₃ => joinCircles_eq _ _ _ _ _ _ (fun i => by
          induction i using Fin.lastCases with
          | last =>
            exact (insertCircle_apply_same _ _ _ _).trans
              (insertCircle_apply_same _ _ _ (x₁, x₃)).symm
          | cast i =>
            exact (congrArg _ (he' (.inl i)).symm).trans
              ((insertCircle_apply_succAbove _ _ _ _ _).trans
                ((joinCircles_inl _ _ _ _ _ _ (x₁, x₂) i).trans
                  (insertCircle_last_apply_castSucc _ _ (x₁, x₃) i).symm))) fun i => i.elim0
      refine ⟨ν, fun {x y z u v w} ⟨u', hu', hu⟩ hv hw hx hy => ?_⟩
      obtain ⟨w', hw'⟩ := exists_isPowerClass T fun i => z ((e (.inl (Fin.last a))).succAbove i)
      have p₁ := hμ₁ hu' hv hw' (fun i => (congrArg z (he' (.inl i))).trans (hx i.castSucc))
        fun i => i.elim0
      have p₂ := hμ₂ hw' hw fun _ => rfl
      rw [hx] at p₂
      exact hν p₁ p₂ (hμ₃ hu)

end FurtherNotions.SurfaceComponents
