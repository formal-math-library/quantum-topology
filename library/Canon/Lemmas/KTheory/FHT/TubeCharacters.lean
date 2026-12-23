/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FHT.PairingTransport
import Canon.Lemmas.KTheory.FHT.ZeroSection
import Canon.Lemmas.KTheory.FrameCharacters

/-!
# Characters of push-forwards along zero sections

Extension by zero keeps the characters of a class over the open set, and off it they vanish.  So the
character of a push-forward along a zero section is the product of those of the class and of the
Thom class, which at the origin is the character of the even minus the odd spinors.

## Main results

* `KTheory.CompactOperatorBundle.characterAt_pushOpen`: the characters of an extension by zero.
* `KTheory.CompactOperatorBundle.characterAt_tubularPushforward`: those of a push-forward.
* `KTheory.SpinorModule.characterAt_thomClass`: those of a Thom class at the origin.
-/

noncomputable section

open Matrix Topology

namespace KTheory

section characterOf

variable {G R S B : Type*} [Group G] [TopologicalSpace G] [Semiring R] [Algebra ℂ R] [Semiring S]
  [Algebra ℂ S] [Ring B] [Algebra ℂ B] {α : G →* (R →ₐ[ℂ] R)} {β : G →* (S →ₐ[ℂ] S)} {g : G}

/-- The character of the image under a map of algebras. -/
theorem characterOf_map {f : R →ₐ[ℂ] S} (hf : ∀ g r, f (α g r) = β g (f r)) {E : S →ₐ[ℂ] B}
    (hE : ∀ r, E (β g r) = E r) {E' : R →ₐ[ℂ] B} (hE' : ∀ r, E' (α g r) = E' r)
    (h : ∀ r, E (f r) = E' r) {t : B →ₗ[ℂ] ℂ} (ht : ∀ a b, t (a * b) = t (b * a))
    (x : equivariantK0 α) :
    characterOf E hE t ht (equivariantK0.map f hf x) = characterOf E' hE' t ht x := by
  refine DFunLike.congr_fun (f := (characterOf E hE t ht).comp (equivariantK0.map f hf))
    (equivariantK0.hom_ext fun P => ?_) x
  rw [AddMonoidHom.comp_apply, equivariantK0.map_of, characterOf_of, characterOf_of]
  refine congrArg (fun M : Matrix (Fin P.rank) (Fin P.rank) B =>
    t (Matrix.trace ((P.rep g).map (algebraMap ℂ B) * M))) (Matrix.ext fun i k => ?_)
  exact h (P.matrix i k)

end characterOf

namespace CompactOperatorBundle

attribute [local instance high] CompactOperatorBundle.pullbackFramesAction
  MulAction.toSemigroupAction SemigroupAction.toSMul

section extension

variable {G X Y Z H P : Type*} [Group G] [TopologicalSpace G]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y]
  [TopologicalSpace Z] [T2Space Z] [MulAction G Z] [ContinuousSMul G Z]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P] [MulAction G P] {τ : CompactOperatorBundle G X H P}
  {a : EquivariantMap G Y X} {b : EquivariantMap G Z X} {j : EquivariantMap G Y Z}
  {hab : ∀ y, b.1 (j.1 y) = a.1 y} {hj : IsOpenEmbedding j.1} {g : G}

/-- Extension by zero keeps the characters over the image. -/
theorem characterAt_pushOpen (x : equivariantK0 (τ.pullback a).action) {q : τ.PullbackFrames a}
    (hq : g • q = q) (hq' : g • τ.frameMap a b j hab q = τ.frameMap a b j hab q) :
    characterAt hq' (τ.pushOpen a b j hab hj x) = characterAt hq x :=
  characterOf_map _ _ _ (DFunLike.congr_fun (f := (evalAt (τ.pullback b)
    (τ.frameMap a b j hab q)).comp (τ.extendUnit a b j hab hj)) <|
      Unitization.algHom_ext'' fun s => by
        simp [evalAt, extendUnit, extendByZero, Unitization.lift_apply,
          (τ.isOpenEmbedding_frameMap a b j hab hj).injective.extend_apply]) _ x

/-- Off the image of an extension by zero the characters of a class of rank zero vanish. -/
theorem characterAt_pushOpen_of_notMem {x : equivariantK0 (τ.pullback a).action}
    (hx : (τ.pullback a).augmentation x = 0) {r : τ.PullbackFrames b} (hr : g • r = r)
    (h : r.1.1 ∉ Set.range j.1) : characterAt hr (τ.pushOpen a b j hab hj x) = 0 := by
  have hn : ¬ ∃ q, τ.frameMap a b j hab q = r := fun ⟨q, hq⟩ =>
    h ⟨q.1.1, congrArg (fun s : τ.PullbackFrames b => s.1.1) hq⟩
  have e : ∀ u, evalAt (τ.pullback b) r (τ.extendUnit a b j hab hj u) =
      (Algebra.ofId ℂ (H →L[ℂ] H)).comp (Unitization.fstHom ℂ (τ.pullback a).sectionAlgebra) u :=
    DFunLike.congr_fun (f := (evalAt (τ.pullback b) r).comp (τ.extendUnit a b j hab hj))
      (Unitization.algHom_ext'' fun s => by
        simp [evalAt, extendUnit, extendByZero, Unitization.lift_apply,
          Function.extend_apply' _ _ _ hn])
  have hE : ∀ u, (Algebra.ofId ℂ (H →L[ℂ] H)).comp (Unitization.fstHom ℂ
      (τ.pullback a).sectionAlgebra) ((τ.pullback a).action g u) = (Algebra.ofId ℂ (H →L[ℂ] H)).comp
        (Unitization.fstHom ℂ (τ.pullback a).sectionAlgebra) u := fun u =>
    congrArg (Algebra.ofId ℂ (H →L[ℂ] H)) ((τ.pullback a).fstHom_action g u)
  refine (characterOf_map _ _ hE e operatorTrace_mul_comm x).trans ?_
  refine (characterOf_map (β := (1 : G →* (ℂ →ₐ[ℂ] ℂ))) (τ.pullback a).fstHom_action
    (E := Algebra.ofId ℂ (H →L[ℂ] H)) (fun _ => rfl) hE (fun _ => rfl) operatorTrace_mul_comm
      x).symm.trans ?_
  exact (congrArg _ hx).trans (map_zero _)

end extension

section tube

variable {G X Y Z V H H' P Q : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y]
  [TopologicalSpace Z] [T2Space Z] [MulAction G Z] [ContinuousSMul G Z]
  [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [MulAction G V] [ContinuousSMul G V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H'] [Nontrivial H']
  [TopologicalSpace P] [MulAction G P] [TopologicalSpace Q] [MulAction G Q]
  {τ : CompactOperatorBundle G X H P} {σ : CompactOperatorBundle G Y H' Q} {q : V → ℝ}
  {b : EquivariantMap G Z X} {j : EquivariantMap G (Y × V) Z} (hj : IsOpenEmbedding j.1)
  (κ : Pairing σ (trivialTwisting G V ℂ) (τ.pullback (b.compMap j))
    (⟨ContinuousMap.id _, fun _ _ => rfl⟩ : EquivariantMap G (Y × V) (Y × V)))
  (S : SpinorModule G V q) (x : σ.twistedK) {g : G}

/-- **The character of a push-forward** in the tube is the product of those of the class and of the
Thom class. -/
theorem characterAt_tubularPushforward [FiniteDimensional ℂ H'] {p : Q} (hp : g • p = p)
    {s : (trivialProjectiveRep G ℂ).Frames V} (hs : g • s = s) {r : τ.PullbackFrames b}
    (hr : g • r = r) (h : τ.frameMap (b.compMap j) b j (fun _ => rfl) (κ.frame p s) = r) :
    characterAt hr (τ.tubularPushforward b j hj κ S x).1 =
      characterAt hp x.1 * characterAt hs S.thomClass := by
  subst h
  obtain ⟨z, hz, -⟩ := κ.existsUnique_isProduct IsHomeomorph.id x.2 S.augmentation_thomClass_eq_zero
  have hf : g • κ.frame p s = κ.frame p s := by rw [← κ.frame_smul, hp, hs]
  refine (congrArg (characterAt hr) (tubularPushforward_eq hj κ S x hz)).trans ?_
  exact (characterAt_pushOpen z hf hr).trans (hz.characterAt_eq κ hp hs)

/-- Off the tube it is zero. -/
theorem characterAt_tubularPushforward_of_notMem {r : τ.PullbackFrames b} (hr : g • r = r)
    (h : r.1.1 ∉ Set.range j.1) : characterAt hr (τ.tubularPushforward b j hj κ S x).1 = 0 := by
  obtain ⟨z, hz, -⟩ := κ.existsUnique_isProduct IsHomeomorph.id x.2 S.augmentation_thomClass_eq_zero
  exact (congrArg (characterAt hr) (tubularPushforward_eq hj κ S x hz)).trans
    (characterAt_pushOpen_of_notMem hz.augmentation_product hr h)

end tube

end CompactOperatorBundle

namespace SpinorModule

open CompactOperatorBundle

variable {G V : Type*} [Group G] [TopologicalSpace G] [AddCommGroup V] [Module ℝ V]
  [TopologicalSpace V] [MulAction G V] [ContinuousSMul G V] {q : V → ℝ} (S : SpinorModule G V q)

/-- **The character of the Thom class** at the origin is that of the even minus the odd spinors. -/
theorem characterAt_thomClass {s : (trivialProjectiveRep G ℂ).Frames V} (h0 : s.1 = 0) {g : G}
    (hs : g • s = s) : characterAt hs S.thomClass =
      ∑ i, if S.even i then S.rep g i i else -S.rep g i i := by
  have ht : ∀ A : Matrix (Fin (2 ^ S.m)) (Fin (2 ^ S.m)) ℂ, operatorTrace ℂ
      (Matrix.trace ((S.rep g).map (algebraMap ℂ (ℂ →L[ℂ] ℂ)) * A.map (algebraMap ℂ _))) =
        Matrix.trace (S.rep g * A) := fun A => by
    have h : Matrix.trace ((S.rep g * A).map (algebraMap ℂ (ℂ →L[ℂ] ℂ))) =
        algebraMap ℂ (ℂ →L[ℂ] ℂ) (Matrix.trace (S.rep g * A)) :=
      (AddMonoidHom.map_trace (algebraMap ℂ (ℂ →L[ℂ] ℂ)).toAddMonoidHom _).symm
    have h1 : operatorTrace ℂ (1 : ℂ →L[ℂ] ℂ) = 1 :=
      (LinearMap.trace_one ℂ ℂ).trans (by simp)
    rw [← Matrix.map_mul, h, Algebra.algebraMap_eq_smul_one, map_smul, h1, smul_eq_mul, mul_one]
  have hq : q 0 = 0 := by
    have h := congrFun (congrFun (S.clifford_mul_self 0) ⟨0, Nat.two_pow_pos _⟩)
      ⟨0, Nat.two_pow_pos _⟩
    simpa using h.symm
  have hz : S.graphProj s.1 = S.evenProj := by
    rw [h0]
    simp [graphProj, hq]
  have h₁ : characterAt hs (equivariantK0.of S.graphIdempotent) =
      Matrix.trace (S.rep g * S.evenProj) := by
    refine (characterOf_of _ _ _ _ _).trans (Eq.trans ?_ (ht S.evenProj))
    exact congrArg (fun M : Matrix (Fin (2 ^ S.m)) (Fin (2 ^ S.m)) (ℂ →L[ℂ] ℂ) =>
      operatorTrace ℂ (Matrix.trace ((S.rep g).map (algebraMap ℂ (ℂ →L[ℂ] ℂ)) * M)))
        ((S.graphMatrix_map_evalAt s).trans (by rw [hz]))
  have h₂ : characterAt hs (equivariantK0.of S.oddIdempotent) =
      Matrix.trace (S.rep g * S.oddProj) := by
    refine (characterOf_of _ _ _ _ _).trans (Eq.trans ?_ (ht S.oddProj))
    exact congrArg (fun M : Matrix (Fin (2 ^ S.m)) (Fin (2 ^ S.m)) (ℂ →L[ℂ] ℂ) =>
      operatorTrace ℂ (Matrix.trace ((S.rep g).map (algebraMap ℂ (ℂ →L[ℂ] ℂ)) * M)))
        (map_algebraMap_map _ S.oddProj)
  rw [thomClass, map_sub, h₁, h₂, Matrix.trace, Matrix.trace, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [diag_apply, diag_apply, evenProj, oddProj, mul_diagonal, mul_diagonal]
  cases S.even i <;> simp

end SpinorModule

end KTheory
