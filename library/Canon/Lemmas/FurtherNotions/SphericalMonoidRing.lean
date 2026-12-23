import Canon.Lemmas.FurtherTheory.StolzTeichner.SphereOrthogonalRing
import Mathlib.Topology.Maps.Proper.Basic

/-!
# Spherical monoid rings

A compact Hausdorff monoid `M` has a spherical monoid ring `S[M]`, an orthogonal ring spectrum with
spaces `M₊ ∧ Sⁿ`. It is commutative if and only if `M` is.

## Main definitions

* `FurtherNotions.sphericalMonoidRing`: the ring spectrum `S[M]`.
-/

open CategoryTheory OnePoint MatrixGroupSpectrum FurtherTheory Topology

noncomputable section

namespace FurtherNotions

namespace SphericalMonoidRing

variable {M : Type} {n m k : ℕ}

/-- The quotient map `M × Sⁿ → M₊ ∧ Sⁿ`. -/
def proj (p : M × OnePoint (Fin n → ℝ)) : OnePoint (M × (Fin n → ℝ)) :=
  OnePoint.map (p.1, ·) p.2

theorem proj_surjective [Nonempty M] : Function.Surjective (proj (M := M) (n := n)) := fun x => by
  induction x using OnePoint.rec with
  | infty => exact ⟨(Classical.arbitrary M, ∞), rfl⟩
  | coe p => exact ⟨(p.1, p.2), rfl⟩

/-- The action of an orthogonal matrix on `M₊ ∧ Sⁿ`. -/
def act (A : Matrix.orthogonalGroup (Fin n) ℝ) (x : OnePoint (M × (Fin n → ℝ))) :
    OnePoint (M × (Fin n → ℝ)) :=
  OnePoint.map (Prod.map id A.1.mulVec) x

theorem act_proj (A : Matrix.orthogonalGroup (Fin n) ℝ) (p : M × OnePoint (Fin n → ℝ)) :
    act A (proj p) = proj (p.1, (sphere ℝ).act n A p.2) := by
  obtain ⟨a, v⟩ := p
  induction v using OnePoint.rec <;> rfl

/-- The map `M₊ ∧ Sⁿ × M₊ ∧ Sᵐ → M₊ ∧ Sⁿ⁺ᵐ` applies a binary operation of `M` and concatenates
vectors. -/
def smash (f : M → M → M) (h : n + m = k) (x : OnePoint (M × (Fin n → ℝ)))
    (y : OnePoint (M × (Fin m → ℝ))) : OnePoint (M × (Fin k → ℝ)) :=
  x.elim ∞ fun p => OnePoint.map (fun q => (f p.1 q.1,
    Sum.elim p.2 q.2 ∘ (finSumFinEquiv.trans (finCongr h)).symm)) y

theorem smash_proj (f : M → M → M) (h : n + m = k) (p : M × OnePoint (Fin n → ℝ))
    (q : M × OnePoint (Fin m → ℝ)) :
    smash f h (proj p) (proj q) = proj (f p.1 q.1, sphereSmash n m k h p.2 q.2) := by
  obtain ⟨a, v⟩ := p
  obtain ⟨b, w⟩ := q
  induction v using OnePoint.rec with
  | infty => rfl
  | coe v => induction w using OnePoint.rec <;> rfl

variable [TopologicalSpace M]

theorem continuous_proj : Continuous (proj (M := M) (n := n)) := by
  refine continuous_iff_continuousAt.2 fun ⟨a, v⟩ => ?_
  induction v using OnePoint.rec with
  | coe v =>
    exact ((IsOpenEmbedding.id.prodMap isOpenEmbedding_coe).continuousAt_iff (x := (a, v))).1
      continuous_coe.continuousAt
  | infty =>
    refine hasBasis_nhds_infty.tendsto_right_iff.2 fun K hK => ?_
    have hL := hK.2.image continuous_snd
    filter_upwards [continuous_snd.continuousAt (x := (a, ∞)) ((isOpen_compl_image_coe.2
      ⟨hL.isClosed, hL⟩).mem_nhds infty_notMem_image_coe)] with p hp
    obtain ⟨b, w⟩ := p
    induction w using OnePoint.rec with
    | infty => exact Or.inr rfl
    | coe w => exact Or.inl ⟨(b, w), fun h => hp ⟨w, ⟨(b, w), h, rfl⟩, rfl⟩, rfl⟩

theorem isProperMap_proj [CompactSpace M] [T2Space M] : IsProperMap (proj (M := M) (n := n)) :=
  continuous_proj.isProperMap

/-- The product of two proper surjections is a quotient map. -/
theorem isQuotientMap_prodMap {X Y Z W : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] [TopologicalSpace W] {f : X → Y} {g : Z → W} (hf : IsProperMap f)
    (hg : IsProperMap g) (hf' : Function.Surjective f) (hg' : Function.Surjective g) :
    IsQuotientMap (Prod.map f g) :=
  (hf.prodMap hg).isClosedMap.isQuotientMap (hf.prodMap hg).continuous (hf'.prodMap hg')

end SphericalMonoidRing

open SphericalMonoidRing

variable (M : Type) [Monoid M] [TopologicalSpace M] [CompactSpace M] [T2Space M] [ContinuousMul M]

/-- The spherical monoid ring `S[M]` of a compact Hausdorff monoid `M`. -/
def sphericalMonoidRing : OrthogonalRing where
  X n := OnePoint (M × (Fin n → ℝ))
  base _ := ∞
  act _ := act
  σ n m k h x v := smash (· * ·) h x (proj (1, v))
  act_one n x := by
    obtain ⟨p, rfl⟩ := proj_surjective x
    exact (act_proj 1 p).trans (congrArg (fun v => proj (p.1, v)) ((sphere ℝ).act_one n p.2))
  act_mul n A B x := by
    obtain ⟨p, rfl⟩ := proj_surjective x
    rw [act_proj, act_proj, act_proj]
    exact congrArg (fun v => proj (p.1, v)) ((sphere ℝ).act_mul n A B p.2)
  act_base _ _ := rfl
  continuous_act n := by
    refine (isQuotientMap_prodMap isProperMap_id isProperMap_proj Function.surjective_id
      proj_surjective).continuous_iff.2 ?_
    refine (continuous_proj.comp ((continuous_fst.comp continuous_snd).prodMk
      (((sphere ℝ).continuous_act n).comp (continuous_fst.prodMk
        (continuous_snd.comp continuous_snd))))).congr fun q => ?_
    exact (act_proj q.1 q.2).symm
  continuous_σ n m k h := by
    refine (isQuotientMap_prodMap isProperMap_proj isProperMap_id proj_surjective
      Function.surjective_id).continuous_iff.2 ?_
    refine (continuous_proj.comp ((continuous_fst.comp continuous_fst).prodMk
      (((sphere ℝ).continuous_σ n m k h).comp ((continuous_snd.comp continuous_fst).prodMk
        continuous_snd)))).congr fun q => ?_
    exact ((smash_proj _ h q.1 (1, q.2)).trans
      (congrArg (fun a => proj (a, _)) (mul_one q.1.1))).symm
  σ_base _ _ _ _ _ := rfl
  σ_infty n m k h x := by
    obtain ⟨p, rfl⟩ := proj_surjective x
    rw [smash_proj]
    exact congrArg (fun v => proj (p.1 * 1, v)) ((sphere ℝ).σ_infty n m k h p.2)
  σ_zero n x := by
    obtain ⟨p, rfl⟩ := proj_surjective x
    rw [smash_proj, mul_one]
    exact congrArg (fun v => proj (p.1, v)) ((sphere ℝ).σ_zero n p.2)
  σ_assoc n m p k l h₁ h₂ x a b := by
    obtain ⟨r, rfl⟩ := proj_surjective x
    rw [smash_proj, smash_proj, smash_proj, mul_one, mul_one]
    exact congrArg (fun v => proj (r.1, v)) ((sphere ℝ).σ_assoc n m p k l h₁ h₂ r.2 a b)
  σ_equivariant n m k h A B C hC x v := by
    obtain ⟨r, rfl⟩ := proj_surjective x
    rw [act_proj, smash_proj, smash_proj, act_proj]
    exact congrArg (fun v => proj (r.1 * 1, v)) ((sphere ℝ).σ_equivariant n m k h A B C hC r.2 v)
  μ _ _ _ h := smash (· * ·) h
  ι := proj (1, ((0 : Fin 0 → ℝ) : OnePoint (Fin 0 → ℝ)))
  kcont_μ n m k h := by
    refine ((isQuotientMap_prodMap isProperMap_proj isProperMap_proj proj_surjective
      proj_surjective).continuous_iff.2 ?_).continuousGeneratedBy
    refine (continuous_proj.comp ((continuous_mul.comp ((continuous_fst.comp continuous_fst).prodMk
      (continuous_fst.comp continuous_snd))).prodMk
        (((sphere ℝ).continuous_σ n m k h).comp
          ((continuous_snd.comp continuous_fst).prodMk
            (continuous_snd.comp continuous_snd))))).congr fun q => ?_
    exact (smash_proj _ h q.1 q.2).symm
  μ_base n m k h x y := ⟨rfl, by
    obtain ⟨p, rfl⟩ := proj_surjective x
    exact (smash_proj _ h p (1, ∞)).trans
      (congrArg (fun v => proj (p.1 * 1, v)) ((sphere ℝ).σ_infty n m k h p.2))⟩
  μ_equivariant n m k h A B C hC x y := by
    obtain ⟨p, rfl⟩ := proj_surjective x
    obtain ⟨q, rfl⟩ := proj_surjective y
    rw [act_proj, act_proj, smash_proj, smash_proj, act_proj]
    exact congrArg (fun v => proj (p.1 * q.1, v))
      (sphereOrthogonalRing.μ_equivariant n m k h A B C hC p.2 q.2)
  μ_assoc n m p k l h₁ h₂ x y z := by
    obtain ⟨x, rfl⟩ := proj_surjective x
    obtain ⟨y, rfl⟩ := proj_surjective y
    obtain ⟨z, rfl⟩ := proj_surjective z
    rw [smash_proj, smash_proj, smash_proj, smash_proj, mul_assoc]
    exact congrArg (fun v => proj (x.1 * (y.1 * z.1), v))
      (sphereOrthogonalRing.μ_assoc n m p k l h₁ h₂ x.2 y.2 z.2)
  μ_unit n x := by
    obtain ⟨p, rfl⟩ := proj_surjective x
    rw [smash_proj, smash_proj, mul_one, one_mul]
    exact ⟨congrArg (fun v => proj (p.1, v)) (sphereOrthogonalRing.μ_unit n p.2).1,
      congrArg (fun v => proj (p.1, v)) (sphereOrthogonalRing.μ_unit n p.2).2⟩
  σ_eq_μ n m k h x v := by
    rw [smash_proj, one_mul]
    exact congrArg (fun v => smash (· * ·) h x (proj (1, v)))
      (sphereOrthogonalRing.μ_unit m v).1.symm
  central n C hC x t := by
    obtain ⟨p, rfl⟩ := proj_surjective x
    rw [smash_proj, smash_proj, smash_proj, act_proj]
    simp only [one_mul, mul_one]
    exact congrArg (fun v => proj (p.1, v)) (sphereOrthogonalRing.central n C hC p.2 t)

/-- The product of `S[M]` is commutative if and only if the monoid `M` is. -/
theorem sphericalMonoidRing_comm_iff :
    (∀ n m k (h : n + m = k) (h' : m + n = k) x y, (sphericalMonoidRing M).μ n m k h x y =
      (sphericalMonoidRing M).act k (OrthogonalSpectrum.blockSwap n m k h)
        ((sphericalMonoidRing M).μ m n k h' y x)) ↔ ∀ a b : M, a * b = b * a := by
  refine ⟨fun h a b => ?_, fun h n m k e e' x y => ?_⟩
  · have h1 := h 0 0 0 rfl rfl (proj (a, ((0 : Fin 0 → ℝ) : OnePoint (Fin 0 → ℝ))))
      (proj (b, ((0 : Fin 0 → ℝ) : OnePoint (Fin 0 → ℝ))))
    exact congrArg Prod.fst (OnePoint.coe_injective h1)
  · obtain ⟨p, rfl⟩ := proj_surjective x
    obtain ⟨q, rfl⟩ := proj_surjective y
    refine (smash_proj _ e p q).trans (Eq.trans ?_
      ((congrArg (act _) (smash_proj _ e' q p)).trans (act_proj _ _)).symm)
    exact congrArg₂ (fun a v => proj (a, v)) (h p.1 q.1)
      (sphereOrthogonalRing_comm n m k e e' p.2 q.2)

end FurtherNotions
