import Canon.Bridge.Proofs.Knot.CircleTube

/-!
# Tubes of links from tubes on the circle

A `Knot.Tube` parametrises its solid tori by maps of `ℝ × ℂ` of period `2π`.  A family of smooth
embeddings of `S¹ × ℂ` with disjoint images in a Hausdorff 3-manifold has a core link, and it is
the family of circle forms of exactly one tube of that link.
-/

noncomputable section

open Set Topology
open scoped Manifold ContDiff

namespace Published2.Links.CircleTubes

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}

/-- A family of smooth embeddings of `S¹ × ℂ` in a 3-manifold with disjoint images. -/
structure IsSmoothTubeFamily (f : Fin n → Circle × ℂ → M) : Prop where
  /-- Each map is a local diffeomorphism. -/
  isLocalDiffeomorph (i : Fin n) : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ (f i)
  /-- Each map is injective. -/
  injective (i : Fin n) : Function.Injective (f i)
  /-- Different maps have disjoint images. -/
  disjoint {i j : Fin n} : i ≠ j → Disjoint (range (f i)) (range (f j))

namespace IsSmoothTubeFamily

variable {f : Fin n → Circle × ℂ → M} (hf : IsSmoothTubeFamily f)
include hf

/-- Each member of the family, read with period `2π`, is a local diffeomorphism. -/
theorem isLocalDiffeomorph_comp_exp (i : Fin n) :
    IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞
      (f i ∘ Prod.map Circle.exp id : ℝ × ℂ → M) := fun p =>
  ((Knot.isLocalDiffeomorphAt_circleExp p.1).prodMap
    ((Diffeomorph.refl 𝓘(ℝ, ℂ) ℂ ∞).isLocalDiffeomorph p.2)).comp (𝓡 3) M
      (hf.isLocalDiffeomorph i (Circle.exp p.1, p.2))

/-- The differential of a member of the family, read with period `2π`, is injective. -/
theorem mfderiv_comp_exp_injective (i : Fin n) (p : ℝ × ℂ) :
    Function.Injective (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3)
      (f i ∘ Prod.map Circle.exp id : ℝ × ℂ → M) p) :=
  ((hf.isLocalDiffeomorph_comp_exp i p).mfderivToContinuousLinearEquiv (by simp)).injective

/-- Parameters with the same image belong to the same member of the family and are equal up to a
multiple of the period. -/
theorem eq_of_apply_eq {i j : Fin n} {s t : ℝ} {w w' : ℂ}
    (h : f i (Circle.exp s, w) = f j (Circle.exp t, w')) :
    i = j ∧ w = w' ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
  obtain rfl : i = j := by
    by_contra hij
    exact disjoint_left.1 (hf.disjoint hij) ⟨_, rfl⟩ ⟨_, h.symm⟩
  have hp := hf.injective i h
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (congrArg Prod.fst hp)
  exact ⟨rfl, congrArg Prod.snd hp, m, by linarith⟩

variable [IsManifold (𝓡 3) ∞ M] [T2Space M]

/-- The link of the core circles of a family of smooth tubes. -/
def coreLink : Knot.Link (𝓡 3) M n where
  toFun i t := f i (Circle.exp t, 0)
  contMDiff' i := (hf.isLocalDiffeomorph_comp_exp i).contMDiff.comp
    (contMDiff_id.prodMk contMDiff_const)
  periodic' i t := by simp [Circle.exp_add]
  mfderiv_ne_zero' i t := Knot.Tube.mfderiv_comp_ne_zero (hf.isLocalDiffeomorph_comp_exp i).contMDiff
    (hasDerivAt_id t) (hasDerivAt_const t (0 : ℂ)) (Or.inl one_ne_zero)
    (hf.mfderiv_comp_exp_injective i _)
  injective' i j s t h := ⟨(hf.eq_of_apply_eq h).1, (hf.eq_of_apply_eq h).2.2⟩

/-- The tube of the core link whose solid tori are the members of the family. -/
def tube : Knot.Tube hf.coreLink where
  toFun i p := f i (Circle.exp p.1, p.2)
  contMDiff' i := (hf.isLocalDiffeomorph_comp_exp i).contMDiff
  periodic' i t w := by simp [Circle.exp_add]
  mfderiv_injective' i := hf.mfderiv_comp_exp_injective i
  injective' i j s t w w' h := hf.eq_of_apply_eq h
  core' i t := rfl

/-- The circle forms of the tube of a family are the members of the family. -/
@[simp] theorem circleTube_tube (i : Fin n) : hf.tube.circleTube i = f i :=
  funext fun p => congrArg (fun z => f i (z, p.2)) (Circle.exp_arg p.1)

end IsSmoothTubeFamily

variable [IsManifold (𝓡 3) ∞ M] {L : Knot.Link (𝓡 3) M n}

/-- The circle forms of a tube are a family of smooth embeddings with disjoint images. -/
theorem isSmoothTubeFamily_circleTube (T : Knot.Tube L) : IsSmoothTubeFamily T.circleTube where
  isLocalDiffeomorph := T.isLocalDiffeomorph_circleTube
  injective := T.injective_circleTube
  disjoint := T.disjoint_range_circleTube

/-- A family of maps of `S¹ × ℂ` to a Hausdorff 3-manifold is the family of circle forms of a tube
of a link exactly when its members are smooth embeddings with disjoint images. -/
theorem exists_circleTube_eq_iff [T2Space M] (f : Fin n → Circle × ℂ → M) :
    (∃ (K : Knot.Link (𝓡 3) M n) (T : Knot.Tube K), T.circleTube = f) ↔ IsSmoothTubeFamily f :=
  ⟨fun ⟨_, T, h⟩ => h ▸ isSmoothTubeFamily_circleTube T,
    fun hf => ⟨hf.coreLink, hf.tube, funext hf.circleTube_tube⟩⟩

omit [IsManifold (𝓡 3) ∞ M] in
/-- A tube is determined by its circle forms. -/
theorem eq_of_circleTube_eq {T T' : Knot.Tube L} (h : T.circleTube = T'.circleTube) : T = T' := by
  have h' : T.toFun = T'.toFun := funext fun i => by
    rw [← T.circleTube_comp_exp i, ← T'.circleTube_comp_exp i, h]
  cases T
  cases T'
  cases h'
  rfl

end Published2.Links.CircleTubes
