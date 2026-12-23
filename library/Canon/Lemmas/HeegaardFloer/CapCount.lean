/-
The count of holomorphic disks between a chord and the punctured unit circle.
-/
import Canon.Lemmas.HeegaardFloer.BigonDifferential
import Canon.Lemmas.HeegaardFloer.CapDiffeomorph
import Canon.Lemmas.HeegaardFloer.GradingTransport

/-!
# Counting the disks of the cap

In the complex plane, seen as its own first symmetric product, the line of imaginary part
`1 / 2` and the unit circle without the point `-i` meet at the corners `capLeft` and `capRight`
of the cap, at the angles `π / 3` and `2π / 3`.  The diffeomorphism
`HeegaardFloer.PlaneModel.capDiffeomorph` of the plane carries the real axis to this line and
the punctured circle to itself, so it carries the Whitney disks of the bigon to those of the
cap, class by class, and the disks that are holomorphic for the standard complex structure to
the disks that are holomorphic for the structure `HeegaardFloer.PlaneModel.capStructure`.

Every class of disks from the left corner to the right one has Maslov index one, of which the
corners give one third.  So for the structure `capStructure` the count
`HeegaardFloer.diskCount` of the holomorphic disks in the classes of Maslov index one is:

* from the left corner to the right one: one if the class of the cap satisfies the condition
  on the classes, and zero otherwise (`HeegaardFloer.PlaneModel.diskCount_cap_of_pos`,
  `HeegaardFloer.PlaneModel.diskCount_cap_of_neg`);
* from the right corner to the left one: zero, these classes have Maslov index minus one
  (`HeegaardFloer.PlaneModel.diskCount_cap_reversed`);
* from a corner to itself: zero, these classes have Maslov index zero
  (`HeegaardFloer.PlaneModel.diskCount_cap_same`).

The diffeomorphism preserves the orientation of the plane, so a class of disks of the bigon and
its image have the same multiplicities at a point and at its image.  Hence the generators and
the classes of disks of the bigon and of the cap correspond, with their Maslov indices, their
holomorphic disks and their multiplicities (`HeegaardFloer.PlaneModel.matchesDisks_cap`,
`HeegaardFloer.PlaneModel.matchesMultiplicity_cap`): the Floer complexes of the cap are those
of the bigon, with the basepoints carried along.

## Main definitions

* `HeegaardFloer.PlaneModel.whitneyClassEquiv`: a homeomorphism that carries two subsets onto
  two subsets gives a bijection between the classes of Whitney disks.
* `HeegaardFloer.PlaneModel.capClassEquiv`, `HeegaardFloer.PlaneModel.capGeneratorEquiv`: the
  bijections of the classes of disks and of the generators of the bigon and of the cap.
* `HeegaardFloer.PlaneModel.capClass`: the class of the disk that sweeps the cap.

## Main results

* `HeegaardFloer.PlaneModel.ncard_unparametrizedModuli_whitneyClassEquiv`,
  `HeegaardFloer.PlaneModel.diskCount_comp`: a diffeomorphism that carries the tori to the tori
  and a path of almost complex structures to another one carries the moduli spaces to the
  moduli spaces and the count of disks to the count of disks.
* `HeegaardFloer.PlaneModel.hasClassMultiplicity_whitneyClassEquiv_iff`: corresponding classes
  have the same multiplicities when corresponding disks do.
-/

open Set Metric Complex

open scoped Manifold ContDiff Real

noncomputable section

namespace HeegaardFloer

namespace PlaneModel

/-! ### Classes of Whitney disks under a homeomorphism -/

section Classes

variable {X X' : Type*} [TopologicalSpace X] [TopologicalSpace X'] (e : X ≃ₜ X')
  {A B : Set X} {A' B' : Set X'} (hA : MapsTo e A A') (hB : MapsTo e B B')
  (hA' : MapsTo e.symm A' A) (hB' : MapsTo e.symm B' B) {x y : X} {x' y' : X'}
  (hx : e x = x') (hy : e y = y')

/-- A homeomorphism that carries the subsets `A`, `B` onto the subsets `A'`, `B'` and the
points `x`, `y` to the points `x'`, `y'` gives a bijection between the classes of Whitney disks
from `x` to `y` and the classes of Whitney disks from `x'` to `y'`: the class of a disk goes to
the class of its image. -/
def whitneyClassEquiv : WhitneyClass A B x y ≃ WhitneyClass A' B' x' y' where
  toFun := Quot.map
    (fun u => ⟨(e : C(X, X')).comp u.1, MaslovTransport.isWhitneyDisk_comp _ hA hB hx hy u.2⟩)
    fun _ _ h => MaslovTransport.homotopicWith_comp _ hA hB hx hy h
  invFun := Quot.map
    (fun u => ⟨(e.symm : C(X', X)).comp u.1,
      MaslovTransport.isWhitneyDisk_comp _ hA' hB' (e.symm_apply_eq.2 hx.symm)
        (e.symm_apply_eq.2 hy.symm) u.2⟩)
    fun _ _ h => MaslovTransport.homotopicWith_comp _ hA' hB' (e.symm_apply_eq.2 hx.symm)
      (e.symm_apply_eq.2 hy.symm) h
  left_inv := by
    rintro ⟨u⟩
    exact congrArg (Quot.mk _) (Subtype.ext (ContinuousMap.ext fun z => e.symm_apply_apply _))
  right_inv := by
    rintro ⟨u⟩
    exact congrArg (Quot.mk _) (Subtype.ext (ContinuousMap.ext fun z => e.apply_symm_apply _))

end Classes

/-! ### The count of disks under a diffeomorphism -/

section Count

variable {d : ℕ} {S S' : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [TopologicalSpace S']
  [ChartedSpace ℂ S'] {X X' : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [TopologicalSpace X'] [ChartedSpace (Fin d → ℂ) X'] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X']
  (Φ : X ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d → ℂ)⟯ X')
  {q : (Fin d → S) → X} {a b : Fin d → Set S} {q' : (Fin d → S') → X'} {a' b' : Fin d → Set S'}
  (hA : MapsTo Φ (torus.model q a) (torus.model q' a'))
  (hB : MapsTo Φ (torus.model q b) (torus.model q' b'))
  (hA' : MapsTo Φ.symm (torus.model q' a') (torus.model q a))
  (hB' : MapsTo Φ.symm (torus.model q' b') (torus.model q b))
  {J : ℝ → ∀ p : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) p}
  {J' : ℝ → ∀ p : X', TangentSpace 𝓘(ℝ, Fin d → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) p}
  (hJ : ModuliTransport.Intertwines Φ J J') {x y : X} {x' y' : X'} (hx : Φ x = x')
  (hy : Φ y = y')

omit [TopologicalSpace S] [ChartedSpace ℂ S] [TopologicalSpace S'] [ChartedSpace ℂ S'] in
include hJ in
/-- A diffeomorphism that carries the tori of the curves `a`, `b` onto the tori of the curves
`a'`, `b'` and the path `J` of almost complex structures to the path `J'` carries the
unparametrised moduli space of a class of Whitney disks onto that of its image: the two have
the same number of points. -/
theorem ncard_unparametrizedModuli_whitneyClassEquiv
    (φ : WhitneyClass (torus.model q a) (torus.model q b) x y) :
    (unparametrizedModuli 𝓘(ℝ, Fin d → ℂ) J' (torus.model q' a') (torus.model q' b') x' y'
      (whitneyClassEquiv Φ.toHomeomorph hA hB hA' hB' hx hy φ)).ncard =
      (unparametrizedModuli 𝓘(ℝ, Fin d → ℂ) J (torus.model q a) (torus.model q b) x y
        φ).ncard := by
  have hW : ∀ u, IsWhitneyDisk (torus.model q' a') (torus.model q' b') x' y'
      (ModuliTransport.compEquiv Φ u) ↔
        IsWhitneyDisk (torus.model q a) (torus.model q b) x y u := by
    intro u
    constructor
    · intro h
      have h2 := MaslovTransport.isWhitneyDisk_comp (Φ.symm.toHomeomorph : C(X', X)) hA' hB'
        (Φ.toHomeomorph.symm_apply_eq.2 hx.symm) (Φ.toHomeomorph.symm_apply_eq.2 hy.symm) h
      have e : (Φ.symm.toHomeomorph : C(X', X)).comp (ModuliTransport.compEquiv Φ u) = u :=
        (ModuliTransport.compEquiv Φ).symm_apply_apply u
      rwa [e] at h2
    · exact MaslovTransport.isWhitneyDisk_comp (Φ.toHomeomorph : C(X, X')) hA hB hx hy
  exact ModuliTransport.ncard_unparametrizedModuli_eq hJ hW fun u hu hu' =>
    (whitneyClassEquiv Φ.toHomeomorph hA hB hA' hB' hx hy).apply_eq_iff_eq
      (x := Quot.mk _ ⟨u, hu⟩) (y := φ)

include hJ in
/-- A diffeomorphism that carries the tori of the curves `a`, `b` onto the tori of the curves
`a'`, `b'` and the path `J` of almost complex structures to the path `J'` carries the count of
holomorphic disks to the count of holomorphic disks, when the classes of Maslov index one
correspond: the number of disks from `x'` to `y'` for `J'` in the classes of Maslov index one
that satisfy `P` is the number of disks from `x` to `y` for `J` in the classes of Maslov index
one whose images satisfy `P`. -/
theorem diskCount_comp
    (hμ : ∀ φ : WhitneyClass (torus.model q a) (torus.model q b) x y,
      HasClassMaslovIndex q' a' b'
          (whitneyClassEquiv Φ.toHomeomorph hA hB hA' hB' hx hy φ) 1 ↔
        HasClassMaslovIndex q a b φ 1)
    (P : WhitneyClass (torus.model q' a') (torus.model q' b') x' y' → Prop) :
    diskCount q' a' b' J' x' y' P =
      diskCount q a b J x y fun φ =>
        P (whitneyClassEquiv Φ.toHomeomorph hA hB hA' hB' hx hy φ) := by
  unfold diskCount
  rw [← finsum_comp_equiv (whitneyClassEquiv Φ.toHomeomorph hA hB hA' hB' hx hy)]
  refine finsum_congr fun φ => ?_
  rw [ncard_unparametrizedModuli_whitneyClassEquiv Φ hA hB hA' hB' hJ hx hy φ]
  classical exact if_congr (and_congr (hμ φ) Iff.rfl) rfl rfl

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X'] in
/-- A class of Whitney disks and its image under a diffeomorphism that carries the tori onto the
tori have the same multiplicities at a point `p` of the first surface and a point `p'` of the
second, when every disk and its image have the same multiplicities there. -/
theorem hasClassMultiplicity_whitneyClassEquiv_iff {p : S} {p' : S'}
    (hm : ∀ (u : C(closedBall (0 : ℂ) 1, X)) (n : ℤ),
      HasMultiplicity q' p' ((Φ.toHomeomorph : C(X, X')).comp u) n ↔ HasMultiplicity q p u n)
    (φ : WhitneyClass (torus.model q a) (torus.model q b) x y) (n : ℤ) :
    HasClassMultiplicity q' a' b' p' (whitneyClassEquiv Φ.toHomeomorph hA hB hA' hB' hx hy φ) n ↔
      HasClassMultiplicity q a b p φ n := by
  induction φ using Quot.ind with
  | _ u =>
    constructor
    · rintro ⟨v', hv', hvu, hn⟩
      have hv : IsWhitneyDisk (torus.model q a) (torus.model q b) x y
          ((Φ.symm.toHomeomorph : C(X', X)).comp v') :=
        MaslovTransport.isWhitneyDisk_comp _ hA' hB' (Φ.toHomeomorph.symm_apply_eq.2 hx.symm)
          (Φ.toHomeomorph.symm_apply_eq.2 hy.symm) hv'
      refine ⟨_, hv, ?_, ?_⟩
      · exact (congrArg (whitneyClassEquiv Φ.toHomeomorph hA hB hA' hB' hx hy).symm hvu).trans
          ((whitneyClassEquiv Φ.toHomeomorph hA hB hA' hB' hx hy).symm_apply_apply _)
      · rw [← hm]
        have h2 : (Φ.toHomeomorph : C(X, X')).comp ((Φ.symm.toHomeomorph : C(X', X)).comp v') =
            v' := ContinuousMap.ext fun z => Φ.apply_symm_apply (v' z)
        rw [h2]
        exact hn
    · rintro ⟨v, hv, hvu, hn⟩
      exact ⟨_, _, congrArg (whitneyClassEquiv Φ.toHomeomorph hA hB hA' hB' hx hy) hvu,
        (hm v n).2 hn⟩

end Count

/-! ### The structure of the cap -/

/-- The diffeomorphism of the cap is differentiable. -/
theorem differentiable_capDiffeomorph : Differentiable ℝ capDiffeomorph :=
  (contMDiff_iff_contDiff.1 capDiffeomorph.contMDiff).differentiable (by simp)

/-- The inverse of the diffeomorphism of the cap is differentiable. -/
theorem differentiable_capDiffeomorph_symm : Differentiable ℝ capDiffeomorph.symm :=
  (contMDiff_iff_contDiff.1 capDiffeomorph.symm.contMDiff).differentiable (by simp)

/-- The derivative of the inverse undoes the derivative of the diffeomorphism of the cap. -/
theorem fderiv_capDiffeomorph_symm_apply (p v : Fin 1 → ℂ) :
    fderiv ℝ capDiffeomorph.symm (capDiffeomorph p) (fderiv ℝ capDiffeomorph p v) = v := by
  have h := fderiv_comp p (differentiable_capDiffeomorph_symm (capDiffeomorph p))
    (differentiable_capDiffeomorph p)
  have h2 : (capDiffeomorph.symm ∘ capDiffeomorph : (Fin 1 → ℂ) → Fin 1 → ℂ) = id :=
    funext capDiffeomorph.symm_apply_apply
  rw [h2, fderiv_id] at h
  exact (congrArg (fun L : (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ) => L v) h).symm

/-- At the image of a point `p`, the structure of the cap is multiplication by `i` at `p`,
carried by the derivative of the diffeomorphism. -/
theorem capStructure_capDiffeomorph (s : ℝ) (p v : Fin 1 → ℂ) :
    capStructure s (capDiffeomorph p) (fderiv ℝ capDiffeomorph p v) =
      fderiv ℝ capDiffeomorph p (I • v) := by
  unfold capStructure
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    fderiv_capDiffeomorph_symm_apply, capDiffeomorph.symm_apply_apply]
  rfl

/-- The diffeomorphism of the cap carries the standard complex structure to the structure of
the cap. -/
theorem intertwines_capStructure :
    ModuliTransport.Intertwines capDiffeomorph standardStructure capStructure := by
  intro s p v
  rw [mfderiv_eq_fderiv]
  exact (capStructure_capDiffeomorph s p v).symm

/-- The structure of the cap is a smooth path of almost complex structures. -/
theorem isAlmostComplexPath_capStructure :
    IsAlmostComplexPath 𝓘(ℝ, Fin 1 → ℂ) (X := Fin 1 → ℂ) capStructure :=
  (ModuliTransport.isAlmostComplexPath_iff intertwines_capStructure).2
    isAlmostComplexPath_standardStructure

/-! ### The classes of the cap and their Maslov indices -/

/-- The torus of the line of imaginary part `1 / 2` in the model `ℂ^1` of the first symmetric
product of the plane. -/
abbrev chordTorus : Set (Fin 1 → ℂ) :=
  torus.model (fun p : Fin 1 → ℂ => p) (fun _ => {w : ℂ | w.im = 1 / 2})

/-- The line of imaginary part `1 / 2` and the unit circle without `-i`, as tori in the first
symmetric product of the plane, meet in the two corners of the cap. -/
theorem chordTorus_inter_puncturedCircleTorus :
    chordTorus ∩ puncturedCircleTorus = {fun _ => capLeft, fun _ => capRight} := by
  rw [chordTorus, puncturedCircleTorus, torus_eq, torus_eq]
  ext p
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨h2, h1, -⟩
    have hc : Real.cos (π / 6) ^ 2 = 3 / 4 := by
      rw [Real.cos_pi_div_six, div_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    have h3 : ((p 0).re - Real.cos (π / 6)) * ((p 0).re + Real.cos (π / 6)) = 0 := by
      have := Complex.sq_norm (p 0)
      rw [h1, normSq_apply, h2] at this
      nlinarith
    rcases mul_eq_zero.1 h3 with h | h
    · right
      funext k
      rw [Subsingleton.elim k 0]
      exact Complex.ext (by rw [re_capRight]; linarith) (by rw [im_capRight, h2])
    · left
      funext k
      rw [Subsingleton.elim k 0]
      exact Complex.ext (by rw [re_capLeft]; linarith) (by rw [im_capLeft, h2])
  · rintro (rfl | rfl)
    · exact ⟨im_capLeft, capLeft_mem⟩
    · exact ⟨im_capRight, capRight_mem⟩

/-- Every class of Whitney disks from the left corner of the cap to the right one has Maslov
index one, and no other Maslov index. -/
theorem hasClassMaslovIndex_cap_iff
    (φ : WhitneyClass chordTorus puncturedCircleTorus (fun _ => capLeft) (fun _ => capRight))
    (μ : ℤ) :
    HasClassMaslovIndex (fun p : Fin 1 → ℂ => p) (fun _ => {w : ℂ | w.im = 1 / 2})
      (fun _ => {w : ℂ | ‖w‖ = 1 ∧ w ≠ -I}) φ μ ↔ μ = 1 := by
  constructor
  · rintro ⟨U, h, -, hμ⟩
    exact (hasMaslovIndex_cap_iff_one_of_isWhitneyDisk h).1 hμ
  · rintro rfl
    induction φ using Quot.ind with
    | _ uh =>
      obtain ⟨U, h⟩ := uh
      exact ⟨U, h, rfl, (hasMaslovIndex_cap_iff_one_of_isWhitneyDisk h).2 rfl⟩

/-- Every class of Whitney disks from the right corner of the cap to the left one has Maslov
index minus one, and no other Maslov index. -/
theorem hasClassMaslovIndex_cap_reversed_iff
    (φ : WhitneyClass chordTorus puncturedCircleTorus (fun _ => capRight) (fun _ => capLeft))
    (μ : ℤ) :
    HasClassMaslovIndex (fun p : Fin 1 → ℂ => p) (fun _ => {w : ℂ | w.im = 1 / 2})
      (fun _ => {w : ℂ | ‖w‖ = 1 ∧ w ≠ -I}) φ μ ↔ μ = -1 := by
  constructor
  · rintro ⟨U, h, -, hμ⟩
    exact (hasMaslovIndex_cap_iff_neg_one_of_isWhitneyDisk h).1 hμ
  · rintro rfl
    induction φ using Quot.ind with
    | _ uh =>
      obtain ⟨U, h⟩ := uh
      exact ⟨U, h, rfl, (hasMaslovIndex_cap_iff_neg_one_of_isWhitneyDisk h).2 rfl⟩

/-- In the model, every Whitney disk from a point to itself, between the line of imaginary part
`1 / 2` and the unit circle without `-i`, has Maslov index zero, and no other Maslov index. -/
theorem hasMaslovIndex_cap_iff_zero_of_isWhitneyDisk {x : ℂ}
    {U : C(closedBall (0 : ℂ) 1, Fin 1 → ℂ)}
    (hU : IsWhitneyDisk chordTorus puncturedCircleTorus (fun _ => x) (fun _ => x) U) {μ : ℤ} :
    HasMaslovIndex (fun p : Fin 1 → ℂ => p) (fun _ => {w : ℂ | w.im = 1 / 2})
        (fun _ => {w : ℂ | ‖w‖ = 1 ∧ w ≠ -I}) (fun _ => x) (fun _ => x) U μ ↔ μ = 0 := by
  rw [← planeDisk_eval U] at hU ⊢
  have hu := isWhitneyDisk_planeDisk_iff.1 hU
  have key : ∀ Θ₀ : ℝ, (∀ Θ, IsCornerAngle (fun p : Fin 1 → ℂ => p)
      (fun _ => {w : ℂ | w.im = 1 / 2}) (fun _ => {w : ℂ | ‖w‖ = 1 ∧ w ≠ -I}) (fun _ => x) Θ ↔
        Θ = Θ₀) → (HasMaslovIndex (fun p : Fin 1 → ℂ => p) (fun _ => {w : ℂ | w.im = 1 / 2})
        (fun _ => {w : ℂ | ‖w‖ = 1 ∧ w ≠ -I}) (fun _ => x) (fun _ => x)
        (planeDisk ⟨fun z => U z 0, by fun_prop⟩) μ ↔ μ = 0) := by
    intro Θ₀ hΘ
    rw [hasMaslovIndex_cap_iff hu hΘ hΘ, sub_self, sub_self, add_zero]
    constructor
    · intro h
      exact_mod_cast (mul_eq_zero.1 h).resolve_left Real.pi_ne_zero
    · rintro rfl
      simp
  rcases (eq_capLeft_or_eq_capRight_of_isWhitneyDisk hu).1 with rfl | rfl
  · exact key _ fun Θ => isCornerAngle_cap_left_iff
  · exact key _ fun Θ => isCornerAngle_cap_right_iff

/-- Every class of Whitney disks from a point to itself, between the line of imaginary part
`1 / 2` and the unit circle without `-i`, has Maslov index zero, and no other Maslov index. -/
theorem hasClassMaslovIndex_cap_same_iff (x : ℂ)
    (φ : WhitneyClass chordTorus puncturedCircleTorus (fun _ => x) (fun _ => x)) (μ : ℤ) :
    HasClassMaslovIndex (fun p : Fin 1 → ℂ => p) (fun _ => {w : ℂ | w.im = 1 / 2})
      (fun _ => {w : ℂ | ‖w‖ = 1 ∧ w ≠ -I}) φ μ ↔ μ = 0 := by
  constructor
  · rintro ⟨U, h, -, hμ⟩
    exact (hasMaslovIndex_cap_iff_zero_of_isWhitneyDisk h).1 hμ
  · rintro rfl
    induction φ using Quot.ind with
    | _ uh =>
      obtain ⟨U, h⟩ := uh
      exact ⟨U, h, rfl, (hasMaslovIndex_cap_iff_zero_of_isWhitneyDisk h).2 rfl⟩

/-- The bijection, given by the diffeomorphism of the cap, from the classes of Whitney disks
between the real axis and the punctured circle, from `x` to `y`, to the classes of Whitney
disks between the line of imaginary part `1 / 2` and the punctured circle, from the image of
`x` to the image of `y`. -/
def capClassEquiv {x y x' y' : Fin 1 → ℂ} (hx : capDiffeomorph x = x')
    (hy : capDiffeomorph y = y') :
    WhitneyClass realAxisTorus puncturedCircleTorus x y ≃
      WhitneyClass chordTorus puncturedCircleTorus x' y' :=
  whitneyClassEquiv capDiffeomorph.toHomeomorph mapsTo_capDiffeomorph_line
    mapsTo_capDiffeomorph_circle mapsTo_capDiffeomorph_symm_line
    mapsTo_capDiffeomorph_symm_circle hx hy

/-- The class of the cap: the class of the image of the bigon under the diffeomorphism of the
cap, a disk that sweeps the cap from its left corner to its right corner. -/
def capClass :
    WhitneyClass chordTorus puncturedCircleTorus (fun _ => capLeft) (fun _ => capRight) :=
  capClassEquiv capDiffeomorph_neg_one capDiffeomorph_one bigonClass

/-! ### The count -/

/-- The count of the disks of the cap for the structure of the cap is the count of the disks
of the bigon for the standard complex structure. -/
theorem diskCount_cap
    (P : WhitneyClass chordTorus puncturedCircleTorus (fun _ => capLeft) (fun _ => capRight) →
      Prop) :
    diskCount (fun p : Fin 1 → ℂ => p) (fun _ => {w : ℂ | w.im = 1 / 2})
        (fun _ => {w : ℂ | ‖w‖ = 1 ∧ w ≠ -I}) capStructure (fun _ => capLeft)
        (fun _ => capRight) P =
      diskCount (fun p : Fin 1 → ℂ => p) (fun _ => {w : ℂ | w.im = 0})
        (fun _ => {w : ℂ | ‖w‖ = 1 ∧ w ≠ -I}) standardStructure (fun _ => -1) (fun _ => 1)
        fun φ => P (capClassEquiv capDiffeomorph_neg_one capDiffeomorph_one φ) :=
  diskCount_comp capDiffeomorph mapsTo_capDiffeomorph_line mapsTo_capDiffeomorph_circle
    mapsTo_capDiffeomorph_symm_line mapsTo_capDiffeomorph_symm_circle intertwines_capStructure
    capDiffeomorph_neg_one capDiffeomorph_one
    (fun φ => by rw [hasClassMaslovIndex_cap_iff, hasClassMaslovIndex_bigon_iff]) P

/-- The cap is counted once: for the structure of the cap, the number of holomorphic disks from
the left corner to the right one in the classes of Maslov index one that satisfy `P` is one
when the class of the cap satisfies `P`. -/
theorem diskCount_cap_of_pos
    {P : WhitneyClass chordTorus puncturedCircleTorus (fun _ => capLeft) (fun _ => capRight) →
      Prop} (hP : P capClass) :
    diskCount (fun p : Fin 1 → ℂ => p) (fun _ => {w : ℂ | w.im = 1 / 2})
      (fun _ => {w : ℂ | ‖w‖ = 1 ∧ w ≠ -I}) capStructure (fun _ => capLeft)
      (fun _ => capRight) P = 1 := by
  rw [diskCount_cap]
  exact diskCount_bigon_of_pos
    (P := fun φ => P (capClassEquiv capDiffeomorph_neg_one capDiffeomorph_one φ)) hP

/-- When the class of the cap does not satisfy `P`, no disk from the left corner to the right
one is counted. -/
theorem diskCount_cap_of_neg
    {P : WhitneyClass chordTorus puncturedCircleTorus (fun _ => capLeft) (fun _ => capRight) →
      Prop} (hP : ¬ P capClass) :
    diskCount (fun p : Fin 1 → ℂ => p) (fun _ => {w : ℂ | w.im = 1 / 2})
      (fun _ => {w : ℂ | ‖w‖ = 1 ∧ w ≠ -I}) capStructure (fun _ => capLeft)
      (fun _ => capRight) P = 0 := by
  rw [diskCount_cap]
  exact diskCount_bigon_of_neg
    (P := fun φ => P (capClassEquiv capDiffeomorph_neg_one capDiffeomorph_one φ)) hP

/-- No disk from the right corner of the cap to the left one is counted: these classes have
Maslov index minus one. -/
theorem diskCount_cap_reversed
    (J : ℝ → (Fin 1 → ℂ) → ((Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)))
    (P : WhitneyClass chordTorus puncturedCircleTorus (fun _ => capRight) (fun _ => capLeft) →
      Prop) :
    diskCount (fun p : Fin 1 → ℂ => p) (fun _ => {w : ℂ | w.im = 1 / 2})
      (fun _ => {w : ℂ | ‖w‖ = 1 ∧ w ≠ -I}) J (fun _ => capRight) (fun _ => capLeft) P = 0 := by
  unfold diskCount
  refine finsum_eq_zero_of_forall_eq_zero fun φ => ?_
  rw [if_neg]
  rintro ⟨h, -⟩
  have := (hasClassMaslovIndex_cap_reversed_iff φ 1).1 h
  omega

/-- No disk from a point to itself is counted: these classes have Maslov index zero. -/
theorem diskCount_cap_same (J : ℝ → (Fin 1 → ℂ) → ((Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ))) (x : ℂ)
    (P : WhitneyClass chordTorus puncturedCircleTorus (fun _ => x) (fun _ => x) → Prop) :
    diskCount (fun p : Fin 1 → ℂ => p) (fun _ => {w : ℂ | w.im = 1 / 2})
      (fun _ => {w : ℂ | ‖w‖ = 1 ∧ w ≠ -I}) J (fun _ => x) (fun _ => x) P = 0 := by
  unfold diskCount
  refine finsum_eq_zero_of_forall_eq_zero fun φ => ?_
  rw [if_neg]
  rintro ⟨h, -⟩
  exact one_ne_zero ((hasClassMaslovIndex_cap_same_iff x φ 1).1 h)

/-! ### The correspondence between the bigon and the cap -/

/-- Every class of Whitney disks from `1` to `-1` between the real axis and the unit circle
without `-i` has Maslov index minus one, and no other Maslov index. -/
theorem hasClassMaslovIndex_bigon_reversed_iff
    (φ : WhitneyClass realAxisTorus puncturedCircleTorus (fun _ => 1) (fun _ => -1)) (μ : ℤ) :
    HasClassMaslovIndex (fun p : Fin 1 → ℂ => p) (fun _ => {w : ℂ | w.im = 0})
      (fun _ => {w : ℂ | ‖w‖ = 1 ∧ w ≠ -I}) φ μ ↔ μ = -1 := by
  constructor
  · rintro ⟨U, h, -, hμ⟩
    exact (hasMaslovIndex_iff_neg_one_of_isWhitneyDisk h).1 hμ
  · rintro rfl
    induction φ using Quot.ind with
    | _ uh =>
      obtain ⟨U, h⟩ := uh
      exact ⟨U, h, rfl, (hasMaslovIndex_iff_neg_one_of_isWhitneyDisk h).2 rfl⟩

/-- The bijection, given by the diffeomorphism of the cap, between the generators of the bigon
and the generators of the cap. -/
def capGeneratorEquiv :
    ↥(realAxisTorus ∩ puncturedCircleTorus) ≃ ↥(chordTorus ∩ puncturedCircleTorus) :=
  capDiffeomorph.toEquiv.subtypeEquiv fun x =>
    ⟨fun h => ⟨mapsTo_capDiffeomorph_line h.1, mapsTo_capDiffeomorph_circle h.2⟩, fun h => by
      have h1 := mapsTo_capDiffeomorph_symm_line h.1
      have h2 := mapsTo_capDiffeomorph_symm_circle h.2
      have e : capDiffeomorph.symm (capDiffeomorph.toEquiv x) = x :=
        capDiffeomorph.symm_apply_apply x
      rw [e] at h1 h2
      exact ⟨h1, h2⟩⟩

/-- The bijection of the generators is the diffeomorphism of the plane on the points. -/
@[simp]
theorem coe_capGeneratorEquiv (x : ↥(realAxisTorus ∩ puncturedCircleTorus)) :
    (capGeneratorEquiv x : Fin 1 → ℂ) = capDiffeomorph x :=
  rfl

/-- The generator `-1` of the bigon goes to the left corner of the cap. -/
theorem coe_capGeneratorEquiv_genMinus :
    (capGeneratorEquiv genMinus : Fin 1 → ℂ) = fun _ => capLeft :=
  capDiffeomorph_neg_one

/-- The generator `1` of the bigon goes to the right corner of the cap. -/
theorem coe_capGeneratorEquiv_genPlus :
    (capGeneratorEquiv genPlus : Fin 1 → ℂ) = fun _ => capRight :=
  capDiffeomorph_one

/-- A description of the Maslov indices of the classes between two corners of the cap holds
for the classes between two points that are equal to these corners. -/
private theorem hasClassMaslovIndex_cap_iff_of_eq {x' y' : Fin 1 → ℂ} {c c' : ℂ}
    (hx : x' = fun _ => c) (hy : y' = fun _ => c') {k : ℤ}
    (H : ∀ (φ : WhitneyClass chordTorus puncturedCircleTorus (fun _ => c) (fun _ => c'))
      (μ : ℤ), HasClassMaslovIndex (fun p : Fin 1 → ℂ => p) (fun _ => {w : ℂ | w.im = 1 / 2})
        (fun _ => {w : ℂ | ‖w‖ = 1 ∧ w ≠ -I}) φ μ ↔ μ = k)
    (φ : WhitneyClass chordTorus puncturedCircleTorus x' y') (μ : ℤ) :
    HasClassMaslovIndex (fun p : Fin 1 → ℂ => p) (fun _ => {w : ℂ | w.im = 1 / 2})
      (fun _ => {w : ℂ | ‖w‖ = 1 ∧ w ≠ -I}) φ μ ↔ μ = k := by
  subst hx hy
  exact H φ μ

/-- The diffeomorphism of the cap matches the disks of the bigon, for the standard complex
structure, with the disks of the cap, for the structure of the cap: corresponding classes have
the same Maslov indices, one from the left generator to the right one, minus one backwards and
zero from a generator to itself, and the same number of holomorphic disks. -/
theorem matchesDisks_cap :
    ComplexTransport.MatchesDisks (g := capGeneratorEquiv)
      (fun x y => capClassEquiv (x := x) (y := y) rfl rfl) standardStructure capStructure := by
  intro x y φ
  refine ⟨fun μ => ?_, ncard_unparametrizedModuli_whitneyClassEquiv capDiffeomorph
    mapsTo_capDiffeomorph_line mapsTo_capDiffeomorph_circle mapsTo_capDiffeomorph_symm_line
    mapsTo_capDiffeomorph_symm_circle intertwines_capStructure rfl rfl φ⟩
  rcases eq_genMinus_or_eq_genPlus x with rfl | rfl <;>
    rcases eq_genMinus_or_eq_genPlus y with rfl | rfl
  · exact (hasClassMaslovIndex_cap_iff_of_eq capDiffeomorph_neg_one capDiffeomorph_neg_one
      (hasClassMaslovIndex_cap_same_iff capLeft) _ μ).trans
      (hasClassMaslovIndex_same_iff (-1) φ μ).symm
  · exact (hasClassMaslovIndex_cap_iff_of_eq capDiffeomorph_neg_one capDiffeomorph_one
      hasClassMaslovIndex_cap_iff _ μ).trans (hasClassMaslovIndex_bigon_iff φ μ).symm
  · exact (hasClassMaslovIndex_cap_iff_of_eq capDiffeomorph_one capDiffeomorph_neg_one
      hasClassMaslovIndex_cap_reversed_iff _ μ).trans
      (hasClassMaslovIndex_bigon_reversed_iff φ μ).symm
  · exact (hasClassMaslovIndex_cap_iff_of_eq capDiffeomorph_one capDiffeomorph_one
      (hasClassMaslovIndex_cap_same_iff capRight) _ μ).trans
      (hasClassMaslovIndex_same_iff 1 φ μ).symm

/-- The diffeomorphism of the cap matches the multiplicities of the classes of the bigon at a
point with the multiplicities of the classes of the cap at the image of the point: the
diffeomorphism preserves the orientation of the plane. -/
theorem matchesMultiplicity_cap (p : ℂ) :
    ComplexTransport.MatchesMultiplicity (g := capGeneratorEquiv)
      (fun x y => capClassEquiv (x := x) (y := y) rfl rfl) p (capFun p) :=
  fun _ _ φ n => hasClassMultiplicity_whitneyClassEquiv_iff capDiffeomorph
    mapsTo_capDiffeomorph_line mapsTo_capDiffeomorph_circle mapsTo_capDiffeomorph_symm_line
    mapsTo_capDiffeomorph_symm_circle rfl rfl (hasMultiplicity_capDiffeomorph_comp_iff p) φ n

end PlaneModel

end HeegaardFloer
