/-
The signs of discs that are given on the open half plane.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.DirectionRule
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.Images
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.SolutionSpace

/-!
# Signs of discs, given on the open half plane

The linearised equation of a regular disc has a sign when it is oriented by a basis of its
solutions.  Discs and solutions are known on the open half plane, and the sign is continuous there,
so it is constant along paths of discs with continuous bases.

## Main definitions

* `KnotContact.FramedTarget.HasDiscSigns`: the signs exist, are unique and continuous.
* `KnotContact.FramedTarget.HasVelocitySign`: the sign of a map of the open half plane, oriented by
  velocities along it.

## Main results

* `KnotContact.FramedTarget.HasDiscSigns.hasVelocitySign_of_path`: the sign is constant along paths.
* `KnotContact.FramedTarget.HasDiscSigns.hasVelocitySign_of_det`: it changes with the determinant.
-/

open Filter Topology UpperHalfPlane

noncomputable section

namespace KnotContact

variable {T : FramedTarget} {L : Set Phase} {c : ℂ → Phase} {k : ℕ} {e : Fin k → ℂ → Phase}
  {r : Vec} {top : EndOperator} {E : Fin k → EndOperator} {N : ℕ}

namespace FramedTarget

variable (T L c e r top E N) in
/-- The linearised equations of the discs with given ends have signs when they are oriented by `N`
independent solutions.  The signs change with the determinant of the solutions, and are constant
when discs and solutions converge on the open half plane. -/
structure HasDiscSigns : Prop where
  existsUnique : ∀ {x u}, IsDisc L T.acs x u c e → ∀ {v : Fin N → ℂ → Vec},
    (∀ i, T.IsSolution x u r (v i)) → LinearIndependent ℝ v → ∃! σ : ℤˣ, T.HasSign x u r v top E σ
  of_det : ∀ {x u}, IsDisc L T.acs x u c e → ∀ {v : Fin N → ℂ → Vec},
    (∀ i, T.IsSolution x u r (v i)) → ∀ {σ τ : ℤˣ}, T.HasSign x u r v top E σ →
      ∀ {A : Matrix (Fin N) (Fin N) ℝ}, 0 < ((τ : ℤ) : ℝ) * A.det →
        T.HasSign x u r (fun i => ∑ j, A i j • v j) top E (τ * σ)
  eventually : ∀ {x u} (hu : IsDisc L T.acs x u c e) {V : Fin N → ℂ → Phase} {σ : ℤˣ},
    (∀ i, T.IsSolution x u r (T.field x u (V i))) →
      T.HasSign x u r (fun i => T.field x u (V i)) top E σ →
        ∀ {ι : Type} {l : Filter ι} {x' : ι → Fin k → ℝ} {u' : ι → ℂ → Phase}
          {V' : ι → Fin N → ℂ → Phase} (hu' : ∀ j, IsDisc L T.acs (x' j) (u' j) c e),
          (∀ j i, T.IsSolution (x' j) (u' j) r (T.field (x' j) (u' j) (V' j i))) →
            Tendsto (fun j => (hu' j).halfMap) l (𝓝 hu.halfMap) →
              (∀ i, ∀ z : ℍ, Tendsto (fun j => V' j i z) l (𝓝 (V i z))) →
                ∀ᶠ j in l, T.HasSign (x' j) (u' j) r
                  (fun i => T.field (x' j) (u' j) (V' j i)) top E σ

/-- The velocities `V i` along the map `v` of the open half plane are solutions for a disc. -/
structure IsSolved (T : FramedTarget) (L : Set Phase) (c : ℂ → Phase) (e : Fin k → ℂ → Phase)
    (r : Vec) (v : HalfMap) (V : Fin N → ℍ → Phase) (x : Fin k → ℝ) (u : ℂ → Phase)
    (V' : Fin N → ℂ → Phase) : Prop where
  isDisc : IsDisc L T.acs x u c e
  halfMap_eq : isDisc.halfMap = v
  eq : ∀ i, ∀ z : ℍ, V' i z = V i z
  isSolution : ∀ i, T.IsSolution x u r (T.field x u (V' i))

/-- The sign of a disc, given on the open half plane, for velocities given there. -/
def HasVelocitySign (T : FramedTarget) (L : Set Phase) (c : ℂ → Phase) (e : Fin k → ℂ → Phase)
    (r : Vec) (top : EndOperator) (E : Fin k → EndOperator) (v : HalfMap) (V : Fin N → ℍ → Phase)
    (σ : ℤˣ) : Prop :=
  ∃ x u V', T.IsSolved L c e r v V x u V' ∧ T.HasSign x u r (fun i => T.field x u (V' i)) top E σ

/-- The velocities of combinations in the complex frame. -/
theorem field_sum (x : Fin k → ℝ) (u : ℂ → Phase) {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (V : ι → ℂ → Phase) : T.field x u (∑ i ∈ s, a i • V i) = ∑ i ∈ s, a i • T.field x u (V i) := by
  funext z
  simp only [field, Finset.sum_apply, Pi.smul_apply]
  split_ifs
  · simp
  · simp

variable {v : HalfMap} {V : Fin N → ℍ → Phase} {σ σ' : ℤˣ} {x : Fin k → ℝ} {u : ℂ → Phase}
  {V' : Fin N → ℂ → Phase}

/-- A point of the half plane is off the punctures. -/
theorem coe_mem_puncturedHalf (x : Fin k → ℝ) (z : ℍ) : (z : ℂ) ∈ puncturedHalf x :=
  ⟨z.im_pos.le, fun i hi => z.im_pos.ne' (by rw [← coe_im, hi, Complex.ofReal_im])⟩

/-- The velocity is known from its values in the complex frame. -/
theorem IsComplex.frame_field (hT : T.IsComplex) (hu : IsDisc L T.acs x u c e) (V : ℂ → Phase)
    (z : ℍ) : T.frame (u z) (T.field x u V z) = V z := by
  have h := coe_mem_puncturedHalf x z
  rw [field, if_pos h, (hT.isInvertible (hu.fibre_ne_zero _ h)).self_apply_inverse]

/-- Velocities that are independent on the open half plane are so in the complex frame. -/
theorem IsSolved.linearIndependent (hT : T.IsComplex) (h : T.IsSolved L c e r v V x u V')
    (hV : LinearIndependent ℝ V) : LinearIndependent ℝ fun i => T.field x u (V' i) := by
  let Λ : (ℂ → Vec) →ₗ[ℝ] ℍ → Phase :=
    { toFun := fun ξ z => T.frame (u z) (ξ z)
      map_add' := fun ξ η => funext fun z => map_add _ _ _
      map_smul' := fun a ξ => funext fun z => map_smul (T.frame (u z)) a (ξ z) }
  refine LinearIndependent.of_comp Λ ?_
  convert hV using 1
  exact funext₂ fun i z => (hT.frame_field h.isDisc _ z).trans (h.eq i z)

namespace HasDiscSigns

variable (H : T.HasDiscSigns L c e r top E N)

include H

/-- The sign is known on the open half plane. -/
theorem hasSign (h : T.HasVelocitySign L c e r top E v V σ) (h' : T.IsSolved L c e r v V x u V') :
    T.HasSign x u r (fun i => T.field x u (V' i)) top E σ := by
  obtain ⟨x₁, u₁, V₁, h₁, hσ⟩ := h
  refine eventually_pure.1 (H.eventually h₁.isDisc h₁.isSolution hσ (l := pure ())
    (x' := fun _ => x) (u' := fun _ => u) (V' := fun _ => V') (fun _ => h'.isDisc)
    (fun _ => h'.isSolution) ?_ fun i z => ?_)
  · rw [h₁.halfMap_eq, h'.halfMap_eq]
    exact tendsto_const_nhds
  · rw [h₁.eq, h'.eq]
    exact tendsto_const_nhds

/-- A disc has at most one sign. -/
theorem sign_eq (h : T.HasVelocitySign L c e r top E v V σ)
    (h' : T.HasVelocitySign L c e r top E v V σ') : σ = σ' := by
  obtain ⟨x, u, V', h₁, hσ⟩ := h
  obtain ⟨Q, hQ⟩ := hσ.1
  exact (H.existsUnique h₁.isDisc h₁.isSolution hQ.linearIndependent).unique hσ (H.hasSign h' h₁)

/-- Independent solutions orient a disc. -/
theorem exists_hasVelocitySign (hT : T.IsComplex) (h : T.IsSolved L c e r v V x u V')
    (hV : LinearIndependent ℝ V) : ∃ σ, T.HasVelocitySign L c e r top E v V σ := by
  obtain ⟨σ, hσ, -⟩ := H.existsUnique h.isDisc h.isSolution (h.linearIndependent hT hV)
  exact ⟨σ, x, u, V', h, hσ⟩

/-- The sign is constant when the discs and the velocities converge. -/
theorem eventually_hasVelocitySign (h : T.HasVelocitySign L c e r top E v V σ) {ι : Type}
    {l : Filter ι} {w : ι → HalfMap} {W : ι → Fin N → ℍ → Phase}
    (hw : ∀ j, ∃ x u V', T.IsSolved L c e r (w j) (W j) x u V') (hlim : Tendsto w l (𝓝 v))
    (hlimV : ∀ i z, Tendsto (fun j => W j i z) l (𝓝 (V i z))) :
    ∀ᶠ j in l, T.HasVelocitySign L c e r top E (w j) (W j) σ := by
  obtain ⟨x, u, V', h₁, hσ⟩ := h
  choose x' u' W' h' using hw
  refine (H.eventually h₁.isDisc h₁.isSolution hσ (fun j => (h' j).isDisc)
    (fun j => (h' j).isSolution) ?_ fun i z => ?_).mono fun j hj => ⟨_, _, _, h' j, hj⟩
  · rw [h₁.halfMap_eq]
    exact hlim.congr fun j => (h' j).halfMap_eq.symm
  · rw [h₁.eq]
    exact (hlimV i z).congr fun j => ((h' j).eq i z).symm

/-- **The sign is constant along paths** of discs with continuous independent solutions. -/
theorem hasVelocitySign_of_path (hT : T.IsComplex) {X : Type} [TopologicalSpace X]
    [PreconnectedSpace X] {w : X → HalfMap} {W : X → Fin N → ℍ → Phase}
    (hw : ∀ q, ∃ x u V', T.IsSolved L c e r (w q) (W q) x u V') (hwc : Continuous w)
    (hWc : ∀ i z, Continuous fun q => W q i z) (hW : ∀ q, LinearIndependent ℝ (W q)) {q q' : X}
    (h : T.HasVelocitySign L c e r top E (w q) (W q) σ) :
    T.HasVelocitySign L c e r top E (w q') (W q') σ := by
  have h1 (q : X) : ∃ σ, T.HasVelocitySign L c e r top E (w q) (W q) σ := by
    obtain ⟨x, u, V', h⟩ := hw q
    exact H.exists_hasVelocitySign hT h (hW q)
  choose s hs using h1
  have h2 : IsLocallyConstant s := (IsLocallyConstant.iff_eventually_eq s).2 fun q =>
    (H.eventually_hasVelocitySign (hs q) hw hwc.continuousAt
      fun i z => (hWc i z).continuousAt).mono fun q' hq' => H.sign_eq (hs q') hq'
  rw [H.sign_eq h (hs q), h2.apply_eq_of_preconnectedSpace q q']
  exact hs q'

/-- The sign changes with the determinant of the velocities. -/
theorem hasVelocitySign_of_det (hT : T.IsComplex) (h : T.HasVelocitySign L c e r top E v V σ)
    {τ : ℤˣ} {A : Matrix (Fin N) (Fin N) ℝ} (hA : 0 < ((τ : ℤ) : ℝ) * A.det) :
    T.HasVelocitySign L c e r top E v (fun i => ∑ j, A i j • V j) (τ * σ) := by
  obtain ⟨x, u, V', h₁, hσ⟩ := h
  refine ⟨x, u, fun i => ∑ j, A i j • V' j, ⟨h₁.isDisc, h₁.halfMap_eq, fun i z => ?_, fun i => ?_⟩,
    ?_⟩
  · simp [h₁.eq]
  · rw [field_sum]
    exact IsSolution.sum (h₁.isDisc.contDiffOn_endVariation hT) h₁.isSolution _
  · simp only [field_sum]
    exact H.of_det h₁.isDisc h₁.isSolution hσ hA

end HasDiscSigns

end FramedTarget

end KnotContact

end
