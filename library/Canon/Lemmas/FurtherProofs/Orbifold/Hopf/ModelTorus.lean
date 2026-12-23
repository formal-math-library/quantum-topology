/-
The bundle of a model connection along a solid torus.
-/
import Canon.Lemmas.Manifold.EquationPull
import Canon.Lemmas.FurtherProofs.Orbifold.Hopf.ConeOrientation
import Canon.Lemmas.FurtherProofs.Orbifold.Hopf.ModelFrames
import Canon.Lemmas.FurtherProofs.Orbifold.Hopf.Parts
import Canon.Lemmas.FurtherProofs.Orbifold.Hopf.Product
import Canon.Lemmas.FurtherProofs.Orbifold.Hopf.SolidTorus
import Canon.Lemmas.FurtherProofs.Orbifold.Hopf.Swap
import Canon.Lemmas.FurtherProofs.SingularForms.SphereSections

/-!
# The bundle of a model connection along a solid torus

Round a component of a link the two complex numbers which describe the link and its arc are, up
to squares, the coordinates of a solid torus.  There the bundle of the model connection is that of
these coordinates.

## Main result

* `FurtherProofs.Orbifold.IsSphere.exists_isHopfAlong`
-/

open scoped Manifold ContDiff Topology Quaternion
open Set Manifold SingularInstanton Metric Function TopologicalSpace

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {n : ℕ} {Γ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {A : Form}
  {ζ : SimpleFunction} {Φ : ℍ[ℝ] → ℂ × ℂ} {Ψ : Circle × ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
  {V : Set (Circle × ℂ)}

/-- A part of the solid torus in the 3-sphere as an orbifold. -/
private theorem exists_torus (hΨ : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ Ψ)
    (hΨi : Injective Ψ) (hV : IsOpen V) :
    ∃ j : OpenPartialHomeomorph (Circle × ℂ) (ConeSphere ζ), j.source = V ∧
      (∀ x, coneSphereDiffeomorph ζ (j x) = Ψ x) ∧
      ContMDiffOn ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ j j.source ∧
      ContMDiffOn (𝓡 3) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ j.symm j.target := by
  let Θ := coneSphereDiffeomorph ζ
  have h1 : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ (Θ.symm ∘ Ψ) := fun x =>
    (hΨ x).comp _ _ (Θ.symm.isLocalDiffeomorph _)
  let j := ((h1.isLocalHomeomorph.isOpenEmbedding_of_injective
    (Θ.symm.injective.comp hΨi)).toOpenPartialHomeomorph).restrOpen V hV
  exact ⟨j, univ_inter V, fun x => Θ.apply_symm_apply (Ψ x), h1.contMDiff.contMDiffOn,
    contMDiffOn_symm_of_isLocalDiffeomorphAt fun x _ => h1 x⟩

/-- **Along a solid torus** the bundle of a model connection is that of the two coordinates.  Up to
squares they are the two numbers of the model connection, in any order, but the second one may be
turned once more. -/
theorem IsSphere.exists_isHopfAlong (hΨ : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ Ψ)
    (hΨi : Injective Ψ) (hV : IsOpen V) (hζ : ∀ x ∈ V, IsConformalAt ((𝓡 1).prod 𝓘(ℝ, ℂ))
      (fun y => ζ.toFun (toQuaternion (Ψ y))) Prod.snd x)
    {S R : Gram} {T : MetricFrame (𝓡 3) (ConeSphere ζ) 3} {F : QuaternionBundle T}
    (hF : IsSphere Γ.complement S A R F fun x => x.1) (hΦ : ContDiff ℝ ∞ Φ)
    (hA : ∀ a, ∀ x ∈ V, A a (toQuaternion (Ψ x)) = pullModel Φ a (toQuaternion (Ψ x)))
    (hc : ∀ x ∈ V, toQuaternion (Ψ x) ∈ Γ.complement → x.2 ≠ 0 ∧ Φ (toQuaternion (Ψ x)) ∈ twoCone)
    {σ : ℂ × ℂ → ℂ × ℂ} (hσ : σ = id ∨ σ = Prod.swap) {s : Circle × ℂ → ℂ × ℂ}
    (hs : ContinuousOn s {x | x.2 ≠ 0}) {k : Fin 2} (hsΦ : ∀ x ∈ V, x.2 ≠ 0 →
      ((s x).1 ^ 2 * x.1, (s x).2 ^ 2 * ((x.1 : ℂ) ^ (k : ℕ) * x.2)) = σ (Φ (toQuaternion (Ψ x)))) :
    ∃ j : OpenPartialHomeomorph (Circle × ℂ) (ConeSphere ζ), j.source = V ∧
      (∀ x, coneSphereDiffeomorph ζ (j x) = Ψ x) ∧
      ∀ o : Manifold.Orientation ((𝓡 1).prod 𝓘(ℝ, ℂ)) (Circle × ℂ),
        o.Preserves (sphereOrientation 3) Ψ →
          F.IsHopfAlong o (fun x => (x.2, (x.1 : ℂ))) j := by
  have : CompactSpace (Cover (𝓡 3) (ConeSphere ζ)) := inferInstanceAs (CompactSpace (DoubleCover ζ))
  have : T2Space (Cover (𝓡 3) (ConeSphere ζ)) := inferInstanceAs (T2Space (DoubleCover ζ))
  obtain ⟨j, hjs, hjΨ, hj, hj'⟩ := exists_torus (ζ := ζ) hΨ hΨi hV
  let O : Opens (ConeSphere ζ) := ⟨j.target, j.open_target⟩
  let c (x : O) : Circle × ℂ := j.symm x.1
  have hc' : ContMDiff (𝓡 3) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ c := fun x =>
    (hj'.contMDiffAt (j.open_target.mem_nhds x.2)).comp x contMDiff_subtype_val.contMDiffAt
  have hcV (x : O) : c x ∈ V := hjs ▸ j.map_target x.2
  have hcx (x : O) : toQuaternion (Ψ (c x)) = x.1.1 := by
    rw [← hjΨ, j.right_inv x.2, toQuaternion_coneSphereDiffeomorph]
  have hζ' (x : O) : ζ.toFun (toQuaternion (Ψ (c x))) = ζ.extension x.1.1 := by
    rw [hcx, ζ.extension_apply (mem_sphere_zero_iff_norm.1 x.1.2)]
  have hcoe : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞ fun y : Circle × ℂ => (y.1 : ℂ) :=
    contMDiff_coe_sphere.comp contMDiff_fst
  have h1 : IsHopfSpace (𝓡 3) fun x : ConeSphere ζ => ((1 : ℂ), ζ.extension x.1) :=
    isHopfSpace_coneSphere (Ψ := fun x => (1, ζ.extension x))
      (contDiff_const.prodMk ζ.contDiff_extension) (fun x _ h => one_ne_zero (congrArg Prod.fst h))
        fun x hx => by simp [ζ.extension_apply hx]
  have h2 {f : Circle × ℂ → ℂ} (hf : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞ f)
      (hf0 : ∀ y, f y ≠ 0) : IsHopfSpace (𝓡 3) fun x : O => (((c x).1 : ℂ), f (c x) * (c x).2) := by
    refine (h1.onPart O).of_isConformalAt (fun x => .of_ne_zero (.of_forall (hcoe.comp hc'))
      (.of_forall contMDiff_const) (c x).1.coe_ne_zero one_ne_zero) fun x => ?_
    have h3 : IsConformalAt ((𝓡 1).prod 𝓘(ℝ, ℂ)) (fun y => f y * y.2) Prod.snd (c x) :=
      ⟨f, .of_forall hf, hf0 _, .inl (.of_forall fun y => rfl)⟩
    exact ((h3.trans (hζ _ (hcV x)).symm).comp hc').congr .rfl (.of_forall fun y => (hζ' y).symm)
  have h3 (m : ℕ) : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞ fun y : Circle × ℂ => (y.1 : ℂ) ^ m :=
    (contDiff_id.pow m).contMDiff.comp hcoe
  have h4 (m : ℕ) := h2 (h3 m) fun y => pow_ne_zero m y.1.coe_ne_zero
  have h5 (x : O) (hx : x.1.1 ∈ Γ.complement) : (c x).2 ≠ 0 ∧ Φ x.1.1 ∈ twoCone := by
    have h5 := hc _ (hcV x)
    rw [hcx] at h5
    exact h5 hx
  have hA' (x) (hx : x ∈ O) (_ : x.1 ∈ Γ.complement) (a) : A a x.1 = pullModel Φ a x.1 := by
    have h5 := hA a _ (hcV ⟨x, hx⟩)
    rwa [hcx] at h5
  have hs' (x : O) (hx : x.1.1 ∈ Γ.complement) : ContinuousAt (s ∘ c) x :=
    (hs.continuousAt ((isOpen_ne_fun continuous_snd continuous_const).mem_nhds (h5 x hx).1)).comp
      hc'.continuous.continuousAt
  have hsΦ' (x : O) (hx : x.1.1 ∈ Γ.complement) := hsΦ _ (hcV x) (h5 x hx).1
  simp only [hcx] at hsΦ'
  obtain ⟨U₁, hU₁⟩ : ∃ U, (F.onPart O).IsHopfBy
      (fun x => (((c x).1 : ℂ), ((c x).1 : ℂ) ^ (k : ℕ) * (c x).2)) U := by
    obtain rfl | rfl := hσ
    · exact hF.exists_isHopfBy_of_sq_mul O hΦ hA' (fun x hx hxΓ => (h5 ⟨x, hx⟩ hxΓ).2) (h4 k) hs'
        hsΦ'
    · obtain ⟨U₁, hU₁⟩ := hF.exists_isHopfBy_of_sq_mul O hΦ hA'
        (fun x hx hxΓ => (h5 ⟨x, hx⟩ hxΓ).2) (h4 k).swap (s := fun x => ((s ∘ c) x).swap)
          (fun x hx => continuous_swap.continuousAt.comp (hs' x hx)) fun x hx =>
            congrArg Prod.swap (hsΦ' x hx)
      exact ⟨_, hU₁.swap⟩
  obtain ⟨U₂, hU₂⟩ : ∃ U, (F.onPart O).IsHopfBy (fun x => (((c x).1 : ℂ), (c x).2)) U := by
    obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
    · exact ⟨U₁, by simpa using hU₁⟩
    · obtain ⟨U₂, hU₂⟩ := hU₁.exists_of_mul_snd (h4 1)
      refine hU₂.exists_of_sq_mul (s := fun x => (1, ((c x).1⁻¹ : Circle))) ?_ ?_ ?_
      · exact (contMDiff_const.prodMk_space ((hcoe.comp
          (((contMDiff_inv (𝓡 1) ∞).comp contMDiff_fst).prodMk contMDiff_snd)).comp
            hc')).comp (h4 0).contMDiff_proj
      · exact fun x => ⟨one_ne_zero, Circle.coe_ne_zero _⟩
      · intro x
        refine Prod.ext (by simp) ?_
        have h6 := (c x).1.coe_ne_zero
        simp
        field_simp
  obtain ⟨oX, hoX⟩ := exists_preserves_coneSphere ζ
  have hT : T.IsOver oX := MetricFrame.isOver_coneSphere hF.dense
    (fun _ hx => hF.isReading.det_pos hx) (fun _ i hy => hF.isReading.mfderiv_frame i hy) hoX
  refine ⟨j, hjs, hjΨ, fun o ho => hU₂.swap.isHopfAlong (by simpa using (h4 0).swap) hT
    (fun y _ => DoubleCover.contMDiff_proj.mdifferentiable (by simp) y) isHopfMap_solidTorus hj hj'
    (fun x hx => ⟨j.map_source hx, ?_⟩) (fun x _ => ?_) ?_ three_pos⟩
  · show ((j.symm (j x)).2, ((j.symm (j x)).1 : ℂ)) = _
    rw [j.left_inv hx]
  · have h4 := Orientation.PreservesAt.comp (f := Ψ) (hoX.diffeomorph_symm (Ψ x)) (ho x)
      ((coneSphereDiffeomorph ζ).symm.mdifferentiable (by simp) _)
        (hΨ.mdifferentiable (by simp) x)
    have h5 : (coneSphereDiffeomorph ζ).symm ∘ Ψ = j := funext fun y => by
      rw [Function.comp_apply, ← hjΨ, Diffeomorph.symm_apply_apply]
    exact h5 ▸ h4
  · simp

end FurtherProofs.Orbifold
