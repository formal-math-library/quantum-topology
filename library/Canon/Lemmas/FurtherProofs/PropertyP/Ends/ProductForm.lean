/-
Connections on a product end in the frame of the cylinder.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.SliceTerm
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.TurnedEnergy
import Canon.Lemmas.FurtherProofs.PropertyP.Index.ProductEnd

/-!
# Connections on a product end

A connection on a framed four-manifold with a product end, or a neck, is carried to the cylinder and
expressed in its frame, from which the frame of the manifold is turned by a rotation.

## Main definitions

* `FurtherProofs.PropertyP.productForm R j A`: the components in the frame of the cylinder.

## Main results

* `FurtherProofs.PropertyP.IsProductPart.turn_smul`: the rotation is invariant.
* `FurtherProofs.PropertyP.IsProductPart.isConnectionPath`: the slices are a path of connections.
* `FurtherProofs.PropertyP.IsProductPart.selfDualCurvature_productForm`: the self-dual curvature.
* `FurtherProofs.PropertyP.IsProductPart.energyDensity_productForm`,
  `FurtherProofs.PropertyP.IsProductPart.chargeDensity_productForm`: energy and charge.
-/

open scoped Manifold ContDiff Quaternion Topology Matrix
open Set Manifold
open InstantonFloer (cylinderFrame isLocalFrameOn_cylinderFrame)

noncomputable section

namespace FurtherProofs.PropertyP

/-- The components of the one-form `A` on a product end in the frame of the cylinder. -/
def productForm {M N : Type*} (R : N → Matrix (Fin 4) (Fin 4) ℝ) (j : ℝ × N → M)
    (A : Fin 4 → M → ℍ[ℝ]) (i : Fin 4) (p : ℝ × N) : ℍ[ℝ] :=
  ∑ k, R p.2 i k • A k (j p)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {G : Type*} [Group G] [MulAction G N] [MulAction G M]
  {f : Fin 3 → (y : N) → TangentSpace J y} {e : Fin 4 → (x : M) → TangentSpace I x} {S : Set ℝ}
  {τ : M → ℝ} {R : N → Matrix (Fin 4) (Fin 4) ℝ} {j : OpenPartialHomeomorph (ℝ × N) M} {p : ℝ × N}
  {A : Fin 4 → M → ℍ[ℝ]}

namespace IsProductPart

variable (h : IsProductPart G f e S τ R j)
include h

/-- Smooth forms are smooth in the frame of the cylinder. -/
theorem contMDiffAt_productForm (hp : p.1 ∈ S) (hA : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (A i))
    (i : Fin 4) : ContMDiffAt (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, ℍ[ℝ]) ∞ (productForm R j A i) p :=
  contMDiffAt_finsetSum fun k _ =>
    ((h.contMDiff_turn i k).comp contMDiff_snd).contMDiffAt.smul
      ((hA k _).comp p (h.contMDiffAt hp))

/-- **The rotation is invariant** under the group of a twist. -/
theorem turn_smul [IsManifold I ∞ M] {q q' : G → ℍ[ℝ]} (he : IsLocalFrameOn I E ∞ e univ)
    (ht : IsTwist e q) (ht' : IsTwist f q') (g : G) {t : ℝ} (hs : t ∈ S) (y : N) :
    R (g • y) = R y := by
  set T : ℝ × N → ℝ × N := Prod.map id fun y => g • y
  have hg' : MDifferentiableAt J J (fun y : N => g • y) y :=
    ((ht'.contMDiff_smul g) y).mdifferentiableAt (by simp)
  have hT : MDifferentiableAt (𝓘(ℝ, ℝ).prod J) (𝓘(ℝ, ℝ).prod J) T (t, y) :=
    mdifferentiableAt_id.prodMap hg'
  have hg : MDifferentiableAt I I (fun x : M => g • x) (j (t, y)) :=
    ((ht.contMDiff_smul g) _).mdifferentiableAt (by simp)
  have h1 (i) : mfderiv (𝓘(ℝ, ℝ).prod J) (𝓘(ℝ, ℝ).prod J) T (t, y) (cylinderFrame f i (t, y)) =
      cylinderFrame f i (t, g • y) :=
    mfderiv_prodMap_cylinderFrame (hasDerivAt_id t) hg' (fun i => ht'.mfderiv_smul g i y) i
  have h2 : j ∘ T =ᶠ[𝓝 (t, y)] (fun x => g • x) ∘ j := by
    filter_upwards [h.eventually_mem (p := (t, y)) hs] with p hp
    exact h.smul g p.1 p.2 hp
  have h3 := mfderiv_comp (t, y)
    ((h.contMDiffAt (p := T (t, y)) hs).mdifferentiableAt (by simp)) hT
  rw [h2.mfderiv_eq, mfderiv_comp (t, y) hg
    ((h.contMDiffAt (p := (t, y)) hs).mdifferentiableAt (by simp))] at h3
  have h4 (i) : ∑ k, R y i k • (e k (j (t, g • y)) : E) =
      ∑ k, R (g • y) i k • e k (j (t, g • y)) := by
    have h5 : (mfderiv I I (fun x : M => g • x) (j (t, y))
        (mfderiv (𝓘(ℝ, ℝ).prod J) I j (t, y) (cylinderFrame f i (t, y))) : E) =
          mfderiv (𝓘(ℝ, ℝ).prod J) I j (t, g • y)
            (mfderiv (𝓘(ℝ, ℝ).prod J) (𝓘(ℝ, ℝ).prod J) T (t, y) (cylinderFrame f i (t, y))) :=
      congrArg (fun L : ℝ × E' →L[ℝ] E => L (cylinderFrame f i (t, y))) h3
    rw [h1, h.mfderiv_eq (t, y) i hs, h.mfderiv_eq (t, g • y) i hs, map_sum] at h5
    refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_) h5
    have h6 := ht.mfderiv_smul g k (j (t, y))
    refine Eq.trans ?_ (map_smul (mfderiv I I (fun x : M => g • x) (j (t, y))) _ _).symm
    exact congrArg (R y i k • ·) ((congrArg (fun x => (e k x : E)) (h.smul g t y hs)).trans
      h6.symm)
  ext i k
  have h5 : ∑ k, (R (g • y) i k - R y i k) • (e k (j (t, g • y)) : E) = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib, h4, sub_self]
  exact sub_eq_zero.1 (Fintype.linearIndependent_iff.1 (he.linearIndependent (mem_univ _)) _ h5 k)

/-- The components of a connection in the frame of the cylinder are twisted. -/
theorem productForm_smul [IsManifold I ∞ M] {q : G → ℍ[ℝ]} (he : IsLocalFrameOn I E ∞ e univ)
    (ht : IsTwist e q) (ht' : IsTwist f q) (hA : IsConnection I q A) (i : Fin 4) (g : G) {t : ℝ}
    (hs : t ∈ S) (y : N) : productForm R j A i (t, g • y) =
      q g * productForm R j A i (t, y) * (q g)⁻¹ := by
  simp only [productForm, h.turn_smul he ht ht' g hs, h.smul g t y hs, (hA _).2.2 g, Finset.mul_sum,
    Finset.sum_mul, mul_smul_comm, smul_mul_assoc]

/-- **The slices of a connection** on a product end are a smooth path of connections. -/
theorem isConnectionPath [IsManifold I ∞ M] {q : G → ℍ[ℝ]} (he : IsLocalFrameOn I E ∞ e univ)
    (ht : IsTwist e q) (ht' : IsTwist f q) (hA : IsConnection I q A) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hφ0 : ∀ t, φ t ∈ S) :
    IsConnectionPath J q fun t (i : Fin 3) y => productForm R j A i.succ (φ t, y) where
  isConnection t i := ⟨fun y => (h.contMDiffAt_productForm (p := (φ t, y)) (hφ0 t)
    (fun k => (hA k).1) i.succ).comp y (contMDiff_const.prodMk contMDiff_id).contMDiffAt,
      fun y => Finset.sum_induction _ (fun z : ℍ[ℝ] => z.re = 0) (fun a b ha hb => by simp [ha, hb])
        rfl fun k _ => by simp [(hA k).2.1],
      fun g y => h.productForm_smul he ht ht' hA i.succ g (hφ0 t) y⟩
  contMDiff i z := (h.contMDiffAt_productForm (p := (φ z.1, z.2)) (hφ0 z.1)
    (fun k => (hA k).1) i.succ).comp z (f := fun z : ℝ × N => (φ z.1, z.2))
      ((hφ.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd).contMDiffAt

variable [IsManifold J ∞ N] [IsManifold I ∞ M] [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
  (hf : IsLocalFrameOn J E' ∞ f univ) (he : IsLocalFrameOn I E ∞ e univ)

/-- The curvature on the end in the turned frame. -/
theorem curvature_comp (hp : p.1 ∈ S) (hA : ∀ i, MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) (A i) (j p))
    (i k : Fin 4) :
    curvature (h.isLocalFrameOn hf) (fun i p => A i (j p)) i k p = curvature he A i k (j p) := by
  simp only [curvature, extDeriv, h.frameDeriv_comp hp (hA _), h.structureFunction_eq hf he hp]

omit [IsManifold I ∞ M] [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
theorem frameMatrix_eq_turn (p : ℝ × N) :
    frameMatrix (h.isLocalFrameOn hf) (cylinderFrame f) p = R p.2 :=
  frameMatrix_eq _ fun i => cylinderFrame_eq_sum h.turn_mem i p

omit [IsManifold I ∞ M] [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
theorem productForm_eq_formIn : productForm R j A =
    formIn (h.isLocalFrameOn hf) (cylinderFrame f) fun i p => A i (j p) := by
  funext i p
  rw [formIn, h.frameMatrix_eq_turn hf]
  rfl

variable (hp : p.1 ∈ S) (hA : ∀ i, MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) (A i) (j p))
include hp hA

/-- **The self-dual curvature in the frame of the cylinder.** -/
theorem selfDualCurvature_productForm (i : Fin 3) :
    selfDualCurvature (isLocalFrameOn_cylinderFrame hf) (productForm R j A) i p =
      ∑ k, selfDualTurn (R p.2) i k • selfDualCurvature he A k (j p) := by
  have h1 : ∀ i, MDifferentiableAt (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, ℍ[ℝ]) (fun p => A i (j p)) p := fun i =>
    (hA i).comp p ((h.contMDiffAt hp).mdifferentiableAt (by simp))
  have h2 := h.frameMatrix_eq_turn hf p
  have h3 := selfDualCurvature_formIn (he := h.isLocalFrameOn hf)
    (hf := isLocalFrameOn_cylinderFrame hf) (h2 ▸ h.turn_mem p.2) h1 i
  rw [h.productForm_eq_formIn hf, h3, h2]
  simp only [selfDualCurvature, h.curvature_comp hf he hp hA]

/-- **The density of the energy in the frame of the cylinder.** -/
theorem energyDensity_productForm :
    energyDensity (isLocalFrameOn_cylinderFrame hf) (productForm R j A) p =
      energyDensity he A (j p) := by
  have h1 : ∀ i, MDifferentiableAt (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, ℍ[ℝ]) (fun p => A i (j p)) p := fun i =>
    (hA i).comp p ((h.contMDiffAt hp).mdifferentiableAt (by simp))
  have h2 := h.frameMatrix_eq_turn hf p
  rw [h.productForm_eq_formIn hf, energyDensity_formIn (h2 ▸ h.turn_mem p.2) h1]
  simp only [energyDensity, h.curvature_comp hf he hp hA]

/-- **The density of the charge in the frame of the cylinder.** -/
theorem chargeDensity_productForm :
    chargeDensity (isLocalFrameOn_cylinderFrame hf) (productForm R j A) p =
      chargeDensity he A (j p) := by
  have h1 : ∀ i, MDifferentiableAt (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, ℍ[ℝ]) (fun p => A i (j p)) p := fun i =>
    (hA i).comp p ((h.contMDiffAt hp).mdifferentiableAt (by simp))
  have h2 := h.frameMatrix_eq_turn hf p
  rw [h.productForm_eq_formIn hf, chargeDensity_formIn (h2 ▸ h.turn_mem p.2) h1]
  simp only [chargeDensity, h.curvature_comp hf he hp hA]

end IsProductPart

namespace IsProductEnd

variable (h : IsProductEnd G f e τ R j)
include h

theorem contMDiffAt_productForm (hp : 0 < p.1) (hA : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (A i))
    (i : Fin 4) : ContMDiffAt (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, ℍ[ℝ]) ∞ (productForm R j A i) p :=
  h.isProductPart.contMDiffAt_productForm hp hA i

theorem turn_smul [IsManifold I ∞ M] {q q' : G → ℍ[ℝ]} (he : IsLocalFrameOn I E ∞ e univ)
    (ht : IsTwist e q) (ht' : IsTwist f q') (g : G) (y : N) : R (g • y) = R y :=
  h.isProductPart.turn_smul he ht ht' g (t := 1) (mem_Ioi.2 one_pos) y

theorem productForm_smul [IsManifold I ∞ M] {q : G → ℍ[ℝ]} (he : IsLocalFrameOn I E ∞ e univ)
    (ht : IsTwist e q) (ht' : IsTwist f q) (hA : IsConnection I q A) (i : Fin 4) (g : G) {t : ℝ}
    (hs : 0 < t) (y : N) : productForm R j A i (t, g • y) =
      q g * productForm R j A i (t, y) * (q g)⁻¹ :=
  h.isProductPart.productForm_smul he ht ht' hA i g hs y

theorem isConnectionPath [IsManifold I ∞ M] {q : G → ℍ[ℝ]} (he : IsLocalFrameOn I E ∞ e univ)
    (ht : IsTwist e q) (ht' : IsTwist f q) (hA : IsConnection I q A) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hφ0 : ∀ t, 0 < φ t) :
    IsConnectionPath J q fun t (i : Fin 3) y => productForm R j A i.succ (φ t, y) :=
  h.isProductPart.isConnectionPath he ht ht' hA hφ hφ0

variable [IsManifold J ∞ N] [IsManifold I ∞ M] [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
  (hf : IsLocalFrameOn J E' ∞ f univ) (he : IsLocalFrameOn I E ∞ e univ) (hp : 0 < p.1)
  (hA : ∀ i, MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) (A i) (j p))
include hp hA

theorem selfDualCurvature_productForm (i : Fin 3) :
    selfDualCurvature (isLocalFrameOn_cylinderFrame hf) (productForm R j A) i p =
      ∑ k, selfDualTurn (R p.2) i k • selfDualCurvature he A k (j p) :=
  h.isProductPart.selfDualCurvature_productForm hf he hp hA i

theorem energyDensity_productForm :
    energyDensity (isLocalFrameOn_cylinderFrame hf) (productForm R j A) p =
      energyDensity he A (j p) :=
  h.isProductPart.energyDensity_productForm hf he hp hA

theorem chargeDensity_productForm :
    chargeDensity (isLocalFrameOn_cylinderFrame hf) (productForm R j A) p =
      chargeDensity he A (j p) :=
  h.isProductPart.chargeDensity_productForm hf he hp hA

end IsProductEnd

end FurtherProofs.PropertyP
