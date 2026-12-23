/-
Changes of the frame of a part of a piece.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.PartFrame

/-!
# Continued changes of the frame

A change of the frame of a part which is the identity off a closed set is continued by the identity.

## Main results

* `FurtherProofs.PropertyP.Piece.IsPart.exists_extend`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.PropertyP

variable {G : Type} [Group G] {q : G → ℍ[ℝ]} {X R : Piece G q} {φ : R → X}

/-- **A change of the frame of a part** is continued by the identity. -/
theorem Piece.IsPart.exists_extend (hφ : Piece.IsPart φ) (T : SpinTurn R) {K : Set R}
    (hK : IsClosed (φ '' K)) (hT : ∀ x ∉ K, T.IsReflAt x) :
    ∃ S : SpinTurn X, (∀ x, S.left (φ x) = T.left x ∧ S.matrix (φ x) = T.matrix x) ∧
      ∀ y ∉ φ '' K, S.IsReflAt y := by
  have h1 {V : Type} (f : R → V) (c : V) (x : R) : Function.extend φ f (fun _ => c) (φ x) = f x :=
    hφ.injective.extend_apply _ _ x
  have h2 {V : Type} (f : R → V) (c : V) (y : X) (hy : ∀ x, φ x ≠ y) :
      Function.extend φ f (fun _ => c) y = c :=
    Function.extend_apply' _ _ _ fun ⟨x, hx⟩ => hy x hx
  have h3 {V : Type} (f : R → V) (c : V) (hf : ∀ x ∉ K, f x = c) (y : X) (hy : y ∉ φ '' K) :
      Function.extend φ f (fun _ => c) y = c := by
    by_cases h : ∃ x, φ x = y
    · obtain ⟨x, rfl⟩ := h
      exact (h1 f c x).trans (hf x fun hx => hy ⟨x, hx, rfl⟩)
    · exact h2 f c y fun x hx => h ⟨x, hx⟩
  have h4 {V : Type} (f : R → V) (c : V) (hf : ∀ (g : G) x, f (g • x) = f x) (g : G) (y : X) :
      Function.extend φ f (fun _ => c) (g • y) = Function.extend φ f (fun _ => c) y := by
    by_cases h : ∃ x, φ x = y
    · obtain ⟨x, rfl⟩ := h
      rw [← hφ.map_smul, h1, h1, hf]
    · rw [h2 f c y fun x hx => h ⟨x, hx⟩, h2 f c (g • y) fun x hx => h ⟨g⁻¹ • x, by
        rw [hφ.map_smul, hx, inv_smul_smul]⟩]
  have h5 {V : Type} (f : R → V) (c : V) {P : V → Prop} (hf : ∀ x, P (f x)) (hc : P c) (y : X) :
      P (Function.extend φ f (fun _ => c) y) := by
    by_cases h : ∃ x, φ x = y
    · obtain ⟨x, rfl⟩ := h
      rw [h1]
      exact hf x
    · rw [h2 f c y fun x hx => h ⟨x, hx⟩]
      exact hc
  let m (p : ℝ × X) : Matrix (Fin 4) (Fin 4) ℝ :=
    Function.extend φ (fun x => T.path (p.1, x)) (fun _ => 1) p.2
  have h6 (t : ℝ) (x : R) : m (t, φ x) = T.path (t, x) := h1 (fun x => T.path (t, x)) 1 x
  have h7 (t : ℝ) (y) (hy : y ∉ φ '' K) : m (t, y) = 1 :=
    h3 (fun x => T.path (t, x)) 1 (fun x hx => (hT x hx).2.2 t) y hy
  refine ⟨{
    left := Function.extend φ T.left fun _ => 1
    right := Function.extend φ T.right fun _ => 1
    path := m
    contMDiff_left := hφ.contMDiff_extend_of_isClosed T.contMDiff_left contMDiff_const hK
      fun x hx => (hT x hx).1
    contMDiff_right := hφ.contMDiff_extend_of_isClosed T.contMDiff_right contMDiff_const hK
      fun x hx => (hT x hx).2.1
    contMDiff_path := fun i j ⟨t, y⟩ => ?_
    norm_left := h5 _ _ (P := fun a => ‖a‖ = 1) T.norm_left norm_one
    norm_right := h5 _ _ (P := fun a => ‖a‖ = 1) T.norm_right norm_one
    det_ne_zero := fun p => h5 (fun x => T.path (p.1, x)) 1 (P := fun A => A.det ≠ 0)
      (fun x => T.det_ne_zero _) (by simp) p.2
    left_smul := h4 _ _ T.left_smul
    right_smul := h4 _ _ T.right_smul
    path_smul := fun g t => h4 (fun x => T.path (t, x)) 1 (fun g x => T.path_smul g t x) g
    path_zero := fun y => h5 (fun x => T.path (0, x)) 1 (P := (· = 1)) T.path_zero rfl y },
    fun x => ⟨h1 _ _ x, ?_⟩, fun y hy => ⟨h3 _ _ (fun x hx => (hT x hx).1) y hy,
      h3 _ _ (fun x hx => (hT x hx).2.1) y hy, fun t => h7 t y hy⟩⟩
  · by_cases hy : y ∈ φ '' K
    · obtain ⟨x, -, rfl⟩ := hy
      have h8 : IsLocalDiffeomorphAt (𝓘(ℝ).prod (𝓡 4)) (𝓘(ℝ).prod (𝓡 4)) ∞
          (Prod.map (Diffeomorph.refl 𝓘(ℝ) ℝ ∞) φ) (t, x) :=
        ((Diffeomorph.refl 𝓘(ℝ) ℝ ∞).isLocalDiffeomorph t).prodMap (hφ.isLocalDiffeomorph x)
      refine h8.contMDiffAt_comp_iff.1 (ContMDiff.contMDiffAt ?_)
      exact (T.contMDiff_path i j).congr fun p => congrArg (fun A => A i j) (h6 p.1 p.2)
    · refine (contMDiffAt_const (c := (1 : Matrix (Fin 4) (Fin 4) ℝ) i j)).congr_of_eventuallyEq ?_
      filter_upwards [continuous_snd.continuousAt.eventually
        (hK.isOpen_compl.mem_nhds hy)] with z hz
      exact congrArg (fun A => A i j) (h7 z.1 z.2 hz)
  · simp only [SpinTurn.matrix, h1, h6]

end FurtherProofs.PropertyP
