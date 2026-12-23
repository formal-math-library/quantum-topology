/-
Convolutions of kernels along tangle diagrams.
-/
import Canon.AlgebraicGeometry.CautisKamnitzer.TangleKernel
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Sheaves.ConvolveDiagonal
import Canon.Lemmas.FurtherNotions.CautisKamnitzer.KernelConvolutions

/-!
# Convolutions of kernels along tangle diagrams

Kernels for all layers of tangle diagrams give a kernel for every diagram, the convolution from the
top down.  A single layer gets its own kernel, and a diagram placed below another gets the
convolution of the two kernels.

## Main definitions and results

* `FurtherNotions.CautisKamnitzer.pathKernel`: the convolution of the kernels of a sequence of layers.
* `FurtherNotions.CautisKamnitzer.diagramKernel`: the kernel of a diagram.
* `FurtherNotions.CautisKamnitzer.nonempty_diagramKernel_stack_iso`: the kernel of a composite.
-/

open CategoryTheory Limits AlgebraicGeometry CautisKamnitzer Diagram.Layered

open FurtherTheory EquivariantSheaf ZeroObject

noncomputable section

namespace FurtherNotions.CautisKamnitzer

variable (N : ℕ) (s : ℤ) (w : Fin 2 → ℤ)

/-- Kernels for all layers of tangle diagrams, from their top ends to their bottom ends. -/
abbrev LayerKernels : Type 1 :=
  ∀ (l : TangleLayer) (hc : (l.cod opposite PEmpty.elim).length ≤ N)
    (hd : (l.dom opposite PEmpty.elim).length ≤ N),
    BoundedDerived ((chartDiagram hc (-2 * s) w).prod (chartDiagram hd (-2 * s) w))

variable {N s w} (L : LayerKernels N s w)

/-- The convolution of the kernels of a sequence of layers, from the top down. -/
def pathKernel : ∀ {u : List Bool} (ls : List TangleLayer) {v : List Bool}, IsTanglePath u ls v →
    (∀ l ∈ ls, (l.cod opposite PEmpty.elim).length ≤ N) → ∀ (hv : v.length ≤ N) (hu : u.length ≤ N),
      BoundedDerived ((chartDiagram hv (-2 * s) w).prod (chartDiagram hu (-2 * s) w))
  | u, [], v, h, _, hv, _ => match v, (h : u = v), hv with
    | _, rfl, hv => TangleKernel.diagonalKernel s w hv
  | u, l :: ls, v, h, hN, hv, hu => match u, h.1, hu with
    | _, rfl, hu =>
      (convolve (L l (hN l (by simp)) hu)).obj
        (pathKernel ls h.2 (fun l hl => hN l (by simp [hl])) hv (hN l (by simp)))

/-- The kernel of a single layer. -/
theorem nonempty_pathKernel_singleton_iso (l : TangleLayer)
    (h : IsTanglePath (l.dom opposite PEmpty.elim) [l] (l.cod opposite PEmpty.elim)) (hN : _) (hc)
    (hd) : Nonempty (pathKernel L [l] h hN hc hd ≅ L l hc hd) :=
  nonempty_convolve_diagonalSheaf_iso (L l hc hd)

attribute [local instance] wordOrder

/-- Convolution with a composite. -/
theorem nonempty_convolve_iso_of_iso {a b c e : ℕ} {ha : a ≤ N} {hb : b ≤ N} {hc : c ≤ N}
    {he : e ≤ N} {d : ℤ} {J : BoundedDerived ((chartDiagram ha d w).prod (chartDiagram hb d w))}
    {K : BoundedDerived ((chartDiagram hb d w).prod (chartDiagram hc d w))}
    (M : BoundedDerived ((chartDiagram hc d w).prod (chartDiagram he d w)))
    {A : BoundedDerived ((chartDiagram ha d w).prod (chartDiagram hc d w))}
    (h : Nonempty (A ≅ (convolve K).obj J)) :
    Nonempty ((convolve M).obj A ≅ (convolve ((convolve M).obj K)).obj J) :=
  h.map fun e => (convolve M).mapIso e ≪≫ convolveAssocIso J K M

/-- **The kernel of two sequences of layers**, one below the other, is the convolution. -/
theorem nonempty_pathKernel_append_iso {u m v : List Bool} (ls : List TangleLayer)
    {ls' : List TangleLayer} (h : IsTanglePath u ls m) (h' : IsTanglePath m ls' v)
    (h'' : IsTanglePath u (ls ++ ls') v)
    (hN : ∀ l ∈ ls, (l.cod opposite PEmpty.elim).length ≤ N)
    (hN' : ∀ l ∈ ls', (l.cod opposite PEmpty.elim).length ≤ N)
    (hN'' : ∀ l ∈ ls ++ ls', (l.cod opposite PEmpty.elim).length ≤ N)
    (hv : v.length ≤ N) (hm : m.length ≤ N) (hu : u.length ≤ N) :
    Nonempty (pathKernel L (ls ++ ls') h'' hN'' hv hu ≅
      (convolve (pathKernel L ls h hN hm hu)).obj (pathKernel L ls' h' hN' hv hm)) := by
  induction ls generalizing u with
  | nil =>
    obtain rfl : u = m := h
    exact ⟨(convolveDiagonalIso hm hv (-2 * s) w).symm.app _⟩
  | cons l ls ih =>
    obtain ⟨rfl, h⟩ := h
    exact nonempty_convolve_iso_of_iso (L l (hN l (by simp)) hu)
      (ih h h''.2 (fun l hl => hN l (by simp [hl]))
        (fun l hl => hN'' l (by simp [List.mem_append.1 hl])) (hN l (by simp)))

variable {u m v : List Bool}

/-- **The kernel of a tangle diagram**, zero if one of its lines has more than `N` points. -/
def diagramKernel (D : TangleDiagram u v) (hv : v.length ≤ N) (hu : u.length ≤ N) :
    BoundedDerived ((chartDiagram hv (-2 * s) w).prod (chartDiagram hu (-2 * s) w)) :=
  if h : D.width ≤ N then pathKernel L D.1 D.2 (TangleDiagram.width_le_iff.1 h).2 hv hu else 0

/-- The kernel of a diagram with a single layer. -/
theorem nonempty_diagramKernel_singleton_iso (l : TangleLayer)
    (h : IsTanglePath (l.dom opposite PEmpty.elim) [l] (l.cod opposite PEmpty.elim)) (hc) (hd) :
    Nonempty (diagramKernel L ⟨[l], h⟩ hc hd ≅ L l hc hd) := by
  have hw : TangleDiagram.width ⟨[l], h⟩ ≤ N :=
    TangleDiagram.width_le_iff.2 ⟨hd, by simpa using hc⟩
  rw [diagramKernel, dif_pos hw]
  exact nonempty_pathKernel_singleton_iso L l h _ hc hd

/-- The kernel of straight strands. -/
theorem nonempty_diagramKernel_nil_iso (hu : u.length ≤ N) :
    Nonempty (diagramKernel L (⟨[], rfl⟩ : TangleDiagram u u) hu hu ≅
      TangleKernel.diagonalKernel s w hu) := by
  rw [diagramKernel, dif_pos (TangleDiagram.width_le_iff.2 ⟨hu, by simp⟩)]
  exact ⟨Iso.refl _⟩

/-- **The kernel of a diagram placed below another is the convolution of the two kernels.** -/
theorem nonempty_diagramKernel_stack_iso (D : TangleDiagram u m) (D' : TangleDiagram m v)
    (hv : v.length ≤ N) (hm : m.length ≤ N) (hu : u.length ≤ N) (h : (D.stack D').width ≤ N) :
    Nonempty (diagramKernel L (D.stack D') hv hu ≅
      (convolve (diagramKernel L D hm hu)).obj (diagramKernel L D' hv hm)) := by
  have h' := h
  rw [TangleDiagram.width_stack, max_le_iff] at h'
  rw [diagramKernel, diagramKernel, diagramKernel, dif_pos h, dif_pos h'.1, dif_pos h'.2]
  exact nonempty_pathKernel_append_iso L D.1 D.2 D'.2 _ _ _ _ hv hm hu

end FurtherNotions.CautisKamnitzer

end
