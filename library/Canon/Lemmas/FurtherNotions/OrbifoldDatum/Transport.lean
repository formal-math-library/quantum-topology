import Canon.Lemmas.FurtherNotions.OrbifoldDatum.Shell
import Canon.Lemmas.FurtherNotions.OrbifoldDatum.Value

/-!
# Systems of colours on isomorphic spheres

The bordism between two isomorphic spheres takes systems of colours on the one to systems on the
other and their states to each other.

## Main results

* `FurtherNotions.OrbifoldDatum.IsSystem.exists_transport`
* `FurtherNotions.OrbifoldDatum.HasUniqueSystem.of_shell`
-/

open CategoryTheory MonoidalCategory Finset DefectTQFT DefectTQFT.StratifiedComplex FurtherTheory

noncomputable section

universe u v₁ u₁

namespace FurtherNotions.OrbifoldDatum

variable {k : Type u} [Field k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  [Preadditive C] [Linear k C] {n : ℕ} {S : Fin n → C} {ψ : Fin n → kˣ} {φ : kˣ} {A B : Type*}
  {edge : B → Fin 3 → A} {F F' : Finset ℕ → A} {G G' : Finset ℕ → B}

variable (S ψ φ) in
/-- The labels of the complex are those of a spherical category. -/
def HasLabels {c : ℕ} (K : StratifiedComplex (trivialRTLabel k) c) : Prop :=
  ∀ ⦃s x⦄, K.label s = some x →
    x = regionLabel φ ∨ x = ⟨2, sphericalSurface ψ φ⟩ ∨ x = ⟨1, sphericalLine S ψ φ⟩

section Labels

variable {c d : ℕ} {K : StratifiedComplex (trivialRTLabel k) c}
  {M : StratifiedComplex (trivialRTLabel k) d} {f : ℕ → ℕ}

theorem IsCollar.hasLabels (h : IsCollar K M f) (hM : HasLabels S ψ φ M) : HasLabels S ψ φ K := by
  intro s x hs
  obtain ⟨H, τ, hl, hτ⟩ := h
  obtain ⟨z, rfl⟩ := exists_support_eq (P := K) (mem_faces.2 (by rw [hs]; rfl))
  exact hM ((hl z).trans hs)

variable (hK : HasLabels S ψ φ K)
include hK

theorem HasLabels.of_end (hlab : ∀ s ∈ M.faces, K.label (s.image f) = M.label s) :
    HasLabels S ψ φ M :=
  fun _ _ hs => hK ((hlab _ (mem_faces.2 (by rw [hs]; rfl))).trans hs)

theorem HasLabels.surface (t : SurfaceCell K) : t.label = sphericalSurface ψ φ := by
  rcases hK t.label_eq with h | h | h
  · exact absurd (congrArg (fun z => (z.1 : Fin 4)) h) (by simp [regionLabel])
  · exact eq_of_heq (Sigma.ext_iff.1 h).2
  · exact absurd (congrArg (fun z => (z.1 : Fin 4)) h) (by simp)

theorem HasLabels.line (t : LineCell K) : t.label = sphericalLine S ψ φ := by
  rcases hK t.label_eq with h | h | h
  · exact absurd (congrArg (fun z => (z.1 : Fin 4)) h) (by simp [regionLabel])
  · exact absurd (congrArg (fun z => (z.1 : Fin 4)) h) (by simp)
  · exact eq_of_heq (Sigma.ext_iff.1 h).2

end Labels

theorem HasLabels.isEmpty_pointVertex {K : StratifiedComplex (trivialRTLabel k) 0}
    (hK : HasLabels S ψ φ K) : IsEmpty (PointVertex K) := by
  refine ⟨fun z => ?_⟩
  rcases hK z.2 with h | h | h <;>
    exact absurd (congrArg (fun z => (z.1 : Fin 4)) h) (by simp [regionLabel])

/-- Colours of the edges and triangles, from numbers that fit. -/
theorem IsSystem.comp {A' B' : Type*} {edge' : B' → Fin 3 → A'} {c : ℕ}
    {K : StratifiedComplex (trivialRTLabel k) c} {μ : ∀ e : LineCell K, Marking e}
    (h : IsSystem S ψ φ edge K μ F G) {a : A → A'} {b : B → B'}
    (hab : ∀ x j, edge' (b x) j = a (edge x j)) :
    IsSystem S ψ φ edge' K μ (fun s => a (F s)) fun s => b (G s) where
  surface _ _ hst hs ht := congrArg a (h.surface hst hs ht)
  line _ _ hst hs ht := congrArg b (h.line hst hs ht)
  apply_eq e t := (congrArg a (h.apply_eq e t)).trans (hab _ _).symm

variable (S ψ φ edge) in
/-- The complex has at most one system of colours. -/
def HasUniqueSystem {c : ℕ} (K : StratifiedComplex (trivialRTLabel k) c)
    (μ : ∀ e : LineCell K, Marking e) : Prop :=
  ∀ ⦃F G F' G'⦄, IsSystem S ψ φ edge K μ F G → IsSystem S ψ φ edge K μ F' G' →
    (∀ s, K.label s = some ⟨2, sphericalSurface ψ φ⟩ → F s = F' s) ∧
      ∀ s, K.label s = some ⟨1, sphericalLine S ψ φ⟩ → G s = G' s

variable {M N : DefectObj (_root_.trivialRTData k)} {W : DefectBordism M N} (hW : IsShell W)
  (hN : HasLabels S ψ φ N.complex) {μ : ObjectMarking M.complex} {ν : ObjectMarking N.complex}
  (D : Decoration W.complex W.inMap W.outMap μ ν)

include hW hN

/-- A system on a sphere gives one on every isomorphic sphere, and the bordism between them takes
the states of all colours to each other. -/
theorem IsSystem.exists_transport (hFG : IsSystem S ψ φ edge M.complex μ F G) :
    ∃ F' G', IsSystem S ψ φ edge N.complex ν F' G' ∧
      ∀ (v : A → Fin n) (s : B → TriangleColour k S), (∀ x j, (s x).edge S j = v (edge x j)) →
        D.stateSumMap (colourState ψ φ (fun t => v (F t.cell)) fun p => s (G p.cell)) =
          colourState ψ φ (fun t => v (F' t.cell)) fun p => s (G' p.cell) := by
  obtain ⟨hi, ho⟩ := isCollar_of_isShell hW
  have hlab := ho.hasLabels hN
  have : IsEmpty (PointVertex W.toPrebordism.complex) := hlab.isEmpty_pointVertex
  have hM := hlab.of_end W.label_in
  obtain ⟨F', G', h, hF, hG⟩ := hFG.exists_extension W.isDecorated hlab.surface hlab.line D hi
  refine ⟨_, _, h.restrict W.isDecorated hlab.surface hlab.line D W.label_out W.cone_out
    D.2.2.2.2.2.1, fun v s hs => ?_⟩
  refine Eq.trans (congrArg D.stateSumMap ?_) (stateSumMap_colourState W.isDecorated hlab.surface
    hlab.line D hi ho (h.comp hs))
  congr 1
  · exact funext fun t => congrArg v (hF _ (hM.surface t ▸ t.label_eq)).symm
  · exact funext fun p => congrArg s (hG _ (hM.line p ▸ p.label_eq)).symm

include D in
/-- If a sphere has at most one system, so has every isomorphic sphere. -/
theorem HasUniqueSystem.of_shell (hu : HasUniqueSystem S ψ φ edge N.complex ν) :
    HasUniqueSystem S ψ φ edge M.complex μ := by
  obtain ⟨hi, ho⟩ := isCollar_of_isShell hW
  have hlab := ho.hasLabels hN
  intro F₀ G₀ F₀' G₀' h h'
  obtain ⟨F, G, hFG, hF, hG⟩ := h.exists_extension W.isDecorated hlab.surface hlab.line D hi
  obtain ⟨F', G', hFG', hF', hG'⟩ := h'.exists_extension W.isDecorated hlab.surface hlab.line D hi
  obtain ⟨h₁, h₂⟩ := hu (hFG.restrict W.isDecorated hlab.surface hlab.line D W.label_out W.cone_out
    D.2.2.2.2.2.1) (hFG'.restrict W.isDecorated hlab.surface hlab.line D W.label_out W.cone_out
      D.2.2.2.2.2.1)
  have hM {s x} (hs : M.complex.label s = some x) : W.complex.label (s.image W.inMap) = some x :=
    (W.label_in s (mem_faces.2 (by rw [hs]; rfl))).trans hs
  exact ⟨fun s hs => (hF s hs).symm.trans ((ho.eq_of_forall_image hFG.surface hFG'.surface h₁
      (hM hs)).trans (hF' s hs)), fun s hs => (hG s hs).symm.trans ((ho.eq_of_forall_image hFG.line
        hFG'.line h₂ (hM hs)).trans (hG' s hs))⟩

end FurtherNotions.OrbifoldDatum
