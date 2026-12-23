/-
Rigidity of one pair of diagrams is carried along balanced equivalences.
-/
import Canon.Lemmas.FloerLinks.TangleMaps.RootPowers
import Canon.Lemmas.FloerLinks.Window.Generator

/-!
# Rigidity is carried along equivalences

Tangle maps of one pair of diagrams are carried to those of another pair when balanced maps into
the first and out of the second, cancellable up to homotopy, turn each of them into a tangle map
of the other pair.  A pair whose tangle maps are carried to those of a rigid pair is rigid.  A
Reidemeister move inside the disc carries them, and so does a move outside it with which they
commute, the disc then growing by what the move left next to it.

## Main definitions

* `FloerLinks.TangleMaps.IsRigidAt`: rigidity of one pair of diagrams.
* `FloerLinks.TangleMaps.Carries`: tangle maps of one pair become those of another.

## Main results

* `FloerLinks.TangleMaps.IsRigid.isRigidAt`: a rigid pair of tangles is rigid at each
  completion.
* `FloerLinks.TangleMaps.Carries.isRigidAt`: **rigidity is carried.**
* `FloerLinks.TangleMaps.Carries.trans`: carrying composes.
* `FloerLinks.TangleMaps.Carries.source`, `FloerLinks.TangleMaps.Carries.target`: equivalences
  inside the disc carry tangle maps.
* `FloerLinks.TangleMaps.Carries.of_natural`: equivalences that commute with tangle maps carry
  them.
-/

noncomputable section

open CategoryTheory GlFoam FoamCat

namespace FloerLinks.TangleMaps

open Monochrome RootValue FoamKom

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N : ℕ} {D D' D₀ D₀' D₁ D₁' : DrawnDiagram} {d : ℤ} {U U₀ U₁ : Set (ℝ × ℝ)}
  {m m₀ m₁ : ℕ} {p q : ℤ}

/-- Tangle maps between the two diagrams of one degree whose root values are one power of the
value of a sphere are homotopic. -/
def IsRigidAt (N : ℕ) (D D' : DrawnDiagram) (U : Set (ℝ × ℝ)) (m : ℕ) (d : ℤ) : Prop :=
  ∀ (p : ℤ) (f g : GradedChainMap N D D' d), IsTangleMap U m f → IsTangleMap U m g →
    IsRootNormal p f → IsRootNormal p g → FoamKom.IsHomotopic f g

/-- A diagram is itself inside. -/
theorem sameInside_refl (D : DrawnDiagram) (U : Set (ℝ × ℝ)) (m : ℕ) : SameInside D D U m m :=
  ⟨rfl, rfl, fun c c' _ h => by
    obtain rfl : c = c' := Fin.ext (by omega)
    exact ⟨rfl, rfl, rfl, rfl⟩⟩

/-- A rigid pair of tangles is rigid at each completion. -/
theorem IsRigid.isRigidAt {E E' : DrawnDiagram} {m' : ℕ} (h : IsRigid N D D' U m d)
    (hs : SameInside D E U m m') (hs' : SameInside D' E' U m m') : IsRigidAt N E E' U m' d :=
  fun p f g hf hg hp hq => h E E' m' hf.1 hs hs' p f g hf hg hp hq

/-- Balanced maps into `D` and out of `D'`, cancellable up to homotopy, turn every tangle map
from `D` to `D'` into one from `D₀` to `D₀'`. -/
def Carries (N : ℕ) (D D' : DrawnDiagram) (U : Set (ℝ × ℝ)) (m : ℕ) (D₀ D₀' : DrawnDiagram)
    (U₀ : Set (ℝ × ℝ)) (m₀ : ℕ) (d : ℤ) : Prop :=
  ∃ (p q : ℤ) (φ : GradedChainMap N D₀ D 0) (φ' : GradedChainMap N D' D₀' 0),
    Epi (homMk (X := ⟨D₀⟩) (Y := ⟨D⟩) φ) ∧ Mono (homMk (X := ⟨D'⟩) (Y := ⟨D₀'⟩) φ') ∧
    IsRootBalanced p φ ∧ IsRootBalanced q φ' ∧
    ∀ f : GradedChainMap N D D' d, IsTangleMap U m f →
      ∃ g : GradedChainMap N D₀ D₀' d, IsTangleMap U₀ m₀ g ∧
        FoamKom.IsHomotopic g (compose (compose φ f) φ')

/-- Homotopic maps have one root value. -/
theorem IsRootNormal.of_isHomotopic (hD' : D'.IsUncoloured) {d' : ℤ}
    {f : GradedChainMap N D D' d} {g : GradedChainMap N D D' d'}
    (h : FoamKom.IsHomotopic f g) (hg : IsRootNormal p g) : IsRootNormal p f := fun hD a => by
  rw [Window.monochromeValue_eq_of_isHomotopic hD hD' a h]
  exact hg hD a

/-- **Rigidity is carried.** -/
theorem Carries.isRigidAt (hD : D.IsUncoloured) (hD' : D'.IsUncoloured)
    (hD₀' : D₀'.IsUncoloured) (h : Carries N D D' U m D₀ D₀' U₀ m₀ d)
    (h₀ : IsRigidAt N D₀ D₀' U₀ m₀ d) : IsRigidAt N D D' U m d := by
  obtain ⟨p, q, φ, φ', hepi, hmono, hφ, hφ', hc⟩ := h
  intro r f g hf hg hfr hgr
  obtain ⟨f₀, hf₀, hfh⟩ := hc f hf
  obtain ⟨g₀, hg₀, hgh⟩ := hc g hg
  have key : ∀ {e : GradedChainMap N D D' d}, IsRootNormal r e →
      IsRootNormal (p + r + q) (compose (compose φ e) φ') := fun he =>
    (hφ.compose_isRootNormal hD hD' he).compose_isRootBalanced hD' hD₀' hφ'
  have h' := (homMk_eq_iff (X := ⟨D₀⟩) (Y := ⟨D₀'⟩)).2 ((hfh.symm.trans
    (h₀ (p + r + q) f₀ g₀ hf₀ hg₀ ((key hfr).of_isHomotopic hD₀' hfh)
      ((key hgr).of_isHomotopic hD₀' hgh))).trans hgh)
  simp only [homMk_compose (X := ⟨D₀⟩) (Y := ⟨D'⟩) (Z := ⟨D₀'⟩),
    homMk_compose (X := ⟨D₀⟩) (Y := ⟨D⟩) (Z := ⟨D'⟩), cancel_mono, cancel_epi] at h'
  exact (homMk_eq_iff (X := ⟨D⟩) (Y := ⟨D'⟩)).1 h'

/-- Carrying composes. -/
theorem Carries.trans (hD₀ : D₀.IsUncoloured) (hD₀' : D₀'.IsUncoloured)
    (h : Carries N D D' U m D₀ D₀' U₀ m₀ d) (h' : Carries N D₀ D₀' U₀ m₀ D₁ D₁' U₁ m₁ d) :
    Carries N D D' U m D₁ D₁' U₁ m₁ d := by
  obtain ⟨p, q, φ, φ', hepi, hmono, hφ, hφ', hc⟩ := h
  obtain ⟨p', q', ψ, ψ', hepi', hmono', hψ, hψ', hc'⟩ := h'
  refine ⟨p' + p, q + q', compose ψ φ, compose φ' ψ', ?_, ?_, hψ.compose hD₀ hφ,
    hφ'.compose hD₀' hψ', fun f hf => ?_⟩
  · rw [homMk_compose (X := ⟨D₁⟩) (Y := ⟨D₀⟩) (Z := ⟨D⟩)]
    exact epi_comp _ _
  · rw [homMk_compose (X := ⟨D'⟩) (Y := ⟨D₀'⟩) (Z := ⟨D₁'⟩)]
    exact mono_comp _ _
  obtain ⟨g, hg, hgh⟩ := hc f hf
  obtain ⟨e, he, heh⟩ := hc' g hg
  refine ⟨e, he, heh.trans (((hgh.compose_left ψ).compose_right ψ').trans ?_)⟩
  exact FoamKom.isHomotopic_of_eq (by ring) fun i => by
    simp only [compose, LinearMap.comp_assoc]

/-- The identity is balanced. -/
theorem isRootBalanced_identity (D : DrawnDiagram) :
    IsRootBalanced 0 (FoamKom.identity N D) := fun hD hD' a => by
  rw [rootFactor_self hD]
  refine ⟨fun v _ => ?_, ?_⟩
  · rw [one_mul]
    exact congrArg _ (extendedMap_id v)
  · show extendedMap _ (FoamKom.identity N D |>.toFun 0) _ - _ ∈ _
    rw [one_smul, show extendedMap (RatFunInt N) ((FoamKom.identity N D).toFun 0)
      (monochromeCycle hD a) = monochromeCycle hD a from extendedMap_id _, sub_self]
    exact zero_mem _

/-- A balanced equivalence into the source carries tangle maps if composed with it they are
tangle maps. -/
theorem Carries.source {φ : GradedChainMap N D₀ D 0} {ψ : GradedChainMap N D D₀ 0}
    (hψ : ψ.IsHomotopyInverse φ) (hφ : IsRootBalanced p φ)
    (h : ∀ f : GradedChainMap N D D' d, IsTangleMap U m f →
      ∃ g : GradedChainMap N D₀ D' d, IsTangleMap U₀ m₀ g ∧
        FoamKom.IsHomotopic g (compose φ f)) :
    Carries N D D' U m D₀ D' U₀ m₀ d := by
  refine ⟨p, 0, φ, FoamKom.identity N D', ?_, ?_, hφ, isRootBalanced_identity D', fun f hf => ?_⟩
  · exact SplitEpi.epi ⟨homMk (X := ⟨D⟩) (Y := ⟨D₀⟩) ψ,
      (homMk_comp_of_isHomotopyInverse (X := ⟨D⟩) (Y := ⟨D₀⟩) hψ).1⟩
  · rw [homMk_identity ⟨D'⟩]
    infer_instance
  · obtain ⟨g, hg, hgh⟩ := h f hf
    exact ⟨g, hg, hgh.trans (FoamKom.isHomotopic_of_eq (by ring) fun i =>
      (LinearMap.id_comp _).symm)⟩

/-- A balanced equivalence out of the target carries tangle maps if composed with it they are
tangle maps. -/
theorem Carries.target {φ : GradedChainMap N D' D₀' 0} {ψ : GradedChainMap N D₀' D' 0}
    (hψ : φ.IsHomotopyInverse ψ) (hφ : IsRootBalanced q φ)
    (h : ∀ f : GradedChainMap N D D' d, IsTangleMap U m f →
      ∃ g : GradedChainMap N D D₀' d, IsTangleMap U₀ m₀ g ∧
        FoamKom.IsHomotopic g (compose f φ)) :
    Carries N D D' U m D D₀' U₀ m₀ d := by
  refine ⟨0, q, FoamKom.identity N D, φ, ?_, ?_, isRootBalanced_identity D, hφ, fun f hf => ?_⟩
  · rw [homMk_identity ⟨D⟩]
    infer_instance
  · exact SplitMono.mono ⟨homMk (X := ⟨D₀'⟩) (Y := ⟨D'⟩) ψ,
      (homMk_comp_of_isHomotopyInverse (X := ⟨D'⟩) (Y := ⟨D₀'⟩) hψ).1⟩
  · obtain ⟨g, hg, hgh⟩ := h f hf
    exact ⟨g, hg, hgh.trans (FoamKom.isHomotopic_of_eq (by ring) fun i => by
      simp only [compose, FoamKom.identity, LinearMap.comp_id])⟩

/-- **Equivalences that commute with tangle maps carry them**: this is the step that glues strips
to the disc by a move outside it. -/
theorem Carries.of_natural {φ : GradedChainMap N D₀ D 0} {ψ : GradedChainMap N D D₀ 0}
    {φ' : GradedChainMap N D' D₀' 0} {ψ' : GradedChainMap N D₀' D' 0}
    (hψ : ψ.IsHomotopyInverse φ) (hψ' : φ'.IsHomotopyInverse ψ') (hφ : IsRootBalanced p φ)
    (hφ' : IsRootBalanced q φ')
    (h : ∀ f : GradedChainMap N D D' d, IsTangleMap U m f →
      ∃ g : GradedChainMap N D₀ D₀' d, IsTangleMap U₀ m₀ g ∧
        FoamKom.IsHomotopic (compose g ψ') (compose φ f)) :
    Carries N D D' U m D₀ D₀' U₀ m₀ d := by
  refine ⟨p, q, φ, φ', SplitEpi.epi ⟨homMk (X := ⟨D⟩) (Y := ⟨D₀⟩) ψ,
      (homMk_comp_of_isHomotopyInverse (X := ⟨D⟩) (Y := ⟨D₀⟩) hψ).1⟩,
    SplitMono.mono ⟨homMk (X := ⟨D₀'⟩) (Y := ⟨D'⟩) ψ',
      (homMk_comp_of_isHomotopyInverse (X := ⟨D'⟩) (Y := ⟨D₀'⟩) hψ').1⟩,
    hφ, hφ', fun f hf => ?_⟩
  obtain ⟨g, hg, hgh⟩ := h f hf
  refine ⟨g, hg, (homMk_eq_iff (X := ⟨D₀⟩) (Y := ⟨D₀'⟩)).1 ?_⟩
  have h' := (homMk_eq_iff (X := ⟨D₀⟩) (Y := ⟨D'⟩)).2 hgh
  rw [homMk_compose (X := ⟨D₀⟩) (Y := ⟨D'⟩) (Z := ⟨D₀'⟩), ← h',
    homMk_compose (X := ⟨D₀⟩) (Y := ⟨D₀'⟩) (Z := ⟨D'⟩), Category.assoc,
    (homMk_comp_of_isHomotopyInverse (X := ⟨D'⟩) (Y := ⟨D₀'⟩) hψ').2, Category.comp_id]

end FloerLinks.TangleMaps

end
