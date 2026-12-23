/-
Values of capped systems between links of the 3-sphere.
-/
import Canon.Lemmas.Lasagna.GlTwo.Evaluation.Invariance
import Canon.Lemmas.Lasagna.GlTwo.Ball.Straighten
import Canon.Lemmas.Lasagna.GlTwo.Natural.Image
import Canon.Lemmas.Lasagna.GlTwo.Natural.Supported
import Canon.Lemmas.Lasagna.GlTwo.SphereTheoryExistence

/-!
# Values between links of the sphere

When the sections of a capped system and its top level are seen as fixed links of the 3-sphere
through moving diffeomorphisms, its values are multilinear maps between the homologies of these
links.  They do not depend on the heights at which classes are given, and are constant along
paths of parameters.

## Main definitions and results

* `CappedSystem.SphereEnds`: sections and top seen in the sphere.
* `SphereEnds.sphereValue`, `SphereEnds.sphereValue_eq`: the value, at any heights.
* `SphereEnds.sphereValue_invariant`: it is constant along paths of parameters.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace Lasagna.GlTwo

/-- A path whose levels are seen as one link of the sphere carries its classes to themselves. -/
theorem SphereTheory.transport_pathMap {k : Type} [Field k] {A : SpaceTheory k}
    (B : SphereTheory A) {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] {W : LevelFamily Q}
    {γ : ℝ → Q} (hγ : W.IsTransversal γ) {φ : ℝ → S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3}
    (hφ' : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun z : ℝ × S3 => (φ z.1).symm z.2)
    {K : RoundLink} (hK : ∀ u, ∃ N, W.IsLevelLink (γ u) N ∧ RoundLink.IsImage (φ u) N.round K)
    {L M : SpaceLink} (hL : W.IsLevelLink (γ 0) L) (hM : W.IsLevelLink (γ 1) M)
    {g₀ g₁ : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3} (e₀ : φ 0 = g₀) (e₁ : φ 1 = g₁)
    (h₀ : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) g₀)
    (h₁ : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) g₁)
    (i₀ : RoundLink.IsImage g₀ L.round K) (i₁ : RoundLink.IsImage g₁ M.round K) (n : ℤ)
    (y : A.space L n) :
    B.transport g₁ h₁ M.round K i₁ n ((B.chart M n).symm (A.pathMap hγ hL hM n y)) =
      B.transport g₀ h₀ L.round K i₀ n ((B.chart L n).symm y) := by
  subst e₀ e₁
  obtain ⟨S, hS⟩ := LevelFamily.exists_pathCobordism hγ hL hM
  rw [A.pathMap_eq hγ hL hM hS]
  -- the family from rest that moves the first level to all of them
  set G : ℝ → S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3 := fun u => (φ 0).trans (φ u).symm with hGdef
  have hG : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun z : ℝ × S3 => G z.1 z.2 :=
    hφ'.comp (contMDiff_fst.prodMk ((φ 0).contMDiff.comp contMDiff_snd))
  have hG1 : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) (G 1) :=
    h₀.diffeomorph_trans h₁.diffeomorph_symm
  have hLM : RoundLink.IsImage (G 1) L.round M.round := i₀.comp i₁.symm
  have key := B.transport_track' G hG (fun x => (φ 0).symm_apply_apply x) hG1 L M hLM S
    (fun t _ z => ?_) n ((B.chart L n).symm y)
  · have hz : B.transport (G 1) hG1 L.round M.round hLM n ((B.chart L n).symm y) =
        (B.chart M n).symm (A.map S n y) := by
      refine (B.chart M n).injective ?_
      rw [key, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
    rw [← hz, ← B.transport_trans' (G 1) (φ 1) hG1 h₁ (hG1.diffeomorph_trans h₁) _ _ _ hLM i₁
      (hLM.comp i₁)]
    exact B.transport_congr (fun x => by simp [G]) n _
  obtain ⟨N, hN, hNi⟩ := hK t
  rw [hS.1]
  show z ∈ {x | (γ t, x) ∈ W.carrier} ↔ _
  rw [← hN.1]
  constructor
  · intro hz
    obtain ⟨i, s, rfl⟩ := mem_iUnion.1 hz
    obtain ⟨e, θ, hθ⟩ := hNi
    obtain ⟨e', θ', hθ'⟩ := i₀.symm
    refine ⟨Knot.stereoInv (L.2 (e' (e i)) (θ' (e i) (θ i s))),
      ⟨_, mem_iUnion.2 ⟨_, _, rfl⟩, rfl⟩, ?_⟩
    show (φ t).symm (φ 0 (Knot.stereoInv _)) = _
    rw [← round_apply L, ← (hθ' (e i)).2.2.2, (φ 0).apply_symm_apply, ← (hθ i).2.2.2 s,
      round_apply, (φ t).symm_apply_apply]
  · rintro ⟨_, ⟨y', hy', rfl⟩, e'⟩
    obtain ⟨i, s, rfl⟩ := mem_iUnion.1 hy'
    obtain ⟨e, θ, hθ⟩ := i₀
    obtain ⟨f, ψ, hψ⟩ := hNi.symm
    refine mem_iUnion.2 ⟨f (e i), ψ (e i) (θ i s), Knot.stereoInv_injective ?_⟩
    rw [← e', ← round_apply, ← (hψ (e i)).2.2.2, ← (hθ i).2.2.2, round_apply]
    rfl

namespace CappedSystem

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {ι : Type}

/-- The sections of a capped system and its level at height `τ` seen as fixed links of the sphere
through moving diffeomorphisms. -/
structure SphereEnds [DecidableEq ι] (X : CappedSystem P ι) (τ : ℝ) (K : ι → RoundLink)
    (R : RoundLink) where
  /-- The height is a level above all the points. -/
  isLevel' : ∀ p, X.IsLevel ∅ (p, τ)
  /-- How a section is seen. -/
  input : ι → P × ℝ → S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3
  /-- This keeps the orientation. -/
  input_preserves' : ∀ i q, q ∈ (X.sect i).dom →
    (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) (input i q)
  /-- Its inverse moves smoothly along smooth paths in the cap. -/
  input_smooth' : ∀ i (γ : ℝ → P × ℝ), ContDiff ℝ ∞ γ → (∀ u, γ u ∈ (X.sect i).dom) →
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ (fun z : ℝ × S3 => (input i (γ z.1)).symm z.2)
  /-- A section is seen as the given link. -/
  input_image' : ∀ i q, q ∈ (X.sect i).dom → ∀ M, (X.sect i).IsLevelLink q M →
    RoundLink.IsImage (input i q) M.round (K i)
  /-- How the top level is seen. -/
  output : P → S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3
  /-- This keeps the orientation. -/
  output_preserves' : ∀ p,
    (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) (output p)
  /-- Its inverse moves smoothly along smooth paths. -/
  output_smooth' : ∀ (c : ℝ → P), ContDiff ℝ ∞ c →
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ (fun z : ℝ × S3 => (output (c z.1)).symm z.2)
  /-- The top level is seen as the given link. -/
  output_image' : ∀ p M, (X.family ∅).IsLevelLink (p, τ) M →
    RoundLink.IsImage (output p) M.round R

namespace SphereEnds

variable [DecidableEq ι] {X : CappedSystem P ι} {τ : ℝ} {K : ι → RoundLink} {R : RoundLink}
  (E : X.SphereEnds τ K R) {k : Type} [Field k] {A : SpaceTheory k} (B : SphereTheory A)
  (Bp : BallProduct A) {p : P} {d : ι → ℤ} {r : ι → ℕ} {m : ℤ}

/-- The class at a height of the cap of a class of the link of the sphere. -/
def sectClass {i : ι} {q : P × ℝ} (hq : q ∈ (X.sect i).dom) (n : ℤ) :
    B.space (K i) n →ₗ[k] A.space (X.sectLink hq) n :=
  ((B.transport (E.input i q) (E.input_preserves' i q hq) (X.sectLink hq).round (K i)
    (E.input_image' i q hq _ (X.isLevelLink_sectLink hq)) n).symm.trans
      (B.chart (X.sectLink hq) n)).toLinearMap

/-- The class in the sphere of a class of the top level. -/
def topClass (p : P) (n : ℤ) : A.space (X.link (E.isLevel' p)) n →ₗ[k] B.space R n :=
  ((B.chart (X.link (E.isLevel' p)) n).symm.trans
    (B.transport (E.output p) (E.output_preserves' p) (X.link (E.isLevel' p)).round R
      (E.output_image' p _ (X.isLevelLink_link (E.isLevel' p))) n)).toLinearMap

/-- The middle of a cap. -/
theorem mid_mem (i : ι) (p : P) : (p, X.height i p + X.cap i p / 2) ∈ (X.sect i).dom := by
  rw [X.dom_sect']
  exact ⟨by linarith [X.cap_pos' i p], by linarith [X.cap_pos' i p]⟩

variable [Fintype ι] [FiniteDimensional ℝ P]

/-- The value at a parameter, between links of the sphere. -/
def sphereValue (p : P) (r : ι → ℕ) (e : ∑ i, d i = m) :
    MultilinearMap k (fun i => B.space (K i) (d i)) (B.space R m) :=
  (E.topClass B p m).compMultilinearMap
    ((X.value Bp (fun i => mid_mem i p) (E.isLevel' p) r e).compLinearMap
      fun i => E.sectClass B (mid_mem i p) (d i))

omit [Fintype ι] [FiniteDimensional ℝ P] in
/-- Moves along a cap keep the classes of the sphere. -/
theorem sectMove_sectClass {i : ι} {a b : ℝ} (ha : (p, a) ∈ (X.sect i).dom)
    (hb : (p, b) ∈ (X.sect i).dom) (n : ℤ) (x : B.space (K i) n) :
    X.sectMove A ha hb n (E.sectClass B ha n x) = E.sectClass B hb n x := by
  have s' := E.input_smooth' i _ (contDiff_slabPath p a b) (X.slabPath_mem_sect_dom ha hb)
  have key := B.transport_pathMap (W := X.sect i) (X.isTransversal_sect_slabPath ha hb)
    (φ := fun u => E.input i (slabPath p a b u)) s' (K := K i)
    (fun u => ⟨_, X.isLevelLink_sectLink (X.slabPath_mem_sect_dom ha hb u),
      E.input_image' i _ (X.slabPath_mem_sect_dom ha hb u) _ (X.isLevelLink_sectLink _)⟩)
    (L := X.sectLink ha) (M := X.sectLink hb)
    (by rw [slabPath_zero]; exact X.isLevelLink_sectLink ha)
    (by rw [slabPath_one]; exact X.isLevelLink_sectLink hb)
    (g₀ := E.input i (p, a)) (g₁ := E.input i (p, b)) (by rw [slabPath_zero]) (by rw [slabPath_one])
    (E.input_preserves' i _ ha) (E.input_preserves' i _ hb)
    (E.input_image' i _ ha _ (X.isLevelLink_sectLink ha))
    (E.input_image' i _ hb _ (X.isLevelLink_sectLink hb)) n (E.sectClass B ha n x)
  refine (B.chart (X.sectLink hb) n).symm.injective ?_
  refine (B.transport _ (E.input_preserves' i _ hb) (X.sectLink hb).round (K i)
    (E.input_image' i _ hb _ (X.isLevelLink_sectLink hb)) n).injective ?_
  refine key.trans ?_
  simp [sectClass]

/-- **The value may be computed at any heights of the caps.** -/
theorem sphereValue_eq (hr : Function.Injective r) (e : ∑ i, d i = m) {a : ι → ℝ}
    (ha : ∀ i, (p, a i) ∈ (X.sect i).dom) (v : ∀ i, B.space (K i) (d i)) :
    E.sphereValue B Bp p r e v =
      E.topClass B p m
        (X.value Bp ha (E.isLevel' p) r e fun i => E.sectClass B (ha i) (d i) (v i)) := by
  show E.topClass B p m (X.value Bp (fun i => mid_mem i p) (E.isLevel' p) r e _) = _
  congr 1
  rw [← X.value_sectMove Bp (fun i => mid_mem i p) (E.isLevel' p) hr e ha]
  simp only [E.sectMove_sectClass B]

/-- **The value is constant along paths of parameters.** -/
theorem sphereValue_invariant {c : ℝ → P} (hc : ContDiff ℝ ∞ c)
    (hrest : ∃ ε > 0, (∀ u < ε, c u = c 0) ∧ ∀ u > 1 - ε, c u = c 1)
    (hr : Function.Injective r) (e : ∑ i, d i = m) :
    E.sphereValue B Bp (c 1) r e = E.sphereValue B Bp (c 0) r e := by
  ext v
  obtain ⟨η, hη, hcap⟩ := X.exists_margin hc.continuous hrest
  have hα := X.isTransversal_margin hc hrest hη hcap
  have hdom : ∀ i u, (c u, X.height i (c u) + η) ∈ (X.sect i).dom := fun i u => (hα i).2.2.1 u
  have hin : ∀ i, A.pathMap (hα i) (X.isLevelLink_sectLink (hdom i 0))
      (X.isLevelLink_sectLink (hdom i 1)) (d i) (E.sectClass B (hdom i 0) (d i) (v i)) =
        E.sectClass B (hdom i 1) (d i) (v i) := fun i => by
    have s' := E.input_smooth' i _ (hα i).1 (hdom i)
    refine (B.chart (X.sectLink (hdom i 1)) (d i)).symm.injective ?_
    refine (B.transport _ (E.input_preserves' i _ (hdom i 1)) (X.sectLink (hdom i 1)).round (K i)
      (E.input_image' i _ (hdom i 1) _ (X.isLevelLink_sectLink _)) (d i)).injective ?_
    refine (B.transport_pathMap (W := X.sect i) (hα i)
      (φ := fun u => E.input i (c u, X.height i (c u) + η)) s' (K := K i)
      (fun u => ⟨_, X.isLevelLink_sectLink (hdom i u),
        E.input_image' i _ (hdom i u) _ (X.isLevelLink_sectLink _)⟩)
      (X.isLevelLink_sectLink (hdom i 0)) (X.isLevelLink_sectLink (hdom i 1)) rfl rfl
      (E.input_preserves' i _ (hdom i 0)) (E.input_preserves' i _ (hdom i 1))
      (E.input_image' i _ (hdom i 0) _ (X.isLevelLink_sectLink _))
      (E.input_image' i _ (hdom i 1) _ (X.isLevelLink_sectLink _)) (d i) _).trans ?_
    simp [sectClass]
  rw [E.sphereValue_eq B Bp hr e (fun i => hdom i 1), E.sphereValue_eq B Bp hr e fun i => hdom i 0]
  have key := X.value_invariant Bp hc hrest (fun u => E.isLevel' (c u)) hα hdom hr e
    fun i => E.sectClass B (hdom i 0) (d i) (v i)
  simp only [hin] at key
  rw [← key]
  have s' := E.output_smooth' c hc
  exact B.transport_pathMap (W := X.family ∅)
    (LevelFamily.isTransversal_of_isRegular (γ := fun u => (c u, τ)) (hc.prodMk contDiff_const)
      (rest_sweepPath hrest) fun u => (E.isLevel' (c u)).isRegular)
    (φ := fun u => E.output (c u)) s' (K := R)
    (fun u => ⟨_, X.isLevelLink_link (E.isLevel' (c u)),
      E.output_image' (c u) _ (X.isLevelLink_link _)⟩)
    (X.isLevelLink_link (E.isLevel' (c 0))) (X.isLevelLink_link (E.isLevel' (c 1))) rfl rfl
    (E.output_preserves' _) (E.output_preserves' _)
    (E.output_image' _ _ (X.isLevelLink_link _)) (E.output_image' _ _ (X.isLevelLink_link _)) m _

end SphereEnds

end CappedSystem

end Lasagna.GlTwo

end
