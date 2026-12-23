/-
The lasagna machine over a commutative ring: sphere value (theories of links).
-/
import Canon.Lemmas.Lasagna.GlTwo.Evaluation.SphereValue
import Canon.Lemmas.KhovanovStudies.RingMachine.Theory.Evaluation.Invariance
import Canon.Lemmas.KhovanovStudies.RingMachine.Theory.Natural.Supported
import Canon.Lemmas.KhovanovStudies.RingMachine.Theory.SphereTheoryExistence

/-!
# Over a commutative ring: sphere value

The statements of
`Canon.Lemmas.Lasagna.GlTwo.Evaluation.SphereValue`
for theories with coefficients in a commutative ring.

Route: the proofs given there for a field, with signs written as `negOnePow` and the Künneth
maps asked to be injective, and bijective when one factor is flat.

## Main definitions and results

* `SphereTheory.transport_pathMap`: a path whose levels are seen as one link of the sphere carries
  its classes to themselves.
* `CappedSystem.SphereEnds.sectClass`: the class at a height of the cap of a class of the link of
  the sphere.
* `CappedSystem.SphereEnds.topClass`: the class in the sphere of a class of the top level.
* `CappedSystem.SphereEnds.sectMove_sectClass`: moves along a cap keep the classes of the sphere.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

open Lasagna Lasagna.GlTwo

namespace KhovanovStudies.RingMachine

/-- A path whose levels are seen as one link of the sphere carries its classes to themselves. -/
theorem SphereTheory.transport_pathMap {k : Type} [CommRing k] {A : SpaceTheory k}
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

open Lasagna.GlTwo.CappedSystem

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {ι : Type}

namespace SphereEnds

open Lasagna.GlTwo.CappedSystem.SphereEnds

variable [DecidableEq ι] {X : CappedSystem P ι} {τ : ℝ} {K : ι → RoundLink} {R : RoundLink}
  (E : X.SphereEnds τ K R) {k : Type} [CommRing k] {A : SpaceTheory k} (B : SphereTheory A)
  {p : P} {d : ι → ℤ} {r : ι → ℕ} {m : ℤ}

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

variable [Fintype ι] [FiniteDimensional ℝ P]

omit [Fintype ι] [FiniteDimensional ℝ P] in
/-- Moves along a cap keep the classes of the sphere. -/
theorem sectMove_sectClass {i : ι} {a b : ℝ} (ha : (p, a) ∈ (X.sect i).dom)
    (hb : (p, b) ∈ (X.sect i).dom) (n : ℤ) (x : B.space (K i) n) :
    CappedSystem.sectMove X A ha hb n (CappedSystem.SphereEnds.sectClass E B ha n x) =
        CappedSystem.SphereEnds.sectClass E B hb n x := by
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
    (E.input_image' i _ hb _ (X.isLevelLink_sectLink hb)) n
        (CappedSystem.SphereEnds.sectClass E B ha n x)
  refine (B.chart (X.sectLink hb) n).symm.injective ?_
  refine (B.transport _ (E.input_preserves' i _ hb) (X.sectLink hb).round (K i)
    (E.input_image' i _ hb _ (X.isLevelLink_sectLink hb)) n).injective ?_
  refine key.trans ?_
  simp [sectClass]

end SphereEnds

end CappedSystem

end KhovanovStudies.RingMachine

end
