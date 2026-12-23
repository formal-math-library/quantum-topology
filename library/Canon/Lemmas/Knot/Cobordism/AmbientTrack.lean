/-
The surfaces swept out by ambient isotopies of links are invertible up to isotopy.
-/
import Canon.Knot.CobordismCategory
import Canon.Lemmas.Knot.Cobordism.TranslationTrack
import Canon.Lemmas.Knot.Cobordism.Symm
import Canon.Lemmas.Knot.Reparam
import Canon.Lemmas.Knot.SmoothIsotopyExtension
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# The track of an ambient isotopy

An ambient isotopy of `ℝ³` that carries the link `L` to the link `L'` sweeps out a link cobordism
from `L` to `L'`.  Followed by, or preceded by, the same surface seen backwards in time it is
isotopic to a product cobordism, by the diffeomorphisms `(x, t) ↦ (ψ (u * β t) x, t)` of space-time.
Hence isotopic links are isomorphic objects of the category of link cobordisms.

## Main results

* `Knot.AmbientMotion`: a smooth family of diffeomorphisms with smooth inverses, starting at the
  identity.
* `Knot.AmbientMotion.isotopic_cylinder`: a cobordism whose levels are the moved copies of one
  link, the motion vanishing at both ends, is isotopic to the product cobordism.
* `Knot.AmbientMotion.trackIso`: the track of a motion is invertible in `Knot.LinkCob`.
* `Knot.AmbientMotion.exists_of_isotopic`: isotopic links are the two ends of a motion.
* `Knot.AmbientMotion.nonempty_homeomorph_surface_conj`: composing with tracks keeps the surface
  up to homeomorphism.
-/

open scoped Manifold ContDiff Topology
open CategoryTheory

noncomputable section

namespace Knot

/-- A smooth motion of space: maps `toFun a` for every real `a`, smooth in `(a, x)`, with inverse
maps `invFun a` that are smooth in `(a, x)` as well, the map at `0` being the identity. -/
structure AmbientMotion where
  /-- The maps. -/
  toFun : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)
  /-- The inverse maps. -/
  invFun : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)
  /-- The maps are smooth in both variables. -/
  contDiff_toFun : ContDiff ℝ ∞ fun p : ℝ × (EuclideanSpace ℝ (Fin 3)) => toFun p.1 p.2
  /-- The inverse maps are smooth in both variables. -/
  contDiff_invFun : ContDiff ℝ ∞ fun p : ℝ × (EuclideanSpace ℝ (Fin 3)) => invFun p.1 p.2
  /-- The inverse map undoes the map. -/
  left_inv : ∀ a x, invFun a (toFun a x) = x
  /-- The map undoes the inverse map. -/
  right_inv : ∀ a x, toFun a (invFun a x) = x
  /-- The motion starts at the identity. -/
  map_zero : ∀ x, toFun 0 x = x

/-- Isotopic cobordisms have homeomorphic surfaces. -/
theorem LinkCobordism.IsotopicB.nonempty_surface_homeomorph {m n : ℕ}
    {L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
    {L' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    {S S' : LinkCobordism L L'}
    (h : S.IsotopicB S') : Nonempty (S.surface ≃ₜ S'.surface) := by
  obtain ⟨ψ, -, -, hfix, him, -⟩ := h
  have hpre : (ψ 1) ⁻¹' {p | 0 ≤ p.2 ∧ p.2 ≤ 1} = {p | 0 ≤ p.2 ∧ p.2 ≤ 1} := by
    ext p
    show 0 ≤ (ψ 1 p).2 ∧ (ψ 1 p).2 ≤ 1 ↔ 0 ≤ p.2 ∧ p.2 ≤ 1
    by_cases hp : p.2 ≤ 0 ∨ 1 ≤ p.2
    · rw [hfix 1 p hp]
    · have hq : ¬((ψ 1 p).2 ≤ 0 ∨ 1 ≤ (ψ 1 p).2) := fun hq =>
        hp (by rwa [(ψ 1).injective (hfix 1 (ψ 1 p) hq)] at hq)
      push Not at hp hq
      exact iff_of_true ⟨hq.1.le, hq.2.le⟩ ⟨hp.1.le, hp.2.le⟩
  refine ⟨((ψ 1).toHomeomorph.image _).trans (Homeomorph.setCongr ?_)⟩
  show ψ 1 '' (S.carrier ∩ {p | 0 ≤ p.2 ∧ p.2 ≤ 1}) = _
  conv_lhs => rw [← hpre]
  rw [Set.image_inter_preimage, him]
  rfl

namespace AmbientMotion

variable (ψ : AmbientMotion)

/-- Each map of a motion is smooth. -/
theorem contDiff_stage (a : ℝ) : ContDiff ℝ ∞ (ψ.toFun a) :=
  ψ.contDiff_toFun.comp (contDiff_const.prodMk contDiff_id)

/-- Each inverse map of a motion is smooth. -/
theorem contDiff_stageInv (a : ℝ) : ContDiff ℝ ∞ (ψ.invFun a) :=
  ψ.contDiff_invFun.comp (contDiff_const.prodMk contDiff_id)

/-- The differential of each map of a motion is injective. -/
theorem fderiv_ne_zero (a : ℝ) (x : EuclideanSpace ℝ (Fin 3)) {v : EuclideanSpace ℝ (Fin 3)}
    (hv : v ≠ 0) :
    fderiv ℝ (ψ.toFun a) x v ≠ 0 := by
  intro h
  have h₁ : HasFDerivAt (ψ.toFun a) (fderiv ℝ (ψ.toFun a) x) x :=
    ((ψ.contDiff_stage a).differentiable (by simp) x).hasFDerivAt
  have h₂ : HasFDerivAt (ψ.invFun a) (fderiv ℝ (ψ.invFun a) (ψ.toFun a x)) (ψ.toFun a x) :=
    ((ψ.contDiff_stageInv a).differentiable (by simp) _).hasFDerivAt
  have h₃ := h₂.comp x h₁
  rw [show ψ.invFun a ∘ ψ.toFun a = id from funext (ψ.left_inv a)] at h₃
  have h₄ := congrArg (fun A : EuclideanSpace ℝ (Fin 3) →L[ℝ] (EuclideanSpace ℝ (Fin 3)) => A v)
      (h₃.unique (hasFDerivAt_id x))
  simp only [ContinuousLinearMap.comp_apply, h, ContinuousLinearMap.id_apply] at h₄
  exact hv (h₄.symm.trans (ContinuousLinearMap.map_zero _))

variable {n : ℕ}

/-- A link moved by the map of time `a` of a motion. -/
def moveLink (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) (a : ℝ) : Link
    𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n :=
  Link.ofContDiff (fun i t => ψ.toFun a (L i t))
    (fun i => (ψ.contDiff_stage a).comp (L.contDiff i))
    (fun i t => congrArg (ψ.toFun a) (L.periodic i t))
    (fun i t => by
      have h : HasDerivAt (fun s => ψ.toFun a (L i s))
          (fderiv ℝ (ψ.toFun a) (L i t) (deriv (L i) t)) t :=
        ((ψ.contDiff_stage a).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
          ((L.contDiff i).differentiable (by simp) t).hasDerivAt
      rw [h.deriv]
      exact ψ.fderiv_ne_zero a _ (L.deriv_ne_zero i t))
    (fun _ _ _ _ h => L.injective
      ((Function.LeftInverse.injective (ψ.left_inv a)) h))

/-- The points of a moved link. -/
@[simp] theorem moveLink_apply
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) (a : ℝ) (i : Fin n)
    (t : ℝ) :
    ψ.moveLink L a i t = ψ.toFun a (L i t) := rfl

/-- A link moved by the map of time `0` is itself. -/
theorem moveLink_zero (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) :
    ψ.moveLink L 0 = L :=
  Link.ext fun i t => ψ.map_zero (L i t)

/-- The points of space on a moved link are the images of the points of the link. -/
theorem mem_carrier_moveLink (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (a : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    x ∈ (ψ.moveLink L a).carrier ↔ ψ.invFun a x ∈ L.carrier := by
  constructor
  · intro hx
    obtain ⟨i, s, rfl⟩ := Set.mem_iUnion.1 hx
    exact Set.mem_iUnion.2 ⟨i, s, (ψ.left_inv a _).symm⟩
  · intro hx
    obtain ⟨i, s, hs⟩ := Set.mem_iUnion.1 hx
    exact Set.mem_iUnion.2 ⟨i, s, (congrArg (ψ.toFun a) hs).trans (ψ.right_inv a x)⟩

/-- A link moved along a smooth function of the time is a smooth family of links. -/
theorem contDiff_moveLink (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ)
    (i : Fin n) : ContDiff ℝ ∞ fun p : ℝ × ℝ => ψ.moveLink L (θ p.1) i p.2 :=
  ψ.contDiff_toFun.comp ((hθ.comp contDiff_fst).prodMk ((L.contDiff i).comp contDiff_snd))

/-- The diffeomorphism `(x, t) ↦ (ψ (u * β t) x, t)` of space-time. -/
def levelDiffeo {β : ℝ → ℝ} (hβ : ContDiff ℝ ∞ β) (u : ℝ) :
    ((EuclideanSpace ℝ (Fin 3)) × ℝ) ≃ₘ⟮𝓘(ℝ, (EuclideanSpace ℝ (Fin 3)) × ℝ),
    𝓘(ℝ, (EuclideanSpace ℝ (Fin 3)) × ℝ)⟯ ((EuclideanSpace ℝ (Fin 3)) × ℝ) where
  toFun p := (ψ.toFun (u * β p.2) p.1, p.2)
  invFun p := (ψ.invFun (u * β p.2) p.1, p.2)
  left_inv _ := Prod.ext (ψ.left_inv _ _) rfl
  right_inv _ := Prod.ext (ψ.right_inv _ _) rfl
  contMDiff_toFun := contMDiff_iff_contDiff.2 ((ψ.contDiff_toFun.comp
    ((contDiff_const.mul (hβ.comp contDiff_snd)).prodMk contDiff_fst)).prodMk contDiff_snd)
  contMDiff_invFun := contMDiff_iff_contDiff.2 ((ψ.contDiff_invFun.comp
    ((contDiff_const.mul (hβ.comp contDiff_snd)).prodMk contDiff_fst)).prodMk contDiff_snd)

/-- The values of the level diffeomorphism. -/
theorem levelDiffeo_apply {β : ℝ → ℝ} (hβ : ContDiff ℝ ∞ β) (u : ℝ)
    (p : (EuclideanSpace ℝ (Fin 3)) × ℝ) :
    ψ.levelDiffeo hβ u p = (ψ.toFun (u * β p.2) p.1, p.2) := rfl

/-- The level diffeomorphism carries the product cobordism of a link onto the moved copies of
the link. -/
theorem image_levelDiffeo (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    {β : ℝ → ℝ} (hβ : ContDiff ℝ ∞ β) :
    ψ.levelDiffeo hβ 1 '' (LinkCobordism.cylinder L).carrier =
      {p | p.1 ∈ (ψ.moveLink L (β p.2)).carrier} := by
  ext ⟨x, t⟩
  rw [Set.mem_ofPred_eq, ψ.mem_carrier_moveLink]
  constructor
  · rintro ⟨⟨y, t'⟩, hy, he⟩
    rw [ψ.levelDiffeo_apply, one_mul] at he
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    rw [ψ.left_inv]
    exact hy
  · intro hx
    refine ⟨(ψ.invFun (β t) x, t), hx, ?_⟩
    rw [ψ.levelDiffeo_apply, one_mul, ψ.right_inv]

/-- A link cobordism from `L` to `L` whose level at every time `t` is `L` moved by the map of
time `β t`, for a smooth function `β` that vanishes outside `(0, 1)`, oriented by the velocity of
the moved link followed by the upward direction, is isotopic to the product cobordism. -/
theorem isotopic_cylinder (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    {β : ℝ → ℝ} (hβ : ContDiff ℝ ∞ β)
    (h0 : ∀ t ≤ 0, β t = 0) (h1 : ∀ t, 1 ≤ t → β t = 0) (T : LinkCobordism L L)
    (hc : ∀ x t, (x, t) ∈ T.carrier ↔ x ∈ (ψ.moveLink L (β t)).carrier)
    (hf : ∀ p, T.coframe p = collarCoframe ((ψ.moveLink L (β p.2)).velocityAt p.1)) :
    (LinkCobordism.cylinder L).IsotopicB T := by
  have him : ψ.levelDiffeo hβ 1 '' (LinkCobordism.cylinder L).carrier = T.carrier :=
    (ψ.image_levelDiffeo L hβ).trans (Set.ext fun p => (hc p.1 p.2).symm)
  refine ⟨ψ.levelDiffeo hβ, ?_, fun p => ?_, ?_, him, fun V φ hφ => ?_⟩
  · exact (ψ.contDiff_toFun.comp ((contDiff_fst.mul (hβ.comp (contDiff_snd.comp contDiff_snd))).prodMk
      (contDiff_fst.comp contDiff_snd))).prodMk (contDiff_snd.comp contDiff_snd)
  · rw [ψ.levelDiffeo_apply, zero_mul, ψ.map_zero]
  · rintro u p (hp | hp)
    · rw [ψ.levelDiffeo_apply, h0 _ hp, mul_zero, ψ.map_zero]
    · rw [ψ.levelDiffeo_apply, h1 _ hp, mul_zero, ψ.map_zero]
  · have key := hφ.comp_homeomorph (ψ.levelDiffeo hβ 1).toHomeomorph
      (ψ.levelDiffeo hβ 1).contDiff (c' := T.coframe) (fun q hq => by
        show 0 < wedge (T.coframe (ψ.levelDiffeo hβ 1 (φ q)))
          (fderiv ℝ (ψ.levelDiffeo hβ 1) (φ q) (fderiv ℝ φ q (1, 0)))
          (fderiv ℝ (ψ.levelDiffeo hβ 1) (φ q) (fderiv ℝ φ q (0, 1)))
        obtain ⟨i, s, hs⟩ := Set.mem_iUnion.1 (hφ.mapsTo hq)
        have hcyl : IsPositiveChart (LinkCobordism.cylinder L).carrier
            (LinkCobordism.cylinder L).coframe
            (Set.Ioo (s - Real.pi) (s + Real.pi) ×ˢ Set.univ)
            (fun r : ℝ × ℝ => (L i r.1, r.2)) :=
          isPositiveChart_cylinderMap L _ i isOpen_univ s le_rfl fun τ _ s' => by
            show 0 < wedge (collarCoframe (L.velocityAt (L i s'))) _ _
            rw [L.velocityAt_apply]
            exact wedge_collarCoframe_pos (L.deriv_ne_zero i s')
        have hr : (s, (φ q).2) ∈ Set.Ioo (s - Real.pi) (s + Real.pi) ×ˢ (Set.univ : Set ℝ) :=
          ⟨⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, Set.mem_univ _⟩
        have hqr : φ q = (L i s, (φ q).2) := Prod.ext hs.symm rfl
        obtain ⟨m, hm⟩ := hcyl.exists_wedge_eq_mul (hφ.differentiableAt hq)
          (Filter.eventually_of_mem (hφ.isOpen.mem_nhds hq) hφ.mapsTo) hr hqr
        have hmpos : 0 < m := by
          have e1 := hφ.wedge_pos hq
          have e2 := hcyl.wedge_pos hr
          rw [hm] at e1
          rw [hqr] at e1
          exact pos_of_mul_pos_left e1 e2.le
        have hΨd : ∀ p, DifferentiableAt ℝ (ψ.levelDiffeo hβ 1) p := fun p =>
          (ψ.levelDiffeo hβ 1).contDiff.differentiable (by simp) p
        let A : ((EuclideanSpace ℝ (Fin 3)) × ℝ) →L[ℝ] (EuclideanSpace ℝ (Fin 3)) × ℝ := fderiv ℝ
            (ψ.levelDiffeo hβ 1) (φ q)
        let ab := T.coframe (ψ.levelDiffeo hβ 1 (φ q))
        show 0 < wedge (ab.1.comp A, ab.2.comp A) (fderiv ℝ φ q (1, 0)) (fderiv ℝ φ q (0, 1))
        rw [hm]
        refine mul_pos hmpos ?_
        have htr := (isPositiveChart_traceMap (fun t => ψ.moveLink L (β t))
          (ψ.contDiff_moveLink L hβ) i s).wedge_pos hr
        have hcomp : (fun r : ℝ × ℝ => ((fun t => ψ.moveLink L (β t)) r.2 i r.1, r.2)) =
            (ψ.levelDiffeo hβ 1) ∘ fun r : ℝ × ℝ => (L i r.1, r.2) :=
          funext fun r => by
            show _ = (ψ.toFun (1 * β r.2) (L i r.1), r.2)
            rw [one_mul]
            rfl
        rw [hcomp, fderiv_comp _ (hΨd _) (hcyl.differentiableAt hr)] at htr
        show 0 < wedge ab (A (fderiv ℝ _ (s, (φ q).2) (1, 0)))
          (A (fderiv ℝ _ (s, (φ q).2) (0, 1)))
        have hab : ab = collarCoframe ((ψ.moveLink L (β (φ q).2)).velocityAt
            (ψ.moveLink L (β (φ q).2) i s)) := by
          show T.coframe _ = _
          rw [hf, ψ.levelDiffeo_apply, one_mul]
          rw [show (φ q).1 = L i s from hs.symm]
          rfl
        have hA : A = fderiv ℝ (ψ.levelDiffeo hβ 1) (L i s, (φ q).2) := by
          show fderiv ℝ _ (φ q) = _
          rw [← hqr]
        rw [hab, hA]
        exact htr)
    have hset : (ψ.levelDiffeo hβ 1).toHomeomorph '' (LinkCobordism.cylinder L).carrier =
        T.carrier := him
    rw [hset] at key
    exact key

variable {L L' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}

/-- The surface swept out by a link moved along the profile `trackProfile`. -/
def levelTrace (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) :
    LinkCobordism (ψ.moveLink L (LinkCobordism.trackProfile 0))
      (ψ.moveLink L (LinkCobordism.trackProfile 1)) :=
  LinkCobordism.ofFamily (fun t => ψ.moveLink L (LinkCobordism.trackProfile t))
    (ψ.contDiff_moveLink L LinkCobordism.contDiff_trackProfile) (ε := 1 / 3) (by norm_num)
    (fun t ht => by
      rw [LinkCobordism.trackProfile_of_le ht.le, LinkCobordism.trackProfile_of_le (by norm_num)])
    (fun t ht => by
      rw [LinkCobordism.trackProfile_of_ge (by linarith),
        LinkCobordism.trackProfile_of_ge (by norm_num)])

/-- The track of a motion that carries `L` to `L'` at time `1`: the cobordism from `L` to `L'`
whose level at time `t` is `L` moved by the map of time `trackProfile t`. -/
def track (h : ∀ i t, ψ.toFun 1 (L i t) = L' i t) : LinkCobordism L L' where
  carrier := {p | p.1 ∈ (ψ.moveLink L (LinkCobordism.trackProfile p.2)).carrier}
  coframe p := collarCoframe ((ψ.moveLink L (LinkCobordism.trackProfile p.2)).velocityAt p.1)
  exists_chart' := (ψ.levelTrace L).exists_chart'
  isCompact' := (ψ.levelTrace L).isCompact'
  bottom' := by
    refine ⟨1 / 3, by norm_num, fun t ht => ⟨fun x => ?_, fun i s => ?_⟩⟩
    · show x ∈ (ψ.moveLink L (LinkCobordism.trackProfile t)).carrier ↔ _
      rw [LinkCobordism.trackProfile_of_le ht.le, ψ.moveLink_zero]
    · show collarCoframe ((ψ.moveLink L (LinkCobordism.trackProfile t)).velocityAt (L i s)) = _
      rw [LinkCobordism.trackProfile_of_le ht.le, ψ.moveLink_zero, L.velocityAt_apply]
  top' := by
    have hL' : ψ.moveLink L 1 = L' := Link.ext fun i t => h i t
    refine ⟨1 / 3, by norm_num, fun t ht => ⟨fun x => ?_, fun i s => ?_⟩⟩
    · show x ∈ (ψ.moveLink L (LinkCobordism.trackProfile t)).carrier ↔ _
      rw [LinkCobordism.trackProfile_of_ge (by linarith), hL']
    · show collarCoframe ((ψ.moveLink L (LinkCobordism.trackProfile t)).velocityAt (L' i s)) = _
      rw [LinkCobordism.trackProfile_of_ge (by linarith), hL', L'.velocityAt_apply]

/-- The inverse of the map at time `0` is the identity. -/
theorem invFun_zero (x : EuclideanSpace ℝ (Fin 3)) : ψ.invFun 0 x = x :=
  (congrArg (ψ.invFun 0) (ψ.map_zero x)).symm.trans (ψ.left_inv 0 x)

/-- The part in the slab of a surface whose levels are moved copies of one link is homeomorphic to
the product cobordism of the link. -/
theorem nonempty_homeomorph_surface_levels (L : Link 𝓘(ℝ, (EuclideanSpace ℝ (Fin 3))) (EuclideanSpace ℝ (Fin 3)) n) {β : ℝ → ℝ}
    (hβ : ContDiff ℝ ∞ β) :
    Nonempty ((LinkCobordism.cylinder L).surface ≃ₜ
      ({p | p.1 ∈ (ψ.moveLink L (β p.2)).carrier} ∩ {p | 0 ≤ p.2 ∧ p.2 ≤ 1} : Set (EuclideanSpace ℝ (Fin 3) × ℝ))) := by
  set e := ψ.levelDiffeo hβ 1
  refine ⟨(e.toHomeomorph.image _).trans (Homeomorph.setCongr ?_)⟩
  show e '' ((LinkCobordism.cylinder L).carrier ∩ e ⁻¹' {p | 0 ≤ p.2 ∧ p.2 ≤ 1}) = _
  rw [Set.image_inter_preimage, ψ.image_levelDiffeo]

/-- A link and its image under a motion have homeomorphic product cobordisms. -/
theorem nonempty_homeomorph_surface_cylinder (h : ∀ i t, ψ.toFun 1 (L i t) = L' i t) :
    Nonempty ((LinkCobordism.cylinder L).surface ≃ₜ (LinkCobordism.cylinder L').surface) := by
  obtain ⟨e⟩ := ψ.nonempty_homeomorph_surface_levels L (contDiff_const (c := (1 : ℝ)))
  rw [show ψ.moveLink L 1 = L' from Link.ext h] at e
  exact ⟨e⟩

/-- A reversed track is homeomorphic to the product cobordism. -/
theorem nonempty_homeomorph_surface_reverse_track (h : ∀ i t, ψ.toFun 1 (L i t) = L' i t) :
    Nonempty ((LinkCobordism.cylinder L).surface ≃ₜ (ψ.track h).reverse.surface) :=
  ψ.nonempty_homeomorph_surface_levels L
    (LinkCobordism.contDiff_trackProfile.comp (contDiff_const.sub contDiff_id))

/-- The motion seen from its stage at time `1`. -/
def fromEnd : AmbientMotion where
  toFun a x := ψ.toFun (a + 1) (ψ.invFun 1 x)
  invFun a x := ψ.toFun 1 (ψ.invFun (a + 1) x)
  contDiff_toFun := ψ.contDiff_toFun.comp
    ((contDiff_fst.add contDiff_const).prodMk ((ψ.contDiff_stageInv 1).comp contDiff_snd))
  contDiff_invFun := (ψ.contDiff_stage 1).comp
    (ψ.contDiff_invFun.comp
      ((contDiff_fst.add (contDiff_const (c := (1 : ℝ)))).prodMk contDiff_snd))
  left_inv a x := by rw [ψ.left_inv, ψ.right_inv]
  right_inv a x := by rw [ψ.left_inv, ψ.right_inv]
  map_zero x := by rw [zero_add, ψ.right_inv]

/-- A link moved from the end of a motion. -/
theorem moveLink_fromEnd (h : ∀ i t, ψ.toFun 1 (L i t) = L' i t) (a : ℝ) :
    ψ.fromEnd.moveLink L' (a - 1) = ψ.moveLink L a :=
  Link.ext fun i t => by
    show ψ.toFun (a - 1 + 1) (ψ.invFun 1 (L' i t)) = ψ.toFun a (L i t)
    rw [← h, ψ.left_inv, sub_add_cancel]

open LinkCobordism in
/-- A track followed by the same surface seen backwards is isotopic to the product cobordism. -/
theorem isotopic_track_stack_reverse (h : ∀ i t, ψ.toFun 1 (L i t) = L' i t) :
    (cylinder L).IsotopicB ((ψ.track h).stack (ψ.track h).reverse) := by
  have hA : ∀ t : ℝ, t ≤ 1 / 2 →
      trackProfile (2 * t) * trackProfile (2 - 2 * t) = trackProfile (2 * t) := fun t ht => by
    rw [trackProfile_of_ge (t := 2 - 2 * t) (by linarith), mul_one]
  have hB : ∀ t : ℝ, 1 / 2 ≤ t →
      trackProfile (2 * t) * trackProfile (2 - 2 * t) = trackProfile (2 - 2 * t) := fun t ht => by
    rw [trackProfile_of_ge (t := 2 * t) (by linarith), one_mul]
  refine ψ.isotopic_cylinder L (β := fun t => trackProfile (2 * t) * trackProfile (2 - 2 * t))
    ((contDiff_trackProfile.comp (contDiff_const.mul contDiff_id)).mul
      (contDiff_trackProfile.comp (contDiff_const.sub (contDiff_const.mul contDiff_id))))
    (fun t ht => ?_) (fun t ht => ?_) _ (fun x t => ?_) (fun p => ?_)
  · show trackProfile (2 * t) * trackProfile (2 - 2 * t) = 0
    rw [trackProfile_of_le (t := 2 * t) (by linarith), zero_mul]
  · show trackProfile (2 * t) * trackProfile (2 - 2 * t) = 0
    rw [trackProfile_of_le (t := 2 - 2 * t) (by linarith), mul_zero]
  · show (t ≤ 1 / 2 ∧ x ∈ (ψ.moveLink L (trackProfile (2 * t))).carrier ∨
        1 / 2 ≤ t ∧ x ∈ (ψ.moveLink L (trackProfile (1 - (2 * t - 1)))).carrier) ↔
      x ∈ (ψ.moveLink L (trackProfile (2 * t) * trackProfile (2 - 2 * t))).carrier
    rw [show 1 - (2 * t - 1) = 2 - 2 * t by ring]
    constructor
    · rintro (⟨ht, hx⟩ | ⟨ht, hx⟩)
      · rwa [hA t ht]
      · rwa [hB t ht]
    · intro hx
      rcases le_total t (1 / 2) with ht | ht
      · exact Or.inl ⟨ht, by rwa [hA t ht] at hx⟩
      · exact Or.inr ⟨ht, by rwa [hB t ht] at hx⟩
  · show (if p.2 ≤ 1 / 2 then rescaleCoframe 2 (collarCoframe
          ((ψ.moveLink L (trackProfile (2 * p.2))).velocityAt p.1))
        else rescaleCoframe 2 (rescaleCoframe (-1) (collarCoframe
          ((ψ.moveLink L (trackProfile (1 - (2 * p.2 - 1)))).velocityAt p.1)))) =
      collarCoframe
        ((ψ.moveLink L (trackProfile (2 * p.2) * trackProfile (2 - 2 * p.2))).velocityAt p.1)
    rw [show 1 - (2 * p.2 - 1) = 2 - 2 * p.2 by ring]
    by_cases hp : p.2 ≤ 1 / 2
    · rw [if_pos hp, hA _ hp, rescaleCoframe_collarCoframe (by norm_num)]
    · rw [if_neg hp, hB _ (le_of_not_ge hp), rescaleCoframe_collarCoframe (by norm_num),
        rescaleCoframe_collarCoframe (by norm_num)]

open LinkCobordism in
/-- A track preceded by the same surface seen backwards is isotopic to the product cobordism. -/
theorem isotopic_reverse_stack_track (h : ∀ i t, ψ.toFun 1 (L i t) = L' i t) :
    (cylinder L').IsotopicB ((ψ.track h).reverse.stack (ψ.track h)) := by
  have hA : ∀ t : ℝ, t ≤ 1 / 2 →
      trackProfile (1 - 2 * t) + trackProfile (2 * t - 1) - 1 = trackProfile (1 - 2 * t) - 1 := by
    intro t ht
    rw [trackProfile_of_le (t := 2 * t - 1) (by linarith), add_zero]
  have hB : ∀ t : ℝ, 1 / 2 ≤ t →
      trackProfile (1 - 2 * t) + trackProfile (2 * t - 1) - 1 = trackProfile (2 * t - 1) - 1 := by
    intro t ht
    rw [trackProfile_of_le (t := 1 - 2 * t) (by linarith), zero_add]
  refine ψ.fromEnd.isotopic_cylinder L'
    (β := fun t => trackProfile (1 - 2 * t) + trackProfile (2 * t - 1) - 1)
    (((contDiff_trackProfile.comp (contDiff_const.sub (contDiff_const.mul contDiff_id))).add
      (contDiff_trackProfile.comp ((contDiff_const.mul contDiff_id).sub contDiff_const))).sub
        contDiff_const)
    (fun t ht => ?_) (fun t ht => ?_) _ (fun x t => ?_) (fun p => ?_)
  · show trackProfile (1 - 2 * t) + trackProfile (2 * t - 1) - 1 = 0
    rw [trackProfile_of_ge (t := 1 - 2 * t) (by linarith),
      trackProfile_of_le (t := 2 * t - 1) (by linarith)]
    norm_num
  · show trackProfile (1 - 2 * t) + trackProfile (2 * t - 1) - 1 = 0
    rw [trackProfile_of_le (t := 1 - 2 * t) (by linarith),
      trackProfile_of_ge (t := 2 * t - 1) (by linarith)]
    norm_num
  · show (t ≤ 1 / 2 ∧ x ∈ (ψ.moveLink L (trackProfile (1 - 2 * t))).carrier ∨
        1 / 2 ≤ t ∧ x ∈ (ψ.moveLink L (trackProfile (2 * t - 1))).carrier) ↔
      x ∈ (ψ.fromEnd.moveLink L'
        (trackProfile (1 - 2 * t) + trackProfile (2 * t - 1) - 1)).carrier
    constructor
    · rintro (⟨ht, hx⟩ | ⟨ht, hx⟩)
      · rwa [hA t ht, ψ.moveLink_fromEnd h]
      · rwa [hB t ht, ψ.moveLink_fromEnd h]
    · intro hx
      rcases le_total t (1 / 2) with ht | ht
      · exact Or.inl ⟨ht, by rwa [hA t ht, ψ.moveLink_fromEnd h] at hx⟩
      · exact Or.inr ⟨ht, by rwa [hB t ht, ψ.moveLink_fromEnd h] at hx⟩
  · show (if p.2 ≤ 1 / 2 then rescaleCoframe 2 (rescaleCoframe (-1) (collarCoframe
          ((ψ.moveLink L (trackProfile (1 - 2 * p.2))).velocityAt p.1)))
        else rescaleCoframe 2 (collarCoframe
          ((ψ.moveLink L (trackProfile (2 * p.2 - 1))).velocityAt p.1))) =
      collarCoframe ((ψ.fromEnd.moveLink L'
        (trackProfile (1 - 2 * p.2) + trackProfile (2 * p.2 - 1) - 1)).velocityAt p.1)
    by_cases hp : p.2 ≤ 1 / 2
    · rw [if_pos hp, hA _ hp, ψ.moveLink_fromEnd h, rescaleCoframe_collarCoframe (by norm_num),
        rescaleCoframe_collarCoframe (by norm_num)]
    · rw [if_neg hp, hB _ (le_of_not_ge hp), ψ.moveLink_fromEnd h,
        rescaleCoframe_collarCoframe (by norm_num)]

/-- A smooth family of diffeomorphisms that starts at the identity has smooth inverses jointly in
time and point, so it is a motion. -/
theorem exists_of_family (f : ℝ → (EuclideanSpace ℝ (Fin 3)) ≃ₘ^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)),
    𝓘(ℝ, EuclideanSpace ℝ (Fin 3))⟯ (EuclideanSpace ℝ (Fin 3)))
    (hf : ContDiff ℝ ∞ fun p : ℝ × (EuclideanSpace ℝ (Fin 3)) => f p.1 p.2) (hf0 : ∀ x, f 0 x = x) :
    ∃ ψ : AmbientMotion, ∀ a x, ψ.toFun a x = f a x := by
  set H : ℝ × (EuclideanSpace ℝ (Fin 3)) → ℝ × (EuclideanSpace ℝ (Fin 3)) := fun p =>
      (p.1, f p.1 p.2)
  set G : ℝ × (EuclideanSpace ℝ (Fin 3)) → ℝ × (EuclideanSpace ℝ (Fin 3)) := fun p =>
      (p.1, (f p.1).symm p.2)
  have hH : ContDiff ℝ ∞ H := contDiff_fst.prodMk hf
  have hGH : ∀ p, G (H p) = p := fun p => Prod.ext rfl ((f p.1).symm_apply_apply p.2)
  have hHG : ∀ p, H (G p) = p := fun p => Prod.ext rfl ((f p.1).apply_symm_apply p.2)
  -- the differential of `H` is injective, hence bijective
  have hinj : ∀ p, Function.Injective (fderiv ℝ H p) := by
    intro p
    refine (injective_iff_map_eq_zero _).2 ?_
    intro v hv
    have hd : HasFDerivAt H ((ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin 3))).prod
        (fderiv ℝ (fun q : ℝ × (EuclideanSpace ℝ (Fin 3)) => f q.1 q.2) p)) p :=
      hasFDerivAt_fst.prodMk (hf.differentiable (by simp) p).hasFDerivAt
    have hv' : ((ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin 3))).prod
        (fderiv ℝ (fun q : ℝ × (EuclideanSpace ℝ (Fin 3)) => f q.1 q.2) p)) v = 0 := by
      rw [← hd.fderiv]; exact hv
    simp only [ContinuousLinearMap.prod_apply, Prod.mk_eq_zero, ContinuousLinearMap.coe_fst'] at hv'
    have h2 : fderiv ℝ (f p.1) p.2 v.2 = 0 := by
      rw [SmoothPerturbation.fderiv_comp_prodMk
          (H := fun q : ℝ × (EuclideanSpace ℝ (Fin 3)) => f q.1 q.2) hf,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply]
      rw [show ((0 : ℝ), v.2) = v from Prod.ext hv'.1.symm rfl]
      exact hv'.2
    have h₁ : HasFDerivAt (f p.1) (fderiv ℝ (f p.1) p.2) p.2 :=
      ((f p.1).contDiff.differentiable (by simp) p.2).hasFDerivAt
    have h₂ : HasFDerivAt (f p.1).symm (fderiv ℝ (f p.1).symm (f p.1 p.2)) (f p.1 p.2) :=
      ((f p.1).symm.contDiff.differentiable (by simp) _).hasFDerivAt
    have h₃ := h₂.comp p.2 h₁
    rw [show ((f p.1).symm : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) ∘ f p.1 = id from
      funext fun x => (f p.1).symm_apply_apply x] at h₃
    have h₄ := congrArg (fun A : EuclideanSpace ℝ (Fin 3) →L[ℝ] (EuclideanSpace ℝ (Fin 3)) => A
        v.2) (h₃.unique (hasFDerivAt_id p.2))
    simp only [ContinuousLinearMap.comp_apply, h2, ContinuousLinearMap.id_apply] at h₄
    exact Prod.ext hv'.1 (h₄.symm.trans (ContinuousLinearMap.map_zero _))
  have he : ∀ p, ∃ e : (ℝ × (EuclideanSpace ℝ (Fin 3))) ≃L[ℝ] ℝ × (EuclideanSpace ℝ (Fin 3)),
      (e : (ℝ × (EuclideanSpace ℝ (Fin 3))) →L[ℝ] ℝ × (EuclideanSpace ℝ (Fin 3))) = fderiv ℝ H p :=
    fun p => ⟨(LinearEquiv.ofBijective (fderiv ℝ H p).toLinearMap
      ⟨hinj p, LinearMap.injective_iff_surjective.1 (hinj p)⟩).toContinuousLinearEquiv,
      ContinuousLinearMap.ext fun _ => rfl⟩
  have hopen : IsOpenMap H := by
    refine isOpenMap_iff_nhds_le.2 fun p => ?_
    obtain ⟨e, he⟩ := he p
    have hs : HasStrictFDerivAt H
        (e : (ℝ × (EuclideanSpace ℝ (Fin 3))) →L[ℝ] ℝ × (EuclideanSpace ℝ (Fin 3))) p := by
      rw [he]; exact hH.contDiffAt.hasStrictFDerivAt (by simp)
    exact hs.map_nhds_eq_of_equiv.ge
  let Hh : (ℝ × (EuclideanSpace ℝ (Fin 3))) ≃ₜ (ℝ × (EuclideanSpace ℝ (Fin 3))) :=
    Equiv.toHomeomorphOfContinuousOpen ⟨H, G, hGH, hHG⟩ hH.continuous hopen
  choose e he' using he
  have hG : ContDiff ℝ ∞ G := Hh.contDiff_symm
    (f₀' := e) (fun p => by rw [he']; exact (hH.differentiable (by simp) p).hasFDerivAt) hH
  exact ⟨⟨fun a x => f a x, fun a x => (f a).symm x, hf,
    contDiff_snd.comp hG, fun a x => (f a).symm_apply_apply x,
    fun a x => (f a).apply_symm_apply x, hf0⟩, fun _ _ => rfl⟩

open LinkCobordism in
/-- A cobordism preceded by a reversed track and followed by a track has a surface homeomorphic to
its own. -/
theorem nonempty_homeomorph_surface_conj {m : ℕ}
    {M M' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m} (φ : AmbientMotion)
    (h : ∀ i t, ψ.toFun 1 (L i t) = L' i t) (h' : ∀ i t, φ.toFun 1 (M i t) = M' i t)
    (S : LinkCobordism L M) :
    Nonempty (S.surface ≃ₜ ((ψ.track h).reverse.stack (S.stack (φ.track h'))).surface) := by
  obtain ⟨e₁⟩ := (LinkCobordism.isotopic_stack_cylinder S).nonempty_surface_homeomorph
  obtain ⟨e₂⟩ :=
    (LinkCobordism.isotopic_cylinder_stack (S.stack (cylinder M))).nonempty_surface_homeomorph
  have hβ : ContDiff ℝ ∞ fun t => trackProfile (1 - 2 * t) :=
    contDiff_trackProfile.comp (contDiff_const.sub (contDiff_const.mul contDiff_id))
  have hγ : ContDiff ℝ ∞ fun t => trackProfile (4 * t - 3) :=
    contDiff_trackProfile.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  set e := (ψ.levelDiffeo hβ 1).trans (φ.levelDiffeo hγ 1) with he
  have him : e '' ((cylinder L).stack (S.stack (cylinder M))).carrier =
      ((ψ.track h).reverse.stack (S.stack (φ.track h'))).carrier := by
    ext ⟨x, t⟩
    refine (e.toEquiv.image_eq_preimage_symm _).symm ▸ ?_
    show (ψ.invFun (1 * trackProfile (1 - 2 * t)) (φ.invFun (1 * trackProfile (4 * t - 3)) x), t) ∈
        ((cylinder L).stack (S.stack (cylinder M))).carrier ↔ _
    rw [one_mul, one_mul]
    show (t ≤ 1 / 2 ∧ _ ∈ L.carrier ∨ 1 / 2 ≤ t ∧
        (2 * t - 1 ≤ 1 / 2 ∧ (_, 2 * (2 * t - 1)) ∈ S.carrier ∨
          1 / 2 ≤ 2 * t - 1 ∧ _ ∈ M.carrier)) ↔
      (t ≤ 1 / 2 ∧ x ∈ (ψ.moveLink L (trackProfile (1 - 2 * t))).carrier ∨ 1 / 2 ≤ t ∧
        (2 * t - 1 ≤ 1 / 2 ∧ (x, 2 * (2 * t - 1)) ∈ S.carrier ∨
          1 / 2 ≤ 2 * t - 1 ∧ x ∈ (φ.moveLink M (trackProfile (2 * (2 * t - 1) - 1))).carrier))
    rw [ψ.mem_carrier_moveLink, φ.mem_carrier_moveLink,
      show 2 * (2 * t - 1) - 1 = 4 * t - 3 by ring]
    refine or_congr (and_congr_right fun ht => ?_) (and_congr_right fun ht => ?_)
    · rw [trackProfile_of_le (t := 4 * t - 3) (by linarith), φ.invFun_zero]
    · rw [trackProfile_of_le (t := 1 - 2 * t) (by linarith), ψ.invFun_zero]
      refine or_congr (and_congr_right fun ht' => ?_) Iff.rfl
      rw [trackProfile_of_le (t := 4 * t - 3) (by linarith), φ.invFun_zero]
  refine ⟨e₁.trans (e₂.trans ((e.toHomeomorph.image _).trans (Homeomorph.setCongr ?_)))⟩
  show e '' (((cylinder L).stack (S.stack (cylinder M))).carrier ∩
    e ⁻¹' {p | 0 ≤ p.2 ∧ p.2 ≤ 1}) = _
  rw [Set.image_inter_preimage, him]
  rfl

/-- The track of a motion as an isomorphism of the category of link cobordisms. -/
def trackIso (h : ∀ i t, ψ.toFun 1 (L i t) = L' i t) : @Iso LinkCob _ ⟨n, L⟩ ⟨n, L'⟩ where
  hom := Quot.mk _ (ψ.track h)
  inv := Quot.mk _ (ψ.track h).reverse
  hom_inv_id := (Quot.sound (ψ.isotopic_track_stack_reverse h)).symm
  inv_hom_id := (Quot.sound (ψ.isotopic_reverse_stack_track h)).symm

/-- Isotopic links are the two ends of a motion. -/
theorem exists_of_isotopic (h : L.IsotopicB L') :
    ∃ ψ : AmbientMotion, ∀ i t, ψ.toFun 1 (L i t) = L' i t := by
  obtain ⟨f, hf, hf0, hf1, -⟩ := h.exists_diffeomorph_family
  obtain ⟨ψ, hψ⟩ := AmbientMotion.exists_of_family f
    (Link.contMDiff_prod_self_iff_contDiff.mp hf) (fun x => by rw [hf0]; rfl)
  exact ⟨ψ, fun i t => (hψ 1 _).trans (hf1 i t)⟩

end AmbientMotion

end Knot
