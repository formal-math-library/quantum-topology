/-
Copies of a surface which are turned in the normal plane.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.Proofs.ConjNeck
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.Proofs.OddBands

/-!
# Turned copies of a surface

In the neck around a surface the normal plane is turned by a map of the surface to the circle.  The
copies of the surface in the turned neck are not homologous to those in the old one: the difference
is a union of tori.  If these are odd, then the copies have the same numbers.

## Main definition

* `FurtherProofs.PropertyP.HasOddFibre v r`: the tori for the turn `v` are odd.

## Main result

* `FurtherProofs.PropertyP.SurfaceNeck.number_places_of_turn`: the copies have the same numbers.
-/

open scoped Manifold ContDiff ComplexConjugate
open Set Function Manifold

noncomputable section

namespace FurtherProofs.PropertyP

open Canon (IsAnnularBand)

/-- The fibre of the map `v` to the circle over `-1` lies on the core of a band, on which `r` has an
odd degree. -/
def HasOddFibre {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
    (v r : S → ℂ) : Prop :=
  ∃ (e : ℝ × ℝ → S) (m : ℤ), IsAnnularBand (𝓡 2) e ∧ Odd m ∧ HasDegree r (fun t => e (t, 0)) m ∧
    ∀ s, v s = -1 → ∃ t, e (t, 0) = s

/-- **Copies of the surface in a turned neck** have the same numbers, if the tori for the turn `v`
are odd. -/
theorem SurfaceNeck.number_places_of_turn {K K' : SurfaceNeck} {v : K → ℂ} {n : Counting}
    (hn : IsInvariant n) (ht : VanishesOnTori n) (hv : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ v)
    (hv1 : ∀ s, ‖v s‖ = 1) (h : HasOddFibre v K.right) {c : K'.piece → K.piece}
    (hc : Piece.IsPart c) (hcs : Surjective c)
    (hcv : ∀ x, K.plane (c x) = v (K.base (c x)).2 * K'.plane x) {X : TwistedSpace}
    (hX : X.IsConnected) {k : K.piece → X.toPiece} (hk : Piece.IsPart k)
    {l : List (Place X.toPiece)} (hl : IsSeparated l)
    (hlk : ∀ p ∈ l, Disjoint p.zeros (range k)) (i : ℕ) :
    n X (K'.places (hk.comp hc) i ++ l) = n X (K.places hk i ++ l) := by
  obtain ⟨e, m, he, hm, hd, hve⟩ := h
  have hv2 : K.slab.IsAngle fun x => v (K.base x).2 :=
    ⟨(hv.comp (contMDiff_snd.comp contMDiff_base)).contMDiffOn, fun x _ => hv1 _,
      fun g x _ => by rw [base_smul]⟩
  have hv3 : K.slab.IsAngle fun x => conj (v (K.base x).2) :=
    ⟨Complex.conjCLE.contDiff.contMDiff.comp_contMDiffOn hv2.contMDiffOn,
      fun x hx => (RCLike.norm_conj _).trans (hv2.norm_eq_one x hx),
      fun g x hx => congrArg conj (hv2.apply_smul g x hx)⟩
  -- the torus
  obtain ⟨a, ha⟩ := exists_hasDegree (f := K.left) (c := fun t => e (t, 0))
    (K.contMDiff_left.continuous.comp (he.contMDiff.continuous.comp (by fun_prop)))
    (fun t => K.norm_left _) fun t => he.periodic t 0
  obtain ⟨T, hT, -⟩ := K.exists_tube he (a := -a) (by rwa [neg_neg]) hm hd
  obtain ⟨j, hj, hj1⟩ := T.exists_isPart
  have hj2 (x : K.piece) (hx : K.slab.time x = 1 / 2) (hxv : v (K.angle x).2 = -1) :
      x ∈ range j := hj1 x hx (by
    obtain ⟨t, ht⟩ := hve _ hxv
    rw [hT, ← ht, he.dualMap_eq_exp_pi_iff.2 ⟨t, rfl⟩]
    simp)
  set S := K.slab.map hk
  have hSr : S.region = range k := image_univ
  let F₁ : S.angles := ⟨_, (K.isAngle_slab.mul hv3).map hk⟩
  let F₂ : S.angles := ⟨_, hv2.map hk⟩
  have hF : (⟨_, K.isAngle_slab.map hk⟩ : S.angles) = F₁ * F₂ := by
    refine Subtype.ext (Eq.trans ?_ (Function.extend_mul k _ _ _ _))
    show Function.extend k (fun x => K.plane x / ‖K.plane x‖) 0 = _
    rw [mul_zero]
    refine congrArg (fun f : K.piece → ℂ => Function.extend k f 0) (funext fun x => ?_)
    have h1 : conj (v (K.base x).2) * v (K.base x).2 = 1 := by
      rw [Complex.conj_mul', hv1, Complex.ofReal_one, one_pow]
    rw [Pi.mul_apply, Pi.mul_apply, mul_assoc, h1, mul_one]
  have hc2 (y : K'.piece) : ‖K.plane (c y)‖ = ‖K'.plane y‖ := by
    rw [hcv, norm_mul, hv1, one_mul]
  have hE : K'.IsNeckAngle S (k ∘ c) F₁.1 := {
    isPart := hk.comp hc
    mem_region := fun y => hSr.ge ⟨c y, rfl⟩
    time_eq := fun y => by
      refine (hk.injective.extend_apply _ _ (c y)).trans ?_
      show (Real.log ‖K.plane (c y)‖ + 1) / 2 = _
      rw [hc2]
      rfl
    apply_eq := fun y => by
      refine (hk.injective.extend_apply (fun x => K.plane x / ‖K.plane x‖ *
        conj (v (K.base x).2)) _ (c y)).trans ?_
      have h1 : v (K.base (c y)).2 * conj (v (K.base (c y)).2) = 1 := by
        rw [Complex.mul_conj', hv1, Complex.ofReal_one, one_pow]
      rw [hc2, hcv]
      linear_combination K'.plane y / ‖K'.plane y‖ * h1
    eq_one := fun {x} hx h => by
      obtain ⟨y, rfl⟩ := hSr.le hx
      obtain ⟨y, rfl⟩ := hcs y
      exact (h ⟨y, rfl⟩).elim }
  refine (hE.places_eq hn hX i 0 hl fun p hp =>
    (hlk p hp).mono_right (range_comp_subset_range c k)).symm.trans ?_
  show _ = n X (S.places 0 (List.replicate i _) ++ l)
  rw [hF]
  exact (hn.places_replicate_mul hX (fun hab l hl hlf => ht.place_eq_zero hn
    (E := fun p : ℂ × K => v p.2) hv2 hj hj2 hX hk hab hl hlf) hl (fun p hp x hx hxS _ =>
      disjoint_left.1 (hlk p hp) hx (hSr.le hxS)) i).symm

end FurtherProofs.PropertyP
