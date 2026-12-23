/-
Flat links pushed off the intervals of the banded points.
-/
import Canon.Lemmas.FurtherNotions.FlatCrossing.OpenPart
import Canon.Lemmas.FurtherNotions.PointAction.Proofs.OperatorMap
import Canon.Lemmas.FurtherNotions.PointAction.SurfaceStretch

/-!
# Flat links off the intervals

A framed link over a surface without the centres of the intervals of its banded points, which
consists of flat strips near the height zero, is pushed off the intervals by a stretch of the
surface that fixes these strips.

## Main results

* `FurtherNotions.PointAction.exists_isFlat_off`
-/

open BordismB Function Metric Set Skein WRT
open FurtherNotions.FlatCrossing
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherNotions.PointAction

open QuantumRep (punctured shadow)

variable {S : ExtendedSurface} {P : BandedPoints S} {A : ℂˣ}

/-- **A flat link is moved off the intervals** of the banded points, beside every link off the
discs, by an isotopy close to the points. -/
theorem exists_isFlat_off {E : Fin P.count → ℂ → S.surface.carrier}
    (hE : ∀ i, IsLocalDiffeomorph 𝓘(ℝ, ℂ) (𝓡 2) ∞ (E i)) (hEi : ∀ i, Injective (E i))
    (hEd : Pairwise fun i j => Disjoint (range (E i)) (range (E j)))
    (hEt : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, E i (1 / 4 * t : ℝ) = P.interval i t)
    {e : Fin P.count → ℂ × ℝ → punctured (markedPoints P) × ℝ}
    (he : ∀ i, ∀ v ∈ annulus, ∀ z, Prod.map Subtype.val id (e i (v, z)) = (E i v, z)) {a : ℝ}
    {N : Fin P.count → ℕ}
    {J : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (punctured (markedPoints P) × ℝ)}
    (hJ : IsFlat annulus e a (5 / 8) (1 / 8) N J)
    (hJe : ∀ y ∈ J, |y.2| ≤ a → ∃ i, ∃ v ∈ annulus, e i (v, y.2) = y) :
    ∃ J₁ : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (S.surface.carrier × ℝ),
      IsFlat annulus (fun i v => (E i v.1, v.2)) a (5 / 8) (1 / 8) N J₁ ∧
      (∀ y ∈ J₁, |y.2| ≤ a → ∃ i, ∃ v ∈ annulus, E i v = y.1) ∧
      (∀ y ∈ J₁, y.1 ∉ intervalSet P) ∧
      ∀ K : Set (S.surface.carrier × ℝ), (∀ y ∈ K, ∀ i, y.1 ∉ E i '' ball 0 1) →
        ∀ (x : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (punctured (markedPoints P) × ℝ))
          (y : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (punctured (intervalSet P) × ℝ)),
          shadow x = K ∪ shadow J →
          shadow y = K ∪ J₁ →
          SkeinModule.mk (markedOrientation P) ℂ A x =
            offEquiv P A (SkeinModule.mk (offOrientation P) ℂ A y) := by
  have hE0 : ∀ i, E i 0 = P.interval i 0 := fun i => by
    simpa using hEt i 0 (by norm_num)
  have hV : ∀ x, x ∈ punctured (markedPoints P) ↔ ∀ i, x ≠ E i 0 := fun x => by
    change x ∉ closure (markedPoints P) ↔ _
    rw [(isClosed_markedPoints P).closure_eq, markedPoints, mem_range, not_exists]
    exact forall_congr' fun i => by rw [hE0, ne_comm]
  -- the link stays away from the centres
  let C : Set S.surface.carrier := (fun q : punctured (markedPoints P) × ℝ => q.1.1) ''
    (J : Set (punctured (markedPoints P) × ℝ))
  have hC : IsCompact C := J.isCompact_coe.image (continuous_subtype_val.comp continuous_fst)
  obtain ⟨ρ, hρ, hρC⟩ : ∃ ρ > 0, ∀ v : ℂ, ‖v‖ < ρ → ∀ i, E i v ∉ C := by
    have h : ∀ᶠ v : ℂ in 𝓝 0, ∀ i, E i v ∉ C := Filter.eventually_all.2 fun i =>
      (hE i).isLocalHomeomorph.continuous.continuousAt.preimage_mem_nhds
        (hC.isClosed.isOpen_compl.mem_nhds fun ⟨q, _, hq⟩ => (hV _).1 q.1.2 i hq)
    obtain ⟨ρ, hρ, h⟩ := Metric.eventually_nhds_iff.1 h
    exact ⟨ρ, hρ, fun v hv => h (by rwa [dist_zero_right])⟩
  obtain ⟨F, hF, hfix, hfar⟩ := exists_surfaceStretch hE hEi hEd hρ (s := 1 / 4) (r := 1 / 2)
    (by norm_num) (by norm_num)
  have hEE : ∀ {i j v w}, E i v = E j w → i = j ∧ v = w := fun {i j v w} h => by
    obtain rfl : i = j := by_contra fun hij =>
      disjoint_left.1 (hEd hij) (mem_range_self v) (h ▸ mem_range_self w)
    exact ⟨rfl, hEi i h⟩
  have hfix0 : ∀ t i, F t (E i 0) = E i 0 := fun t i => hfix t _ fun j w h => Or.inl (hEE h).2
  have hfixv : ∀ t i v, 1 / 2 ≤ ‖v‖ → F t (E i v) = E i v := fun t i v hv =>
    hfix t _ fun j w h => Or.inr ((hEE h).2 ▸ hv)
  have hFV : ∀ t, ∀ x ∈ punctured (markedPoints P), F t x ∈ punctured (markedPoints P) :=
    fun t x hx => (hV _).2 fun i h => (hV x).1 hx i ((F t).injective (h.trans (hfix0 t i).symm))
  have hFV' : ∀ t, ∀ x ∈ punctured (markedPoints P), (F t).symm x ∈ punctured (markedPoints P) :=
    fun t x hx => (hV _).2 fun i h => (hV x).1 hx i (by
      rw [← (F t).apply_symm_apply x, h, hfix0])
  have hD : ∀ i (k : Fin (N i)), ∀ t ∈ Icc (-1 : ℝ) 1,
      ((5 / 8 + 1 / 8 * cableStrand (N i) k t : ℝ) : ℂ) ∈ {v | v ∈ annulus ∧ 1 / 2 ≤ ‖v‖} :=
    fun i k t ht => cableStrand_mem (by norm_num) (fun u hu => by
      refine ⟨ofReal_mem_annulus (p := 1 / 2) (q := 3 / 4) (by norm_num) (by norm_num)
        ⟨by linarith [hu.1], by linarith [hu.2]⟩, ?_⟩
      rw [Complex.norm_real]
      exact (by linarith [hu.1] : (1 / 2 : ℝ) ≤ u).trans (le_abs_self u)) k ht
  -- the pushed link
  let ν : punctured (markedPoints P) × ℝ → S.surface.carrier × ℝ := Prod.map Subtype.val id
  have hνs : ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ ν :=
    contMDiff_subtype_val.prodMap contMDiff_id
  have hνi : Injective ν := Subtype.val_injective.prodMap injective_id
  have hνo : (markedOrientation P).Preserves (thickenedOrientation S.surface.orientation) ν :=
    Manifold.Orientation.Preserves.prodMap (S.surface.orientation.restrictOpens_preserves _)
      (Manifold.Orientation.Preserves.id _)
      (contMDiff_subtype_val.mdifferentiable (n := ∞) (by simp)) mdifferentiable_id
  let G : (S.surface.carrier × ℝ) ≃ₘ^∞⟮(𝓡 2).prod 𝓘(ℝ, ℝ), (𝓡 2).prod 𝓘(ℝ, ℝ)⟯
      (S.surface.carrier × ℝ) := (F 1).prodCongr (Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞)
  obtain ⟨n, b, hb, hJb, hband⟩ := hJ.exists_bands
  have hb₁ := isBandFamily_comp_diffeomorph (hb.comp_of_preserves hνs hνi hνo) G
  let J₁ : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (S.surface.carrier × ℝ) := ⟨_, n, _, hb₁, rfl⟩
  have hJ₁ : (J₁ : Set (S.surface.carrier × ℝ)) = G '' shadow J := by
    refine (bandSet_comp (G ∘ ν) b).trans ?_
    rw [← hJb, image_comp]
    rfl
  -- the strips stay where they are
  have hstrip : ∀ q ∈ J, |q.2| ≤ a → ∃ i, ∃ v ∈ annulus, E i v = q.1 ∧ F 1 q.1 = E i v ∧
      ∃ k, ∃ t ∈ Icc (-1 : ℝ) 1, v = (5 / 8 + 1 / 8 * cableStrand (N i) k t : ℝ) := by
    intro q hq hqa
    obtain ⟨i, v, hv, hqv⟩ := hJe q hq hqa
    have h1 : E i v = q.1 := congrArg Prod.fst ((he i v hv q.2).symm.trans (congrArg ν hqv))
    obtain ⟨k, t, ht, h2⟩ := (hJ.mem_iff i v hv q.2 (abs_le.1 hqa)).1 (hqv.symm ▸ hq)
    exact ⟨i, v, hv, h1, h1 ▸ hfixv 1 i v (h2 ▸ (hD i k t ht).2), k, t, ht, h2⟩
  have hstay : ∀ i (k : Fin (N i)), ∀ t ∈ Icc (-1 : ℝ) 1, ∀ z,
      G (ν (e i ((5 / 8 + 1 / 8 * cableStrand (N i) k t : ℝ), z))) =
        (E i (5 / 8 + 1 / 8 * cableStrand (N i) k t : ℝ), z) := fun i k t ht z => by
    rw [show ν (e i ((5 / 8 + 1 / 8 * cableStrand (N i) k t : ℝ), z)) = _ from
      he i _ (hD i k t ht).1 z]
    exact Prod.ext (hfixv 1 i _ (hD i k t ht).2) rfl
  refine ⟨J₁, ⟨fun i v hv z hz => ?_, n, _, hb₁, rfl, fun i k => ?_⟩, fun y hy hya => ?_,
    fun y hy hyP => ?_, fun K hK x y hx hy => ?_⟩
  · rw [hJ₁]
    constructor
    · rintro ⟨_, ⟨q, hq, rfl⟩, h⟩
      obtain ⟨h1, h2⟩ := Prod.mk.inj h
      have h2 : q.2 = z := h2
      obtain ⟨j, w, -, -, h3, h4⟩ := hstrip q hq (abs_le.2 (h2 ▸ hz))
      obtain ⟨rfl, rfl⟩ := hEE (h1.symm.trans h3)
      exact h4
    · rintro ⟨k, t, ht, rfl⟩
      exact ⟨_, ⟨_, (hJ.mem_iff i _ hv z hz).2 ⟨k, t, ht, rfl⟩, rfl⟩, hstay i k t ht z⟩
  · obtain ⟨j, τ, κ, σ, h1, h2, h3⟩ := hband i k
    exact ⟨j, τ, κ, σ, h1, h2, fun z hz t ht => by rw [h3 z hz t ht]; exact hstay i k t ht z⟩
  · obtain ⟨_, ⟨q, hq, rfl⟩, rfl⟩ := hJ₁.le hy
    obtain ⟨i, v, hv, -, h, -⟩ := hstrip q hq hya
    exact ⟨i, v, hv, h.symm⟩
  · obtain ⟨_, ⟨q, hq, rfl⟩, rfl⟩ := hJ₁.le hy
    obtain ⟨i, t, ht, h⟩ := (mem_intervalSet P).1 hyP
    have h : E i (1 / 4 * t : ℝ) = F 1 q.1 := (hEt i t ht).trans h
    by_cases hq' : ∃ j v, E j v = q.1
    · obtain ⟨j, v, hv⟩ := hq'
      obtain ⟨w, hw, hFw⟩ := hfar j v (not_lt.1 fun h' => hρC v h' j ⟨q, hq, hv.symm⟩)
      rw [← hv, hFw] at h
      rw [← (hEE h).2, Complex.norm_real, Real.norm_eq_abs, abs_mul] at hw
      have := abs_le.2 ht
      norm_num at hw
      linarith
    · exact hq' ⟨i, _, h.trans (hfix 1 _ fun j v hv => absurd ⟨j, v, hv⟩ hq')⟩
  · obtain ⟨hi, hii, hio⟩ := offInclusion_embedding P
    refine (SkeinModule.mk_eq_of_isotopic (markedOrientation P) ℂ A
      (FramedLink.BandIsotopic.isotopic ?_)).trans (SkeinModule.map_mk hi hii hio y).symm
    let k : ℝ → punctured (markedPoints P) × ℝ → punctured (markedPoints P) × ℝ :=
      fun t q => (⟨F t q.1, hFV t _ q.1.2⟩, q.2)
    let k' : ℝ → punctured (markedPoints P) × ℝ → punctured (markedPoints P) × ℝ :=
      fun t q => (⟨(F t).symm q.1, hFV' t _ q.1.2⟩, q.2)
    have hk : ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡 2).prod 𝓘(ℝ, ℝ))) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞
        fun p : ℝ × punctured (markedPoints P) × ℝ => k p.1 p.2 :=
      ((ContMDiff.subtypeVal_comp_iff _ _).1 (hF.contMDiff.comp (contMDiff_fst.prodMk
        (contMDiff_subtype_val.comp (contMDiff_fst.comp contMDiff_snd))))).prodMk
          (contMDiff_snd.comp contMDiff_snd)
    have hk' : ∀ t, ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ (k' t) := fun t =>
      ((ContMDiff.subtypeVal_comp_iff _ _).1 ((F t).symm.contMDiff.comp
        (contMDiff_subtype_val.comp contMDiff_fst))).prodMk contMDiff_snd
    have hk0 : k 0 = id := funext fun q => Prod.ext (Subtype.ext (hF.apply_zero _)) rfl
    refine FramedLink.bandIsotopic_of_inverse_families (L := x) k k' hk (fun t _ => hk' t)
      (fun t _ q => Prod.ext (Subtype.ext ((F t).symm_apply_apply _)) rfl)
      (fun t _ q => Prod.ext (Subtype.ext ((F t).apply_symm_apply _)) rfl)
      (by rw [hk0, image_id]) ?_
    have hGK : G '' K = K := by
      rw [image_congr fun q hq => show G q = q from Prod.ext (hfix 1 q.1 fun j v hv =>
        Or.inr ?_) rfl, image_id']
      have h : v ∉ ball 0 1 := fun h => hK q hq j ⟨v, h, hv⟩
      rw [mem_ball_zero_iff, not_lt] at h
      linarith
    refine hνi.image_injective ?_
    rw [FramedLink.coe_map hi hii hio, image_image, image_image]
    refine hy.trans ?_
    rw [hJ₁, ← hGK, ← image_union, ← hx, shadow, image_image]
    rfl

end FurtherNotions.PointAction
