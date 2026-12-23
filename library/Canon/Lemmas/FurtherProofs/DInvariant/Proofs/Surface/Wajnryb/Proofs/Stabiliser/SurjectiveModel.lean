import Canon.Bridge.Proofs.Surface.DehnLickorish.Generation
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Surface.Wajnryb.Proofs.Twists.CarryCurve

/-!
# The stabiliser of the first curve of a system

For two curves `a`, `b` crossing once, with twists `A`, `B` along positive bands, a power of the
turn `B A A B` reverses `a`. A subgroup with a class reversing `c 1`, the twists of a system other
than that about `c 2` and those of the images of the curves of genus `g - 1` under a class
carrying `c (2 g)` to `c 1` contains every class fixing `c 1`.

## Main results

* `FurtherProofs.DInvariant.Surface.Wajnryb.exists_reversing_turn`
* `FurtherProofs.DInvariant.Surface.Wajnryb.mk_mem_of_image_eq`
-/

noncomputable section

open Set Function Canon

open scoped Manifold ContDiff

open Canon.Skein.Torus renaming planeManifoldOrientation → planeOr

namespace FurtherProofs.DInvariant.Surface.Wajnryb

open _root_.Surface

variable {T : ClosedOrientedManifold 2}

/-- A power of the turn of two twists about curves crossing once reverses the first curve. -/
theorem exists_reversing_turn {a b : SimpleClosedCurve (𝓡 2) T.carrier} (ht : a.IsTransverse b)
    (h1 : (a.range ∩ b.range).ncard = 1) {e e' : ℝ × ℝ → T.carrier}
    (he : IsAnnularBand (𝓡 2) e) (hp : IsOrientationPreserving planeOr T.orientation e)
    (hc : range (fun x : ℝ => e (x, 0)) = a.range) (he' : IsAnnularBand (𝓡 2) e')
    (hp' : IsOrientationPreserving planeOr T.orientation e')
    (hc' : range (fun x : ℝ => e' (x, 0)) = b.range) :
    ∃ (r : markedDiffeomorphismGroup T.orientation (∅ : Set T.carrier)) (v : ℝ → ℝ),
      MappingClassGroup.mk T.orientation ∅ r ∈ Subgroup.zpowers
        (Band.twistClass T.orientation he' 1 * Band.twistClass T.orientation he 1 *
          Band.twistClass T.orientation he 1 * Band.twistClass T.orientation he' 1) ∧
      StrictAnti v ∧ ∀ t, (r : T.carrier ≃ₜ T.carrier) (a t) = a (v t) := by
  obtain ⟨a', a'', b', β₁, β₁', β₂, β₂', hβ₁, hβ₁', hβ₂, hβ₂', r₁, r₂, hr₁, hr₂, hra, hrb, ha'',
    ⟨e1, e2, e3, e4⟩, ⟨d1, d2, d3, d4⟩, r, v, hr, hv, hrv⟩ :=
    Transitivity.exists_reversing_bands T.orientation ht h1
  refine ⟨r, v, ?_, hv, hrv⟩
  have ha''r : a''.range = a.range := by
    rw [← hra]
    ext z
    exact ⟨fun ⟨t, ht⟩ => ⟨-t, (ha'' t).symm.trans ht⟩,
      fun ⟨t, ht⟩ => ⟨-t, (ha'' _).trans (by rw [neg_neg, ht])⟩⟩
  have d2' : ∀ s, β₂ (0, s) = a' (-squeezeLine r₂ s) := fun s => (d2 s).trans (ha'' _)
  have hB₁ : range (fun x : ℝ => β₁ (x, 0)) = range fun x : ℝ => e' (x, 0) :=
    (congrArg range (funext e1)).trans (hrb.trans hc'.symm)
  have hB₂ : range (fun x : ℝ => β₂ (x, 0)) = range fun x : ℝ => e' (x, 0) :=
    (congrArg range (funext d1)).trans (hrb.trans hc'.symm)
  have hA₁ : range (fun x : ℝ => β₁' (x, 0)) = range fun x : ℝ => e (x, 0) :=
    (congrArg range (funext e3)).trans (hra.trans hc.symm)
  have hA₂ : range (fun x : ℝ => β₂' (x, 0)) = range fun x : ℝ => e (x, 0) :=
    (congrArg range (funext d3)).trans (ha''r.trans hc.symm)
  rw [hr]
  rcases twistClass_eq_or_inv he' hp' hβ₁ hB₁ with ⟨p₁, hB⟩ | ⟨n₁, hB⟩
  · -- the first exchange is `A B`, the second its mirror image
    have hA := ((twistClass_eq_or_inv he hp hβ₁' hA₁).resolve_left fun h =>
      not_isOrientationPreserving_pair hr₁ hβ₁ e1 e2 hβ₁' e3 e4 p₁ h.1).2
    obtain ⟨n₂, hB'⟩ := (twistClass_eq_or_inv he' hp' hβ₂ hB₂).resolve_left fun h =>
      not_isOrientationPreserving_opposite hr₁ hr₂ hβ₁ e1 e2 hβ₂ d1 d2' p₁ h.1
    have hA' := ((twistClass_eq_or_inv he hp hβ₂' hA₂).resolve_right fun h =>
      not_isOrientationPreserving_pair hr₂ hβ₂ d1 d2 hβ₂' d3 d4 n₂ h.1).2
    rw [hA, hB, hA', hB', ← inv_mem_iff]
    convert Subgroup.mem_zpowers (Band.twistClass T.orientation he' 1 *
      Band.twistClass T.orientation he 1 * Band.twistClass T.orientation he 1 *
      Band.twistClass T.orientation he' 1) using 1
    simp only [mul_inv_rev, inv_inv, mul_assoc]
  · have hA := ((twistClass_eq_or_inv he hp hβ₁' hA₁).resolve_right fun h =>
      not_isOrientationPreserving_pair hr₁ hβ₁ e1 e2 hβ₁' e3 e4 n₁ h.1).2
    obtain ⟨p₂, hB'⟩ := (twistClass_eq_or_inv he' hp' hβ₂ hB₂).resolve_right fun h =>
      not_isOrientationPreserving_opposite hr₁ hr₂ hβ₁ e1 e2 hβ₂ d1 d2' n₁ h.1
    have hA' := ((twistClass_eq_or_inv he hp hβ₂' hA₂).resolve_left fun h =>
      not_isOrientationPreserving_pair hr₂ hβ₂ d1 d2 hβ₂' d3 d4 p₂ h.1).2
    rw [hA, hB, hA', hB']
    convert Subgroup.mem_zpowers (Band.twistClass T.orientation he' 1 *
      Band.twistClass T.orientation he 1 * Band.twistClass T.orientation he 1 *
      Band.twistClass T.orientation he' 1) using 1
    simp only [mul_inv_rev, inv_inv, mul_assoc]

variable {g : ℕ} {H : Subgroup (MappingClassGroup T.orientation (∅ : Set T.carrier))}
  {c : ℕ → SimpleClosedCurve (𝓡 2) T.carrier}

/-- A subgroup with the twists of a system other than that about `c 2`, those about the images of
the curves of genus `g - 1` under a class carrying `c (2 g)` to `c 1`, and a class reversing `c 1`
contains every class fixing `c 1`. -/
theorem mk_mem_of_image_eq (hg : 2 ≤ g) (hT : IsSurfaceOfType g 0 T.carrier)
    (hmeet : ∀ i ∈ humphriesIndices g, ∀ j ∈ humphriesIndices g, humphriesMeets i j →
      (c i).IsTransverse (c j) ∧ ((c i).range ∩ (c j).range).ncard = 1)
    (hdisj : ∀ i ∈ humphriesIndices g, ∀ j ∈ humphriesIndices g, i ≠ j → ¬ humphriesMeets i j →
      Disjoint (c i).range (c j).range)
    (hH : ∀ i ∈ humphriesIndices g, i ≠ 2 → ∀ (e : ℝ × ℝ → T.carrier)
      (he : IsAnnularBand (𝓡 2) e), IsOrientationPreserving planeOr T.orientation e →
      range (fun x => e (x, 0)) = (c i).range → Band.twistClass T.orientation he 1 ∈ H)
    (R : markedDiffeomorphismGroup T.orientation (∅ : Set T.carrier))
    (hRi : (R : T.carrier ≃ₜ T.carrier) '' (c (2 * g)).range = (c 1).range)
    (hR : ∀ i ∈ humphriesIndices (g - 1), ∀ (e : ℝ × ℝ → T.carrier) (he : IsAnnularBand (𝓡 2) e),
      IsOrientationPreserving planeOr T.orientation e →
      range (fun x => e (x, 0)) = (R : T.carrier ≃ₜ T.carrier) '' (c i).range →
        Band.twistClass T.orientation he 1 ∈ H)
    {r : markedDiffeomorphismGroup T.orientation (∅ : Set T.carrier)}
    (hr : MappingClassGroup.mk T.orientation ∅ r ∈ H) {v : ℝ → ℝ} (hv : StrictAnti v)
    (hrv : ∀ t, (r : T.carrier ≃ₜ T.carrier) (c 1 t) = c 1 (v t))
    (f : markedDiffeomorphismGroup T.orientation (∅ : Set T.carrier))
    (hf : (f : T.carrier ≃ₜ T.carrier) '' (c 1).range = (c 1).range) :
    MappingClassGroup.mk T.orientation ∅ f ∈ H := by
  have := hT.connectedSpace
  have h1 : 1 ∈ humphriesIndices g := DehnLickorish.mem_humphriesIndices_of_le hg (by omega)
  obtain ⟨ht, hcard⟩ := hmeet 1 h1 2 (DehnLickorish.mem_humphriesIndices_of_le hg (by omega))
    (.inl ⟨le_rfl, rfl⟩)
  have hconn := T.isConnected_compl_of_isTransverse ht hcard
  obtain ⟨C⟩ := (c 1).nonempty_cutAndCap
  obtain ⟨-, hT'⟩ := C.isSurfaceOfType_surface hT hconn
  obtain ⟨q, y, hqy, hy⟩ :=
    DehnLickorish.exists_pushes_eq_top hg hT hmeet hdisj hH hconn C
  refine Transitivity.mem_of_image_eq H (fun f u hu hfu => ?_) hr hv hrv f hf
  exact DehnLickorish.mk_mem_of_apply_eq_strictMono hg hT hconn
    (fun e he hC => Transitivity.twistClass_mem_of_positive H (hH 1 h1 (by omega)) he hC) hr hv hrv
    (DehnLickorish.exists_mem_mk_capHom_eq_of_image H c hg hmeet hdisj R hRi hR C
      fun d hdm hdd K hK => DehnLickorish.eq_top_of_system (by omega) hT' K d hdm hdd hK)
    hqy hy hu hfu

end FurtherProofs.DInvariant.Surface.Wajnryb
