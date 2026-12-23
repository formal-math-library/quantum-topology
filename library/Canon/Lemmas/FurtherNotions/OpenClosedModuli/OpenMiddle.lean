/-
Surfaces glued along open boundaries are no thin annuli.
-/
import Canon.Lemmas.FurtherNotions.OpenClosedModuli.SurfaceProperties

/-!
# Surfaces glued along open boundaries

A surface that is glued from two others along open boundaries only has no component which is the
thinnest annulus: the collar of a closed boundary does not embed in those of open boundaries.

## Main results

* `FurtherNotions.OpenClosedModuli.exists_incoming_ne_outgoing`.
-/

open ChainFactorization Function Set StatementNotions.OpenModuli

universe u

noncomputable section

namespace FurtherNotions.OpenClosedModuli

variable {L : Type u} {α : OpenClosedBoundary L} {β : OpenBoundary L} {n : ℕ}

/-- A closed curve on the line takes some value at opposite times. -/
theorem exists_eq_add_half {h : ℝ → ℝ} (hc : Continuous h) (h1 : h 1 = h 0) :
    ∃ t, h t = h (t + 1 / 2) := by
  have hg : Continuous fun t => h t - h (t + 1 / 2) := by fun_prop
  have := mem_range_of_exists_le_of_exists_ge hg (c := 0)
  by_cases h0 : h 0 ≤ h (1 / 2)
  · obtain ⟨t, ht⟩ := this ⟨0, by simpa using h0⟩ ⟨1 / 2, by norm_num [h1]; simpa using h0⟩
    exact ⟨t, sub_eq_zero.1 ht⟩
  · push Not at h0
    obtain ⟨t, ht⟩ := this ⟨1 / 2, by norm_num [h1]; simpa using h0.le⟩ ⟨0, by simpa using h0.le⟩
    exact ⟨t, sub_eq_zero.1 ht⟩

/-- Points of the half-plane are equal if they have the same norm and the same second coordinate. -/
theorem eq_of_norm_eq {x y : Plane} (h : ‖x‖ = ‖y‖) (hx : 0 ≤ x 0) (hy : 0 ≤ y 0)
    (h1 : x 1 = y 1) : x = y := by
  have h0 : x 0 ^ 2 = y 0 ^ 2 := by
    have := congrArg (· ^ 2) h
    simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, h1] at this
    linarith
  ext i
  fin_cases i
  · exact (sq_eq_sq₀ hx hy).1 h0
  · exact h1

section Circle

variable {c o : ℕ} (k : Fin c)

theorem continuous_collarCircle : Continuous (collarCircle (o := o) k) := by
  refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i <;> simp <;> fun_prop

theorem collarCircle_one : collarCircle (o := o) k 1 = collarCircle k 0 :=
  Subtype.ext (Subtype.ext (by simp [collarCircle]))

theorem collarCircle_ne (t : ℝ) : collarCircle (o := o) k t ≠ collarCircle k (t + 1 / 2) := by
  intro h
  have h0 := congr(($h).1.1 0)
  have h1 := congr(($h).1.1 1)
  have e : 2 * Real.pi * (t + 1 / 2) = 2 * Real.pi * t + Real.pi := by ring
  simp only [collarCircle, e, Real.sin_add_pi, Real.cos_add_pi] at h0 h1
  have h2 := Real.sin_sq_add_cos_sq (2 * Real.pi * t)
  simp at h0 h1
  nlinarith

end Circle

/-- The surfaces that are glued along open boundaries have no thinnest annulus. -/
theorem exists_incoming_ne_outgoing {X : OpenClosedFamily α β.1 n} {Y : OpenClosedFamily β.1 α n}
    {Z : OpenClosedFamily α α n} {i : ExtendedSimplex n → X.carrier → Z.carrier}
    {j : ExtendedSimplex n → Y.carrier → Z.carrier} (h : OpenClosedFamily.IsComposite X Y Z i j)
    (k : Fin α.numClosed) (b : ExtendedSimplex n) :
    ∃ z, Z.incoming (.inl k) b z ≠ Z.outgoing (.inl k) b z := by
  by_contra! H
  have key (t : ℝ) : ∃ (m : Fin β.1.numOpen)
      (w : collar (.inr m : Fin β.1.numClosed ⊕ Fin β.1.numOpen)),
      X.outgoing (.inr m) b w = X.incoming (.inl k) b (collarCircle k t) ∧ ‖w.1.1‖ = 4 := by
    obtain ⟨m | m, w, h1, h2⟩ := (h.eq_iff b _ _).1 ((h.incoming (.inl k) b
      (collarCircle k t)).symm.trans ((H _).trans (h.outgoing (.inl k) b (collarCircle k t))))
    · exact Fin.elim0 (β.2 ▸ m)
    · exact ⟨m, w, h1, le_antisymm
        ((X.radius_le_radius _ _ b _ w h1.symm).trans_eq (norm_collarCircle t))
        ((norm_collarCircle t).symm.trans_le (Y.radius_le_radius _ _ b w _ h2))⟩
  choose m w hw hn using key
  have hc : Continuous fun t => X.incoming (.inl k) b (collarCircle k t) :=
    ((X.isCollar_incoming (.inl k)).1.isOpenEmbedding b).continuous.comp (continuous_collarCircle k)
  have ho (m : Fin β.1.numOpen) := (X.isCollar_outgoing (.inr m)).1.isOpenEmbedding b
  have hm : IsLocallyConstant m := (IsLocallyConstant.iff_exists_open m).2 fun t =>
    ⟨_, (ho (m t)).isOpen_range.preimage hc, ⟨w t, hw t⟩, fun s ⟨v, hv⟩ => by
      by_contra hne
      exact X.outgoing_ne (.inr (m s)) (.inr (m t)) (fun h => hne (Sum.inr_injective h)) b _ _
        ((hw s).trans hv.symm)⟩
  have key (t : ℝ) : ∃ w : collar (.inr (m 0) : Fin β.1.numClosed ⊕ Fin β.1.numOpen),
      X.outgoing (.inr (m 0)) b w = X.incoming (.inl k) b (collarCircle k t) ∧ ‖w.1.1‖ = 4 :=
    hm.apply_eq_of_preconnectedSpace t 0 ▸ ⟨w t, hw t, hn t⟩
  choose v hv hn using key
  have hvc : Continuous v := (ho (m 0)).isInducing.continuous_iff.2 ((continuous_congr hv).2 hc)
  have h1 : v 1 = v 0 := (ho (m 0)).injective
    ((hv 1).trans ((congrArg _ (collarCircle_one k)).trans (hv 0).symm))
  obtain ⟨t, ht⟩ := exists_eq_add_half (h := fun t => (v t).1.1 1) (by fun_prop)
    congr(($h1).1.1 1)
  refine collarCircle_ne k t (((X.isCollar_incoming (.inl k)).1.isOpenEmbedding b).injective
    ((hv t).symm.trans (Eq.trans (congrArg _ ?_) (hv (t + 1 / 2)))))
  refine Subtype.ext (Subtype.ext (eq_of_norm_eq ((hn t).trans (hn _).symm) (v t).1.2
    (v (t + 1 / 2)).1.2 ht))

section Chains

variable {K : Type u} [CommRing K] {d : ℤ}

theorem coordinate_eq_zero {V W : Type} [AddCommGroup V] [AddCommGroup W] {s : linePower K d V W}
    (h : s = 0) {m n : ℕ} (b : Module.Basis (Fin m) ℤ V) (c : Module.Basis (Fin n) ℤ W) :
    s.1 m n b c = 0 := by
  subst h
  rfl

/-- The closed boundary `k` is incoming and outgoing with the same collar. -/
def IsThinAt (k : Fin α.numClosed) (Z : OpenClosedFamily α α n) : Prop :=
  ∀ b z, Z.incoming (.inl k) b z = Z.outgoing (.inl k) b z

theorem isThinAt_iff_of_isIso {k : Fin α.numClosed} {Y Z : OpenClosedFamily α α n}
    {φ : ExtendedSimplex n → Y.carrier → Z.carrier} (h : OpenClosedFamily.IsIso Y Z φ) :
    IsThinAt k Y ↔ IsThinAt k Z :=
  forall₂_congr fun b z => by
    rw [← h.incoming, ← h.outgoing,
      (h.isSmoothEmbedding.1.isOpenEmbedding b).injective.eq_iff]

theorem line_eq_zero {β : OpenClosedBoundary L} {e : ℤ} {x : TwistedSimplex (det K d α β) n e}
    (h : x.2 = 0) : line x = 0 :=
  (congrArg (endEquiv x.1) ((Submodule.coe_eq_zero (x := (x.2 : x.1.detSections K d e))).2 h)).trans
    (endEquiv x.1).map_zero

theorem not_isThinAt_of_isComposite {e e' : ℤ} (k : Fin α.numClosed)
    {y : TwistedSimplex (det K d β.1 α) n e} {x : TwistedSimplex (det K d α β.1) n e'}
    {z : TwistedSimplex (det K d α α) n (e + e')} (h : IsComposite y x z) : ¬ IsThinAt k z.1 :=
  fun hz => by
    obtain ⟨i, j, -, h, -⟩ := h
    obtain ⟨w, hw⟩ := exists_incoming_ne_outgoing h k ((ExtendedSimplex.chart n).symm 0)
    exact hw (hz _ w)

/-- The thinnest annulus is no combination of surfaces that are glued along open boundaries. -/
theorem comp_ne_thin_refl [Nontrivial K] (hd : Even d) (k : Fin α.numClosed)
    (g : SurfaceChains (det K d β.1 α)) (f : SurfaceChains (det K d α β.1)) :
    comp K d α β.1 α g f ≠ thin K d (.refl α) := fun he => by
  obtain ⟨φ, h₀, h₁, h₂⟩ := exists_linearMap_of_property (K := K) hd (IsThinAt k)
    isThinAt_iff_of_isIso
  have hφ : ∀ {n : ℕ} {e : ℤ} (x : TwistedSimplex (det K d α α) n e), ¬ IsThinAt k x.1 →
      φ (surfaceChain x) = 0
    | 0, _, x, h => h₁ x h
    | _ + 1, _, x, _ => h₀ x
  have h0 : (comp K d α β.1 α).compr₂ φ = 0 :=
    SurfaceChains.hom_ext fun {q} _ y => SurfaceChains.hom_ext fun {p} _ x => by
      choose z hz using fun S : Finset ℕ => (isCompatible_isComposite α β.1 α).1
        (y.comap (pathVertex (n := q + p) q S))
        (x.comap (pathVertex p (Finset.range (q + p) \ S)))
      refine (congrArg φ ((existsUnique_isProductMap_isComposite K d α β.1 α).choose_spec.1 y x z
        fun S _ => hz S)).trans ?_
      rw [map_smul, map_sum]
      refine smul_eq_zero_of_right _ (Finset.sum_eq_zero fun S _ => ?_)
      rw [map_smul, hφ _ (not_isThinAt_of_isComposite k (hz S)), smul_zero]
  obtain ⟨x, hx, hc⟩ := (existsUnique_isThin K d (.refl α)).choose_spec.1
  have h3 : φ (surfaceChain x) = 0 :=
    (congrArg φ (hc.trans he.symm)).trans (LinearMap.congr_fun₂ h0 g f)
  have h4 : IsThinAt k x.1 := fun b z => ((isThin_iff.1 hx).1.outgoing b ⟨.inl k, z⟩).symm
  have hl := line_eq_zero (h₂ x h4 h3)
  obtain ⟨-, a, b, h⟩ := isThin_iff.1 hx
  exact zero_ne_one ((coordinate_eq_zero hl a b).symm.trans h)

end Chains

end FurtherNotions.OpenClosedModuli
