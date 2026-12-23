/-
A bounding four-manifold with a twisted intersection form that is not zero.
-/
import Canon.Lemmas.TopologicalTheories.Rank.Base.BaseForm
import Canon.Lemmas.TopologicalTheories.Rank.Base.BaseModel
import Canon.Lemmas.TopologicalTheories.Rank.Base.BaseTubes
import Canon.Lemmas.FurtherTheory.RhoInvariant.BaseSurface
import Canon.Lemmas.FurtherTheory.RhoInvariant.LevineSignature.SurfaceBand

/-!
# The filling of a twisted genus one knot

For `m ≥ 1` the knot on the twisted bands with linking numbers `-2`, `-m` has a zero surgery that
bounds the four-ball glued along a band about the surface to the solid torus times the circle: a
`0`-solution of second Betti number two with the twisted intersection form `baseForm m t`.

Route: `FurtherTheory.Rho.exists_twistedSurface`, the band of
`Knot.IsSeifertMatrix.IsOrientedSurface.exists_band`, then the lemmas
`FarTopology.Rank.Base.exists_baseTubes`, `FarTopology.Rank.Base.exists_baseModel` and
`FarTopology.Rank.Base.exists_baseForm`.

## Main results

* `FurtherTheory.Rho.exists_baseFilling`: the filling.
-/

open Set Function Metric Topology Real AlgebraicTopology
open Knot hiding bandParam
open FarTopology FarTopology.Rank FarTopology.Rank.Base
open Surface (StandardCut.carrier)
open Knot.SliceBoundary (arcPoint)
open TopologicalFour.InfiniteRank (pullCochain)
open TopManifold.IsRhoInvariant (IsRelativeFundamentalCycle)
open scoped Manifold

noncomputable section

namespace FurtherTheory.Rho

/-- **The band about the surface.**  It ends on a zero framed tube in the arc and is the normal
push over the part `x ≤ 1/2` of the cut torus. -/
theorem exists_cutBand {k : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    {F : Set (EuclideanSpace ℝ (Fin 3))} {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hor : IsSeifertMatrix.IsOrientedSurface k F ν) (e : StandardCut.carrier 1 ≃ₜ F)
    (he : ∀ x : StandardCut.carrier 1, (e x : EuclideanSpace ℝ (Fin 3)) ∈ k.carrier ↔
      (x : EuclideanSpace ℝ (Fin 3)) 0 = Surface.StandardCut.level 1) :
    ∃ (T : Tube k.toSphere) (δ : ℝ) (β : C(StandardCut.carrier 1 × ℝ, T.exterior))
      (r : TopManifold.boundary 2 (StandardCut.carrier 1) ≃ₜ Circle),
      T.IsZeroFramed ∧ 0 < δ ∧ IsOpenEmbedding β ∧
      (∀ z s, β (z.1, s) = T.framingTorus (r z, arcPoint s)) ∧
      (∀ q, β q ∈ range T.framingTorus →
        q.1 ∈ TopManifold.boundary 2 (StandardCut.carrier 1)) ∧
      (∀ (x : StandardCut.carrier 1) s, (x : EuclideanSpace ℝ (Fin 3)) 0 ≤ 1 / 2 →
        (β (x, s)).1 = stereoInv ((e x : EuclideanSpace ℝ (Fin 3)) +
          (δ * (s / (1 + |s|))) • ν (e x))) ∧
      ∀ x y : StandardCut.carrier 1, (x : EuclideanSpace ℝ (Fin 3)) 0 ≤ 1 / 2 →
        (y : EuclideanSpace ℝ (Fin 3)) 0 ≤ 1 / 2 → ∀ u v : ℝ, |u| < δ → |v| < δ →
        (e x : EuclideanSpace ℝ (Fin 3)) + u • ν (e x) = e y + v • ν (e y) → x = y ∧ u = v := by
  have : CompactSpace (StandardCut.carrier 1) :=
    (Surface.StandardCut.isOfType_carrier 1).compactSpace
  set Q : Set (EuclideanSpace ℝ (Fin 3)) := (fun x : StandardCut.carrier 1 =>
    (e x : EuclideanSpace ℝ (Fin 3))) '' {x | (x : EuclideanSpace ℝ (Fin 3)) 0 ≤ 1 / 2}
  have hQ : IsCompact Q :=
    ((isClosed_le ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.comp
      continuous_subtype_val) continuous_const).isCompact).image
      (continuous_subtype_val.comp e.continuous)
  have hQk : Disjoint Q k.carrier := disjoint_left.2 fun p ⟨x, hx, hxp⟩ hpk => by
    have hx' : (x : EuclideanSpace ℝ (Fin 3)) 0 ≤ 1 / 2 := hx
    subst hxp
    linarith [(he x).1 hpk, half_lt_level]
  obtain ⟨T, δ, β, hT, hδ, -, hβ, -, hend, htor, hpush⟩ := hor.exists_band hQ hQk one_pos
  obtain ⟨r, hr⟩ := exists_rimParameter
    (fun p hp => IsSurfaceWithEdgeAt.mem (hor.2.2.1 p hp) hp) e he
  have heo : IsOpenEmbedding fun q : StandardCut.carrier 1 × ℝ => (e q.1, q.2) :=
    (e.prodCongr (Homeomorph.refl ℝ)).isOpenEmbedding
  refine ⟨T, δ, β.comp ⟨_, heo.continuous⟩, r, hT, hδ, hβ.comp heo, fun z s => Subtype.ext ?_,
    fun q hq => HalfSolvable.mem_boundary_cutCarrier.2
      ((he _).1 (htor (e q.1) q.2 (by rwa [Tube.range_framingTorus] at hq))),
    fun x s hx => hpush _ s ⟨x, hx, rfl⟩, fun x y hx hy u v hu hv h => ?_⟩
  · have h2 := T.framingTorus_exp (Complex.arg (r z : ℂ)) (arcPoint s)
    rw [Circle.exp_arg] at h2
    rw [h2]
    exact (hend (e z.1) _ s (hr z)).trans (by rw [arcPoint, Circle.coe_exp])
  · have hh : β (e x, bandParam δ u) = β (e y, bandParam δ v) := Subtype.ext (by
      rw [hpush _ _ ⟨x, hx, rfl⟩, hpush _ _ ⟨y, hy, rfl⟩, bandHeight_bandParam hu,
        bandHeight_bandParam hv, h])
    obtain ⟨h2, h3⟩ := Prod.ext_iff.1 (hβ.injective hh)
    exact ⟨e.injective h2, by rw [← bandHeight_bandParam hu, show bandParam δ u = bandParam δ v
      from h3, bandHeight_bandParam hv]⟩

/-- The parameters about a height that is farther from zero than the radius, or zero, have the
sign of the height. -/
theorem sign_of_mem_window {δ c r y : ℝ} (hr : 0 < r) (hcr : |c| + r < δ / 2) (hc : c = 0 ∨ r < |c|)
    (h : bandParam δ (c - r) < y ∧ y < bandParam δ (c + r) ∧ |y| < 1) :
    |y| < 1 ∧ (0 < bandParam δ c → 0 < y) ∧ (bandParam δ c < 0 → y < 0) := by
  have hden : ∀ u : ℝ, |u| ≤ |c| + r → 0 < δ - |u| := fun u hu => by
    linarith [abs_nonneg c]
  have hd := hden c (by linarith)
  refine ⟨h.2.2, fun hp => ?_, fun hn => ?_⟩
  · have hc0 : 0 < c := (div_pos_iff_of_pos_right hd).1 hp
    have hrc : r < c := by
      rcases hc with hc | hc
      · linarith
      · rwa [abs_of_pos hc0] at hc
    exact (div_pos (sub_pos.2 hrc) (hden _ (by
      rw [abs_of_pos (sub_pos.2 hrc), abs_of_pos hc0]; linarith))).trans h.1
  · have hc0 : c < 0 := by
      by_contra hle
      exact absurd hn (not_lt.2 (div_nonneg (not_lt.1 hle) hd.le))
    have hrc : c + r < 0 := by
      rcases hc with hc | hc
      · linarith
      · rw [abs_of_neg hc0] at hc; linarith
    exact h.2.1.trans (div_neg_of_neg_of_pos hrc (hden _ (by
      rw [abs_of_neg hrc, abs_of_neg hc0]; linarith)))

/-- **The filling of a twisted genus one knot**, for every positive parameter. -/
theorem exists_baseFilling {m : ℕ} (hm : 1 ≤ m) :
    ∃ (K : Link (𝓡 3) CappedTube.Sphere₃ 1) (T : Tube K) (W : Type) (_ : TopologicalSpace W)
      (i : C(T.ZeroSurgerySpace, W)) (z : singularChain W 4), T.IsZeroFramed ∧ IsBase m i z := by
  obtain ⟨k, F, ν, hor, e, σ, he, hσ, hlk⟩ := exists_twistedSurface (-2) (-(m : ℤ))
  obtain ⟨T, δ, β, r, hT, hδ, hβ, hrim, htor, hpush, hinj⟩ := exists_cutBand hor e he
  obtain ⟨η, hη, hηδ, sx, sy, hovals, hrims, htable⟩ :=
    exists_baseTubes hor e hσ (ε₀ := 1) hlk hδ hpush hinj
  have habs : ∀ q : ℝ, |q| ≤ 1 / 2 → |q * η| + η / 32 < η := fun q hq => by
    rw [abs_mul, abs_of_pos hη]
    nlinarith
  have hfar : ∀ q : ℝ, 1 / 32 < |q| → η / 32 < |q * η| := fun q hq => by
    rw [abs_mul, abs_of_pos hη]
    nlinarith
  have hr0 : (0 : ℝ) < η / 32 := by linarith
  have hoval : ∀ q : ℝ, |q| ≤ 1 / 2 → q = 0 ∨ 1 / 32 < |q| →
      ∃ (K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) (Tk : Tube K),
        IsBandTube β ovalFamily Tk (bandParam δ (q * η)) ∧
        SignType.sign (Tk.coreFrameDet 0) = sx ∧
        (K 0 : ℝ → EuclideanSpace ℝ (Fin 3)) =
          IsSeifertMatrix.pushOff ν (q * η) (fun t => σ (0, t)) := fun q hq hq' => by
    obtain ⟨K, Tk, ρ, s, hρb, hρ, hρm, hρ0, hs, hsm, hs0, hsb, hK, htube, -, hsign⟩ :=
      hovals (q * η) (η / 32) hr0 (habs q hq)
    exact ⟨K, Tk, ⟨ρ, s, hρ, hρm, hρ0, hρb, hs, hsm, hs0, fun y => sign_of_mem_window hr0
      (by linarith [habs q hq]) (hq'.imp (fun h => by rw [h, zero_mul]) (hfar q)) (hsb y),
      fun t z _ => htube t z⟩, hsign, hK⟩
  have hrim' : ∀ q : ℝ, |q| ≤ 1 / 2 → 1 / 32 < |q| →
      ∃ (K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) (Tk : Tube K),
        IsBandTube β rimFamily Tk (bandParam δ (q * η)) ∧
        SignType.sign (Tk.coreFrameDet 0) = sy ∧
        (K 0 : ℝ → EuclideanSpace ℝ (Fin 3)) =
          IsSeifertMatrix.pushOff ν (q * η) (fun t => σ (t - π / 2, π)) := fun q hq hq' => by
    obtain ⟨K, Tk, ρ, s, hρb, hρ, hρm, hρ0, hs, hsm, hs0, hsb, hK, htube, hsign⟩ :=
      hrims (q * η) (η / 32) hr0 (habs q hq)
    exact ⟨K, Tk, ⟨ρ, s, hρ, hρm, hρ0, hρb, hs, hsm, hs0, fun y => sign_of_mem_window hr0
      (by linarith [habs q hq]) (Or.inr (hfar q hq')) (hsb y),
      fun t z _ => htube t z⟩, hsign, hK⟩
  obtain ⟨K₀, T₀, ρ₀, s₀, hρ₀b, hρ₀, -, -, hs₀, -, -, hs₀b, -, htube₀, hlk₀, -⟩ :=
    hovals 0 (η / 32) hr0 (by rw [abs_zero]; linarith)
  obtain ⟨W, tW, j, j₂, p, i, z, μ, ψ, hj, hglue, hmeet, ⟨hWc, hWm, -⟩, -, -, hz, hrank, hsol, -,
    -, ha₂, haj, hμ, hψ, ha, haψ⟩ := exists_baseModel hT β hβ r hrim htor T₀ (by rw [hlk₀]; rfl)
      hρ₀ hρ₀b hs₀ (fun y => (hs₀b y).2.2) htube₀
  have : T2Space W := hWm.t2Space
  have h := IsSeamGlued.of_model hβ r hrim htor hj hglue hmeet
  obtain ⟨C₀, U₀, hU₀, hU₀s, hC₀⟩ := hoval 0 (by norm_num) (Or.inl rfl)
  obtain ⟨C₁, U₁, hU₁, hU₁s, hC₁⟩ := hoval (1 / 8) (by norm_num) (Or.inr (by norm_num))
  have hq : ∀ (q : ℝ) (i : Fin 2), |![q, -q] i| = |q| := fun q i => by fin_cases i <;> simp
  choose Cy Uy hUy hUys hCy using fun i => hrim' (![1 / 2, -(1 / 2)] i)
    (by rw [hq]; norm_num) (by rw [hq]; norm_num)
  choose Cy' Uy' hUy' hUys' hCy' using fun i => hrim' (![1 / 4, -(1 / 4)] i)
    (by rw [hq]; norm_num) (by rw [hq]; norm_num)
  have hlt : ∀ q : ℝ, |q| ≤ 1 / 2 → |q * η| < η := fun q hq => by linarith [habs q hq]
  rw [zero_mul, show bandParam δ 0 = 0 by simp [bandParam]] at hU₀
  rw [zero_mul] at hC₀
  have hpar : ∀ u : ℝ, 0 < u → u < δ / 2 → bandParam δ u ∈ Ioo (0 : ℝ) 1 := fun u h0 hu => by
    refine ⟨div_pos h0 (by rw [abs_of_pos h0]; linarith), ?_⟩
    exact (abs_lt.1 (abs_bandParam_lt_one (by rwa [abs_of_pos h0]))).2
  have hneg : ∀ u : ℝ, bandParam δ (-u) = -bandParam δ u := fun u => by
    simp [bandParam, neg_div]
  have hd := hpar (1 / 2 * η) (by linarith) (by linarith)
  have hd' := hpar (1 / 4 * η) (by linarith) (by linarith)
  have hdd : bandParam δ (1 / 2 * η) ≠ bandParam δ (1 / 4 * η) :=
    (bandParam_strictMonoOn δ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
      (by linarith)).ne'
  obtain ⟨t, ht, φ, hφ, hform⟩ := exists_baseForm h ha haj ha₂ hz hm
    (hpar (1 / 8 * η) (by linarith) (by linarith)) hd hd' hdd U₀ U₁ hU₀ hU₁
    Uy Uy' (fun i => by
      have := hUy i
      fin_cases i
      · exact this
      · simpa [hneg, neg_mul] using this)
    (fun i => by
      have := hUy' i
      fin_cases i
      · exact this
      · simpa [hneg, neg_mul] using this)
    hU₀s hU₁s hUys hUys' (ε := -1) (Or.inr rfl)
    (by
      rw [hC₀, hC₁]
      exact ((htable 0 (1 / 8 * η) (by rwa [abs_zero]) (hlt _ (by norm_num))).1
        (by linarith : (0 : ℝ) < 1 / 8 * η).ne).1)
    (fun i i' => by
      rw [hCy, hCy']
      refine ((htable _ _ (hlt _ (by rw [hq]; norm_num)) (hlt _ (by rw [hq]; norm_num))).1
        fun h => ?_).2
      have := congrArg abs (mul_right_cancel₀ hη.ne' h)
      rw [hq, hq] at this
      norm_num at this)
    (fun i => by
      rw [hC₀, hCy]
      have h2 := htable 0 (![1 / 2, -(1 / 2)] i * η) (by rwa [abs_zero])
        (hlt _ (by rw [hq]; norm_num))
      fin_cases i
      · exact h2.2.1 (show (0 : ℝ) < 1 / 2 * η by linarith)
      · exact h2.2.2 (show -(1 / 2) * η < (0 : ℝ) by linarith))
  exact ⟨k.toSphere, T, W, tW, i, t • z, hT, hsol,
    isRelativeFundamentalCycle_zsmul hz (Int.isUnit_iff.2 ht), hrank, μ, ψ, _, hμ, hψ, ha, haψ,
    φ, hφ, hform⟩

end FurtherTheory.Rho

end
