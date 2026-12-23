/-
The push-off homomorphisms of a surface of Euclidean 3-space on all closed curves of the surface.
-/
import Canon.Lemmas.Knot.SeifertPushOffHoms

/-!
# The push-off homomorphisms on all closed curves of a surface

Let `F` be a compact smooth surface in `ℝ³` with boundary curve `C` and unit normal field `ν`, and
`U = Knot.cutOpen F C` the complement of `F` in the complement of `C`.

* `Knot.exists_pushOff_homs_of_curves`: the homomorphisms `Ip`, `Im` induced on first homology by
  the push-offs of `F` to its two sides and the linking map `ℓ`, as in `Knot.exists_pushOff_homs`,
  for curves indexed by any finite type, with two additions: the coordinates of `ℓ` are the
  linking homomorphisms (`Knot.linkingHom`) of the given curves, and `Ip` and `Im` compute the
  classes of the push-offs of every closed curve of `F`, also of those that meet `C`.
-/

open scoped Manifold ContDiff Topology

noncomputable section

namespace Knot

variable {F C : Set (EuclideanSpace ℝ (Fin 3))}
  {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}

/-- **The push-off homomorphisms and the linking map, on all closed curves.**  Let `F` be a compact
smooth surface in `ℝ³` with boundary curve `C` and a smooth field `ν` of unit normal vectors, such
that the complement `U` of `F` in the complement of `C` is path connected.  Let `a i` be smooth
closed curves of `F`, indexed by a finite type and represented by elements `g i` of the
fundamental group of `F`, and let `S i j` be the linking number of `a i` with the push-off of
`a j` by `ε` along `ν`, for all small `ε > 0`.

Then there are `ε₀ > 0`, homomorphisms `Ip`, `Im` from the abelianised fundamental group of `F`
to that of `U`, and a homomorphism `ℓ` from the abelianised fundamental group of `U` to the
integer functions on the index type, such that

* `ℓ (Ip [g j]) i = S i j` and `ℓ (Im [g j]) i = S j i`;
* the `i`-th coordinate of `ℓ` is the linking homomorphism of the curve `a i`, on the image of a
  class under the inclusion of `U` in the complement of `a i`;
* for all continuous maps `ip`, `im` from `F \ C` to `U` that move every point `b` to
  `b + s ν(b)`, respectively to `b - s ν(b)`, with `0 < s ≤ ε₀` depending on `b`, and for every
  closed curve `c` of `F \ C`: the classes in `U` of the curves `ip ∘ c` and `im ∘ c` are the
  images under `Ip` and `Im` of the class of `c` in `F`;
* for every closed curve `c` of `F`, which may meet `C`, and `0 < s ≤ ε₀`: the classes in `U` of
  the closed curves `c + s ν` and `c - s ν` are the images under `Ip` and `Im` of the class of
  `c`. -/
theorem exists_pushOff_homs_of_curves (hF : IsCompact F)
    (hint : ∀ p ∈ F \ C, IsSurfaceAt F p) (hedge : ∀ p ∈ C, IsSurfaceWithEdgeAt F C p)
    (hν : ContDiff ℝ ∞ ν) (hunit : ∀ p ∈ F, ‖ν p‖ = 1)
    (ho : ∀ (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (w : EuclideanSpace ℝ (Fin 3)),
      (∀ s, 0 ≤ s → γ s ∈ F) → HasDerivWithinAt γ w (Set.Ici 0) 0 → inner ℝ (ν (γ 0)) w = 0)
    (hU : IsPathConnected (cutOpen F C)) (x₀ : F) (u₀ : ↥(cutOpen F C)) {ι : Type} [Finite ι]
    (a : ι → C(Circle, F))
    (hsm : ∀ i, ContDiff ℝ ∞ fun t : ℝ => (a i (Circle.exp t) : EuclideanSpace ℝ (Fin 3)))
    (g : ι → FundamentalGroup F x₀)
    (hrep : ∀ i, FundamentalGroup.RepresentsLoop (g i) (a i))
    (S : Matrix ι ι ℤ)
    (hS : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i j,
      S i j = curveLinkingNumber (fun t => (a i (Circle.exp t) : EuclideanSpace ℝ (Fin 3)))
        (IsSeifertMatrix.pushOff ν ε fun t => (a j (Circle.exp t) : EuclideanSpace ℝ (Fin 3)))) :
    ∃ ε₀ > 0, ∃ (Ip Im : Additive (Abelianization (FundamentalGroup F x₀)) →+
        Additive (Abelianization (FundamentalGroup ↥(cutOpen F C) u₀)))
      (ℓ : Additive (Abelianization (FundamentalGroup ↥(cutOpen F C) u₀)) →+ (ι → ℤ)),
      (∀ i j, ℓ (Ip (Additive.ofMul (Abelianization.of (g j)))) i = S i j) ∧
      (∀ i j, ℓ (Im (Additive.ofMul (Abelianization.of (g j)))) i = S j i) ∧
      (∀ (i : ι)
        (hK1 : ContDiff ℝ 1 fun t : ℝ => (a i (Circle.exp t) : EuclideanSpace ℝ (Fin 3)))
        (hKp : Function.Periodic
          (fun t : ℝ => (a i (Circle.exp t) : EuclideanSpace ℝ (Fin 3))) (2 * Real.pi))
        (hKF : ∀ t : ℝ, (a i (Circle.exp t) : EuclideanSpace ℝ (Fin 3)) ∈ F)
        (w : FundamentalGroup ↥(cutOpen F C) u₀),
        ℓ (Additive.ofMul (Abelianization.of w)) i =
          Multiplicative.toAdd (linkingHom hK1 hKp (cutOpenToCompl C hKF u₀)
            (FundamentalGroup.map (cutOpenToCompl C hKF) u₀ w))) ∧
      (∀ ip im : C(↥(F \ C), ↥(cutOpen F C)),
        (∀ b, ∃ s : ℝ, 0 < s ∧ s ≤ ε₀ ∧ ((ip b : ↥(Cᶜ)) : EuclideanSpace ℝ (Fin 3)) =
          (b : EuclideanSpace ℝ (Fin 3)) + s • ν b) →
        (∀ b, ∃ s : ℝ, 0 < s ∧ s ≤ ε₀ ∧ ((im b : ↥(Cᶜ)) : EuclideanSpace ℝ (Fin 3)) =
          (b : EuclideanSpace ℝ (Fin 3)) - s • ν b) →
        ∀ (c : C(Circle, ↥(F \ C))) (gp gm : FundamentalGroup ↥(cutOpen F C) u₀)
          (h : FundamentalGroup F x₀),
          FundamentalGroup.RepresentsLoop gp (ip.comp c) →
          FundamentalGroup.RepresentsLoop gm (im.comp c) →
          FundamentalGroup.RepresentsLoop h ((inclDiff F C).comp c) →
            Additive.ofMul (Abelianization.of gp) = Ip (Additive.ofMul (Abelianization.of h)) ∧
            Additive.ofMul (Abelianization.of gm) = Im (Additive.ofMul (Abelianization.of h))) ∧
      ∀ (c : C(Circle, F)) (s : ℝ), 0 < s → s ≤ ε₀ →
        ∀ (cp cm : C(Circle, ↥(cutOpen F C))),
          (∀ z, ((cp z : ↥(Cᶜ)) : EuclideanSpace ℝ (Fin 3)) =
            (c z : EuclideanSpace ℝ (Fin 3)) + s • ν (c z)) →
          (∀ z, ((cm z : ↥(Cᶜ)) : EuclideanSpace ℝ (Fin 3)) =
            (c z : EuclideanSpace ℝ (Fin 3)) - s • ν (c z)) →
          ∀ (gp gm : FundamentalGroup ↥(cutOpen F C) u₀) (h : FundamentalGroup F x₀),
            FundamentalGroup.RepresentsLoop gp cp →
            FundamentalGroup.RepresentsLoop gm cm →
            FundamentalGroup.RepresentsLoop h c →
              Additive.ofMul (Abelianization.of gp) = Ip (Additive.ofMul (Abelianization.of h)) ∧
              Additive.ofMul (Abelianization.of gm) =
                Im (Additive.ofMul (Abelianization.of h)) := by
  have hCF : C ⊆ F := fun p hp => IsSurfaceWithEdgeAt.mem (hedge p hp) hp
  have hνc : Continuous ν := hν.continuous
  obtain ⟨ε₁, hε₁, hcol⟩ := exists_pos_forall_sub_smul_ne_add_smul hF hint hedge
    hνc.continuousOn hunit ho
  obtain ⟨δ, hδ, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hS
  have hδ' : (0 : ℝ) < δ := hδ
  have hmin : 0 < min δ ε₁ := lt_min hδ' hε₁
  set ε₀ : ℝ := min δ ε₁ / 2 with hε₀
  have hε₀pos : 0 < ε₀ := by positivity
  have hε₀δ : ε₀ < δ := by
    have := min_le_left δ ε₁
    linarith
  have hε₀ε₁ : ε₀ < ε₁ := by
    have := min_le_right δ ε₁
    linarith
  -- the push-offs by at most `ε₀` leave the surface
  have hoffp : ∀ s : ℝ, 0 < s → s ≤ ε₀ → ∀ p ∈ F, p + s • ν p ∉ F := by
    intro s hs hs' p hp hmem
    have := hcol s hs (lt_of_le_of_lt hs' hε₀ε₁) 0 ⟨le_rfl, zero_le_one⟩ (p + s • ν p) hmem p hp
    simp at this
  have hoffm : ∀ s : ℝ, 0 < s → s ≤ ε₀ → ∀ p ∈ F, p - s • ν p ∉ F := by
    intro s hs hs' p hp hmem
    have := hcol s hs (lt_of_le_of_lt hs' hε₀ε₁) 1 ⟨zero_le_one, le_rfl⟩ p hp (p - s • ν p) hmem
    simp at this
  -- the two push-offs of the surface, as maps to the complement
  let pp : C(↥F, ↥(cutOpen F C)) := toCutOpen hCF
    ⟨fun p : F => (p : EuclideanSpace ℝ (Fin 3)) + ε₀ • ν p, by fun_prop⟩
    (fun p => hoffp ε₀ hε₀pos le_rfl p p.2)
  let pm : C(↥F, ↥(cutOpen F C)) := toCutOpen hCF
    ⟨fun p : F => (p : EuclideanSpace ℝ (Fin 3)) - ε₀ • ν p, by fun_prop⟩
    (fun p => hoffm ε₀ hε₀pos le_rfl p p.2)
  have : PathConnectedSpace ↥(cutOpen F C) := isPathConnected_iff_pathConnectedSpace.1 hU
  let qp : Path (pp x₀) u₀ := PathConnectedSpace.somePath _ _
  let qm : Path (pm x₀) u₀ := PathConnectedSpace.somePath _ _
  -- the curves and their linking homomorphisms
  set K : ι → ℝ → EuclideanSpace ℝ (Fin 3) :=
    fun i t => (a i (Circle.exp t) : EuclideanSpace ℝ (Fin 3)) with hKdef
  have hK1 : ∀ i, ContDiff ℝ 1 (K i) := fun i => (hsm i).of_le (by simp)
  have hKp : ∀ i, Function.Periodic (K i) (2 * Real.pi) := fun i t => by
    simp only [hKdef, Circle.periodic_exp t]
  have hKF : ∀ i t, K i t ∈ F := fun i t => (a i (Circle.exp t)).2
  let lk : ∀ i, FundamentalGroup ↥(cutOpen F C) u₀ →* Multiplicative ℤ := fun i =>
    (linkingHom (hK1 i) (hKp i) (cutOpenToCompl C (hKF i) u₀)).comp
      (FundamentalGroup.map (cutOpenToCompl C (hKF i)) u₀)
  -- the value of the linking homomorphisms on a differentiable closed curve off the surface
  have key : ∀ (i : ι) (w : FundamentalGroup ↥(cutOpen F C) u₀)
      (c : C(Circle, ↥(cutOpen F C))), FundamentalGroup.RepresentsLoop w c →
      ContDiff ℝ 1 (fun t : ℝ => ((c (Circle.exp t) : ↥(Cᶜ)) : EuclideanSpace ℝ (Fin 3))) →
      ((Multiplicative.toAdd (lk i w) : ℤ) : ℝ) * (4 * Real.pi) = linkingIntegral (K i)
        (fun t : ℝ => ((c (Circle.exp t) : ↥(Cᶜ)) : EuclideanSpace ℝ (Fin 3))) := by
    intro i w c hw hc
    have hw' := hw.map (cutOpenToCompl C (hKF i))
    have h1 := toAdd_linkingHom_mul_of_representsLoop (hK1 i) (hKp i) hw' hc
    exact h1
  have hround : ∀ (m : ℤ) (L : ℝ), (m : ℝ) * (4 * Real.pi) = L →
      round (L / (4 * Real.pi)) = m := by
    intro m L h
    have h4 : (4 * Real.pi) ≠ 0 := by positivity
    rw [← h, mul_div_assoc, div_self h4, mul_one, round_intCast]
  have hsmp : ∀ j, ContDiff ℝ 1 (fun t : ℝ => K j t + ε₀ • ν (K j t)) := fun j =>
    ((hsm j).add ((hν.comp (hsm j)).const_smul ε₀)).of_le (by simp)
  have hsmm : ∀ j, ContDiff ℝ 1 (fun t : ℝ => K j t - ε₀ • ν (K j t)) := fun j =>
    ((hsm j).sub ((hν.comp (hsm j)).const_smul ε₀)).of_le (by simp)
  -- the classes of the push-offs of a closed curve of the surface
  have hgen : ∀ (c : C(Circle, F)) (cp cm : C(Circle, ↥(cutOpen F C))),
      (∀ z, ∃ s : ℝ, 0 < s ∧ s ≤ ε₀ ∧ ((cp z : ↥(Cᶜ)) : EuclideanSpace ℝ (Fin 3)) =
        (c z : EuclideanSpace ℝ (Fin 3)) + s • ν (c z)) →
      (∀ z, ∃ s : ℝ, 0 < s ∧ s ≤ ε₀ ∧ ((cm z : ↥(Cᶜ)) : EuclideanSpace ℝ (Fin 3)) =
        (c z : EuclideanSpace ℝ (Fin 3)) - s • ν (c z)) →
      ∀ (gp gm : FundamentalGroup ↥(cutOpen F C) u₀) (h : FundamentalGroup F x₀),
        FundamentalGroup.RepresentsLoop gp cp → FundamentalGroup.RepresentsLoop gm cm →
        FundamentalGroup.RepresentsLoop h c →
          Additive.ofMul (Abelianization.of gp) =
            FundamentalGroup.abelianizationMap pp qp (Additive.ofMul (Abelianization.of h)) ∧
          Additive.ofMul (Abelianization.of gm) =
            FundamentalGroup.abelianizationMap pm qm (Additive.ofMul (Abelianization.of h)) := by
    intro c cp cm hcp hcm gp gm h hgp hgm hh
    -- the straight homotopies from `cp`, `cm` to the push-offs of `c` by `ε₀`
    have hbd : ∀ (t : unitInterval) (s : ℝ), 0 < s → s ≤ ε₀ →
        0 < (1 - (t : ℝ)) * s + (t : ℝ) * ε₀ ∧ (1 - (t : ℝ)) * s + (t : ℝ) * ε₀ ≤ ε₀ := by
      intro t s hs hs'
      have h0 := t.2.1
      have h1 := t.2.2
      refine ⟨?_, ?_⟩
      · rcases le_or_gt (t : ℝ) (1 / 2) with ht | ht
        · nlinarith [mul_nonneg h0 hε₀pos.le]
        · nlinarith [mul_nonneg (sub_nonneg.2 h1) hs.le]
      · nlinarith [mul_le_mul_of_nonneg_left hs' (sub_nonneg.2 h1)]
    have hHp : ∀ x : unitInterval × Circle,
        (1 - (x.1 : ℝ)) • ((cp x.2 : ↥(Cᶜ)) : EuclideanSpace ℝ (Fin 3)) +
          (x.1 : ℝ) • ((c x.2 : EuclideanSpace ℝ (Fin 3)) + ε₀ • ν (c x.2)) ∉ F := by
      rintro ⟨t, z⟩ hmem
      obtain ⟨s, hs, hs', he⟩ := hcp z
      have e : (1 - (t : ℝ)) • ((cp z : ↥(Cᶜ)) : EuclideanSpace ℝ (Fin 3)) +
          (t : ℝ) • ((c z : EuclideanSpace ℝ (Fin 3)) + ε₀ • ν (c z)) =
          (c z : EuclideanSpace ℝ (Fin 3)) + ((1 - (t : ℝ)) * s + (t : ℝ) * ε₀) • ν (c z) := by
        rw [he]
        module
      rw [e] at hmem
      exact hoffp _ (hbd t s hs hs').1 (hbd t s hs hs').2 _ (c z).2 hmem
    have hHm : ∀ x : unitInterval × Circle,
        (1 - (x.1 : ℝ)) • ((cm x.2 : ↥(Cᶜ)) : EuclideanSpace ℝ (Fin 3)) +
          (x.1 : ℝ) • ((c x.2 : EuclideanSpace ℝ (Fin 3)) - ε₀ • ν (c x.2)) ∉ F := by
      rintro ⟨t, z⟩ hmem
      obtain ⟨s, hs, hs', he⟩ := hcm z
      have e : (1 - (t : ℝ)) • ((cm z : ↥(Cᶜ)) : EuclideanSpace ℝ (Fin 3)) +
          (t : ℝ) • ((c z : EuclideanSpace ℝ (Fin 3)) - ε₀ • ν (c z)) =
          (c z : EuclideanSpace ℝ (Fin 3)) - ((1 - (t : ℝ)) * s + (t : ℝ) * ε₀) • ν (c z) := by
        rw [he]
        module
      rw [e] at hmem
      exact hoffm _ (hbd t s hs hs').1 (hbd t s hs hs').2 _ (c z).2 hmem
    have hhp : cp.Homotopic (pp.comp c) := by
      refine ⟨⟨toCutOpen hCF ⟨fun x : unitInterval × Circle =>
        (1 - (x.1 : ℝ)) • ((cp x.2 : ↥(Cᶜ)) : EuclideanSpace ℝ (Fin 3)) +
          (x.1 : ℝ) • ((c x.2 : EuclideanSpace ℝ (Fin 3)) + ε₀ • ν (c x.2)), by fun_prop⟩ hHp,
        fun z => ?_, fun z => ?_⟩⟩
      · refine Subtype.ext (Subtype.ext ?_)
        simp
      · refine Subtype.ext (Subtype.ext ?_)
        simp [pp]
    have hhm : cm.Homotopic (pm.comp c) := by
      refine ⟨⟨toCutOpen hCF ⟨fun x : unitInterval × Circle =>
        (1 - (x.1 : ℝ)) • ((cm x.2 : ↥(Cᶜ)) : EuclideanSpace ℝ (Fin 3)) +
          (x.1 : ℝ) • ((c x.2 : EuclideanSpace ℝ (Fin 3)) - ε₀ • ν (c x.2)), by fun_prop⟩ hHm,
        fun z => ?_, fun z => ?_⟩⟩
      · refine Subtype.ext (Subtype.ext ?_)
        simp
      · refine Subtype.ext (Subtype.ext ?_)
        simp [pm]
    exact ⟨FundamentalGroup.eq_abelianizationMap_of_representsLoop pp qp hh hgp hhp,
      FundamentalGroup.eq_abelianizationMap_of_representsLoop pm qm hh hgm hhm⟩
  refine ⟨ε₀, hε₀pos, FundamentalGroup.abelianizationMap pp qp,
    FundamentalGroup.abelianizationMap pm qm,
    AddMonoidHom.pi fun i => MonoidHom.toAdditiveLeft (Abelianization.lift (lk i)), ?_, ?_,
    fun i _ _ _ w => rfl, ?_, ?_⟩
  · intro i j
    have hval := key i _ (pp.comp (a j))
      ((FundamentalGroup.representsLoop_mulEquivOfPath_iff qp).2 ((hrep j).map pp)) (hsmp j)
    rw [hsub ⟨hε₀pos, hε₀δ⟩ i j]
    exact (hround _ _ hval).symm
  · intro i j
    have hval := key i _ (pm.comp (a j))
      ((FundamentalGroup.representsLoop_mulEquivOfPath_iff qm).2 ((hrep j).map pm)) (hsmm j)
    have hswap : linkingIntegral (K i) (fun t : ℝ => K j t - ε₀ • ν (K j t)) =
        linkingIntegral (K j) (fun t : ℝ => K i t + ε₀ • ν (K i t)) := by
      rw [linkingIntegral_add_smul_eq_sub_smul hν (hcol ε₀ hε₀pos hε₀ε₁) (hsm j) (hsm i) (hKp j)
        (hKp i) (hKF j) (hKF i)]
      exact linkingIntegral_symm (hK1 i) (hsmm j)
        fun s t h => hoffm ε₀ hε₀pos le_rfl _ (hKF j t) (h ▸ hKF i s)
    rw [hsub ⟨hε₀pos, hε₀δ⟩ j i]
    exact (hround _ _ (hval.trans hswap)).symm
  · intro ip im hip him c gp gm h hgp hgm hh
    exact hgen ((inclDiff F C).comp c) (ip.comp c) (im.comp c) (fun z => hip (c z))
      (fun z => him (c z)) gp gm h hgp hgm hh
  · intro c s hs hs' cp cm hcp hcm gp gm h hgp hgm hh
    exact hgen c cp cm (fun z => ⟨s, hs, hs', hcp z⟩) (fun z => ⟨s, hs, hs', hcm z⟩)
      gp gm h hgp hgm hh

end Knot

