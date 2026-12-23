/-
A chain of surfaces of a knot that leads to one which misses an unlinked circle.
-/
import Canon.Lemmas.Knot.CrossingTwist.Linking
import Canon.Lemmas.Knot.Signature.Chain
import Canon.Lemmas.Knot.Signature.Pages
import Mathlib.Geometry.Manifold.SmoothApprox

/-!
# Surfaces that miss an unlinked circle

A map to the circle that is continuous off a knot has winding number zero along every loop that
does not link the knot, since the meridian generates the abelianised group of the knot.  So the
map of the pages of a surface has a real lift along such an embedded loop, and a change of the
map by a smooth function with compact support off the knot makes the loop miss a level.

## Main results

* `Knot.exists_lift_along_loop`: the lift along the loop;
* `Knot.exists_shift_avoiding`: the change of the map;
* `Knot.exists_surface_chain_avoiding`: the chain of surfaces.
-/

open scoped Manifold ContDiff Topology
open Set Function AddCircle

namespace Knot

variable {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}

/-- A map to a circle that is continuous off a knot has a continuous real lift along every loop
that does not link the knot. -/
theorem exists_lift_along_loop {p : ℝ} (hp : 0 < p) {ψ : EuclideanSpace ℝ (Fin 3) → AddCircle p}
    (hψ : ∀ x, x ∉ range (K 0) → ContinuousAt ψ x) (ℓ : C(Circle, EuclideanSpace ℝ (Fin 3)))
    (hℓ : ∀ z, ℓ z ∉ range (K 0))
    (hlk : linkingWith ((K.contDiff 0).of_le ENat.LEInfty.out) (K.periodic 0) ℓ hℓ = 0) :
    ∃ θ : C(Circle, ℝ), ∀ z, (θ z : AddCircle p) = ψ (ℓ z) := by
  have : Fact (0 < p) := ⟨hp⟩
  obtain ⟨T⟩ := Tube.nonempty K
  let X := K.complementOf Finset.univ
  have hX : ∀ x : X, (x : EuclideanSpace ℝ (Fin 3)) ∉ range (K 0) := by
    rintro x ⟨t, ht⟩
    exact (K.mem_complementOf _ _).1 x.2 0 (Finset.mem_univ _) t ht
  have : PathConnectedSpace X :=
    isPathConnected_iff_pathConnectedSpace.1 (T.isPathConnected_complementOf _)
  let F : C(X, AddCircle p) := ⟨fun x => ψ x,
    continuous_iff_continuousAt.2 fun x =>
      ContinuousAt.comp (hψ x (hX x)) continuous_subtype_val.continuousAt⟩
  let fK : C(X, ↥(range (K 0))ᶜ) := ⟨fun x => ⟨x, hX x⟩, continuous_subtype_val.subtype_mk _⟩
  let b : X := T.meridianOf Finset.univ 0 1
  let μ : C(Circle, X) := T.meridianOf Finset.univ 0
  have hK : ContDiff ℝ 1 (K 0) := (K.contDiff 0).of_le ENat.LEInfty.out
  let W : FundamentalGroup X b →* Multiplicative ℤ :=
    (AddCircle.fundamentalGroupEquiv p (F b)).toMonoidHom.comp (FundamentalGroup.map F b)
  let lk : FundamentalGroup X b →* Multiplicative ℤ :=
    (linkingHom hK (K.periodic 0) (fK b)).comp (FundamentalGroup.map fK b)
  let incl : C(X, EuclideanSpace ℝ (Fin 3)) := ⟨Subtype.val, continuous_subtype_val⟩
  have hW : ∀ (g : FundamentalGroup X b) (γ : C(Circle, X)),
      FundamentalGroup.RepresentsLoop g γ →
      W g = AddCircle.fundamentalGroupEquiv p (F (γ 1))
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
          (FundamentalGroup.circleLoop (F.comp γ)))) := by
    intro g γ hg
    obtain ⟨q, hq⟩ := hg.map F
    show AddCircle.fundamentalGroupEquiv p (F b) (FundamentalGroup.map F b g) = _
    rw [← AddCircle.fundamentalGroupEquiv_mulEquivOfPath p q, hq]
    rfl
  have hlkval : ∀ (g : FundamentalGroup X b) (γ : C(Circle, X)),
      FundamentalGroup.RepresentsLoop g γ →
      lk g = Multiplicative.ofAdd
        (linkingWith hK (K.periodic 0) (incl.comp γ) fun z => hX (γ z)) :=
    fun g γ hg => linkingHom_eq_linkingWith hK (K.periodic 0) fK hg (incl.comp γ) (fun z => hX (γ z))
      fun z => rfl
  obtain ⟨g₀, hg₀⟩ := FundamentalGroup.exists_representsLoop b μ
  set e := linkingWith hK (K.periodic 0) (incl.comp μ) fun z => hX (μ z) with he
  have hee : e * e = 1 := by
    have h := CrossingTwist.linkingWith_meridianOf T 0 hK (K.periodic 0) (incl.comp μ)
      (fun z => hX (μ z)) fun z => rfl
    have h2 : ((e * e : ℤ) : ℝ) = ((1 : ℤ) : ℝ) := by
      push_cast
      rcases Real.sign_apply_eq_of_ne_zero _ (T.coreFrameDet_ne_zero 0) with hs | hs <;>
        rw [h, hs] <;> norm_num
    exact_mod_cast h2
  set m : ℤ := Multiplicative.toAdd (W g₀) * e with hm
  let ξ : FundamentalGroup X b →* Multiplicative ℤ := W * (zpowGroupHom (-m)).comp lk
  have hξ : ∀ g, ξ g = 1 := by
    refine T.eq_one_of_forall_meridianOf Finset.univ ξ fun i _ => ?_
    obtain rfl := Subsingleton.elim i 0
    refine FundamentalGroup.KillsLoop.of_representsLoop hg₀ ?_
    apply Multiplicative.toAdd.injective
    simp only [ξ, MonoidHom.mul_apply, MonoidHom.comp_apply, zpowGroupHom_apply, toAdd_mul,
      toAdd_zpow, toAdd_one, smul_eq_mul, hlkval g₀ μ hg₀, toAdd_ofAdd, ← he, hm]
    linear_combination -(Multiplicative.toAdd (W g₀)) * hee
  have hmem : ∀ z, ℓ z ∈ X := fun z => (K.mem_complementOf _ _).2 fun i _ t ht => by
    obtain rfl := Subsingleton.elim i 0
    exact hℓ z ⟨t, ht⟩
  let γ : C(Circle, X) := ⟨fun z => ⟨ℓ z, hmem z⟩, ℓ.continuous.subtype_mk _⟩
  obtain ⟨g, hg⟩ := FundamentalGroup.exists_representsLoop b γ
  have hW1 : W g = Multiplicative.ofAdd 0 := by
    have h := hξ g
    have h0 : lk g = 1 := by
      rw [hlkval g γ hg, show linkingWith hK (K.periodic 0) (incl.comp γ) (fun z => hX (γ z)) = 0 from
        hlk]
      rfl
    simpa [ξ, h0] using h
  -- a lift along the line, periodic because the winding number is zero
  obtain ⟨e₀, he₀⟩ := QuotientAddGroup.mk_surjective (ψ (ℓ (Circle.exp 0)))
  let f : C(ℝ, AddCircle p) := (F.comp γ).comp Circle.exp
  obtain ⟨h, ⟨hh0, hhf⟩, huniq⟩ :=
    (AddCircle.isCoveringMap_coe p).existsUnique_continuousMap_lifts f 0 e₀ he₀
  have hlift : ∀ t, (h t : AddCircle p) = ψ (ℓ (Circle.exp t)) := fun t => congr_fun hhf t
  have h2pi : h (2 * Real.pi) = h 0 := by
    let Γ : C(unitInterval, ℝ) := ⟨fun s => h (2 * Real.pi * s), by fun_prop⟩
    have hk := (AddCircle.fundamentalGroupEquiv_apply_eq_iff p
      (FundamentalGroup.circleLoop (F.comp γ)) Γ (fun s => hlift _) 0).1
      ((hW g γ hg).symm.trans hW1)
    simpa [Γ] using hk
  have hper : Periodic (h : ℝ → ℝ) (2 * Real.pi) := by
    have hsh := huniq ⟨fun t => h (t + 2 * Real.pi), by fun_prop⟩ ⟨?_, ?_⟩
    · exact fun t => DFunLike.congr_fun hsh t
    · show h (0 + 2 * Real.pi) = e₀
      rw [zero_add, h2pi, hh0]
    · funext t
      show ((h (t + 2 * Real.pi) : ℝ) : AddCircle p) = ψ (ℓ (Circle.exp t))
      rw [hlift, Circle.exp_add, Circle.exp_two_pi, mul_one]
  refine ⟨curveLoop h h.continuous hper, fun z => ?_⟩
  obtain ⟨t, rfl⟩ := exists_exp_eq z
  rw [curveLoop_exp]
  exact hlift t

/-- **A change of the map of the pages.**  If a map to the circle is smooth off a knot, some
smooth function with compact support off the knot changes it to one that takes nowhere the value
`0` on a given embedded loop that does not link the knot. -/
theorem exists_shift_avoiding {ψ : EuclideanSpace ℝ (Fin 3) → AddCircle (4 * Real.pi)}
    (hψ : HasSmoothLiftsOn ψ K.carrierᶜ) (ℓ : C(Circle, EuclideanSpace ℝ (Fin 3)))
    (hinj : Injective ℓ) (hℓ : ∀ z, ℓ z ∉ range (K 0))
    (hlk : linkingWith ((K.contDiff 0).of_le ENat.LEInfty.out) (K.periodic 0) ℓ hℓ = 0) :
    ∃ g : EuclideanSpace ℝ (Fin 3) → ℝ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧
      Disjoint (tsupport g) K.carrier ∧
      ∀ x ∈ range ℓ, ψ x + (g x : AddCircle (4 * Real.pi)) ≠ 0 := by
  have hcar : K.carrier = range (K 0) := by
    ext x
    simp only [Link.carrier, mem_iUnion]
    exact ⟨fun ⟨i, hi⟩ => by rwa [Subsingleton.elim i 0] at hi, fun h => ⟨0, h⟩⟩
  obtain ⟨θ, hθ⟩ := exists_lift_along_loop (by positivity) (ψ := ψ)
    (fun x hx => hψ.continuousAt (show x ∈ K.carrierᶜ by rwa [mem_compl_iff, hcar])) ℓ hℓ hlk
  have hcl : Topology.IsClosedEmbedding ℓ := ℓ.continuous.isClosedEmbedding hinj
  obtain ⟨G, -, hG⟩ := ContinuousMap.exists_extension_forall_mem_of_isClosedEmbedding
    (⟨fun z => 2 * Real.pi - θ z, by fun_prop⟩ : C(Circle, ℝ)) (t := univ) (fun _ => mem_univ _)
    univ_nonempty hcl
  have hsub : range ℓ ⊆ K.carrierᶜ := by
    rintro x ⟨z, rfl⟩
    rw [mem_compl_iff, hcar]
    exact hℓ z
  obtain ⟨N, hN, hℓN, hNK⟩ := exists_compact_between (isCompact_range ℓ.continuous)
    K.isCompact_carrier.isClosed.isOpen_compl hsub
  obtain ⟨χ, hχ1, hχ0, -, -⟩ := exists_continuous_one_zero_of_isCompact
    (isCompact_range ℓ.continuous) isOpen_interior.isClosed_compl
    (disjoint_compl_right_iff_subset.2 hℓN)
  obtain ⟨g, hg, hgd, hgs⟩ := (χ.continuous.mul G.continuous).exists_contDiff_approx (⊤ : ℕ∞)
    (continuous_const (y := Real.pi)) fun _ => Real.pi_pos
  have htsupp : tsupport g ⊆ N := closure_minimal (hgs.trans fun x hx =>
    interior_subset (not_not.1 fun hxN => hx (by simp [hχ0 hxN]))) hN.isClosed
  refine ⟨g, hg, hN.of_isClosed_subset (isClosed_tsupport g) htsupp,
    disjoint_left.2 fun x hx hxK => hNK (htsupp hx) hxK, ?_⟩
  rintro _ ⟨z, rfl⟩ h0
  rw [← hθ z, ← AddCircle.coe_add, ← AddCircle.coe_zero] at h0
  have hd := hgd (ℓ z)
  have hGz : G (ℓ z) = 2 * Real.pi - θ z := congr_fun hG z
  have hone : χ (ℓ z) = 1 := hχ1 (mem_range_self z)
  simp only [Pi.mul_apply, hone, one_mul, hGz, Real.dist_eq] at hd
  rw [abs_lt] at hd
  have hpi := Real.pi_pos
  have := eq_of_coe_eq_of_abs_sub_lt h0 (by
    rw [sub_zero, abs_of_pos (by positivity : (0 : ℝ) < 4 * Real.pi), abs_lt]
    constructor <;> linarith)
  linarith

/-- **A chain of surfaces to one that misses an unlinked circle.**  From every oriented surface of
a knot a chain of surfaces of the knot, whose neighbours meet only in the knot, leads to one that
misses a given embedded loop which does not link the knot. -/
theorem exists_surface_chain_avoiding {F : Set (EuclideanSpace ℝ (Fin 3))}
    {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hF : IsSeifertMatrix.IsOrientedSurface K F ν) (ℓ : C(Circle, EuclideanSpace ℝ (Fin 3)))
    (hinj : Injective ℓ) (hℓ : ∀ z, ℓ z ∉ range (K 0))
    (hlk : linkingWith ((K.contDiff 0).of_le ENat.LEInfty.out) (K.periodic 0) ℓ hℓ = 0) :
    ∃ F' ν', IsSeifertMatrix.IsOrientedSurface K F' ν' ∧ Disjoint F' (range ℓ) ∧
      Relation.ReflTransGen (fun A B => (∃ μ, IsSeifertMatrix.IsOrientedSurface K A μ) ∧
        (∃ μ, IsSeifertMatrix.IsOrientedSurface K B μ) ∧ A ∩ B = K.carrier) F F' := by
  obtain ⟨ψ, η, hη, -, hψ, -, hlev, -, hpages⟩ := exists_pages hF
  obtain ⟨g, hg, hgc, hgK, hgℓ⟩ := exists_shift_avoiding hψ ℓ hinj hℓ hlk
  refine exists_surface_chain_disjoint hψ (c₀ := 0) hη (fun a ha => ?_) hF (fun x hx => ?_) hg hgc
    hgK (isCompact_range ℓ.continuous) ?_ fun x hx => by
      simpa only [AddCircle.coe_zero] using hgℓ x hx
  · obtain ⟨-, P, N, hP, hPlev, hpos⟩ := hpages a ha
    refine ⟨P, N, hP, fun x hxK => ?_, fun x hx hxK => hpos x ⟨hx, hxK⟩⟩
    rw [zero_add]
    constructor
    · exact fun hx => ((Set.ext_iff.1 hPlev x).1 ⟨hx, hxK⟩).2
    · exact fun hx => ((Set.ext_iff.1 hPlev x).2 ⟨hxK, hx⟩).1
  · by_cases hxK : x ∈ K.carrier
    · exact Or.inl hxK
    · rw [AddCircle.coe_zero]
      exact Or.inr ((Set.ext_iff.1 hlev x).1 ⟨hx, hxK⟩).2
  · refine disjoint_left.2 ?_
    rintro _ ⟨z, rfl⟩ hzK
    obtain ⟨i, hi⟩ := mem_iUnion.1 hzK
    rw [Subsingleton.elim i 0] at hi
    exact hℓ z hi

end Knot
