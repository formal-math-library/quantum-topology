/-
Periodic maps with orbit maps to the 3-sphere branched along a great circle are conjugate.
-/
import Canon.Lemmas.Covering.Classification
import Canon.Lemmas.Knot.GreatCircleGroup
import Canon.Lemmas.Knot.Periodic.RotationFrame
import Canon.Lemmas.Knot.SphereTubeWinding
import Canon.Lemmas.Knot.TubeComplement
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.LocalDiffeomorphMapNhds
import Canon.Lemmas.Manifold.LocalDiffeomorphOfCompLeft
import Mathlib.Analysis.Complex.Convex

/-!
# Conjugate periodic maps

Let `g` be a map of a 3-manifold with `g^[p] = id` that turns the discs of a tube `T` of a knot
`K` by the angle `2π/p` and whose powers `g^[i]`, `0 < i < p`, fix no point off `K`.  An axis
quotient of `g` is a map `P` to a 3-manifold with a knot `L` and a tube `S` of `L` that is, off
`K`, a local diffeomorphism onto the complement of `L` with the orbits of `g` as its fibres, and
that sends `T (t, w)` to `S (t, w ^ p)`.  Off `K` it is a covering, and the meridian of `S` lifts
to a path from a point to its image under `g`.

For the standard tube of the great circle of the 3-sphere the meridian generates the group of the
complement.  So two maps with axis quotients to it are conjugate, by a diffeomorphism that carries
the one tube to the other.

## Main definitions

* `Knot.IsAxisQuotient`: the axis quotients.

## Main results

* `Knot.IsAxisQuotient.exists_isQuotientCoveringMap`: off the knot an axis quotient is a covering.
* `Knot.IsAxisQuotient.exists_diffeomorph`: two maps with axis quotients to the great circle are
  conjugate.
-/

open Filter Function Metric Set Topology unitInterval
open scoped Manifold ContDiff

noncomputable section

namespace Knot

variable {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]

/-- The map `P` is an axis quotient of `g`, for the tube `T` of the knot `K` and the tube `S` of
the knot `L`: off `K` it is a local diffeomorphism onto the complement of `L` with the orbits of
`g` as its fibres, and in the tubes it raises the disc coordinate to the power `p`. -/
structure IsAxisQuotient {K : Link (𝓡 3) M 1} {L : Link (𝓡 3) N 1} (T : Tube K) (S : Tube L)
    (g : M → M) (p : ℕ) (P : M → N) : Prop where
  /-- Off the knot the map is a local diffeomorphism. -/
  isLocalDiffeomorphAt : ∀ x ∉ K.carrier, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ P x
  /-- Off the knot the fibres are the orbits. -/
  apply_eq_iff : ∀ x ∉ K.carrier, ∀ y ∉ K.carrier, P x = P y ↔ ∃ i : ℕ, g^[i] x = y
  /-- The complement of the one knot goes onto the complement of the other. -/
  image_compl : P '' K.carrierᶜ = L.carrierᶜ
  /-- In the tubes the map raises the disc coordinate to the power `p`. -/
  apply_tube : ∀ (t : ℝ) (w : ℂ), w ≠ 0 → ‖w‖ ≤ 1 → P (T 0 (t, w)) = S 0 (t, w ^ p)

namespace IsAxisQuotient

variable {K : Link (𝓡 3) M 1} {L : Link (𝓡 3) N 1} {T : Tube K} {S : Tube L} {g : M → M}
  {P : M → N} {p : ℕ}

/-- A periodic map that turns the discs of a tube of a knot carries the complement of the knot to
itself. -/
theorem mapsTo_compl (hp : 0 < p) (hper : g^[p] = id)
    (hrot : ∀ t w, g (T 0 (t, w)) = T 0 (t, Complex.exp (2 * Real.pi * Complex.I / p) * w)) :
    MapsTo g K.carrierᶜ K.carrierᶜ := by
  intro x hx hgx
  have hinj : Injective g := by
    have h : Injective (g^[p - 1] ∘ g) := by
      rw [← iterate_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hp, hper]
      exact injective_id
    exact h.of_comp
  obtain ⟨i, t, ht⟩ := mem_iUnion.1 hgx
  rw [Subsingleton.elim i 0, ← T.core] at ht
  have h : g (T 0 (t, 0)) = g x := by rw [hrot, mul_zero, ht]
  exact hx ((hinj h) ▸ (T.mem_carrier_iff_snd_eq_zero (t, 0)).2 rfl)

/-- Off the knot an axis quotient is a covering of the complement of the other knot, with the
powers of the map as its deck transformations. -/
theorem exists_isQuotientCoveringMap [T2Space M] [T2Space N] [NeZero p]
    (h : IsAxisQuotient T S g p P) (hg : Continuous g) (hper : g^[p] = id)
    (hfree : ∀ x ∉ K.carrier, ∀ i, 0 < i → i < p → g^[i] x ≠ x)
    (hrot : ∀ t w, g (T 0 (t, w)) = T 0 (t, Complex.exp (2 * Real.pi * Complex.I / p) * w)) :
    ∃ (_ : MulAction (Multiplicative (ZMod p)) K.complement) (π : K.complement → L.complement),
      IsQuotientCoveringMap π (Multiplicative (ZMod p)) ∧ (∀ x, (π x : N) = P x) ∧
        ∀ x : K.complement,
          ((Multiplicative.ofAdd (1 : ZMod p) • x : K.complement) : M) = g x := by
  have hmaps := mapsTo_compl (T := T) (Nat.pos_of_neZero p) hper hrot
  have hperiod : ∀ x, IsPeriodicPt g p x := fun x => congrFun hper x
  let act : MulAction (Multiplicative (ZMod p)) K.complement :=
    { smul := fun a x => ⟨g^[a.toAdd.val] x, hmaps.iterate _ x.2⟩
      one_smul := fun x => Subtype.ext (by
        show g^[(0 : ZMod p).val] (x : M) = x
        rw [ZMod.val_zero, iterate_zero_apply])
      mul_smul := fun a b x => Subtype.ext (by
        show g^[(a.toAdd + b.toAdd).val] (x : M) = g^[a.toAdd.val] (g^[b.toAdd.val] x)
        rw [ZMod.val_add, (hperiod _).iterate_mod_apply, iterate_add_apply]) }
  have hval : ∀ (a : Multiplicative (ZMod p)) (x : K.complement),
      ((a • x : K.complement) : M) = g^[a.toAdd.val] x := fun _ _ => rfl
  let π : K.complement → L.complement :=
    fun x => ⟨P x, (h.image_compl ▸ mem_image_of_mem P x.2 : P x ∈ L.carrierᶜ)⟩
  have hopen : IsOpenMap π := by
    rw [L.complement.isOpenEmbedding'.isOpenMap_iff, isOpenMap_iff_nhds_le]
    intro x
    have h1 : map (Subtype.val ∘ π) (𝓝 x) = map P (map Subtype.val (𝓝 x)) := map_map.symm
    rw [h1, map_nhds_subtype_coe_eq_nhds x.2 (K.complement.isOpen.mem_nhds x.2)]
    exact ((h.isLocalDiffeomorphAt x x.2).map_nhds_eq').ge
  have hcont : Continuous π := continuous_induced_rng.2 (continuous_iff_continuousAt.2
    fun x : K.complement => (h.isLocalDiffeomorphAt x x.2).contMDiffAt.continuousAt.comp
      continuousAt_subtype_val)
  have hsurj : Surjective π := fun y => by
    obtain ⟨x, hx, hxy⟩ := (h.image_compl ▸ y.2 : (y : N) ∈ P '' K.carrierᶜ)
    exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩
  have : ContinuousConstSMul (Multiplicative (ZMod p)) K.complement :=
    ⟨fun a => ((hg.iterate _).comp continuous_subtype_val).subtype_mk _⟩
  refine ⟨act, π, .of_free_finite (hopen.isQuotientMap hcont hsurj) (fun {x y} => ?_)
    fun a x hax => ?_, fun _ => rfl, fun x => ?_⟩
  · rw [show π x = π y ↔ P y = P x from Subtype.ext_iff.trans eq_comm,
      h.apply_eq_iff y y.2 x x.2]
    constructor
    · rintro ⟨i, hi⟩
      refine ⟨Multiplicative.ofAdd (i : ZMod p), Subtype.ext ?_⟩
      show g^[(i : ZMod p).val] (y : M) = x
      rw [ZMod.val_natCast, (hperiod _).iterate_mod_apply, hi]
    · rintro ⟨a, rfl⟩
      exact ⟨_, rfl⟩
  · by_contra ha
    exact hfree x x.2 a.toAdd.val (Nat.pos_of_ne_zero fun h0 => ha (by simpa using h0))
      (ZMod.val_lt _) (congrArg Subtype.val hax)
  · rw [hval, toAdd_ofAdd, ZMod.val_one_eq_one_mod, (hperiod _).iterate_mod_apply, iterate_one]

/-- The meridian lifts to a path from a point to its image under the map, so its holonomy is the
map. -/
theorem fundamentalGroupToMulOpposite_meridian [T2Space M] [T2Space N] [NeZero p]
    (h : IsAxisQuotient T S g p P)
    (hrot : ∀ t w, g (T 0 (t, w)) = T 0 (t, Complex.exp (2 * Real.pi * Complex.I / p) * w))
    [MulAction (Multiplicative (ZMod p)) K.complement] {π : K.complement → L.complement}
    (hπ : IsQuotientCoveringMap π (Multiplicative (ZMod p))) (hπP : ∀ x, (π x : N) = P x)
    (hgen : ∀ x : K.complement,
      ((Multiplicative.ofAdd (1 : ZMod p) • x : K.complement) : M) = g x)
    {x₀ : L.complement} (m : Path x₀ x₀)
    (hm : ∀ s : I, (m s : N) = S 0 (0, Complex.exp (2 * Real.pi * s * Complex.I)))
    (e : π ⁻¹' {x₀}) (he : ((e : K.complement) : M) = T 0 (0, 1)) :
    hπ.fundamentalGroupToMulOpposite e
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk m)) =
      MulOpposite.op (Multiplicative.ofAdd 1) := by
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne p)
  rw [hπ.fundamentalGroupToMulOpposite_apply_eq_Iff]
  refine Eq.trans ?_ (hπ.isCoveringMap.monodromy_mk_eq_of_lift m e
    (Γ := fun s => ⟨T 0 (0, Complex.exp (2 * Real.pi * s * Complex.I / p)),
      T.mem_complement 0 0 (Complex.exp_ne_zero _)⟩) ?_ (fun s => ?_) ?_).symm
  · refine Subtype.ext ((hgen _).trans ?_)
    rw [he, hrot, mul_one]
    simp
  · exact ((T.contMDiff 0).continuous.comp (by fun_prop)).subtype_mk _
  · refine Subtype.ext ((hπP _).trans ?_)
    have h1 : ‖Complex.exp (2 * Real.pi * s * Complex.I / p)‖ = 1 := by
      rw [show (2 * Real.pi * (s : ℝ) * Complex.I / p : ℂ) =
        ((2 * Real.pi * s / p : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    rw [hm s, h.apply_tube 0 _ (Complex.exp_ne_zero _) h1.le, ← Complex.exp_nat_mul,
      mul_div_cancel₀ _ hp]
  · refine Subtype.ext (Eq.trans ?_ he.symm)
    simp

end IsAxisQuotient

/-- Two homomorphisms from the group of the great circle that agree on the meridian of its
standard tube are equal. -/
theorem SphereTube.monoidHom_ext {G : Type*} [Group G] {x₀ : greatCircle.complement}
    {f₁ f₂ : FundamentalGroup greatCircle.complement x₀ →* G} (m : Path x₀ x₀)
    (hm : ∀ s : I, ((m s : greatCircle.complement) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
      tube 0 0 (0, Complex.exp (2 * Real.pi * s * Complex.I)))
    (h : f₁ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk m)) =
      f₂ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk m))) : f₁ = f₂ := by
  have h1 : groupEquiv x₀ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk m)) =
      Multiplicative.ofAdd 1 := groupEquivOfEq_meridian 0 carrier_greatCircle m hm
  have h2 : f₁.comp (groupEquiv x₀).symm.toMonoidHom = f₂.comp (groupEquiv x₀).symm.toMonoidHom :=
    MonoidHom.ext_mint (by
      show f₁ ((groupEquiv x₀).symm _) = f₂ ((groupEquiv x₀).symm _)
      rw [← h1, MulEquiv.symm_apply_apply, h])
  ext y
  simpa using DFunLike.congr_fun h2 (groupEquiv x₀ y)

namespace IsAxisQuotient

variable [T2Space M] [T2Space N] {K₁ : Link (𝓡 3) M 1} {K₂ : Link (𝓡 3) N 1} {T₁ : Tube K₁}
  {T₂ : Tube K₂} {g₁ : M → M} {g₂ : N → N} {P₁ : M → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
  {P₂ : N → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} {p : ℕ}

/-- Two periodic maps with axis quotients to the great circle are related, off the knots, by an
equivariant bijection that carries the one tube to the other. -/
theorem exists_lift (hp : 0 < p) (h₁ : IsAxisQuotient T₁ (SphereTube.tube 0) g₁ p P₁)
    (h₂ : IsAxisQuotient T₂ (SphereTube.tube 0) g₂ p P₂)
    (hg₁ : Continuous g₁) (hg₂ : Continuous g₂) (hper₁ : g₁^[p] = id) (hper₂ : g₂^[p] = id)
    (hfree₁ : ∀ x ∉ K₁.carrier, ∀ i, 0 < i → i < p → g₁^[i] x ≠ x)
    (hfree₂ : ∀ x ∉ K₂.carrier, ∀ i, 0 < i → i < p → g₂^[i] x ≠ x)
    (hrot₁ : ∀ t w, g₁ (T₁ 0 (t, w)) =
      T₁ 0 (t, Complex.exp (2 * Real.pi * Complex.I / p) * w))
    (hrot₂ : ∀ t w, g₂ (T₂ 0 (t, w)) =
      T₂ 0 (t, Complex.exp (2 * Real.pi * Complex.I / p) * w)) :
    ∃ ψ : K₁.complement → K₂.complement, Continuous ψ ∧ Bijective ψ ∧
      (∀ x, P₂ (ψ x) = P₁ x) ∧ (∀ x y : K₁.complement, g₁ x = y → g₂ (ψ x) = ψ y) ∧
      ∀ t w (hw : w ≠ 0), ‖w‖ ≤ 1 →
        (ψ ⟨T₁ 0 (t, w), T₁.mem_complement 0 t hw⟩ : N) = T₂ 0 (t, w) := by
  have : NeZero p := ⟨hp.ne'⟩
  obtain ⟨act₁, π₁, hπ₁, hP₁, hgen₁⟩ := h₁.exists_isQuotientCoveringMap hg₁ hper₁ hfree₁ hrot₁
  obtain ⟨act₂, π₂, hπ₂, hP₂, hgen₂⟩ := h₂.exists_isQuotientCoveringMap hg₂ hper₂ hfree₂ hrot₂
  have : LocallyPathConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) _
  have : LocallyPathConnectedSpace SphereTube.greatCircle.complement :=
    SphereTube.greatCircle.complement.isOpen.locallyPathConnectedSpace
  -- the meridian and the points above its base point
  let x₀ : SphereTube.greatCircle.complement :=
    ⟨SphereTube.tube 0 0 (0, 1), (SphereTube.tube 0).mem_complement 0 0 one_ne_zero⟩
  let m : Path x₀ x₀ :=
    { toFun := fun s => ⟨SphereTube.tube 0 0 (0, Complex.exp (2 * Real.pi * s * Complex.I)),
        (SphereTube.tube 0).mem_complement 0 0 (Complex.exp_ne_zero _)⟩
      continuous_toFun :=
        (((SphereTube.tube 0).contMDiff 0).continuous.comp (by fun_prop)).subtype_mk _
      source' := Subtype.ext (by simp [x₀])
      target' := Subtype.ext (by simp [x₀]) }
  have hbase₁ : π₁ ⟨T₁ 0 (0, 1), T₁.mem_complement 0 0 one_ne_zero⟩ = x₀ :=
    Subtype.ext ((hP₁ _).trans ((h₁.apply_tube 0 1 one_ne_zero norm_one.le).trans
      (by rw [one_pow])))
  have hbase₂ : π₂ ⟨T₂ 0 (0, 1), T₂.mem_complement 0 0 one_ne_zero⟩ = x₀ :=
    Subtype.ext ((hP₂ _).trans ((h₂.apply_tube 0 1 one_ne_zero norm_one.le).trans
      (by rw [one_pow])))
  obtain ⟨ψ, hψ, hψπ, hψG, hψe⟩ := hπ₁.exists_equivariant_map hπ₂ ⟨_, hbase₁⟩ ⟨_, hbase₂⟩
    (SphereTube.monoidHom_ext m (fun _ => rfl)
      ((h₁.fundamentalGroupToMulOpposite_meridian hrot₁ hπ₁ hP₁ hgen₁ m (fun _ => rfl) _ rfl).trans
        (h₂.fundamentalGroupToMulOpposite_meridian hrot₂ hπ₂ hP₂ hgen₂ m (fun _ => rfl) _
          rfl).symm))
  refine ⟨ψ, hψ, hπ₁.bijective_of_equivariant hπ₂ hψG hψπ, fun x => ?_, fun x y hxy => ?_,
    fun t w hw hw1 => ?_⟩
  · rw [← hP₂, hψπ, hP₁]
  · rw [← hgen₂, ← hψG]
    congr 2
    exact Subtype.ext ((hgen₁ x).trans hxy)
  · -- both sides lift one map of a convex set and agree at a point
    have key : EqOn (fun q : ℝ × ℂ => ψ ⟨T₁ 0 (q.1, Complex.exp q.2),
        T₁.mem_complement 0 q.1 (Complex.exp_ne_zero _)⟩)
        (fun q => ⟨T₂ 0 (q.1, Complex.exp q.2),
          T₂.mem_complement 0 q.1 (Complex.exp_ne_zero _)⟩) {q | q.2.re ≤ 0} := by
      refine hπ₂.isCoveringMap.eqOn_of_comp_eqOn (a := (0, 0)) ?_ ?_ ?_ (fun q hq => ?_) ?_ ?_
      · exact ((convex_halfSpace_re_le 0).linear_preimage (LinearMap.snd ℝ ℝ ℂ)).isPreconnected
      · exact (hψ.comp (((T₁.contMDiff 0).continuous.comp
          (by fun_prop)).subtype_mk _)).continuousOn
      · exact (((T₂.contMDiff 0).continuous.comp (by fun_prop)).subtype_mk _).continuousOn
      · have hn : ‖Complex.exp q.2‖ ≤ 1 := by
          rw [Complex.norm_exp]
          exact Real.exp_le_one_iff.2 hq
        refine Subtype.ext ?_
        simp only [comp_apply]
        rw [hψπ, hP₁, hP₂, h₁.apply_tube _ _ (Complex.exp_ne_zero _) hn,
          h₂.apply_tube _ _ (Complex.exp_ne_zero _) hn]
      · simp
      · simpa using hψe
    have h := congrArg Subtype.val (key (x := (t, Complex.log w)) (by
      show (Complex.log w).re ≤ 0
      rw [Complex.log_re]
      exact Real.log_nonpos (norm_nonneg _) hw1))
    simpa only [Complex.exp_log hw] using h

/-- **Conjugate periodic maps.**  Two periodic maps of 3-manifolds that turn the discs of tubes
of two knots by the angle `2π/p`, are free off the knots and have axis quotients to the great
circle of the 3-sphere are conjugate by a diffeomorphism that carries the one tube to the
other. -/
theorem exists_diffeomorph (hp : 0 < p) (h₁ : IsAxisQuotient T₁ (SphereTube.tube 0) g₁ p P₁)
    (h₂ : IsAxisQuotient T₂ (SphereTube.tube 0) g₂ p P₂)
    (hg₁ : Continuous g₁) (hg₂ : Continuous g₂) (hper₁ : g₁^[p] = id) (hper₂ : g₂^[p] = id)
    (hfree₁ : ∀ x ∉ K₁.carrier, ∀ i, 0 < i → i < p → g₁^[i] x ≠ x)
    (hfree₂ : ∀ x ∉ K₂.carrier, ∀ i, 0 < i → i < p → g₂^[i] x ≠ x)
    (hrot₁ : ∀ t w, g₁ (T₁ 0 (t, w)) =
      T₁ 0 (t, Complex.exp (2 * Real.pi * Complex.I / p) * w))
    (hrot₂ : ∀ t w, g₂ (T₂ 0 (t, w)) =
      T₂ 0 (t, Complex.exp (2 * Real.pi * Complex.I / p) * w)) :
    ∃ φ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ N, (∀ x, φ (g₁ x) = g₂ (φ x)) ∧
      ∀ t w, ‖w‖ ≤ 1 → φ (T₁ 0 (t, w)) = T₂ 0 (t, w) := by
  classical
  have := K₁.isManifold
  have := K₂.isManifold
  obtain ⟨ψ, hψ, hψb, hψP, hψg, hψT⟩ := exists_lift hp h₁ h₂ hg₁ hg₂ hper₁ hper₂ hfree₁ hfree₂
    hrot₁ hrot₂
  let φ : M → N := fun x => if hx : x ∈ K₁.complement then ψ ⟨x, hx⟩ else T₁.descend (T₂ 0) x
  have hφ : ∀ x : K₁.complement, φ x = ψ x := fun x => dif_pos x.2
  have hcore₁ : ∀ {x : M}, x ∉ K₁.complement → ∃ t : ℝ, x = T₁ 0 (t, 0) := fun {x} hx => by
    obtain ⟨i, t, ht⟩ := mem_iUnion.1 (not_not.1 hx : x ∈ K₁.carrier)
    exact ⟨t, by rw [T₁.core, ← ht, Subsingleton.elim i 0]⟩
  have hφT : ∀ t w, ‖w‖ ≤ 1 → φ (T₁ 0 (t, w)) = T₂ 0 (t, w) := fun t w hw => by
    by_cases h0 : w = 0
    · have hx : T₁ 0 (t, w) ∉ K₁.complement :=
        not_not.2 ((T₁.mem_carrier_iff_snd_eq_zero (t, w)).2 h0)
      exact (dif_neg hx).trans (T₁.descend_apply (T₂.periodic 0) (t, w))
    · exact (hφ ⟨_, T₁.mem_complement 0 t h0⟩).trans (hψT t w h0 hw)
  have hloc : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ φ := fun x => by
    by_cases hx : x ∈ K₁.complement
    · have hev : ∀ᶠ y in 𝓝 x, y ∈ K₁.complement := K₁.complement.isOpen.mem_nhds hx
      have hc : ContinuousAt φ x := by
        have h : Continuous (K₁.complement.1.domRestrict φ) :=
          (continuous_subtype_val.comp hψ).congr fun y => (hφ y).symm
        exact (continuousOn_iff_continuous_domRestrict.2 h).continuousAt hev
      refine .of_comp_left hc (h₂.isLocalDiffeomorphAt _ ?_)
        (Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq (h₁.isLocalDiffeomorphAt x hx) ?_)
      · rw [hφ ⟨x, hx⟩]
        exact (ψ ⟨x, hx⟩).2
      · filter_upwards [hev] with y hy
        rw [comp_apply, hφ ⟨y, hy⟩, hψP]
    · obtain ⟨t, rfl⟩ := hcore₁ hx
      refine Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq
        (Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
          BoundarylessManifold.isInteriorPoint
          (.of_forall fun _ => (T₁.contMDiff_self 0).contMDiffAt) (T₁.mfderiv_self_bijective 0 _))
        (Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
          BoundarylessManifold.isInteriorPoint
          (.of_forall fun _ => (T₂.contMDiff_self 0).contMDiffAt)
          (T₂.mfderiv_self_bijective 0 (t, 0))) ?_
      have hev : ∀ᶠ q : ℝ × ℂ in 𝓝 (t, 0), ‖q.2‖ < 1 :=
        (continuous_snd.norm.tendsto (t, (0 : ℂ))).eventually_lt_const (by simp)
      filter_upwards [hev] with q hq
      exact hφT q.1 q.2 hq.le
  have hmem : ∀ x, x ∈ K₁.complement ↔ φ x ∈ K₂.complement := fun x => by
    by_cases hx : x ∈ K₁.complement
    · exact iff_of_true hx (hφ ⟨x, hx⟩ ▸ (ψ ⟨x, hx⟩).2)
    · obtain ⟨t, rfl⟩ := hcore₁ hx
      refine iff_of_false hx ?_
      rw [hφT t 0 (by simp)]
      exact not_not.2 ((T₂.mem_carrier_iff_snd_eq_zero (t, 0)).2 rfl)
  have hbij : Bijective φ := by
    constructor
    · intro x y hxy
      by_cases hx : x ∈ K₁.complement
      · have hy : y ∈ K₁.complement := (hmem y).2 (hxy ▸ (hmem x).1 hx)
        rw [hφ ⟨x, hx⟩, hφ ⟨y, hy⟩] at hxy
        exact congrArg Subtype.val (hψb.1 (Subtype.ext hxy))
      · have hy : y ∉ K₁.complement := fun hy => hx ((hmem x).2 (hxy ▸ (hmem y).1 hy))
        obtain ⟨s, rfl⟩ := hcore₁ hx
        obtain ⟨t, rfl⟩ := hcore₁ hy
        rw [hφT s 0 (by simp), hφT t 0 (by simp)] at hxy
        obtain ⟨k, hk⟩ := T₂.exists_int_of_apply_eq hxy
        rw [← sub_add_cancel s t, hk, add_comm, T₁.apply_add_int_mul]
    · intro y
      by_cases hy : y ∈ K₂.complement
      · obtain ⟨x, hx⟩ := hψb.2 ⟨y, hy⟩
        exact ⟨x, (hφ x).trans (congrArg Subtype.val hx)⟩
      · obtain ⟨i, t, rfl⟩ := mem_iUnion.1 (not_not.1 hy : y ∈ K₂.carrier)
        exact ⟨T₁ 0 (t, 0), by rw [hφT t 0 (by simp), T₂.core, Subsingleton.elim i 0]⟩
  refine ⟨hloc.diffeomorphOfBijective hbij, fun x => ?_, hφT⟩
  show φ (g₁ x) = g₂ (φ x)
  by_cases hx : x ∈ K₁.complement
  · have hgx : g₁ x ∈ K₁.complement := mapsTo_compl hp hper₁ hrot₁ hx
    rw [hφ ⟨x, hx⟩, hψg ⟨x, hx⟩ ⟨_, hgx⟩ rfl, hφ ⟨_, hgx⟩]
  · obtain ⟨t, rfl⟩ := hcore₁ hx
    rw [hrot₁, mul_zero, hφT t 0 (by simp), hrot₂, mul_zero]

end IsAxisQuotient

end Knot
