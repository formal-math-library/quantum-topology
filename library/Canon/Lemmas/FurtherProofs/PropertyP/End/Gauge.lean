/-
Gauge equivalence of flat twisted connections from loops that generate the fundamental group.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.End.Transport
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.Solution

/-!
# Gauge equivalence of flat twisted connections

Let `N` be a covering of `Y` with the group `G`, and let `A` and `B` be flat twisted connections on
`N`.  A loop of `Y` lifts to a path from `x₀` to `g • x₀`, and the transport along the path times
the quaternion of `g` is the holonomy of the loop.  If one unit quaternion carries the holonomies of
`A` to those of `B` for loops which generate the fundamental group of `Y`, then `A` and `B` are
equivalent under a twisted gauge transformation.

## Main definitions and results

* `FurtherProofs.PropertyP.Intertwines`: the relation of the holonomies along a path.
* `FurtherProofs.PropertyP.exists_intertwiner`: the subgroup of the classes of loops.
* `FurtherProofs.PropertyP.isGaugeEquivalent_of_intertwines`: gauge equivalence.
-/

open Set Filter Topology InstantonFloer.Closed FarTopology.InstantonClosed.Casson
open scoped Manifold ContDiff Quaternion

noncomputable section

namespace FurtherProofs.PropertyP

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {o : Manifold.Orientation (𝓡 3) N} {e : OrientedFrame o}
  {A B : Form N} {G : Type*} [Group G] [MulAction G N] {q : G → ℍ[ℝ]}
  {τ τ' : PathTransport N (unitary ℍ[ℝ])} {u : G → unitary ℍ[ℝ]}

/-- The quaternion `c` at the end and the quaternion `d` at the beginning of a path from `x` to
`g • y` intertwine the holonomies. -/
def Intertwines (τ τ' : PathTransport N (unitary ℍ[ℝ])) (u : G → unitary ℍ[ℝ]) {x y : N} (g : G)
    (γ : Path x (g • y)) (d c : unitary ℍ[ℝ]) : Prop :=
  τ.toFun γ * u g * c = d * (τ'.toFun γ * u g)

/-- The group of a covering of a path-connected space is transitive on the components. -/
theorem exists_joined_smul {N Y G : Type*} [TopologicalSpace N] [TopologicalSpace Y]
    [PathConnectedSpace Y] [Group G] [MulAction G N] {π : N → Y} (hp : IsQuotientCoveringMap π G)
    (x y : N) : ∃ g : G, Joined x (g • y) := by
  obtain ⟨γ⟩ := PathConnectedSpace.joined (π x) (π y)
  obtain ⟨Γ, h2, h3⟩ := hp.isCoveringMap.exists_path_lifts γ x γ.source
  obtain ⟨g, hg⟩ : ∃ g : G, g • y = Γ 1 :=
    hp.apply_eq_iff_mem_orbit.1 ((congrFun h2 1).trans γ.target)
  exact ⟨g, ⟨⟨Γ, h3, hg.symm⟩⟩⟩

section Path

variable (ht : IsTwist e.toFun q) (hu : ∀ g, (u g : ℍ[ℝ]) = q g)
include ht hu

/-- The quaternions of a product. -/
theorem unit_mul (g h : G) : u (g * h) = u g * u h ∨ u (g * h) = -(u g * u h) := by
  rcases ht.mul g h with h1 | h1
  · exact Or.inl (Subtype.ext (by rw [hu, h1, ← hu, ← hu]; rfl))
  · exact Or.inr (Subtype.ext (by rw [hu, h1, ← hu, ← hu]; rfl))

/-- The quaternion of the neutral element. -/
theorem unit_one : u 1 = 1 ∨ u 1 = -1 := by
  rcases unit_mul ht hu 1 1 with h | h <;> rw [mul_one] at h
  · exact Or.inl (left_eq_mul.1 h)
  · exact Or.inr (mul_left_cancel (a := u 1) (by rw [mul_neg_one, h, neg_neg, ← h]))

/-- The quaternion of an inverse. -/
theorem unit_inv (g : G) : u g⁻¹ = (u g)⁻¹ ∨ u g⁻¹ = -(u g)⁻¹ := by
  have h : u g * u g⁻¹ = 1 ∨ u g * u g⁻¹ = -1 := by
    rcases unit_mul ht hu g g⁻¹ with h | h <;> rw [mul_inv_cancel] at h <;>
      rcases unit_one ht hu with h1 | h1 <;> rw [h1] at h
    · exact Or.inl h.symm
    · exact Or.inr h.symm
    · exact Or.inr (neg_eq_iff_eq_neg.1 h.symm)
    · exact Or.inl (neg_injective h.symm)
  rcases h with h | h
  · exact Or.inl (eq_inv_of_mul_eq_one_right h)
  · exact Or.inr (mul_left_cancel (a := u g) (by rw [h, mul_neg, mul_inv_cancel]))

/-- The transport along a path moved by the group. -/
theorem toFun_smul (hA : IsConnection (𝓡 3) q A) (hflat : ∀ x a, starCurvature e A a x = 0)
    (hτ : IsFlatTransport e A id τ) (g : G) {x y x' y' : N} (γ : Path x y) (γ' : Path x' y')
    (h : ∀ t, γ' t = g • γ t) : τ.toFun γ' = u g * τ.toFun γ * (u g)⁻¹ :=
  toFun_eq_of_smul_eq ht hA continuous_id (fun _ => Eventually.of_forall fun y => hflat y) hτ hτ g
    (hu g) γ γ' h

variable (hA : IsConnection (𝓡 3) q A) (hB : IsConnection (𝓡 3) q B)
  (hflat : ∀ x a, starCurvature e A a x = 0) (hflat' : ∀ x a, starCurvature e B a x = 0)
  (hτ : IsFlatTransport e A id τ) (hτ' : IsFlatTransport e B id τ')
include hA hB hflat hflat' hτ hτ'

/-- **Composition.** -/
theorem Intertwines.trans {x y z : N} {g h : G} {γ : Path x (g • y)} {γ' : Path y (h • z)}
    {a b c : unitary ℍ[ℝ]} (h₁ : Intertwines τ τ' u g γ a b) (h₂ : Intertwines τ τ' u h γ' b c)
    (δ : Path x ((g * h) • z)) (hδ : ∀ t, δ t = γ.trans
      (γ'.map (ht.contMDiff_smul g).continuous) t) : Intertwines τ τ' u (g * h) δ a c := by
  have e1 := toFun_smul ht hu hA hflat hτ g γ' (γ'.map (ht.contMDiff_smul g).continuous)
    fun _ => rfl
  have e2 := toFun_smul ht hu hB hflat' hτ' g γ' (γ'.map (ht.contMDiff_smul g).continuous)
    fun _ => rfl
  have key : τ.toFun γ * (u g * τ.toFun γ' * (u g)⁻¹) * (u g * u h) * c =
      a * (τ'.toFun γ * (u g * τ'.toFun γ' * (u g)⁻¹) * (u g * u h)) := by
    calc _ = τ.toFun γ * u g * (τ.toFun γ' * u h * c) := by group
      _ = τ.toFun γ * u g * b * (τ'.toFun γ' * u h) := by rw [h₂, mul_assoc _ b]
      _ = _ := by rw [h₁]; group
  rw [Intertwines, τ.toFun_congr δ _ hδ, τ'.toFun_congr δ _ hδ, τ.map_trans, τ'.map_trans, e1, e2]
  rcases unit_mul ht hu g h with h3 | h3 <;> rw [h3]
  · exact key
  · simp only [mul_neg, neg_mul, key]

/-- **Reversal.** -/
theorem Intertwines.symm {x y : N} {g : G} {γ : Path x (g • y)} {a b : unitary ℍ[ℝ]}
    (h : Intertwines τ τ' u g γ a b) (δ : Path y (g⁻¹ • x)) (hδ : ∀ t, g • δ t = γ.symm t) :
    Intertwines τ τ' u g⁻¹ δ b a := by
  have e1 := toFun_smul ht hu hA hflat hτ g δ γ.symm fun t => (hδ t).symm
  have e2 := toFun_smul ht hu hB hflat' hτ' g δ γ.symm fun t => (hδ t).symm
  rw [PathTransport.toFun_symm] at e1 e2
  have key : τ.toFun δ * (u g)⁻¹ * a = b * (τ'.toFun δ * (u g)⁻¹) := by
    have h1 : τ.toFun δ * (u g)⁻¹ = (τ.toFun γ * u g)⁻¹ := by
      rw [mul_inv_rev, e1]
      group
    have h2 : τ'.toFun δ * (u g)⁻¹ = (τ'.toFun γ * u g)⁻¹ := by
      rw [mul_inv_rev, e2]
      group
    rw [h1, h2, inv_mul_eq_iff_eq_mul, ← mul_assoc, eq_mul_inv_iff_mul_eq]
    exact Eq.symm h
  rcases unit_inv ht hu g with h3 | h3 <;> rw [Intertwines, h3]
  · exact key
  · simp only [mul_neg, neg_mul, key]

variable {Y : Type*} [TopologicalSpace Y] {π : N → Y}

/-- The classes of the loops whose holonomies are intertwined form a subgroup. -/
theorem exists_intertwiner (hp : IsQuotientCoveringMap π G) {x₀ : N} {y₀ : Y} (hx : π x₀ = y₀)
    (c : unitary ℍ[ℝ]) :
    ∃ S : Subgroup (FundamentalGroup Y y₀), ∀ (g : G) (γ : Path x₀ (g • x₀)) (p : Path y₀ y₀),
      (∀ t, p t = π (γ t)) →
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p) ∈ S ↔
          Intertwines τ τ' u g γ c c) := by
  subst hx
  have main : ∃ S : Subgroup (FundamentalGroup Y (π x₀)), ∀ δ, δ ∈ S ↔
      ∃ (g : G) (γ : Path x₀ (g • x₀)) (p : Path (π x₀) (π x₀)), (∀ t, p t = π (γ t)) ∧
        δ = FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p) ∧
          Intertwines τ τ' u g γ c c := by
    refine ⟨{ carrier := {δ | _}, mul_mem' := ?_, one_mem' := ?_, inv_mem' := ?_ },
      fun δ => Iff.rfl⟩
    · rintro _ _ ⟨g, γ, p, hγ, rfl, h⟩ ⟨g', γ', p', hγ', rfl, h'⟩
      refine ⟨g' * g, (γ'.trans (γ.map (ht.contMDiff_smul g').continuous)).cast rfl
        (mul_smul _ _ _), p'.trans p, fun t => ?_, rfl, ?_⟩
      · show p'.trans p t = π (γ'.trans (γ.map (ht.contMDiff_smul g').continuous) t)
        rw [Path.trans_apply, Path.trans_apply]
        split_ifs
        · exact hγ' _
        · exact (hγ _).trans (hp.map_smul g').symm
      · exact h'.trans ht hu hA hB hflat hflat' hτ hτ' h _ fun _ => rfl
    · let r : Path x₀ ((1 : G) • x₀) := (Path.refl x₀).cast rfl (one_smul _ _)
      refine ⟨1, r, Path.refl _, fun t => rfl, rfl, ?_⟩
      have h1 : ∀ ρ : PathTransport N (unitary ℍ[ℝ]), ρ.toFun r = 1 := fun ρ =>
        (ρ.toFun_congr r (Path.refl x₀) fun _ => rfl).trans (ρ.map_refl x₀)
      rcases unit_one ht hu with h | h <;> simp [Intertwines, h1, h]
    · rintro _ ⟨g, γ, p, hγ, rfl, h⟩
      refine ⟨g⁻¹, (γ.symm.map (ht.contMDiff_smul g⁻¹).continuous).cast (by simp) rfl, p.symm,
        fun t => ?_, rfl, h.symm ht hu hA hB hflat hflat' hτ hτ' _ fun t => ?_⟩
      · exact (hγ _).trans (hp.map_smul g⁻¹).symm
      · exact smul_inv_smul g _
  obtain ⟨S, hS⟩ := main
  refine ⟨S, fun g γ p hγ => ⟨fun h => ?_, fun h => (hS _).2 ⟨g, γ, p, hγ, rfl, h⟩⟩⟩
  obtain ⟨g', γ', p', hγ', hδ, h1⟩ := (hS _).1 h
  have h2 : p.Homotopic p' :=
    Path.Homotopic.Quotient.eq.1 (congrArg FundamentalGroup.toPath hδ)
  have h3 : γ.toContinuousMap.HomotopicRel γ'.toContinuousMap {0, 1} := by
    refine (hp.isCoveringMap.homotopicRel_iff_comp (f₀ := γ.toContinuousMap)
      (f₁ := γ'.toContinuousMap) ⟨0, Or.inl rfl, γ.source.trans γ'.source.symm⟩).2 ?_
    have h4 : (⟨π, hp.continuous⟩ : C(N, Y)).comp γ.toContinuousMap = p.toContinuousMap :=
      ContinuousMap.ext fun t => (hγ t).symm
    have h5 : (⟨π, hp.continuous⟩ : C(N, Y)).comp γ'.toContinuousMap = p'.toContinuousMap :=
      ContinuousMap.ext fun t => (hγ' t).symm
    rw [h4, h5]
    exact h2
  have h5 : g • x₀ = g' • x₀ := by
    obtain ⟨F⟩ := h3
    have h6 := (F.eq_fst 0 (x := 1) (Or.inr rfl)).symm.trans (F.eq_snd 0 (Or.inr rfl))
    simpa using h6
  obtain rfl : g = g' := by
    refine (inv_mul_eq_one.1 (ht.eq_one_of_smul_eq (g'⁻¹ * g) x₀ ?_)).symm
    rw [mul_smul, h5, inv_smul_smul]
  rw [Intertwines, τ.map_homotopic h3, τ'.map_homotopic h3]
  exact h1

/-- **Gauge equivalence.**  If a unit quaternion intertwines the holonomies of two flat twisted
connections along all paths from a point to its translates, and the group is transitive on the
components, the connections are equivalent. -/
theorem isGaugeEquivalent_of_intertwines {x₀ : N} {c : unitary ℍ[ℝ]}
    (hN : ∀ x, ∃ g : G, Joined x₀ (g • x))
    (h : ∀ (g : G) (γ : Path x₀ (g • x₀)), Intertwines τ τ' u g γ c c) :
    IsGaugeEquivalent e.toFun q A B := by
  have hA' : InstantonFloer.Closed.IsConnection A := fun a => ⟨(hA a).1, (hA a).2.1⟩
  have hB' : InstantonFloer.Closed.IsConnection B := fun a => ⟨(hB a).1, (hB a).2.1⟩
  have : LocallyPathConnectedSpace N :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) N
  have hU := IsOpen.pathComponent x₀
  let s : C(pathComponent x₀, N) := ⟨Subtype.val, continuous_subtype_val⟩
  have h1 : ∀ γ : Path x₀ x₀, τ'.toFun γ = c⁻¹ * τ.toFun γ * c := fun γ => by
    let r : Path x₀ ((1 : G) • x₀) := γ.cast rfl (one_smul G x₀)
    have h2 := h 1 r
    rw [Intertwines, τ.toFun_congr r γ fun _ => rfl, τ'.toFun_congr r γ fun _ => rfl] at h2
    rcases unit_one ht hu with h3 | h3 <;>
      simp only [h3, mul_one, mul_neg, neg_mul, neg_inj] at h2 <;>
      rw [mul_assoc, h2, inv_mul_cancel_left]
  obtain ⟨k, hk0, hk, hkB⟩ := exists_gaugeTransform_of_holonomyHom hA' hB' hU
    (isPathConnected_pathComponent (x := x₀)).isConnected (fun x _ => hflat x)
    (fun x _ => hflat' x) (x₀ := ⟨x₀, mem_pathComponent_self x₀⟩)
    (hτ.comap s) (hτ'.comap s) c fun δ => by
      induction δ using Quotient.inductionOn with
      | _ p =>
        show (τ'.toFun (p.map s.continuous))⁻¹ = c⁻¹ * (τ.toFun (p.map s.continuous))⁻¹ * c
        rw [h1]
        group
  have hgauge := (hτ.comap s).eq_gauge hA' hB' s.continuous hU (fun x => x.2)
    (fun x _ => hflat x) (fun x _ => hflat' x) hk hkB (hτ'.comap s)
  have h2 : ∀ {x : N} (γ : Path x₀ x), k x = (τ.toFun γ)⁻¹ * c * τ'.toFun γ := fun {x} γ => by
    have hγ : ∀ t, γ t ∈ pathComponent x₀ := fun t => ⟨(γ.subpath 0 t).cast γ.source.symm rfl⟩
    let γ' : Path (⟨x₀, mem_pathComponent_self x₀⟩ : pathComponent x₀) ⟨x, ⟨γ⟩⟩ :=
      ⟨⟨fun t => ⟨γ t, hγ t⟩, by fun_prop⟩, by simp, by simp⟩
    have h3 : τ'.toFun γ = (k x₀)⁻¹ * τ.toFun γ * k x :=
      congrArg (fun ρ : PathTransport _ (unitary ℍ[ℝ]) => ρ.toFun γ') hgauge
    rw [h3, show k x₀ = c from hk0]
    group
  -- the values at the translates of a point
  have key : ∀ {x : N} (g : G), Joined x₀ x → Joined x₀ (g • x) → k (g • x) * u g = u g * k x := by
    rintro x g ⟨δ⟩ ⟨ε⟩
    let δ' := δ.map (ht.contMDiff_smul g).continuous
    let γ : Path x₀ (g • x₀) := ε.trans δ'.symm
    have h3 : k (g • x₀) = (τ.toFun γ)⁻¹ * c * τ'.toFun γ := h2 γ
    have h4 : k (g • x) = (τ.toFun (γ.trans δ'))⁻¹ * c * τ'.toFun (γ.trans δ') := h2 _
    rw [τ.map_trans, τ'.map_trans, toFun_smul ht hu hA hflat hτ g δ δ' fun _ => rfl,
      toFun_smul ht hu hB hflat' hτ' g δ δ' fun _ => rfl] at h4
    have h5 := h g γ
    rw [Intertwines] at h5
    rw [h4, h2 δ]
    calc _ = u g * (τ.toFun δ)⁻¹ * (τ.toFun γ * u g)⁻¹ * (c * (τ'.toFun γ * u g)) *
          τ'.toFun δ := by group
      _ = _ := by rw [← h5]; group
  have hconj : ∀ (g h : G) (v : unitary ℍ[ℝ]),
      (u (g * h⁻¹))⁻¹ * v * u (g * h⁻¹) = u h * ((u g)⁻¹ * v * u g) * (u h)⁻¹ := fun g h v => by
    rcases unit_mul ht hu g h⁻¹ with h5 | h5 <;> rcases unit_inv ht hu h with h6 | h6 <;>
      simp only [h5, h6, mul_neg, neg_mul, neg_neg, inv_neg] <;> group
  choose r hr using hN
  let K : N → unitary ℍ[ℝ] := fun x => (u (r x))⁻¹ * k (r x • x) * u (r x)
  have hK : ∀ {x : N} (g : G), Joined x₀ (g • x) → K x = (u g)⁻¹ * k (g • x) * u g :=
    fun {x} g hg => by
      have e1 : (r x * g⁻¹) • g • x = r x • x := by rw [smul_smul, inv_mul_cancel_right]
      have h3 := hconj (r x) g (k (r x • x))
      rw [← e1, mul_assoc, key (r x * g⁻¹) hg (e1 ▸ hr x), inv_mul_cancel_left, e1] at h3
      rw [h3]
      simp only [K]
      group
  have hnear : ∀ {x : N} (g : G), Joined x₀ (g • x) →
      (fun y => (K y : ℍ[ℝ])) =ᶠ[𝓝 x]
        fun y => ((u g)⁻¹ : unitary ℍ[ℝ]) * (k (g • y) : ℍ[ℝ]) * u g :=
    fun {x} g hg => by
      filter_upwards [(ht.contMDiff_smul g).continuous.continuousAt.eventually (hU.mem_nhds hg)]
        with y hy
      rw [hK g hy]
      rfl
  have hks : ∀ {x : N} (g : G), Joined x₀ (g • x) →
      ContMDiffAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun y => (k (g • y) : ℍ[ℝ])) x := fun {x} g hg =>
    (hk.contMDiffAt (hU.mem_nhds hg)).comp x (ht.contMDiff_smul g x)
  refine ⟨fun x => (K x : ℍ[ℝ]), ⟨fun x => ?_, fun x => CStarRing.norm_coe_unitary _,
    fun g x => ?_⟩, funext fun a => funext fun x => ?_⟩
  · exact (((contDiff_const.mul contDiff_id).mul contDiff_const).contDiffAt.comp_contMDiffAt
      (hks (r x) (hr x))).congr_of_eventuallyEq (hnear _ (hr x))
  · have e1 : (r x * g⁻¹) • g • x = r x • x := by rw [smul_smul, inv_mul_cancel_right]
    have h3 : K (g • x) * u g = u g * K x := by
      rw [hK (x := g • x) (r x * g⁻¹) (e1 ▸ hr x), e1, hconj, inv_mul_cancel_right]
    simpa only [Submonoid.coe_mul, hu] using congrArg Subtype.val h3
  · have h0 := hr x
    set g := r x
    have hq0 := ht.ne_zero g
    have hv0 : (k (g • x) : ℍ[ℝ]) ≠ 0 := norm_ne_zero_iff.1 (by simp)
    have hu' : ((u g)⁻¹ : unitary ℍ[ℝ]) = (q g)⁻¹ :=
      eq_inv_of_mul_eq_one_left (by rw [← hu, ← Submonoid.coe_mul, inv_mul_cancel]; rfl)
    have h3 := hkB (g • x) h0 a
    have h4 : e.deriv a (fun y => (k (g • y) : ℍ[ℝ])) x =
        e.deriv a (fun y => (k y : ℍ[ℝ])) (g • x) :=
      (ht.isFrameIdentification g).frameDeriv_comp (mem_univ x) a
        ((hk.contMDiffAt (hU.mem_nhds h0)).mdifferentiableAt (by simp))
    have h5 : e.deriv a (fun y => (K y : ℍ[ℝ])) x =
        (q g)⁻¹ * e.deriv a (fun y => (k y : ℍ[ℝ])) (g • x) * q g := by
      rw [deriv_congr_germ e a (hnear g h0), ← h4, hu', hu, mul_assoc]
      simp only [mul_assoc]
      exact Manifold.frameDeriv_clm_apply e.toFun a (ContinuousLinearMap.mul ℝ ℍ[ℝ] (q g)⁻¹ ∘L
        (ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip (q g)) ((hks g h0).mdifferentiableAt (by simp))
    have h6 : (K x : ℍ[ℝ]) = (q g)⁻¹ * k (g • x) * q g := by
      rw [hK g h0, Submonoid.coe_mul, Submonoid.coe_mul, hu', hu]
    rw [InstantonFloer.Closed.gaugeTransform, (hA a).2.2 g x, (hB a).2.2 g x] at h3
    have h7 : B a x = (q g)⁻¹ * (q g * B a x * (q g)⁻¹) * q g := by simp [mul_assoc, hq0]
    rw [h7, h3]
    show (K x : ℍ[ℝ])⁻¹ * A a x * K x + (K x : ℍ[ℝ])⁻¹ * e.deriv a (fun y => (K y : ℍ[ℝ])) x = _
    rw [h5, h6]
    simp [mul_assoc, mul_add, add_mul, hq0]

end Path

end FurtherProofs.PropertyP

end
