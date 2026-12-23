/-
Push-up maps in the universal cover of a fibred 3-manifold.
-/
import Canon.Bridge.Proofs.Surface.UniversalCoverExtensor
import Canon.Lemmas.FurtherTheorems.Covering.TotalSpace
import Canon.Lemmas.FurtherTheorems.FibredClass.HeightDeck
import Canon.Lemmas.FurtherTheorems.FibredClass.Proofs.Simplex
import Canon.Lemmas.Topology.Grid.PushUp
import Canon.Manifold3.RealClass
import Canon.Manifold3.ThurstonNorm.Proofs.ResolutionCore

/-!
# Push-up maps

Let `α` and `α β` be classes that turn forward along one field, with the norms of `α` and `β`
adding up.  The sheets of a least pair cut the universal cover into cells which retract onto their
ends, so the cover is pushed up, a bounded distance at a time, without loss of height for `β` beyond
a constant.  If `α β` is a multiple of a fibred class `φ`, this gives maps of the universal cover of
the fibre which follow the monodromy, or any homeomorphism isotopic to it, up to bounded errors.

## Main results

* `FurtherTheorems.FibredClass.exists_lift_isRetractOf`: the cells of a least pair.
* `FurtherTheorems.FibredClass.exists_pushUp`: the maps of the universal cover.
* `FurtherTheorems.FibredClass.exists_pushUp_fibre`: the maps of the universal cover of the fibre.
-/

open Set Function Topology Manifold3
open scoped Manifold ContDiff Real Pointwise

namespace FurtherTheorems.FibredClass

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace 3) N]
  [IsManifold (𝓡∂ 3) ∞ N] {x₀ : N} [T2Space N] [CompactSpace N] [ConnectedSpace N]

/-- **The cells of a least pair.**  If `f` and `G` are forward along one field in the classes `α`
and `α β`, the norm of `α` is not zero and the norms of `α` and `β` add, then some maps in the
classes `α` and `β` have real lifts to the universal cover such that it retracts onto the staircases
and onto the upper ends of the cells. -/
theorem exists_lift_isRetractOf (o : Manifold.Orientation (𝓡∂ 3) N)
    {α β : FundamentalGroup N x₀ →* Multiplicative ℤ}
    {f G : C(N, Circle)} {v : (x : N) → TangentSpace (𝓡∂ 3) x}
    (hf : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℂ) ∞ fun y => (f y : ℂ))
    (hG : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℂ) ∞ fun y => (G y : ℂ))
    (hv : ContMDiff (𝓡∂ 3) (𝓡∂ 3).tangent ∞ (fun x => (⟨x, v x⟩ : TangentBundle (𝓡∂ 3) N)))
    (htan : ∀ x, (𝓡∂ 3).IsBoundaryPoint x → @id (EuclideanSpace ℝ (Fin 3)) (v x) 0 = 0)
    (hfpos : ∀ x, 0 < Circle.angularSpeed (𝓡∂ 3) f x (v x))
    (hGpos : ∀ x, 0 < Circle.angularSpeed (𝓡∂ 3) G x (v x))
    (hfw : ∀ γ, Circle.windingNumber (f x₀) (FundamentalGroup.map f x₀ γ) = α γ)
    (hGw : ∀ γ, Circle.windingNumber (G x₀) (FundamentalGroup.map G x₀ γ) = (α * β) γ)
    (hα : thurstonNormOfHom α ≠ 0)
    (hadd : thurstonNormOfHom (α * β) = thurstonNormOfHom α + thurstonNormOfHom β)
    {X : Type} [TopologicalSpace X] [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
    {π' : X → N} (hπ : IsCoveringMap π') (hπs : Surjective π') :
    ∃ (f' g : C(N, Circle)) (τ : C(X, ℝ × ℝ)),
      (∀ γ, Circle.windingNumber (f' x₀) (FundamentalGroup.map f' x₀ γ) = α γ) ∧
      (∀ γ, Circle.windingNumber (g x₀) (FundamentalGroup.map g x₀ γ) = β γ) ∧
      (∀ x, Circle.exp (2 * π * (τ x).1) = f' (π' x)) ∧
      (∀ x, Circle.exp (2 * π * (τ x).2) = g (π' x)) ∧
      TietzeExtension.{0} X ∧
      (∀ i, LocallyConnectedSpace (τ ⁻¹' Topology.Grid.square i)) ∧
      (∀ c, (Topology.Grid.staircase τ 1 1 c).IsRetractOf univ) ∧
      ∀ i x, τ x ∈ Topology.Grid.square i →
        (Topology.Grid.cell τ i x ∩ τ ⁻¹' Topology.Grid.upperSides i).IsRetractOf univ := by
  -- a minimal pair
  obtain ⟨b₀, g, hmin⟩ := exists_isMinimalPair (thurstonNormOfHom_ne_top_of_compact o β) hf
    fun x => ⟨v x, htan x, hfpos x⟩
  obtain ⟨hfg, hgw, -⟩ := hmin.1
  set f' := f * ContinuousMap.const N b₀⁻¹ with hf'
  have hpos' : ∀ x, 0 < Circle.angularSpeed (𝓡∂ 3) f' x (v x) := fun x => by
    show 0 < Circle.angularSpeed (𝓡∂ 3) (fun y => f y * b₀⁻¹) x (v x)
    refine lt_of_lt_of_eq (hfpos x) ?_
    exact ((Circle.angularSpeed_mul (x := x) (hf.of_le (by simp)) contMDiff_const
      (show EuclideanSpace ℝ (Fin 3) from v x)).trans
        (by rw [Circle.angularSpeed_const, add_zero])).symm
  have hhom : f'.Homotopic f := by
    obtain ⟨t, ht⟩ := Circle.exp_surjective b₀⁻¹
    exact ⟨{  toFun := fun q => f q.2 * Circle.exp ((1 - (q.1 : ℝ)) * t)
              continuous_toFun := by fun_prop
              map_zero_left := fun y => by simp [hf', ht]
              map_one_left := fun y => by simp }⟩
  have hfw' : ∀ γ, Circle.windingNumber (f' x₀) (FundamentalGroup.map f' x₀ γ) = α γ := fun γ =>
    (Circle.windingNumber_eq_of_homotopic_maps hhom γ).trans (hfw γ)
  -- the lifted pair
  have : SecondCountableTopology (EuclideanHalfSpace 3) :=
    (𝓡∂ 3).isClosedEmbedding.isEmbedding.secondCountableTopology
  have : SecondCountableTopology N :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) N
  have : LocallyCompactSpace N := inferInstance
  have : T2Space X := Covering.t2Space hπ
  have : SecondCountableTopology X := Covering.secondCountableTopology hπ
  have : LocallyCompactSpace X := Covering.locallyCompactSpace hπ
  have : TopologicalSpace.MetrizableSpace X :=
    TopologicalSpace.metrizableSpace_of_t3_secondCountable X
  obtain ⟨Lf, hLf⟩ := Circle.exists_lift_of_simplyConnected (f'.comp ⟨π', hπ.continuous⟩)
  obtain ⟨Lg, hLg⟩ := Circle.exists_lift_of_simplyConnected (g.comp ⟨π', hπ.continuous⟩)
  let τ : C(X, ℝ × ℝ) := Lf.prodMk Lg
  have hτf : ∀ x, Circle.exp (2 * π * (τ x).1) = f' (π' x) := hLf
  have hτg : ∀ x, Circle.exp (2 * π * (τ x).2) = g (π' x) := hLg
  have hnc : ∀ k : ℤ, ¬ IsCompact {y | (τ y).1 = k} :=
    not_isCompact_liftedLevel o hfg.contMDiff_left hv htan hpos' hfw' hα hπ Lf hLf
  -- neither sheet has a piece of positive weight
  have hr : IsPieceReduced f' g := hmin.isPieceReduced o
  have hr' : IsPieceReduced g f' :=
    IsPieceReduced.symm_of_forward hv htan hpos' hπ τ hτf hτg o hr hfg hπs hnc
  have hcirc := fun (z : ℤ × ℤ) (x : X) (hx : τ x = Topology.Grid.corner z) =>
    IsPieceReduced.not_circle_line hv htan hpos' hπ τ hτf hτg hr hfg hnc hx
  -- the flow
  obtain ⟨u, hu, hutan, huf, hug⟩ := hfg.exists_field
  obtain ⟨Φ, δ, m, hδ, hm, hrise⟩ := Circle.exists_flow_isRising hfg.contMDiff_left
    hfg.contMDiff_right hu hutan huf hug hπ τ hτf hτg
  -- small windows
  obtain ⟨ε₁, hε₁, hdouble⟩ :=
    hmin.exists_forall_isRetractOf_doubleSum o hr hr' hG hv htan hpos' hGpos hfw' hGw hα hadd
  obtain ⟨w, hw, hwlt⟩ := exists_between
    (show (0 : ℝ) < min ε₁ (min δ (1 / 2)) by simp [hε₁, hδ])
  obtain ⟨hw₁, hwδ, hw'⟩ : w < ε₁ ∧ w < δ ∧ w < 1 / 2 := by simpa using hwlt
  have hstair : ∀ c : ℤ, (Topology.Grid.staircase τ 1 1 c).IsRetractOf univ := fun c =>
    (Topology.Grid.isRetractOf_level_iff_isRetractOf_staircase hm (fun x => (hrise x).1)
      (fun x => (hrise x).2) hw hw' hwδ one_pos one_pos
      (t := c + 1 / 2) (c := c) ⟨by push_cast; linarith, by push_cast; linarith⟩).1
        (hdouble w hw hw' hw₁ X π' hπ τ hτf hτg c).1
  have hreg := hfg.isRegular_lift hπ.isLocalHomeomorph τ hτf hτg
  refine ⟨f', g, τ, hfw', hgw, hτf, hτg, ?_, hreg.locallyConnectedSpace_square, hstair,
    fun i x hx => (Topology.Grid.isRetractOf_univ_of_isRetractOf_staircase hreg (fun z x hx =>
      hfg.tietzeExtension_line hπ.isLocalHomeomorph τ hτf hτg hx (hcirc z x hx)) hstair hx).2⟩
  -- the cover is the product of a level and the line
  obtain ⟨_, ⟨e⟩⟩ := Circle.exists_homeomorph_prod_liftedLevel hfg.contMDiff_left hv htan hpos'
    hπ Lf hLf (0 : ℤ)
  have : SimplyConnectedSpace ↥(Lf ⁻¹' {((0 : ℤ) : ℝ)}) :=
    (Circle.isSimplyConnected_liftedLevel hfg.contMDiff_left hv htan hpos' hπ Lf hLf
      ((0 : ℤ) : ℝ)).simplyConnectedSpace
  have : TietzeExtension.{0} ↥(Lf ⁻¹' {((0 : ℤ) : ℝ)}) :=
    (hfg.isManifold_liftedLevel hπ.isLocalHomeomorph hLf 0).1.tietzeExtension_of_simplyConnected
      (.inr fun h => hnc 0 (isCompact_iff_compactSpace.2 h))
  exact .of_homeo e

/-- **Push-up maps in the universal cover.**  Let `f` and `G` be forward along one field in the
classes `α` and `α β`, the norms of `α` and `β` adding up.  Then continuous maps `Y 0, Y 1, …` of
the universal cover carry it close to the levels `0, 1, …` of the class `α β`.  They move each point
by a bounded distance at a time, and the height of `β` decreases by a bounded amount only. -/
theorem exists_pushUp (o : Manifold.Orientation (𝓡∂ 3) N)
    {α β : FundamentalGroup N x₀ →* Multiplicative ℤ}
    {f G : C(N, Circle)} {v : (x : N) → TangentSpace (𝓡∂ 3) x}
    (hf : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℂ) ∞ fun y => (f y : ℂ))
    (hG : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℂ) ∞ fun y => (G y : ℂ))
    (hv : ContMDiff (𝓡∂ 3) (𝓡∂ 3).tangent ∞ (fun x => (⟨x, v x⟩ : TangentBundle (𝓡∂ 3) N)))
    (htan : ∀ x, (𝓡∂ 3).IsBoundaryPoint x → @id (EuclideanSpace ℝ (Fin 3)) (v x) 0 = 0)
    (hfpos : ∀ x, 0 < Circle.angularSpeed (𝓡∂ 3) f x (v x))
    (hGpos : ∀ x, 0 < Circle.angularSpeed (𝓡∂ 3) G x (v x))
    (hfw : ∀ γ, Circle.windingNumber (f x₀) (FundamentalGroup.map f x₀ γ) = α γ)
    (hGw : ∀ γ, Circle.windingNumber (G x₀) (FundamentalGroup.map G x₀ γ) = (α * β) γ)
    (hα : thurstonNormOfHom α ≠ 0)
    (hadd : thurstonNormOfHom (α * β) = thurstonNormOfHom α + thurstonNormOfHom β)
    {X : Type} [TopologicalSpace X] [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
    {p : C(X, N)} {Γ : Type*} [Group Γ] [MulAction Γ X] (hp : IsQuotientCoveringMap p Γ)
    {a b : X → ℝ} (ha : IsHeight p (realClass (α * β)) a) (hb : IsHeight p (realClass β) b) :
    TietzeExtension.{0} X ∧ ∃ (Y : ℕ → C(X, X)) (C : ℝ),
      (∀ D, AreClose Γ (fun x : {x // |a x| ≤ D} => x.1) fun x => Y 0 x.1) ∧
      (AreClose Γ (fun q : ℕ × X => Y q.1 q.2) fun q => Y (q.1 + 1) q.2) ∧
      (∀ n x, |a (Y n x) - n| ≤ C) ∧ ∀ n x, b (Y 0 x) - C ≤ b (Y n x) := by
  obtain ⟨f', g', τ, hf', hg', hτf, hτg, hX, hloc, hstair, hend⟩ := exists_lift_isRetractOf o hf hG
    hv htan hfpos hGpos hfw hGw hα hadd hp.isCoveringMap hp.surjective
  refine ⟨hX, ?_⟩
  have : PathConnectedSpace N := ChartedSpace.pathConnectedSpace_of_modelWithCorners (𝓡∂ 3) N
  have : SecondCountableTopology (EuclideanHalfSpace 3) :=
    (𝓡∂ 3).isClosedEmbedding.isEmbedding.secondCountableTopology
  have : SecondCountableTopology N :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) N
  have : T2Space X := Covering.t2Space hp.isCoveringMap
  have : SecondCountableTopology X := Covering.secondCountableTopology hp.isCoveringMap
  have : LocallyCompactSpace X := Covering.locallyCompactSpace hp.isCoveringMap
  have : TopologicalSpace.MetrizableSpace X :=
    TopologicalSpace.metrizableSpace_of_t3_secondCountable X
  have hτ₁ : IsHeight p (realClass α) fun x => (τ x).1 :=
    isHeight_of_exp_eq hf' (θ := ⟨fun x => (τ x).1, by fun_prop⟩) hτf
  have hτ₂ : IsHeight p (realClass β) fun x => (τ x).2 :=
    isHeight_of_exp_eq hg' (θ := ⟨fun x => (τ x).2, by fun_prop⟩) hτg
  have hτ : IsHeight p (realClass (α * β)) fun x => (τ x).1 + (τ x).2 := by
    rw [show realClass (α * β) = realClass α + realClass β from
      AddMonoidHom.ext fun γ => by simp [realClass]]
    exact hτ₁.add hτ₂
  -- the translations of the plane
  obtain ⟨x₁⟩ : Nonempty X := inferInstance
  obtain ⟨n₁, hn₁⟩ := exists_int_forall_smul hp (L := ⟨fun x => (τ x).1, by fun_prop⟩) hτf
  obtain ⟨n₂, hn₂⟩ := exists_int_forall_smul hp (L := ⟨fun x => (τ x).2, by fun_prop⟩) hτg
  have hν : ∀ (g : Γ) x, τ (g • x) = τ x + (((n₁ g, n₂ g).1 : ℝ), ((n₁ g, n₂ g).2 : ℝ)) :=
    fun g x => Prod.ext (hn₁ g x) (hn₂ g x)
  obtain ⟨Y, hYg, hYK, hsum, hmono⟩ := Topology.Grid.exists_pushUp hp hν hloc (hstair 0) hend
  obtain ⟨w₁, hw₁⟩ := ha.exists_sub_eq hp.toIsQuotientMap hτ
  obtain ⟨w₂, hw₂⟩ := hb.exists_sub_eq hp.toIsQuotientMap hτ₂
  obtain ⟨C₁, hC₁⟩ := isCompact_univ.exists_bound_of_continuousOn w₁.continuous.continuousOn
  obtain ⟨C₂, hC₂⟩ := isCompact_univ.exists_bound_of_continuousOn w₂.continuous.continuousOn
  replace hC₁ : ∀ x, |a x - ((τ x).1 + (τ x).2)| ≤ C₁ := fun x => hw₁ x ▸ hC₁ _ trivial
  replace hC₂ : ∀ x, |b x - (τ x).2| ≤ C₂ := fun x => hw₂ x ▸ hC₂ _ trivial
  have hC₁0 : 0 ≤ C₁ := (abs_nonneg _).trans (hC₁ x₁)
  have hC₂0 : 0 ≤ C₂ := (abs_nonneg _).trans (hC₂ x₁)
  refine ⟨Y, C₁ + 2 * C₂ + 2, fun D => ?_, hYK, fun n x => ?_, fun n x => ?_⟩
  · refine AreClose.of_abs_le (L := fun x => (τ x).1 + (τ x).2) (u := fun g => n₁ g + n₂ g)
      (D := D + C₁) hp (by fun_prop) (fun g x => ?_) (Y 0).continuous (hYg 0) fun x => abs_le.2 ?_
    · rw [hν, Prod.fst_add, Prod.snd_add]
      push_cast
      ring
    · have h1 := abs_le.1 (hC₁ x)
      have h3 := abs_le.1 x.2
      exact ⟨by linarith, by linarith⟩
  · have h1 := abs_le.1 (hC₁ (Y n x))
    exact abs_le.2 ⟨by linarith [(hsum n x).1], by linarith [(hsum n x).2]⟩
  · have h1 := abs_le.1 (hC₂ (Y n x))
    have h2 := abs_le.1 (hC₂ (Y 0 x))
    linarith [(hmono n x).2]

/-- **Push-up maps of the fibre.**  Let `k` be forward in the class `φ` along a field along which
`φ ^ m β⁻¹` is positive, the norms of this class and of `β` adding up.  Let `L` be a lift of `k` to
the universal cover, let `E` be the set of the points where `L` is an integer, and let `Y` be one
level in `E`, with the group `G` of the deck transformations that keep the levels.  Let `P` be an
equivariant map of `E` which a deck transformation `g` carries back to `Y` after `r` steps, giving a
map `Ψ` of `Y`.  Then continuous maps `Z 0, Z 1, …` of `Y` follow the orbits of `Ψ` up to a bounded
error in each step, and from a point to its image under `Z n` the height of `β` decreases by at most
`C - n β(g)`. -/
theorem exists_pushUp_fibre (o : Manifold.Orientation (𝓡∂ 3) N)
    {φ β : FundamentalGroup N x₀ →* Multiplicative ℤ} {m : ℕ} (hm : 0 < m)
    {k : C(N, Circle)} {v : (x : N) → TangentSpace (𝓡∂ 3) x}
    (hk : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℂ) ∞ fun y => (k y : ℂ))
    (hv : ContMDiff (𝓡∂ 3) (𝓡∂ 3).tangent ∞ (fun x => (⟨x, v x⟩ : TangentBundle (𝓡∂ 3) N)))
    (htan : ∀ x, (𝓡∂ 3).IsBoundaryPoint x → @id (EuclideanSpace ℝ (Fin 3)) (v x) 0 = 0)
    (hkpos : ∀ x, 0 < Circle.angularSpeed (𝓡∂ 3) k x (v x))
    (hkφ : ∀ γ, Circle.windingNumber (k x₀) (FundamentalGroup.map k x₀ γ) = φ γ)
    (hφβ : IsPositiveAlong v (realClass (φ ^ m * β⁻¹)))
    (hne : thurstonNormOfHom (φ ^ m * β⁻¹) ≠ 0)
    (hadd : thurstonNormOfHom (φ ^ m) = thurstonNormOfHom (φ ^ m * β⁻¹) + thurstonNormOfHom β)
    {X : Type} [TopologicalSpace X] [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
    {p : C(X, N)} {Γ : Type*} [Group Γ] [MulAction Γ X] (hp : IsQuotientCoveringMap p Γ)
    {L : C(X, ℝ)} (hL : ∀ x, Circle.exp (2 * π * L x) = k (p x))
    {b : X → ℝ} (hb : IsHeight p (realClass β) b)
    {E : Type*} [TopologicalSpace E] [MulAction Γ E] {i : E → X} (hi : IsClosedEmbedding i)
    (hiL : range i = L ⁻¹' range ((↑) : ℤ → ℝ)) (hiΓ : ∀ (γ : Γ) e, i (γ • e) = γ • i e)
    {P : E → E} (hP : Continuous P) (hPΓ : ∀ (γ : Γ) e, P (γ • e) = γ • P e)
    {Y G : Type*} [TopologicalSpace Y] [Group G] [MulAction G Y] {κ : Y → E}
    (hκ : IsClosedEmbedding κ) {z : ℤ} (hκL : range κ = {e | L (i e) = z}) {j : G → Γ}
    (hκj : ∀ g y, κ (g • y) = j g • κ y) (hj : ∀ γ : Γ, (∀ x, L (γ • x) = L x) → γ ∈ range j)
    {g : Γ} {r : ℕ} (hg : ∀ x, L (g • x) = L x - r) {Ψ : Y → Y}
    (hΨ : ∀ y, κ (Ψ y) = g • P^[r] (κ y)) :
    ∃ (Z : ℕ → C(Y, Y)) (K : Set Y) (C : ℝ), IsCompact K ∧
      (∀ y, ∃ γ : G, γ • y ∈ K ∧ γ • Z 0 y ∈ K) ∧
      (∀ n y, ∃ γ : G, γ • Ψ (Z n y) ∈ K ∧ γ • Z (n + 1) y ∈ K) ∧
      ∀ n y x, b (i (κ y)) ≤ b (i (κ (Z n y))) + (C - n * (b (g • x) - b x)) := by
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.2 hm
  -- the lift that vanishes on `Y`
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : C(X, ℝ), ∀ x, ℓ x = L x - z := ⟨L - .const X (z : ℝ), fun _ => rfl⟩
  replace hL : ∀ x, Circle.exp (2 * π * ℓ x) = k (p x) := fun x => by
    rw [← hL, Circle.exp_eq_exp]
    exact ⟨-z, by rw [hℓ]; push_cast; ring⟩
  replace hj : ∀ γ : Γ, (∀ x, ℓ (γ • x) = ℓ x) → γ ∈ range j := fun γ hγ =>
    hj γ fun x => by simpa [hℓ] using hγ x
  replace hg : ∀ x, ℓ (g • x) = ℓ x - r := fun x => by rw [hℓ, hg, hℓ, sub_right_comm]
  obtain ⟨w, hw⟩ : ∃ w : Y → X, ∀ y, w y = i (κ y) := ⟨_, fun _ => rfl⟩
  have hwc : IsClosedEmbedding w := funext hw ▸ hi.comp hκ
  have hwL : range w = ℓ ⁻¹' {0} := by
    ext x
    rw [funext hw, ← Function.comp_def, range_comp, hκL, mem_preimage, mem_singleton_iff, hℓ,
      sub_eq_zero]
    refine ⟨fun ⟨e, he, hx⟩ => hx ▸ he, fun hx => ?_⟩
    obtain ⟨e, rfl⟩ : x ∈ range i := hiL ▸ ⟨z, hx.symm⟩
    exact ⟨e, hx, rfl⟩
  have hwj : ∀ g y, w (g • y) = j g • w y := fun g y => by rw [hw, hκj, hiΓ, hw]
  -- the forward maps
  have hpow : realClass (φ ^ m) = (m : ℝ) • realClass φ :=
    AddMonoidHom.ext fun γ => by simp [realClass]
  have hmul : φ ^ m * β⁻¹ * β = φ ^ m := inv_mul_cancel_right _ _
  obtain ⟨f, hf, hfpos, hfw⟩ := hφβ.exists_forward
  obtain ⟨G', hG', hGpos, hGw⟩ : ∃ G' : C(N, Circle),
      ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℂ) ∞ (fun y => (G' y : ℂ)) ∧
      (∀ x, 0 < Circle.angularSpeed (𝓡∂ 3) G' x (v x)) ∧
      ∀ γ, Circle.windingNumber (G' x₀) (FundamentalGroup.map G' x₀ γ) = (φ ^ m) γ := by
    exact IsPositiveAlong.exists_forward
      (hpow ▸ (isPositiveAlong_of_forward hk hkpos hkφ).smul hm0)
  have hLφ := isHeight_of_exp_eq hkφ hL
  obtain ⟨hX, Y', C, hslab, hstep, hlev, hbY⟩ := exists_pushUp o (α := φ ^ m * β⁻¹) hf hG' hv htan
    hfpos hGpos hfw (by rwa [hmul]) hne (by rwa [hmul]) hp (a := fun x => m * ℓ x)
    (by rw [hmul, hpow]; exact hLφ.smul m) hb
  have : PathConnectedSpace N := ChartedSpace.pathConnectedSpace_of_modelWithCorners (𝓡∂ 3) N
  have : SecondCountableTopology (EuclideanHalfSpace 3) :=
    (𝓡∂ 3).isClosedEmbedding.isEmbedding.secondCountableTopology
  have : SecondCountableTopology N :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) N
  have : T2Space X := Covering.t2Space hp.isCoveringMap
  have : SecondCountableTopology X := Covering.secondCountableTopology hp.isCoveringMap
  have : LocallyCompactSpace X := Covering.locallyCompactSpace hp.isCoveringMap
  have : TopologicalSpace.MetrizableSpace X :=
    TopologicalSpace.metrizableSpace_of_t3_secondCountable X
  have := hp.toContinuousConstSMul
  -- the map of the cover
  obtain ⟨Q, hQΓ, hQ⟩ := hp.exists_extension_of_isClosedEmbedding hi hiΓ (hi.continuous.comp hP)
    fun γ e => by rw [Function.comp_apply, hPΓ, hiΓ, Function.comp_apply]
  have hΨQ : ∀ y, w (Ψ y) = g • Q^[r] (w y) := fun y => by
    rw [hw, hΨ, hiΓ, hw, (show Function.Semiconj i P Q from fun e => (hQ e).symm).iterate_right r]
  -- a retraction onto the level
  obtain ⟨n, hn⟩ := exists_int_forall_smul hp hL
  obtain ⟨-, ⟨e⟩⟩ :=
    Circle.exists_homeomorph_prod_liftedLevel hk hv htan hkpos hp.isCoveringMap ℓ hL 0
  have : TietzeExtension.{0} ↥(ℓ ⁻¹' {0}) := .of_retract
    ⟨fun y => e.symm (y, 0), by fun_prop⟩ ⟨fun x => (e x).1, by fun_prop⟩
    (ContinuousMap.ext fun y => by simp)
  let H : Subgroup Γ :=
    { carrier := {γ | ∀ x, ℓ (γ • x) = ℓ x}
      mul_mem' := fun {g h} hg hh x => by rw [mul_smul, hg, hh]
      one_mem' := fun x => by rw [one_smul]
      inv_mem' := fun {g} hg x => by rw [← hg (g⁻¹ • x), smul_inv_smul] }
  have hHL : ∀ h ∈ H, ∀ x ∈ ℓ ⁻¹' {0}, h • x ∈ ℓ ⁻¹' {0} := fun h hh x hx => (hh x).trans hx
  obtain ⟨ρ, hρL, hρH, hρ⟩ := hp.exists_equivariant_extension H (isClosed_singleton.preimage
    ℓ.continuous) hHL hHL continuousOn_id (mapsTo_id _) fun _ _ _ _ => rfl
  have hnH : ∀ γ, n γ = 0 → γ ∈ H := fun γ hγ x => by rw [hn, hγ, Int.cast_zero, add_zero]
  have hC : 0 ≤ C := by
    obtain ⟨x⟩ : Nonempty X := inferInstance
    exact (abs_nonneg _).trans (hlev 0 x)
  obtain ⟨u, hu⟩ := exists_forall_isHeight_smul hp (realClass β)
  replace hu := hu b hb
  have hiter : ∀ (s : ℕ) (γ : Γ) x, Q^[s] (γ • x) = γ • Q^[s] x := fun s γ x => by
    induction s with
    | zero => rfl
    | succ s ih => rw [Function.iterate_succ_apply', ih, hQΓ, Function.iterate_succ_apply']
  -- the maps near the level
  let A : ℕ × Y → X := fun q => g ^ q.1 • Y' (m * r * q.1) (w q.2)
  have hgn : ∀ (s : ℕ) x, ℓ (g ^ s • x) = ℓ x - s * r := fun s x => by
    induction s with
    | zero => simp
    | succ s ih => rw [pow_succ', mul_smul, hg, ih]; push_cast; ring
  have hA : ∀ q, |ℓ (A q)| ≤ C / m := fun q => by
    have h1 : ℓ (A q) * m = m * ℓ (Y' (m * r * q.1) (w q.2)) - (m * r * q.1 : ℕ) := by
      simp only [A, hgn]
      push_cast
      ring
    rw [le_div_iff₀ hm0, ← abs_of_pos hm0, ← abs_mul, h1]
    exact hlev _ _
  let ψ := hwc.isEmbedding.toHomeomorph
  have hψ : ∀ x, w (ψ.symm x) = x := fun x => congrArg Subtype.val (ψ.apply_symm_apply x)
  have hZc : ∀ s, Continuous fun y => g ^ s • Y' (m * r * s) (w y) := fun s => by
    have := hwc.continuous
    fun_prop
  let Z : ℕ → C(Y, Y) := fun s => ⟨fun y => ψ.symm ⟨ρ (A (s, y)), hwL ▸ hρL _⟩,
    ψ.symm.continuous.comp ((ρ.continuous.comp (hZc s)).subtype_mk _)⟩
  have hZ : ∀ q : ℕ × Y, w (Z q.1 q.2) = ρ (A q) := fun q => hψ _
  have hAZ : AreClose Γ A fun q => w (Z q.1 q.2) := by
    rw [show (fun q : ℕ × Y => w (Z q.1 q.2)) = ρ ∘ A from funext hZ]
    exact .of_abs_le hp ℓ.continuous hn ρ.continuous (fun γ hγ => hρH γ (hnH γ hγ)) hA
  -- several steps at once
  have hsteps : ∀ s, AreClose Γ (fun q : ℕ × X => Y' q.1 q.2) fun q => Y' (q.1 + s) q.2 := by
    intro s
    induction s with
    | zero => exact .of_map_smul hp continuous_id (fun _ _ => rfl) _
    | succ s ih => exact ih.trans hp (hstep.comp fun q : ℕ × X => (q.1 + s, q.2))
  have hstepA : AreClose Γ (fun q => g • A q) fun q : ℕ × Y => A (q.1 + 1, q.2) := by
    have h1 := ((hsteps (m * r)).comp fun q : ℕ × Y => (m * r * q.1, w q.2)).smul
      fun q => g ^ (q.1 + 1)
    have h2 : (fun q => g • A q) = fun q : ℕ × Y => g ^ (q.1 + 1) • Y' (m * r * q.1) (w q.2) :=
      funext fun q => by simp only [A, smul_smul, pow_succ']
    rw [h2]
    exact h1
  have hΨZ : AreClose Γ (fun q : ℕ × Y => w (Ψ (Z q.1 q.2))) fun q => w (Z (q.1 + 1) q.2) := by
    have h1 : AreClose Γ (fun q : ℕ × Y => w (Ψ (Z q.1 q.2))) fun q => g • Q^[r] (A q) := by
      simp only [hΨQ]
      exact (hAZ.symm.map (Q.continuous.iterate r) (hiter r)).smul fun _ => g
    have h2 : AreClose Γ (fun q => g • Q^[r] (A q)) fun q => g • A q :=
      (AreClose.of_map_smul hp (Q.continuous.iterate r) (hiter r) A).symm.smul fun _ => g
    exact ((h1.trans hp h2).trans hp hstepA).trans hp (hAZ.comp fun q : ℕ × Y => (q.1 + 1, q.2))
  have hw0 : ∀ y, ℓ (w y) = 0 := fun y => hwL.subset (mem_range_self y)
  have hstart : AreClose Γ w fun y => w (Z 0 y) := by
    have h1 := (hslab 0).comp fun y : Y => ⟨w y, by rw [hw0, mul_zero, abs_zero]⟩
    refine h1.trans hp ?_
    have h2 := hAZ.comp fun y : Y => (0, y)
    have h3 : A ∘ (fun y : Y => (0, y)) = fun y => Y' 0 (w y) := funext fun y => by simp [A]
    rw [h3] at h2
    exact h2
  -- translates by the group of the fibre
  have hlevel : ∀ {ι : Type _} {f₁ f₂ : ι → Y}, AreClose Γ (w ∘ f₁) (w ∘ f₂) →
      ∃ K : Set Y, IsCompact K ∧ ∀ q, ∃ γ : G, γ • f₁ q ∈ K ∧ γ • f₂ q ∈ K := fun h => by
    obtain ⟨K, hK, h⟩ := h.exists_forall_level ℓ.continuous hn fun q => hw0 _
    refine ⟨w ⁻¹' K, hwc.isCompact_preimage hK, fun q => ?_⟩
    obtain ⟨γ, hγ, h₁, h₂⟩ := h q
    obtain ⟨δ, hδ⟩ := hj γ⁻¹ (inv_mem (hnH γ hγ))
    refine ⟨δ, ?_, ?_⟩
    · rw [mem_preimage, hwj, hδ]
      exact mem_smul_set_iff_inv_smul_mem.1 h₁
    · rw [mem_preimage, hwj, hδ]
      exact mem_smul_set_iff_inv_smul_mem.1 h₂
  obtain ⟨K₁, hK₁, h₁⟩ := hlevel (f₁ := id) (f₂ := Z 0) hstart
  obtain ⟨K₂, hK₂, h₂⟩ := hlevel (f₁ := fun q : ℕ × Y => Ψ (Z q.1 q.2))
    (f₂ := fun q => Z (q.1 + 1) q.2) hΨZ
  -- the heights
  obtain ⟨C₁, hC₁⟩ := hAZ.exists_abs_sub_le hb.continuous hu
  obtain ⟨C₂, hC₂⟩ := hstart.exists_abs_sub_le hb.continuous hu
  have hpowb : ∀ (s : ℕ) x, b (g ^ s • x) = b x + s * u g := fun s x => by
    induction s with
    | zero => simp
    | succ s ih => rw [pow_succ', mul_smul, hu, ih]; push_cast; ring
  refine ⟨Z, K₁ ∪ K₂, 2 * C₁ + C₂ + C, hK₁.union hK₂,
    fun y => (h₁ y).imp fun _ h => ⟨.inl h.1, .inl h.2⟩,
    fun s y => (h₂ (s, y)).imp fun _ h => ⟨.inr h.1, .inr h.2⟩, fun s y x => ?_⟩
  have e1 := abs_le.1 (hC₁ (s, y))
  have e2 := abs_le.1 (hC₁ (0, y))
  have e3 := abs_le.1 (hC₂ y)
  have e4 := hbY (m * r * s) (w y)
  simp only [A, hpowb, Nat.cast_zero, zero_mul, add_zero, mul_zero] at e1 e2
  rw [hu, ← hw, ← hw]
  linarith

end FurtherTheorems.FibredClass
