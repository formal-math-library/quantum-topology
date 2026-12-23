/-
Flat connections with prescribed transport near a given one.
-/
import Canon.Lemmas.Covering.SimplyConnectedSubset
import Canon.Lemmas.Gauge.FlatDeformation.Connection
import Canon.Lemmas.Gauge.FlatHolonomy.Transport

/-!
# Deformations of a flat connection with prescribed transport

Let `Θ₀` be a flat connection over a compact manifold, perhaps with boundary, and `τ` a smooth
family of path transports through that of `Θ₀`.  Near `v₀` they are, up to gauge functions, the
transports of a smooth family of flat connections through `Θ₀`.  These are constant where the
transports are, and the gauge functions are trivial at finitely many given points.  The family is
the deformation of `PrincipalBundle.exists_flatConnections_family` for a cover by simply connected
sets, each of the given points lying in one of them only, and the cocycle of the potentials of the
prescribed transports.

## Main results

* `PrincipalBundle.exists_flatConnections_of_transport`: the family of flat connections.
-/

open Bundle MulOpposite Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

universe u

namespace PrincipalBundle

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G]
  {EQ : Type*} [NormedAddCommGroup EQ] [NormedSpace ℝ EQ] {HQ : Type*} [TopologicalSpace HQ]
  {IQ : ModelWithCorners ℝ EQ HQ}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B] [CompactSpace B]
  [T2Space B] {Q : PrincipalBundle.{u} G B} [ChartedSpace HQ Q.E] [IsManifold IQ ∞ Q.E]
  {hQ : Q.IsSmooth IB I IQ}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- **Deformation of a flat connection.**  A smooth family of path transports through that of `Θ₀`
is near `v₀`, up to gauge functions equal to `1` on the finite set `X`, given by a smooth family of
flat connections through `Θ₀`, constant on the interior of a closed set `K` near which the
transports are. -/
theorem exists_flatConnections_of_transport
    {Θ₀ : ∀ p : Q.E, TangentSpace IQ p →L[ℝ] GroupLieAlgebra I G}
    (hΘ₀ : Θ₀ ∈ Q.flatConnections I IQ hQ) {q : B → Q.E} (hq : ∀ y, Q.proj (q y) = y)
    (hloc : ∀ y, ∃ U s, y ∈ U ∧ IsHorizontalSection IB IQ Θ₀ U s) {v₀ : V}
    {τ : V → PathTransport B G} (hτ₀ : IsFlatTransport IB IQ Θ₀ q (τ v₀))
    (hτ : ∀ a b (p : Path a b), ContMDiff 𝓘(ℝ, V) I ∞ fun v => (τ v).toFun p)
    {X : Set B} (hX : X.Finite) {K N : Set B} (hK : IsClosed K) (hN : IsOpen N) (hKN : K ⊆ N)
    (hτN : ∀ v a b (p : Path a b), (∀ t, p t ∈ N) → (τ v).toFun p = (τ v₀).toFun p) :
    ∃ γ : V → ∀ p : Q.E, TangentSpace IQ p →L[ℝ] GroupLieAlgebra I G,
      (∀ v, γ v ∈ Q.flatConnections I IQ hQ) ∧
      ContMDiff (𝓘(ℝ, V).prod IQ.tangent) 𝓘(ℝ, E) ∞
        (fun z : V × TangentBundle IQ Q.E => @id E (γ z.1 z.2.1 z.2.2)) ∧ γ v₀ = Θ₀ ∧
      (∀ v p, Q.proj p ∈ interior K → γ v p = Θ₀ p) ∧
      (∀ v y, ∃ U s, y ∈ U ∧ IsHorizontalSection IB IQ (γ v) U s) ∧
      ∀ᶠ v in 𝓝 v₀, ∀ σ, IsFlatTransport IB IQ (γ v) q σ →
        ∃ h : B → G, (∀ x ∈ X, h x = 1) ∧ σ = (τ v).gauge h := by
  classical
  choose Uh ss hmem hss using hloc
  choose k hk using fun b => exists_coord hq (hss b).2.2.1
  -- small members, near `K` or off it
  have hO : ∀ b, ∃ O, IsOpen O ∧ b ∈ O ∧ O ⊆ Uh b ∧ (O ⊆ N ∨ Disjoint O K) := fun b => by
    by_cases hb : b ∈ K
    · exact ⟨Uh b ∩ N, (hss b).1.inter hN, ⟨hmem b, hKN hb⟩, inter_subset_left,
        .inl inter_subset_right⟩
    · exact ⟨Uh b ∩ Kᶜ, (hss b).1.inter hK.isOpen_compl, ⟨hmem b, hb⟩, inter_subset_left,
        .inr (disjoint_compl_left.mono_left inter_subset_right)⟩
  choose O hOo hbO hOU hOK using hO
  choose D hDo hbD hDO hDsc using fun b => IB.exists_simplyConnectedSpace_subset (hOo b) (hbO b)
  have hDU : ∀ b, D b ⊆ Uh b := fun b => (hDO b).trans (hOU b)
  -- potentials of the prescribed transports on the members
  choose u' hu' using fun v b => have := hDsc b; (τ v).exists_isPotentialOn (D b)
  let u : B → V → B → G := fun b v y => (k b b)⁻¹ * ((u' v b b)⁻¹ * u' v b y)
  have hu : ∀ b v, (τ v).IsPotentialOn (D b) (u b v) := fun b v =>
    ((hu' v b).const_mul _).const_mul _
  have hpath : ∀ b, ∀ y ∈ D b, ∃ p : Path b y, (∀ t, p t ∈ D b) ∧
      ∀ v, u b v y = (k b b)⁻¹ * (τ v).toFun p := fun b y hy => by
    have := hDsc b
    have hj := (isPathConnected_iff_pathConnectedSpace.2 inferInstance).joinedIn b (hbD b) y hy
    exact ⟨hj.somePath, hj.somePath_mem, fun v => by rw [hu' v b _ hj.somePath_mem]⟩
  have hu₀ : ∀ b, ∀ y ∈ D b, u b v₀ y = (k b y)⁻¹ := fun b y hy => by
    obtain ⟨p, hp, hpv⟩ := hpath b y hy
    rw [hpv, hτ₀ (hss b) (k b) (hk b) p fun t => hDU b (hp t)]
    group
  have hus : ∀ b, ∀ y ∈ D b, ContMDiff 𝓘(ℝ, V) I ∞ fun v => u b v y := fun b y hy => by
    obtain ⟨p, -, hpv⟩ := hpath b y hy
    simp only [hpv]
    exact (contMDiff_const (c := (k b b)⁻¹)).mul (hτ _ _ p)
  have huK : ∀ b, ∀ y ∈ D b, y ∈ K → ∀ v, u b v y = u b v₀ y := fun b y hy hyK v => by
    obtain ⟨p, hp, hpv⟩ := hpath b y hy
    have hbN : O b ⊆ N := (hOK b).resolve_right (not_disjoint_iff.2 ⟨y, hDO b hy, hyK⟩)
    rw [hpv, hpv, hτN v _ _ p fun t => hbN (hDO b (hp t))]
  -- the finite cover
  obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover D hDo fun y _ => mem_iUnion.2 ⟨y, hbD y⟩
  let S : Set B := ↑F ∪ X
  have : Finite S := ((F.finite_toSet).union hX).to_subtype
  let U : S → Set B := fun i => D i \ (X \ {i.1})
  have hU : ∀ i, IsOpen (U i) := fun i => (hDo i).sdiff hX.sdiff.isClosed
  have hUD : ∀ i, U i ⊆ D i := fun i => sdiff_subset
  have hcov : ∀ y, ∃ i, y ∈ U i := fun y => by
    by_cases hy : y ∈ X
    · exact ⟨⟨y, .inr hy⟩, hbD y, fun h => h.2 rfl⟩
    · obtain ⟨b, hb, hyb⟩ := mem_iUnion₂.1 (hF (mem_univ y))
      exact ⟨⟨b, .inl hb⟩, hyb, fun h => hy h.1⟩
  have hone : ∀ x ∈ X, ∀ i : S, x ∈ U i → i.1 = x := fun x hx i h => by
    by_contra hne
    exact h.2 ⟨hx, fun e => hne e.symm⟩
  let g : S → S → V × B → G := fun i j z => u i z.1 z.2 * (u j z.1 z.2)⁻¹
  have hconst : ∀ i j : S, ∀ y ∈ U i ∩ U j, ∃ N, IsOpen N ∧ y ∈ N ∧
      ∀ v, ∀ z ∈ N, g i j (v, z) = g i j (v, y) := fun i j y hy => by
    obtain ⟨N, hNo, hyN, hNU, hN⟩ :=
      IB.exists_simplyConnectedSpace_subset ((hU i).inter (hU j)) hy
    refine ⟨N, hNo, hyN, fun v z hz => ?_⟩
    have hj := (isPathConnected_iff_pathConnectedSpace.2 inferInstance).joinedIn y hyN z hz
    have e := (hu i v hj.somePath fun t => hUD i (hNU (hj.somePath_mem t)).1).symm.trans
      (hu j v hj.somePath fun t => hUD j (hNU (hj.somePath_mem t)).2)
    show u i v z * (u j v z)⁻¹ = u i v y * (u j v y)⁻¹
    rw [inv_mul_eq_iff_eq_mul] at e
    rw [e]
    group
  have hg : ∀ i j, ContMDiffOn (𝓘(ℝ, V).prod IB) I ∞ (g i j) (univ ×ˢ (U i ∩ U j)) := by
    intro i j z hz
    obtain ⟨N, hNo, hyN, hN⟩ := hconst i j z.2 hz.2
    have hs : ContMDiff (𝓘(ℝ, V).prod IB) I ∞ fun w : V × B => g i j (w.1, z.2) :=
      ((hus i z.2 (hUD i hz.2.1)).comp contMDiff_fst).mul
        ((hus j z.2 (hUD j hz.2.2)).comp contMDiff_fst).inv
    refine (hs.contMDiffAt.congr_of_eventuallyEq ?_).contMDiffWithinAt
    filter_upwards [(hNo.preimage continuous_snd).mem_nhds hyN] with w hw
    exact hN w.1 w.2 hw
  have hgl : ∀ i j v, ∀ y ∈ U i ∩ U j, ∀ᶠ z in 𝓝 y, g i j (v, z) = g i j (v, y) :=
    fun i j v y hy => by
      obtain ⟨N, hNo, hyN, hN⟩ := hconst i j y hy
      exact eventually_of_mem (hNo.mem_nhds hyN) (hN v)
  have hgc : ∀ i j l, ∀ y ∈ U i ∩ U j ∩ U l, ∀ v,
      g i j (v, y) * g j l (v, y) = g i l (v, y) := fun i j l y _ v => by
    show u i v y * (u j v y)⁻¹ * (u j v y * (u l v y)⁻¹) = u i v y * (u l v y)⁻¹
    group
  have hgs : ∀ i j, ∀ y ∈ U i ∩ U j, ss j.1 y = op (g i j (v₀, y)) • ss i.1 y := fun i j y hy => by
    show ss j.1 y = op (u i v₀ y * (u j v₀ y)⁻¹) • ss i.1 y
    rw [hu₀ i y (hUD i hy.1), hu₀ j y (hUD j hy.2), ← hk i y (hDU i (hUD i hy.1)), smul_smul,
      ← op_mul, inv_inv, mul_inv_cancel_left, hk j y (hDU j (hUD j hy.2))]
  obtain ⟨W, t, γ, hW, hWcov, hflat, hγ₀, hγK, hγs, ht, hfix, hev⟩ :=
    exists_flatConnections_family (hQ := hQ) hΘ₀ hU hcov
      (s := fun i : S => ss i.1) (fun i => (hss i).2.1.mono ((hUD i).trans (hDU i)))
      (fun i y hy => (hss i).2.2.1 y (hDU i (hUD i hy)))
      (fun i y hy => (hss i).2.2.2 y (hDU i (hUD i hy))) hg hgl hgc hgs
  have hts : ∀ v i, IsHorizontalSection IB IQ (γ v) (W i) fun y => t i (v, y) := fun v i =>
    ⟨(hW i).1, (ht i).1.comp (contMDiff_const.prodMk contMDiff_id).contMDiffOn
      fun y hy => ⟨mem_univ _, hy⟩, fun y hy => (((ht i).2 y hy).2 v).1,
      fun y hy => (((ht i).2 y hy).2 v).2⟩
  refine ⟨γ, hflat, hγs, hγ₀, fun v p hp => hγK p ?_ v,
    fun v y => (hWcov y).elim fun i hi => ⟨W i, _, hi, hts v i⟩, ?_⟩
  · filter_upwards [isOpen_interior.mem_nhds hp] with x hx v i j hij
    show u i v x * (u j v x)⁻¹ = u i v₀ x * (u j v₀ x)⁻¹
    rw [huK i x (hUD i hij.1) (interior_subset hx) v, huK j x (hUD j hij.2) (interior_subset hx) v]
  filter_upwards [hev] with v hv σ hσ
  choose k' hk' using fun i => exists_coord hq (hts v i).2.2.1
  choose idx hidx using hWcov
  -- the gauge function from the prescribed transport to that of the connection
  let h : B → G := fun y => k' (idx y) y * u (idx y) v y
  have hh : ∀ i, ∀ y ∈ W i, h y = k' i y * u i v y := by
    intro i y hy
    set j := idx y
    have e : k' j y = k' i y * g i j (v, y) := by
      refine Q.smul_left_injective (q y) ?_
      show op (k' j y) • q y = op (k' i y * g i j (v, y)) • q y
      rw [op_mul, mul_smul, hk' j y (hidx y), hk' i y hy]
      exact hv i j y ⟨hy, hidx y⟩
    show k' j y * u j v y = _
    rw [e]
    show k' i y * (u i v y * (u j v y)⁻¹) * u j v y = _
    group
  refine ⟨fun y => (h y)⁻¹, fun x hx => inv_eq_one.2 ?_,
    PathTransport.eq_of_forall_isPotentialOn (fun i => (hW i).1) (fun y => ⟨idx y, hidx y⟩)
      (u := fun i y => (k' i y)⁻¹) (fun i => hσ (hts v i) (k' i) (hk' i)) fun i a b δ hδ => ?_⟩
  · -- only one member contains `x`
    have hi := hidx x
    set i := idx x
    have hxi : x ∈ U i := (hW i).2 hi
    have hix := hone x hx i hxi
    have e : k' i x = k i.1 x := by
      refine Q.smul_left_injective (q x) ?_
      show op (k' i x) • q x = op (k i.1 x) • q x
      rw [hk' i _ hi, hk i.1 _ (hDU i (hUD i hxi)), hfix i x hi (fun v j l hjl => ?_) v]
      obtain rfl : j = l := Subtype.ext ((hone x hx j hjl.1).trans (hone x hx l hjl.2).symm)
      show u j v x * (u j v x)⁻¹ = u j v₀ x * (u j v₀ x)⁻¹
      rw [mul_inv_cancel, mul_inv_cancel]
    have e' : u i v x = (k i.1 x)⁻¹ := by
      rw [← hix]
      show (k i.1 i.1)⁻¹ * ((u' v i.1 i.1)⁻¹ * u' v i.1 i.1) = _
      rw [inv_mul_cancel, mul_one]
    rw [hh i _ hi, e, e', mul_inv_cancel]
  · have ha : a ∈ W i := by simpa using hδ 0
    have hb : b ∈ W i := by simpa using hδ 1
    rw [PathTransport.gauge_toFun, hu i v δ fun s => hUD i ((hW i).2 (hδ s)), hh i a ha, hh i b hb]
    group

end PrincipalBundle
