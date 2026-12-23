/-
Rigidity of complete hyperbolic structures of finite volume.
-/
import Canon.Lemmas.Hyperbolic.GeometricNearness.Isometry
import Canon.Lemmas.Hyperbolic.Rigidity.FiniteVolume.ModelRigidity
import Canon.Lemmas.Hyperbolic.Rigidity.LiftEquivariance
import Canon.Lemmas.Hyperbolic.Rigidity.TopologicalRigidity
import Canon.Lemmas.Hyperbolic.Rigidity.Structure.DeckGroup
import Canon.Lemmas.Hyperbolic.Rigidity.Structure.DevelopingCovering

/-!
# Rigidity of complete hyperbolic structures of finite volume

An isomorphism of the fundamental groups of two connected hyperbolic manifolds of dimension at
least three, complete of finite volume, is realised by a map that preserves the path distance,
and two such maps that induce, each at base points of its own, the homomorphisms that a third map
induces are equal.

* `Hyperbolic.ManifoldStructure.exists_pathEDist_map_isRealizedBy`: existence.
* `Hyperbolic.ManifoldStructure.eq_of_isRealizedBy_common`: uniqueness.
* `Hyperbolic.ManifoldStructure.exists_mulEquiv_isRealizedBy`: a homeomorphism realises an
  isomorphism of fundamental groups.
-/

open Set Metric Topology
open scoped ENNReal ContinuousMap

noncomputable section

namespace Hyperbolic.ManifoldStructure

open HyperboloidCoord.KillingHopf (deckGroup)

variable {n : ℕ} {M N : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [TopologicalSpace N] [T2Space N] [SecondCountableTopology N]
  {p : HalfSpaceModel n → M} {q : HalfSpaceModel n → N}

/-- A homeomorphism that an isometry of hyperbolic space lifts preserves the path distance. -/
theorem pathEDist_map_of_lift (hp : IsIsometricCovering (d := n + 1) p)
    (hq : IsIsometricCovering (d := n + 1) q) (Φ : HalfSpaceModel n ≃ᵢ HalfSpaceModel n)
    {f : M ≃ₜ N} (hf : ∀ z, f (p z) = q (Φ z)) (x y : M) :
    (ofCovering hq).pathEDist (f x) (f y) = (ofCovering hp).pathEDist x y := by
  refine pathEDist_map (fun ψ hψ => (ofCovering hp).maximal _ fun χ hχ x hx => ?_) x y
  have hps : Function.Surjective p := hp.surjective
  obtain ⟨a, rfl⟩ := hps x
  obtain ⟨e, he, hes, hev⟩ := exists_chart_ofCovering hp a
  obtain ⟨e', he', hes', hev'⟩ := exists_chart_ofCovering hq (Φ a)
  obtain ⟨g₁, hg₁⟩ := (ofCovering hp).compatible χ hχ e he (p a) ⟨hx.2, hes⟩
  have hfx : f (p a) ∈ ψ.source := hx.1
  rw [hf] at hfx
  obtain ⟨g₂, hg₂⟩ := (ofCovering hq).compatible e' he' ψ hψ (q (Φ a)) ⟨hes', hfx⟩
  refine ⟨g₂ * (show Space (n + 1) ≃ᵢ Space (n + 1) from Φ) * g₁, ?_⟩
  rw [← hf] at hg₂
  have hnhds : p '' ({b | e (p b) = b} ∩ Φ ⁻¹' {c | e' (q c) = c}) ∈ 𝓝 (p a) :=
    hp.isCoveringMap.isLocalHomeomorph.isOpenMap.image_mem_nhds
      (Filter.inter_mem hev (Φ.continuous.continuousAt.preimage_mem_nhds hev'))
  filter_upwards [hg₁, f.continuous.continuousAt.eventually hg₂, hnhds] with z hz hz₂ hz'
  obtain ⟨b, ⟨hb₁, hb₂⟩, rfl⟩ := hz'
  change ψ (f (p b)) = _
  rw [hz₂, hf, show e' (q (Φ b)) = Φ b from hb₂, mul_smul, mul_smul, ← hz, hb₁]
  rfl

/-- A continuous lift of a map that preserves the path distance is an isometry of hyperbolic
space. -/
theorem exists_isometryEquiv_eq_lift (hp : IsIsometricCovering (d := n + 1) p)
    (hq : IsIsometricCovering (d := n + 1) q) {f : M → N}
    (hf : ∀ x y, (ofCovering hq).pathEDist (f x) (f y) = (ofCovering hp).pathEDist x y)
    (G : C(HalfSpaceModel n, HalfSpaceModel n)) (hG : ∀ z, q (G z) = f (p z)) :
    ∃ g : HalfSpaceModel n ≃ᵢ HalfSpaceModel n, ∀ z, g z = G z := by
  have hm := HalfSpaceModel.isModel_coord (n := n)
  have hloc : ∀ a : HalfSpaceModel n, ∃ δ : ℝ, 0 < δ ∧
      ∃ g : HalfSpaceModel n ≃ᵢ HalfSpaceModel n, ∀ b ∈ ball a δ, G b = g b := by
    intro a
    obtain ⟨e, he, hes, hev⟩ := exists_chart_ofCovering hp a
    obtain ⟨e', he', hes', hev'⟩ := exists_chart_ofCovering hq (G a)
    obtain ⟨W, hW, -, hWd⟩ := (ofCovering hp).exists_mem_nhds_pathEDist_eq he hes
    obtain ⟨W', hW', -, hWd'⟩ := (ofCovering hq).exists_mem_nhds_pathEDist_eq he' hes'
    have h1 : p ⁻¹' W ∈ 𝓝 a :=
      hp.isCoveringMap.continuous.continuousAt.preimage_mem_nhds hW
    have h2 : G ⁻¹' (q ⁻¹' W') ∈ 𝓝 a := G.continuous.continuousAt.preimage_mem_nhds
      (hq.isCoveringMap.continuous.continuousAt.preimage_mem_nhds hW')
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem (Filter.inter_mem h1 h2)
      (Filter.inter_mem hev (G.continuous.continuousAt.preimage_mem_nhds hev')))
    obtain ⟨g, hg⟩ := hm.exists_isometryEquiv_eqOn (isOpen_ball (x := a) (ε := δ))
      ⟨a, mem_ball_self hδ⟩ (φ := fun b => G b) fun b hb c hc => by
        obtain ⟨⟨hb1, hb2⟩, hb3, hb4⟩ := hball hb
        obtain ⟨⟨hc1, hc2⟩, hc3, hc4⟩ := hball hc
        have h := hWd' _ hb2 _ hc2
        rw [hG, hG, hf, hWd _ hb1 _ hc1, ← hG b, ← hG c, show e (p b) = b from hb3,
          show e (p c) = c from hc3, show e' (q (G b)) = G b from hb4,
          show e' (q (G c)) = G c from hc4] at h
        change @edist (HalfSpaceModel n) _ b c = @edist (HalfSpaceModel n) _ (G b) (G c) at h
        rw [edist_dist, edist_dist] at h
        exact ((ENNReal.ofReal_eq_ofReal_iff dist_nonneg dist_nonneg).1 h).symm
    exact ⟨δ, hδ, g, hg⟩
  choose δ hδ g hg using hloc
  have hconst : IsLocallyConstant g := (IsLocallyConstant.iff_eventually_eq g).2 fun a => by
    filter_upwards [ball_mem_nhds a (hδ a)] with b hb
    refine (inv_mul_eq_one.1 (hm.eq_one_of_forall_mem_apply_eq_self
      ((isOpen_ball (x := a) (ε := δ a)).inter (isOpen_ball (x := b) (ε := δ b)))
      ⟨b, hb, mem_ball_self (hδ b)⟩ (g := (g a)⁻¹ * g b) fun z hz => ?_)).symm
    rw [IsometryEquiv.mul_apply, ← hg b z hz.2, hg a z hz.1, IsometryEquiv.inv_apply_self]
  have : PreconnectedSpace (HalfSpaceModel n) :=
    hm.toHomeomorph.symm.surjective.denseRange.preconnectedSpace hm.toHomeomorph.symm.continuous
  obtain ⟨o⟩ : Nonempty (HalfSpaceModel n) :=
    ⟨⟨EuclideanSpace.single (Fin.last n) 1, by simp⟩⟩
  exact ⟨g o, fun z => by
    rw [hconst.apply_eq_of_preconnectedSpace o z]
    exact (hg z z (mem_ball_self (hδ z))).symm⟩

omit [T2Space M] [SecondCountableTopology M] in
/-- The deck group of a covering that the fundamental group parametrises. -/
theorem range_eq_deckGroup (hp : IsIsometricCovering (d := n + 1) p) {G : Type*} [Group G]
    (r : G →* (HalfSpaceModel n ≃ᵢ HalfSpaceModel n)) (hrp : ∀ α z, p (r α z) = p z)
    (hrtrans : ∀ z z', p z = p z' → ∃ α, r α z = z') : r.range = deckGroup p := by
  ext S
  constructor
  · rintro ⟨α, rfl⟩
    exact fun z => hrp α z
  · intro hS
    obtain ⟨o⟩ : Nonempty (HalfSpaceModel n) :=
      ⟨⟨EuclideanSpace.single (Fin.last n) 1, by simp⟩⟩
    obtain ⟨α, hα⟩ := hrtrans o (S o) (hS o).symm
    have hmul : (S⁻¹ * r α) ∈ deckGroup p :=
      (deckGroup p).mul_mem ((deckGroup p).inv_mem hS) fun z => hrp α z
    refine ⟨α, (inv_mul_eq_one.1 (eq_one_of_deck_apply_eq_self hp hmul (x := o) ?_)).symm⟩
    rw [IsometryEquiv.mul_apply, hα, IsometryEquiv.inv_apply_self]

/-- **Rigidity of complete hyperbolic structures of finite volume, existence.** -/
theorem exists_pathEDist_map_isRealizedBy (hn : 2 ≤ n) [ConnectedSpace M] [ConnectedSpace N]
    (S : ManifoldStructure (n + 1) M) (T : ManifoldStructure (n + 1) N)
    (hS : CompleteSpace S.Metrized) (hSv : S.HasFiniteVolume)
    (hT : CompleteSpace T.Metrized) (hTv : T.HasFiniteVolume)
    (x : M) (y : N) (φ : FundamentalGroup M x ≃* FundamentalGroup N y) :
    ∃ f : M ≃ₜ N, (∀ a b, T.pathEDist (f a) (f b) = S.pathEDist a b) ∧
      FundamentalGroup.IsRealizedBy φ.toMonoidHom ⟨f, f.continuous⟩ := by
  obtain ⟨p, hp, rfl⟩ := S.exists_eq_ofCovering hS
  obtain ⟨q, hq, rfl⟩ := T.exists_eq_ofCovering hT
  let p' : HalfSpaceModel n → M := p
  let q' : HalfSpaceModel n → N := q
  have hcp : IsCoveringMap p' := hp.isCoveringMap
  have hcq : IsCoveringMap q' := hq.isCoveringMap
  have hps : Function.Surjective p' := hp.surjective
  have hqs : Function.Surjective q' := hq.surjective
  obtain ⟨x₀, hx₀⟩ := hps x
  obtain ⟨y₀, hy₀⟩ := hqs y
  obtain ⟨r, hrp, hrfree, hrtrans, hre⟩ :=
    hcp.exists_deckHom (fun a b h => hp.exists_deck a b h) ⟨x₀, hx₀⟩
  obtain ⟨s, hsq, hsfree, hstrans, hse⟩ :=
    hcq.exists_deckHom (fun a b h => hq.exists_deck a b h) ⟨y₀, hy₀⟩
  have hr : Function.Injective r := fun α β hαβ => by
    refine (inv_mul_eq_one.1 (hrfree (β⁻¹ * α) x₀ ?_)).symm
    rw [map_mul, map_inv, hαβ, inv_mul_cancel]
    rfl
  have hs : Function.Injective s := fun α β hαβ => by
    refine (inv_mul_eq_one.1 (hsfree (β⁻¹ * α) y₀ ?_)).symm
    rw [map_mul, map_inv, hαβ, inv_mul_cancel]
    rfl
  have hΓ : HalfSpaceModel.IsTorsionFreeLattice r.range := by
    rw [range_eq_deckGroup hp r hrp hrtrans]
    exact isTorsionFreeLattice_deckGroup hp hSv
  have hΓ' : HalfSpaceModel.IsTorsionFreeLattice (s.comp φ.toMonoidHom).range := by
    rw [range_eq_deckGroup hq (s.comp φ.toMonoidHom) (fun α z => hsq (φ α) z) fun z z' h =>
      (hstrans z z' h).elim fun β hβ => ⟨φ.symm β, by simpa using hβ⟩]
    exact isTorsionFreeLattice_deckGroup hq hTv
  obtain ⟨G, hG⟩ := HalfSpaceModel.exists_conj_isometry_of_lattice hn r
    (s.comp φ.toMonoidHom) hr (hs.comp φ.injective) hΓ hΓ'
  obtain ⟨f, hf, hreal⟩ := HalfSpaceModel.exists_homeomorph_isRealizedBy_of_conj hcp hps hcq hqs φ
    hrp hrtrans hsq hstrans hx₀ hy₀ hre hse (Φ := G) hG
  exact ⟨f, pathEDist_map_of_lift hp hq G hf, hreal⟩

omit [T2Space M] [SecondCountableTopology M] [T2Space N] [SecondCountableTopology N] in
/-- If two maps realise one homomorphism, then so do their values on every loop, up to
homotopy. -/
theorem exists_loop_homotopic_of_isRealizedBy {x : M} {y : N}
    {φ : FundamentalGroup M x →* FundamentalGroup N y} {f g : C(M, N)}
    {γf : Path (f x) y} {γg : Path (g x) y}
    (hf : ∀ α : Path x x, φ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk α)) =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
        ((γf.symm.trans (α.map f.continuous)).trans γf)))
    (hg : ∀ α : Path x x, φ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk α)) =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
        ((γg.symm.trans (α.map g.continuous)).trans γg)))
    (α : Path x x) :
    ∃ β : Path y y, ((α.map f.continuous).trans γf).Homotopic (γf.trans β) ∧
      ((α.map g.continuous).trans γg).Homotopic (γg.trans β) := by
  have hconj : ∀ {z : N} (γ : Path z y) (δ : Path z z) (β : Path y y),
      Path.Homotopic.Quotient.mk β =
        Path.Homotopic.Quotient.mk ((γ.symm.trans δ).trans γ) →
      (δ.trans γ).Homotopic (γ.trans β) := fun {z} γ δ β hβ => by
    refine Path.Homotopic.Quotient.eq.1 ?_
    simp only [Path.Homotopic.Quotient.mk_trans, hβ, Path.Homotopic.Quotient.mk_symm,
      ← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
      Path.Homotopic.Quotient.refl_trans]
  obtain ⟨β, hβ⟩ := Quotient.exists_rep
    (FundamentalGroup.toPath (φ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk α))))
  exact ⟨β, hconj γf _ β (hβ.trans (congrArg FundamentalGroup.toPath (hf α))),
    hconj γg _ β (hβ.trans (congrArg FundamentalGroup.toPath (hg α)))⟩

/-- **Rigidity, uniqueness.** Two maps that preserve the path distance and each realise, at some
base points, a homomorphism that one map `f` realises there are equal. -/
theorem eq_of_isRealizedBy_common (hn : 1 ≤ n) [ConnectedSpace M] [ConnectedSpace N]
    (S : ManifoldStructure (n + 1) M) (T : ManifoldStructure (n + 1) N)
    (hS : CompleteSpace S.Metrized) (hSv : S.HasFiniteVolume) (hT : CompleteSpace T.Metrized)
    {f g₁ g₂ : C(M, N)} (hg₁ : ∀ a b, T.pathEDist (g₁ a) (g₁ b) = S.pathEDist a b)
    (hg₂ : ∀ a b, T.pathEDist (g₂ a) (g₂ b) = S.pathEDist a b)
    {x₁ x₂ : M} {y₁ y₂ : N} {φ₁ : FundamentalGroup M x₁ →* FundamentalGroup N y₁}
    {φ₂ : FundamentalGroup M x₂ →* FundamentalGroup N y₂}
    (hf₁ : FundamentalGroup.IsRealizedBy φ₁ f) (h₁ : FundamentalGroup.IsRealizedBy φ₁ g₁)
    (hf₂ : FundamentalGroup.IsRealizedBy φ₂ f) (h₂ : FundamentalGroup.IsRealizedBy φ₂ g₂) :
    g₁ = g₂ := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  obtain ⟨p, hp, rfl⟩ := S.exists_eq_ofCovering hS
  obtain ⟨q, hq, rfl⟩ := T.exists_eq_ofCovering hT
  let P : C(HalfSpaceModel (k + 1), M) := ⟨p, hp.isCoveringMap.continuous⟩
  let q' : HalfSpaceModel (k + 1) → N := q
  have hcq : IsCoveringMap q' := hq.isCoveringMap
  have hqs : Function.Surjective q' := hq.surjective
  have : PreconnectedSpace (HalfSpaceModel (k + 1)) :=
    HalfSpaceModel.isModel_coord.toHomeomorph.symm.surjective.denseRange.preconnectedSpace
      HalfSpaceModel.isModel_coord.toHomeomorph.symm.continuous
  obtain ⟨a₁, ha₁⟩ := hp.surjective x₁
  obtain ⟨a₂, ha₂⟩ := hp.surjective x₂
  subst ha₁ ha₂
  obtain ⟨γf₁, hγf₁⟩ := hf₁
  obtain ⟨γ₁, hγ₁⟩ := h₁
  obtain ⟨γf₂, hγf₂⟩ := hf₂
  obtain ⟨γ₂, hγ₂⟩ := h₂
  obtain ⟨l₁, m₁, hl₁, hm₁, hST₁⟩ := IsCoveringMap.exists_lifts_comp_eq_of_conj (q := q') hcq hqs
    P f g₁ (show HalfSpaceModel (k + 1) from a₁) γf₁ γ₁
    fun α => exists_loop_homotopic_of_isRealizedBy hγf₁ hγ₁ α
  obtain ⟨l₂, m₂, hl₂, hm₂, hST₂⟩ := IsCoveringMap.exists_lifts_comp_eq_of_conj (q := q') hcq hqs
    P f g₂ (show HalfSpaceModel (k + 1) from a₂) γf₂ γ₂
    fun α => exists_loop_homotopic_of_isRealizedBy hγf₂ hγ₂ α
  obtain ⟨G₁, hG₁⟩ := exists_isometryEquiv_eq_lift hp hq hg₁ m₁ (congrFun hm₁)
  obtain ⟨G₂, hG₂⟩ := exists_isometryEquiv_eq_lift hp hq hg₂ m₂ (congrFun hm₂)
  obtain ⟨o⟩ : Nonempty (HalfSpaceModel (k + 1)) :=
    ⟨⟨EuclideanSpace.single (Fin.last (k + 1)) 1, by simp⟩⟩
  -- the two lifts of `f` differ by a deck transformation
  obtain ⟨τ', hτo, hτ'⟩ := hq.exists_deck (l₁ o) (l₂ o)
    ((congrFun hl₁ o).trans (congrFun hl₂ o).symm)
  let τ : HalfSpaceModel (k + 1) ≃ᵢ HalfSpaceModel (k + 1) := τ'
  have hτ : ∀ z, q' (τ z) = q' z := hτ'
  have hτl : ∀ z, τ (l₁ z) = l₂ z := fun z => congrFun (hcq.eq_of_comp_eq
    (τ.continuous.comp l₁.continuous) l₂.continuous
    (funext fun w => (hτ _).trans ((congrFun hl₁ w).trans (congrFun hl₂ w).symm)) o hτo) z
  set H : HalfSpaceModel (k + 1) ≃ᵢ HalfSpaceModel (k + 1) := τ⁻¹ * G₂ with hH
  have hcomm : ∀ S ∈ deckGroup (fun z => P z), ∀ z, (H⁻¹ * G₁) (S z) = S ((H⁻¹ * G₁) z) := by
    intro S hS z
    obtain ⟨T', hTo, hT'⟩ := hq.exists_deck (l₁ o) (l₁ (S o))
      ((congrFun hl₁ o).trans ((congrArg f (hS o)).symm.trans (congrFun hl₁ (S o)).symm))
    let T₀ : HalfSpaceModel (k + 1) ≃ᵢ HalfSpaceModel (k + 1) := T'
    have hT₀ : ∀ z, q' (T₀ z) = q' z := hT'
    have hTl : ∀ z, T₀ (l₁ z) = l₁ (S z) := fun z => congrFun (hcq.eq_of_comp_eq
      (T₀.continuous.comp l₁.continuous) (l₁.continuous.comp S.continuous)
      (funext fun w => (hT₀ _).trans ((congrFun hl₁ w).trans
        ((congrArg f (hS w)).symm.trans (congrFun hl₁ (S w)).symm))) o hTo) z
    have hG₁S : ∀ w, G₁ (S w) = T₀ (G₁ w) := fun w => by
      rw [hG₁, hG₁]
      exact (congrFun (hST₁ ⟨S, S.continuous⟩ (funext hS) ⟨T₀, T₀.continuous⟩ (funext hT₀)
        (funext hTl)) w).symm
    have hG₂S : ∀ w, G₂ (S w) = (τ * T₀ * τ⁻¹) (G₂ w) := fun w => by
      rw [hG₂, hG₂]
      refine (congrFun (hST₂ ⟨S, S.continuous⟩ (funext hS)
        ⟨fun v => (τ * T₀ * τ⁻¹) v, (τ * T₀ * τ⁻¹).continuous⟩ (funext fun v => ?_)
        (funext fun v => ?_)) w).symm
      · show q' (τ (T₀ (τ⁻¹ v))) = q' v
        rw [hτ, hT₀, ← hτ (τ⁻¹ v), IsometryEquiv.apply_inv_self]
      · show τ (T₀ (τ⁻¹ (l₂ v))) = l₂ (S v)
        rw [← hτl, ← hτl, IsometryEquiv.inv_apply_self, hTl]
    have hHS : ∀ w, H (S w) = T₀ (H w) := fun w => by
      show τ⁻¹ (G₂ (S w)) = T₀ (τ⁻¹ (G₂ w))
      rw [hG₂S]
      exact IsometryEquiv.inv_apply_self _ _
    refine H.injective ?_
    show H (H⁻¹ (G₁ (S z))) = H (S (H⁻¹ (G₁ z)))
    rw [IsometryEquiv.apply_inv_self, hHS, IsometryEquiv.apply_inv_self, hG₁S]
  have hid : ∀ z, H z = G₁ z := fun z => by
    have h := apply_eq_of_commute_deck (p := fun z => P z) hp hSv (H⁻¹ * G₁) hcomm z
    conv_lhs => rw [← h]
    exact IsometryEquiv.apply_inv_self _ _
  refine ContinuousMap.ext fun w => ?_
  have hPs : ∀ w, ∃ z : HalfSpaceModel (k + 1), P z = w := hp.surjective
  obtain ⟨z, rfl⟩ := hPs w
  show g₁ (P z) = g₂ (P z)
  calc g₁ (P z) = q' (m₁ z) := (congrFun hm₁ z).symm
    _ = q' (τ⁻¹ (G₂ z)) := by rw [← hG₁, ← hid]; rfl
    _ = q' (G₂ z) := by rw [← hτ (τ⁻¹ _), IsometryEquiv.apply_inv_self]
    _ = g₂ (P z) := by rw [hG₂]; exact congrFun hm₂ z

omit [T2Space M] [SecondCountableTopology M] [T2Space N] [SecondCountableTopology N] in
/-- A homeomorphism realises an isomorphism of fundamental groups. -/
theorem exists_mulEquiv_isRealizedBy (f : M ≃ₜ N) (x : M) :
    ∃ φ : FundamentalGroup M x ≃* FundamentalGroup N (f x),
      FundamentalGroup.IsRealizedBy φ.toMonoidHom ⟨f, f.continuous⟩ := by
  let F : C(M, N) := ⟨f, f.continuous⟩
  have hsx : f.symm (f x) = x := f.symm_apply_apply x
  have hbij : Function.Bijective (FundamentalGroup.map F x) := by
    refine ⟨fun a b h => ?_, fun b => ?_⟩
    · obtain ⟨α, rfl⟩ := Quotient.exists_rep a
      obtain ⟨β, rfl⟩ := Quotient.exists_rep b
      have h' : (α.map f.continuous).Homotopic (β.map f.continuous) :=
        Path.Homotopic.Quotient.eq.1 h
      have h'' := (h'.map ⟨f.symm, f.symm.continuous⟩).pathCast hsx.symm hsx.symm
      have hid : ∀ γ : Path x x,
          ((γ.map f.continuous).map f.symm.continuous).cast hsx.symm hsx.symm = γ :=
        fun γ => Path.ext (funext fun t => f.symm_apply_apply (γ t))
      refine Path.Homotopic.Quotient.eq.2 ?_
      rw [← hid α, ← hid β]
      exact h''
    · obtain ⟨δ, rfl⟩ := Quotient.exists_rep b
      refine ⟨FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
        ((δ.map f.symm.continuous).cast hsx.symm hsx.symm)), ?_⟩
      exact congrArg (fun γ => Path.Homotopic.Quotient.mk γ)
        (Path.ext (funext fun t => f.apply_symm_apply (δ t)))
  refine ⟨MulEquiv.ofBijective _ hbij, Path.refl _, fun α => ?_⟩
  show FundamentalGroup.map F x (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk α)) = _
  refine congrArg FundamentalGroup.fromPath ?_
  rw [Path.refl_symm]
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_refl,
    Path.Homotopic.Quotient.trans_refl]
  erw [Path.Homotopic.Quotient.mk_refl, Path.Homotopic.Quotient.refl_trans]
  rfl

end Hyperbolic.ManifoldStructure
