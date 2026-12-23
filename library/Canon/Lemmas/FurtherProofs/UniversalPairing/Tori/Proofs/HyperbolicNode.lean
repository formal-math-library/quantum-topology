/-
Tori of a hyperbolic piece that are conjugate in all finite quotients of a manifold group.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.Tori.Completion
import Canon.Lemmas.FurtherProofs.UniversalPairing.Tori.Proofs.VertexQuotients

/-!
# Tori of a hyperbolic piece in finite quotients

Let a group act on a tree, so that the stabiliser of a node is a retract of the group of a complete
oriented hyperbolic 3-manifold of finite volume, the stabilisers of the edges at the node are free
abelian of rank two, and non-trivial elements of different ones do not commute.  Then elements of
edges that are not equivalent under a subgroup of finite index are separated at the node.  If all
nodes have quotients that see the edges modulo powers, then the edges at the node are separated in
the profinite completion of the group.

## Main results

* `UniversalPairing.separatesAt_of_retract`
* `UniversalPairing.hasSeparatedEdges_of_retract`
-/

open Hyperbolic Hyperbolic.CompleteStructure MulAction

namespace UniversalPairing

/-- Every non-trivial element of a free abelian group of rank two has an independent one. -/
theorem exists_commute_independent {G : Type*} [Group G] {F : Subgroup G}
    (e : F ≃* Multiplicative (ℤ × ℤ)) {x : G} (hx : x ∈ F) (hx1 : x ≠ 1) :
    ∃ x' ∈ F, Commute x x' ∧ ∀ m n : ℤ, x ^ m * x' ^ n = 1 → m = 0 ∧ n = 0 := by
  set d : ℤ × ℤ := Multiplicative.toAdd (e ⟨x, hx⟩) with hd
  have hd0 : d.1 * d.1 + d.2 * d.2 ≠ 0 := fun h => hx1 <| by
    have h₁ := mul_self_nonneg d.1
    have h₂ := mul_self_nonneg d.2
    have h0 : d = 0 :=
      Prod.ext (mul_self_eq_zero.1 (by omega)) (mul_self_eq_zero.1 (by omega))
    have h1 : e ⟨x, hx⟩ = e 1 := (toAdd_eq_zero.1 h0).trans (map_one e).symm
    exact congrArg Subtype.val (e.injective h1)
  let w : F := e.symm (Multiplicative.ofAdd (-d.2, d.1))
  refine ⟨w, w.2, ?_, fun m n hmn => ?_⟩
  · have h : Commute (⟨x, hx⟩ : F) w := e.injective (by rw [map_mul, map_mul, mul_comm])
    exact h.map F.subtype
  · have h1 : (⟨x, hx⟩ : F) ^ m * w ^ n = 1 := Subtype.ext hmn
    have h2 := congrArg (fun z => Multiplicative.toAdd (e z)) h1
    simp only [map_mul, map_zpow, w, MulEquiv.apply_symm_apply, toAdd_mul, toAdd_zpow, toAdd_ofAdd,
      map_one, toAdd_one, ← hd] at h2
    have h3 : m * d.1 - n * d.2 = 0 := by simpa [sub_eq_add_neg] using congrArg Prod.fst h2
    have h4 : m * d.2 + n * d.1 = 0 := by simpa using congrArg Prod.snd h2
    exact ⟨(mul_eq_zero.1 (by linear_combination d.1 * h3 + d.2 * h4 :
        m * (d.1 * d.1 + d.2 * d.2) = 0)).resolve_right hd0,
      (mul_eq_zero.1 (by linear_combination d.1 * h4 - d.2 * h3 :
        n * (d.1 * d.1 + d.2 * d.2) = 0)).resolve_right hd0⟩

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X} {G α : Type*} [Group G]
  [MulAction G α] {T : SimpleGraph α}

/-- **Tori of a hyperbolic piece are separated.** -/
theorem separatesAt_of_retract [Group.FG S.Γ] (hΓ : S.Γ ≤ orientationPreserving)
    (hvol : S.volume < ⊤) {a : α} {i : stabilizer G a →* S.Γ} {r : S.Γ →* stabilizer G a}
    (hr : ∀ u, r (i u) = u) (hadj : ∀ (g : G) a b, T.Adj a b → T.Adj (g • a) (g • b))
    (hZ : ∀ b, T.Adj a b →
      Nonempty ((stabilizer G a ⊓ stabilizer G b : Subgroup G) ≃* Multiplicative (ℤ × ℤ)))
    (hcomm : ∀ b b', T.Adj a b → T.Adj a b' → b ≠ b' → ∀ x ∈ stabilizer G a ⊓ stabilizer G b,
      x ≠ 1 → ∀ x' ∈ stabilizer G a ⊓ stabilizer G b', x' ≠ 1 → ¬ Commute x' x)
    (N : Subgroup G) [N.Normal] [N.FiniteIndex] {b b' : α} (hb : T.Adj a b) (hb' : T.Adj a b')
    (hbb' : ∀ g ∈ stabilizer G a, g ∈ N → g • b' ≠ b) {x : G}
    (hx : x ∈ stabilizer G a ⊓ stabilizer G b') (hxN : x ∈ N) (hx1 : x ≠ 1) :
    SeparatesAt T N a b x := by
  let U := stabilizer G a
  have hind : ∀ c, T.Adj a c → ∀ z (hz : z ∈ U ⊓ stabilizer G c), z ≠ 1 → ∃ w : U,
      Commute (⟨z, hz.1⟩ : U) w ∧ ∀ m n : ℤ, (⟨z, hz.1⟩ : U) ^ m * w ^ n = 1 → m = 0 ∧ n = 0 :=
    fun c hc z hz hz1 => by
      obtain ⟨w, hw, hzw, hzw'⟩ := exists_commute_independent (hZ c hc).some hz hz1
      exact ⟨⟨w, hw.1⟩, Subtype.ext hzw, fun m n h => hzw' m n (congrArg Subtype.val h)⟩
  obtain ⟨w, hw, hw'⟩ := hind b' hb' x hx hx1
  obtain ⟨m, hm⟩ := exists_normal_not_conj hΓ hvol hr (N.subgroupOf U) (x := ⟨x, hx.1⟩) hxN hw hw'
  refine ⟨m, fun p hp hmp => ?_⟩
  obtain ⟨K, hK, hK', -, hu⟩ := hm p hp hmp
  refine ⟨K.map U.subtype, Subgroup.map_subtype_le _, ?_, ?_, fun c hc z hz hzN => ?_,
    fun y hy hyN hy1 g hg hgN h => ?_⟩
  · rw [Subgroup.relIndex, Subgroup.subgroupOf,
      Subgroup.comap_map_eq_self_of_injective U.subtype_injective]
    exact hK'.index_ne_zero
  · rintro h hh _ ⟨y, hy, rfl⟩
    exact ⟨⟨h, hh⟩ * y * ⟨h, hh⟩⁻¹, hK.conj_mem y hy _, rfl⟩
  · rcases eq_or_ne z 1 with rfl | hz1
    · rw [one_pow]
      exact one_mem _
    · obtain ⟨w, hw, hw'⟩ := hind c hc z hz hz1
      exact ⟨_, (hu ⟨z, hz.1⟩ hzN w hw hw').1, rfl⟩
  · obtain ⟨t, ht, ht'⟩ := hind b hb y hy hy1
    refine (hu ⟨y, hy.1⟩ hyN t ht ht').2 (fun v hv hc => ?_) ⟨g, hg⟩⁻¹ (inv_mem hgN) ?_
    · have hv' : (v : G) • a = a := v.2
      refine hcomm b' ((v : G) • b) hb' ?_ (fun h => hbb' (v : G)⁻¹ (inv_mem v.2) (inv_mem hv) ?_) x
        hx hx1 _ (conj_mem_inf_stabilizer v.2 hy) (fun h => hy1 (by simpa using h))
        (hc.map U.subtype)
      · have h := hadj v a b hb
        rwa [hv'] at h
      · rw [h, inv_smul_smul]
    · obtain ⟨z, hz, hzx⟩ := h
      have h1 : z = ⟨g, hg⟩ * ⟨x, hx.1⟩ * ⟨g, hg⟩⁻¹ * ⟨y, hy.1⟩⁻¹ := Subtype.ext hzx
      have h2 := hK.conj_mem _ (inv_mem hz) (⟨g, hg⟩⁻¹ : U)
      rw [h1] at h2
      convert h2 using 1
      group

/-- **Tori of a hyperbolic piece are separated in the completion.**  Let the stabiliser of a node
`a` be a retract of a hyperbolic group, and let all nodes have finite quotients that see the edges
modulo powers.  Then the edges at `a` are separated in the profinite completion. -/
theorem hasSeparatedEdges_of_retract [Group.FG G] (hT : T.IsTree)
    (hadj : ∀ (g : G) a b, T.Adj a b → T.Adj (g • a) (g • b))
    (hinv : ∀ (g : G) a b, T.Adj a b → g • a = b → g • b ≠ a) [Finite (orbitRel.Quotient G α)]
    (hloc : ∀ a, ∃ B : Set α, B.Finite ∧ ∀ b, T.Adj a b → ∃ g : G, g • a = a ∧ g • b ∈ B)
    (hpow : ∀ a : α, ∀ᶠ n in Nat.primePairs, ∃ K, IsPowerSubgroup T (⊤ : Subgroup G) n a K)
    [Group.FG S.Γ] (hΓ : S.Γ ≤ orientationPreserving) (hvol : S.volume < ⊤) {a : α}
    {i : stabilizer G a →* S.Γ} {r : S.Γ →* stabilizer G a} (hr : ∀ u, r (i u) = u)
    (hZ : ∀ b, T.Adj a b →
      Nonempty ((stabilizer G a ⊓ stabilizer G b : Subgroup G) ≃* Multiplicative (ℤ × ℤ)))
    (hcomm : ∀ b b', T.Adj a b → T.Adj a b' → b ≠ b' → ∀ x ∈ stabilizer G a ⊓ stabilizer G b,
      x ≠ 1 → ∀ x' ∈ stabilizer G a ⊓ stabilizer G b', x' ≠ 1 → ¬ Commute x' x) :
    HasSeparatedEdges G T a := fun _ _ hb hb' _ hx hx1 _ hp hpx =>
  exists_smul_eq_of_conj (fun N _ _ => exists_normal_forall_exists_smul_eq hT hadj hinv hloc hpow
    (fun N _ _ _ _ hb hb' hbb' _ hx hxN hx1 =>
      separatesAt_of_retract hΓ hvol hr hadj hZ hcomm N hb hb' hbb' hx hxN hx1)
    (fun c hc => by
      obtain ⟨e⟩ := hZ c hc
      refine ⟨⟨e.symm (Multiplicative.ofAdd (1, 0)), SetLike.coe_mem _, fun h => ?_⟩,
        fun z hz hz1 m hm h => ?_⟩
      · have h1 := e.symm.injective ((Subtype.ext h).trans (map_one e.symm).symm)
        exact one_ne_zero (congrArg (fun z => (Multiplicative.toAdd z).1) h1)
      · obtain ⟨w, -, -, hw⟩ := exists_commute_independent e hz hz1
        exact hm (by exact_mod_cast (hw m 0 (by simpa using h)).1)) hb hb' hx hx1 N) hp hpx

end UniversalPairing
