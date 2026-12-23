/-
Quasi-isomorphisms in elementwise form, relative to submodules, and the five lemma for the
quotient by an injective chain map.
-/
import Canon.Lemmas.Homology.NullHomotopicQuotient

/-!
# Quasi-isomorphisms relative to submodules

For endomorphisms `d` of `V` and `d'` of `V'`, submodules `P` of `V` and `P'` of `V'`, and a
linear map `φ : V → V'`, the predicate `SubquotientHomology.QuasiIsoOn d d' φ P P'` says in
elementwise form that `φ` induces a bijection from the homology of `(P, d)` to the homology of
`(P', d')`.  No subtype and no quotient is formed.

## Main definitions and results

* `SubquotientHomology.QuasiIsoOn`: the predicate.
* `SubquotientHomology.quasiIsoOn_smul_right_iff`: rescaling `d'` by a unit does not change it.
* `SubquotientHomology.IsQuotientByVariable`: the laws of a short exact sequence
  `0 → P → P → Q → 0` of complexes whose first map is an injective chain map `u`.
* `SubquotientHomology.QuasiIsoOn.quotient`: the five lemma; a quasi-isomorphism that commutes
  with the maps `u` induces a quasi-isomorphism of the quotients.
* `SubquotientHomology.QuasiIsoOn.of_homotopyEquiv`: a homotopy equivalence up to units is a
  quasi-isomorphism.
-/

namespace SubquotientHomology

variable {k : Type*} [Ring k] {V V' W W' : Type*} [AddCommGroup V] [Module k V]
  [AddCommGroup V'] [Module k V'] [AddCommGroup W] [Module k W] [AddCommGroup W'] [Module k W']

/-- The linear map `φ` is a quasi-isomorphism from the submodule `P` with the endomorphism `d`
to the submodule `P'` with the endomorphism `d'`, in elementwise form: a cycle of `P` whose image
is the boundary of an element of `P'` is the boundary of an element of `P`, and every cycle of
`P'` differs from the image of a cycle of `P` by the boundary of an element of `P'`. -/
def QuasiIsoOn (d : V →ₗ[k] V) (d' : V' →ₗ[k] V') (φ : V →ₗ[k] V') (P : Submodule k V)
    (P' : Submodule k V') : Prop :=
  (∀ c ∈ P, d c = 0 → (∃ b' ∈ P', d' b' = φ c) → ∃ b ∈ P, d b = c) ∧
    ∀ c' ∈ P', d' c' = 0 → ∃ c ∈ P, d c = 0 ∧ ∃ b' ∈ P', d' b' = c' - φ c

/-- Rescaling the second differential by a unit does not change quasi-isomorphisms. -/
theorem quasiIsoOn_smul_right_iff {R : Type*} [CommRing R] {V V' : Type*} [AddCommGroup V]
    [Module R V] [AddCommGroup V'] [Module R V'] {d : V →ₗ[R] V} {d' : V' →ₗ[R] V'}
    {φ : V →ₗ[R] V'} {P : Submodule R V} {P' : Submodule R V'} {ε : R} (hε : IsUnit ε) :
    QuasiIsoOn d (ε • d') φ P P' ↔ QuasiIsoOn d d' φ P P' := by
  obtain ⟨e, rfl⟩ := hε
  have hz : ∀ x : V', (e : R) • d' x = 0 ↔ d' x = 0 := fun x =>
    ⟨fun h => by simpa using congrArg (fun y => (↑e⁻¹ : R) • y) h, fun h => by rw [h, smul_zero]⟩
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun c hc hdc ⟨b', hb', hb⟩ => h1 c hc hdc ⟨(↑e⁻¹ : R) • b', P'.smul_mem _ hb', ?_⟩,
      fun c' hc' hdc' => ?_⟩
    · rw [LinearMap.smul_apply, map_smul, smul_smul, Units.mul_inv, one_smul, hb]
    · obtain ⟨c, hc, hdc, b', hb', hb⟩ := h2 c' hc' (by
        rw [LinearMap.smul_apply]
        exact (hz c').2 hdc')
      refine ⟨c, hc, hdc, (e : R) • b', P'.smul_mem _ hb', ?_⟩
      rw [map_smul, ← hb, LinearMap.smul_apply]
  · rintro ⟨h1, h2⟩
    refine ⟨fun c hc hdc ⟨b', hb', hb⟩ => h1 c hc hdc ⟨(e : R) • b', P'.smul_mem _ hb', ?_⟩,
      fun c' hc' hdc' => ?_⟩
    · rw [map_smul, ← hb, LinearMap.smul_apply]
    · obtain ⟨c, hc, hdc, b', hb', hb⟩ := h2 c' hc' (by
        rw [LinearMap.smul_apply] at hdc'
        exact (hz c').1 hdc')
      refine ⟨c, hc, hdc, (↑e⁻¹ : R) • b', P'.smul_mem _ hb', ?_⟩
      rw [LinearMap.smul_apply, map_smul, smul_smul, Units.mul_inv, one_smul, hb]

/-- The submodule `Q` with the endomorphism `dW` is the quotient of the submodule `P` with the
endomorphism `d` by the injective chain map `u`, through the map `π`: the laws of a short exact
sequence `0 → P → P → Q → 0` of complexes, each stated for the elements of `P`. -/
structure IsQuotientByVariable (d u : V →ₗ[k] V) (π : V →ₗ[k] W) (dW : W →ₗ[k] W)
    (P : Submodule k V) (Q : Submodule k W) : Prop where
  /-- `d` preserves `P`. -/
  d_mem : ∀ c ∈ P, d c ∈ P
  /-- `u` preserves `P`. -/
  u_mem : ∀ c ∈ P, u c ∈ P
  /-- `π` maps `P` into `Q`. -/
  π_mem : ∀ c ∈ P, π c ∈ Q
  /-- `d` squares to zero on `P`. -/
  d_d : ∀ c ∈ P, d (d c) = 0
  /-- `u` commutes with `d` on `P`. -/
  u_d : ∀ c ∈ P, u (d c) = d (u c)
  /-- `u` is injective on `P`. -/
  u_inj : ∀ c ∈ P, u c = 0 → c = 0
  /-- `π` maps `P` onto `Q`. -/
  π_surj : ∀ w ∈ Q, ∃ v ∈ P, π v = w
  /-- The kernel of `π` on `P` is the image of `u`. -/
  π_ker : ∀ c ∈ P, π c = 0 → ∃ a ∈ P, u a = c
  /-- `π` kills the image of `u`. -/
  π_u : ∀ c ∈ P, π (u c) = 0
  /-- `π` is a chain map on `P`. -/
  π_d : ∀ c ∈ P, π (d c) = dW (π c)

namespace IsQuotientByVariable

variable {d u : V →ₗ[k] V} {π : V →ₗ[k] W} {dW : W →ₗ[k] W} {P : Submodule k V}
  {Q : Submodule k W}

/-- An element of `P` whose boundary is killed by `π` has boundary `u a` for a cycle `a` of
`P`. -/
theorem exists_cycle_of_π_d_eq_zero (h : IsQuotientByVariable d u π dW P Q) {v : V} (hv : v ∈ P)
    (hπ : π (d v) = 0) : ∃ a ∈ P, d a = 0 ∧ u a = d v := by
  obtain ⟨a, ha, hua⟩ := h.π_ker (d v) (h.d_mem v hv) hπ
  refine ⟨a, ha, h.u_inj _ (h.d_mem a ha) ?_, hua⟩
  rw [h.u_d a ha, hua, h.d_d v hv]

end IsQuotientByVariable

/-- **The five lemma in relative form.**  A quasi-isomorphism `φ` from `(P, d)` to `(P', d')`
that commutes with the injective chain maps `u`, `u'` induces a quasi-isomorphism between the
quotients: if `ψ ∘ π = π' ∘ φ` on `P`, then `ψ` is a quasi-isomorphism from `(Q, dW)` to
`(Q', dW')`. -/
theorem QuasiIsoOn.quotient {d u : V →ₗ[k] V} {π : V →ₗ[k] W} {dW : W →ₗ[k] W}
    {P : Submodule k V} {Q : Submodule k W} {d' u' : V' →ₗ[k] V'} {π' : V' →ₗ[k] W'}
    {dW' : W' →ₗ[k] W'} {P' : Submodule k V'} {Q' : Submodule k W'} {φ : V →ₗ[k] V'}
    {ψ : W →ₗ[k] W'} (h : IsQuotientByVariable d u π dW P Q)
    (h' : IsQuotientByVariable d' u' π' dW' P' Q') (hφ : ∀ c ∈ P, φ c ∈ P')
    (hφd : ∀ c ∈ P, φ (d c) = d' (φ c)) (hφu : ∀ c ∈ P, φ (u c) = u' (φ c))
    (hψ : ∀ c ∈ P, ψ (π c) = π' (φ c)) (hq : QuasiIsoOn d d' φ P P') :
    QuasiIsoOn dW dW' ψ Q Q' := by
  refine ⟨fun w hw hdw ⟨w', hw', hww'⟩ => ?_, fun w' hw' hdw' => ?_⟩
  · -- injectivity
    obtain ⟨v, hv, rfl⟩ := h.π_surj w hw
    obtain ⟨v', hv', rfl⟩ := h'.π_surj w' hw'
    obtain ⟨a, ha, hda, hua⟩ := h.exists_cycle_of_π_d_eq_zero hv (by rw [h.π_d v hv, hdw])
    -- `φ v - d' v' = u' b'`
    have hmem : φ v - d' v' ∈ P' := P'.sub_mem (hφ v hv) (h'.d_mem v' hv')
    obtain ⟨b', hb', hub'⟩ := h'.π_ker _ hmem (by
      rw [map_sub, ← hψ v hv, h'.π_d v' hv', hww', sub_self])
    -- `d' b' = φ a`
    have hdb' : d' b' = φ a := by
      have hmem2 : d' b' - φ a ∈ P' := P'.sub_mem (h'.d_mem b' hb') (hφ a ha)
      refine sub_eq_zero.1 (h'.u_inj _ hmem2 ?_)
      rw [map_sub, h'.u_d b' hb', hub', map_sub, h'.d_d v' hv', sub_zero, ← hφd v hv, ← hua,
        hφu a ha, sub_self]
    obtain ⟨a1, ha1, hda1⟩ := hq.1 a ha hda ⟨b', hb', hdb'⟩
    -- `b' - φ a1` is a cycle
    obtain ⟨c, hc, hdc, e', he', hde'⟩ := hq.2 (b' - φ a1) (P'.sub_mem hb' (hφ a1 ha1)) (by
      rw [map_sub, hdb', ← hφd a1 ha1, hda1, sub_self])
    -- `v - u a1 - u c` is a cycle whose image is a boundary
    have hv2 : v - u a1 - u c ∈ P := P.sub_mem (P.sub_mem hv (h.u_mem a1 ha1)) (h.u_mem c hc)
    obtain ⟨f, hf, hdf⟩ := hq.1 (v - u a1 - u c) hv2 (by
      rw [map_sub, map_sub, ← h.u_d a1 ha1, hda1, ← hua, sub_self, ← h.u_d c hc, hdc, map_zero,
        sub_zero]) ⟨v' + u' e', P'.add_mem hv' (h'.u_mem e' he'), by
      rw [map_add, ← h'.u_d e' he', hde']
      simp only [map_sub]
      rw [hφu a1 ha1, hφu c hc, hub']
      abel⟩
    refine ⟨π f, h.π_mem f hf, ?_⟩
    rw [← h.π_d f hf, hdf, map_sub, map_sub, h.π_u a1 ha1, h.π_u c hc, sub_zero, sub_zero]
  · -- surjectivity
    obtain ⟨v', hv', rfl⟩ := h'.π_surj w' hw'
    obtain ⟨a', ha', hda', hua'⟩ :=
      h'.exists_cycle_of_π_d_eq_zero hv' (by rw [h'.π_d v' hv', hdw'])
    obtain ⟨a, ha, hda, e', he', hde'⟩ := hq.2 a' ha' hda'
    -- `u a` is a cycle whose image is the boundary of `v' - u' e'`
    obtain ⟨f, hf, hdf⟩ := hq.1 (u a) (h.u_mem a ha) (by rw [← h.u_d a ha, hda, map_zero])
      ⟨v' - u' e', P'.sub_mem hv' (h'.u_mem e' he'), by
        rw [map_sub, ← h'.u_d e' he', hde', map_sub, ← hua', hφu a ha]
        abel⟩
    -- `v' - u' e' - φ f` is a cycle
    have hv3 : v' - u' e' - φ f ∈ P' :=
      P'.sub_mem (P'.sub_mem hv' (h'.u_mem e' he')) (hφ f hf)
    obtain ⟨c, hc, hdc, g', hg', hdg'⟩ := hq.2 (v' - u' e' - φ f) hv3 (by
      rw [map_sub, map_sub, ← h'.u_d e' he', hde', map_sub, ← hua', ← hφd f hf, hdf, hφu a ha]
      abel)
    refine ⟨π (f + c), h.π_mem _ (P.add_mem hf hc), ?_, π' g', h'.π_mem g' hg', ?_⟩
    · rw [← h.π_d _ (P.add_mem hf hc), map_add, hdf, hdc, add_zero, h.π_u a ha]
    · rw [← h'.π_d g' hg', hdg', hψ _ (P.add_mem hf hc)]
      simp only [map_sub, map_add]
      rw [h'.π_u e' he']
      abel

/-- **A homotopy equivalence up to units is a quasi-isomorphism**: if `ψ d' = ε d ψ` on `P'`,
`ψ φ = η + d H + H d` on `P` and `φ ψ = η' + d' H' + H' d'` on `P'`, for units `ε`, `η`, `η'`,
and `ψ`, `H`, `H'` respect `P` and `P'`, then `φ` is a quasi-isomorphism from `(P, d)` to
`(P', d')`. -/
theorem QuasiIsoOn.of_homotopyEquiv {R : Type*} [CommRing R] {V V' : Type*} [AddCommGroup V]
    [Module R V] [AddCommGroup V'] [Module R V'] {d H : V →ₗ[R] V} {d' H' : V' →ₗ[R] V'}
    {φ : V →ₗ[R] V'} {ψ : V' →ₗ[R] V} {P : Submodule R V} {P' : Submodule R V'} {ε η η' : R}
    (hε : IsUnit ε) (hη : IsUnit η) (hη' : IsUnit η')
    (hψ : ∀ c ∈ P', ψ c ∈ P) (hH : ∀ c ∈ P, H c ∈ P) (hH' : ∀ c ∈ P', H' c ∈ P')
    (hψd : ∀ c ∈ P', ψ (d' c) = ε • d (ψ c))
    (hψφ : ∀ c ∈ P, ψ (φ c) = η • c + d (H c) + H (d c))
    (hφψ : ∀ c ∈ P', φ (ψ c) = η' • c + d' (H' c) + H' (d' c)) :
    QuasiIsoOn d d' φ P P' := by
  obtain ⟨e, rfl⟩ := hε
  obtain ⟨n, rfl⟩ := hη
  obtain ⟨n', rfl⟩ := hη'
  refine ⟨fun c hc hdc ⟨b', hb', hb⟩ => ?_, fun c' hc' hdc' => ?_⟩
  · refine ⟨(↑n⁻¹ : R) • ((e : R) • ψ b' - H c),
      P.smul_mem _ (P.sub_mem (P.smul_mem _ (hψ b' hb')) (hH c hc)), ?_⟩
    have h1 := hψφ c hc
    rw [← hb, hψd b' hb', hdc, map_zero, add_zero] at h1
    rw [map_smul, map_sub, map_smul, h1, add_sub_cancel_right, smul_smul, Units.inv_mul,
      one_smul]
  · have hdψ : d (ψ c') = 0 := by
      have h1 := hψd c' hc'
      rw [hdc', map_zero] at h1
      simpa using congrArg (fun y => (↑e⁻¹ : R) • y) h1.symm
    refine ⟨(↑n'⁻¹ : R) • ψ c', P.smul_mem _ (hψ c' hc'), by rw [map_smul, hdψ, smul_zero],
      -((↑n'⁻¹ : R) • H' c'), P'.neg_mem (P'.smul_mem _ (hH' c' hc')), ?_⟩
    rw [map_neg, map_smul, map_smul, hφψ c' hc', hdc', map_zero, add_zero, smul_add, smul_smul,
      Units.inv_mul, one_smul]
    abel

end SubquotientHomology
