import Canon.Lemmas.FurtherProofs.UniversalPairing.KleinVertex
import Canon.Lemmas.FurtherProofs.UniversalPairing.TorusTree.Assembly

/-!
# Vertices with two edges that are exchanged

The vertex of a twisted line bundle over the Klein bottle in the tree of a family of tori has two
edges, and its group exchanges them.  If an element of the common overgroup matches one of these
edges with an edge of a vertex of the same kind in the second tree, and carries the exchange to the
exchange, then the groups of the two vertices have an isomorphism that respects the matching.

## Main results

* `UniversalPairing.IsDartMatching.respectsMatching_of_orbits`: whether an isomorphism respects a
  matching can be seen at one edge of each orbit.
* `UniversalPairing.IsDartMatching.exists_respectsMatching_of_exchange`: the isomorphism.
-/

open Function MulAction

namespace UniversalPairing

universe u

variable {X Y : Type u} {P V V' : Type*} [Group X] [Group Y] [Group P] [MulAction X V]
  [MulAction Y V'] {i : X →* P} {j : Y →* P} {T : SimpleGraph V} {T' : SimpleGraph V'}
  {r : V × V → V' × V' → P → Prop}

/-- The group of a vertex that exchanges two neighbours contains the group of an edge with index
two. -/
theorem index_subgroupOf_eq_two {a b : V} {k : X} (hk : k • a = a) (hkb : k • b ≠ b)
    (hb : ∀ x : X, x • a = a → x • b = b ∨ x • b = k • b) :
    ((stabilizer X b).subgroupOf (stabilizer X a)).index = 2 := by
  refine Subgroup.index_eq_two_iff.2 ⟨⟨k, hk⟩, fun x => ?_⟩
  rw [Subgroup.mem_subgroupOf, Subgroup.mem_subgroupOf, mem_stabilizer_iff, mem_stabilizer_iff]
  change Xor (((x : X) * k) • b = b) ((x : X) • b = b)
  rcases hb x x.2 with h | h
  · refine .inr ⟨h, fun h' => hkb (smul_left_cancel (x : X) ?_)⟩
    rw [smul_smul, h', h]
  · refine .inl ⟨(hb (x * k) ?_).resolve_right fun h' => hkb (smul_left_cancel (x : X) ?_), ?_⟩
    · rw [mul_smul, hk]
      exact x.2
    · rw [smul_smul, h', h]
    · rw [h]
      exact hkb

/-- An isomorphism of vertex groups respects a matching if it does so at one edge of each orbit. -/
theorem IsDartMatching.respectsMatching_of_orbits (h : IsDartMatching i j T T' r) {a : V} {a' : V'}
    (φ : stabilizer X a ≃* stabilizer Y a')
    (hφ : ∀ c, T.Adj a c → ∃ (x : stabilizer X a) (b : V), (x : X) • b = c ∧ ∃ b' p,
      r (a, b) (a', b') p ∧ ∀ g : stabilizer X a,
        ((g : X) • b = b ↔ (φ g : Y) • b' = b') ∧ ((g : X) • b = b → j (φ g) = p * i g * p⁻¹)) :
    RespectsMatching i j T r φ := by
  intro c hc
  obtain ⟨x, b, rfl, b', p, hp, hg⟩ := hφ c hc
  refine ⟨(φ x : Y) • b', j (φ x) * p * (i x)⁻¹, ?_, fun g => ?_⟩
  · have h1 := h.smul x (φ x) hp
    rwa [Prod.smul_mk, Prod.smul_mk, x.2, (φ x).2] at h1
  obtain ⟨h1, h2⟩ := hg (x⁻¹ * g * x)
  have hφg : (φ (x⁻¹ * g * x) : Y) = (φ x : Y)⁻¹ * φ g * φ x := by
    rw [map_mul, map_mul, map_inv]
    rfl
  have e1 : ((x⁻¹ * g * x : stabilizer X a) : X) • b = b ↔ (g : X) • (x : X) • b = (x : X) • b := by
    rw [← inv_smul_eq_iff (g := (x : X)), smul_smul, smul_smul]
    rfl
  have e2 : (φ (x⁻¹ * g * x) : Y) • b' = b' ↔ (φ g : Y) • (φ x : Y) • b' = (φ x : Y) • b' := by
    rw [← inv_smul_eq_iff (g := (φ x : Y)), smul_smul, smul_smul, hφg]
  refine ⟨e1.symm.trans (h1.trans e2), fun hgb => ?_⟩
  have h3 : j ((φ x : Y)⁻¹ * φ g * φ x) = p * i ((x : X)⁻¹ * g * x) * p⁻¹ := hφg ▸ h2 (e1.2 hgb)
  rw [map_mul, map_mul, map_inv, map_mul, map_mul, map_inv, ← eq_mul_inv_iff_mul_eq,
    inv_mul_eq_iff_eq_mul] at h3
  rw [h3]
  group

/-- **A vertex with two exchanged edges.** The group of the edges is free abelian of rank two and
does not commute with the exchange `k`; the element `p` carries it onto the group of the matched
edge and `k` to an exchange `k'`, up to an element that commutes with this group. -/
theorem IsDartMatching.exists_respectsMatching_of_exchange (h : IsDartMatching i j T T' r)
    (hi : Injective i) (hj : Injective j) {a b : V} {a' b' : V'} {p : P}
    (hp : r (a, b) (a', b') p) {k : X} {k' : Y} (hk : k • a = a) (hk' : k' • a' = a')
    (hkb : k • b ≠ b) (hkb' : k' • b' ≠ b') (hb : ∀ c, T.Adj a c → c = b ∨ c = k • b)
    (hab : ∀ x : X, x • a = a → x • b = b ∨ x • b = k • b)
    (hab' : ∀ y : Y, y • a' = a' → y • b' = b' ∨ y • b' = k' • b')
    (himage : ∀ z : P, (∃ x : X, x • a = a ∧ x • b = b ∧ p * i x * p⁻¹ = z) ↔
      ∃ y : Y, y • a' = a' ∧ y • b' = b' ∧ j y = z)
    (hcomm : ∀ x : X, x • a = a → x • b = b →
      Commute ((j k')⁻¹ * (p * i k * p⁻¹)) (p * i x * p⁻¹))
    (e : (stabilizer X b).subgroupOf (stabilizer X a) ≃* Multiplicative (ℤ × ℤ))
    (hne : ∃ x : X, x • a = a ∧ x • b = b ∧ x * k ≠ k * x)
    (htf : ∀ x : X, IsOfFinOrder x → x = 1) (htf' : ∀ y : Y, IsOfFinOrder y → y = 1) :
    ∃ φ : stabilizer X a ≃* stabilizer Y a', RespectsMatching i j T r φ := by
  let A := (stabilizer X b).subgroupOf (stabilizer X a)
  let B := (stabilizer Y b').subgroupOf (stabilizer Y a')
  let f : A →* P :=
    (MulAut.conj p).toMonoidHom.comp (i.comp ((stabilizer X a).subtype.comp A.subtype))
  let g : B →* P := j.comp ((stabilizer Y a').subtype.comp B.subtype)
  have hf : Injective f := (MulAut.conj p).injective.comp
    (hi.comp (Subtype.val_injective.comp Subtype.val_injective))
  have hg : Injective g := hj.comp (Subtype.val_injective.comp Subtype.val_injective)
  have hr : f.range = g.range := by
    ext z
    refine ⟨?_, ?_⟩
    · rintro ⟨x, rfl⟩
      obtain ⟨y, h1, h2, h3⟩ := (himage _).1 ⟨x, x.1.2, x.2, rfl⟩
      exact ⟨⟨⟨y, h1⟩, h2⟩, h3⟩
    · rintro ⟨y, rfl⟩
      obtain ⟨x, h1, h2, h3⟩ := (himage _).2 ⟨y, y.1.2, y.2, rfl⟩
      exact ⟨⟨⟨x, h1⟩, h2⟩, h3⟩
  let c : A ≃* B := (MonoidHom.ofInjective hf).trans
    ((MulEquiv.subgroupCongr hr).trans (MonoidHom.ofInjective hg).symm)
  have hc : ∀ t, g (c t) = f t := fun t =>
    MonoidHom.apply_ofInjective_symm hg ⟨f t, hr ▸ ⟨t, rfl⟩⟩
  obtain ⟨x, hxa, hxb, hxk⟩ := hne
  have hq : ∀ t ∈ B, Commute ((j k')⁻¹ * (p * i k * p⁻¹))
      (j.comp (stabilizer Y a').subtype t) := fun t ht => by
    obtain ⟨x, h1, h2, h3⟩ := (himage (j t)).2 ⟨t, t.2, ht, rfl⟩
    exact h3 ▸ hcomm x h1 h2
  have htf₀ : ∀ x : stabilizer X a, IsOfFinOrder x → x = 1 := fun x hx =>
    Subtype.ext (htf x ((stabilizer X a).subtype.isOfFinOrder hx))
  have htf₁ : ∀ y : stabilizer Y a', IsOfFinOrder y → y = 1 := fun y hy =>
    Subtype.ext (htf' y ((stabilizer Y a').subtype.isOfFinOrder hy))
  obtain ⟨φ, hφ⟩ := exists_mulEquiv_of_conj (i.comp (stabilizer X a).subtype)
    (j := j.comp (stabilizer Y a').subtype) (hj.comp Subtype.val_injective)
    (index_subgroupOf_eq_two hk hkb hab) (index_subgroupOf_eq_two hk' hkb' hab') c hc (k := ⟨k, hk⟩)
    (k' := ⟨k', hk'⟩) (q := (j k')⁻¹ * (p * i k * p⁻¹)) hkb' (mul_inv_cancel_left _ _).symm
    hq e ⟨⟨x, hxa⟩, hxb, fun h => hxk (congrArg Subtype.val h)⟩ htf₀ htf₁
  refine ⟨φ, h.respectsMatching_of_orbits φ fun d hd => ?_⟩
  have hgood : ∀ g : stabilizer X a,
      ((g : X) • b = b ↔ (φ g : Y) • b' = b') ∧ ((g : X) • b = b → j (φ g) = p * i g * p⁻¹) :=
    fun g => by
    refine ⟨⟨fun hg => ?_, fun hg => ?_⟩, fun hg => ?_⟩
    · exact (congrArg (fun y : stabilizer Y a' => (y : Y) • b') (hφ ⟨g, hg⟩)).trans (c ⟨g, hg⟩).2
    · have h1 : g = c.symm ⟨φ g, hg⟩ := φ.injective (by rw [hφ, c.apply_symm_apply])
      rw [h1]
      exact (c.symm ⟨φ g, hg⟩).2
    · exact (congrArg (fun y : stabilizer Y a' => j y) (hφ ⟨g, hg⟩)).trans (hc ⟨g, hg⟩)
  rcases hb d hd with rfl | rfl
  · exact ⟨1, d, one_smul _ _, b', p, hp, hgood⟩
  · exact ⟨⟨k, hk⟩, b, rfl, b', p, hp, hgood⟩

end UniversalPairing
