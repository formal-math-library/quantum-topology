import Canon.Lemmas.GroupTheory.TreeAction.FiniteQuotient
import Mathlib.Order.Filter.Finite
import Mathlib.GroupTheory.ResiduallyFinite

/-!
# Hempel's criterion for residual finiteness

Let a group act on a tree without inversions, with finitely many orbits of vertices. Suppose
that for every vertex and most exponents `n`, in the sense of a filter, its stabiliser has a
normal subgroup of finite index that meets each edge stabiliser in the `n`-th powers and keeps
finitely many given elements out of itself and out of its products with edge stabilisers. Then the
group is residually finite.
For the torus decomposition of a 3-manifold this is the gluing argument of Hempel.

## Main result

* `TreeAction.residuallyFinite_of_eventually`
-/

open MulAction SimpleGraph

namespace TreeAction

variable {G V : Type*} [Group G] [MulAction G V] {T : SimpleGraph V}

/-- A group acting on a tree whose vertex stabilisers have compatible quotients for most exponents
is residually finite. -/
theorem residuallyFinite_of_eventually {l : Filter ℕ} [l.NeBot] (hT : T.IsTree)
    (hadj : ∀ (g : G) {a b}, T.Adj a b → T.Adj (g • a) (g • b))
    (hinv : ∀ (g : G) a b, T.Adj a b → g • a = b → g • b ≠ a)
    [Finite (orbitRel.Quotient G V)]
    (hloc : ∀ v, ∀ (S : Finset G) (P : Finset (V × G)),
      (∀ s ∈ S, s ≠ 1 ∧ s • v = v) →
      (∀ q ∈ P, T.Adj v q.1 ∧ q.2 • v = v ∧ q.2 • q.1 ≠ q.1) →
      ∀ᶠ n in l, ∃ K : Subgroup G, (∀ x ∈ K, x • v = v) ∧
        (∀ g : G, g • v = v → ∀ x ∈ K, g * x * g⁻¹ ∈ K) ∧
        (K.subgroupOf (stabilizer G v)).FiniteIndex ∧
        (∀ w, T.Adj v w → ∀ x : G, x ∈ K ∧ x • w = w ↔ ∃ y : G, y • v = v ∧ y • w = w ∧ y ^ n = x) ∧
        (∀ s ∈ S, s ∉ K) ∧ ∀ q ∈ P, ∀ k ∈ K, k • q.1 ≠ q.2 • q.1) :
    Group.ResiduallyFinite G := by
  classical
  refine Group.residuallyFinite_iff_exists_finiteIndex.2 fun g hg => ?_
  suffices ∃ N : Subgroup G, N.Normal ∧ N.FiniteIndex ∧ g ∉ N from
    this.elim fun N ⟨_, h₁, h₂⟩ => ⟨N, h₁, h₂⟩
  obtain ⟨r⟩ := hT.connected.nonempty
  obtain ⟨p, hp, -⟩ := hT.existsUnique_path r (g • r)
  let Ω := orbitRel.Quotient G V
  have := Fintype.ofFinite Ω
  -- translations from the chosen vertex of each orbit
  have hex : ∀ v, ∃ a : G, a • (Quotient.mk'' v : Ω).out = v := fun v => by
    obtain ⟨a, ha⟩ := orbitRel_apply.1 (Quotient.mk_out (s := orbitRel G V) v)
    exact ⟨a⁻¹, inv_smul_eq_iff.2 ha.symm⟩
  choose γ hγ using hex
  have hclass : ∀ (a : G) v, (Quotient.mk'' (a • v) : Ω) = Quotient.mk'' v := fun a v =>
    Quotient.sound' (orbitRel_apply.2 (mem_orbit v a))
  have hγ' : ∀ v, (γ v)⁻¹ • v = (Quotient.mk'' v : Ω).out := fun v =>
    inv_smul_eq_iff.2 (hγ v).symm
  -- turns of the path inside one orbit of a stabiliser
  let turn : ℕ → G := fun i =>
    if h : ∃ s : G, s • p.getVert (i + 1) = p.getVert (i + 1) ∧
      s • p.getVert i = p.getVert (i + 2) then h.choose else 1
  let S : Ω → Finset G := fun ω =>
    if p.length = 0 ∧ Quotient.mk'' r = ω then {(γ r)⁻¹ * g * γ r} else ∅
  let P : Ω → Finset (V × G) := fun ω =>
    ((Finset.range p.length).filter fun i => i + 2 ≤ p.length ∧
        Quotient.mk'' (p.getVert (i + 1)) = ω ∧ ∃ s : G, s • p.getVert (i + 1) = p.getVert (i + 1) ∧
          s • p.getVert i = p.getVert (i + 2)).image
      fun i => ((γ (p.getVert (i + 1)))⁻¹ • p.getVert i,
        (γ (p.getVert (i + 1)))⁻¹ * turn i * γ (p.getVert (i + 1)))
  have hS : ∀ ω : Ω, ∀ s ∈ S ω, s ≠ 1 ∧ s • ω.out = ω.out := by
    intro ω s hs
    simp only [S] at hs
    split_ifs at hs with h
    · obtain rfl := Finset.mem_singleton.1 hs
      have hgr : g • r = r := (Walk.eq_of_length_eq_zero h.1).symm
      exact ⟨fun e => hg (by simpa [mul_assoc] using congrArg (fun y => γ r * y * (γ r)⁻¹) e), by
        rw [← h.2, ← hγ', mul_smul, mul_smul, smul_inv_smul, hgr]⟩
    · exact absurd hs (Finset.notMem_empty s)
  have hP : ∀ ω : Ω, ∀ q ∈ P ω, T.Adj ω.out q.1 ∧ q.2 • ω.out = ω.out ∧ q.2 • q.1 ≠ q.1 := by
    intro ω q hq
    simp only [P, Finset.mem_image, Finset.mem_filter, Finset.mem_range] at hq
    obtain ⟨i, ⟨-, hi, rfl, hs⟩, rfl⟩ := hq
    have hturn : turn i • p.getVert (i + 1) = p.getVert (i + 1) ∧
        turn i • p.getVert i = p.getVert (i + 2) := by
      simp only [turn, dif_pos hs]
      exact hs.choose_spec
    refine ⟨?_, ?_, fun e => ?_⟩
    · rw [← hγ']
      exact hadj _ (p.adj_getVert_succ (by omega)).symm
    · rw [← hγ', mul_smul, mul_smul, smul_inv_smul, hturn.1]
    · rw [mul_smul, mul_smul, smul_inv_smul, hturn.2] at e
      have := hp.getVert_injOn (show i + 2 ≤ p.length from hi) (show i ≤ p.length by omega)
        (MulAction.injective _ e)
      omega
  obtain ⟨q, hq⟩ :=
    (Filter.eventually_all.2 fun ω : Ω => hloc ω.out (S ω) (P ω) (hS ω) (hP ω)).exists
  choose K₀ hK₀fix hK₀conj hK₀fin hK₀edge hK₀S hK₀P using fun ω : Ω =>
    hq ω
  let K : V → Subgroup G := fun v => (K₀ (Quotient.mk'' v)).map (MulAut.conj (γ v)).toMonoidHom
  have hmem : ∀ v x, x ∈ K v ↔ (γ v)⁻¹ * x * γ v ∈ K₀ (Quotient.mk'' v) := by
    intro v x
    constructor
    · rintro ⟨y, hy, rfl⟩
      simpa [mul_assoc] using hy
    · exact fun h => ⟨_, h, by simp [mul_assoc]⟩
  have hK : ∀ v, ∀ x ∈ K v, x • v = v := fun v x hx => by
    have := hK₀fix _ _ ((hmem v x).1 hx)
    rwa [mul_smul, mul_smul, hγ, inv_smul_eq_iff, hγ] at this
  have hconj : ∀ (a : G) v, ∀ x ∈ K v, a * x * a⁻¹ ∈ K (a • v) := by
    intro a v x hx
    rw [hmem] at hx ⊢
    rw [hclass]
    have hfix : ((γ (a • v))⁻¹ * a * γ v) • (Quotient.mk'' v : Ω).out =
        (Quotient.mk'' v : Ω).out := by
      rw [mul_smul, mul_smul, hγ, hγ', hclass]
    simpa [mul_assoc] using hK₀conj _ _ hfix _ hx
  have hedge : ∀ a b, T.Adj a b → ∀ x ∈ K a, x • b = b → x ∈ K b := by
    intro a b hab x hx hxb
    obtain ⟨y, hya, hyb, hyx⟩ := (hK₀edge _ ((γ a)⁻¹ • b) (hγ' a ▸ hadj _ hab)
      ((γ a)⁻¹ * x * γ a)).1 ⟨(hmem a x).1 hx, by rw [mul_smul, mul_smul, smul_inv_smul, hxb]⟩
    have hYa : (γ a * y * (γ a)⁻¹) • a = a := by rw [mul_smul, mul_smul, hγ', hya, hγ]
    have hYb : (γ a * y * (γ a)⁻¹) • b = b := by rw [mul_smul, mul_smul, hyb, smul_inv_smul]
    have hYx : (γ a * y * (γ a)⁻¹) ^ q = x := by rw [conj_pow, hyx]; simp [mul_assoc]
    refine (hmem b x).2 ((hK₀edge _ ((γ b)⁻¹ • a) (hγ' b ▸ hadj _ hab.symm)
      ((γ b)⁻¹ * x * γ b)).2 ⟨(γ b)⁻¹ * (γ a * y * (γ a)⁻¹) * γ b, ?_, ?_, ?_⟩).1
    · rw [← hγ', mul_smul, mul_smul, smul_inv_smul, hYb]
    · rw [mul_smul, mul_smul, smul_inv_smul, hYa]
    · have := conj_pow (a := (γ b)⁻¹) (b := γ a * y * (γ a)⁻¹) (i := q)
      rw [inv_inv] at this
      rw [this, hYx]
  let idx : Ω → ℕ := fun ω => ((K₀ ω).subgroupOf (stabilizer G ω.out)).index
  have hM : ∏ ω, idx ω ≠ 0 := Finset.prod_ne_zero_iff.2 fun ω _ => (hK₀fin ω).index_ne_zero
  have hindex : ∀ v, ((K v).subgroupOf (stabilizer G v)).index ∣ ∏ ω, idx ω := by
    intro v
    refine dvd_trans (dvd_of_eq ?_) (Finset.dvd_prod_of_mem idx (Finset.mem_univ (Quotient.mk'' v)))
    have hst : stabilizer G v =
        (stabilizer G (Quotient.mk'' v : Ω).out).map (MulAut.conj (γ v)).toMonoidHom := by
      conv_lhs => rw [← hγ v]
      exact stabilizer_smul_eq_stabilizer_map_conj _ _
    change (K v).relIndex (stabilizer G v) = (K₀ _).relIndex _
    rw [hst]
    exact Subgroup.relIndex_map_map_of_injective _ _ (MulAut.conj (γ v)).injective
  refine exists_normal_finiteIndex_notMem hT hadj hinv hK hconj hedge hM hindex p
    (fun h0 hgK => ?_) fun i hi k hk he => ?_
  · exact hK₀S (Quotient.mk'' r) _ (by simp [S, h0]) ((hmem r g).1 hgK)
  · set v := p.getVert (i + 1)
    have hs : ∃ s : G, s • v = v ∧ s • p.getVert i = p.getVert (i + 2) := ⟨k, hK v k hk, he⟩
    have hturn : turn i • p.getVert i = p.getVert (i + 2) := by
      simp only [turn]
      rw [dif_pos hs]
      exact hs.choose_spec.2
    have hq' : ((γ v)⁻¹ • p.getVert i, (γ v)⁻¹ * turn i * γ v) ∈ P (Quotient.mk'' v) :=
      Finset.mem_image.2 ⟨i, Finset.mem_filter.2
        ⟨Finset.mem_range.2 (by omega), hi, rfl, hs⟩, rfl⟩
    refine hK₀P _ _ hq' _ ((hmem v k).1 hk) ?_
    simp only [mul_smul, smul_inv_smul, he, hturn]

end TreeAction
