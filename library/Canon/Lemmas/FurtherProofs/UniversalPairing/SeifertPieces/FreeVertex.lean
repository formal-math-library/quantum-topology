/-
Isomorphisms of matched Seifert vertices with the same invariants.
-/
import Canon.Lemmas.LowDimensionalTopology.SeifertBordered.SmallBoundary
import Canon.Lemmas.FurtherProofs.UniversalPairing.SeifertPieces.VertexGraph

/-!
# Matched Seifert vertices with the same invariants

Let two Seifert vertices be matched in a common completion, and let both groups be identified with
bordered Seifert groups with the same invariants.  If the matching respects the orientations on one
boundary torus, then the groups have an isomorphism that respects the matching.

## Main definitions

* `UniversalPairing.IsPositiveBasis`: the positive bases of a boundary torus.
* `UniversalPairing.HasSeifertChart`: the invariants of a vertex, seen from a basis of one torus.

## Main results

* `UniversalPairing.IsPositiveBasis.sign_eq`: the orientation of a torus.
* `UniversalPairing.IsVertexMatching.exists_respectsMatching_of_eq`: the isomorphism.
-/

open Function MulAction LowDimensionalTopology.SeifertBordered

namespace UniversalPairing

variable {X Y : Type} {V V' : Type*} [Group X] [Group Y] [MulAction X V] [MulAction Y V']
  {j : Y →* permLimit X} {T : SimpleGraph V} {T' : SimpleGraph V'} {S : Set V} {S' : Set V'}
  {N : V → V' → permLimit X → Prop} {ε ε' : Bool} {g g' r r' n n' : ℕ} {α : Fin r → ℕ}
  {α' : Fin r' → ℕ} {β : Fin r → ℤ} {β' : Fin r' → ℤ} {v : V} {v' : V'} {a : Fin n → V}
  {a' : Fin n' → V'} {p q : permLimit X}

/-- Two elements of a boundary torus are a positive basis with respect to the boundary circle and
the fibre. -/
def IsPositiveBasis (l : Fin n) (t₁ t₂ : BorderedGroup ε g n α β) : Prop :=
  ∃ a₁ b₁ a₂ b₂ : ℤ, t₁ = periph l ^ a₁ * fibre ^ b₁ ∧ t₂ = periph l ^ a₂ * fibre ^ b₂ ∧
    a₁ * b₂ - a₂ * b₁ = 1

/-- A positive basis generates the boundary torus. -/
theorem IsPositiveBasis.exists_zpow {l : Fin n} {t₁ t₂ x : BorderedGroup ε g n α β}
    (h : IsPositiveBasis l t₁ t₂) (hx : x ∈ peripheralSubgroup l) :
    ∃ u v : ℤ, x = t₁ ^ u * t₂ ^ v := by
  obtain ⟨a₁, b₁, a₂, b₂, rfl, rfl, hdet⟩ := h
  obtain ⟨p, q, rfl⟩ := mem_peripheralSubgroup.1 hx
  have hc := commute_periph_fibre (ε := ε) (g := g) (α := α) (β := β) l
  refine ⟨p * b₂ - q * a₂, q * a₁ - p * b₁, ?_⟩
  rw [(hc.zpow_zpow _ _).mul_zpow, (hc.zpow_zpow _ _).mul_zpow, ← zpow_mul, ← zpow_mul, ← zpow_mul,
    ← zpow_mul, (hc.zpow_zpow _ _).symm.mul_mul_mul_comm, ← zpow_add, ← zpow_add]
  congr 2
  · linear_combination (-p) * hdet
  · linear_combination (-q) * hdet

theorem IsPositiveBasis.mem {l : Fin n} {t₁ t₂ : BorderedGroup ε g n α β}
    (h : IsPositiveBasis l t₁ t₂) : t₁ ∈ peripheralSubgroup l ∧ t₂ ∈ peripheralSubgroup l := by
  obtain ⟨a₁, b₁, a₂, b₂, rfl, rfl, -⟩ := h
  exact ⟨mem_peripheralSubgroup.2 ⟨_, _, rfl⟩, mem_peripheralSubgroup.2 ⟨_, _, rfl⟩⟩

/-- **The orientation of a torus**: if an element carries a positive basis of one boundary torus to
a positive basis of another one, then it takes the fibre and the boundary circle to the fibre and
the boundary circle with the same sign. -/
theorem IsPositiveBasis.sign_eq {P : Type*} [Group P] {i : BorderedGroup ε g n α β →* P}
    {j : BorderedGroup ε' g' n' α' β' →* P} {q : P} (hj : Injective j) (hL' : IsLarge ε' g' n' α')
    {l : Fin n} {m : Fin n'} {t₁ t₂ : BorderedGroup ε g n α β}
    {t₁' t₂' : BorderedGroup ε' g' n' α' β'} (ht : IsPositiveBasis l t₁ t₂)
    (ht' : IsPositiveBasis m t₁' t₂') (h₁ : j t₁' = q * i t₁ * q⁻¹) (h₂ : j t₂' = q * i t₂ * q⁻¹)
    {s u : ℤˣ} {c : ℤ} (hs : j (fibre ^ (s : ℤ)) = q * i fibre * q⁻¹)
    (hu : j (periph m ^ (u : ℤ) * fibre ^ c) = q * i (periph l) * q⁻¹) : s = u := by
  obtain ⟨a₁, b₁, a₂, b₂, rfl, rfl, hdet⟩ := ht
  obtain ⟨a₁', b₁', a₂', b₂', rfl, rfl, hdet'⟩ := ht'
  have hc : Commute (periph m : BorderedGroup ε' g' n' α' β') fibre := commute_periph_fibre m
  have key : ∀ {a b a' b' : ℤ}, j (periph m ^ a' * fibre ^ b') =
      q * i (periph l ^ a * fibre ^ b) * q⁻¹ → a' = u * a ∧ b' = c * a + s * b :=
    fun {a b a' b'} h => by
    have h1 : (periph m ^ a' * fibre ^ b' : BorderedGroup ε' g' n' α' β') =
        (periph m ^ (u : ℤ) * fibre ^ c) ^ a * (fibre ^ (s : ℤ)) ^ b := by
      refine hj (h.trans ?_)
      rw [map_mul, map_mul, map_zpow, map_zpow, map_zpow j (_ * _), hu,
        map_zpow j (_ ^ (s : ℤ)), hs, conj_zpow, conj_zpow, conj_mul]
    rw [(hc.zpow_zpow _ _).mul_zpow, ← zpow_mul, ← zpow_mul, ← zpow_mul, mul_assoc,
      ← zpow_add] at h1
    have h2 := periph_fibre_zpow_eq_one (fun i => (zero_lt_two.trans_le (hL'.two_le i)).ne')
      (.inr hL') (j := m) (p := a' - u * a) (q := b' - (c * a + s * b)) (by
        rw [zpow_sub, zpow_sub, (hc.zpow_zpow _ b').inv_left.mul_mul_mul_comm, ← mul_inv_rev,
          ← (hc.zpow_zpow (u * a) (c * a + s * b)).eq, h1, mul_inv_cancel])
    exact ⟨sub_eq_zero.1 h2.1, sub_eq_zero.1 h2.2⟩
  obtain ⟨rfl, rfl⟩ := key h₁
  obtain ⟨rfl, rfl⟩ := key h₂
  have h3 : (u : ℤ) * s = 1 := by linear_combination hdet' - u * s * hdet
  have h4 : u * s = 1 := Units.ext h3
  rw [eq_comm, ← mul_inv_eq_one, Int.units_inv_eq_self, h4]

variable (ε g α β) in
/-- **The invariants of a Seifert vertex**, seen from one torus: the vertex has a chart with base
`(ε, g)` and exceptional fibres `(α, β)`, in which `t` is the fibre and `u` is the circle of one
boundary torus, up to the direction and to a twist. -/
def HasSeifertChart (T : SimpleGraph V) (v : V) (t u : X) : Prop :=
  ∃ (n : ℕ) (e : stabilizer X v ≃* BorderedGroup ε g n α β) (a : Fin n → V),
    IsSeifertChart T v e a ∧ ∃ (l : Fin n) (s : ℤˣ) (k : ℤ), (e.symm (fibre ^ (s : ℤ)) : X) = t ∧
      (e.symm (periph l ^ (s : ℤ) * fibre ^ k) : X) = u

/-- The circle and the fibre, with the same direction, are a positive basis. -/
theorem isPositiveBasis_periph_fibre (l : Fin n) (s : ℤˣ) (k : ℤ) :
    IsPositiveBasis l (periph l ^ (s : ℤ) * fibre ^ k : BorderedGroup ε g n α β)
      (fibre ^ (s : ℤ)) :=
  ⟨s, k, 0, s, rfl, by simp, by simp⟩

variable (h : IsVertexMatching j T T' S S' N)
  (hd : IsDartMatching (toPermLimit X) j T T' (MatchesDarts j T T' N))
  (hadj : ∀ (x : X) {a b : V}, T.Adj a b → T.Adj (x • a) (x • b))
  (hadj' : ∀ (y : Y) {a b : V'}, T'.Adj a b → T'.Adj (y • a) (y • b))
include h hd hadj hadj'

/-- **Matched Seifert vertices with the same invariants**: the groups have an isomorphism that
respects the matching, if a matching element carries a positive basis of one boundary torus to a
positive basis of another one. -/
theorem IsVertexMatching.exists_respectsMatching_of_eq (hj : IsCompletionMap j) (hj' : Injective j)
    (hex : ∀ d : V × V, T.Adj d.1 d.2 → ∃ d' p, MatchesDarts j T T' N d d' p)
    (hex' : ∀ d' : V' × V', T'.Adj d'.1 d'.2 → ∃ d p, MatchesDarts j T T' N d d' p)
    {e : stabilizer X v ≃* BorderedGroup ε g n α β}
    {e' : stabilizer Y v' ≃* BorderedGroup ε g n' α β} (hL' : IsLarge ε g n' α) (hv : v ∈ S)
    (hq : N v v' q) (ha : IsSeifertChart T v e a) (ha' : IsSeifertChart T' v' e' a')
    (hp : SeesLargePrimes X T v) (hp' : SeesLargePrimes Y T' v')
    {l : Fin n} {m : Fin n'} {t₁ t₂ : BorderedGroup ε g n α β} {t₁' t₂' : BorderedGroup ε g n' α β}
    (ht : IsPositiveBasis l t₁ t₂) (ht' : IsPositiveBasis m t₁' t₂')
    (h₁ : chartHom j e' t₁' = q * chartHom (toPermLimit X) e t₁ * q⁻¹)
    (h₂ : chartHom j e' t₂' = q * chartHom (toPermLimit X) e t₂ * q⁻¹) :
    ∃ φ : stabilizer X v ≃* stabilizer Y v',
      RespectsMatching (toPermLimit X) j T (MatchesDarts j T T' N) φ := by
  obtain ⟨σ, p, hσ⟩ := h.exists_equiv_tori hadj hadj' hex hex' hv hq ha ha'
  obtain ⟨s, u, c, hR, hs⟩ := h.exists_isHonestGraph hj hj' hL' hv hq ha ha' hp hp' hσ
  -- the given torus is carried to the given one
  have hmap : ∀ i k : ℤ, chartHom j e' (t₁' ^ i * t₂' ^ k) =
      q * chartHom (toPermLimit X) e (t₁ ^ i * t₂ ^ k) * q⁻¹ := fun i k => by
    rw [map_mul, map_mul, map_zpow, map_zpow, map_zpow (chartHom (toPermLimit X) e),
      map_zpow (chartHom (toPermLimit X) e), h₁, h₂, conj_zpow, conj_zpow, conj_mul]
  have hcar : CarriesStabilizer (toPermLimit X) j (v, a l) (v', a' m) q := by
    refine ⟨fun {x} hx => ?_, fun {y} hy => ?_⟩
    · obtain ⟨i, k, hik⟩ := ht.exists_zpow ((ha.smul_eq_iff l ⟨x, congrArg Prod.fst hx⟩).1
        (congrArg Prod.snd hx))
      refine ⟨e'.symm (t₁' ^ i * t₂' ^ k), Prod.ext (e'.symm _).2 ((ha'.smul_eq_iff m _).2 ?_),
        (hmap i k).trans ?_⟩
      · rw [e'.apply_symm_apply]
        exact mul_mem (zpow_mem ht'.mem.1 i) (zpow_mem ht'.mem.2 k)
      · change q * toPermLimit X (e.symm (t₁ ^ i * t₂ ^ k)) * q⁻¹ = _
        rw [← hik, e.symm_apply_apply]
    · obtain ⟨i, k, hik⟩ := ht'.exists_zpow ((ha'.smul_eq_iff m ⟨y, congrArg Prod.fst hy⟩).1
        (congrArg Prod.snd hy))
      refine ⟨e.symm (t₁ ^ i * t₂ ^ k), Prod.ext (e.symm _).2 ((ha.smul_eq_iff l _).2 ?_),
        Eq.trans ?_ (hmap i k)⟩
      · rw [e.apply_symm_apply]
        exact mul_mem (zpow_mem ht.mem.1 i) (zpow_mem ht.mem.2 k)
      · change _ = j (e'.symm (t₁' ^ i * t₂' ^ k))
        rw [← hik, e'.symm_apply_apply]
  obtain ⟨y, hy, h1⟩ := h.separates_right ((h.mem_iff hq).1 hv) (a' (σ l)) (a' m) (ha'.adj _)
    (ha'.adj _) _ (h.mem_right ((h.mem_iff hq).1 hv) (hσ l).2.2.1 hq)
    ((hσ l).2.2.2.2.symm.trans hcar)
  have hyv : y • v' = v' := congrArg Prod.fst hy
  obtain rfl := ha'.eq_of_smul_eq (σ l) m ⟨y, hyv⟩ (congrArg Prod.snd hy)
  have key : ∀ x ∈ peripheralSubgroup l, p l * chartHom (toPermLimit X) e x * (p l)⁻¹ =
      q * chartHom (toPermLimit X) e x * q⁻¹ := fun x hx => by
    obtain ⟨z, hz, h2⟩ := (hσ l).2.2.2.2.exists_right (x := (e.symm x : X)) (Prod.ext (e.symm x).2
      ((ha.smul_eq_iff l _).2 (by rwa [e.apply_symm_apply])))
    have h3 := commute_of_mem_peripheralSubgroup
      ((ha'.smul_eq_iff (σ l) ⟨y, hyv⟩).1 (congrArg Prod.snd hy))
      ((ha'.smul_eq_iff (σ l) ⟨z, congrArg Prod.fst hz⟩).1 (congrArg Prod.snd hz))
    have h4 : y * z = z * y := congrArg Subtype.val (e'.injective
      (((map_mul e' _ _).trans h3.eq).trans (map_mul e' _ _).symm))
    have h5 := h1 z hz
    rw [h4, mul_inv_cancel_right, h2] at h5
    change p l * toPermLimit X (e.symm x) * (p l)⁻¹ = q * toPermLimit X (e.symm x) * q⁻¹
    rw [← h5]
    group
  obtain ⟨φ, hφ⟩ := hR.exists_respectsTori_of_eq hL'.crosscap
    (fun i => (zero_lt_two.trans_le (hL'.two_le i)).ne') (j := l) (ht.sign_eq
      (hj'.comp (Subtype.val_injective.comp e'.symm.injective)) hL' ht' h₁ h₂
      ((hs l).1.trans (key _ (Subgroup.subset_closure (.inr rfl))))
      ((hs l).2.trans (key _ (Subgroup.subset_closure (.inl rfl))))).symm
  exact ⟨_, h.respectsMatching_of_respectsTori hd hadj hadj' hj' ha hσ hs hφ⟩

/-- **Matched Seifert vertices with the same invariants**, seen from elements of one torus of each
that correspond. -/
theorem IsVertexMatching.exists_respectsMatching_of_hasSeifertChart (hj : IsCompletionMap j)
    (hj' : Injective j)
    (hex : ∀ d : V × V, T.Adj d.1 d.2 → ∃ d' p, MatchesDarts j T T' N d d' p)
    (hex' : ∀ d' : V' × V', T'.Adj d'.1 d'.2 → ∃ d p, MatchesDarts j T T' N d d' p)
    {e' : stabilizer Y v' ≃* BorderedGroup ε g n' α β} (hL' : IsLarge ε g n' α) (hv : v ∈ S)
    (hq : N v v' q) (ha' : IsSeifertChart T' v' e' a') (hp : SeesLargePrimes X T v)
    (hp' : SeesLargePrimes Y T' v') {t u : X} (hX : HasSeifertChart ε g α β T v t u) {m : Fin n'}
    {s : ℤˣ} {k : ℤ} (ht : j (e'.symm (fibre ^ (s : ℤ))) = q * toPermLimit X t * q⁻¹)
    (hu : j (e'.symm (periph m ^ (s : ℤ) * fibre ^ k)) = q * toPermLimit X u * q⁻¹) :
    ∃ φ : stabilizer X v ≃* stabilizer Y v',
      RespectsMatching (toPermLimit X) j T (MatchesDarts j T T' N) φ := by
  obtain ⟨n, e, a, ha, l, s', k', rfl, rfl⟩ := hX
  exact h.exists_respectsMatching_of_eq hd hadj hadj' hj hj' hex hex' hL' hv hq ha ha' hp hp'
    (isPositiveBasis_periph_fibre l s' k') (isPositiveBasis_periph_fibre m s k) hu ht

end UniversalPairing
