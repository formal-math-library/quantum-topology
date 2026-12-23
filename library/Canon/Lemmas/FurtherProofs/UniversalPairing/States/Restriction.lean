/-
Sums over maps of marked sets with a given restriction to a part that the boundary determines.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.States.Completion
import Canon.Lemmas.FurtherProofs.UniversalPairing.States.WeightedCount

/-!
# From the boundary to the part that it determines

Let groups `L i` be mapped to `X` and `Y`, and marked points to sets `W` and `V` with actions of `X`
and `Y`, and let functions on the maps of `W` and of `V` to finite marked sets be given, which are
natural in the finite set.  Suppose that their sums over all extensions of data on the boundary
agree.  Then so do the sums over those extensions which have a property that is preserved by all
completion maps over the boundary.

For two manifolds with boundary `S`, whose groups have the same completion over the groups of `S`,
such a property is the restriction to a part of the manifolds whose group in the completion is
determined by the groups of `S`.

The proof averages over the surjections to one deep finite quotient.

## Main definitions

* `UniversalPairing.compData`: the composition of two extensions.

## Main results

* `UniversalPairing.finsum_markedExtensions_inter_eq`: the statement above.
-/

open Function Filter

namespace UniversalPairing

section Compose

variable {ι Y V Z U G E : Type*} [Group Y] [Group Z] [Group G]

/-- The composition of homomorphisms with elements of the groups and with maps of sets. -/
def compData (x : (Z →* G) × (ι → G) × (U → E)) (f : (Y →* Z) × (ι → Z) × (V → U)) :
    (Y →* G) × (ι → G) × (V → E) :=
  (x.1.comp f.1, fun i => x.1 (f.2.1 i) * x.2.1 i, x.2.2 ∘ f.2.2)

theorem compData_assoc {Y' V' : Type*} [Group Y'] (x : (Z →* G) × (ι → G) × (U → E))
    (f : (Y →* Z) × (ι → Z) × (V → U)) (g : (Y' →* Y) × (ι → Y) × (V' → V)) :
    compData (compData x f) g = compData x (compData f g) := by
  refine Prod.ext rfl (Prod.ext (funext fun i => ?_) rfl)
  simp only [compData, MonoidHom.comp_apply, map_mul, mul_assoc]

theorem compData_injective {f : (Y →* Z) × (ι → Z) × (V → U)} (h₁ : Surjective f.1)
    (h₂ : Surjective f.2.2) :
    Injective fun x : (Z →* G) × (ι → G) × (U → E) => compData x f := fun x y h => by
  have h1 : x.1 = y.1 := (MonoidHom.cancel_right h₁).1 (congrArg Prod.fst h)
  have h2 : ∀ i, x.1 (f.2.1 i) * x.2.1 i = y.1 (f.2.1 i) * y.2.1 i :=
    congrFun (congrArg (fun z => z.2.1) h)
  refine Prod.ext h1 (Prod.ext (funext fun i => mul_left_cancel (a := x.1 (f.2.1 i)) ?_) ?_)
  · rw [h2, h1]
  · exact h₂.injective_comp_right (congrArg (fun z => z.2.2) h)

/-- An equivariant map to a small finite group and set factors through a quotient. -/
theorem exists_compData_eq {X W : Type*} [Group X] [MulAction X W] [MulAction Y V] [MulAction G E]
    [Finite G] {l : ℕ} (hl : Nat.card G ≤ l) {f : QuotientData ι X W Y V l} (h₁ : Surjective f.1)
    (hker : f.1.ker = permKernel Y l)
    (h₂ : ∀ v v', f.2.2 v = f.2.2 v' → ∃ y ∈ permKernel Y l, y • v' = v) (h₃ : Surjective f.2.2)
    {g : (Y →* G) × (ι → G) × (V → E)} (hg : ∀ y v, g.2.2 (y • v) = g.1 y • g.2.2 v) :
    ∃ x, compData x f = g := by
  have hle : f.1.ker ≤ g.1.ker := hker ▸ permKernel_le_ker hl g.1
  let θ := f.1.liftOfSurjective h₁ ⟨g.1, hle⟩
  refine ⟨(θ, fun i => (θ (f.2.1 i))⁻¹ * g.2.1 i, g.2.2 ∘ surjInv h₃), Prod.ext
    (MonoidHom.ext fun y =>
      MonoidHom.liftOfRightInverse_comp_apply _ _ (rightInverse_surjInv h₁) ⟨g.1, hle⟩ y)
    (Prod.ext (funext fun i => mul_inv_cancel_left _ _) (funext fun v => ?_))⟩
  obtain ⟨y, hy, h⟩ := h₂ (surjInv h₃ (f.2.2 v)) v (surjInv_eq h₃ _)
  change g.2.2 (surjInv h₃ (f.2.2 v)) = _
  rw [← h, hg, MonoidHom.mem_ker.1 (permKernel_le_ker hl g.1 hy), one_smul]

theorem reduce_eq_compData {X W : Type*} [Group X] [MulAction X W] {l k : ℕ} (h : l ≤ k)
    (f : QuotientData ι X W Y V k) :
    f.reduce h = compData (permMap X h, 1, OrbitQuotient.map (permKernel_antitone h)) f :=
  Prod.ext rfl (Prod.ext (funext fun _ => (mul_one _).symm) rfl)

variable {O Q C : Type*} {L M : ι → Type*} [∀ i, Group (L i)] [MulAction Y V] [MulAction Z U]
  [MulAction G E]

/-- The composition with a surjective extension is an extension exactly when the map itself is. -/
theorem compData_mem_iff {B : Marking O Q C Y V} {b : ∀ i, L i →* Y} {n : ∀ i, M i → V}
    {D : Marking O Q C Z U} {s : ∀ i, L i →* Z} {ν : ∀ i, M i → U} {D' : Marking O Q C G E}
    {σ : ∀ i, L i →* G} {μ : ∀ i, M i → E} {f : (Y →* Z) × (ι → Z) × (V → U)}
    (hf : f ∈ MarkedExtensions B b n D s ν) (h₁ : Surjective f.1) (h₂ : Surjective f.2.2)
    {x : (Z →* G) × (ι → G) × (U → E)} :
    compData x f ∈ MarkedExtensions B b n D' σ μ ↔ x ∈ MarkedExtensions D s ν D' σ μ := by
  constructor
  · intro h
    have hsmul : ∀ z u, x.2.2 (z • u) = x.1 z • x.2.2 u := fun z u => by
      obtain ⟨y, rfl⟩ := h₁ z
      obtain ⟨v, rfl⟩ := h₂ u
      rw [← hf.map_smul]
      exact h.map_smul y v
    refine ⟨⟨hsmul, fun o u => ?_, fun q u => ?_, fun u => ?_⟩, fun i c => ?_, fun i t => ?_⟩
    · obtain ⟨v, rfl⟩ := h₂ u
      rw [← hf.map_op]
      exact h.map_op o v
    · obtain ⟨v, rfl⟩ := h₂ u
      rw [← hf.map_val]
      exact h.map_val q v
    · obtain ⟨v, rfl⟩ := h₂ u
      rw [hf.map_col]
      exact h.map_col v
    · have := h.map_hom i c
      change x.1 (f.1 (b i c)) = x.1 (f.2.1 i) * x.2.1 i * σ i c *
        (x.1 (f.2.1 i) * x.2.1 i)⁻¹ at this
      rwa [hf.map_hom, map_mul, map_mul, map_inv, mul_inv_rev, ← mul_assoc, mul_left_inj,
        mul_assoc (x.1 (f.2.1 i)), mul_assoc (x.1 (f.2.1 i)), mul_right_inj] at this
    · have := h.map_mark i t
      change x.2.2 (f.2.2 (n i t)) = (x.1 (f.2.1 i) * x.2.1 i) • μ i t at this
      rwa [hf.map_mark, hsmul, mul_smul, smul_left_cancel_iff] at this
  · intro h
    refine ⟨h.toIsMarkedMap.comp hf.toIsMarkedMap, fun i c => ?_, fun i t => ?_⟩
    · change x.1 (f.1 (b i c)) = x.1 (f.2.1 i) * x.2.1 i * σ i c * (x.1 (f.2.1 i) * x.2.1 i)⁻¹
      rw [hf.map_hom, map_mul, map_mul, map_inv, h.map_hom]
      group
    · change x.2.2 (f.2.2 (n i t)) = (x.1 (f.2.1 i) * x.2.1 i) • μ i t
      rw [hf.map_mark, h.map_smul, h.map_mark, mul_smul]

end Compose

variable {O Q C ι : Type} {L M : ι → Type*} [∀ i, Group (L i)] {X W Y V : Type} [Group X] [Group Y]
  [MulAction X W] [MulAction Y V] {A : Marking O Q C X W} {B : Marking O Q C Y V}
  {a : ∀ i, L i →* X} {b : ∀ i, L i →* Y} {m : ∀ i, M i → W} {n : ∀ i, M i → V} {R : Type*}
  [AddCommGroup R] [Finite ι] [Group.FG X] [Group.FG Y]
  [Finite (MulAction.orbitRel.Quotient X W)] [Finite (MulAction.orbitRel.Quotient Y V)]

/-- The whole set as a marked subset. -/
def Marking.whole {G E : Type*} [Group G] [MulAction G E] (D : Marking O Q C G E) : D.Sub :=
  ⟨(⊤, Set.univ), fun _ _ _ _ => trivial, fun _ _ _ => trivial, fun _ _ _ => trivial⟩

omit [Finite ι] [Group.FG X] [Finite (MulAction.orbitRel.Quotient X W)] in
theorem markedRange_eq_whole {G E : Type*} [Group G] [MulAction G E] {D : Marking O Q C G E}
    {σ : ∀ i, L i →* G} {μ : ∀ i, M i → E} {f : MarkedExtensions A a m D σ μ} :
    markedRange f = D.whole ↔ Surjective f.1.1 ∧ Surjective f.1.2.2 := by
  rw [← MonoidHom.range_eq_top, ← Set.range_eq_univ]
  exact Subtype.ext_iff.trans Prod.ext_iff

/-- The `k`-th quotient of a common completion. -/
abbrev levelData (j : Y →* permLimit X) (q : ι → permLimit X)
    (β : ∀ k, V → OrbitQuotient W (permKernel X k)) (k : ℕ) : QuotientData ι X W Y V k :=
  ((permProj X k).comp j, fun i => permProj X k (q i), β k)

/-- Suppose that all common completions carry a set `T` of maps from the `l`-th quotient to the same
property `P` of maps from `V`.  Then so does every surjection to a deep quotient, and the sum over
the extensions with the property is a sum over `T`. -/
theorem IsMarkedCompletion.eventually_finsum_eq {j : Y →* permLimit X} {q : ι → permLimit X}
    {β : ∀ k, V → OrbitQuotient W (permKernel X k)} (h : IsMarkedCompletion A a m B b n j q β)
    {G E : Type*} [Group G] [Finite G] [MulAction G E] {l : ℕ} (hl : Nat.card G ≤ l)
    (D : Marking O Q C G E) (σ : ∀ i, L i →* G) (μ : ∀ i, M i → E)
    (F : (Y →* G) × (ι → G) × (V → E) → R)
    {T : Set ((X ⧸ permKernel X l →* G) × (ι → G) × (OrbitQuotient W (permKernel X l) → E))}
    {P : Set ((Y →* G) × (ι → G) × (V → E))}
    (hP : ∀ j' q' β', IsMarkedCompletion A a m B b n j' q' β' → ∀ x,
      compData x (levelData j' q' β' l) ∈ P ↔ x ∈ T) :
    ∀ᶠ k in atTop, ∀ hk : l ≤ k, ∀ f ∈ quotientExtensions A a m B b n k,
      Surjective f.1 ∧ Surjective f.2.2 →
        ∑ᶠ x ∈ MarkedExtensions (A.quotient (permKernel X l))
            (fun i => (QuotientGroup.mk' (permKernel X l)).comp (a i))
            (fun i t => OrbitQuotient.mk (permKernel X l) (m i t)) D σ μ ∩ T,
          F (compData x (f.reduce hk)) = ∑ᶠ f ∈ MarkedExtensions B b n D σ μ ∩ P, F f := by
  filter_upwards [h.eventually_exists l] with k hk' hk f hf hs
  obtain ⟨j', q', β', h', hred⟩ := hk' hk f hf hs
  rw [← hred]
  have h₁ := h'.isCompletionMap.surjective l
  have h₂ := h'.surjective l
  refine finsum_mem_eq_of_bijOn (fun x => compData x (levelData j' q' β' l))
    ⟨fun x hx => ⟨(compData_mem_iff (h'.isMarkedExtension l) h₁ h₂).2 hx.1,
      (hP j' q' β' h' x).2 hx.2⟩, (compData_injective h₁ h₂).injOn, fun g hg => ?_⟩ fun x _ => rfl
  obtain ⟨x, rfl⟩ := exists_compData_eq (f := levelData j' q' β' l) hl h₁
    (h'.isCompletionMap.ker_eq l) (fun v v' => (h'.eq_iff l v v').1) h₂ hg.1.map_smul
  exact ⟨x, ⟨(compData_mem_iff (h'.isMarkedExtension l) h₁ h₂).1 hg.1,
    (hP j' q' β' h' x).1 hg.2⟩, rfl⟩

/-- **Natural functions with the same sums over all extensions have the same sums over the
extensions with a given restriction** to a part that is determined by the boundary. -/
theorem finsum_markedExtensions_inter_eq [IsAddTorsionFree R]
    (𝓕 : ∀ (G E : Type) [Group G] [MulAction G E], Marking O Q C G E →
      Set (((X →* G) × (ι → G) × (W → E) → R) × ((Y →* G) × (ι → G) × (V → E) → R)))
    (h𝓕 : ∀ {G E H E' : Type} [Group G] [MulAction G E] [Group H] [MulAction H E']
      {D : Marking O Q C G E} {D' : Marking O Q C H E'} (x : (G →* H) × (ι → H) × (E → E')),
        IsMarkedMap D D' x.1 x.2.2 → ∀ F ∈ 𝓕 H E' D',
          (fun f => F.1 (compData x f), fun f => F.2 (compData x f)) ∈ 𝓕 G E D)
    (hsame : SameExtensions A a m B b n)
    (hsum : ∀ (G E : Type) [Group G] [Finite G] [MulAction G E] [Finite E]
      (D : Marking O Q C G E), ∀ F ∈ 𝓕 G E D, ∀ (σ : ∀ i, L i →* G) (μ : ∀ i, M i → E),
        ∑ᶠ f : MarkedExtensions A a m D σ μ, F.1 f.1 =
          ∑ᶠ f : MarkedExtensions B b n D σ μ, F.2 f.1)
    {G E : Type} [Group G] [Finite G] [MulAction G E] [Finite E] {D : Marking O Q C G E}
    {F : ((X →* G) × (ι → G) × (W → E) → R) × ((Y →* G) × (ι → G) × (V → E) → R)}
    (hF : F ∈ 𝓕 G E D) (σ : ∀ i, L i →* G) (μ : ∀ i, M i → E)
    {P : Set ((X →* G) × (ι → G) × (W → E))} {P' : Set ((Y →* G) × (ι → G) × (V → E))}
    (hP : ∀ e p α e' p' α', IsMarkedCompletion A a m A a m e p α →
      IsMarkedCompletion A a m B b n e' p' α' → ∀ l
        (x : (X ⧸ permKernel X l →* G) × (ι → G) × (OrbitQuotient W (permKernel X l) → E)),
          compData x (levelData e p α l) ∈ P ↔ compData x (levelData e' p' α' l) ∈ P') :
    ∑ᶠ f ∈ MarkedExtensions A a m D σ μ ∩ P, F.1 f =
      ∑ᶠ f ∈ MarkedExtensions B b n D σ μ ∩ P', F.2 f := by
  obtain ⟨j, q, β, hj⟩ := exists_isMarkedCompletion hsame
  obtain ⟨i, r, γ, hi⟩ := exists_isMarkedCompletion (A := A) (a := a) (m := m) (B := A) (b := a)
    (n := m) fun G E _ _ _ _ D σ μ => rfl
  set l := Nat.card G with hl
  let T : Set ((X ⧸ permKernel X l →* G) × (ι → G) × (OrbitQuotient W (permKernel X l) → E)) :=
    {x | compData x (levelData j q β l) ∈ P'}
  have hX := hi.eventually_finsum_eq hl.ge D σ μ F.1 (T := T) (P := P)
    fun e p α he x => hP e p α j q β he hj l x
  have hY := hj.eventually_finsum_eq hl.ge D σ μ F.2 (T := T) (P := P')
    fun e p α he x => (hP i r γ e p α hi he l x).symm.trans (hP i r γ j q β hi hj l x)
  obtain ⟨k, ⟨hX, hY⟩, hk⟩ := ((hX.and hY).and (eventually_ge_atTop l)).exists
  have := finite_monoidHom X (X ⧸ permKernel X k)
  have := finite_monoidHom Y (X ⧸ permKernel X k)
  have := finite_monoidHom (X ⧸ permKernel X l) G
  let τ : ∀ i, L i →* X ⧸ permKernel X k := fun i => (QuotientGroup.mk' _).comp (a i)
  let ν : ∀ i, M i → OrbitQuotient W (permKernel X k) := fun i t => OrbitQuotient.mk _ (m i t)
  let D' := A.quotient (permKernel X k)
  set T' := MarkedExtensions (A.quotient (permKernel X l))
    (fun i => (QuotientGroup.mk' (permKernel X l)).comp (a i))
    (fun i t => OrbitQuotient.mk (permKernel X l) (m i t)) D σ μ ∩ T with hT'
  have hfin : T'.Finite := by
    have := finite_markedExtensions (a := fun i => (QuotientGroup.mk' (permKernel X l)).comp (a i))
      (m := fun i t => OrbitQuotient.mk (permKernel X l) (m i t)) (B := D) (σ := σ) (μ := μ)
      (A.quotient (permKernel X l))
    exact (Set.toFinite _).subset Set.inter_subset_left
  have := finite_markedExtensions (a := a) (m := m) (B := D') (σ := τ) (μ := ν) A
  have := finite_markedExtensions (a := b) (m := n) (B := D') (σ := τ) (μ := ν) B
  let := Fintype.ofFinite {f : MarkedExtensions A a m D' τ ν // markedRange f = D'.whole}
  let := Fintype.ofFinite {f : MarkedExtensions B b n D' τ ν // markedRange f = D'.whole}
  have hcard := card_markedRange_eq (A := A) (A' := B) (a := a) (b := b) (m := m) (n := n)
    (B := D') (fun s τ ν => hsame _ _ s.marking τ ν) τ ν D'.whole
  have hne : Nonempty {f : MarkedExtensions A a m D' τ ν // markedRange f = D'.whole} :=
    ⟨⟨⟨(QuotientGroup.mk' _, 1, OrbitQuotient.mk _),
      { toIsMarkedMap := isMarkedMap_mk A
        map_hom i c := by simp [τ]
        map_mark i t := (one_smul _ _).symm }⟩,
      markedRange_eq_whole.2 ⟨QuotientGroup.mk'_surjective _, OrbitQuotient.mk_surjective⟩⟩⟩
  have hsum' : ∀ x ∈ T',
      ∑ f : {f : MarkedExtensions A a m D' τ ν // markedRange f = D'.whole},
          F.1 (compData x (QuotientData.reduce hk f.1.1)) =
        ∑ f : {f : MarkedExtensions B b n D' τ ν // markedRange f = D'.whole},
          F.2 (compData x (QuotientData.reduce hk f.1.1)) := fun x hx => by
    have := finsum_markedRange_eq (A := A) (A' := B) (a := a) (b := b) (m := m) (n := n) (B := D')
      (F := fun f => F.1 (compData x (QuotientData.reduce hk f)))
      (F' := fun f => F.2 (compData x (QuotientData.reduce hk f))) (fun s τ' ν' g => by
        have := hsum s.group s.carrier s.marking _ (h𝓕
          (compData (compData x (permMap X hk, 1, OrbitQuotient.map (permKernel_antitone hk)))
            (s.group.subtype, g, Subtype.val))
          ((hx.1.toIsMarkedMap.comp (isMarkedMap_map A (permKernel_antitone hk))).comp
            ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩) F hF) τ' ν'
        simp only [compData_assoc] at this
        simp only [reduce_eq_compData]
        exact this) τ ν D'.whole
    rwa [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype] at this
  refine nsmul_right_injective (Nat.card_pos
    (α := {f : MarkedExtensions A a m D' τ ν // markedRange f = D'.whole})).ne' ?_
  calc Nat.card {f : MarkedExtensions A a m D' τ ν // markedRange f = D'.whole} •
        ∑ᶠ f ∈ MarkedExtensions A a m D σ μ ∩ P, F.1 f
      = ∑ f : {f : MarkedExtensions A a m D' τ ν // markedRange f = D'.whole}, ∑ᶠ x ∈ T',
          F.1 (compData x (QuotientData.reduce hk f.1.1)) := by
        rw [Finset.sum_congr rfl fun f _ => hX hk f.1.1 f.1.2 (markedRange_eq_whole.1 f.2),
          Finset.sum_const, Finset.card_univ, Nat.card_eq_fintype_card]
    _ = ∑ f : {f : MarkedExtensions B b n D' τ ν // markedRange f = D'.whole}, ∑ᶠ x ∈ T',
          F.2 (compData x (QuotientData.reduce hk f.1.1)) := by
        simp only [finsum_mem_eq_finite_toFinset_sum _ hfin]
        rw [Finset.sum_comm, Finset.sum_congr rfl fun x hx => hsum' x (hfin.mem_toFinset.1 hx),
          Finset.sum_comm]
    _ = _ := by
        rw [Finset.sum_congr rfl fun f _ => hY hk f.1.1 f.1.2 (markedRange_eq_whole.1 f.2),
          Finset.sum_const, Finset.card_univ, hcard, Nat.card_eq_fintype_card]

end UniversalPairing
