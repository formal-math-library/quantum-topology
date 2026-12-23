/-
The outer groups of two groups with a common completion agree.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.FiniteGroups.CompletionCocycle
import Canon.Lemmas.FurtherProofs.UniversalPairing.L2.Conclusion

/-!
# Outer groups in a common completion

Boundary groups `L c` are mapped to a group `X`, some of them through groups `Z v` over `X`, so that
almost all cocycles of the `Z v`, with values in functions on a finite quotient, are restrictions of
cocycles of `X` which are coboundaries on the other boundary groups.

## Main definitions

* `Canon.ProfiniteBoundary.partialRestrictions`: restrictions of cocycles which are coboundaries on
  some boundary groups.
* `Canon.ProfiniteBoundary.IsOuterFamily`: groups over `X` whose cocycles almost all extend.

## Main results

* `Canon.ProfiniteBoundary.mem_range_iff_of_isOuterFamily`: the outer groups agree.
-/

open Filter Function Module UniversalPairing

noncomputable section

namespace Canon.ProfiniteBoundary

section LinearAlgebra

/-- A linear map has small rank modulo a subspace which contains the values on the common zeros of
few linear functions. -/
theorem finrank_range_le {M N κ : Type*} [AddCommGroup M] [Module ℝ M] [AddCommGroup N]
    [Module ℝ N] [FiniteDimensional ℝ N] [Fintype κ] (R : M →ₗ[ℝ] N) (φ : M →ₗ[ℝ] κ → ℝ)
    {E : Submodule ℝ N} (h : ∀ m, φ m = 0 → R m ∈ E) :
    finrank ℝ (LinearMap.range R) ≤ finrank ℝ E + Fintype.card κ := by
  obtain ⟨K, hK⟩ := (LinearMap.ker φ).exists_isCompl
  have hφ : Injective (φ.domRestrict K) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_domRestrict]
    exact (Submodule.disjoint_iff_comap_eq_bot.1 hK.disjoint.symm)
  have := Module.Finite.of_injective _ hφ
  have h1 : LinearMap.range R ≤ E ⊔ K.map R := by
    rw [LinearMap.range_eq_map, ← hK.sup_eq_top, Submodule.map_sup]
    exact sup_le_sup_right (Submodule.map_le_iff_le_comap.2 h) _
  calc _ ≤ finrank ℝ ↥(E ⊔ K.map R) := Submodule.finrank_mono h1
    _ ≤ finrank ℝ E + finrank ℝ (K.map R) := Submodule.finrank_add_le_finrank_add_finrank _ _
    _ ≤ finrank ℝ E + Fintype.card κ := by
      gcongr
      refine (Submodule.finrank_map_le R K).trans ?_
      simpa using LinearMap.finrank_le_finrank_of_injective hφ

end LinearAlgebra

section Partial

variable {C : Type*} {L : C → Type*} [∀ c, Group (L c)] {X P G : Type*} [Group X] [Group P]
  [Group G] {S : Set C} {F : ∀ i : S, Finset (L i)}

/-- The values at finitely many elements of some boundary groups of the cocycles of a group `X`
which are coboundaries on the other boundary groups. -/
def partialRestrictions (f : X →* G) (a : ∀ c, L c →* X) (F : ∀ i : S, Finset (L i)) :
    Submodule ℝ (EuclideanSpace ℝ ((Σ i, F i) × G)) where
  carrier := {z | ∃ ζ : ∀ c, L c → G → ℝ, IsRestriction f a ζ ∧ (∀ c ∉ S, ζ c = 0) ∧
    ∀ m x, z (m, x) = ζ m.1 m.2 x}
  zero_mem' := ⟨0, ⟨0, 0, by simp, by simp⟩, by simp, by simp⟩
  add_mem' := by
    rintro z z' ⟨ζ, ⟨w, t, hw, ht⟩, h0, h⟩ ⟨ζ', ⟨w', t', hw', ht'⟩, h0', h'⟩
    refine ⟨ζ + ζ', ⟨w + w', t + t', fun g k x => ?_, fun i c x => ?_⟩, fun c hc => ?_,
      fun m x => ?_⟩
    · simp only [Pi.add_apply, hw, hw']
      ring
    · simp only [Pi.add_apply, ht, ht']
      ring
    · simp [h0 c hc, h0' c hc]
    · simp [h, h']
  smul_mem' := by
    rintro r z ⟨ζ, ⟨w, t, hw, ht⟩, h0, h⟩
    refine ⟨r • ζ, ⟨r • w, r • t, fun g k x => ?_, fun i c x => ?_⟩, fun c hc => ?_, fun m x => ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul, hw]
      ring
    · simp only [Pi.smul_apply, smul_eq_mul, ht]
      ring
    · simp [h0 c hc]
    · simp [h]

variable {f : X →* G} {a : ∀ c, L c →* X}

/-- Left translations keep these restrictions. -/
theorem toLp_mem_partialRestrictions {z : EuclideanSpace ℝ ((Σ i, F i) × G)}
    (hz : z ∈ partialRestrictions f a F) (g : G) :
    WithLp.toLp 2 (fun m : (Σ i, F i) × G => z (m.1, g * m.2)) ∈ partialRestrictions f a F := by
  obtain ⟨ζ, ⟨w, t, hw, ht⟩, h0, h⟩ := hz
  refine ⟨fun c l x => ζ c l (g * x), ⟨fun y x => w y (g * x), fun c x => t c (g * x),
    fun y y' x => ?_, fun c l x => ?_⟩, fun c hc => ?_, fun m x => ?_⟩
  · simp [hw, mul_assoc]
  · simp [ht, mul_assoc]
  · exact funext₂ fun _ _ => by simp [h0 c hc]
  · simp [h]

/-- These restrictions are isotropic for two-cycles whose sum over all boundary groups bounds. -/
theorem pairing_partialRestrictions_eq_zero [Fintype C] [Fintype S] [Fintype G] {e : X →* P}
    {f : P →* G} {d : ∀ c, L c × L c →₀ ℝ}
    (hF : ∀ i : S, ∀ g ∈ (d i).support, g.1 ∈ F i ∧ g.2 ∈ F i)
    (hd : ∀ c (h : L c → ℝ),
      Finsupp.linearCombination ℝ (fun g => h g.1 + h g.2 - h (g.1 * g.2)) (d c) = 0)
    (hb : ∀ b : X → X → ℝ, (∀ x y z, b y z + b x (y * z) = b (x * y) z + b x y) →
      ∑ c, Finsupp.linearCombination ℝ (fun g => b (a c g.1) (a c g.2)) (d c) = 0)
    {z z' : EuclideanSpace ℝ ((Σ i, F i) × G)} (hz : z ∈ partialRestrictions (f.comp e) a F)
    (hz' : z' ∈ partialRestrictions (f.comp e) a F) :
    pairing f (chain F (fun i : S => d i) fun i g => e (a i g)) z z' = 0 := by
  obtain ⟨ζ, ⟨w, t, hw, ht⟩, h0, h⟩ := hz
  obtain ⟨ζ', ⟨w', t', hw', ht'⟩, h0', h'⟩ := hz'
  have e1 : z.ofLp = fun m => ζ m.1.1 m.1.2 m.2 := funext fun m => h m.1 m.2
  have e2 : z'.ofLp = fun m => ζ' m.1.1 m.1.2 m.2 := funext fun m => h' m.1 m.2
  rw [e1, e2, pairing_chain f (fun (i : S) g => e (a i g)) hF (fun i g => ζ i g) fun i g => ζ' i g,
    ← sum_linearCombination_eq_zero hd hb hw hw' ht ht']
  refine Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _ (fun c hc => ?_) fun i => ?_
  · rw [h0 c (by simpa using hc)]
    simp [Finsupp.linearCombination_apply]
  · simp [tsum_fintype]

end Partial

section Outer

variable {C : Type} {L : C → Type} [∀ c, Group (L c)] {X P : Type*} [Group X] [Group P]
  {G : ℕ → Type} [∀ k, Group (G k)] [∀ k, Fintype (G k)] {S : Set C} {V : Type} {Z : V → Type}
  [∀ v, Group (Z v)] {v : S → V}

/-- Groups `Z v` over a group `X`, through which some of the boundary groups `L c` are mapped to
`X`, such that almost all cocycles of each `Z v` extend to cocycles of `X` which are coboundaries on
all other boundary groups. -/
structure IsOuterFamily (π : ∀ k, P →* G k) (e : X →* P) (a : ∀ c, L c →* X)
    (u : ∀ v, Z v →* X) (b : ∀ v₀ (i : {i : S // v i = v₀}), L i →* Z v₀) : Prop where
  /-- The boundary groups are mapped through the groups `Z v`. -/
  apply_eq : ∀ v₀ i g, u v₀ (b v₀ i g) = a i g
  /-- Cocycles on which few linear functions vanish extend. -/
  exists_extend : ∀ v₀, ∀ ε > (0 : ℝ), ∀ᶠ k in atTop, ∃ (n : ℕ)
    (φ : (Z v₀ → G k → ℝ) →ₗ[ℝ] Fin n → ℝ), (n : ℝ) ≤ ε * Fintype.card (G k) ∧
    ∀ w, IsCocycle ((π k).comp (e.comp (u v₀))) w → φ w = 0 →
      ∃ (W : X → G k → ℝ) (t : C → G k → ℝ), IsCocycle ((π k).comp e) W ∧
        (∀ (i : {i : S // v i = v₀}) g x,
          W (a i g) x = w (b v₀ i g) x + t i (x * π k (e (a i g))) - t i x) ∧
        ∀ c, (∀ h : c ∈ S, v ⟨c, h⟩ ≠ v₀) → ∀ g x, W (a c g) x = t c (x * π k (e (a c g))) - t c x

variable {π : ∀ k, P →* G k} {e : X →* P} {a : ∀ c, L c →* X} {u : ∀ v, Z v →* X}
  {b : ∀ v₀ (i : {i : S // v i = v₀}), L i →* Z v₀} [Fintype S] {F : ∀ i : S, Finset (L i)}

/-- The restrictions of cocycles of `X` are almost all restrictions of families of cocycles of the
outer groups. -/
theorem IsOuterFamily.isFamilySpace [Finite V] (h : IsOuterFamily π e a u b) :
    IsFamilySpace π F (fun v => e.comp (u v)) b fun k =>
      partialRestrictions ((π k).comp e) a F where
  le k := by
    rintro z ⟨ζ, ⟨w, t, hw, ht⟩, -, hz⟩
    refine ⟨fun v y => w (u v y), fun v => IsCocycle.comp (f := (π k).comp e) hw (u v),
      fun i => t i, fun m x => ?_⟩
    have h1 : u (v m.1) (boundaryElements F b _ m rfl) = a m.1 m.2 := h.apply_eq _ ⟨m.1, rfl⟩ m.2
    rw [hz, ht]
    simp [h1]
  translate_mem k g z hz := toLp_mem_partialRestrictions hz g
  finrank_le ε hε := by
    classical
    have := Fintype.ofFinite V
    filter_upwards [eventually_all.2 fun v₀ =>
      h.exists_extend v₀ (ε / (Fintype.card V + 1)) (by positivity)] with k hk
    choose n φ hn hφ using hk
    -- families of cocycles, with functions for the coboundaries, and their restrictions
    let K : Submodule ℝ ((∀ v, Z v → G k → ℝ) × (S → G k → ℝ)) :=
      { carrier := {p | ∀ v, IsCocycle ((π k).comp (e.comp (u v))) (p.1 v)}
        zero_mem' := fun v g h x => by simp
        add_mem' := fun {p p'} hp hp' v g h x => by
          simp only [Prod.fst_add, Pi.add_apply, hp v g h x, hp' v g h x]
          ring
        smul_mem' := fun r p hp v g h x => by
          simp only [Prod.smul_fst, Pi.smul_apply, smul_eq_mul, hp v g h x]
          ring }
    let R : (∀ v, Z v → G k → ℝ) × (S → G k → ℝ) →ₗ[ℝ] EuclideanSpace ℝ ((Σ i, F i) × G k) :=
      { toFun p := WithLp.toLp 2 fun m => p.1 _ (boundaryElements F b _ m.1 rfl) m.2 +
          p.2 m.1.1 (m.2 * π k (e (a m.1.1 m.1.2))) - p.2 m.1.1 m.2
        map_add' p p' := by
          ext m
          simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, PiLp.add_apply]
          ring
        map_smul' r p := by
          ext m
          simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, PiLp.smul_apply, smul_eq_mul,
            RingHom.id_apply]
          ring }
    let Φ : (∀ v, Z v → G k → ℝ) × (S → G k → ℝ) →ₗ[ℝ] (Σ v, Fin (n v)) → ℝ :=
      LinearMap.pi fun s => LinearMap.proj s.2 ∘ₗ φ s.1 ∘ₗ LinearMap.proj s.1 ∘ₗ LinearMap.fst ℝ _ _
    have key := finrank_range_le (R ∘ₗ K.subtype) (Φ ∘ₗ K.subtype)
      (E := partialRestrictions ((π k).comp e) a F) ?_
    · have h1 : familyRestrictions (π k) (fun v => e.comp (u v)) v Sigma.fst
          (boundaryElements F b) ≤ LinearMap.range (R ∘ₗ K.subtype) := by
        rintro z ⟨w, hw, t, ht⟩
        refine ⟨⟨(w, t), hw⟩, ?_⟩
        ext m
        have h2 : u (v m.1.1) (boundaryElements F b _ m.1 rfl) = a m.1.1 m.1.2 :=
          h.apply_eq _ ⟨m.1.1, rfl⟩ m.1.2
        simp [R, ht, h2]
      have h2 := (Submodule.finrank_mono h1).trans key
      have h3 : (Fintype.card (Σ v, Fin (n v)) : ℝ) ≤ ε * Fintype.card (G k) := by
        rw [Fintype.card_sigma, Nat.cast_sum]
        simp only [Fintype.card_fin]
        refine (Finset.sum_le_sum fun v _ => hn v).trans ?_
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc]
        gcongr
        rw [mul_div_left_comm]
        exact mul_le_of_le_one_right hε.le ((div_le_one (by positivity)).2 (by linarith))
      have h4 := Nat.cast_le (α := ℝ).2 h2
      push_cast at h4
      linarith
    · rintro ⟨p, hp⟩ h0
      choose W t hW hi hc using fun v => hφ v (p.1 v) (hp v)
        (funext fun j => congrFun h0 (⟨v, j⟩ : Σ v, Fin (n v)))
      let T (c : C) (x : G k) : ℝ := (if h : c ∈ S then p.2 ⟨c, h⟩ x else 0) - ∑ v, t v c x
      refine ⟨_, ⟨fun y x => ∑ v, W v y x, T, fun y y' x => ?_, fun c l x => rfl⟩, fun c hc' => ?_,
        fun m x => ?_⟩
      · rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun v _ => hW v y y' x
      · ext l x
        have h1 := Finset.sum_congr rfl fun v (_ : v ∈ Finset.univ) =>
          hc v c (fun h => absurd h hc') l x
        simp only [T, dif_neg hc', h1, Finset.sum_sub_distrib, MonoidHom.comp_apply, Pi.zero_apply]
        ring
      · have h1 : ∑ v, (W v (a m.1 m.2) x - (t v m.1 (x * π k (e (a m.1 m.2))) - t v m.1 x)) =
            p.1 _ (boundaryElements F b _ m rfl) x := by
          rw [Fintype.sum_eq_single (v m.1) fun v' hv' => ?_, hi _ ⟨m.1, rfl⟩ m.2 x]
          · simp only [boundaryElements]
            ring
          · rw [hc v' m.1 (fun _ h => hv' h.symm) m.2 x]
            ring
        rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib] at h1
        simp only [LinearMap.comp_apply, Submodule.subtype_apply, R, LinearMap.coe_mk, T,
          AddHom.coe_mk, ← h1, MonoidHom.comp_apply, dif_pos m.1.2]
        ring

omit [Fintype S] in
/-- **The outer groups of two groups with a common completion agree.**  Let the maps from boundary
groups `L c` to groups `X` and `Y` be conjugate in a group `P` with finite quotients, and let the
same functions be restrictions of cocycles of `X` and of `Y`.  Then outer families of `X` and `Y`
for the same boundary groups have the same images in `P`. -/
theorem mem_range_iff_of_isOuterFamily [Fintype C] {Y : Type*} [Group Y] {e' : Y →* P}
    {a' : ∀ c, L c →* Y} {W : Type} {Z' : W → Type} [∀ w, Group (Z' w)] {w : S → W}
    {u' : ∀ w, Z' w →* Y} {b' : ∀ w₀ (i : {i : S // w i = w₀}), L i →* Z' w₀} {q : C → P}
    [Finite V] [Finite W] [∀ v, Group.IsFinitelyPresented (Z v)]
    [∀ w, Group.IsFinitelyPresented (Z' w)] (hπ : ∀ p ≠ 1, ∀ᶠ k in atTop, π k p ≠ 1)
    (hq : ∀ c l, e' (a' c l) = q c * e (a c l) * (q c)⁻¹)
    (hr : ∀ k (z : ∀ c, L c → G k → ℝ), IsRestriction ((π k).comp e) a z ↔
      IsRestriction ((π k).comp e') a' fun c l x => z c l (x * π k (q c)))
    {d : ∀ c, L c × L c →₀ ℝ} (hd : ∀ c (h : L c → ℝ),
      Finsupp.linearCombination ℝ (fun g => h g.1 + h g.2 - h (g.1 * g.2)) (d c) = 0)
    (hX : ∀ b : X → X → ℝ, (∀ x y z, b y z + b x (y * z) = b (x * y) z + b x y) →
      ∑ c, Finsupp.linearCombination ℝ (fun g => b (a c g.1) (a c g.2)) (d c) = 0)
    (hY : ∀ b : Y → Y → ℝ, (∀ x y z, b y z + b x (y * z) = b (x * y) z + b x y) →
      ∑ c, Finsupp.linearCombination ℝ (fun g => b (a' c g.1) (a' c g.2)) (d c) = 0)
    (h : IsOuterFamily π e a u b) (h' : IsOuterFamily π e' a' u' b')
    (hu : ∀ v, Injective (e.comp (u v))) (hu' : ∀ w, Injective (e'.comp (u' w)))
    (ht : ∀ v₀ [Fintype {i : S // v i = v₀}], DetectsStableSets (b v₀) fun i => d i)
    (ht' : ∀ w₀ [Fintype {i : S // w i = w₀}], DetectsStableSets (b' w₀) fun i => d i) (i j : S) :
    (v i = v j ↔ w i = w j) ∧ (v i = v j → ∀ p,
      p ∈ (e.comp (u (v i))).range ↔ q i * p * (q j)⁻¹ ∈ (e'.comp (u' (w i))).range) := by
  classical
  let F (i : S) : Finset (L i) := (d i).support.image Prod.fst ∪ (d i).support.image Prod.snd
  have hF (i : S) (g) (hg : g ∈ (d i).support) : g.1 ∈ F i ∧ g.2 ∈ F i :=
    ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ hg),
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ hg)⟩
  have ha (i : S) (g) : e (u _ (b _ ⟨i, rfl⟩ g)) = e (a i g) := by rw [h.apply_eq]
  have ha' (i : S) (g) : e' (u' _ (b' _ ⟨i, rfl⟩ g)) = e' (a' i g) := by rw [h'.apply_eq]
  refine mem_range_iff_of_isFamilySpace (q := fun i : S => q i) hπ hF hu hu'
    (h.isFamilySpace (F := F)) (h'.isFamilySpace (F := F)) (fun k z => ?_) (fun i g => ?_)
    (fun k z hz z' hz' => ?_) (fun k z hz z' hz' => ?_) ht ht' i j
  · constructor
    · rintro ⟨ζ, hζ, h0, hz⟩
      exact ⟨_, (hr k ζ).1 hζ, fun c hc => funext₂ fun _ _ => by simp [h0 c hc], fun m x => hz _ _⟩
    · rintro ⟨ζ, hζ, h0, hz⟩
      refine ⟨fun c l x => ζ c l (x * (π k (q c))⁻¹), (hr k _).2 (by simpa using hζ),
        fun c hc => funext₂ fun _ _ => by simp [h0 c hc], fun m x => ?_⟩
      simpa using hz m (x * (π k (q m.1))⁻¹)
  · simp only [MonoidHom.comp_apply, ha, ha', hq]
  · simp only [MonoidHom.comp_apply, ha]
    exact pairing_partialRestrictions_eq_zero hF hd hX hz hz'
  · simp only [MonoidHom.comp_apply, ha']
    exact pairing_partialRestrictions_eq_zero hF hd hY hz hz'

end Outer

end Canon.ProfiniteBoundary
