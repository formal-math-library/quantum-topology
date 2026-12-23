/-
The complex without twists below a twisted one.
-/
import Canon.Lemmas.FloerAnalysis.Flavours.LevelExact
import Canon.Lemmas.FurtherNotions.PlusHomology.TwistedSquare

/-!
# Forgetting the twist

A disc of index one lowers the level by its multiplicity at the basepoint and adds its domain to a
function on the surface.  Forgetting the function is a chain map from the twisted complex to the
complex of the flavour `∞`, so that the square of the differential of the latter is zero for
balanced discs.

## Main definitions and results

* `FurtherNotions.PlusHomology.HasDiscCounts`: the counts are those of the discs.
* `FurtherNotions.PlusHomology.forget`: the map that forgets the functions.
* `FurtherNotions.PlusHomology.HasDiscCounts.forget_apply`: it is a chain map.
* `FurtherNotions.PlusHomology.HasDiscCounts.levelDifferential_apply_apply`: the square.
* `FurtherNotions.PlusHomology.HasDiscCounts.finite`: finitely many multiplicities are counted.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer
open FloerAnalysis FloerAnalysis.Degeneration FarFloer.Signs.Degeneration

noncomputable section

namespace FurtherNotions.PlusHomology

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {α β : Fin d → Circle → S} {w : S}
  {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))}
  {o : CoherentOrientation 𝒥 (torus (range ∘ α)) (torus (range ∘ β))}
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)} {G : Set (Gen α β)}
  {c : G → G → ℤ → ℤ}

variable (o J w c) in
/-- The counts `c` add the signs of the discs of each multiplicity at `w`. -/
def HasDiscCounts : Prop :=
  ∀ (x y : G) n, c x y n =
    ∑ᶠ r : {r : Disc α β J x.1 y.1 // -(shift w r.1.1).1 = n}, discSign o J r.1

open Classical in
variable (S G) in
/-- The map that forgets the function of a triple; a triple without generator in `G` goes to
zero. -/
def forget : (Gen α β × ℤ × (S → ℤ) →₀ ℤ) →ₗ[ℤ] (G × Flavour.infinity.levels →₀ ℤ) :=
  Finsupp.linearCombination ℤ fun t =>
    if h : t.1 ∈ G then Finsupp.single (⟨t.1, h⟩, ⟨t.2.1, trivial⟩) 1 else 0

omit [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] in
/-- The map on a triple. -/
theorem forget_single {x : Gen α β} (hx : x ∈ G) (t : ℤ × (S → ℤ)) (r : ℤ) :
    forget S G (Finsupp.single (x, t) r) =
      Finsupp.single (⟨x, hx⟩, (⟨t.1, trivial⟩ : Flavour.infinity.levels)) r := by
  rw [forget, Finsupp.linearCombination_single, dif_pos hx, Finsupp.smul_single, smul_eq_mul,
    mul_one]

/-- A disc from a generator in `G`, its end taken in `G`. -/
def discEquiv (h : HasBalancedDiscs α β o J w G) (x : G) :
    (Σ y : G, Disc α β J x.1 y.1) ≃ Σ y, Disc α β J x.1 y where
  toFun r := ⟨r.1.1, r.2⟩
  invFun r := ⟨⟨r.1, h.mem _ x.2 _ r.2⟩, r.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

namespace HasDiscCounts

/-- The differential of the flavour `∞` as a sum over discs. -/
theorem levelDifferential_single (hc : HasDiscCounts w o J c)
    (h : HasBalancedDiscs α β o J w G) (x : G) (i : ℤ) :
    levelDifferential c Flavour.infinity.levels
        (Finsupp.single (x, (⟨i, trivial⟩ : Flavour.infinity.levels)) 1) =
      ∑ᶠ r : Σ y : G, Disc α β J x.1 y.1, Finsupp.single
        (r.1, (⟨i + (shift w r.2.1.1).1, trivial⟩ : Flavour.infinity.levels))
        (discSign o J r.2) := by
  have := h.finite _ x.2
  have := Finite.of_equiv _ (discEquiv h x).symm
  rw [levelDifferential, Finsupp.linearCombination_single, one_smul,
    ← finsum_single_sigma (T := fun y : G => Disc α β J x.1 y.1)
      (fun y r => (⟨i + (shift w r.1.1).1, trivial⟩ : Flavour.infinity.levels))
      fun y r => discSign o J r]
  refine finsum_congr fun q => congrArg (Finsupp.single q) ((hc x q.1 _).trans ?_)
  have key : ∀ r : Disc α β J x.1 q.1.1, -(shift w r.1.1).1 = i - (q.2 : ℤ) ↔
      (⟨i + (shift w r.1.1).1, trivial⟩ : Flavour.infinity.levels) = q.2 := fun r => by
    rw [Subtype.ext_iff]
    constructor <;> intro h <;> dsimp only at h ⊢ <;> omega
  exact finsum_eq_of_bijective (Equiv.subtypeEquivRight key) (Equiv.bijective _) fun _ => rfl

/-- Finitely many multiplicities are counted. -/
theorem finite (hc : HasDiscCounts w o J c) (h : HasBalancedDiscs α β o J w G) (x y : G) :
    {n | c x y n ≠ 0}.Finite := by
  have := h.finite _ x.2
  have : Finite (Disc α β J x.1 y.1) :=
    Finite.of_injective (fun r => (⟨y.1, r⟩ : Σ y, Disc α β J x.1 y)) sigma_mk_injective
  refine (finite_range fun r : Disc α β J x.1 y.1 => -(shift w r.1.1).1).subset fun n hn => ?_
  by_contra h0
  have : IsEmpty {r : Disc α β J x.1 y.1 // -(shift w r.1.1).1 = n} :=
    ⟨fun r => h0 ⟨r.1, r.2⟩⟩
  exact hn ((hc x y n).trans (finsum_of_isEmpty _))

/-- No negative multiplicity is counted. -/
theorem eq_zero_of_neg (hc : HasDiscCounts w o J c) (h : HasBalancedDiscs α β o J w G) (x y : G)
    {n : ℤ} (hn : n < 0) : c x y n = 0 := by
  have : IsEmpty {r : Disc α β J x.1 y.1 // -(shift w r.1.1).1 = n} := ⟨fun r => by
    obtain ⟨f, hf⟩ := exists_isDomain r.1.1.1
    have h1 := ((eq_shift_iff h.notMem hf).1 rfl).1
    have h2 := h.nonneg _ x.2 _ r.1 (f w) ((hf w h.notMem _).2 rfl)
    have := r.2
    omega⟩
  exact (hc x y n).trans (finsum_of_isEmpty _)

/-- **Forgetting the functions is a chain map.** -/
theorem forget_apply (hc : HasDiscCounts w o J c) (h : HasBalancedDiscs α β o J w G)
    {δ : Module.End ℤ (Gen α β × ℤ × (S → ℤ) →₀ ℤ)}
    (hδ : ∀ x ∈ G, ∀ t, δ (.single (x, t) 1) = ∑ᶠ u : Gen α β × ℤ × (S → ℤ), .single u
      (∑ᶠ r : {r : Disc α β J x u.1 // t + shift w r.1.1 = u.2}, discSign o J r.1))
    {v : Gen α β × ℤ × (S → ℤ) →₀ ℤ} (hv : v ∈ Finsupp.supported ℤ ℤ {t | t.1 ∈ G}) :
    forget S G (δ v) = levelDifferential c Flavour.infinity.levels (forget S G v) := by
  suffices hsub : Finsupp.supported ℤ ℤ {t : Gen α β × ℤ × (S → ℤ) | t.1 ∈ G} ≤
      LinearMap.eqLocus (forget S G ∘ₗ δ)
        (levelDifferential c Flavour.infinity.levels ∘ₗ forget S G) from hsub hv
  rw [Finsupp.supported_eq_span_single, Submodule.span_le]
  rintro _ ⟨⟨x, t⟩, hx, rfl⟩
  replace hx : x ∈ G := hx
  have := h.finite x hx
  have := Finite.of_equiv _ (discEquiv h ⟨x, hx⟩).symm
  show forget S G (δ (Finsupp.single (x, t) 1)) =
    levelDifferential c _ (forget S G (Finsupp.single (x, t) 1))
  rw [forget_single hx, levelDifferential_single hc h, hδ x hx, finsum_single_sigma
    (fun y (r : Disc α β J x y) => t + shift w r.1.1) fun y r => discSign o J r,
    ← finsum_eq_of_bijective (discEquiv h ⟨x, hx⟩) (Equiv.bijective _) fun _ => rfl]
  refine ((forget S G).toAddMonoidHom.map_finsum (toFinite _)).trans (finsum_congr fun r => ?_)
  exact forget_single r.1.2 _ _

/-- **The square of the differential of the flavour `∞`** is zero. -/
theorem levelDifferential_apply_apply (hc : HasDiscCounts w o J c)
    (h : HasBalancedDiscs α β o J w G) (v : G × Flavour.infinity.levels →₀ ℤ) :
    levelDifferential c Flavour.infinity.levels (levelDifferential c Flavour.infinity.levels v) =
      0 := by
  let δ : Module.End ℤ (Gen α β × ℤ × (S → ℤ) →₀ ℤ) := Finsupp.linearCombination ℤ fun t =>
    ∑ᶠ u : Gen α β × ℤ × (S → ℤ), .single u
      (∑ᶠ r : {r : Disc α β J t.1 u.1 // t.2 + shift w r.1.1 = u.2}, discSign o J r.1)
  have hδ : ∀ x ∈ G, ∀ t, δ (.single (x, t) 1) = ∑ᶠ u : Gen α β × ℤ × (S → ℤ), .single u
      (∑ᶠ r : {r : Disc α β J x u.1 // t + shift w r.1.1 = u.2}, discSign o J r.1) :=
    fun x _ t => (Finsupp.linearCombination_single ℤ _ _).trans (one_smul ℤ _)
  suffices hsub : levelDifferential c Flavour.infinity.levels ∘ₗ
      levelDifferential c Flavour.infinity.levels = 0 from LinearMap.congr_fun hsub v
  refine Finsupp.lhom_ext' fun p => LinearMap.ext_ring ?_
  obtain ⟨⟨x, hx⟩, i, hi⟩ := p
  show levelDifferential c _ (levelDifferential c _ (Finsupp.single (⟨x, hx⟩, ⟨i, hi⟩) 1)) = 0
  have hs : Finsupp.single (x, i, (0 : S → ℤ)) (1 : ℤ) ∈ Finsupp.supported ℤ ℤ
      {t : Gen α β × ℤ × (S → ℤ) | t.1 ∈ G} := Finsupp.single_mem_supported ℤ 1 hx
  have hs' : δ (Finsupp.single (x, i, (0 : S → ℤ)) 1) ∈ Finsupp.supported ℤ ℤ
      {t : Gen α β × ℤ × (S → ℤ) | t.1 ∈ G} := by
    have := h.finite x hx
    have := Fintype.ofFinite (Σ y, Disc α β J x y)
    rw [hδ x hx, finsum_single_sigma (fun y (r : Disc α β J x y) => (i, (0 : S → ℤ)) +
      shift w r.1.1) fun y r => discSign o J r, finsum_eq_sum_of_fintype]
    exact Submodule.sum_mem _ fun r _ => Finsupp.single_mem_supported ℤ _ (h.mem x hx _ r.2)
  have e := forget_single hx (i, (0 : S → ℤ)) 1
  exact (congrArg (fun u => levelDifferential c _ (levelDifferential c _ u)) e.symm).trans
    ((congrArg (levelDifferential c _) (hc.forget_apply h hδ hs).symm).trans
      ((hc.forget_apply h hδ hs').symm.trans
        ((congrArg (forget S G) (h.apply_apply_eq_zero hδ hs)).trans (map_zero _))))

end HasDiscCounts

end FurtherNotions.PlusHomology
