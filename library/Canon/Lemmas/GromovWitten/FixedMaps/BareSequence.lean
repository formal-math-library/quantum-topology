/-
The deformations and obstructions of discs that are joined at their centres.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.DiscModes
import Canon.Lemmas.GromovWitten.TorusKnotBrane.MovingEuler

/-!
# Deformations of discs without a closed part

One invariant disc, or two with a node at their centres, are a map `f : (Σ, ∂Σ) → (X, L)` to the
resolved conifold and the brane of a torus knot by themselves.  The deformations and the
obstructions of the map `f` are the groups `H⁰` and `H¹` of the sheaf of the holomorphic sections of
`f^*TX` with boundary values tangent to `L`.  They and those of the discs `Δ` form an exact sequence

`0 → H⁰(Σ) → T₀X × ∏ H⁰(Δ) → ∏ T₀X → H¹(Σ) → ∏ H¹(Δ) → 0`

of representations of the circle.  So the quotient of the Euler classes of `H⁰(Σ)` and `H¹(Σ)` is
the product of those of the discs, divided by the weights of `T₀X` if there is a node.

## Main definitions

* `GromovWitten.FixedMaps.bareH0`: the group `H⁰(Σ)`, the deformations of `f`.
* `GromovWitten.FixedMaps.bareH1`: the group `H¹(Σ)`, the obstructions of `f`.

## Main results

* `GromovWitten.FixedMaps.movingEuler_bareH0_div`: the quotient of their Euler classes.
-/

open Function Metric Module Set
open GromovWitten.TorusKnotBrane FurtherNotions.TorusKnotBrane

noncomputable section

namespace GromovWitten.FixedMaps

variable {h : ℕ} (P Q : ℕ) (ε : ℝ) (μ : Fin h → ℕ)

/-- The sum of representations of the circles that turn discs of windings `μ`.  When `c` turns the
chart by `c ^ ∏ i, μ i`, it turns the disc `j` by `c ^ ∏ i ≠ j, μ i`. -/
def discsRepresentation {V : Fin h → Type*} [∀ j, AddCommGroup (V j)] [∀ j, Module ℝ (V j)]
    (ρ : ∀ j, Representation ℝ Circle (V j)) : Representation ℝ Circle (∀ j, V j) :=
  piRepresentation fun j => (ρ j).comp (powMonoidHom (∏ i ∈ Finset.univ.erase j, μ i))

/-- The circle acts on the holomorphic sections over the discs. -/
abbrev discsRotation : Representation ℝ Circle (Fin h → puncturedSections) :=
  discsRepresentation μ fun j => sectionRotation P Q (μ j)

/-- The circle acts on the tangent space of `X` at the centres of the discs. -/
def centreRotation : Representation ℝ Circle (Fin 3 → ℂ) :=
  piRepresentation fun i => character (discWeight P Q (∏ j, μ j) i)

theorem centreRotation_apply (c : Circle) (v : Fin 3 → ℂ) (i : Fin 3) (j : Fin h) :
    centreRotation P Q μ c v i =
      ((c ^ ∏ i ∈ Finset.univ.erase j, μ i : Circle) : ℂ) ^ discWeight P Q (μ j) i * v i := by
  have h1 : discWeight P Q (∏ j, μ j) i =
      (∏ i ∈ Finset.univ.erase j, μ i : ℕ) * discWeight P Q (μ j) i := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
    fin_cases i <;> simp [discWeight] <;> ring
  rw [Circle.coe_pow, ← zpow_natCast, ← zpow_mul, ← h1]
  rfl

/-- The sections that extend to the interiors of the discs, where they have one value at the node of
the centres. -/
def bareInner : Subrepresentation (discsRotation P Q μ) where
  toSubmodule :=
    { carrier := {s | ∃ v, ∀ j, ∃ r : (interiorSections P Q (μ j)).toSubmodule,
        r.1 = s j ∧ centreValue P Q (μ j) r = v}
      add_mem' := fun ⟨v, hv⟩ ⟨w, hw⟩ => ⟨v + w, fun j => by
        obtain ⟨r, h1, h2⟩ := hv j
        obtain ⟨q, h3, h4⟩ := hw j
        exact ⟨r + q, congrArg₂ (· + ·) h1 h3, by rw [map_add, h2, h4]⟩⟩
      zero_mem' := ⟨0, fun j => ⟨0, rfl, map_zero _⟩⟩
      smul_mem' := fun a _ ⟨v, hv⟩ => ⟨a • v, fun j => by
        obtain ⟨r, h1, h2⟩ := hv j
        exact ⟨a • r, congrArg (a • ·) h1, by rw [map_smul, h2]⟩⟩ }
  apply_mem_toSubmodule c s := fun ⟨v, hv⟩ => ⟨centreRotation P Q μ c v, fun j => by
    obtain ⟨r, h1, h2⟩ := hv j
    refine ⟨(interiorSections P Q (μ j)).toRepresentation _ r,
      congrArg (sectionRotation P Q (μ j) _) h1, funext fun i => ?_⟩
    rw [centreRotation_apply P Q μ c v i j, ← h2, centreValue_sectionRotation]
    rfl⟩

/-- The sections that extend to the boundaries of the discs, where they are tangent to the brane. -/
def bareOuter : Subrepresentation (discsRotation P Q μ) where
  toSubmodule := Submodule.pi univ fun j => (boundarySections P Q ε (μ j)).toSubmodule
  apply_mem_toSubmodule _ _ hs j hj :=
    (boundarySections P Q ε (μ j)).apply_mem_toSubmodule _ (hs j hj)

/-- The **deformations of the discs** of windings `μ`, joined at their centres: the cohomology group
`H⁰` of the sheaf of the holomorphic sections of `f^*TX` with boundary values tangent to the
brane. -/
def bareH0 : Rep ℝ Circle :=
  .of (X := (bareInner P Q μ ⊓ bareOuter P Q ε μ).toSubmodule)
    (bareInner P Q μ ⊓ bareOuter P Q ε μ).toRepresentation

/-- The **obstructions of the discs** of windings `μ`, joined at their centres: the cohomology group
`H¹` of the sheaf of the holomorphic sections of `f^*TX` with boundary values tangent to the
brane. -/
def bareH1 : Rep ℝ Circle :=
  .of ((discsRotation P Q μ).quotient (bareInner P Q μ ⊔ bareOuter P Q ε μ).toSubmodule
    (bareInner P Q μ ⊔ bareOuter P Q ε μ).apply_mem_toSubmodule)

/-! ### The exact sequence -/

/-- The value of a deformation at the node of the centres, where the disc `j₀` has its centre, and
the restrictions to the discs. -/
def bareRestriction (j₀ : Fin h) :
    bareH0 P Q ε μ →ₗ[ℝ] (Fin 3 → ℂ) × ∀ j, discH0 P Q ε (μ j) :=
  (deformationCentre P Q ε (μ j₀) ∘ₗ LinearMap.proj j₀).prod LinearMap.id ∘ₗ
    { toFun := fun s j => ⟨s.1 j, s.2.1.elim fun _ hv => (hv j).elim fun r hr => hr.1 ▸ r.2,
        s.2.2 j trivial⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

/-- The differences of the values of deformations of the discs at their centres from a tangent
vector of `X`. -/
def bareDifference : ((Fin 3 → ℂ) × ∀ j, discH0 P Q ε (μ j)) →ₗ[ℝ] (Fin h → Fin 3 → ℂ) :=
  LinearMap.pi fun j => deformationCentre P Q ε (μ j) ∘ₗ LinearMap.proj j ∘ₗ LinearMap.snd ℝ _ _ -
    LinearMap.fst ℝ _ _

/-- The obstructions to joining deformations of the discs whose values at the centres differ by
given tangent vectors. -/
def bareConnection : (Fin h → Fin 3 → ℂ) →ₗ[ℝ] bareH1 P Q ε μ :=
  (bareInner P Q μ ⊔ bareOuter P Q ε μ).toSubmodule.mkQ ∘ₗ constantSection.compLeft (Fin h)

/-- The restrictions of the obstructions to the discs. -/
def bareObstruction : bareH1 P Q ε μ →ₗ[ℝ] ∀ j, discH1 P Q ε (μ j) :=
  (bareInner P Q μ ⊔ bareOuter P Q ε μ).toSubmodule.liftQ
    (LinearMap.pi fun j => (interiorSections P Q (μ j) ⊔
      boundarySections P Q ε (μ j)).toSubmodule.mkQ ∘ₗ LinearMap.proj j)
    (sup_le (fun _ ⟨_, hv⟩ => LinearMap.mem_ker.2 (funext fun j =>
        (Submodule.Quotient.mk_eq_zero _).2 (Submodule.mem_sup_left
          ((hv j).elim fun r hr => hr.1.subst r.2))))
      fun _ hs => LinearMap.mem_ker.2 (funext fun j =>
        (Submodule.Quotient.mk_eq_zero _).2 (Submodule.mem_sup_right (hs j trivial))))

variable {P Q ε μ}

/-- The value at the centre of a constant section. -/
theorem exists_constantSection (m : ℕ) (w : Fin 3 → ℂ) :
    ∃ r : (interiorSections P Q m).toSubmodule, r.1 = constantSection w ∧
      centreValue P Q m r = w :=
  ⟨⟨constantSection w, _, differentiableOn_const w, eqOn_constantSection w⟩, rfl,
    centreValue_eq (differentiableOn_const w) (eqOn_constantSection w)⟩

theorem bareRestriction_injective (j₀ : Fin h) : Injective (bareRestriction P Q ε μ j₀) :=
  fun _ _ h => Subtype.ext (funext fun j => congrArg (fun r => (r.2 j).1) h)

theorem exact_bareRestriction (j₀ : Fin h) :
    Exact (bareRestriction P Q ε μ j₀) (bareDifference P Q ε μ) := fun p => by
  refine ⟨fun hp => ?_, ?_⟩
  · have h1 (j) : deformationCentre P Q ε (μ j) (p.2 j) = p.1 := sub_eq_zero.1 (congrFun hp j)
    exact ⟨⟨fun j => (p.2 j).1, ⟨p.1, fun j => ⟨⟨_, (p.2 j).2.1⟩, rfl, h1 j⟩⟩,
      fun j _ => (p.2 j).2.2⟩, Prod.ext (h1 j₀) rfl⟩
  · rintro ⟨s, rfl⟩
    obtain ⟨v, hv⟩ := s.2.1
    have h1 (j) : deformationCentre P Q ε (μ j) ((bareRestriction P Q ε μ j₀ s).2 j) = v := by
      obtain ⟨r, h2, rfl⟩ := hv j
      exact congrArg (centreValue P Q (μ j)) (Subtype.ext h2.symm)
    exact funext fun j => sub_eq_zero.2 ((h1 j).trans (h1 j₀).symm)

theorem exact_bareDifference :
    Exact (bareDifference P Q ε μ) (bareConnection P Q ε μ) := fun w => by
  choose q hq hqw using fun j => exists_constantSection (P := P) (Q := Q) (μ j) (w j)
  refine ⟨fun hw => ?_, ?_⟩
  · obtain ⟨a, ⟨v, hv⟩, b, hb, hab⟩ := Submodule.mem_sup.1 ((Submodule.Quotient.mk_eq_zero _).1 hw)
    choose r hr hrv using hv
    have h1 (j) : (q j - r j).1 = b j := by
      rw [Submodule.coe_sub, hq, hr, sub_eq_iff_eq_add']
      exact (congrFun hab j).symm
    refine ⟨(-v, fun j => ⟨(q j - r j).1, (q j - r j).2, h1 j ▸ hb j trivial⟩), funext fun j => ?_⟩
    refine (congrArg (· - -v) (map_sub (centreValue P Q (μ j)) (q j) (r j))).trans ?_
    rw [hqw, hrv, sub_neg_eq_add, sub_add_cancel]
  · rintro ⟨p, rfl⟩
    refine (Submodule.Quotient.mk_eq_zero _).2 (Submodule.mem_sup.2
      ⟨fun j => (q j).1 - (p.2 j).1, ⟨-p.1, fun j => ⟨q j - ⟨_, (p.2 j).2.1⟩, rfl, ?_⟩⟩,
        fun j => (p.2 j).1, fun j _ => (p.2 j).2.2, funext fun j => ?_⟩)
    · refine (map_sub (centreValue P Q (μ j)) (q j) _).trans ?_
      rw [hqw]
      exact sub_sub_cancel_left _ _
    · exact (sub_add_cancel _ _).trans (hq j)

theorem exact_bareConnection :
    Exact (bareConnection P Q ε μ) (bareObstruction P Q ε μ) := fun x => by
  obtain ⟨s, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  refine ⟨fun hs => ?_, ?_⟩
  · have h1 (j) := Submodule.mem_sup.1 ((Submodule.Quotient.mk_eq_zero _).1 (congrFun hs j))
    choose a ha b hb hab using h1
    choose q hq hqw using fun j => exists_constantSection (P := P) (Q := Q) (μ j)
      (centreValue P Q (μ j) ⟨a j, ha j⟩)
    refine ⟨fun j => centreValue P Q (μ j) ⟨a j, ha j⟩, (Submodule.Quotient.eq _).2
      (Submodule.mem_sup.2 ⟨fun j => (q j).1 - a j, ⟨0, fun j => ⟨q j - ⟨a j, ha j⟩, rfl, ?_⟩⟩,
        -b, fun j _ => neg_mem (hb j), funext fun j => ?_⟩)⟩
    · refine (map_sub (centreValue P Q (μ j)) (q j) _).trans ?_
      rw [hqw, sub_self]
    · refine (congrArg (· - a j + -b j) (hq j)).trans ?_
      rw [← sub_eq_add_neg, sub_sub, hab]
      rfl
  · rintro ⟨w, hw⟩
    rw [← hw]
    exact funext fun j => (Submodule.Quotient.mk_eq_zero _).2 (Submodule.mem_sup_left
      ((exists_constantSection (μ j) (w j)).elim fun r hr => hr.1.subst r.2))

theorem bareObstruction_surjective : Surjective (bareObstruction P Q ε μ) := fun y => by
  choose s hs using fun j => Submodule.Quotient.mk_surjective _ (y j)
  exact ⟨Submodule.Quotient.mk s, funext hs⟩

/-! ### The circle on the exact sequence -/

theorem deformationCentre_rotation (c : Circle) (j : Fin h) (v : discH0 P Q ε (μ j)) :
    deformationCentre P Q ε (μ j)
        ((discH0 P Q ε (μ j)).ρ (c ^ ∏ i ∈ Finset.univ.erase j, μ i) v) =
      centreRotation P Q μ c (deformationCentre P Q ε (μ j) v) := funext fun i =>
  (centreValue_sectionRotation _ ⟨_, v.2.1⟩ i).trans (centreRotation_apply P Q μ c _ i j).symm

theorem bareRestriction_rotation (j₀ : Fin h) (c : Circle) (s : bareH0 P Q ε μ) :
    bareRestriction P Q ε μ j₀ ((bareH0 P Q ε μ).ρ c s) =
      (centreRotation P Q μ).prod (discsRepresentation μ fun j => (discH0 P Q ε (μ j)).ρ) c
        (bareRestriction P Q ε μ j₀ s) := by
  have h1 (j) : (bareRestriction P Q ε μ j₀ ((bareH0 P Q ε μ).ρ c s)).2 j =
      (discH0 P Q ε (μ j)).ρ (c ^ ∏ i ∈ Finset.univ.erase j, μ i)
        ((bareRestriction P Q ε μ j₀ s).2 j) := Subtype.ext rfl
  exact Prod.ext ((congrArg (deformationCentre P Q ε (μ j₀)) (h1 j₀)).trans
    (deformationCentre_rotation c j₀ _)) (funext h1)

theorem constantSection_rotation (c : Circle) (j : Fin h) (w : Fin 3 → ℂ) :
    constantSection (centreRotation P Q μ c w) =
      sectionRotation P Q (μ j) (c ^ ∏ i ∈ Finset.univ.erase j, μ i) (constantSection w) := by
  refine Subtype.ext (funext fun t => ?_)
  by_cases ht : t ∈ puncturedDisc
  · have h1 : centreRotation P Q μ c w =
        rotation P Q ((c ^ ∏ i ∈ Finset.univ.erase j, μ i) ^ μ j) w :=
      funext fun i => (centreRotation_apply P Q μ c w i j).trans
        (rotation_pow_apply _ _ _ _ _ _).symm
    refine (eqOn_constantSection _ ht).trans (h1.trans ?_)
    exact congrArg (rotation P Q _)
      (eqOn_constantSection w ((mul_mem_puncturedDisc _).2 ht)).symm
  · exact ((constantSection _).2.2 t ht).trans
      ((sectionRotation P Q (μ j) _ (constantSection w)).2.2 t ht).symm

theorem bareDifference_rotation (c : Circle) (p : (Fin 3 → ℂ) × ∀ j, discH0 P Q ε (μ j)) :
    bareDifference P Q ε μ (((centreRotation P Q μ).prod
        (discsRepresentation μ fun j => (discH0 P Q ε (μ j)).ρ)) c p) =
      piRepresentation (fun _ => centreRotation P Q μ) c (bareDifference P Q ε μ p) :=
  funext fun j => (congrArg (· - centreRotation P Q μ c p.1)
    (deformationCentre_rotation c j (p.2 j))).trans (map_sub (centreRotation P Q μ c) _ _).symm

theorem bareConnection_rotation (c : Circle) (w : Fin h → Fin 3 → ℂ) :
    bareConnection P Q ε μ (piRepresentation (fun _ => centreRotation P Q μ) c w) =
      (bareH1 P Q ε μ).ρ c (bareConnection P Q ε μ w) :=
  congrArg (bareInner P Q μ ⊔ bareOuter P Q ε μ).toSubmodule.mkQ
    (funext fun j => constantSection_rotation c j (w j))

theorem bareObstruction_rotation (c : Circle) (x : bareH1 P Q ε μ) :
    bareObstruction P Q ε μ ((bareH1 P Q ε μ).ρ c x) =
      discsRepresentation μ (fun j => (discH1 P Q ε (μ j)).ρ) c (bareObstruction P Q ε μ x) := by
  obtain ⟨s, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rfl

theorem differentiableOn_single_zpow (i : Fin 3) (n : ℤ) (a : ℂ) :
    DifferentiableOn ℂ (fun t => (Pi.single i (a * t ^ n) : Fin 3 → ℂ)) puncturedDisc :=
  differentiableOn_pi.2 fun j => by
    rcases eq_or_ne j i with rfl | hj
    · simp only [Pi.single_eq_same]
      exact (differentiableOn_id.zpow (Or.inl fun _ ht => (mem_puncturedDisc.1 ht).2)).const_mul a
    · simp only [Pi.single_eq_of_ne hj]
      exact differentiableOn_const 0

/-- The section `a t ^ n` in the coordinate `i`. -/
def monomialMode (i : Fin 3) (n : ℤ) : ℂ →ₗ[ℝ] puncturedSections where
  toFun a := sectionOf _ (differentiableOn_single_zpow i n a)
  map_add' a b := Subtype.ext (Eq.trans (by simp only [add_mul, Pi.single_add]; rfl)
    (indicator_add puncturedDisc _ _))
  map_smul' r a := Subtype.ext (Eq.trans (by
    simp only [smul_mul_assoc, ← Pi.single_smul]; rfl) (indicator_const_smul puncturedDisc r _))

theorem monomialMode_apply (i : Fin 3) (n : ℤ) (a : ℂ) {t : ℂ} (ht : t ∈ puncturedDisc) :
    (monomialMode i n a).1 t = Pi.single i (a * t ^ n) :=
  sectionOf_apply (differentiableOn_single_zpow i n a) ht

theorem eq_sum_monomialMode {κ : Type*} (S : Finset κ) {s : puncturedSections}
    {n : Fin 3 → κ → ℤ} {c : Fin 3 → κ → ℂ}
    (h : ∀ t ∈ puncturedDisc, ∀ i, s.1 t i = ∑ k ∈ S, c i k * t ^ n i k) :
    s = ∑ i, ∑ k ∈ S, monomialMode i (n i k) (c i k) := by
  refine Subtype.ext (funext fun t => ?_)
  let e : puncturedSections →ₗ[ℝ] (Fin 3 → ℂ) := LinearMap.proj t ∘ₗ Submodule.subtype _
  change e s = e (∑ i, ∑ k ∈ S, monomialMode i (n i k) (c i k))
  by_cases ht : t ∈ puncturedDisc
  · have h1 (i k) : e (monomialMode i (n i k) (c i k)) = Pi.single i (c i k * t ^ n i k) :=
      monomialMode_apply _ _ _ ht
    simp only [map_sum, h1]
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
    exact h t ht i
  · have h1 (r) : e r = 0 := r.2.2 t ht
    rw [h1, h1]

theorem sectionRotation_monomialMode {m : ℕ} (c : Circle) (i : Fin 3) (n : ℤ) (a : ℂ) :
    sectionRotation P Q m c (monomialMode i n a) =
      monomialMode i n ((c : ℂ) ^ (discWeight P Q m i - n) * a) := by
  refine Subtype.ext (funext fun t => ?_)
  by_cases ht : t ∈ puncturedDisc
  · refine (congrArg (rotation P Q (c ^ m)) (monomialMode_apply i n a
      ((mul_mem_puncturedDisc c⁻¹).2 ht))).trans (Eq.trans (funext fun j => ?_)
        (monomialMode_apply i n _ ht).symm)
    rw [rotation_pow_apply]
    rcases eq_or_ne j i with rfl | hj
    · rw [Pi.single_eq_same, Pi.single_eq_same, mul_zpow, Circle.coe_inv, inv_zpow',
        zpow_sub₀ c.coe_ne_zero, zpow_neg]
      ring
    · rw [Pi.single_eq_of_ne hj, Pi.single_eq_of_ne hj, mul_zero]
  · exact ((sectionRotation P Q m c (monomialMode i n a)).2.2 t ht).trans
      ((monomialMode i n _).2.2 t ht).symm

theorem monomialMode_mem (P Q m : ℕ) (i : Fin 3) (n : ℤ) (a : ℂ) :
    monomialMode i n a ∈ ⨆ k, weightPart (sectionRotation P Q m) k :=
  Submodule.mem_iSup_of_mem _ (map_mem_weightPart (ρ := character (discWeight P Q m i - n))
    (fun c a => (sectionRotation_monomialMode c i n a).symm)
      ((weightPart_character _).ge Submodule.mem_top))

theorem constantSection_mem (P Q m : ℕ) (w : Fin 3 → ℂ) :
    constantSection w ∈ ⨆ k, weightPart (sectionRotation P Q m) k := by
  rw [eq_sum_monomialMode (s := constantSection w) {()} (n := 0) (c := fun i _ => w i)
    fun t ht i => by simp [eqOn_constantSection w ht]]
  exact sum_mem fun i _ => sum_mem fun k _ => monomialMode_mem P Q m i _ _

theorem modeSection_mem (P Q m : ℕ) (c : Fin 3 → ℤ → ℂ) :
    modeSection P Q m c ∈ ⨆ k, weightPart (sectionRotation P Q m) k := by
  rw [eq_sum_monomialMode _ fun t ht i => modeSection_apply c ht i]
  exact sum_mem fun i _ => sum_mem fun k _ => monomialMode_mem P Q m i _ _

/-- The deformations of a disc are sums of vectors with weights. -/
theorem iSup_weightPart_discH0 {m : ℕ} (hP : 0 < P) (hQ : 0 < Q) (hm : 0 < m) :
    ⨆ k, weightPart (discH0 P Q ε m).ρ k = ⊤ := by
  refine iSup_weightPart_of_characters (J := Fin (min (P * m) (Q * m) + 1)) (n := fun k => k)
    (L := LinearMap.pi fun k => LinearMap.proj (k : ℕ) ∘ₗ deformationModes P Q ε m)
    ((injective_iff_map_eq_zero _).2 fun v hv => deformationModes_injective hP hQ hm ε
      ((funext fun k => ?_).trans (map_zero _).symm))
    fun c v k => (deformationModes_apply P Q ε m c v k).trans
      (congrArg (· * _) (zpow_natCast (c : ℂ) k).symm)
  rcases Nat.lt_or_ge k (min (P * m) (Q * m) + 1) with hk | hk
  · exact congrFun hv ⟨k, hk⟩
  · exact ((mem_range_deformationModes hP hQ hm).1 ⟨v, rfl⟩).2 k hk

theorem iSup_weightPart_centreRotation : ⨆ k, weightPart (centreRotation P Q μ) k = ⊤ :=
  iSup_weightPart_pi _ fun _ => eq_top_iff.2 ((weightPart_character _).ge.trans (le_iSup _ _))

theorem erase_prod_ne_zero (hμ : ∀ j, 0 < μ j) (j : Fin h) :
    ∏ i ∈ Finset.univ.erase j, μ i ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun i _ => (hμ i).ne'

/-- The obstructions are sums of vectors with weights. -/
theorem iSup_weightPart_bareH1 (hP : 0 < P) (hQ : 0 < Q) (hμ : ∀ j, 0 < μ j) :
    ⨆ k, weightPart (bareH1 P Q ε μ).ρ k = ⊤ := by
  classical
  let q := (bareInner P Q μ ⊔ bareOuter P Q ε μ).toSubmodule.mkQ
  have h1 (j) (r : puncturedSections) (hr : r ∈ ⨆ k, weightPart (sectionRotation P Q (μ j)) k) :
      q (Pi.single j r) ∈ ⨆ k, weightPart (bareH1 P Q ε μ).ρ k := by
    refine (iSup_le fun k v hv => ?_ : _ ≤ (⨆ k, weightPart (bareH1 P Q ε μ).ρ k).comap
      (q ∘ₗ LinearMap.single ℝ _ j)) hr
    refine Submodule.mem_iSup_of_mem _ (map_mem_weightPart (fun c v => ?_)
      ((weightPart_comp_pow _ (erase_prod_ne_zero hμ j) k).ge hv))
    refine congrArg q (funext fun i => ?_)
    change (Pi.single j _ : Fin h → puncturedSections) i = sectionRotation P Q (μ i) _
      ((Pi.single j v : Fin h → puncturedSections) i)
    rcases eq_or_ne i j with rfl | hi
    · rw [Pi.single_eq_same, Pi.single_eq_same]
      rfl
    · rw [Pi.single_eq_of_ne hi, Pi.single_eq_of_ne hi, map_zero]
  refine eq_top_iff.2 fun x _ => ?_
  obtain ⟨s, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  choose c hc using fun j => exists_sub_modeSection_mem hP hQ (hμ j) ε (s j)
  choose a ha b hb hab using fun j => Submodule.mem_sup.1 (hc j)
  choose r hr hrw using fun j => exists_constantSection (P := P) (Q := Q) (μ j)
    (centreValue P Q (μ j) ⟨a j, ha j⟩)
  have h2 : q s = q (fun j => modeSection P Q (μ j) (c j) + (r j).1) := by
    refine (Submodule.Quotient.eq _).2 (Submodule.mem_sup.2 ⟨fun j => a j - (r j).1,
      ⟨0, fun j => ⟨⟨a j, ha j⟩ - r j, rfl, ?_⟩⟩, b, fun j _ => hb j, funext fun j => ?_⟩)
    · refine (map_sub (centreValue P Q (μ j)) _ (r j)).trans ?_
      rw [hrw, sub_self]
    · change a j - (r j).1 + b j = s j - (modeSection P Q (μ j) (c j) + (r j).1)
      rw [sub_add_eq_add_sub, hab, sub_sub]
  change q s ∈ _
  rw [h2, ← Finset.univ_sum_single fun j => modeSection P Q (μ j) (c j) + (r j).1, map_sum]
  exact sum_mem fun j _ => h1 j _ (add_mem (modeSection_mem P Q _ _)
    (hr j ▸ constantSection_mem P Q _ _))

/-! ### The Euler classes -/

variable {K : Type*} [Field K] [CharZero K]

/-- The Euler class of representations of the circles that turn the discs. -/
theorem movingEuler_discsRepresentation {V : Fin h → Type*} [∀ j, AddCommGroup (V j)]
    [∀ j, Module ℝ (V j)] [∀ j, FiniteDimensional ℝ (V j)] (hμ : ∀ j, 0 < μ j)
    (ρ : ∀ j, Representation ℝ Circle (V j)) (v : K) :
    movingEuler (discsRepresentation μ ρ) (v / ∏ j, (μ j : K)) =
      ∏ j, movingEuler (ρ j) (v / μ j) := by
  rw [discsRepresentation, movingEuler_piRepresentation]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [movingEuler_comp_pow _ _ (erase_prod_ne_zero hμ j), ← Finset.mul_prod_erase _ _
    (Finset.mem_univ j), Nat.cast_prod]
  have h1 : ∏ i ∈ Finset.univ.erase j, (μ i : K) ≠ 0 := by
    exact_mod_cast erase_prod_ne_zero hμ j
  congr 1
  field_simp

/-- The Euler class of the tangent space of `X` at the centres. -/
theorem movingEuler_centreRotation (hP : 0 < P) (hQ : 0 < Q) (hμ : ∀ j, 0 < μ j) (v : K) :
    movingEuler (centreRotation P Q μ) (v / ∏ j, (μ j : K)) = P * Q * (P + Q) * v ^ 3 := by
  have hN := Finset.prod_ne_zero_iff.2 fun j (_ : j ∈ Finset.univ) => (hμ j).ne'
  rw [centreRotation, ← Nat.cast_prod]
  generalize ∏ j, μ j = N at hN ⊢
  have h1 (n : ℕ) (m : ℤ) (hm : m.natAbs = n * N) (hn : 0 < n) :
      movingEuler (character m) (v / N) = n * v := by
    rw [movingEuler_character, if_neg (Int.natAbs_ne_zero.1 (hm ▸ Nat.mul_ne_zero hn.ne' hN)), hm,
      Nat.cast_mul, mul_assoc, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hN)]
  rw [movingEuler_piRepresentation, Fin.prod_univ_three,
    h1 Q _ (by simp [discWeight, Int.natAbs_mul]) hQ,
    h1 P _ (by simp [discWeight, Int.natAbs_mul]) hP,
    h1 (P + Q) _ (by simp [discWeight]; norm_cast) (Nat.add_pos_left hP Q)]
  push_cast
  ring

/-- **The Euler classes of the deformations and the obstructions** of discs that are joined at their
centres: those of the discs, and one weight of the tangent space of `X` for each node. -/
theorem movingEuler_bareH0_div (hP : 0 < P) (hQ : 0 < Q) (hμ : ∀ j, 0 < μ j) (h0 : 0 < h) {v : K}
    (hv : v ≠ 0) :
    movingEuler (bareH0 P Q ε μ).ρ (v / ∏ j, (μ j : K)) /
        movingEuler (bareH1 P Q ε μ).ρ (v / ∏ j, (μ j : K)) =
      (∏ j, movingEuler (discH0 P Q ε (μ j)).ρ (v / μ j) /
        movingEuler (discH1 P Q ε (μ j)).ρ (v / μ j)) / (P * Q * (P + Q) * v ^ 3) ^ (h - 1) := by
  have hH0 (j) : FiniteDimensional ℝ (discH0 P Q ε (μ j)) :=
    .equiv (exists_equiv_discH0 hP hQ (hμ j) ε).choose.symm
  have hH1 (j) : FiniteDimensional ℝ (discH1 P Q ε (μ j)) :=
    .equiv (exists_equiv_discH1 hP hQ (hμ j) ε).choose.symm
  have : FiniteDimensional ℝ (bareH1 P Q ε μ) :=
    .of_exact exact_bareConnection bareObstruction_surjective
  have h1 : movingEuler (bareH0 P Q ε μ).ρ (v / ∏ j, (μ j : K)) *
      movingEuler (piRepresentation fun _ : Fin h => centreRotation P Q μ) (v / ∏ j, (μ j : K)) *
      movingEuler (discsRepresentation μ fun j => (discH1 P Q ε (μ j)).ρ) (v / ∏ j, (μ j : K)) =
      movingEuler ((centreRotation P Q μ).prod
        (discsRepresentation μ fun j => (discH0 P Q ε (μ j)).ρ)) (v / ∏ j, (μ j : K)) *
      movingEuler (bareH1 P Q ε μ).ρ (v / ∏ j, (μ j : K)) :=
    movingEuler_of_exact_five _ (bareRestriction_rotation ⟨0, h0⟩) bareDifference_rotation
      bareConnection_rotation bareObstruction_rotation (bareRestriction_injective _)
      (exact_bareRestriction _) exact_bareDifference exact_bareConnection
      bareObstruction_surjective (iSup_weightPart_prod iSup_weightPart_centreRotation
        (iSup_weightPart_pi _ fun j => iSup_weightPart_comp_pow (erase_prod_ne_zero hμ j)
          (iSup_weightPart_discH0 hP hQ (hμ j))))
      (iSup_weightPart_pi _ fun _ => iSup_weightPart_centreRotation)
      (iSup_weightPart_bareH1 hP hQ hμ)
  rw [movingEuler_prod, movingEuler_piRepresentation, movingEuler_discsRepresentation hμ,
    movingEuler_discsRepresentation hμ, movingEuler_centreRotation hP hQ hμ, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin] at h1
  obtain ⟨h, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0.ne'
  have h2 (j) : v / (μ j : K) ≠ 0 := div_ne_zero hv (Nat.cast_ne_zero.2 (hμ j).ne')
  have h3 : v / ∏ j, (μ j : K) ≠ 0 :=
    div_ne_zero hv (Finset.prod_ne_zero_iff.2 fun j _ => Nat.cast_ne_zero.2 (hμ j).ne')
  have h4 : (P * Q * (P + Q) * v ^ 3 : K) ≠ 0 := by
    have := Nat.cast_ne_zero (R := K).2 hP.ne'
    have := Nat.cast_ne_zero (R := K).2 hQ.ne'
    have : (P + Q : K) ≠ 0 := by exact_mod_cast (Nat.add_pos_left hP Q).ne'
    positivity
  have h5 := Finset.prod_ne_zero_iff.2 fun j (_ : j ∈ Finset.univ) =>
    movingEuler_ne_zero (discH1 P Q ε (μ j)).ρ (h2 j)
  rw [Finset.prod_div_distrib, div_div, div_eq_div_iff (movingEuler_ne_zero _ h3)
    (mul_ne_zero h5 (pow_ne_zero _ h4)), Nat.succ_sub_one]
  refine mul_left_cancel₀ h4 ?_
  rw [pow_succ] at h1
  linear_combination h1

/-- The circle fixes no obstruction. -/
theorem weightPart_zero_bareH1 (hP : 0 < P) (hQ : 0 < Q) (hμ : ∀ j, 0 < μ j) :
    weightPart (bareH1 P Q ε μ).ρ 0 = ⊥ := by
  have hN := Finset.prod_pos fun j (_ : j ∈ Finset.univ) => hμ j
  have hT (v) (hv : v ∈ weightPart (centreRotation P Q μ) 0) : v = 0 := funext fun i => by
    have h1 : discWeight P Q (∏ j, μ j) i ≠ 0 := by
      generalize ∏ j, μ j = N at hN ⊢
      fin_cases i <;> simp [discWeight, hP.ne', hQ.ne', hN.ne']
      omega
    exact (Submodule.eq_bot_iff _).1 (weightPart_character_of_ne (Int.natAbs_ne_zero.2 h1).symm) _
      ((mem_weightPart_pi _).1 hv i)
  refine (Submodule.eq_bot_iff _).2 fun x hx => ?_
  have h1 : bareObstruction P Q ε μ x = 0 := funext fun j => by
    have h2 := (mem_weightPart_pi _).1 (map_mem_weightPart bareObstruction_rotation hx) j
    rw [← mul_zero (∏ i ∈ Finset.univ.erase j, μ i),
      weightPart_comp_pow _ (erase_prod_ne_zero hμ j)] at h2
    have : FiniteDimensional ℝ (discH1 P Q ε (μ j)) :=
      .equiv (exists_equiv_discH1 hP hQ (hμ j) ε).choose.symm
    exact (Submodule.eq_bot_iff _).1 (Submodule.finrank_eq_zero.1
      ((finrank_weightPart_discH1 hP hQ (hμ j) ε 0).trans (by simp))) _ h2
  obtain ⟨w, rfl⟩ := (exact_bareConnection x).1 h1
  obtain ⟨u, hu, h3⟩ := exists_mem_weightPart bareConnection_rotation
    (iSup_weightPart_pi _ fun _ => iSup_weightPart_centreRotation) hx
  have h4 : u = 0 := funext fun j => hT _ ((mem_weightPart_pi _).1 hu j)
  rw [← h3, h4, map_zero]

end GromovWitten.FixedMaps
