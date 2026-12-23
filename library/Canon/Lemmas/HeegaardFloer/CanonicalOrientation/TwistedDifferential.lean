/-
The differentials of the twisted and the untwisted complex as sums over discs.
-/
import Canon.Lemmas.FloerAnalysis.Flavours.LevelExact
import Canon.Lemmas.HeegaardFloer.CanonicalOrientation.ClassShift

/-!
# The differentials as sums over discs

Between generators joined by finitely many discs of index one the coefficients of the totally
twisted complex `CF^∞` and those of the untwisted one are finite sums over the discs.  The square of
the twisted differential is zero when the signs of the pairs of discs cancel shift by shift.

## Main definitions and results

* `HeegaardFloer.twistedDifferential`: the twisted complex of two families of circles.
* `HeegaardFloer.twistedDifferential_single`, `HeegaardFloer.levelDifferential_single`: the sums.
* `HeegaardFloer.twistedDifferential_sq`: the square of the twisted differential.
-/

open Set FloerAnalysis FloerAnalysis.Degeneration
open scoped Manifold ContDiff

noncomputable section

namespace HeegaardFloer

/-- A coordinate of the differential on a generator. -/
private theorem levelDifferential_single_apply {R : Type*} [CommRing R] {G : Type*} {L : Set ℤ}
    {c : G → G → ℤ → R} [Finite G]
    (hfin : ∀ x y, ∀ i ∈ L, {k | k ∈ L ∧ c x y (i - k) ≠ 0}.Finite) (x : G) (i : L) (r : R)
    (y : G) (k : L) :
    levelDifferential c L (Finsupp.single (x, i) r) (y, k) = r * c x y ((i : ℤ) - k) := by
  have hs : (Function.support fun p : G × L =>
      Finsupp.single p (c x p.1 ((i : ℤ) - p.2))).Finite := by
    refine Set.Finite.subset ((((Set.finite_univ (α := G)).prod
      (Set.finite_iUnion fun y => hfin x y i i.2))).preimage
        (f := fun p : G × L => (p.1, (p.2 : ℤ))) ?_) fun p hp =>
      ⟨trivial, Set.mem_iUnion.2 ⟨p.1, p.2.2, fun e => hp (by simp [e])⟩⟩
    exact fun p _ q _ e => Prod.ext (congrArg Prod.fst e :) (Subtype.ext (congrArg Prod.snd e :))
  simp only [levelDifferential, Finsupp.linearCombination_single, Finsupp.smul_apply, smul_eq_mul]
  congr 1
  have := (Finsupp.applyAddHom (y, k)).map_finsum hs
  simp only [Finsupp.applyAddHom_apply] at this
  rw [this, finsum_eq_single _ (y, k) fun p hp => Finsupp.single_eq_of_ne hp.symm,
    Finsupp.single_eq_same]

/-- Finitely many multiplicities make the sums of the differential finite on any levels. -/
private theorem finite_of_finite {R : Type*} [CommRing R] {G : Type*} {c : G → G → ℤ → R}
    (hf : ∀ x y, {n | c x y n ≠ 0}.Finite) (L : Set ℤ) (x y : G) (i : ℤ) :
    {k | k ∈ L ∧ c x y (i - k) ≠ 0}.Finite :=
  ((hf x y).image fun n => i - n).subset fun k hk => ⟨i - k, hk.2, sub_sub_cancel _ _⟩

/-- A sum over classes of sums over their discs is a sum over all discs. -/
theorem finsum_ite_finsum_mem {C O : Type*} {E : C → Set O} {P Q : C → Prop}
    [∀ φ, Decidable (P φ ∧ Q φ)] [Finite (Σ φ : {φ // P φ}, E φ.1)] (w : C → O → ℤ) :
    ∑ᶠ φ, (if P φ ∧ Q φ then ∑ᶠ o ∈ E φ, w φ o else 0) =
      ∑ᶠ τ : {τ : Σ φ : {φ // P φ}, E φ.1 // Q τ.1.1}, w τ.1.1.1 τ.1.2.1 := by
  classical
  have := Fintype.ofFinite {τ : Σ φ : {φ // P φ}, E φ.1 // Q τ.1.1}
  conv_rhs => rw [finsum_eq_sum_of_fintype]
  rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.univ.image
      fun τ : {τ : Σ φ : {φ // P φ}, E φ.1 // Q τ.1.1} => τ.1.1.1)
      (g := fun τ => τ.1.1.1) fun τ hτ => Finset.mem_image_of_mem _ hτ,
    finsum_eq_sum_of_support_subset]
  · refine Finset.sum_congr rfl fun φ hφ => ?_
    obtain ⟨τ₀, -, rfl⟩ := Finset.mem_image.1 hφ
    rw [if_pos ⟨τ₀.1.1.2, τ₀.2⟩, ← finsum_set_coe_eq_finsum_mem,
      Finset.sum_subtype (p := fun τ => τ.1.1.1 = τ₀.1.1.1) _ (by simp), ← finsum_eq_sum_of_fintype]
    refine finsum_eq_of_bijective (fun o => ⟨⟨⟨τ₀.1.1, o⟩, τ₀.2⟩, rfl⟩)
      ⟨fun o o' h => by simpa using h, ?_⟩ fun o => rfl
    rintro ⟨⟨⟨⟨φ, hP⟩, o⟩, hQ⟩, h⟩
    obtain ⟨⟨⟨φ', hP'⟩, o'⟩, hQ'⟩ := τ₀
    obtain rfl : φ = φ' := h
    exact ⟨o, rfl⟩
  · intro φ hne
    rw [Function.mem_support] at hne
    split_ifs at hne with h
    · obtain ⟨o, ho, -⟩ := exists_ne_zero_of_finsum_mem_ne_zero hne
      exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨⟨⟨⟨φ, h.1⟩, o, ho⟩, h.2⟩, Finset.mem_univ _, rfl⟩)
    · exact absurd rfl hne

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {α β : Fin d → Circle → S} {z : S}
  (hα : CurveFamily.IsCurveFamily α) (hβ : CurveFamily.IsCurveFamily β)
  (hαβ : CurveFamily.Crosses α β) (hz : z ∈ offCurves (range ∘ α) (range ∘ β))
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
  (hJ : ∀ (x y : Gen α β) (τ : Disc α β J x y), 0 ≤ classMultiplicity τ.1.1 z)
  (w : ∀ x y : Gen α β, Cls α β x y →
    Set C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace S d) → ℤ)

include hα hβ hαβ hz hJ

/-- The coefficient from a triple to another is the sum of the signs of the discs that shift the one
to the other. -/
theorem twistedCount_eq {x y : Gen α β} [Finite (Disc α β J x y)] (t u : ℤ × (S → ℤ)) :
    AnalyticDiagram.twistedInfinityDifferential.count SymmetricProductSpace.mk (range ∘ α)
        (range ∘ β) z J w (x, t) (y, u) =
      ∑ᶠ τ : {τ : Disc α β J x y // u = t + classShift z τ.1.1}, w x y τ.1.1.1 τ.1.2.1 := by
  classical
  unfold AnalyticDiagram.twistedInfinityDifferential.count
  split_ifs with h
  · have : IsEmpty {τ : Disc α β J x y // u = t + classShift z τ.1.1} := by
      refine ⟨fun ⟨τ, hτ⟩ => ?_⟩
      have h1 := hJ x y τ
      have h2 := congrArg Prod.fst hτ
      simp only [classShift, Prod.fst_add] at h2 h
      omega
    exact (finsum_of_isEmpty _).symm
  · have : Finite (Σ φ : {φ : Cls α β x y // IsMaslovIndex (range ∘ α) (range ∘ β) φ 1},
        Orbits α β J φ.1) := inferInstanceAs (Finite (Disc α β J x y))
    refine Eq.trans (finsum_congr fun φ => if_congr
      (isCounted_and_carriesDomain_iff hα hβ hαβ hz φ t u) rfl rfl) ?_
    exact finsum_ite_finsum_mem (C := Cls α β x y) (E := fun φ => Orbits α β J φ)
      (P := fun φ => IsMaslovIndex (range ∘ α) (range ∘ β) φ 1)
      (Q := fun φ => u = t + classShift z φ) (w x y)

omit hα hβ hαβ hz hJ in
variable (α β z J) in
/-- The differential of the twisted complex of two families of circles. -/
def twistedDifferential (G : Set (Gen α β)) : Module.End ℤ (Gen α β × ℤ × (S → ℤ) →₀ ℤ) :=
  AnalyticDiagram.twistedInfinityDifferential.model SymmetricProductSpace.mk (range ∘ α)
    (range ∘ β) z J w G

/-- The differential of the twisted complex on a triple. -/
theorem twistedDifferential_single [Finite (Gen α β)] {G : Set (Gen α β)} {x : Gen α β}
    (hfin : ∀ y ∈ G, Finite (Disc α β J x y)) (t : ℤ × (S → ℤ)) (r : ℤ) :
    twistedDifferential α β z J w G (Finsupp.single (x, t) r) =
      ∑ᶠ τ : Σ y : G, Disc α β J x y.1,
        Finsupp.single (τ.1.1, t + classShift z τ.2.1.1) (r * w x τ.1.1 τ.2.1.1 τ.2.2.1) := by
  classical
  have := fun y : G => hfin y.1 y.2
  have := Fintype.ofFinite (Σ y : G, Disc α β J x y.1)
  let e : (Σ y : G, Disc α β J x y.1) → Gen α β × ℤ × (S → ℤ) :=
    fun τ => (τ.1.1, t + classShift z τ.2.1.1)
  let F : Gen α β × ℤ × (S → ℤ) → ℤ := AnalyticDiagram.twistedInfinityDifferential.count
    SymmetricProductSpace.mk (range ∘ α) (range ∘ β) z J w (x, t)
  have hF (y : G) (u : ℤ × (S → ℤ)) : F (y, u) =
      ∑ᶠ τ : {τ : Disc α β J x y.1 // u = t + classShift z τ.1.1}, w x y.1 τ.1.1.1 τ.1.2.1 :=
    twistedCount_eq hα hβ hαβ hz hJ w t u
  change AnalyticDiagram.twistedInfinityDifferential.model SymmetricProductSpace.mk (range ∘ α)
    (range ∘ β) z J w G (Finsupp.single (x, t) r) = _
  refine (Finsupp.linearCombination_single ℤ r (x, t)).trans ?_
  change r • ∑ᶠ u : Gen α β × ℤ × (S → ℤ), Finsupp.single u (if u.1 ∈ G then F u else 0) = _
  conv_rhs => rw [finsum_eq_sum_of_fintype]
  rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.univ.image e) (g := e)
    fun τ hτ => Finset.mem_image_of_mem _ hτ,
    finsum_eq_sum_of_support_subset (s := Finset.univ.image e), Finset.smul_sum]
  · refine Finset.sum_congr rfl fun u hu => ?_
    obtain ⟨τ₀, -, rfl⟩ := Finset.mem_image.1 hu
    have h1 : F (e τ₀) = ∑ τ with e τ = e τ₀, w x τ.1.1 τ.2.1.1 τ.2.2.1 := by
      rw [hF τ₀.1, Finset.sum_subtype (p := fun τ => e τ = e τ₀) _ (by simp),
        ← finsum_eq_sum_of_fintype]
      refine finsum_eq_of_bijective (fun τ => ⟨⟨τ₀.1, τ.1⟩, Prod.ext rfl τ.2.symm⟩)
        ⟨fun τ τ' h => Subtype.ext (by simpa using h), ?_⟩ fun τ => rfl
      rintro ⟨⟨⟨y, hy⟩, τ⟩, h⟩
      obtain ⟨⟨y', hy'⟩, τ'⟩ := τ₀
      obtain rfl : y = y' := congrArg Prod.fst h
      exact ⟨⟨τ, (congrArg Prod.snd h).symm⟩, rfl⟩
    rw [if_pos τ₀.1.2, h1, Finsupp.smul_single, smul_eq_mul, Finset.mul_sum,
      ← Finsupp.singleAddHom_apply, map_sum]
    exact Finset.sum_congr rfl fun τ hτ => by rw [← (Finset.mem_filter.1 hτ).2]; rfl
  · intro u hu
    rw [Function.mem_support] at hu
    split_ifs at hu with hG
    · obtain ⟨τ⟩ : Nonempty {τ : Disc α β J x u.1 // u.2 = t + classShift z τ.1.1} := by
        by_contra hc
        rw [not_nonempty_iff] at hc
        exact hu (by rw [hF ⟨u.1, hG⟩ u.2, finsum_of_isEmpty, Finsupp.single_zero])
      exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨⟨⟨u.1, hG⟩, τ.1⟩, Finset.mem_univ _,
        Prod.ext rfl τ.2.symm⟩)
    · exact absurd (Finsupp.single_zero u) hu

omit hα hβ hαβ hz hJ in
/-- A coordinate of a finite sum of multiples of basis elements. -/
theorem finsum_single_apply {ι B : Type*} [Finite ι] (a : ι → B) (c : ι → ℤ) (q : B) :
    (∑ᶠ i, Finsupp.single (a i) (c i)) q = ∑ᶠ i : {i // a i = q}, c i.1 := by
  classical
  have := Fintype.ofFinite ι
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, Finsupp.finsetSum_apply]
  simp only [Finsupp.single_apply]
  rw [← Finset.sum_filter]
  exact Finset.sum_subtype _ (by simp) _

/-- The square of the twisted differential is zero on a triple when the signs of the pairs of discs
of each shift cancel. -/
theorem twistedDifferential_sq [Finite (Gen α β)] {G : Set (Gen α β)}
    (hfin : ∀ x ∈ G, ∀ y ∈ G, Finite (Disc α β J x y))
    (hG : ∀ x ∈ G, ∀ y, Nonempty (Cls α β x y) → y ∈ G) {x : Gen α β} (hx : x ∈ G)
    (hw : ∀ (v : Gen α β) (g : ℤ × (S → ℤ)),
      ∑ᶠ c : {c : Composable α β J x v // classShift z (glue c) = g},
        w x c.1.1 c.1.2.1.1.1 c.1.2.1.2.1 * w c.1.1 v c.1.2.2.1.1 c.1.2.2.2.1 = 0)
    (t : ℤ × (S → ℤ)) (r : ℤ) :
    twistedDifferential α β z J w G (twistedDifferential α β z J w G (Finsupp.single (x, t) r)) =
      0 := by
  classical
  have := fun y : G => hfin x hx y.1 y.2
  have := fun y v : G => hfin y.1 y.2 v.1 v.2
  have := Fintype.ofFinite (Σ y : G, Disc α β J x y.1)
  have := fun y : G => Fintype.ofFinite (Σ v : G, Disc α β J y.1 v.1)
  rw [twistedDifferential_single hα hβ hαβ hz hJ w (hfin x hx), finsum_eq_sum_of_fintype, map_sum]
  rw [Finset.sum_congr rfl fun τ _ => (twistedDifferential_single hα hβ hαβ hz hJ w
    (hfin τ.1.1 τ.1.2) _ _).trans (finsum_eq_sum_of_fintype _), Finset.sum_sigma',
    Finset.univ_sigma_univ, ← finsum_eq_sum_of_fintype]
  refine Finsupp.ext fun ⟨v, u⟩ => ?_
  rw [finsum_single_apply, Finsupp.zero_apply]
  by_cases hv : v ∈ G
  · have h1 := (smul_finsum r fun c : {c : Composable α β J x v // classShift z (glue c) = u - t} =>
      w x c.1.1 c.1.2.1.1.1 c.1.2.1.2.1 * w c.1.1 v c.1.2.2.1.1 c.1.2.2.2.1).symm
    rw [hw v (u - t), smul_zero] at h1
    rw [← h1]
    have hc (c : Composable α β J x v) : classShift z (glue c) = u - t ↔
        t + classShift z c.2.1.1.1 + classShift z c.2.2.1.1 = u := by
      rw [show classShift z (glue c) = _ from classShift_juxtapose hz c.2.1.1.1 c.2.2.1.1,
        eq_sub_iff_add_eq', add_assoc]
    let e : {c : Composable α β J x v // classShift z (glue c) = u - t} →
        {i : Σ τ : Σ y : G, Disc α β J x y.1, Σ v : G, Disc α β J τ.1.1 v.1 //
          (i.2.1.1, t + classShift z i.1.2.1.1 + classShift z i.2.2.1.1) = (v, u)} := fun c =>
      ⟨⟨⟨⟨c.1.1, hG x hx _ ⟨c.1.2.1.1.1⟩⟩, c.1.2.1⟩, ⟨⟨v, hv⟩, c.1.2.2⟩⟩,
        Prod.ext rfl ((hc c.1).1 c.2)⟩
    refine (finsum_eq_of_bijective e ⟨fun c c' h => ?_, ?_⟩ fun c => ?_).symm
    · obtain ⟨⟨y, τ, τ'⟩, hc⟩ := c
      obtain ⟨⟨y', σ, σ'⟩, hc'⟩ := c'
      simp only [e, Subtype.mk.injEq, Sigma.mk.injEq] at h
      obtain ⟨⟨rfl, h3⟩, h4⟩ := h
      obtain rfl := eq_of_heq h3
      simp only [heq_eq_eq, Sigma.mk.injEq, true_and] at h4
      obtain rfl := h4
      rfl
    · rintro ⟨⟨⟨⟨y, hy⟩, τ⟩, ⟨⟨v', hv'⟩, τ'⟩⟩, h⟩
      obtain rfl : v' = v := congrArg Prod.fst h
      exact ⟨⟨⟨y, τ, τ'⟩, (hc ⟨y, τ, τ'⟩).2 (congrArg Prod.snd h)⟩, rfl⟩
    · simp only [smul_eq_mul, mul_assoc, e]
  · refine @finsum_of_isEmpty _ _ _ ⟨fun c => hv ?_⟩ _
    have h : c.1.2.1.1 = v := congrArg Prod.fst c.2
    exact h ▸ c.1.2.1.2

/-- The coefficient of the untwisted complex is the sum of the signs of the discs of one
multiplicity. -/
theorem integralCount_eq {x y : Gen α β} [Finite (Disc α β J x y)] (n : ℤ) :
    AnalyticDiagram.integralHomology.count SymmetricProductSpace.mk (range ∘ α) (range ∘ β) z J x y
        (w x y) n =
      ∑ᶠ τ : {τ : Disc α β J x y // classMultiplicity τ.1.1 z = n}, w x y τ.1.1.1 τ.1.2.1 := by
  classical
  unfold AnalyticDiagram.integralHomology.count
  split_ifs with h
  · have : IsEmpty {τ : Disc α β J x y // classMultiplicity τ.1.1 z = n} :=
      ⟨fun ⟨τ, hτ⟩ => absurd (hJ x y τ) (by omega)⟩
    exact (finsum_of_isEmpty _).symm
  · have : Finite (Σ φ : {φ : Cls α β x y // IsMaslovIndex (range ∘ α) (range ∘ β) φ 1},
        Orbits α β J φ.1) := inferInstanceAs (Finite (Disc α β J x y))
    have hiff (φ : Cls α β x y) : AnalyticDiagram.integralHomology.IsCounted
        SymmetricProductSpace.mk (range ∘ α) (range ∘ β) z φ n ↔
          IsMaslovIndex (range ∘ α) (range ∘ β) φ 1 ∧ classMultiplicity φ z = n := by
      have hd := isDomain_classMultiplicity φ z hz
      refine ⟨fun h => ⟨(h.1 1).2 rfl, (h.2 _).1 ((hd _).2 rfl)⟩, fun h => ⟨fun μ =>
        ⟨fun h' => ?_, fun h' => h' ▸ h.1⟩, fun k => (hd k).trans (by rw [h.2])⟩⟩
      exact (DiagramClasses.existsUnique_hasClassMaslovIndex hα hβ hαβ φ).unique h' h.1
    refine Eq.trans (finsum_congr fun φ => if_congr (hiff φ) rfl rfl) ?_
    exact finsum_ite_finsum_mem (C := Cls α β x y) (E := fun φ => Orbits α β J φ)
      (P := fun φ => IsMaslovIndex (range ∘ α) (range ∘ β) φ 1)
      (Q := fun φ => classMultiplicity φ z = n) (w x y)

omit hα hβ hαβ hz hJ

variable {w} {G : Set (Gen α β)} {c : G → G → ℤ → ℤ}
  (hfin : ∀ x ∈ G, ∀ y ∈ G, Finite (Disc α β J x y))
  (hc : ∀ x y n, c x y n =
    ∑ᶠ τ : {τ : Disc α β J x.1 y.1 // classMultiplicity τ.1.1 z = n}, w x.1 y.1 τ.1.1.1 τ.1.2.1)

include hfin hc

/-- Finitely many discs have finitely many multiplicities. -/
theorem finite_of_count (x y : G) : {n | c x y n ≠ 0}.Finite := by
  have := hfin x.1 x.2 y.1 y.2
  refine (finite_range fun τ : Disc α β J x.1 y.1 => classMultiplicity τ.1.1 z).subset
    fun n hn => ?_
  obtain ⟨τ⟩ : Nonempty {τ : Disc α β J x.1 y.1 // classMultiplicity τ.1.1 z = n} := by
    by_contra h
    rw [not_nonempty_iff] at h
    exact hn ((hc x y n).trans (finsum_of_isEmpty _))
  exact ⟨τ.1, τ.2⟩

/-- The differential of the untwisted complex on a basis element. -/
theorem levelDifferential_single [Finite (Gen α β)] (x : G) (i r : ℤ) :
    levelDifferential c Flavour.infinity.levels (Finsupp.single (x, ⟨i, trivial⟩) r) =
      ∑ᶠ τ : Σ y : G, Disc α β J x.1 y.1,
        Finsupp.single (τ.1, ⟨i - classMultiplicity τ.2.1.1 z, trivial⟩)
          (r * w x.1 τ.1.1 τ.2.1.1 τ.2.2.1) := by
  have := fun y : G => hfin x.1 x.2 y.1 y.2
  refine Finsupp.ext fun ⟨y, k, hk⟩ => ?_
  rw [finsum_single_apply]
  refine (levelDifferential_single_apply (L := Flavour.infinity.levels)
    (fun x y i _ => finite_of_finite (finite_of_count hfin hc) _ x y i) x
    ⟨i, trivial⟩ r y ⟨k, hk⟩).trans ?_
  rw [hc, ← smul_eq_mul, smul_finsum]
  let e : {τ : Disc α β J x.1 y.1 // classMultiplicity τ.1.1 z = i - k} →
      {τ : Σ y : G, Disc α β J x.1 y.1 // ((τ.1, ⟨i - classMultiplicity τ.2.1.1 z, trivial⟩) :
        G × Flavour.infinity.levels) = (y, ⟨k, hk⟩)} := fun τ =>
    ⟨⟨y, τ.1⟩, Prod.ext rfl (Subtype.ext (sub_eq_iff_eq_add.2 (eq_add_of_sub_eq' τ.2.symm)))⟩
  refine finsum_eq_of_bijective e ⟨fun τ τ' h => ?_, ?_⟩ fun τ => rfl
  · simpa [e, Subtype.ext_iff] using h
  · rintro ⟨⟨y', τ⟩, h⟩
    obtain rfl : y' = y := congrArg Prod.fst h
    have h1 : i - classMultiplicity τ.1.1 z = k := congrArg (fun p => (p.2 : ℤ)) h
    exact ⟨⟨τ, show classMultiplicity τ.1.1 z = i - k by omega⟩, rfl⟩

end HeegaardFloer

end
