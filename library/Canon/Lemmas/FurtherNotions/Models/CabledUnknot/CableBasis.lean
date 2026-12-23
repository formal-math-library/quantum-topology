/-
A basis of the homology of the cables of the unknot on which the cobordisms of cables are known.
-/
import Canon.Lasagna.CabledKhR
import Canon.Lemmas.FurtherNotions.Models.CabledUnknot.BornFactor
import Canon.Lemmas.FurtherNotions.Models.CabledUnknot.BraidDots
import Canon.Lemmas.FurtherNotions.Models.CabledUnknot.DiscBasis
import Canon.Lemmas.FurtherNotions.Models.CabledUnknot.DiscBraid
import Canon.Lemmas.FurtherNotions.Models.CabledUnknot.DiscDegree
import Canon.Lemmas.FurtherNotions.Models.CabledUnknot.DotBasis
import Canon.Models.StatementNotions.DotSlide.UnknotClasses
import Canon.Models.StatementNotions.Torus.Doubling

/-!
# The cables of the unknot

The cable of the unknot with framing `0` bounds parallel discs.  The discs with dots on the sets of
parallels are a basis of the `gl₂` homology of the cable.  Braids permute it, the cobordism `⌣ ∘ ⌢`
adds the exchange of the pair, and dotted annuli add the pair with dots on both discs.

## Main results

* `FurtherNotions.exists_dotBasis`: the basis.
-/

open scoped Manifold ContDiff Topology DirectSum
open Metric Set Function AlgebraicTopology
open Lasagna StatementNotions
open Knot.SphereTube (tube)

noncomputable section

namespace Lasagna

attribute [local instance] optionOrder

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {T : Knot.Tube L} {k : (Fin m → ℕ) × (Fin m → ℕ)} {i : Fin m}

/-- A map with one ball whose surface has Euler characteristic zero keeps the bidegree. -/
theorem Theory.exists_totalMap_of {R : Type} [CommRing R] {N : ℕ} (A : Theory.{0} R N)
    {K K' : SphereLink} (D : Diagram (fun _ : Unit => K) K')
    (hD : eulerCharacteristic D.surface.carrier = 0) (d : ℤ × ℤ) (v : A.space K d) :
    ∃ w, A.totalMap D (DirectSum.of (fun q => A.space K q) d v) =
      DirectSum.of (fun q => A.space K' q) d w := by
  have hdeg : (D.surface.degree N fun _ : Unit => d) = d := by simp [Surface.degree, hD]
  have key : ∀ {i j : ℤ × ℤ}, i = j → ∀ y : A.space K' i,
      ∃ w, DirectSum.of (fun q => A.space K' q) i y = DirectSum.of (fun q => A.space K' q) j w := by
    rintro i _ rfl y
    exact ⟨y, rfl⟩
  rw [Theory.totalMap_of]
  exact key hdeg _

/-- **A bare annulus keeps the bidegree.** -/
theorem Theory.exists_bareMap_of {R : Type} [CommRing R] {N : ℕ} (A : Theory.{0} R N) (d : ℤ × ℤ)
    (v : A.space (cable T k) d) :
    ∃ w, A.bareMap T k i (DirectSum.of (fun q => A.space (cable T k) q) d v) =
      DirectSum.of (fun q => A.space (cable T (addPair k i)) q) d w := by
  obtain ⟨D, hb, hS⟩ := Shape.exists_roundLayer T k i
  rw [← A.totalMap_eq_bareMap_of_roundShape D hb hS]
  refine A.exists_totalMap_of D ?_ d v
  rw [hS.carrier_eq, Shape.carrier_roundShape]
  exact (annuli_euler T k i).2.2

end Lasagna

namespace FurtherNotions

/-- The coordinates of a homogeneous vector are zero at basis vectors of another degree. -/
theorem repr_of_eq_zero {F ι D : Type*} [Field F] [DecidableEq D] {M : D → Type*}
    [∀ d, AddCommGroup (M d)] [∀ d, Module F (M d)] (b : Module.Basis ι F (⨁ d, M d)) {δ : ι → D}
    (hb : ∀ s, ∃ v, b s = DirectSum.of M (δ s) v) {d : D} (v : M d) {s : ι} (hs : δ s ≠ d) :
    b.repr (DirectSum.of M d v) s = 0 := by
  let π : (⨁ d, M d) →ₗ[F] ⨁ d, M d := DirectSum.lof F D M d ∘ₗ DirectSum.component F D M d
  have hπ : ∀ {e : D} (w : M e), π (DirectSum.of M e w) = if e = d then DirectSum.of M e w else 0 :=
    fun {e} w => by
      rw [LinearMap.comp_apply, ← DirectSum.apply_eq_component]
      split_ifs with h
      · subst h
        rw [DirectSum.of_eq_same, DirectSum.lof_eq_of]
      · rw [DirectSum.of_eq_of_ne _ _ _ (Ne.symm h), map_zero]
  have h : b.coord s ∘ₗ π = 0 := b.ext fun t => by
    obtain ⟨w, hw⟩ := hb t
    rw [LinearMap.comp_apply, hw, hπ]
    split_ifs with ht
    · have : s ≠ t := fun e => hs (e ▸ ht)
      rw [← hw, b.coord_apply, b.repr_self, Finsupp.single_eq_of_ne this]
      rfl
    · rw [map_zero]
      rfl
  have := LinearMap.congr_fun h (DirectSum.of M d v)
  rw [LinearMap.comp_apply, hπ, if_pos rfl] at this
  exact this

variable {k : Type} [Field k] [CharZero k] {A : Theory.{0} k 2}

/-- **The basis of dotted discs** and the maps of the cobordisms of cables on it. -/
theorem exists_dotBasis (hA : A.HasUnlinkValues) :
    ∃ b : ∀ c : (Fin 1 → ℕ) × (Fin 1 → ℕ),
        Module.Basis (Finset (Strand c)) k (⨁ d, A.space (cable (tube 0) c) d),
      (∀ c s, ∃ v, b c s = DirectSum.of (fun q => A.space (cable (tube 0) c) q)
        (0, 2 * (s.card : ℤ) - Fintype.card (Strand c)) v) ∧
      (∀ c (β : CableBraid c) (E : Diagram (fun _ : Unit => cable (tube 0) c) (cable (tube 0) c)),
        E.IsBraid (tube 0) β → ∀ s, A.totalMap E (b c s) =
          b c (s.map β.perm.onStrands.toEmbedding)) ∧
      (∀ c i (E : Diagram (fun _ : Unit => cable (tube 0) (addPair c i))
          (cable (tube 0) (addPair c i))), IsCapCup (tube 0) i E → ∀ s, A.totalMap E (b _ s) =
        if Strand.newPos c i ∈ s ↔ Strand.newNeg c i ∈ s then 0 else b _ s +
          b _ (s.map (Equiv.swap (Strand.newPos c i) (Strand.newNeg c i)).toEmbedding)) ∧
      ∀ c i, ∃ μ : k, μ ≠ 0 ∧ ∀ E x, FurtherTheory.IsDottedAnnulusCobordism A (tube 0) i E x →
        ∀ s, A.dotMap E x (b c s) = μ • b (addPair c i) (insert (Strand.newPos c i)
          (insert (Strand.newNeg c i) (s.map ⟨Strand.old i, Strand.old_injective⟩))) := by
  obtain ⟨x, hx⟩ := hA.exists_isDot
  have hev : Even ((0 : ℤ), ((2 : ℕ) : ℤ) - 1).1 := Even.zero
  choose W P hW hWn hP0 hXP hlin hspan using exists_discBasis_of_isDot (A := A) hA hx
  let b : ∀ c : (Fin 1 → ℕ) × (Fin 1 → ℕ),
      Module.Basis (Finset (Strand c)) k (⨁ d, A.space (cable (tube 0) c) d) := fun c =>
    Module.Basis.mk (hlin c) fun v _ => hspan c v
  have hb : ∀ c s, b c s = P c s (ballFreeClass A (W c)) := fun c s => Module.Basis.mk_apply _ _ s
  have hb0 : ∀ c, b c ∅ = ballFreeClass A (W c) := fun c => by rw [hb, hP0, Module.End.one_apply]
  have hX : ∀ c a s, A.strandDot (tube 0) a x (b c s) = if a ∈ s then 0 else b c (insert a s) :=
    fun c a s => by
      rw [hb, ← Module.End.mul_apply, hXP, hb]
      split_ifs <;> rfl
  have hdeg : ∀ c s, ∃ v, b c s = DirectSum.of (fun q => A.space (cable (tube 0) c) q)
      (0, 2 * (s.card : ℤ) - Fintype.card (Strand c)) v := fun c s => by
    have hmove : ∀ {i j : ℤ × ℤ}, i = j → ∀ y : A.space (cable (tube 0) c) i,
        ∃ w, DirectSum.of (fun q => A.space (cable (tube 0) c) q) i y =
          DirectSum.of (fun q => A.space (cable (tube 0) c) q) j w := by
      rintro i _ rfl y
      exact ⟨y, rfl⟩
    induction s using Finset.induction_on with
    | empty =>
      rw [hb0]
      refine hmove ?_ _
      rw [Surface.degree, hW, eulerCharacteristic_discSet]
      simp
    | insert a s ha ih =>
      obtain ⟨v, hv⟩ := ih
      have h := hX c a s
      rw [if_neg ha] at h
      obtain ⟨w, hw⟩ := A.exists_strandDot_of a x _ v
      rw [← h, hv, hw]
      refine hmove ?_ _
      rw [Finset.card_insert_of_notMem ha]
      ext <;> simp
      ring
  have hpq : ∀ (c : (Fin 1 → ℕ) × (Fin 1 → ℕ)) (i : Fin 1),
      Strand.newPos c i ≠ Strand.newNeg c i := fun c i h => by
    have := congrArg Strand.direction h
    rw [(Strand.direction_new c i).1, (Strand.direction_new c i).2] at this
    norm_num at this
  have hcard : ∀ (c : (Fin 1 → ℕ) × (Fin 1 → ℕ)) (i : Fin 1),
      (Fintype.card (Strand (addPair c i)) : ℤ) = Fintype.card (Strand c) + 2 := fun c i => by
    have h : ∀ c : (Fin 1 → ℕ) × (Fin 1 → ℕ), Fintype.card (Strand c) = c.1 0 + c.2 0 := fun c => by
      rw [Fintype.card_sigma]
      simp
    obtain rfl : i = 0 := Subsingleton.elim _ _
    rw [h, h]
    simp [addPair]
    ring
  have hE2 : ∀ {c : (Fin 1 → ℕ) × (Fin 1 → ℕ)} {i : Fin 1}
      {E : Diagram (fun _ : Unit => cable (tube 0) (addPair c i)) (cable (tube 0) (addPair c i))},
      IsCapCup (tube 0) i E →
        A.totalMap E ∘ₗ A.totalMap E = (2 : k) • A.totalMap E ∧ A.totalMap E ≠ 0 := by
    intro c i E hE
    obtain ⟨f, g, ⟨E₀, hE₀, e₀⟩, hgf⟩ := exists_factors_two hA (tube 0) c i
    have hgf' : ∀ v, g (f v) = (2 : k) • v := LinearMap.congr_fun hgf
    rw [hE.totalMap_eq A hE₀, e₀]
    refine ⟨LinearMap.ext fun v => ?_, fun h => (b c).ne_zero ∅ ?_⟩
    · simp only [LinearMap.comp_apply, LinearMap.smul_apply, hgf', map_smul]
    · have h4 := congrArg g (LinearMap.congr_fun h (f (b c ∅)))
      simp only [LinearMap.comp_apply, hgf', map_smul, LinearMap.zero_apply, map_zero,
        smul_eq_zero, two_ne_zero, false_or] at h4
      exact h4
  have hsame : ∀ {n : ℤ} {i j : ℕ}, ((0, 2 * (i : ℤ) - n) : ℤ × ℤ) = (0, 2 * (j : ℤ) - n) → i = j :=
    fun {n i j} h => by
      have := congrArg Prod.snd h
      dsimp only at this
      omega
  refine ⟨b, hdeg, fun c β E hE s => ?_, fun c i E hE s => ?_, fun c i => ?_⟩
  · induction s using Finset.induction_on with
    | empty => rw [hb0, totalMap_discs A (hW c) (hWn c) hE, Finset.map_empty, hb0]
    | insert a s ha ih =>
      have h := hX c a s
      rw [if_neg ha] at h
      have h' := LinearMap.congr_fun (A.totalMap_comp_strandDot_of_isBraid hE a hev x) (b c s)
      rw [LinearMap.comp_apply, LinearMap.comp_apply, h, ih, hX, if_neg (by simpa using ha)] at h'
      rw [h', Finset.map_insert]
      rfl
  · obtain ⟨g, hg⟩ := hE.exists_eq_bareMap_comp A
    refine apply_of_exchange (X := fun a => A.strandDot (tube 0) a x) (hX _) (hpq c i)
      (hE.totalMap_comp_strandDot_new A x) ?_ (fun a hap haq => ?_) (hE2 hE).1 (hE2 hE).2
      (fun s hs => ?_) (fun s hs => ?_) s
    · refine (congrArg (A.strandDot (tube 0) (Strand.newNeg c i) x * ·) hg).trans
        (Eq.trans ?_ (congrArg (A.strandDot (tube 0) (Strand.newPos c i) x * ·) hg).symm)
      exact congrArg (· ∘ₗ g) (A.strandDot_newNeg_comp_bareMap (tube 0) c i hev x)
    · rcases Strand.old_or_new c i a with ⟨a, rfl⟩ | h | h
      exacts [hE.totalMap_comp_strandDot_old A a hev x, absurd h hap, absurd h haq]
    · obtain ⟨v, hv⟩ := hdeg (addPair c i) ∅
      obtain ⟨w, hw⟩ := A.exists_totalMap_of E hE.eulerCharacteristic_eq _ v
      rw [hv, hw]
      exact repr_of_eq_zero (b _) (hdeg _) w fun h => hs (hsame h)
    · obtain ⟨v, hv⟩ := hdeg (addPair c i) {Strand.newPos c i}
      obtain ⟨w, hw⟩ := A.exists_totalMap_of E hE.eulerCharacteristic_eq _ v
      rw [hv, hw]
      exact repr_of_eq_zero (b _) (hdeg _) w fun h => hs (hsame h)
  · obtain ⟨E, hE⟩ := exists_capCupDiagram (tube 0) c i
    obtain ⟨g, hg⟩ := hE.exists_eq_bareMap_comp A
    have hβ : A.bareMap (tube 0) c i ≠ 0 := fun h => (hE2 hE).2 (by rw [hg, h, LinearMap.zero_comp])
    have h0 : ∀ s : Finset (Strand (addPair c i)), s.card ≠ 1 →
        (b (addPair c i)).repr (A.bareMap (tube 0) c i (b c ∅)) s = 0 := fun s hs => by
      obtain ⟨v, hv⟩ := hdeg c ∅
      obtain ⟨w, hw⟩ := A.exists_bareMap_of (i := i) _ v
      rw [hv, hw]
      refine repr_of_eq_zero (b _) (hdeg _) w fun h => hs ?_
      have := congrArg Prod.snd h
      simp only [hcard, Finset.card_empty] at this
      omega
    obtain ⟨μ, hμ, h⟩ := exists_apply_of_pair (X := fun a => A.strandDot (tube 0) a x)
      (X' := fun a => A.strandDot (tube 0) a x) (hX _) (hX _) (hpq c i)
      ⟨Strand.old i, Strand.old_injective⟩ (fun a => Strand.old_ne_born a true)
      (fun a => Strand.old_ne_born a false) hβ (fun a => A.bareMap_comp_strandDot i a hev x)
      (A.strandDot_newNeg_comp_bareMap (tube 0) c i hev x) h0
    refine ⟨μ, hμ, fun E y hE s => ?_⟩
    obtain rfl := Theory.isDot_unique hA hE.1 hx
    exact (LinearMap.congr_fun (A.dotMap_eq_strandDot_comp_bareMap hE.2 hev y) (b c s)).trans (h s)

end FurtherNotions

end
