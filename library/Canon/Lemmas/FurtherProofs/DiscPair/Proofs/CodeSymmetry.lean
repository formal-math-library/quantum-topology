/-
The diagram of the knot of Hayden and Sundberg has no symmetry.
-/
import Canon.Knot.BallSurface.HaydenSundberg
import Canon.Lemmas.Diagram.MarkedArcs
import Canon.Lemmas.Diagram.PlaneIsotopyInvariants

/-!
# The diagram of the knot `J` has no symmetry

Let the curves of a plane diagram have the same images, under an injective map `T`, as those of a
second diagram under an injective map `T'`, apart from a renumbering of the curves and an increasing
change of their parameters.  Then the darts of a code placed on the first diagram go to those of a
code placed on the second one.  This respects crossings, arcs and directions, so for two frames of
the diagram of `J`, whose 34 passages have no such symmetry, every dart goes to itself, and every
strand to the strand of the same name.

## Main results

* `FurtherProofs.DiscPair.exists_dartMap`: the map of the darts.
* `FurtherProofs.DiscPair.image_strand`: the strand of a dart goes to that of its image.
* `FurtherProofs.DiscPair.image_strand_eq`: for the diagram of `J` every strand goes to the strand
  of the same name.
-/

open Set Function Diagram Knot Knot.HaydenSundberg

namespace FurtherProofs.DiscPair

variable {m n : ℕ} {D : PlaneDiagram m} {D' : PlaneDiagram n} {X : Type*}
  {T T' : EuclideanSpace ℝ (Fin 2) → X} {σ : Fin m ≃ Fin n} {φ : Fin m → ℝ → ℝ}

/-- A renumbering of the circles with a change of their parameters respects parameter points. -/
theorem sameParam_carried_iff (hφ : ∀ i, IsCircleReparam (φ i)) {i j : Fin m} {s t : ℝ} :
    SameParam (σ i) (σ j) (φ i s) (φ j t) ↔ SameParam i j s t := by
  rw [← sameParam_reparam_iff hφ]
  exact and_congr_left' σ.injective.eq_iff

/-- Corresponding parameter points lie over crossings at the same time. -/
theorem mem_crossings_carried_iff (hT : Injective T) (hT' : Injective T')
    (hφ : ∀ i, IsCircleReparam (φ i)) (h : ∀ i t, T (D i t) = T' (D' (σ i) (φ i t)))
    {i : Fin m} {t : ℝ} : D' (σ i) (φ i t) ∈ D'.crossings ↔ D i t ∈ D.crossings := by
  have key : ∀ {i j s t}, D' (σ i) (φ i s) = D' (σ j) (φ j t) ↔ D i s = D j t := fun {i j s t} => by
    rw [← hT'.eq_iff, ← h, ← h, hT.eq_iff]
  constructor
  · rintro ⟨a, b, s, u, ha, hb, hne⟩
    obtain ⟨a, rfl⟩ := σ.surjective a
    obtain ⟨b, rfl⟩ := σ.surjective b
    obtain ⟨s, rfl⟩ := (hφ a).surjective s
    obtain ⟨u, rfl⟩ := (hφ b).surjective u
    exact ⟨a, b, s, u, key.1 ha, key.1 hb, fun he => hne ((sameParam_carried_iff hφ).2 he)⟩
  · rintro ⟨a, b, s, u, ha, hb, hne⟩
    exact ⟨σ a, σ b, φ a s, φ b u, key.2 ha, key.2 hb, fun he =>
      hne ((sameParam_carried_iff hφ).1 he)⟩

/-- **Corresponding curves carry darts to darts.**  The dart at a parameter point goes to the dart
with the same direction at the corresponding one; this respects arcs, strands and crossings. -/
theorem exists_dartMap {P P' : PD} {o : P.Orientation} {o' : P'.Orientation}
    {comp : P.Dart → Fin m} {par : P.Dart → ℝ} {comp' : P'.Dart → Fin n} {par' : P'.Dart → ℝ}
    (hm : P.IsMarking o D comp par) (hm' : P'.IsMarking o' D' comp' par')
    (hT : Injective T) (hT' : Injective T') (hφ : ∀ i, IsCircleReparam (φ i))
    (h : ∀ i t, T (D i t) = T' (D' (σ i) (φ i t))) :
    ∃ μ : P.Dart → P'.Dart,
      (∀ d, SameParam (comp' (μ d)) (σ (comp d)) (par' (μ d)) (φ (comp d) (par d))) ∧
      (∀ d, o'.out (μ d) = o.out d) ∧ (∀ d, μ (P.opp d) = P'.opp (μ d)) ∧
      (∀ d, μ (P.edge d) = P'.edge (μ d)) ∧ ∀ d e, (μ d).1 = (μ e).1 ↔ d.1 = e.1 := by
  have hcr : ∀ {i t}, D' (σ i) (φ i t) ∈ D'.crossings ↔ D i t ∈ D.crossings :=
    mem_crossings_carried_iff hT hT' hφ h
  choose μ hμ hout using fun d =>
    (hm'.existsUnique_dart (hcr.2 (hm.mem_crossings d)) (o.out d)).exists
  have hedge : ∀ d, o.out d = true → μ (P.edge d) = P'.edge (μ d) := fun d hd => by
    obtain ⟨b, hb, hs, hfree⟩ := hm.exists_free_of_out hd
    refine (hm'.edge_eq_of_free ((hφ _).strictMono hb) (hμ d)
      ((hμ _).trans ((sameParam_carried_iff hφ).2 hs)) ((hout d).trans hd) ?_ fun t ht => ?_).symm
    · rw [hout, o.out_edge, hd]
      rfl
    · obtain ⟨t, rfl⟩ := (hφ (comp d)).surjective t
      exact hcr.not.2 (hfree t ⟨(hφ _).strictMono.lt_iff_lt.1 ht.1,
        (hφ _).strictMono.lt_iff_lt.1 ht.2⟩)
  refine ⟨μ, hμ, hout, fun d => hm'.dart_ext ?_ ?_, fun d => ?_, fun d e => ?_⟩
  · have hd := hμ (P.opp d)
    rw [hm.comp_opp, hm.par_opp] at hd
    rw [hm'.comp_opp, hm'.par_opp]
    exact hd.trans (hμ d).symm
  · rw [hout, o.out_opp, o'.out_opp, hout]
  · by_cases hd : o.out d = true
    · exact hedge d hd
    · have he := hedge (P.edge d) (by rw [o.out_edge]; simpa using hd)
      rw [P.edge_edge] at he
      rw [he, P'.edge_edge]
  · rw [hm'.fst_eq_iff, hm.fst_eq_iff, D'.apply_eq_of_sameParam (hμ d),
      D'.apply_eq_of_sameParam (hμ e), ← hT'.eq_iff, ← h, ← h, hT.eq_iff]

/-- The strand of a dart goes to the strand of a dart with the same direction at the corresponding
parameter point. -/
theorem image_strand {Y Z : Σ P : PD, P.Orientation} {F : Frame Y} {F' : Frame Z}
    (hT : Injective T) (hT' : Injective T') {σ : Fin F.n ≃ Fin F'.n} {φ : Fin F.n → ℝ → ℝ}
    (hφ : ∀ i, IsCircleReparam (φ i))
    (h : ∀ i t, T (F.diagram i t) = T' (F'.diagram (σ i) (φ i t))) {d : Y.1.Dart} {e : Z.1.Dart}
    (hs : SameParam (F'.comp e) (σ (F.comp d)) (F'.par e) (φ (F.comp d) (F.par d)))
    (ho : Z.2.out e = Y.2.out d) : T '' F.strand d = T' '' F'.strand e := by
  set i := F.comp d
  set a := F.par d
  have hcr : ∀ {i t}, F'.diagram (σ i) (φ i t) ∈ F'.diagram.crossings ↔
      F.diagram i t ∈ F.diagram.crossings := mem_crossings_carried_iff hT hT' hφ h
  have hmono := (hφ i).strictMono
  obtain ⟨ε, hε, hY, hZ⟩ : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
      (∀ θ : ℝ, (if Y.2.out d = true then θ else -θ) = ε * θ) ∧
      ∀ θ : ℝ, (if Z.2.out e = true then θ else -θ) = ε * θ := by
    rw [ho]
    by_cases hd : Y.2.out d = true
    · exact ⟨1, Or.inl rfl, by simp [hd], by simp [hd]⟩
    · exact ⟨-1, Or.inr rfl, by simp [hd], by simp [hd]⟩
  have hpoint : ∀ θ, F'.diagram (F'.comp e) (F'.par e + ε * θ) =
      F'.diagram (σ i) (φ i a + ε * θ) := fun θ =>
    F'.diagram.apply_eq_of_sameParam (hs.add_right _)
  -- the parameters along the two strands
  set ψ : ℝ → ℝ := fun θ => ε * (φ i (a + ε * θ) - φ i a)
  have hψ : ∀ θ, φ i a + ε * ψ θ = φ i (a + ε * θ) := fun θ => by
    rcases hε with rfl | rfl <;> simp only [ψ] <;> ring
  have hψ0 : ψ 0 = 0 := by simp [ψ]
  have hψmono : StrictMono ψ := fun s t hst => by
    rcases hε with rfl | rfl
    · have := hmono (show a + 1 * s < a + 1 * t by linarith)
      simp only [ψ]
      linarith
    · have := hmono (show a + -1 * t < a + -1 * s by linarith)
      simp only [ψ]
      linarith
  have hψsurj : Surjective ψ := fun η => by
    obtain ⟨t, ht⟩ := (hφ i).surjective (φ i a + ε * η)
    refine ⟨ε * (t - a), ?_⟩
    rcases hε with rfl | rfl
    · simp only [ψ]
      rw [show a + 1 * (1 * (t - a)) = t by ring, ht]
      ring
    · simp only [ψ]
      rw [show a + -1 * (-1 * (t - a)) = t by ring, ht]
      ring
  have hfree : ∀ θ, (∀ η ∈ Ioo 0 (ψ θ), F'.diagram (F'.comp e) (F'.par e + ε * η) ∉
      F'.diagram.crossings) ↔ ∀ η ∈ Ioo 0 θ, F.diagram i (a + ε * η) ∉ F.diagram.crossings :=
    fun θ => by
    constructor
    · intro hf η hη
      have := hf (ψ η) ⟨hψ0 ▸ hψmono hη.1, hψmono hη.2⟩
      rwa [hpoint, hψ, hcr] at this
    · intro hf η hη
      obtain ⟨η, rfl⟩ := hψsurj η
      rw [hpoint, hψ, hcr]
      exact hf η ⟨hψmono.lt_iff_lt.1 (hψ0.symm ▸ hη.1), hψmono.lt_iff_lt.1 hη.2⟩
  ext x
  constructor
  · rintro ⟨-, ⟨θ, hθ, rfl, hf⟩, rfl⟩
    simp only [hY] at hf ⊢
    refine ⟨_, ⟨ψ θ, hψ0 ▸ hψmono.monotone hθ, rfl, ?_⟩, ?_⟩
    · simp only [hZ]
      exact (hfree θ).2 hf
    · simp only [hZ]
      rw [hpoint, hψ, h]
  · rintro ⟨-, ⟨η, hη, rfl, hf⟩, rfl⟩
    obtain ⟨θ, rfl⟩ := hψsurj η
    simp only [hZ] at hf ⊢
    refine ⟨_, ⟨θ, hψmono.le_iff_le.1 (hψ0.symm ▸ hη), rfl, ?_⟩, ?_⟩
    · simp only [hY]
      exact (hfree θ).1 hf
    · simp only [hY]
      rw [hpoint, hψ, h]

/-- The dart along which the knot leaves the crossing that it comes to along the arc of a dart. -/
def nextDart (x : Fin 17 × ZMod 4) : Fin 17 × ZMod 4 :=
  ((knotArcs x.1 x.2).1, (knotArcs x.1 x.2).2 + 2)

/-- Only one passage of the knot comes back to its crossing after 19 arcs. -/
theorem eq_of_nextDart_iterate_fst : ∀ x : Fin 17 × ZMod 4, knotOut x.1 x.2 = true →
    (nextDart^[19] x).1 = x.1 → x = (14, 0) := by decide +kernel

/-- The knot has one component: every passage is reached from the first one. -/
theorem exists_nextDart_iterate : ∀ x : Fin 17 × ZMod 4, knotOut x.1 x.2 = true →
    ∃ k : Fin 34, nextDart^[k] (14, 0) = x := by decide +kernel

/-- **The code of `J` has no symmetry**: a map of its darts that respects directions, strands, arcs
and crossings is the identity. -/
theorem eq_self_of_symmetry {μ : knotCode.1.Dart → knotCode.1.Dart}
    (hout : ∀ d, knotCode.2.out (μ d) = knotCode.2.out d)
    (hopp : ∀ d, μ (knotCode.1.opp d) = knotCode.1.opp (μ d))
    (hedge : ∀ d, μ (knotCode.1.edge d) = knotCode.1.edge (μ d))
    (hfst : ∀ d e, d.1 = e.1 → (μ d).1 = (μ e).1) (d : knotCode.1.Dart) : μ d = d := by
  have hnext : ∀ x : Fin 17 × ZMod 4, μ (nextDart x) = nextDart (μ x) := fun x =>
    (hopp _).trans (congrArg knotCode.1.opp (hedge x))
  have hiter : ∀ (k : ℕ) (x : Fin 17 × ZMod 4), μ (nextDart^[k] x) = nextDart^[k] (μ x) :=
    fun k x => Function.Semiconj.iterate_right (fun x => hnext x) k x
  have h0 : μ ((14, 0) : Fin 17 × ZMod 4) = ((14, 0) : Fin 17 × ZMod 4) := by
    refine eq_of_nextDart_iterate_fst _ ((hout _).trans (by decide +kernel)) ?_
    rw [← hiter]
    exact hfst _ _ (by decide +kernel)
  have hmain : ∀ x : Fin 17 × ZMod 4, knotOut x.1 x.2 = true → μ x = x := fun x hx => by
    obtain ⟨k, rfl⟩ := exists_nextDart_iterate x hx
    rw [hiter, h0]
  by_cases hd : knotCode.2.out d = true
  · exact hmain d hd
  · have he := hmain (knotCode.1.opp d) (by
      have := knotCode.2.out_opp d
      rw [Bool.not_eq_true] at hd
      rw [hd] at this
      exact this)
    rw [hopp] at he
    rw [← knotCode.1.opp_opp (μ d), he, knotCode.1.opp_opp]

/-- **What carries one drawing of `J` to another one carries every strand to the strand of the same
name.** -/
theorem image_strand_eq {F F' : Frame knotCode} (hT : Injective T) (hT' : Injective T')
    (σ : Fin F.n ≃ Fin F'.n) {φ : Fin F.n → ℝ → ℝ} (hφ : ∀ i, IsCircleReparam (φ i))
    (h : ∀ i t, T (F.diagram i t) = T' (F'.diagram (σ i) (φ i t))) (d : knotCode.1.Dart) :
    T '' F.strand d = T' '' F'.strand d := by
  obtain ⟨μ, hμ, hout, hopp, hedge, hfst⟩ := exists_dartMap F.isMarking F'.isMarking hT hT' hφ h
  have hd : μ d = d := eq_self_of_symmetry hout hopp hedge (fun d e => (hfst d e).2) d
  have hs := hμ d
  rw [hd] at hs
  exact image_strand hT hT' hφ h hs rfl

end FurtherProofs.DiscPair
