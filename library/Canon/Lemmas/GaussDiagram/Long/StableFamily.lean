/-
The crossings that persist at an event time.
-/
import Canon.Lemmas.GaussDiagram.Long.Local
import Canon.Lemmas.GaussDiagram.Long.Moves

/-!
# The stable crossings at an event time

A finite set `X` of transversal crossings of the time `e` with pairwise different parameters has a
based Gauss diagram, and at nearby times the continued crossings have the same one.  At an event
the other crossings of nearby times lie in small windows round the parameters of the event, and
outside these windows there are only the continued crossings.

## Main definitions

* `LongLine.crossSign`: the sign of a crossing of the time `e`.
* `LongLine.SameCode`: the diagrams of the nearby times are joined by moves.

## Main results

* `LongLine.exists_stable_family`: the continued crossings with their constant code.
* `LongLine.eventually_forall_dist_lt`: the continued ends stay near their places.
* `LongLine.exists_pos_forall_dist_le`: ends which avoid some numbers keep a distance from them.
-/

open Set Filter Topology
open scoped ContDiff
open Diagram (planeDet)

noncomputable section

namespace LongLine

variable {F : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)} {a b e : ℝ}

open Classical in
/-- The sign of a crossing of the time `e`. -/
def crossSign (F : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)) (e : ℝ) {X : Set (ℝ × ℝ)} (k : X) : ℤˣ :=
  if posAt F e k.1.1 k.1.2 then 1 else -1

/-- The sign of a crossing is `1` exactly if it is positive. -/
theorem crossSign_eq_one_iff (F : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)) (e : ℝ) {X : Set (ℝ × ℝ)}
    (k : X) : crossSign F e k = 1 ↔ posAt F e k.1.1 k.1.2 := by
  unfold crossSign
  split_ifs with h
  · exact iff_of_true rfl h
  · exact iff_of_false (by decide) h

/-- The times near `e`, other than `e`, have based Gauss diagrams, and these are joined to one
diagram by moves. -/
def SameCode (F : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)) (a b e : ℝ) : Prop :=
  ∃ D₀ : BasedGaussDiagram, ∀ᶠ u in 𝓝[≠] e, ∃ D : BasedGaussDiagram,
    D.HasCode (crossAt F a b u) (posAt F u) ∧ Relation.EqvGen BasedGaussDiagram.IsReidemeisterMove D₀ D

/-- If every nearby time has a given diagram or one move from it, then the nearby diagrams are
joined to it by moves. -/
theorem sameCode_of_eventually {D₀ : BasedGaussDiagram}
    (h : ∀ᶠ u in 𝓝[≠] e, ∃ D : BasedGaussDiagram, D.HasCode (crossAt F a b u) (posAt F u) ∧
      (D₀ = D ∨ BasedGaussDiagram.IsReidemeisterMove D₀ D)) : SameCode F a b e :=
  ⟨D₀, h.mono fun _ ⟨D, hD, hstep⟩ => ⟨D, hD, hstep.elim
    (fun e => e ▸ Relation.EqvGen.refl _) (Relation.EqvGen.rel _ _)⟩⟩

/-- At a regular time the nearby diagrams are the diagram of that time. -/
theorem IsRegularTime.sameCode (h : IsRegularTime F a b e)
    (hF : ContDiff ℝ ∞ fun p : ℝ × ℝ => F p.1 p.2) : SameCode F a b e := by
  obtain ⟨D, hD⟩ := h.exists_hasCode_nearby hF
  exact ⟨D, (hD.filter_mono nhdsWithin_le_nhds).mono
    fun _ hu => ⟨D, hu, Relation.EqvGen.refl _⟩⟩

/-- **The stable crossings.**  Finitely many transversal crossings of the time `e` with pairwise
different ends continue to nearby times with one based Gauss diagram. -/
theorem exists_stable_family (hF : ContDiff ℝ ∞ fun p : ℝ × ℝ => F p.1 p.2)
    (hp : IsProperTime F a b e) {X : Set (ℝ × ℝ)} (hX : X.Finite)
    (hcross : ∀ z ∈ X, crossAt F a b e z.1 z.2)
    (htr : ∀ z ∈ X, planeDet (deriv (shadow F e) z.1) (deriv (shadow F e) z.2) ≠ 0)
    (hinj : Function.Injective (endPos X)) :
    ∃ (D₀ : BasedGaussDiagram) (w : ℝ → X × Bool → ℝ),
      (∀ x, Tendsto (fun u => w u x) (𝓝 e) (𝓝 (endPos X x))) ∧
      (∀ᶠ u in 𝓝 e, D₀.IsCodeOf (w u) (crossSign F e) ∧
        ∀ k, crossAt F a b u (w u (k, false)) (w u (k, true)) ∧
          (crossSign F e k = 1 ↔ posAt F u (w u (k, false)) (w u (k, true)))) ∧
      ∃ δ > 0, ∀ᶠ u in 𝓝 e, ∀ p q, crossAt F a b u p q → ∀ k : X,
        ((|p - k.1.1| < δ → |q - k.1.2| < δ → p = w u (k, false) ∧ q = w u (k, true)) ∧
          (|p - k.1.2| < δ → |q - k.1.1| < δ → False)) := by
  have := hX.to_subtype
  obtain ⟨w, -, hwt, hgood, hδ⟩ := exists_continuation_family hF hp hX hcross htr
  obtain ⟨D₀, hD₀⟩ := BasedGaussDiagram.exists_isCodeOf hinj (crossSign F e)
  refine ⟨D₀, w, hwt, ?_, hδ⟩
  filter_upwards [hgood, eventually_lt_imp hwt] with u hg hlt
  exact ⟨hD₀.of_lt_iff hlt, fun k => ⟨(hg k).1, by rw [crossSign_eq_one_iff, (hg k).2]⟩⟩

/-- The continued ends stay near their places. -/
theorem eventually_forall_dist_lt {κ : Type*} [Finite κ] {w : ℝ → κ → ℝ} {w₀ : κ → ℝ}
    (hwt : ∀ x, Tendsto (fun u => w u x) (𝓝 e) (𝓝 (w₀ x))) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ u in 𝓝 e, ∀ x, |w u x - w₀ x| < η :=
  eventually_all.2 fun x => by
    filter_upwards [(Metric.tendsto_nhds.1 (hwt x)) η hη] with u hu
    rwa [← Real.dist_eq]

/-- Finitely many numbers none of which is `t₀` keep a positive distance from `t₀`. -/
theorem exists_pos_forall_dist_le {κ : Type*} [Finite κ] {f : κ → ℝ} {t₀ : ℝ}
    (h : ∀ x, f x ≠ t₀) : ∃ η > 0, ∀ x, η ≤ |f x - t₀| := by
  obtain ⟨_⟩ := nonempty_fintype κ
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · exact ⟨1, one_pos, fun x => hκ.elim x⟩
  · obtain ⟨x₀, -, hx₀⟩ :=
      Finset.univ.exists_min_image (fun x => |f x - t₀|) Finset.univ_nonempty
    exact ⟨_, abs_pos.2 (sub_ne_zero.2 (h x₀)), fun x => hx₀ x (Finset.mem_univ x)⟩

end LongLine

end
