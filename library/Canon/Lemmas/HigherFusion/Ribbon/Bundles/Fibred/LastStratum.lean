import Canon.Lemmas.HigherFusion.Ribbon.Bundles.Fibred.Extension
import Canon.Lemmas.HigherFusion.Ribbon.Bundles.MapsOver
import Canon.Lemmas.HigherFusion.Ribbon.Strata.DirectionSlide

/-!
# The last stratum of a constructible bundle and its slide

The last stratum of a bundle over the simplex is given by its link maps over the faces of the cube.
It slides to one that does not depend on the last coordinate of the cube: at time `κ` it does at the
last coordinate `u` what it did at `(1 - κ) * u`.

## Main definitions

* `HigherFusion.FibredBundle.TopStratum.ofFaces`: the last stratum with given link maps.
* `HigherFusion.FibredBundle.TopStratum.slide`: the slide.
-/

open Set
open scoped ContDiff

noncomputable section

namespace HigherFusion.FibredBundle.TopStratum

open ParameterSpace (cube line IsSmooth isSmooth_fst)
open Region (face lower shrinkCube isSmooth_shrinkCube shrinkCube_mem lower_shrinkCube)

variable {P : ParameterSpace} {n : ℕ} {D : Fin (n + 1) → FramedFamily P} {b : FibredBundle D}
  {E : FramedFamily P}

variable (E) in
/-- The points over the unit cube that lie in the set `V` if they lie over a face. -/
def facesSet (V : Set ((P.prod (cube (n + 1))).Points E.dim)) :
    Set ((P.prod (cube (n + 1))).Points E.dim) :=
  {x ∈ E.cubeSpace (n + 1) | (∃ k, x.2.2 k = 0) → x ∈ V}

/-- The points over a face. -/
theorem mem_facesSet {V : Set ((P.prod (cube (n + 1))).Points E.dim)}
    (hV : ∀ x ∈ V, (x.1, x.2.1) ∈ E.space) {i : Fin (n + 1)}
    {x : (P.prod (cube (n + 1))).Points E.dim} (hi : x.2.2 ∈ face i (n + 1)) :
    x ∈ facesSet E V ↔ x ∈ V :=
  ⟨fun hx => hx.2 ⟨i, hi.2 i.2⟩, fun hx => ⟨⟨hV x hx, hi.1⟩, fun _ => hx⟩⟩

/-- The last stratum with given link maps over the faces of the cube. -/
def ofFaces (V : Set ((P.prod (cube (n + 1))).Points E.dim))
    (hV : ∀ x ∈ V, (x.1, x.2.1) ∈ E.space)
    (hO : ∃ O, IsOpen O ∧ ∀ x ∈ E.cubeSpace (n + 1), x ∈ V ↔ x ∈ O)
    (link : ∀ i : Fin (n + 1), (P.prod (cube (n + 1))).Points E.dim → Fin (D i).dim → ℝ)
    (frame : Fin (n + 1) → (P.prod (cube (n + 1))).Points E.dim → unitInterval →
      Matrix (Fin 3) (Fin 3) ℝ)
    (h : ∀ i : Fin (n + 1), (E.part V).IsFramedMap ((D i).part (b.U i))
      (Prod.map id (lower i.2.le)) {b | b.2 ∈ face i (n + 1)} (link i) (frame i))
    (trans : ∀ (i j : Fin (n + 1)) (h : i ≤ j), ∀ x ∈ V, x.2.2 ∈ face i (n + 1) →
      x.2.2 ∈ face j (n + 1) → b.link i j h (link j x, x.2.1, lower j.2.le x.2.2) = link i x ∧
        ∀ t, b.frame i j h (link j x, x.2.1, lower j.2.le x.2.2) t * frame j x t = frame i x t) :
    TopStratum b E where
  U := facesSet E V
  link := link
  frame := frame
  exists_isOpen := by
    obtain ⟨O, hO, h⟩ := hO
    have hc : ∀ k, Continuous fun x : (P.prod (cube (n + 1))).Points E.dim => x.2.2 k := fun k =>
      (continuous_apply k).comp' (continuous_snd.comp' continuous_snd)
    refine ⟨(⋂ k, {x | x.2.2 k ≠ 0}) ∪ O, (isOpen_iInter_of_finite fun k =>
      isOpen_ne_fun (hc k) continuous_const).union hO, Set.ext fun x =>
        ⟨fun hx => ⟨?_, hx.1⟩, fun hx => ⟨hx.2, fun ⟨k, hk⟩ => ?_⟩⟩⟩
    · by_cases! hk : ∃ k, x.2.2 k = 0
      · exact .inr ((h x hx.1).1 (hx.2 hk))
      · exact .inl (mem_iInter.2 hk)
    · exact (h x hx.2).2 (hx.1.resolve_left fun h => mem_iInter.1 h k hk)
  generic x hx hu := ⟨⟨hx, fun k => Ioc_subset_Icc_self (hu k)⟩, fun ⟨k, hk⟩ =>
    absurd hk (hu k).1.ne'⟩
  isFramedMap i := (h i).congrOver (fun x hx => ⟨hV x hx.2, hx.2⟩)
    (fun _ hx => and_congr_right fun _ => mem_facesSet hV hx)
    (fun _ hx => and_congr_right fun _ => mem_facesSet hV hx) fun x hx hC =>
      (indicator_of_mem hx.2 _).trans (indicator_of_mem ((mem_facesSet hV hC).1 hx.2) _).symm
  trans i j h x hx hi hj := trans i j h x ((mem_facesSet hV hi).1 hx) hi hj

variable (d : TopStratum b E) {κ : P.Point → ℝ}

/-- The points of the slid stratum over the faces of the cube. -/
def slideSet (κ : P.Point → ℝ) : Set ((P.prod (cube (n + 1))).Points E.dim) :=
  {x | (x.1, shrinkCube κ x.2) ∈ d.U}

/-- The link maps of the slid stratum. -/
def slideLink (κ : P.Point → ℝ) (i : Fin (n + 1)) :
    (P.prod (cube (n + 1))).Points E.dim → Fin (D i).dim → ℝ :=
  (d.slideSet κ ∩ {x | x.2.2 ∈ face i (n + 1)}).indicator fun x => d.link i (x.1, shrinkCube κ x.2)

/-- Their homotopies of frames. -/
def slideFrame (κ : P.Point → ℝ) (i : Fin (n + 1)) :
    (P.prod (cube (n + 1))).Points E.dim → unitInterval → Matrix (Fin 3) (Fin 3) ℝ :=
  (d.slideSet κ ∩ {x | x.2.2 ∈ face i (n + 1)}).indicator fun x =>
    d.frame i (x.1, shrinkCube κ x.2)

/-- The link maps on the faces after the slide. -/
theorem slideLink_of_mem {i : Fin (n + 1)} {x : (P.prod (cube (n + 1))).Points E.dim}
    (hx : x ∈ d.slideSet κ) (hi : x.2.2 ∈ face i (n + 1)) :
    d.slideLink κ i x = d.link i (x.1, shrinkCube κ x.2) ∧
      d.slideFrame κ i x = d.frame i (x.1, shrinkCube κ x.2) :=
  have h : x ∈ d.slideSet κ ∩ {x | x.2.2 ∈ face i (n + 1)} := ⟨hx, hi⟩
  ⟨indicator_of_mem h fun x => d.link i (x.1, shrinkCube κ x.2),
    indicator_of_mem h fun x => d.frame i (x.1, shrinkCube κ x.2)⟩

/-- **The slide of the last direction.** -/
def slide (hκ : IsSmooth (Q := line) κ) (h : ∀ s, κ s ∈ Icc 0 1) : TopStratum b E :=
  ofFaces (d.slideSet κ) (fun x hx => (d.mem_cubeSpace hx).1)
    (by
      obtain ⟨O, hO, hU⟩ := d.exists_isOpen
      refine ⟨_, hO.preimage (f := fun x => (x.1, shrinkCube κ x.2)) (continuous_fst.prodMk
        ((isSmooth_shrinkCube hκ).continuous.comp' continuous_snd)), fun x hx =>
          ⟨fun hx' => (hU.le hx').1, fun hx' => hU.ge ⟨hx', hx.1, ?_⟩⟩⟩
      exact (shrinkCube_mem h (i := n + 1) ⟨hx.2, fun h => absurd h (lt_irrefl _)⟩).1)
    (d.slideLink κ) (d.slideFrame κ)
    (fun i => by
      have H := (d.isFramedMap i).pullOn (R := P.prod (cube (n + 1))) (R' := P.prod (cube i))
        (q' := id) (σ := Prod.map id (lower i.2.le)) (E := {b | b.2 ∈ face i (n + 1)})
        (isSmooth_shrinkCube hκ) (fun s hs => ⟨shrinkCube_mem h hs, Prod.ext rfl
          (lower_shrinkCube κ (Nat.lt_succ_iff.1 i.2) s).symm⟩) d.wall_subset
      have e : {x ∈ ((E.part d.U).pull (shrinkCube κ)).space |
          x.2 ∈ {b : (P.prod (cube (n + 1))).Point | b.2 ∈ face i (n + 1)}} =
            d.slideSet κ ∩ {x | x.2.2 ∈ face i (n + 1)} :=
        Set.ext fun x => and_congr_left fun _ => and_iff_right_of_imp fun h =>
          (d.mem_cubeSpace h).1
      rw [e] at H
      exact H)
    fun i j hij x hx hi hj => by
      have H := d.trans i j hij _ hx (shrinkCube_mem h hi) (shrinkCube_mem h hj)
      have e : lower j.2.le (shrinkCube κ x.2).2 = lower j.2.le x.2.2 :=
        lower_shrinkCube κ (Nat.lt_succ_iff.1 j.2) x.2
      rw [e] at H
      rw [(d.slideLink_of_mem hx hi).1, (d.slideLink_of_mem hx hi).2, (d.slideLink_of_mem hx hj).1,
        (d.slideLink_of_mem hx hj).2]
      exact H

/-- The points over the faces after the slide. -/
theorem mem_slide (hκ : IsSmooth (Q := line) κ) (h : ∀ s, κ s ∈ Icc 0 1) {i : Fin (n + 1)}
    {x : (P.prod (cube (n + 1))).Points E.dim} (hi : x.2.2 ∈ face i (n + 1)) :
    x ∈ (d.slide hκ h).U ↔ (x.1, shrinkCube κ x.2) ∈ d.U :=
  mem_facesSet (V := d.slideSet κ) (fun _ hx => (d.mem_cubeSpace hx).1) hi

/-- Two last strata with the same points and the same link maps over the faces are equal. -/
theorem ext_of_face {d e : TopStratum b E}
    (hU : ∀ i : Fin (n + 1), ∀ x : (P.prod (cube (n + 1))).Points E.dim, x.2.2 ∈ face i (n + 1) →
      (x ∈ d.U ↔ x ∈ e.U))
    (h : ∀ i : Fin (n + 1), ∀ x ∈ d.U, x.2.2 ∈ face i (n + 1) →
      d.link i x = e.link i x ∧ d.frame i x = e.frame i x) : d = e := by
  have H : ∀ {d e : TopStratum b E}, (∀ i : Fin (n + 1), ∀ x : (P.prod (cube (n + 1))).Points E.dim,
      x.2.2 ∈ face i (n + 1) → (x ∈ d.U ↔ x ∈ e.U)) → ∀ x ∈ d.U, x ∈ e.U := by
    intro d e h x hx
    obtain ⟨hx', hu⟩ := d.mem_cubeSpace hx
    by_cases! hk : ∃ k, x.2.2 k = 0
    · obtain ⟨k, hk⟩ := hk
      exact (h k x ⟨hu, fun _ => hk⟩).1 hx
    · exact e.generic x hx' fun k => ⟨(hu k).1.lt_of_ne' (hk k), (hu k).2⟩
  exact ext_of_mem (fun x => ⟨H hU x, H (fun i x hi => (hU i x hi).symm) x⟩) h

/-- At time zero nothing has moved. -/
theorem slide_zero (hκ : IsSmooth (Q := line) κ) (h : ∀ s, κ s ∈ Icc 0 1) (h₀ : ∀ s, κ s = 0) :
    d.slide hκ h = d := by
  have e (s : (P.prod (cube (n + 1))).Point) : shrinkCube κ s = s :=
    Prod.ext rfl (funext fun k => by simp [shrinkCube, h₀])
  refine ext_of_face (fun i x hi => (d.mem_slide hκ h hi).trans (iff_of_eq ?_)) fun i x hx hi => ?_
  · rw [e]
  · have H := d.slideLink_of_mem ((d.mem_slide hκ h hi).1 hx) hi
    rwa [e] at H

end HigherFusion.FibredBundle.TopStratum

end
