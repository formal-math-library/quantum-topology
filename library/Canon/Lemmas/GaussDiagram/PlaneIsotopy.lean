/-
Plane isotopic diagrams have the same Gauss diagrams.
-/
import Canon.Lemmas.GaussDiagram.PlaneChange
import Canon.Lemmas.Diagram.PlaneIsotopyInvariants

/-!
# Gauss diagrams and isotopies of the plane  A Gauss diagram keeps, of the points of the circles over the crossings,
only their cyclic order, so it does not change when the circles are reparametrized in their
direction, nor when the plane is moved by an isotopy.

* `GaussDiagramB.isGaussDiagramOfCrossings_reparam`: a Gauss diagram that records crossing data
  records the same data read in other parameters of the circles.
* `Diagram.PlaneDiagram.NumberedIsotopic.hasGaussDiagram`,
  `Diagram.PlaneDiagram.NumberedIsotopic.hasGaussDiagram_iff`: two diagrams of which one is carried
  onto the other by an isotopy of the plane, each component onto the component with the same
  number, have the same Gauss diagrams.
* `Diagram.PlaneDiagram.PlaneIsotopic.iso`: two Gauss diagrams of plane isotopic diagrams differ
  by a renumbering of the circles and of the arrows.
-/

open Set

namespace GaussDiagramB

variable {n : ℕ}

/-- **A Gauss diagram does not depend on the parameters of the circles.**  Let `cross`, `pos` be
crossing data on `n` circles `ℝ / 2πℤ`, that is relations which do not change when a parameter is
translated by a multiple of `2π`, and let `cross'`, `pos'` be the same data read through changes
of parameter `φ i` of the circles: `cross' i s j t` is `cross i (φ i s) j (φ j t)`, and on the
crossings `pos'` is `pos` in the same way.  Then every Gauss diagram that records `cross`, `pos`
records `cross'`, `pos'`: the arrow ends are placed at the parameters in `[0, 2π)` of the same
points of the circles, and the list of the ends on each circle is rotated so that it starts at
the new origin. -/
theorem isGaussDiagramOfCrossings_reparam {cross pos cross' pos' : Fin n → ℝ → Fin n → ℝ → Prop}
    {φ : Fin n → ℝ → ℝ} (hφ : ∀ i, Diagram.IsCircleReparam (φ i))
    (hper : ∀ i s j t (k l : ℤ),
      cross i (s + k * (2 * Real.pi)) j (t + l * (2 * Real.pi)) ↔ cross i s j t)
    (hposper : ∀ i s j t (k l : ℤ), cross i s j t →
      (pos i (s + k * (2 * Real.pi)) j (t + l * (2 * Real.pi)) ↔ pos i s j t))
    (hc : ∀ i s j t, cross' i s j t ↔ cross i (φ i s) j (φ j t))
    (hp : ∀ i s j t, cross' i s j t → (pos' i s j t ↔ pos i (φ i s) j (φ j t)))
    {G : GaussDiagramB n} (hG : Virtual.IsGaussDiagramOfCrossings cross pos G) :
    Virtual.IsGaussDiagramOfCrossings cross' pos' G := by
  classical
  obtain ⟨ends, θ, hcirc, hsort, hθ, harr, hsurj⟩ := hG
  have hT : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  -- the inverse changes of parameter
  set γ : Fin n → ℝ → ℝ := fun i => Function.invFun (φ i) with hγ
  have hγr : ∀ i, Diagram.IsCircleReparam (γ i) := fun i => (hφ i).invFun
  have hφγ : ∀ i t, φ i (γ i t) = t := fun i t => (hφ i).apply_invFun t
  have hγφ : ∀ i t, γ i (φ i t) = t := fun i t =>
    (hφ i).strictMono.injective (hφγ i (φ i t))
  -- the circle of an end
  have hmem : ∀ e : Fin G.arrows × Bool, ∃ i, ∀ j, e ∈ ends j ↔ j = i := by
    intro e
    obtain ⟨i, hi⟩ := G.mem_iff e
    refine ⟨i, fun j => ?_⟩
    rw [← hi j, hcirc j, Cycle.mem_coe_iff]
  choose c hcmem using hmem
  -- the new parameters
  set θ' : Fin G.arrows × Bool → ℝ := fun e => Diagram.circleRep (γ (c e) (θ e)) with hθ'
  have hθ'k : ∀ e, ∃ k : ℤ, γ (c e) (θ e) = θ' e + k * (2 * Real.pi) := by
    intro e
    obtain ⟨k, hk⟩ := Diagram.exists_circleRep_eq (γ (c e) (θ e))
    exact ⟨-k, by simp only [hθ']; push_cast; linarith⟩
  -- the value of `φ` at the new parameter is the old parameter up to a multiple of `2π`
  have hφθ' : ∀ e, ∃ m : ℤ, φ (c e) (θ' e) = θ e + m * (2 * Real.pi) := by
    intro e
    obtain ⟨k, hk⟩ := Diagram.exists_circleRep_eq (γ (c e) (θ e))
    exact ⟨k, by simp only [hθ']; rw [hk, (hφ (c e)).add_int_mul, hφγ]⟩
  -- the old parameters of the ends of one circle stay within one turn under `γ`
  have hwin : ∀ i, ∀ x ∈ ends i, ∀ y ∈ ends i, γ i (θ y) < γ i (θ x) + 2 * Real.pi := by
    intro i x _ y _
    rw [← (hγr i).2.1]
    exact (hγr i).strictMono (by linarith [(hθ y).2, (hθ x).1])
  -- the new parameters tell the ends of one circle apart
  have hinj : ∀ i, ∀ x ∈ ends i, ∀ y ∈ ends i, θ' x = θ' y → x = y := by
    intro i x hx y hy hxy
    have hcx : c x = i := ((hcmem x i).1 hx).symm
    have hcy : c y = i := ((hcmem y i).1 hy).symm
    obtain ⟨k, hk⟩ := hθ'k x
    obtain ⟨l, hl⟩ := hθ'k y
    rw [hcx] at hk
    rw [hcy] at hl
    have h1 := hwin i x hx y hy
    have h2 := hwin i y hy x hx
    have hkl : k = l := by
      have h3 : ((k : ℝ) - l) * (2 * Real.pi) < 1 * (2 * Real.pi) := by linarith
      have h4 : (-1 : ℝ) * (2 * Real.pi) < ((k : ℝ) - l) * (2 * Real.pi) := by linarith
      have h5 := lt_of_mul_lt_mul_right h3 hT.le
      have h6 := lt_of_mul_lt_mul_right h4 hT.le
      have h7 : k - l < 1 := by exact_mod_cast h5
      have h8 : -1 < k - l := by exact_mod_cast h6
      omega
    have h3 : γ i (θ x) = γ i (θ y) := by rw [hk, hl, hxy, hkl]
    exact eq_of_pairwise_lt_of_eq (hsort i) hx hy ((hγr i).strictMono.injective h3)
  -- the ends of each circle in the order of the new parameters
  let r : Fin G.arrows × Bool → Fin G.arrows × Bool → Prop := fun x y => θ' x ≤ θ' y
  have : Std.Total r := ⟨fun x y => le_total (θ' x) (θ' y)⟩
  have : IsTrans (Fin G.arrows × Bool) r := ⟨fun x y z hxy hyz => le_trans hxy hyz⟩
  set ends' : Fin n → List (Fin G.arrows × Bool) := fun i => (ends i).insertionSort r with hends'
  have hmem' : ∀ i x, x ∈ ends' i ↔ x ∈ ends i := fun i x => List.mem_insertionSort r
  have hsort' : ∀ i, (ends' i).Pairwise fun e e' => θ' e < θ' e' := by
    intro i
    have hnd : (ends i).Nodup := (hsort i).imp fun h => fun h' => by
      rw [h'] at h; exact lt_irrefl _ h
    have hnd' : (ends' i).Nodup := (List.perm_insertionSort r _).nodup_iff.mpr hnd
    have h1 : (ends' i).Pairwise r := List.pairwise_insertionSort r _
    refine (h1.and hnd').imp_of_mem ?_
    rintro x y hx hy ⟨hxy, hne⟩
    exact lt_of_le_of_ne hxy fun heq =>
      hne (hinj i x ((hmem' i x).1 hx) y ((hmem' i y).1 hy) heq)
  have hrot : ∀ i, ends i ~r ends' i := by
    intro i
    have h1 := isRotated_map_of_pairwise_lt (U := fun e => γ i (θ e)) (θ' := θ')
      (T := 2 * Real.pi) (l := ends i) (l' := ends' i)
      ((hsort i).imp fun h => (hγr i).strictMono h) (hwin i) (hsort' i)
      (fun y _ => Diagram.circleRep_mem _) id
      (fun x hx => ⟨(hmem' i x).2 hx, by
        obtain ⟨k, hk⟩ := hθ'k x
        rw [((hcmem x i).1 hx).symm] at hk
        exact ⟨k, hk⟩⟩)
      (fun y hy => ⟨y, (hmem' i y).1 hy, rfl⟩)
    rwa [List.map_id] at h1
  refine ⟨ends', θ', fun i => ?_, hsort', fun e => Diagram.circleRep_mem _, ?_, ?_⟩
  · rw [hcirc i]
    exact Cycle.coe_eq_coe.2 (hrot i)
  · intro a i j hi hj
    have hi' : (a, false) ∈ ends i := (hmem' i _).1 hi
    have hj' : (a, true) ∈ ends j := (hmem' j _).1 hj
    have hci : c (a, false) = i := ((hcmem _ i).1 hi').symm
    have hcj : c (a, true) = j := ((hcmem _ j).1 hj').symm
    obtain ⟨m, hm⟩ := hφθ' (a, false)
    obtain ⟨m', hm'⟩ := hφθ' (a, true)
    rw [hci] at hm
    rw [hcj] at hm'
    have h1 := harr a i j hi' hj'
    have hcr : cross' i (θ' (a, false)) j (θ' (a, true)) := by
      rw [hc, hm, hm', hper]
      exact h1.1
    refine ⟨hcr, ?_⟩
    rw [hp _ _ _ _ hcr, hm, hm', hposper _ _ _ _ _ _ h1.1]
    exact h1.2
  · intro i s j t hs0 hs1 ht0 ht1 hcr
    rw [hc] at hcr
    -- the old parameters in `[0, 2π)` of the two points
    obtain ⟨k, hk⟩ := Diagram.exists_circleRep_eq (φ i s)
    obtain ⟨l, hl⟩ := Diagram.exists_circleRep_eq (φ j t)
    have hcr' : cross i (Diagram.circleRep (φ i s)) j (Diagram.circleRep (φ j t)) := by
      rw [hk, hl, hper]
      exact hcr
    obtain ⟨a, hai, haj, has, hat⟩ := hsurj i _ j _ (Diagram.circleRep_mem _).1
      (Diagram.circleRep_mem _).2 (Diagram.circleRep_mem _).1 (Diagram.circleRep_mem _).2 hcr'
    have hci : c (a, false) = i := ((hcmem _ i).1 hai).symm
    have hcj : c (a, true) = j := ((hcmem _ j).1 haj).symm
    -- a parameter in `[0, 2π)` is the representative of each of its translates
    have hrep : ∀ u : ℝ, 0 ≤ u → u < 2 * Real.pi → ∀ m : ℤ,
        Diagram.circleRep (u + m * (2 * Real.pi)) = u := by
      intro u hu0 hu1 m
      unfold Diagram.circleRep
      rw [← zsmul_eq_mul, toIcoMod_add_zsmul]
      exact (toIcoMod_eq_self Real.two_pi_pos).2 ⟨hu0, by simpa using hu1⟩
    refine ⟨a, (hmem' i _).2 hai, (hmem' j _).2 haj, ?_, ?_⟩
    · simp only [hθ', hci, has]
      rw [hk, (hγr i).add_int_mul, hγφ]
      exact hrep s hs0 hs1 k
    · simp only [hθ', hcj, hat]
      rw [hl, (hγr j).add_int_mul, hγφ]
      exact hrep t ht0 ht1 l

end GaussDiagramB

namespace Diagram.PlaneDiagram

variable {n : ℕ} {D D' : PlaneDiagram n} {G G' : GaussDiagramB n}

/-- **Plane isotopic diagrams have the same Gauss diagrams.**  If an isotopy of the plane carries
the diagram `D` to the diagram `D'`, each component onto the component with the same number, then
every Gauss diagram of `D` is a Gauss diagram of `D'`:
the crossings of `D'` are the images of the crossings of `D`, with the same upper branches and
the same signs, and the changes of parameter keep the direction of the circles. -/
theorem NumberedIsotopic.hasGaussDiagram (h : D.NumberedIsotopic D') (hG : D.HasGaussDiagram G) :
    D'.HasGaussDiagram G := by
  obtain ⟨φ, hφ, ⟨-, -, ψ, hψ, hψ0, hψ1⟩, hover⟩ := h
  have hD' : ∀ i t, D' i t = ψ 1 (D i (φ i t)) := fun i t => (congrFun hψ1 (i, t)).symm
  have hDper : ∀ i s (k : ℤ), D i (s + k * (2 * Real.pi)) = D i s := fun i s k =>
    (D.periodic i).int_mul k s
  have hOper : ∀ i s (k : ℤ), D.IsOver i (s + k * (2 * Real.pi)) ↔ D.IsOver i s := by
    intro i s k
    have hper : Function.Periodic (D.IsOver i) (2 * Real.pi) := fun t =>
      propext (D.isOver_periodic i t)
    exact Iff.of_eq (hper.int_mul k s)
  refine GaussDiagramB.isGaussDiagramOfCrossings_reparam hφ ?_ ?_ ?_ ?_ hG
  · intro i s j t k l
    rw [hDper, hDper, hOper, hOper]
  · intro i s j t k l _
    rw [hDper]
  · intro i s j t
    rw [hD', hD', hover, hover]
    exact and_congr_left fun _ => (ψ 1).injective.eq_iff
  · intro i s j t _
    have h1 := localWrithe_image hφ (ψ 1).injective ((ψ 1).contDiff.differentiable (by simp))
      (planeDet_fderiv_isotopy_pos ψ hψ hψ0 1) hD' hover (D i (φ i s))
    rw [hD']
    exact Iff.of_eq (congrArg (· = 1) h1)

/-- Two diagrams of which one is carried onto the other by an isotopy of the plane, each component
onto the component with the same number, have the same Gauss diagrams. -/
theorem NumberedIsotopic.hasGaussDiagram_iff (h : D.NumberedIsotopic D') (G : GaussDiagramB n) :
    D.HasGaussDiagram G ↔ D'.HasGaussDiagram G :=
  ⟨h.hasGaussDiagram, h.symm.hasGaussDiagram⟩

/-- A Gauss diagram of a plane diagram and a Gauss diagram of a diagram onto which an isotopy of
the plane carries it, each component onto the component with the same number, differ by a
renumbering of the arrows: the circles keep their numbers, and a bijection between the arrows
carries the cyclic word of each circle to the cyclic word of the same circle and keeps the
signs. -/
theorem NumberedIsotopic.iso (h : D.NumberedIsotopic D') (hG : D.HasGaussDiagram G)
    (hG' : D'.HasGaussDiagram G') : G.Iso G' := by
  obtain ⟨σ, hσ, hs⟩ := GaussDiagramB.exists_equiv_of_crossings
    (cross := fun i s j t => D' i s = D' j t ∧ D'.IsOver i s ∧ ¬ D'.IsOver j t)
    (pos := fun i s _ _ => D'.localWrithe (D' i s) = 1) (h.hasGaussDiagram hG) hG'
  exact ⟨Equiv.refl _, σ, hσ, hs⟩

/-- A Gauss diagram of a plane diagram gives a Gauss diagram of the plane diagram with relabelled
components: the same arrows with the same signs, on the relabelled circles. -/
theorem HasGaussDiagram.exists_reindex (hG : D.HasGaussDiagram G) (σ : Equiv.Perm (Fin n)) :
    ∃ G₂ : GaussDiagramB n, (D.reindex σ).HasGaussDiagram G₂ ∧ G.Iso G₂ := by
  obtain ⟨ends, θ, hcirc, hsort, hθ, harr, hsurj⟩ := hG
  refine ⟨⟨G.arrows, fun i => G.circle (σ i), fun i => G.nodup (σ i), fun e => ?_, G.sign⟩,
    ⟨fun i => ends (σ i), θ, fun i => hcirc (σ i), fun i => hsort (σ i), hθ, fun a i j hi hj => ?_,
      fun i s j t hs hs' ht ht' hc => hsurj (σ i) s (σ j) t hs hs' ht ht' hc⟩,
    σ.symm, Equiv.refl _, fun i => ?_, fun a => rfl⟩
  · obtain ⟨i, hi⟩ := G.mem_iff e
    exact ⟨σ.symm i, fun j => by rw [hi, Equiv.eq_symm_apply]⟩
  · obtain ⟨h1, h2⟩ := harr a (σ i) (σ j) hi hj
    refine ⟨h1, ?_⟩
    rw [h2]
    exact Iff.of_eq (congrArg (· = 1) (D.localWrithe_reindex σ _).symm)
  · show (G.circle i).map (Prod.map (Equiv.refl (Fin G.arrows)) id) = G.circle (σ (σ.symm i))
    rw [Equiv.apply_symm_apply]
    have h1 : Prod.map (Equiv.refl (Fin G.arrows)) (id : Bool → Bool) = id := by
      funext x
      rfl
    rw [h1]
    induction G.circle i using Quotient.inductionOn' with
    | h l => rw [Cycle.mk''_eq_coe, Cycle.map_coe, List.map_id]

/-- **Gauss diagrams of plane isotopic diagrams.**  A Gauss diagram of a plane diagram and a Gauss
diagram of a plane isotopic diagram differ by a renumbering of the circles and of the arrows: the
isotopy carries the circles of the first onto the circles of the second, and a bijection between
the arrows carries the cyclic word of each circle to the cyclic word of its image and keeps the
signs. -/
theorem PlaneIsotopic.iso (h : D.PlaneIsotopic D') (hG : D.HasGaussDiagram G)
    (hG' : D'.HasGaussDiagram G') : G.Iso G' := by
  obtain ⟨σ, h⟩ := h
  obtain ⟨G₂, hG₂, ρ, τ, hτ, hs⟩ := hG.exists_reindex σ
  obtain ⟨ρ', τ', hτ', hs'⟩ := h.iso hG₂ hG'
  refine ⟨ρ.trans ρ', τ.trans τ', fun i => ?_, fun a => (hs a).trans (hs' _)⟩
  have h1 := hτ' (ρ i)
  rw [← hτ i] at h1
  rw [Equiv.trans_apply, ← h1]
  induction G.circle i using Quotient.inductionOn' with
  | h l =>
    rw [Cycle.mk''_eq_coe, Cycle.map_coe, Cycle.map_coe, Cycle.map_coe, List.map_map]
    rfl

end Diagram.PlaneDiagram
