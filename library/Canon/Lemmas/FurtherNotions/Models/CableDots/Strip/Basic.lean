/-
Pictures in the strip of radius and real place, swept between framed alternating cables.
-/
import Canon.FoamCategories.Kirby.ColouredHomology
import Canon.Models.StatementNotions.Shapes.Constructor
import Canon.Lemmas.FurtherNotions.Models.Shapes.CurveFamilies

/-!
# Pictures in the strip

An alternating cable of a tube consists of parallels at real places of the disc, framed by the
vector `I`.  Curves of radius and real place sweep cobordisms between such cables in the shell;
the vector `I` is transverse to them as soon as the plane curves are immersed.  A strip path is a
family of immersed plane curves which join the parallels of two cables, a strip picture one that
is embedded over each component.  Every strip picture has a diagram.

## Main definitions and results

* `FoamCat.KirbyColour.isPlaced_framedCable`: the parallels of a framed cable.
* `FoamCat.KirbyColour.stripCurve p h`: a plane curve lifted by a height.
* `FoamCat.KirbyColour.IsStripPath`, `FoamCat.KirbyColour.IsStrip`: paths and pictures.
* `FoamCat.KirbyColour.stripShape comp p`: the shape of a picture.
* `FoamCat.KirbyColour.IsStrip.exists_diagram`: the diagram of a picture.
-/

open scoped Manifold ContDiff
open Set Function
open Lasagna (copyRadius)

noncomputable section

namespace FoamCat.KirbyColour

variable {n : ℕ} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {m m' : Fin n → ℕ}

/-- The parallels of a framed cable. -/
theorem isPlaced_framedCable (T : Knot.Tube L) (m : Fin n → ℕ) :
    Lasagna.Shape.IsPlaced T.toSphere (framedCable T m) (fun a : Parallel m => a.1)
      (fun a => (copyRadius a.2 : ℂ)) fun a => parallelSign a.2 := by
  refine ⟨fun a => parallelSign_mul_self _, fun a b hc h => ?_, ?_, ?_⟩
  · exact Sigma.ext hc ((Fin.heq_ext_iff (congrArg m hc)).2
      (Lasagna.Strand.copyRadius_injective (Complex.ofReal_injective h)))
  · ext v
    constructor
    · rintro ⟨i, t, a, ha, rfl⟩
      exact ⟨_, t, a, ha, rfl⟩
    · rintro ⟨a, t, c, hc, rfl⟩
      obtain ⟨i, rfl⟩ := (Fintype.equivFin (Parallel m)).symm.surjective a
      exact ⟨i, t, c, hc, rfl⟩
  · ext v
    constructor
    · rintro ⟨i, t, rfl⟩
      exact ⟨_, _, rfl⟩
    · rintro ⟨a, t, rfl⟩
      obtain ⟨i, rfl⟩ := (Fintype.equivFin (Parallel m)).symm.surjective a
      refine ⟨i, parallelSign ((Fintype.equivFin (Parallel m)).symm i).2 * t, ?_⟩
      simp only [← mul_assoc, parallelSign_mul_self, one_mul]

variable {κ : Type} {comp : κ → Fin n}

/-- A curve of radius and real place, lifted by a height in the imaginary direction. -/
def stripCurve (p : ℝ → ℝ × ℝ) (h : ℝ → ℝ) (u : ℝ) : ℝ × ℂ :=
  ((p u).1, ((p u).2 : ℂ) + (h u : ℂ) * Complex.I)

/-- A lifted curve is smooth. -/
theorem contDiff_stripCurve {p : ℝ → ℝ × ℝ} {h : ℝ → ℝ} (hp : ContDiff ℝ ∞ p)
    (hh : ContDiff ℝ ∞ h) : ContDiff ℝ ∞ (stripCurve p h) :=
  hp.fst.prodMk ((Complex.ofRealCLM.contDiff.comp hp.snd).add
    ((Complex.ofRealCLM.contDiff.comp hh).mul contDiff_const))

/-- The velocity of a lifted curve. -/
theorem deriv_stripCurve {p : ℝ → ℝ × ℝ} {h : ℝ → ℝ} (hp : Differentiable ℝ p)
    (hh : Differentiable ℝ h) (u : ℝ) :
    deriv (stripCurve p h) u =
      ((deriv p u).1, ((deriv p u).2 : ℂ) + ((deriv h u : ℝ) : ℂ) * Complex.I) := by
  have h1 : HasDerivAt (fun v => (p v).1) (deriv p u).1 u :=
    (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p u)).comp_hasDerivAt u (hp u).hasDerivAt
  have h2 : HasDerivAt (fun v => (p v).2) (deriv p u).2 u :=
    (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p u)).comp_hasDerivAt u (hp u).hasDerivAt
  exact (h1.prodMk (h2.ofReal_comp.add ((hh u).hasDerivAt.ofReal_comp.mul_const Complex.I))).deriv

/-- The lifts of immersed plane curves have the vector `I` nowhere tangent. -/
theorem re_deriv_stripCurve_ne_zero {p : ℝ → ℝ × ℝ} {h : ℝ → ℝ} (hp : Differentiable ℝ p)
    (hh : Differentiable ℝ h) {u : ℝ} (hne : deriv p u ≠ 0)
    (h0 : (deriv (stripCurve p h) u).1 = 0) : (deriv (stripCurve p h) u).2.re ≠ 0 := by
  rw [deriv_stripCurve hp hh] at h0 ⊢
  intro h1
  exact hne (Prod.ext h0 (by simpa using h1))

/-- Lifted curves which meet have the same point in the strip and the same height. -/
theorem stripCurve_inj {p q : ℝ → ℝ × ℝ} {h g : ℝ → ℝ} {u v : ℝ}
    (e : stripCurve p h u = stripCurve q g v) : p u = q v ∧ h u = g v := by
  simp only [stripCurve, Prod.mk.injEq, Complex.ext_iff] at e
  obtain ⟨h1, h2, h3⟩ := e
  simp at h2 h3
  exact ⟨Prod.ext h1 h2, h3⟩

/-- Plane curves over the unit interval are **a strip path** from the parallels `m` at the radius
`r` to the parallels `m'` at the radius `1`: immersed curves in the shell which join the places
of the parallels, each of them, run with its direction. -/
structure IsStripPath (r : ℝ) (m m' : Fin n → ℕ) (comp : κ → Fin n) (p : κ → ℝ → ℝ × ℝ) :
    Prop where
  /-- The curves are smooth. -/
  contDiff : ∀ α, ContDiff ℝ ∞ (p α)
  /-- They stay in the closed shell. -/
  mem_Icc : ∀ α, ∀ u ∈ Icc (0 : ℝ) 1, (p α u).1 ∈ Icc r 1
  /-- Their inner points are in the open shell. -/
  mem_Ioo : ∀ α, ∀ u ∈ Ioo (0 : ℝ) 1, (p α u).1 ∈ Ioo r 1
  /-- They are immersed. -/
  deriv_ne_zero : ∀ α, ∀ u ∈ Icc (0 : ℝ) 1, deriv (p α) u ≠ 0
  /-- The ends are parallels, running with the growing radius. -/
  exists_end : ∀ α, ∀ u : ℝ, u = 0 ∨ u = 1 →
    (∃ a : Parallel m, comp α = a.1 ∧ p α u = (r, copyRadius a.2) ∧
      0 < parallelSign a.2 * (deriv (p α) u).1) ∨
    ∃ a : Parallel m', comp α = a.1 ∧ p α u = (1, copyRadius a.2) ∧
      0 < parallelSign a.2 * (deriv (p α) u).1
  /-- Every parallel of the inner cable is an end. -/
  exists_inner : ∀ a : Parallel m, ∃ α, ∃ u : ℝ, (u = 0 ∨ u = 1) ∧ comp α = a.1 ∧
    p α u = (r, copyRadius a.2)
  /-- Every parallel of the outer cable is an end. -/
  exists_outer : ∀ a : Parallel m', ∃ α, ∃ u : ℝ, (u = 0 ∨ u = 1) ∧ comp α = a.1 ∧
    p α u = (1, copyRadius a.2)

/-- A strip path is **a strip picture** if it is embedded over each component. -/
structure IsStrip (r : ℝ) (m m' : Fin n → ℕ) (comp : κ → Fin n) (p : κ → ℝ → ℝ × ℝ) : Prop
    extends IsStripPath r m m' comp p where
  /-- The curves of one component are embedded and disjoint. -/
  injective : ∀ α β, ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, comp α = comp β →
    p α u = p β v → α = β ∧ u = v

/-- The shape of plane curves in the strip. -/
def stripShape (comp : κ → Fin n) (p : κ → ℝ → ℝ × ℝ) : Lasagna.Shape n :=
  Lasagna.Shape.ofCurves comp fun α => stripCurve (p α) 0

variable {r : ℝ} {p : κ → ℝ → ℝ × ℝ}

/-- A strip path lifted by heights which vanish at the ends, embedded over each component, has a
diagram. -/
theorem IsStripPath.exists_diagram_lift [Fintype κ] (T : Knot.Tube L)
    (h : IsStripPath r m m' comp p) (hr : r ∈ Ioo (0 : ℝ) 1) (H : κ → ℝ → ℝ)
    (hH : ∀ α, ContDiff ℝ ∞ (H α)) (h0 : ∀ α, H α 0 = 0 ∧ H α 1 = 0)
    (hinj : ∀ α β, ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, comp α = comp β →
      stripCurve (p α) (H α) u = stripCurve (p β) (H β) v → α = β ∧ u = v) :
    ∃ E : Lasagna.Diagram (fun _ : Unit => framedCable T m) (framedCable T m'),
      (∀ q, (E.ball ()).toFun q = r • q) ∧
        E.surface.HasShape T.toSphere (Lasagna.Shape.ofCurves comp fun α =>
          stripCurve (p α) (H α)) := by
  have hd : ∀ α, Differentiable ℝ (p α) := fun α => (h.contDiff α).differentiable (by simp)
  have hdH : ∀ α, Differentiable ℝ (H α) := fun α => (hH α).differentiable (by simp)
  have hat : ∀ α, ∀ u : ℝ, u = 0 ∨ u = 1 →
      stripCurve (p α) (H α) u = ((p α u).1, ((p α u).2 : ℂ)) ∧
        (deriv (stripCurve (p α) (H α)) u).1 = (deriv (p α) u).1 := fun α u hu => by
    refine ⟨?_, by rw [deriv_stripCurve (hd α) (hdH α)]⟩
    rcases hu with rfl | rfl <;> simp [stripCurve, h0]
  refine Lasagna.Shape.exists_diagram_of_placed (isPlaced_framedCable T m)
    (isPlaced_framedCable T m') hr (fun α => contDiff_stripCurve (h.contDiff α) (hH α)) h.mem_Icc
    h.mem_Ioo (fun α u hu => re_deriv_stripCurve_ne_zero (hd α) (hdH α) (h.deriv_ne_zero α u hu))
    hinj (fun α u hu => ?_) (fun a => ?_) fun a => ?_
  · obtain ⟨e, e'⟩ := hat α u hu
    rw [e, e']
    rcases h.exists_end α u hu with ⟨a, ha, he, hs⟩ | ⟨a, ha, he, hs⟩
    · exact .inl ⟨a, ha, by rw [he], hs⟩
    · exact .inr ⟨a, ha, by rw [he], hs⟩
  · obtain ⟨α, u, hu, ha, he⟩ := h.exists_inner a
    exact ⟨α, u, hu, ha, by rw [(hat α u hu).1, he]⟩
  · obtain ⟨α, u, hu, ha, he⟩ := h.exists_outer a
    exact ⟨α, u, hu, ha, by rw [(hat α u hu).1, he]⟩

/-- **Every strip picture has a diagram.** -/
theorem IsStrip.exists_diagram [Fintype κ] (T : Knot.Tube L) (h : IsStrip r m m' comp p)
    (hr : r ∈ Ioo (0 : ℝ) 1) :
    ∃ E : Lasagna.Diagram (fun _ : Unit => framedCable T m) (framedCable T m'),
      (∀ q, (E.ball ()).toFun q = r • q) ∧
        E.surface.HasShape T.toSphere (stripShape comp p) :=
  h.exists_diagram_lift T hr 0 (fun _ => contDiff_const) (fun _ => ⟨rfl, rfl⟩)
    fun α β u hu v hv hc e => h.injective α β u hu v hv hc (stripCurve_inj e).1

end FoamCat.KirbyColour

end
