/-
The bordisms that subdivide an end of a cylinder.
-/
import Canon.Lemmas.DefectTQFT.Bord.CylinderValid
import Canon.Lemmas.DefectTQFT.Gray.Realise.ChartTransition
import Canon.Lemmas.FurtherTheory.RTDefect.IsoAlong
import Canon.Lemmas.FurtherTheory.RTDefect.SubdividedCylinder

/-!
# Changing the triangulation of an end

The cylinder on an object with one end subdivided is a decorated bordism between the subdivision
and the object.

## Main results

* `FurtherTheory.RTDefect.exists_changeIn`, `FurtherTheory.RTDefect.exists_changeOut`: these
  bordisms, whose complexes are mapped to the cylinder linearly on simplices.
-/

open Set Filter Topology DefectTQFT DefectTQFT.StratifiedComplex DefectTQFT.Prebordism

noncomputable section

universe u

namespace FurtherTheory.RTDefect

variable {n : ℕ} {D : DefectTQFT.DefectData.{u} n} {N N' : DefectObj D} {gE : ℕ → ℕ → ℝ}

/-- The cylinder on an object with its level `lo` subdivided and its level `hi` kept has both as
ends and is modelled on the defect data elsewhere. -/
theorem exists_changedPrism (e : Iso N'.complex N.complex)
    (he : ∀ x, (e.toHomeomorph x).1 = evalAt N'.complex gE x) {lo hi : ℕ}
    (hends : lo = 0 ∧ hi = 2 ∨ lo = 2 ∧ hi = 0) {Rlo Rhi : ℕ → StratifiedComplex D.Label 1}
    {flo fhi : ℕ → ℕ}
    (hlo : ∀ u ∈ N'.complex.vertices, EquivalentRel (N'.complex.link u).faces
      ((prism N'.complex).link (3 * u + lo), (3 * · + lo)) (Rlo u, flo))
    (hhi : ∀ u ∈ N.complex.vertices, EquivalentRel (N.complex.link u).faces
      ((prism N.complex).link (3 * u + hi), (3 * · + hi)) (Rhi u, fhi)) :
    ∃ (R : StratifiedComplex D.Label 0) (g : ℕ → ℕ → ℝ) (E : Iso R (prism N.complex))
      (f f₂ : ℕ → ℕ), (∀ x, (E.toHomeomorph x).1 = evalAt R g x) ∧
      Set.InjOn f N'.complex.vertices ∧ Set.InjOn f₂ N.complex.vertices ∧
      (∀ s ∈ N'.complex.faces, R.label (s.image f) = N'.complex.label s) ∧
      (∀ s ∈ N.complex.faces, R.label (s.image f₂) = N.complex.label s) ∧
      Disjoint (f '' N'.complex.vertices) (f₂ '' N.complex.vertices) ∧
      (∀ v ∈ R.vertices, v ∉ f '' N'.complex.vertices → v ∉ f₂ '' N.complex.vertices →
        IsModelledAt D.adjacency R v) ∧
      (∀ u ∈ N'.complex.vertices,
        EquivalentRel (N'.complex.link u).faces (R.link (f u), f) (Rlo u, flo)) ∧
      (∀ u ∈ N.complex.vertices,
        EquivalentRel (N.complex.link u).faces (R.link (f₂ u), f₂) (Rhi u, fhi)) ∧
      IsAlong (R := N'.complex) (R' := N.complex) E f (3 * · + lo) e.toHomeomorph ∧
      IsAlong (R := N.complex) (R' := N.complex) E f₂ (3 * · + hi) id := by
  obtain ⟨R, g, E, f, f₂, hE, hf, hf₂, hfR, hf₂R, hd, hin, hout, hmid⟩ :=
    exists_subdividedPrism e.toHomeomorph.toEquiv he hends
  obtain ⟨CN, hCN⟩ := exists_selfDrawing (prism N.complex)
  have hvol : IsVolume (selfSet (prism N.complex)) (selfLabel (prism N.complex))
      (selfVol (prism N.complex)) := fun _ _ q W _ _ _ => selfVol_sum_smul q W
  obtain ⟨C, hC⟩ := CN.exists_comp_iso E hvol
  obtain ⟨Φ, hΦi, hΦo⟩ := IsoAlong.cylinder e
  obtain ⟨CN', hCN'⟩ := CN.exists_comp_iso Φ hvol
  let ρ : ℕ → N.complex.Space → (prism N.complex).vertexFinset → ℝ :=
    fun k x v => markPoint (3 * · + k) N.complex.vertexFinset x.1 v
  have hplace : ∀ {k : ℕ} {x : N.complex.Space} {y : (prism N.complex).Space},
      y.1 = markPoint (3 * · + k) N.complex.vertexFinset x.1 → (CN.toHomeomorph y).1 = ρ k x :=
    fun {k x y} hy => funext fun v => (hCN y v).trans (congrFun hy v)
  have hinj : ∀ (k : ℕ) (s : Set ℕ), Set.InjOn (3 * · + k) s := fun k _ a _ b _ h => by
    simp only at h; omega
  have hlab : ∀ {k : ℕ}, k = 0 ∨ k = 2 → ∀ (M : DefectObj D), ∀ s ∈ M.complex.faces,
      (prism M.complex).label (s.image (3 * · + k)) = M.complex.label s := by
    rintro k (rfl | rfl) M
    exacts [(hasEnds_cylinder M).label_in, (hasEnds_cylinder M).label_out]
  have hΦ : ∀ {k : ℕ}, k = 0 ∨ k = 2 → IsAlong (R := N'.complex) (R' := N.complex) Φ
      (3 * · + k) (3 * · + k) e.toHomeomorph := by
    rintro k (rfl | rfl)
    exacts [hΦi, hΦo]
  have hlo02 : lo = 0 ∨ lo = 2 := hends.imp And.left And.left
  have hhi02 : hi = 0 ∨ hi = 2 := hends.symm.imp And.right And.right
  obtain ⟨hl, hc⟩ := C.end_of_marking (ρ := fun x => ρ lo (e.toHomeomorph x)) hf hfR
    (fun x y hy => by rw [hC]; exact hplace (hin x y hy)) CN' (hinj lo _) (hlab hlo02 N')
    (fun x y hy => by rw [hCN']; exact hplace (hΦ hlo02 x y hy))
    (fun _ => Eventually.of_forall fun _ => Iff.rfl) hlo
  obtain ⟨hl₂, hc₂⟩ := C.end_of_marking (ρ := ρ hi) hf₂ hf₂R
    (fun x y hy => by rw [hC]; exact hplace (hout x y hy)) CN (hinj hi _) (hlab hhi02 N)
    (fun x y hy => hplace hy) (fun _ => Eventually.of_forall fun _ => Iff.rfl) hhi
  refine ⟨R, g, E, f, f₂, hE, hf, hf₂, hl, hl₂, hd, fun v hv hv₁ hv₂ => ?_, hc, hc₂, hin, hout⟩
  obtain ⟨u, hu, hgv⟩ := hmid v hv hv₁ hv₂
  have hpoint : ∀ {P : StratifiedComplex D.Label 0} {k : ℕ}, k ∈ P.vertices →
      ∃ x : P.Space, x.1 = (Pi.single k 1 : ℕ → ℝ) := fun {P k} hk =>
    ⟨⟨Pi.single k 1, mem_points_of_mem_faces (s := {k}) hk
      (fun j => by by_cases h : j = k <;> simp [h])
      (fun j hj => Pi.single_eq_of_ne (by simpa using hj) _) (by simp)⟩, rfl⟩
  obtain ⟨x, hx⟩ := hpoint hv
  obtain ⟨y, hy⟩ := hpoint (P := prism N.complex) (k := 3 * u + 1)
    (mem_vertices_prism.2 (by rwa [show (3 * u + 1) / 3 = u by omega]))
  refine C.isModelledAt_of_chart CN x hx y hy ?_ (Eventually.of_forall fun _ => Iff.rfl)
    (.refl _) (isModelledAt_cylinder N hu)
  rw [hC, show E.toHomeomorph x = y from Subtype.ext (by
    rw [hE, evalAt_single_point g x hx, hgv, hy])]

/-- A cylinder with the incoming end subdivided is a bordism. -/
theorem exists_changeIn (e : Iso N'.complex N.complex)
    (he : ∀ x, (e.toHomeomorph x).1 = evalAt N'.complex gE x) :
    ∃ (U : DefectBordism N' N) (g : ℕ → ℕ → ℝ) (E : Iso U.complex (cylinder N).complex),
      (∀ x, (E.toHomeomorph x).1 = evalAt U.complex g x) ∧
      IsAlong (R := N'.complex) (R' := N.complex) E U.inMap (cylinder N).inMap e.toHomeomorph ∧
      IsAlong (R := N.complex) (R' := N.complex) E U.outMap (cylinder N).outMap id := by
  obtain ⟨R, g, E, f, f₂, hE, hf, hf₂, hl, hl₂, hd, hm, hc, hc₂, hi, ho⟩ :=
    exists_changedPrism e he (.inl ⟨rfl, rfl⟩) (fun u hu => cone_in_cylinder N' hu) fun u hu =>
      cone_out_cylinder N hu
  exact ⟨⟨R, f, f₂, hf, hf₂, hl, hl₂, hd, hm, hc, hc₂⟩, g, E, hE, hi, ho⟩

/-- A cylinder with the outgoing end subdivided is a bordism. -/
theorem exists_changeOut (e : Iso N'.complex N.complex)
    (he : ∀ x, (e.toHomeomorph x).1 = evalAt N'.complex gE x) :
    ∃ (U : DefectBordism N N') (g : ℕ → ℕ → ℝ) (E : Iso U.complex (cylinder N).complex),
      (∀ x, (E.toHomeomorph x).1 = evalAt U.complex g x) ∧
      IsAlong (R := N.complex) (R' := N.complex) E U.inMap (cylinder N).inMap id ∧
      IsAlong (R := N'.complex) (R' := N.complex) E U.outMap (cylinder N).outMap
        e.toHomeomorph := by
  obtain ⟨R, g, E, f, f₂, hE, hf, hf₂, hl, hl₂, hd, hm, hc, hc₂, hi, ho⟩ :=
    exists_changedPrism e he (.inr ⟨rfl, rfl⟩) (fun u hu => cone_out_cylinder N' hu) fun u hu =>
      cone_in_cylinder N hu
  exact ⟨⟨R, f₂, f, hf₂, hf, hl₂, hl, hd.symm, fun v hv h₂ h₁ => hm v hv h₁ h₂, hc₂, hc⟩, g, E, hE,
    ho, hi⟩

end FurtherTheory.RTDefect

end
