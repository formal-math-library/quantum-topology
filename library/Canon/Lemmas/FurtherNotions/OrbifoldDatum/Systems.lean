import Canon.Lemmas.DefectTQFT.TrivialRT.DatumPoint
import Canon.Lemmas.FurtherNotions.OrbifoldDatum.Cells

/-!
# Systems of colours

A system gives colours to the surfaces and lines of a complex with the labels of a spherical
category, so that the colour of a line has the colours of its sheets as edges.  In a decorated
bordism that is the product of its incoming end with an interval, a system on this end extends, and
it restricts to the outgoing end.

## Main definitions

* `FurtherNotions.OrbifoldDatum.IsSystem`.
-/

open CategoryTheory Finset DefectTQFT DefectTQFT.StratifiedComplex

noncomputable section

universe u v₁ u₁

namespace FurtherNotions.OrbifoldDatum

variable {k : Type u} [Field k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  [Preadditive C] [Linear k C] {n : ℕ} {S : Fin n → C} {ψ : Fin n → kˣ} {φ : kˣ} {A B : Type*}
  {edge : B → Fin 3 → A} {F : Finset ℕ → A} {G : Finset ℕ → B}

variable (S ψ φ edge) in
/-- The colours `F` of surfaces and `G` of lines fit together: `edge` takes the colour of a line to
the colours of its three sheets. -/
structure IsSystem {c : ℕ} (K : StratifiedComplex (trivialRTLabel k) c)
    (μ : ∀ e : LineCell K, Marking e) (F : Finset ℕ → A) (G : Finset ℕ → B) : Prop where
  surface : IsStratal K ⟨2, sphericalSurface ψ φ⟩ F
  line : IsStratal K ⟨1, sphericalLine S ψ φ⟩ G
  apply_eq (e : LineCell K) (t : {t : SurfaceCell K // e.cell ⊆ t.cell}) :
    F t.1.cell = edge (G e.cell) (Fin.ofNat 3 ((μ e).number t))

variable {M N : DefectObj (_root_.trivialRTData k)} {W : Prebordism M N} (hW : W.IsDecorated)
  (hσ : ∀ t : SurfaceCell W.complex, t.label = sphericalSurface ψ φ)
  (hl : ∀ e : LineCell W.complex, e.label = sphericalLine S ψ φ)
  {μ : ObjectMarking M.complex} {ν : ObjectMarking N.complex}
  (D : Decoration W.complex W.inMap W.outMap μ ν)

include hW hσ in
/-- A colour of surfaces is the same on joined triangles. -/
theorem IsStratal.eq_of_joined (hF : IsStratal W.complex ⟨2, sphericalSurface ψ φ⟩ F)
    {s : Finset ℕ} {t t' : SurfaceCell W.complex} (h : SurfaceJoined W.complex s t t') :
    F t.cell = F t'.cell := by
  induction h with
  | refl => rfl
  | @tail b c _ hbc ih =>
    obtain ⟨f, σ, -, hb, hc, -, hf⟩ := hbc
    have hlab (t : SurfaceCell W.complex) :
        W.complex.label t.cell = some ⟨2, sphericalSurface ψ φ⟩ := hσ t ▸ t.label_eq
    have hf' : W.complex.label f = some ⟨2, sphericalSurface ψ φ⟩ := by
      rcases hW.hasFacets.frontier (hlab b) hb hf with h | h
      · exact hf.trans (congrArg some h)
      · exact absurd h (lt_irrefl _)
    exact ih.trans ((hF hb hf' (hlab b)).symm.trans (hF hc hf' (hlab c)))

section End

variable {O : DefectObj (_root_.trivialRTData k)} {f : ℕ → ℕ} {κ : ℤˣ}
  (hcone : ∀ v ∈ O.complex.vertices, EquivalentRel (O.complex.link v).faces
    (W.complex.link (f v), f) (O.complex.endCone v κ, (· + 1)))

include hcone

include hσ in
theorem surface_label_of_end (s : SurfaceCell O.complex) :
    O.complex.label s.cell = some ⟨2, sphericalSurface ψ φ⟩ := by
  obtain ⟨t, -, ht, -⟩ := exists_surfaceCell_of_end hcone s
  exact ht.symm.trans (hσ t) ▸ s.label_eq

include hl in
theorem line_label_of_end (p : LineCell O.complex) :
    O.complex.label p.cell = some ⟨1, sphericalLine S ψ φ⟩ := by
  obtain ⟨a, ha⟩ := card_eq_one.1 (show p.cell.card = 1 by simpa using p.card_eq)
  have hp := ha ▸ p.label_eq
  obtain ⟨e, he⟩ := exists_lineCell_of_lineEnd hcone hp
  exact (label_eq_of_end hcone hp e he).symm.trans (hl e) ▸ p.label_eq

end End

include hW hσ hl in
/-- **A system on the incoming end extends.** -/
theorem IsSystem.exists_extension (h : IsCollar W.complex M.complex W.inMap)
    (hFG : IsSystem S ψ φ edge M.complex μ F G) :
    ∃ F' G', IsSystem S ψ φ edge W.complex D.marking F' G' ∧
      (∀ s, M.complex.label s = some ⟨2, sphericalSurface ψ φ⟩ → F' (s.image W.inMap) = F s) ∧
      ∀ s, M.complex.label s = some ⟨1, sphericalLine S ψ φ⟩ → G' (s.image W.inMap) = G s := by
  obtain ⟨F', hF', hFF⟩ := h.exists_extension hFG.surface
  obtain ⟨G', hG', hGG⟩ := h.exists_extension hFG.line
  have hF (s : SurfaceCell M.complex) : F' (s.cell.image W.inMap) = F s.cell :=
    hFF _ (surface_label_of_end hσ hW.cone_in s)
  have hG (p : LineCell M.complex) : G' (p.cell.image W.inMap) = G p.cell :=
    hGG _ (line_label_of_end hl hW.cone_in p)
  have hG' {v : ℕ} {e : LineCell W.complex} (he : v ∈ e.cell)
      (hv : W.complex.label {v} = some ⟨1, sphericalLine S ψ φ⟩) : G' {v} = G' e.cell :=
    hG' (singleton_subset_iff.2 he) hv (hl e ▸ e.label_eq)
  let Q (e : LineCell W.complex) : Prop := ∀ t : {t : SurfaceCell W.complex // e.cell ⊆ t.cell},
    F' t.1.cell = edge (G' e.cell) (Fin.ofNat 3 ((D.marking e).number t))
  have hnum {e : LineCell W.complex} {v : ℕ} (he : v ∈ e.cell)
      (t : {t : SurfaceCell W.complex // e.cell ⊆ t.cell}) :
      (finRotate _ ^ D.turn e v) ((D.marking e).number t) = (D.marking e).number t :=
    DatumSphere.rotation_eq (hl e) (D.turn_isSymmetry e v he) _
  have key (e : LineCell W.complex) : Q e = True := by
    refine line_apply_eq hW h (F := fun _ => True) (ξ := Q) (fun _ _ _ _ _ => rfl)
      (fun v hv hi ho e e' he he' => ?_) (fun p e hpe => eq_true fun t => ?_) (hl e)
    · have step {e e' : LineCell W.complex} (he : v ∈ e.cell) (he' : v ∈ e'.cell) (hQ : Q e) :
          Q e' := fun t' => by
        obtain ⟨t, ht⟩ := hW.exists_surfaceJoined_line hv hi ho e' e he' he t'
        have h1 := D.turn_line hv hi ho e' e t' t he' he ht
        rw [hnum he', hnum he] at h1
        rw [hF'.eq_of_joined hW hσ ht, hQ t, ← hG' he hv, hG' he' hv, h1]
      exact propext ⟨step he he', step he' he⟩
    · obtain ⟨a, ha⟩ := card_eq_one.1 (show p.cell.card = 1 by simpa using p.card_eq)
      have hae : W.inMap a ∈ e.cell := hpe (by simp [ha])
      obtain ⟨t₀, t₁, hj, ht, h1⟩ := exists_turn_eq_of_end hW.cone_in
        (fun a σ h => exists_edge_of_surface_vertex h) D.1 D.2.2.2.2.1 ha e hae t
      rw [hnum hae] at h1
      have h2 := (hW.label_in _ t₀.1.mem_faces).trans (surface_label_of_end hσ hW.cone_in t₀.1)
      have h3 : G p.cell = G' e.cell := by
        have h := (hW.label_in _ p.mem_faces).trans (line_label_of_end hl hW.cone_in p)
        rw [ha, image_singleton] at h
        rw [← hG, ha, image_singleton, hG' hae h]
      rw [hF'.eq_of_joined hW hσ hj, ← hF' ht h2 (hσ t₁ ▸ t₁.label_eq), hF, hFG.apply_eq p t₀, h3,
        h1]
  exact ⟨F', G', ⟨hF', ‹_›, fun e t => (key e).mpr trivial t⟩, hFF, hGG⟩

include hW hσ hl in
/-- **A system restricts to the ends.** -/
theorem IsSystem.restrict (hFG : IsSystem S ψ φ edge W.complex D.marking F G)
    {O : DefectObj (_root_.trivialRTData k)} {f : ℕ → ℕ} {κ : ℤˣ} {ρ : ObjectMarking O.complex}
    (hlab : ∀ s ∈ O.complex.faces, W.complex.label (s.image f) = O.complex.label s)
    (hcone : ∀ v ∈ O.complex.vertices, EquivalentRel (O.complex.link v).faces
      (W.complex.link (f v), f) (O.complex.endCone v κ, (· + 1)))
    (hturn : ∀ (e : LineCell W.complex) (p : LineCell O.complex) (v : ℕ)
      (t : {t : SurfaceCell W.complex // e.cell ⊆ t.cell})
      (t₀ : {t : SurfaceCell O.complex // p.cell ⊆ t.cell}) (t₁ : SurfaceCell W.complex),
        p.cell.image f = {v} → v ∈ e.cell → SurfaceJoined W.complex {v} t.1 t₁ →
        t₀.1.cell.image f ⊆ t₁.cell →
        (((finRotate _ ^ D.turn e v) ((D.marking e).number t)) : ℕ) = (ρ p).number t₀) :
    IsSystem S ψ φ edge O.complex ρ (fun s => F (s.image f)) fun s => G (s.image f) where
  surface s t hst hs ht := hFG.surface (image_subset_image hst)
    ((hlab s (mem_faces.2 (by rw [hs]; rfl))).trans hs)
    ((hlab t (mem_faces.2 (by rw [ht]; rfl))).trans ht)
  line s t hst hs ht := hFG.line (image_subset_image hst)
    ((hlab s (mem_faces.2 (by rw [hs]; rfl))).trans hs)
    ((hlab t (mem_faces.2 (by rw [ht]; rfl))).trans ht)
  apply_eq p t₀ := by
    obtain ⟨a, ha⟩ := card_eq_one.1 (show p.cell.card = 1 by simpa using p.card_eq)
    have hp := ha ▸ p.label_eq
    obtain ⟨e, he⟩ := exists_lineCell_of_lineEnd hcone hp
    have hsize : e.label.size = p.label.size := by rw [label_eq_of_end hcone hp e he]
    obtain ⟨t, ht⟩ := (D.marking e).number.surjective (Fin.cast hsize.symm ((ρ p).number t₀))
    obtain ⟨s₀, t₁, hj, hs, h1⟩ := exists_turn_eq_of_end hcone
      (fun a σ h => exists_edge_of_surface_vertex h) D.1 hturn ha e he t
    have hnum : (finRotate _ ^ D.turn e (f a)) ((D.marking e).number t) = (D.marking e).number t :=
      DatumSphere.rotation_eq (hl e) (D.turn_isSymmetry e _ he) _
    have h1' : ((D.marking e).number t : ℕ) = (ρ p).number s₀ := hnum ▸ h1
    obtain rfl : s₀ = t₀ := (ρ p).number.injective (Fin.ext (h1'.symm.trans (congrArg Fin.val ht)))
    have h2 := (hlab _ s₀.1.mem_faces).trans (surface_label_of_end hσ hcone s₀.1)
    have h3 : G (p.cell.image f) = G e.cell := by
      have h := (hlab _ p.mem_faces).trans (line_label_of_end hl hcone p)
      exact hFG.line (by rw [ha, image_singleton]; exact singleton_subset_iff.2 he) h
        (hl e ▸ e.label_eq)
    rw [hFG.surface hs h2 (hσ t₁ ▸ t₁.label_eq), ← hFG.surface.eq_of_joined hW hσ hj,
      hFG.apply_eq e t, h3, h1']

end FurtherNotions.OrbifoldDatum
