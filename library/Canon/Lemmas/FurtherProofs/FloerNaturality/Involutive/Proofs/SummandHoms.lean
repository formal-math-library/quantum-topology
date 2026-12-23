/-
Chain maps at self-conjugate structures from a retract that commutes with conjugation.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Degrees.Proofs.ReadingShifts
import Canon.Lemmas.FurtherProofs.FloerNaturality.Involutive.Proofs.SphereConjugation
import Canon.Lemmas.FurtherProofs.FloerNaturality.Involutive.Proofs.TowerTop
import Canon.Lemmas.FurtherProofs.FloerNaturality.Involutive.SelfConjugateSummand

/-!
# Chain maps at self-conjugate structures

The complex of a pair of handlebodies of an integral homology sphere is a retract of that of a pair
of a rational homology sphere with one self-conjugate structure, by morphisms that keep the absolute
degrees and commute with the conjugation involutions. Then the summand of this structure gives chain
maps there and back which keep the degrees, commute with the conjugation involutions and are not
zero at the top of the towers.

## Main definitions

* `FurtherProofs.FloerNaturality.CommutesWithConjugation`: morphisms that commute with conjugation
  involutions.
* `FurtherProofs.FloerNaturality.IsLocalHom`: the morphisms with these properties.

## Main results

* `FurtherProofs.FloerNaturality.CommonDiagram.exists_homs_of_retract`: the chain maps.
-/

noncomputable section

open CategoryTheory HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality StatementNotions
open FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading (GradingModels IsGradingFamily)
open FurtherProofs.DInvariant.FloerTheory.InvolutiveCobordism (isRationalHomologySphere)
open scoped Manifold ContDiff

namespace FurtherProofs.FloerNaturality

/-- The morphism commutes with conjugation involutions. -/
def CommutesWithConjugation {X M : BasedThreeManifold} {f : Flavour} {s : X.SpinClass}
    {t : M.SpinClass} {n : FloerVertex X f s} {m : FloerVertex M f t}
    (φ : vertexComplex n ⟶ vertexComplex m) : Prop :=
  ∀ {ι ι'}, IsConjugationInvolution n n ι → IsConjugationInvolution m m ι' → ∀ h h',
    VariableComplex.homMk (C := vertexComplex n) (C' := vertexComplex n) ι h ≫ φ =
      φ ≫ VariableComplex.homMk (C := vertexComplex m) (C' := vertexComplex m) ι' h'

/-- The morphism keeps the degrees, commutes with conjugation involutions and is not zero at the top
of the towers. -/
structure IsLocalHom (deg : DegreeFamily) {X M : BasedThreeManifold} {s : X.SpinClass}
    {t : M.SpinClass} {n : FloerVertex X .minus s} {m : FloerVertex M .minus t}
    (φ : vertexComplex n ⟶ vertexComplex m) : Prop where
  hasShift : (vertexDegrees deg n).HasShift (vertexDegrees deg m) 0 φ
  commutesWithConjugation : CommutesWithConjugation φ
  map_ne_zero : towerTop.map φ ≠ 0

variable {X M : BasedThreeManifold} {f : Flavour} {F : BasedSurface} {P Q : BodyPair F}

/-- Conjugation permutes the summands of the complex of the pair. -/
theorem CommonDiagram.IsConjugation.comp_eq {E : CommonDiagram X f P}
    {κ : (pairModel f).objAll P ⟶ (pairModel f).objAll P} (hκ : E.IsConjugation κ)
    {π : ∀ s, (pairModel f).objAll P ⟶ vertexComplex (E.vertex s)}
    (h : ∀ s, E.hom s ≫ π s = 𝟙 _) (h0 : ∀ s t, s ≠ t → E.hom s ≫ π t = 0) [Fintype X.SpinClass]
    (hsum : ∑ s, π s ≫ E.hom s = 𝟙 _) {a b : X.SpinClass}
    {ι : (E.vertex a).Chains →ₗ[ZMod 2] (E.vertex b).Chains}
    (hι : IsConjugationInvolution (E.vertex a) (E.vertex b) ι) (h₀ : _) :
    κ ≫ π b = π a ≫ VariableComplex.homMk (C := vertexComplex (E.vertex a))
      (C' := vertexComplex (E.vertex b)) ι h₀ := by
  rw [← Category.id_comp (κ ≫ π b), ← hsum, Preadditive.sum_comp, Finset.sum_eq_single a]
  · rw [Category.assoc, ← Category.assoc (E.hom a), ← hκ hι h₀, Category.assoc, h, Category.comp_id]
  · intro r _ hr
    obtain ⟨ι', hι'⟩ := exists_isConjugationInvolution (n := E.vertex r)
      (m := E.vertex (SmoothEulerStructure.conj r)) rfl (hasNaturalityMaps _) rfl
    have h₁ := areHomotopic_of_isConjugationInvolution rfl (hasNaturalityMaps _) hι' hι'
    have h₂ := h0 (SmoothEulerStructure.conj r) b fun e => hr ?_
    · rw [Category.assoc, ← Category.assoc (E.hom r), ← hκ hι' h₁.1, Category.assoc, h₂,
        Limits.comp_zero, Limits.comp_zero]
    · exact (conj_symm rfl).symm.trans ((congrArg _ (e.trans hι.1.symm)).trans (conj_symm rfl))
  · exact fun h => absurd (Finset.mem_univ a) h

/-- The structures of a rational homology sphere with a diagram of positive genus are finitely
many. -/
theorem CommonDiagram.finite_spinClass (E : CommonDiagram X f P)
    (hY : Manifold3.IsRationalHomologySphere (𝓡 3) X.carrier) (s : X.SpinClass) :
    Finite X.SpinClass := by
  obtain ⟨w, hw⟩ := DInvariant.FloerAnalysis.SpinClass.exists_isCompatibleField E.diagram
  exact (SpinClass.card_vectorFieldClass_le hY E.diagram (E.isDiagramPair s).genus_pos hw).1

/-- An absolute grading grades the minus complexes of diagrams with circles. -/
theorem exists_isMinusGrading_of_genus_pos {deg : DegreeFamily} (hdeg : IsAbsoluteGrading deg)
    (hX : Manifold3.IsRationalHomologySphere (𝓡 3) X.carrier) {s : X.SpinClass}
    {n : FloerVertex X .minus s} (hn : 0 < n.diagram.genus) : ∃ gr c, n.IsMinusGrading deg gr c :=
  have ht := hasTorsionChernClass_of_isRationalHomologySphere _ hX s
  let ⟨_, _, hM⟩ := hdeg.lifts n.diagram s hn ht
  ⟨_, _, hM.isMinusGrading rfl ht hdeg fun e => absurd e hn.ne'⟩

section Retract

variable {deg : DegreeFamily} (hdeg : IsAbsoluteGrading deg) {Ms : GradingModels}
  (hMs : IsGradingFamily Ms)
include hdeg hMs

/-- The projections to the summands of the complex of a pair keep the absolute degrees. -/
theorem CommonDiagram.hasShift_summand (hX : Manifold3.IsRationalHomologySphere (𝓡 3) X.carrier)
    (E : CommonDiagram X .minus P) (hP : P.IsTorsion)
    {π : ∀ s, (pairModel .minus).objAll P ⟶ vertexComplex (E.vertex s)}
    (h : ∀ s, E.hom s ≫ π s = 𝟙 _) (h0 : ∀ s t, s ≠ t → E.hom s ≫ π t = 0) [Fintype X.SpinClass]
    (hsum : ∑ s, π s ≫ E.hom s = 𝟙 _) (s : X.SpinClass) :
    (P.degrees Ms .minus).HasShift (vertexDegrees deg (E.vertex s)) 0 (π s) :=
  Degrees.hasShift_summand h h0 hsum (fun s =>
    let ⟨_, _, g⟩ := exists_isMinusGrading_of_genus_pos hdeg hX (E.isDiagramPair s).genus_pos
    isGraded_vertexDegrees hX g) (hP.isGraded hMs)
      (fun s => hasShift_homAll hMs hdeg hX (E.isDiagramPair s)) s

/-- **Chain maps at self-conjugate structures** from a retract of the complexes of pairs. -/
theorem CommonDiagram.exists_homs_of_retract
    (hX : Manifold3.IsIntegralHomologySphere (𝓡 3) X.carrier)
    (hM : Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier) (E : CommonDiagram X .minus P)
    (E' : CommonDiagram M .minus Q) (hP : P.IsTorsion) (hQ : Q.IsTorsion)
    {κ : (pairModel .minus).objAll P ⟶ (pairModel .minus).objAll P} (hi : IsIso κ)
    (hκ : E.IsConjugation κ)
    {κ' : (pairModel .minus).objAll Q ⟶ (pairModel .minus).objAll Q} (hκ' : E'.IsConjugation κ')
    {G : (pairModel .minus).objAll P ⟶ (pairModel .minus).objAll Q}
    {G' : (pairModel .minus).objAll Q ⟶ (pairModel .minus).objAll P} (hG : G ≫ G' = 𝟙 _)
    (hG₀ : (P.degrees Ms .minus).HasShift (Q.degrees Ms .minus) 0 G ∧
      (Q.degrees Ms .minus).HasShift (P.degrees Ms .minus) 0 G')
    (h₁ : κ ≫ G = G ≫ κ') (h₂ : κ' ≫ G' = G' ≫ κ) (s : X.SpinClass) {t : M.SpinClass}
    (ht : ∀ t', SmoothEulerStructure.conj t' = t' ↔ t' = t) :
    ∃ (φ : vertexComplex (E.vertex s) ⟶ vertexComplex (E'.vertex t))
      (ψ : vertexComplex (E'.vertex t) ⟶ vertexComplex (E.vertex s)),
      IsLocalHom deg φ ∧ IsLocalHom deg ψ := by
  have hX' := isRationalHomologySphere hX
  have := E.isIso_hom hX s
  obtain ⟨π, h, h0, hsum⟩ := E'.exists_summands hM t
  have := E'.finite_spinClass hM t
  have := Fintype.ofFinite M.SpinClass
  have key : ∀ {a b : M.SpinClass}, SmoothEulerStructure.conj a = b →
      κ' ≫ π b ≫ E'.hom b = π a ≫ E'.hom a ≫ κ' := fun {a b} hab => by
    obtain ⟨ι, hι⟩ := exists_isConjugationInvolution (n := E'.vertex a) (m := E'.vertex b) hab
      (hasNaturalityMaps _) rfl
    have h₀ := (areHomotopic_of_isConjugationInvolution hab (hasNaturalityMaps _) hι hι).1
    rw [← Category.assoc, hκ'.comp_eq h h0 hsum hι h₀, Category.assoc, hκ' hι h₀]
  obtain ⟨_, _, g⟩ := exists_isMinusGrading_of_genus_pos (n := E.vertex s) hdeg hX'
    (E.isDiagramPair s).genus_pos
  have h₃ := (towerTop.mapIso (asIso (E.hom s))).toLinearEquiv.finrank_eq.symm.trans
    (finrank_towerTop hX' g)
  obtain ⟨h₄, h₅⟩ := map_summand_ne_zero towerTop hsum (τ := SmoothEulerStructure.conj)
    (fun _ => conj_symm rfl) ht (fun _ => key rfl) h₁ h₂ hG h₃
  -- the degrees
  have hs : (vertexDegrees deg (E.vertex s)).HasShift (P.degrees Ms .minus) 0 (E.hom s) :=
    hasShift_homAll hMs hdeg hX' (E.isDiagramPair s)
  have hs' : (P.degrees Ms .minus).HasShift (vertexDegrees deg (E.vertex s)) 0 (inv (E.hom s)) :=
    .of_epi (isGraded_vertexDegrees hX' g) (hP.isGraded hMs) (isGraded_vertexDegrees hX' g) hs
      (by rw [IsIso.hom_inv_id, add_zero]; exact Degrees.hasShift_id _)
  refine ⟨E.hom s ≫ G ≫ π t, E'.hom t ≫ G' ≫ inv (E.hom s),
    ⟨hs.conj hG₀.1 (E'.hasShift_summand hdeg hMs hM hQ h h0 hsum t), fun hι hι' h₆ h₇ => ?_,
      fun e => h₄ ?_⟩, ⟨(hasShift_homAll hMs hdeg hM (E'.isDiagramPair t)).conj hG₀.2 hs',
        fun hι hι' h₆ h₇ => ?_, fun e => h₅ ?_⟩⟩
  · rw [← Category.assoc, hκ hι h₆]
    simp only [Category.assoc]
    rw [reassoc_of% h₁, hκ'.comp_eq h h0 hsum hι' h₇]
  · rw [← cancel_epi (towerTop.map (E.hom s)), ← Functor.map_comp, e, Limits.comp_zero]
  · rw [← Category.assoc, hκ' hι h₆]
    simp only [Category.assoc]
    rw [reassoc_of% h₂, ← cancel_mono (E.hom s)]
    simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    rw [hκ hι' h₇, IsIso.inv_hom_id_assoc]
  · rw [← cancel_mono (towerTop.map (inv (E.hom s))), ← Functor.map_comp, Category.assoc, e,
      Limits.zero_comp]

end Retract

end FurtherProofs.FloerNaturality

end
