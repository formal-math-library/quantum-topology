/-
Values of cobordisms on the integral chains of drawn records, up to sign.
-/
import Canon.Knot.BallSurface.Proofs.Khovanov.FormalPullback
import Canon.Lemmas.FurtherProofs.ExoticSurfaces.Proofs.RecordChains

/-!
# Values of cobordisms on integral chains

A cobordism between drawn records carries each integral cycle of the first to one of the second,
up to sign and boundaries, by any of its formal values.  This passes to stacks and along isotopies,
and for a shown step it is the map of that step.

## Main definitions and results

* `FurtherProofs.ExoticSurfaces.IsValueAt`: the cobordism carries one chain to another;
* `FurtherProofs.ExoticSurfaces.IsValueAt.stack`, `of_isotopicB`, `isValueAt_step`.
-/

noncomputable section

open CategoryTheory BarNatan Lasagna
open scoped Manifold
open Canon.BarNatan (toKobUpToSign)
open Canon.LinkCobordism (drawnBracket)
open Canon.LinkHomology (Chains formalChains formalChains_comm formalChains_comp isPlanar_diagram
  khovanovDifferential)
open TopologicalFour.BallSurfaces

attribute [local instance] Mat_.linear

namespace FurtherProofs.ExoticSurfaces

/-- Two chains of labelled states agree up to sign and boundaries. -/
def AgreeUpToSign {D : Canon.LinkDiagram} (v w : Chains ℤ D) : Prop :=
  ∃ ε : ℤˣ, v - (ε : ℤ) • w ∈ LinearMap.range (khovanovDifferential ℤ D)

namespace AgreeUpToSign

variable {D : Canon.LinkDiagram} {u v w : Chains ℤ D}

theorem refl (v : Chains ℤ D) : AgreeUpToSign v v := ⟨1, by simp⟩

theorem symm (h : AgreeUpToSign v w) : AgreeUpToSign w v := by
  obtain ⟨ε, h⟩ := h
  refine ⟨ε, ?_⟩
  convert Submodule.smul_mem _ (-(ε : ℤ)) h using 1
  rw [smul_sub, smul_smul, neg_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one]
  module

theorem trans (h : AgreeUpToSign u v) (h' : AgreeUpToSign v w) : AgreeUpToSign u w := by
  obtain ⟨ε, h⟩ := h
  obtain ⟨ε', h'⟩ := h'
  refine ⟨ε * ε', ?_⟩
  convert add_mem h (Submodule.smul_mem _ (ε : ℤ) h') using 1
  push_cast
  module

/-- Formal maps keep the agreement. -/
theorem map {Z Z' : Canon.DrawnDiagram} {v w : Chains ℤ Z.diagram} (h : AgreeUpToSign v w)
    (φ : drawnBracket Z ⟶ drawnBracket Z') :
    AgreeUpToSign (formalChains ℤ φ v) (formalChains ℤ φ w) := by
  obtain ⟨ε, z, hz⟩ := h
  refine ⟨ε, formalChains ℤ φ z, ?_⟩
  rw [← map_zsmul, ← map_sub, ← hz]
  exact LinearMap.congr_fun (formalChains_comm φ (isPlanar_diagram Z) (isPlanar_diagram Z')) z

end AgreeUpToSign

/-- Formal maps with one class up to sign carry a cycle alike, up to sign and boundaries. -/
theorem agreeUpToSign_of_toKobUpToSign_map_eq {Z Z' : Canon.DrawnDiagram}
    {φ φ' : drawnBracket Z ⟶ drawnBracket Z'}
    (h : (toKobUpToSign ℤ).map φ = (toKobUpToSign ℤ).map φ') {v : Chains ℤ Z.diagram}
    (hv : khovanovDifferential ℤ Z.diagram v = 0) :
    AgreeUpToSign (formalChains ℤ φ v) (formalChains ℤ φ' v) :=
  let ⟨ε, h⟩ := exists_eqOnHomology_of_toKobUpToSign_map_eq ℤ h
  ⟨ε, h v hv⟩

variable (so : ∀ Z : OrientedTangleDiagram [], LinearOrder (Fin Z.numCrossings → Bool))
  {X X' X'' : DrawnRecord} {r : ℤ}

/-- **A cobordism carries one chain to another**, up to sign and boundaries: one of its formal
values does. -/
def IsValueAt (S : Knot.LinkCobordism X.link X'.link)
    (a : (X.diagram.chainsOver ℤ (so X.diagram)).X r)
    (a' : (X'.diagram.chainsOver ℤ (so X'.diagram)).X r) : Prop :=
  ∃ ψ : drawnBracket X.frame.drawnDiagram ⟶ drawnBracket X'.frame.drawnDiagram,
    S.toSlab.IsFormalValue X.frame.toDrawing X'.frame.toDrawing ((toKobUpToSign ℤ).map ψ) ∧
      AgreeUpToSign (D := X'.frame.drawnDiagram.diagram) (recordChains so X' r a')
        (formalChains ℤ ψ (recordChains so X r a))

variable {so} {S S' : Knot.LinkCobordism X.link X'.link} {T : Knot.LinkCobordism X'.link X''.link}
  {a : (X.diagram.chainsOver ℤ (so X.diagram)).X r}
  {a' b' : (X'.diagram.chainsOver ℤ (so X'.diagram)).X r}
  {a'' : (X''.diagram.chainsOver ℤ (so X''.diagram)).X r}

theorem khovanovDifferential_recordChains_eq_zero
    (ha : (X.diagram.chainsOver ℤ (so X.diagram)).d r (r + 1) a = 0) :
    khovanovDifferential ℤ X.frame.drawnDiagram.diagram (recordChains so X r a) = 0 :=
  (khovanovDifferential_recordChains r a).trans (by rw [ha, map_zero])

/-- All formal values carry a cycle to the same chains. -/
theorem IsValueAt.agreeUpToSign (h : IsValueAt so S a a')
    (ha : (X.diagram.chainsOver ℤ (so X.diagram)).d r (r + 1) a = 0)
    {ψ : drawnBracket X.frame.drawnDiagram ⟶ drawnBracket X'.frame.drawnDiagram}
    (hψ : S.toSlab.IsFormalValue X.frame.toDrawing X'.frame.toDrawing
      ((toKobUpToSign ℤ).map ψ)) :
    AgreeUpToSign (D := X'.frame.drawnDiagram.diagram) (recordChains so X' r a')
      (formalChains ℤ ψ (recordChains so X r a)) := by
  obtain ⟨φ, hφ, h⟩ := h
  exact h.trans (agreeUpToSign_of_toKobUpToSign_map_eq
    (Canon.LinkCobordism.IsFormalValue.eq hφ hψ) (khovanovDifferential_recordChains_eq_zero ha))

/-- The chains to which a cycle is carried agree. -/
theorem IsValueAt.unique (h : IsValueAt so S a a') (h' : IsValueAt so S a b')
    (ha : (X.diagram.chainsOver ℤ (so X.diagram)).d r (r + 1) a = 0) :
    AgreeUpToSign (D := X'.frame.drawnDiagram.diagram) (recordChains so X' r a')
      (recordChains so X' r b') := by
  obtain ⟨ψ, hψ, h'⟩ := h'
  exact (h.agreeUpToSign ha hψ).trans h'.symm

/-- A cycle is carried to a cycle. -/
theorem IsValueAt.d_eq_zero (h : IsValueAt so S a a')
    (ha : (X.diagram.chainsOver ℤ (so X.diagram)).d r (r + 1) a = 0) :
    (X'.diagram.chainsOver ℤ (so X'.diagram)).d r (r + 1) a' = 0 := by
  obtain ⟨ψ, -, ε, w, hw⟩ := h
  have h₁ : khovanovDifferential ℤ X'.frame.drawnDiagram.diagram
      (formalChains ℤ ψ (recordChains so X r a)) = 0 :=
    (LinearMap.congr_fun (formalChains_comm ψ (isPlanar_diagram _) (isPlanar_diagram _)) _).trans
      ((congrArg (formalChains ℤ ψ) (khovanovDifferential_recordChains_eq_zero ha)).trans
        (map_zero _))
  have h₂ := LinearMap.congr_fun (Canon.LinkHomology.bracketDifferential_comp_self (0 : ℤ) 0
    (isPlanar_diagram X'.frame.drawnDiagram)) w
  refine recordChains_injective (so := so) (r + 1) ?_
  rw [map_zero, ← khovanovDifferential_recordChains]
  have e := congrArg (khovanovDifferential ℤ X'.frame.drawnDiagram.diagram) hw
  rw [map_sub, map_zsmul, h₁, smul_zero, sub_zero] at e
  exact e.symm.trans h₂

/-- A chain that agrees with the one to which a chain is carried may replace it. -/
theorem IsValueAt.congr (h : IsValueAt so S a a')
    (hb : AgreeUpToSign (D := X'.frame.drawnDiagram.diagram) (recordChains so X' r b')
      (recordChains so X' r a')) : IsValueAt so S a b' := by
  obtain ⟨ψ, hψ, h⟩ := h
  exact ⟨ψ, hψ, hb.trans h⟩

/-- Multiples are carried to multiples. -/
theorem IsValueAt.zsmul (h : IsValueAt so S a a') (n : ℤ) : IsValueAt so S (n • a) (n • a') := by
  obtain ⟨ψ, hψ, ε, h⟩ := h
  refine ⟨ψ, hψ, ε, ?_⟩
  rw [map_zsmul, map_zsmul, map_zsmul, smul_comm, ← smul_sub]
  exact Submodule.smul_mem _ n h

/-- Multiples of a cycle that is carried to zero can be added. -/
theorem IsValueAt.add_zsmul {b : (X.diagram.chainsOver ℤ (so X.diagram)).X r}
    (h : IsValueAt so S a a') (h' : IsValueAt so S b (0 : (X'.diagram.chainsOver ℤ _).X r))
    (hb : (X.diagram.chainsOver ℤ (so X.diagram)).d r (r + 1) b = 0) (n : ℤ) :
    IsValueAt so S (a + n • b) a' := by
  obtain ⟨ψ, hψ, ε, h⟩ := h
  obtain ⟨ε', h'⟩ := h'.agreeUpToSign hb hψ
  refine ⟨ψ, hψ, ε, ?_⟩
  rw [map_zero, zero_sub, neg_mem_iff] at h'
  convert sub_mem h (Submodule.smul_mem _ ((ε : ℤ) * n * ε') h') using 1
  rw [map_add, map_zsmul, map_add, map_zsmul, smul_add, smul_smul, smul_smul, mul_assoc,
    ← Units.val_mul ε' ε', Int.units_mul_self, Units.val_one, mul_one, sub_sub]

/-- Every chain is carried to some chain, a cycle to a cycle. -/
theorem exists_isValueAt (S : Knot.LinkCobordism X.link X'.link)
    (ha : (X.diagram.chainsOver ℤ (so X.diagram)).d r (r + 1) a = 0) :
    ∃ a', (X'.diagram.chainsOver ℤ (so X'.diagram)).d r (r + 1) a' = 0 ∧ IsValueAt so S a a' := by
  obtain ⟨ψ, hψ⟩ := exists_map_isFormalValue S
  obtain ⟨a', h⟩ := exists_recordChains_eq (so := so) (X := X') (r := r)
    (Canon.LinkHomology.formalChains_mem_heightChains ψ (recordChains_mem r a))
  refine ⟨a', recordChains_injective (r + 1) ?_, ψ, hψ, ?_⟩
  · rw [map_zero, ← khovanovDifferential_recordChains, h]
    refine (LinearMap.congr_fun (formalChains_comm ψ (isPlanar_diagram _) (isPlanar_diagram _))
      (recordChains so X r a)).trans ?_
    exact (congrArg (formalChains ℤ ψ) (khovanovDifferential_recordChains_eq_zero ha)).trans
      (map_zero _)
  · rw [h]
    exact .refl _

/-- A stack carries as its parts do. -/
theorem IsValueAt.stack (h : IsValueAt so S a a') (h' : IsValueAt so T a' a'') :
    IsValueAt so (S.stack T) a a'' := by
  obtain ⟨φ, hφ, h⟩ := h
  obtain ⟨ψ, hψ, h'⟩ := h'
  refine ⟨φ ≫ ψ, isFormalValue_stack_map hφ hψ, h'.trans ?_⟩
  rw [formalChains_comp]
  exact h.map ψ

/-- Isotopic cobordisms carry chains alike. -/
theorem IsValueAt.of_isotopicB (h : IsValueAt so S a a') (hS : S.IsotopicB S') :
    IsValueAt so S' a a' := by
  obtain ⟨φ, hφ, h⟩ := h
  exact ⟨φ, hφ.of_isotopic (Knot.LinkCobordism.isIsotopicRelBoundary_toSlab hS.symm), h⟩

/-- A planar isotopy carries each chain to itself. -/
theorem isValueAt_planar {D : OrientedTangleDiagram []} {F F' : Knot.Frame D.toCode}
    (hF : D.IsPlaneRecord F) (hF' : D.IsPlaneRecord F') {I : Knot.LinkCobordism F.link F'.link}
    (hI : Knot.IsPlanarIsotopy F F' I) (a : (D.chainsOver ℤ (so D)).X r) :
    IsValueAt so (X := ⟨D, F, hF⟩) (X' := ⟨D, F', hF'⟩) I a a := by
  refine ⟨𝟙 (drawnBracket F.drawnDiagram), ?_, ?_⟩
  · rw [CategoryTheory.Functor.map_id]
    exact (Knot.IsPlanarIsotopy.isPlainIsotopy hI).isFormalValue
  · rw [Canon.LinkHomology.formalChains_id]
    exact .refl _

/-- The product carries each chain to itself. -/
theorem isValueAt_cylinder (X : DrawnRecord) (a : (X.diagram.chainsOver ℤ (so X.diagram)).X r) :
    IsValueAt so (Knot.LinkCobordism.cylinder X.link) a a :=
  isValueAt_planar X.shows' X.shows' X.frame.isPlanarIsotopy_cylinder_self a

/-- **A movie carries a cycle** as the cobordism that it presents. -/
theorem isValueAt_movie {m : Movie X.diagram X'.diagram}
    {J : List (Σ Z : Σ P : Diagram.PD, P.Orientation, Knot.Frame Z)}
    (hm : m.toKnot.Represents X.frame J X'.frame S)
    (ha : (X.diagram.chainsOver ℤ (so X.diagram)).d r (r + 1) a = 0) :
    IsValueAt so S a ((OrientedTangleDiagram.mapOver ℤ (so X.diagram) (so X'.diagram)
      (m.map so)).f r a) := by
  obtain ⟨ψ, hψ⟩ := exists_map_isFormalValue S
  obtain ⟨ε, h⟩ := exists_sign_recordChains_map (so := so) hm hψ
  exact ⟨ψ, hψ, ε, h r a ha⟩

/-- A shown step carries a cycle as its map does. -/
theorem isValueAt_step {σ : MovieStep X.diagram X'.diagram} (hσ : σ.toKnot.IsShownBy X.frame
      X'.frame S) (ha : (X.diagram.chainsOver ℤ (so X.diagram)).d r (r + 1) a = 0) :
    IsValueAt so S a ((OrientedTangleDiagram.mapOver ℤ (so X.diagram) (so X'.diagram)
      (σ.map (so X.diagram) (so X'.diagram))).f r a) := by
  have h := isValueAt_movie (so := so) (m := (Movie.nil X.diagram).snoc σ)
    ((Knot.Movie.represents_single σ.toKnot X.frame [] X'.frame S).2 ⟨rfl, hσ⟩) ha
  rwa [show Movie.map so ((Movie.nil _).snoc σ) = σ.map (so _) (so _) from Category.id_comp _] at h

/-- **A track reversed** carries a cycle back. -/
theorem IsValueAt.reverse (h : IsValueAt so S a a') (hS : S.IsTrack)
    (ha : (X.diagram.chainsOver ℤ (so X.diagram)).d r (r + 1) a = 0) :
    IsValueAt so S.reverse a' a := by
  obtain ⟨b, -, hb⟩ := exists_isValueAt (so := so) S.reverse (h.d_eq_zero ha)
  exact hb.congr (((h.stack hb).of_isotopicB hS.isotopicB_stack_reverse.symm).unique
    (isValueAt_cylinder X a) ha).symm

end FurtherProofs.ExoticSurfaces

end
