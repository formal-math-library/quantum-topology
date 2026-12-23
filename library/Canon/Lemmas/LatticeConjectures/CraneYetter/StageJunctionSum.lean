/-
A sum over junctions at one vertex as the sum of the local models of its stage.
-/
import Canon.Lemmas.LatticeConjectures.CraneYetter.JunctionTransport
import Canon.Lemmas.LatticeConjectures.CraneYetter.SideFaces
import Canon.Lemmas.LatticeConjectures.CraneYetter.StageFaces
import Canon.Lemmas.LatticeConjectures.CraneYetter.StageNets
import Canon.Lemmas.LatticeConjectures.CraneYetter.TheorySymbol

/-!
# The junctions at one vertex

A junction over a triangle at a vertex is read by the tetrahedron into which the triangle goes
through its inclusion and by the one out of which it goes through its projection. So when the
factors of the tetrahedra at a vertex are the local models at the images of the junctions under
unitary isomorphisms of the bundles, the sum over the junctions does not depend on the
isomorphisms: it is the sum over the junctions of the stage of the products of the models.

## Main definitions

* `LatticeConjectures.DualCellulation.sideFace`: the three triangles at a vertex of a tetrahedron
  there, by the place of the vertex.
* `LatticeConjectures.DualCellulation.sideModel`: the local models on pairs of an inclusion and
  a projection at the triangles.

## Main results

* `LatticeConjectures.DualCellulation.sum_junctions_eq_finsum_stageModels`.
-/

open CategoryTheory MonoidalCategory PreAbstractSimplicialComplex TriangulationB CraneYetter

namespace LatticeConjectures.DualCellulation

open FusionTheory LatticeConjectures.Modular LocalModel Skein.Splittings

noncomputable section

attribute [local instance] labelPairing labelPairingReverse

universe u w'

variable {Y : Type w'} [TopologicalSpace Y] {τ : TriangulationB Y} (v : Fin τ.numVertices)

variable {v}

/-- The three sides of a tetrahedron at the vertex, with the numbers of their faces. -/
def sideFace : StarTetrahedron v → Fin 3 → Fin 4 × UprightTriangle v
  | .inl σ => ![(3, .inl ⟨σ.1.face3, σ.2⟩), (1, .inl ⟨σ.1.face1, σ.2⟩),
      (2, .inl ⟨σ.1.face2, σ.2⟩)]
  | .inr (.inl σ) => ![(3, .inr (.inl ⟨σ.1.face3, σ.2⟩)), (2, .inr (.inl ⟨σ.1.face2, σ.2⟩)),
      (0, .inl ⟨σ.1.face0, σ.2⟩)]
  | .inr (.inr (.inl σ)) => ![(3, .inr (.inr ⟨σ.1.face3, σ.2⟩)),
      (1, .inr (.inl ⟨σ.1.face1, σ.2⟩)), (0, .inr (.inl ⟨σ.1.face0, σ.2⟩))]
  | .inr (.inr (.inr σ)) => ![(1, .inr (.inr ⟨σ.1.face1, σ.2⟩)),
      (2, .inr (.inr ⟨σ.1.face2, σ.2⟩)), (0, .inr (.inr ⟨σ.1.face0, σ.2⟩))]

/-- A side of a tetrahedron is its face with that number. -/
theorem triangle_sideFace (a : StarTetrahedron v) (s : Fin 3) :
    UprightTriangle.triangle (sideFace a s).2 =
      ![a.tetrahedron.face0, a.tetrahedron.face1, a.tetrahedron.face2, a.tetrahedron.face3]
        (sideFace a s).1 := by
  rcases a with σ | σ | σ | σ <;> fin_cases s <;> rfl

/-- The three sides of a tetrahedron are different triangles. -/
theorem sideFace_injective (a : StarTetrahedron v) :
    Function.Injective fun s => (sideFace a s).2 := by
  intro s s' h
  have h₁ := a.tetrahedron.2.1
  have h₂ := a.tetrahedron.2.2.1
  have h₃ := a.tetrahedron.2.2.2.1
  have e := congrArg (fun q => q.triangle.1) h
  rcases a with σ | σ | σ | σ <;> fin_cases s <;> fin_cases s' <;>
    first
    | rfl
    | (exfalso
       simp [sideFace, UprightTriangle.triangle, StarTetrahedron.tetrahedron, OrdTetrahedron.face0,
         OrdTetrahedron.face1,
         OrdTetrahedron.face2, OrdTetrahedron.face3, Prod.ext_iff] at e h₁ h₂ h₃
       all_goals omega)

section Gluing

variable (G : Gluing (ULift.{u} τ.complex.toPreAbstractSimplicialComplex.OrdTetrahedron)
    τ.complex.toPreAbstractSimplicialComplex.OrdTriangle
    τ.complex.toPreAbstractSimplicialComplex.OrdEdge)
  (hG : ∀ σ, G.face σ = ![σ.down.face0, σ.down.face1, σ.down.face2, σ.down.face3])

include hG in
/-- Every side goes out of one tetrahedron at the vertex and into one. -/
theorem sideFace_bijective :
    Function.Bijective fun p : StarTetrahedron v × Fin 3 =>
      ((sideFace p.1 p.2).2,
        isOut (G.pos ⟨StarTetrahedron.tetrahedron p.1⟩) (sideFace p.1 p.2).1) := by
  constructor
  · rintro ⟨a, s⟩ ⟨a', s'⟩ h
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
    have hf : G.face ⟨a.tetrahedron⟩ (sideFace a s).1 =
        G.face ⟨a'.tetrahedron⟩ (sideFace a' s').1 := by
      rw [hG, hG]
      exact (triangle_sideFace a s).symm.trans
        ((congrArg UprightTriangle.triangle h₁).trans (triangle_sideFace a' s'))
    have := G.bijective_face.1 (a₁ := (⟨a.tetrahedron⟩, _)) (a₂ := (⟨a'.tetrahedron⟩, _))
      (Prod.ext hf h₂)
    obtain rfl := StarTetrahedron.tetrahedron_injective (congrArg (fun p => p.1.down) this)
    exact Prod.ext rfl (sideFace_injective a h₁)
  · rintro ⟨q, b⟩
    obtain ⟨⟨⟨σ⟩, i⟩, hi⟩ := G.bijective_face.2 (q.triangle, b)
    obtain ⟨hq, hb⟩ := Prod.mk.inj hi
    rw [hG] at hq
    suffices h : ∃ (a : StarTetrahedron v) (s : Fin 3), a.tetrahedron = σ ∧ (sideFace a s).1 = i by
      obtain ⟨a, s, rfl, rfl⟩ := h
      exact ⟨(a, s),
        Prod.ext (UprightTriangle.triangle_injective ((triangle_sideFace a s).trans hq)) hb⟩
    have hv : q.triangle.1.1 = v ∨ q.triangle.1.2.1 = v ∨ q.triangle.1.2.2 = v := by
      rcases q with ⟨t, h⟩ | ⟨t, h⟩ | ⟨t, h⟩ <;> simp [UprightTriangle.triangle, h]
    rw [← hq] at hv
    have h₁ := σ.2.1
    have h₂ := σ.2.2.1
    have h₃ := σ.2.2.2.1
    fin_cases i <;>
      simp only [OrdTetrahedron.face0, OrdTetrahedron.face1, OrdTetrahedron.face2,
        OrdTetrahedron.face3] at hv <;>
      rcases hv with h | h | h
    exacts [⟨.inr (.inl ⟨σ, h⟩), 2, rfl, rfl⟩, ⟨.inr (.inr (.inl ⟨σ, h⟩)), 2, rfl, rfl⟩,
      ⟨.inr (.inr (.inr ⟨σ, h⟩)), 2, rfl, rfl⟩, ⟨.inl ⟨σ, h⟩, 1, rfl, rfl⟩,
      ⟨.inr (.inr (.inl ⟨σ, h⟩)), 1, rfl, rfl⟩, ⟨.inr (.inr (.inr ⟨σ, h⟩)), 0, rfl, rfl⟩,
      ⟨.inl ⟨σ, h⟩, 2, rfl, rfl⟩, ⟨.inr (.inl ⟨σ, h⟩), 1, rfl, rfl⟩,
      ⟨.inr (.inr (.inr ⟨σ, h⟩)), 1, rfl, rfl⟩, ⟨.inl ⟨σ, h⟩, 0, rfl, rfl⟩,
      ⟨.inr (.inl ⟨σ, h⟩), 0, rfl, rfl⟩, ⟨.inr (.inr (.inl ⟨σ, h⟩)), 0, rfl, rfl⟩]

end Gluing

section Pairs

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M}

open Classical in
/-- The morphism read on a side going in: the first of a pair, or the adjoint of the second. -/
def readIn (P : Prop) {A A' : T.Obj} (p : (A ⟶ A') × (A' ⟶ A)) : A ⟶ A' :=
  if P then p.1 else adjointHom p.2

/-- The reading of a pair of adjoints. -/
theorem readIn_of_adjoint (P : Prop) {A A' : T.Obj} {f : A ⟶ A'} {g : A' ⟶ A}
    (h : adjointHom g = f) : readIn P (f, g) = f := by
  rw [readIn]
  split_ifs
  · rfl
  · exact h

/-- The readings of a summand transported along a unitary isomorphism. -/
theorem readIn_transport (P : Prop) {a : M} {Z W : T.Obj} (x : Z.carrier a) (e : Z ≅ W)
    (he : IsUnitaryIso e) :
    readIn P (component x ≫ e.hom, e.inv ≫ coordinate x) = component x ≫ e.hom ∧
      readIn P (component x ≫ e.hom, e.inv ≫ coordinate x).swap = e.inv ≫ coordinate x := by
  have hh : adjointHom e.inv = e.hom := by
    rw [← (show adjointHom e.hom = e.inv from he), adjointHom_adjointHom]
  exact ⟨readIn_of_adjoint P (by rw [adjointHom_comp, adjointHom_coordinate, hh]),
    readIn_of_adjoint P (by
      rw [adjointHom_comp, adjointHom_component, (show adjointHom e.hom = e.inv from he)])⟩

open Classical in
/-- A number linear in the morphism read, taken as it is or conjugated, is linear in the first of
the pair or in the second. -/
theorem exists_linearMap_readIn (P : Prop) (c : ℂ) {A A' : T.Obj} (L : (A ⟶ A') → ℂ)
    (hL : IsLinearMap ℂ L) :
    (P → ∃ f : (A ⟶ A') →ₗ[ℂ] ℂ, ∀ p : (A ⟶ A') × (A' ⟶ A),
      c * (if P then L (readIn P p) else star (L (readIn P p))) = f p.1) ∧
    (¬P → ∃ g : (A' ⟶ A) →ₗ[ℂ] ℂ, ∀ p : (A ⟶ A') × (A' ⟶ A),
      c * (if P then L (readIn P p) else star (L (readIn P p))) = g p.2) := by
  refine ⟨fun h => ⟨c • hL.mk' L, fun p => by simp [readIn, h]⟩, fun h => ?_⟩
  refine ⟨IsLinearMap.mk' (fun y => c * star (L (adjointHom y)))
    ⟨fun x y => by simp [adjointHom_add, hL.map_add, mul_add],
      fun r x => by simp [adjointHom_smul, hL.map_smul, mul_left_comm]⟩,
    fun p => by simp [readIn, h]⟩

open Classical in
/-- A side read in: linear in the first of its pair where the tetrahedron is positive. -/
theorem exists_linearMap_slot_in {P : Prop} {c : ℂ} {A A' : T.Obj} {L : (A ⟶ A') → ℂ}
    (hL : IsLinearMap ℂ L) {Φ : (A ⟶ A') × (A' ⟶ A) → ℂ} (bit : Bool) (hbit : bit = !decide P)
    (hΦ : ∀ x, Φ x = c * if P then L (readIn P x) else star (L (readIn P x))) :
    (bit = false → ∃ f : (A ⟶ A') →ₗ[ℂ] ℂ, ∀ x, Φ x = f x.1) ∧
      (bit = true → ∃ g : (A' ⟶ A) →ₗ[ℂ] ℂ, ∀ x, Φ x = g x.2) := by
  obtain ⟨h₁, h₂⟩ := exists_linearMap_readIn P c L hL
  simp only [hΦ]
  exact ⟨fun h => h₁ (by simpa [hbit] using h), fun h => h₂ (by simpa [hbit] using h)⟩

open Classical in
/-- A side read out: linear in the second of its pair where the tetrahedron is positive. -/
theorem exists_linearMap_slot_out {P : Prop} {c : ℂ} {A A' : T.Obj} {L : (A' ⟶ A) → ℂ}
    (hL : IsLinearMap ℂ L) {Φ : (A ⟶ A') × (A' ⟶ A) → ℂ} (bit : Bool) (hbit : bit = decide P)
    (hΦ : ∀ x, Φ x = c * if P then L (readIn P x.swap) else star (L (readIn P x.swap))) :
    (bit = false → ∃ f : (A ⟶ A') →ₗ[ℂ] ℂ, ∀ x, Φ x = f x.1) ∧
      (bit = true → ∃ g : (A' ⟶ A) →ₗ[ℂ] ℂ, ∀ x, Φ x = g x.2) := by
  obtain ⟨h₁, h₂⟩ := exists_linearMap_readIn P c L hL
  simp only [hΦ]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨g, hg⟩ := h₂ (by simpa [hbit] using h)
    exact ⟨g, fun x => hg x.swap⟩
  · obtain ⟨f, hf⟩ := h₁ (by simpa [hbit] using h)
    exact ⟨f, fun x => hf x.swap⟩

end Pairs

section Models

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M} (B : T.Braiding)
  (o : τ.Orientation 3) {γ β : CraneYetter.State τ (splitIndex T)} {j : EdgeAt v → M}

variable (γ β j) in
/-- Inclusions and projections at the sides. -/
abbrev SidePairs : Type _ :=
  ∀ q : UprightTriangle v,
    (simpleObj T (β.1 q.triangle) ⟶ sideBundle j q ⊗ simpleObj T (γ.1 q.triangle)) ×
      (sideBundle j q ⊗ simpleObj T (γ.1 q.triangle) ⟶ simpleObj T (β.1 q.triangle))

/-- The model over a tetrahedron with lowest vertex `v`, on pairs. -/
def sideModel₀ (h : AgreeOff v γ β) (p : SidePairs γ β j)
    (σ : {σ : τ.complex.toPreAbstractSimplicialComplex.OrdTetrahedron // σ.1.1 = v}) : ℂ :=
  orientedValue o β σ.1 <| modelTrace₀ B (j ⟨σ.1.face3.edge2, Or.inl σ.2⟩)
    (j ⟨σ.1.face3.edge1, Or.inl σ.2⟩) (j ⟨σ.1.face1.edge1, Or.inl σ.2⟩) (theoryCoupon (γ.2 σ.1))
    (readIn (o.sign (τ.ordTetrahedronEquiv σ.1) = 1) (p (.inl ⟨σ.1.face3, σ.2⟩)))
    (readIn (o.sign (τ.ordTetrahedronEquiv σ.1) = 1) (p (.inl ⟨σ.1.face1, σ.2⟩)))
    (readIn (o.sign (τ.ordTetrahedronEquiv σ.1) = 1) (p (.inl ⟨σ.1.face2, σ.2⟩)).swap)
    (theoryCouponDual (castIndex (ι := splitIndex T) rfl rfl rfl
      (h.label σ.1.face0 (σ.2.symm.trans_lt σ.1.2.1).ne'
        (σ.2.symm.trans_lt (σ.1.2.1.trans σ.1.2.2.1)).ne'
        (σ.2.symm.trans_lt (σ.1.2.1.trans (σ.1.2.2.1.trans σ.1.2.2.2.1))).ne').symm (β.2 σ.1)))

/-- The model over a tetrahedron with second vertex `v`, on pairs. -/
def sideModel₁ (h : AgreeOff v γ β) (p : SidePairs γ β j)
    (σ : {σ : τ.complex.toPreAbstractSimplicialComplex.OrdTetrahedron // σ.1.2.1 = v}) : ℂ :=
  orientedValue o β σ.1 <| modelTrace₁ B (j ⟨σ.1.face3.edge2, Or.inr σ.2⟩)
    (j ⟨σ.1.face3.edge0, Or.inl σ.2⟩) (j ⟨σ.1.face2.edge0, Or.inl σ.2⟩) (theoryCoupon (γ.2 σ.1))
    (readIn (o.sign (τ.ordTetrahedronEquiv σ.1) = 1) (p (.inr (.inl ⟨σ.1.face3, σ.2⟩))))
    (readIn (o.sign (τ.ordTetrahedronEquiv σ.1) = 1) (p (.inr (.inl ⟨σ.1.face2, σ.2⟩))).swap)
    (readIn (o.sign (τ.ordTetrahedronEquiv σ.1) = 1) (p (.inl ⟨σ.1.face0, σ.2⟩)).swap)
    (theoryCouponDual (castIndex (ι := splitIndex T) rfl
      (h.label σ.1.face1 (σ.1.2.1.trans_eq σ.2).ne (σ.2.symm.trans_lt σ.1.2.2.1).ne'
        (σ.2.symm.trans_lt (σ.1.2.2.1.trans σ.1.2.2.2.1)).ne').symm rfl rfl (β.2 σ.1)))

/-- The model over a tetrahedron with third vertex `v`, on pairs. -/
def sideModel₂ (h : AgreeOff v γ β) (p : SidePairs γ β j)
    (σ : {σ : τ.complex.toPreAbstractSimplicialComplex.OrdTetrahedron // σ.1.2.2.1 = v}) : ℂ :=
  orientedValue o β σ.1 <| modelTrace₂ B (j ⟨σ.1.face3.edge1, Or.inr σ.2⟩)
    (j ⟨σ.1.face3.edge0, Or.inr σ.2⟩) (j ⟨σ.1.face0.edge0, Or.inl σ.2⟩) (theoryCoupon (γ.2 σ.1))
    (readIn (o.sign (τ.ordTetrahedronEquiv σ.1) = 1) (p (.inr (.inr ⟨σ.1.face3, σ.2⟩))))
    (readIn (o.sign (τ.ordTetrahedronEquiv σ.1) = 1) (p (.inr (.inl ⟨σ.1.face1, σ.2⟩))))
    (readIn (o.sign (τ.ordTetrahedronEquiv σ.1) = 1) (p (.inr (.inl ⟨σ.1.face0, σ.2⟩))).swap)
    (theoryCouponDual (castIndex (ι := splitIndex T) rfl rfl
      (h.label σ.1.face2 ((σ.1.2.1.trans σ.1.2.2.1).trans_eq σ.2).ne
        (σ.1.2.2.1.trans_eq σ.2).ne (σ.2.symm.trans_lt σ.1.2.2.2.1).ne').symm rfl (β.2 σ.1)))

/-- The model over a tetrahedron with highest vertex `v`, on pairs. -/
def sideModel₃ (h : AgreeOff v γ β) (p : SidePairs γ β j)
    (σ : {σ : τ.complex.toPreAbstractSimplicialComplex.OrdTetrahedron // σ.1.2.2.2 = v}) : ℂ :=
  orientedValue o β σ.1 <| modelTrace₃ B (j ⟨σ.1.face2.edge1, Or.inr σ.2⟩)
    (j ⟨σ.1.face2.edge0, Or.inr σ.2⟩) (j ⟨σ.1.face0.edge0, Or.inr σ.2⟩) (theoryCoupon (γ.2 σ.1))
    (readIn (o.sign (τ.ordTetrahedronEquiv σ.1) = 1) (p (.inr (.inr ⟨σ.1.face1, σ.2⟩))))
    (readIn (o.sign (τ.ordTetrahedronEquiv σ.1) = 1) (p (.inr (.inr ⟨σ.1.face2, σ.2⟩))).swap)
    (readIn (o.sign (τ.ordTetrahedronEquiv σ.1) = 1) (p (.inr (.inr ⟨σ.1.face0, σ.2⟩))).swap)
    (theoryCouponDual (castIndex (ι := splitIndex T)
      (h.label σ.1.face3 ((σ.1.2.1.trans (σ.1.2.2.1.trans σ.1.2.2.2.1)).trans_eq σ.2).ne
        ((σ.1.2.2.1.trans σ.1.2.2.2.1).trans_eq σ.2).ne
        (σ.1.2.2.2.1.trans_eq σ.2).ne).symm rfl rfl rfl (β.2 σ.1)))

/-- The local model over a tetrahedron at the vertex, on pairs at its three sides. -/
def sideModel (h : AgreeOff v γ β) (a : StarTetrahedron v) (p : SidePairs γ β j) : ℂ :=
  Sum.elim (sideModel₀ B o h p) (Sum.elim (sideModel₁ B o h p)
    (Sum.elim (sideModel₂ B o h p) (sideModel₃ B o h p))) a

/-- The models are linear in each of their three sides. -/
theorem isLinearMap_modelTrace₀ (x y z : M) {a₃ a₁ a₂ a₀ c₃ c₁ c₂ : M}
    (u : simpleObj T a₃ ⊗ simpleObj T a₁ ⟶ simpleObj T a₂ ⊗ simpleObj T a₀)
    (f₃ : simpleObj T c₃ ⟶ (simpleObj T (T.dual x) ⊗ simpleObj T y) ⊗ simpleObj T a₃)
    (f₁ : simpleObj T c₁ ⟶ (simpleObj T (T.dual y) ⊗ simpleObj T z) ⊗ simpleObj T a₁)
    (g₂ : (simpleObj T (T.dual x) ⊗ simpleObj T z) ⊗ simpleObj T a₂ ⟶ simpleObj T c₂)
    (h : simpleObj T c₂ ⊗ simpleObj T a₀ ⟶ simpleObj T c₃ ⊗ simpleObj T c₁) :
    IsLinearMap ℂ (fun f => modelTrace₀ B x y z u f f₁ g₂ h) ∧
      IsLinearMap ℂ (fun f => modelTrace₀ B x y z u f₃ f g₂ h) ∧
      IsLinearMap ℂ (fun g => modelTrace₀ B x y z u f₃ f₁ g h) := by
  refine ⟨?_, ?_, ?_⟩ <;> constructor <;> intros <;>
    simp [modelTrace₀, MonoidalCategory.tensorHom_def, MonoidalPreadditive.add_whiskerRight,
      MonoidalPreadditive.whiskerLeft_add, MonoidalLinear.smul_whiskerRight,
      MonoidalLinear.whiskerLeft_smul, Preadditive.add_comp, Preadditive.comp_add,
      Linear.smul_comp, Linear.comp_smul, qtrace_add, Modular.qtrace_smul]

/-- The models of the second place are linear in each side. -/
theorem isLinearMap_modelTrace₁ (x y z : M) {a₃ a₁ a₂ a₀ c₃ c₂ c₀ : M}
    (u : simpleObj T a₃ ⊗ simpleObj T a₁ ⟶ simpleObj T a₂ ⊗ simpleObj T a₀)
    (f₃ : simpleObj T c₃ ⟶ (simpleObj T x ⊗ simpleObj T (T.dual y)) ⊗ simpleObj T a₃)
    (g₂ : (simpleObj T x ⊗ simpleObj T (T.dual z)) ⊗ simpleObj T a₂ ⟶ simpleObj T c₂)
    (g₀ : (simpleObj T (T.dual y) ⊗ simpleObj T z) ⊗ simpleObj T a₀ ⟶ simpleObj T c₀)
    (h : simpleObj T c₂ ⊗ simpleObj T c₀ ⟶ simpleObj T c₃ ⊗ simpleObj T a₁) :
    IsLinearMap ℂ (fun f => modelTrace₁ B x y z u f g₂ g₀ h) ∧
      IsLinearMap ℂ (fun g => modelTrace₁ B x y z u f₃ g g₀ h) ∧
      IsLinearMap ℂ (fun g => modelTrace₁ B x y z u f₃ g₂ g h) := by
  refine ⟨?_, ?_, ?_⟩ <;> constructor <;> intros <;>
    simp [modelTrace₁, MonoidalCategory.tensorHom_def, MonoidalPreadditive.add_whiskerRight,
      MonoidalPreadditive.whiskerLeft_add, MonoidalLinear.smul_whiskerRight,
      MonoidalLinear.whiskerLeft_smul, Preadditive.add_comp, Preadditive.comp_add,
      Linear.smul_comp, Linear.comp_smul, qtrace_add, Modular.qtrace_smul, mul_add,
      mul_left_comm]

/-- The models of the third place are linear in each side. -/
theorem isLinearMap_modelTrace₂ (x y z : M) {a₃ a₁ a₂ a₀ c₃ c₁ c₀ : M}
    (u : simpleObj T a₃ ⊗ simpleObj T a₁ ⟶ simpleObj T a₂ ⊗ simpleObj T a₀)
    (f₃ : simpleObj T c₃ ⟶ (simpleObj T (T.dual x) ⊗ simpleObj T y) ⊗ simpleObj T a₃)
    (f₁ : simpleObj T c₁ ⟶ (simpleObj T x ⊗ simpleObj T (T.dual z)) ⊗ simpleObj T a₁)
    (g₀ : (simpleObj T y ⊗ simpleObj T (T.dual z)) ⊗ simpleObj T a₀ ⟶ simpleObj T c₀)
    (h : simpleObj T a₂ ⊗ simpleObj T c₀ ⟶ simpleObj T c₃ ⊗ simpleObj T c₁) :
    IsLinearMap ℂ (fun f => modelTrace₂ B x y z u f f₁ g₀ h) ∧
      IsLinearMap ℂ (fun f => modelTrace₂ B x y z u f₃ f g₀ h) ∧
      IsLinearMap ℂ (fun g => modelTrace₂ B x y z u f₃ f₁ g h) := by
  refine ⟨?_, ?_, ?_⟩ <;> constructor <;> intros <;>
    simp [modelTrace₂, MonoidalCategory.tensorHom_def, MonoidalPreadditive.add_whiskerRight,
      MonoidalPreadditive.whiskerLeft_add, MonoidalLinear.smul_whiskerRight,
      MonoidalLinear.whiskerLeft_smul, Preadditive.add_comp, Preadditive.comp_add,
      Linear.smul_comp, Linear.comp_smul, qtrace_add, Modular.qtrace_smul, mul_add,
      mul_left_comm]

/-- The models of the last place are linear in each side. -/
theorem isLinearMap_modelTrace₃ (x y z : M) {a₃ a₁ a₂ a₀ c₁ c₂ c₀ : M}
    (u : simpleObj T a₃ ⊗ simpleObj T a₁ ⟶ simpleObj T a₂ ⊗ simpleObj T a₀)
    (f₁ : simpleObj T c₁ ⟶ (simpleObj T (T.dual x) ⊗ simpleObj T z) ⊗ simpleObj T a₁)
    (g₂ : (simpleObj T (T.dual x) ⊗ simpleObj T y) ⊗ simpleObj T a₂ ⟶ simpleObj T c₂)
    (g₀ : (simpleObj T (T.dual y) ⊗ simpleObj T z) ⊗ simpleObj T a₀ ⟶ simpleObj T c₀)
    (h : simpleObj T c₂ ⊗ simpleObj T c₀ ⟶ simpleObj T a₃ ⊗ simpleObj T c₁) :
    IsLinearMap ℂ (fun f => modelTrace₃ B x y z u f g₂ g₀ h) ∧
      IsLinearMap ℂ (fun g => modelTrace₃ B x y z u f₁ g g₀ h) ∧
      IsLinearMap ℂ (fun g => modelTrace₃ B x y z u f₁ g₂ g h) := by
  refine ⟨?_, ?_, ?_⟩ <;> constructor <;> intros <;>
    simp [modelTrace₃, MonoidalCategory.tensorHom_def, MonoidalPreadditive.add_whiskerRight,
      MonoidalPreadditive.whiskerLeft_add, MonoidalLinear.smul_whiskerRight,
      MonoidalLinear.whiskerLeft_smul, Preadditive.add_comp, Preadditive.comp_add,
      Linear.smul_comp, Linear.comp_smul, qtrace_add, Modular.qtrace_smul]

variable [DecidableEq (UprightTriangle v)]

/-- A side that a tetrahedron does not see leaves its model alone. -/
theorem sideModel_update_of_ne (h : AgreeOff v γ β) (a : StarTetrahedron v)
    (p : SidePairs γ β j) {q : UprightTriangle v} (hq : ∀ s, (sideFace a s).2 ≠ q) (x) :
    sideModel B o h a (Function.update p q x) = sideModel B o h a p := by
  have e := fun s => Function.update_of_ne (hq s) x p
  rcases a with σ | σ | σ | σ <;>
    simp only [sideModel, sideModel₀, sideModel₁, sideModel₂, sideModel₃, Sum.elim_inl,
      Sum.elim_inr] <;>
    · have e₀ := e 0
      have e₁ := e 1
      have e₂ := e 2
      simp only [sideFace, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at e₀ e₁ e₂
      rw [e₀, e₁, e₂]

open Classical in
/-- The linearity at a tetrahedron with lowest vertex `v`. -/
private theorem exists_linearMap_sideModel₀ (h : AgreeOff v γ β)
    (σ : {σ : τ.complex.toPreAbstractSimplicialComplex.OrdTetrahedron // σ.1.1 = v})
    (s : Fin 3) (p : SidePairs γ β j) :
    (isOut (decide (o.sign (τ.ordTetrahedronEquiv σ.1) = 1))
        (sideFace (v := v) (.inl σ) s).1 = false →
      ∃ f : _ →ₗ[ℂ] ℂ, ∀ x,
        sideModel B o h (.inl σ) (Function.update p (sideFace (.inl σ) s).2 x) = f x.1) ∧
    (isOut (decide (o.sign (τ.ordTetrahedronEquiv σ.1) = 1))
        (sideFace (v := v) (.inl σ) s).1 = true →
      ∃ g : _ →ₗ[ℂ] ℂ, ∀ x,
        sideModel B o h (.inl σ) (Function.update p (sideFace (.inl σ) s).2 x) = g x.2) := by
  have hu : ∀ s', s' ≠ s → ∀ x, Function.update p (sideFace (.inl σ) s).2 x
      (sideFace (.inl σ) s').2 = p (sideFace (.inl σ) s').2 := fun s' hs x =>
    Function.update_of_ne (fun e => hs (sideFace_injective _ e)) x p
  fin_cases s
  · exact exists_linearMap_slot_in (P := o.sign (τ.ordTetrahedronEquiv σ.1) = 1)
      (isLinearMap_modelTrace₀ B _ _ _ _ 0 _ _ _).1 _
      (by simp [sideFace, isOut]) fun x => by
      have e₁ := hu 1 (by decide) x
      have e₂ := hu 2 (by decide) x
      simp only [sideModel, sideModel₀, Sum.elim_inl, orientedValue]
      erw [Function.update_self, e₁, e₂]
      exact rfl
  · exact exists_linearMap_slot_in (P := o.sign (τ.ordTetrahedronEquiv σ.1) = 1)
      (isLinearMap_modelTrace₀ B _ _ _ _ _ 0 _ _).2.1 _
      (by simp [sideFace, isOut]) fun x => by
      have e₁ := hu 0 (by decide) x
      have e₂ := hu 2 (by decide) x
      simp only [sideModel, sideModel₀, Sum.elim_inl, orientedValue]
      erw [Function.update_self, e₁, e₂]
      exact rfl
  · exact exists_linearMap_slot_out (P := o.sign (τ.ordTetrahedronEquiv σ.1) = 1)
      (isLinearMap_modelTrace₀ B _ _ _ _ _ _ 0 _).2.2 _
      (by simp [sideFace, isOut]) fun x => by
      have e₁ := hu 0 (by decide) x
      have e₂ := hu 1 (by decide) x
      simp only [sideModel, sideModel₀, Sum.elim_inl, orientedValue]
      erw [Function.update_self, e₁, e₂]
      exact rfl

open Classical in
/-- The linearity at a tetrahedron with second vertex `v`. -/
private theorem exists_linearMap_sideModel₁ (h : AgreeOff v γ β)
    (σ : {σ : τ.complex.toPreAbstractSimplicialComplex.OrdTetrahedron // σ.1.2.1 = v})
    (s : Fin 3) (p : SidePairs γ β j) :
    (isOut (decide (o.sign (τ.ordTetrahedronEquiv σ.1) = 1))
        (sideFace (v := v) (.inr (.inl σ)) s).1 = false →
      ∃ f : _ →ₗ[ℂ] ℂ, ∀ x,
        sideModel B o h (.inr (.inl σ))
          (Function.update p (sideFace (.inr (.inl σ)) s).2 x) = f x.1) ∧
    (isOut (decide (o.sign (τ.ordTetrahedronEquiv σ.1) = 1))
        (sideFace (v := v) (.inr (.inl σ)) s).1 = true →
      ∃ g : _ →ₗ[ℂ] ℂ, ∀ x,
        sideModel B o h (.inr (.inl σ))
          (Function.update p (sideFace (.inr (.inl σ)) s).2 x) = g x.2) := by
  have hu : ∀ s', s' ≠ s → ∀ x, Function.update p (sideFace (.inr (.inl σ)) s).2 x
      (sideFace (.inr (.inl σ)) s').2 = p (sideFace (.inr (.inl σ)) s').2 := fun s' hs x =>
    Function.update_of_ne (fun e => hs (sideFace_injective _ e)) x p
  fin_cases s
  · exact exists_linearMap_slot_in (P := o.sign (τ.ordTetrahedronEquiv σ.1) = 1)
      (isLinearMap_modelTrace₁ B _ _ _ _ 0 _ _ _).1 _
      (by simp [sideFace, isOut]) fun x => by
      have e₁ := hu 1 (by decide) x
      have e₂ := hu 2 (by decide) x
      simp only [sideModel, sideModel₁, Sum.elim_inl, Sum.elim_inr, orientedValue]
      erw [Function.update_self, e₁, e₂]
      exact rfl
  · exact exists_linearMap_slot_out (P := o.sign (τ.ordTetrahedronEquiv σ.1) = 1)
      (isLinearMap_modelTrace₁ B _ _ _ _ _ 0 _ _).2.1 _
      (by simp [sideFace, isOut]) fun x => by
      have e₁ := hu 0 (by decide) x
      have e₂ := hu 2 (by decide) x
      simp only [sideModel, sideModel₁, Sum.elim_inl, Sum.elim_inr, orientedValue]
      erw [Function.update_self, e₁, e₂]
      exact rfl
  · exact exists_linearMap_slot_out (P := o.sign (τ.ordTetrahedronEquiv σ.1) = 1)
      (isLinearMap_modelTrace₁ B _ _ _ _ _ _ 0 _).2.2 _
      (by simp [sideFace, isOut]) fun x => by
      have e₁ := hu 0 (by decide) x
      have e₂ := hu 1 (by decide) x
      simp only [sideModel, sideModel₁, Sum.elim_inl, Sum.elim_inr, orientedValue]
      erw [Function.update_self, e₁, e₂]
      exact rfl

open Classical in
/-- The linearity at a tetrahedron with third vertex `v`. -/
private theorem exists_linearMap_sideModel₂ (h : AgreeOff v γ β)
    (σ : {σ : τ.complex.toPreAbstractSimplicialComplex.OrdTetrahedron // σ.1.2.2.1 = v})
    (s : Fin 3) (p : SidePairs γ β j) :
    (isOut (decide (o.sign (τ.ordTetrahedronEquiv σ.1) = 1))
        (sideFace (v := v) (.inr (.inr (.inl σ))) s).1 = false →
      ∃ f : _ →ₗ[ℂ] ℂ, ∀ x,
        sideModel B o h (.inr (.inr (.inl σ)))
          (Function.update p (sideFace (.inr (.inr (.inl σ))) s).2 x) = f x.1) ∧
    (isOut (decide (o.sign (τ.ordTetrahedronEquiv σ.1) = 1))
        (sideFace (v := v) (.inr (.inr (.inl σ))) s).1 = true →
      ∃ g : _ →ₗ[ℂ] ℂ, ∀ x,
        sideModel B o h (.inr (.inr (.inl σ)))
          (Function.update p (sideFace (.inr (.inr (.inl σ))) s).2 x) = g x.2) := by
  have hu : ∀ s', s' ≠ s → ∀ x, Function.update p (sideFace (.inr (.inr (.inl σ))) s).2 x
      (sideFace (.inr (.inr (.inl σ))) s').2 = p (sideFace (.inr (.inr (.inl σ))) s').2 :=
      fun s' hs x =>
    Function.update_of_ne (fun e => hs (sideFace_injective _ e)) x p
  fin_cases s
  · exact exists_linearMap_slot_in (P := o.sign (τ.ordTetrahedronEquiv σ.1) = 1)
      (isLinearMap_modelTrace₂ B _ _ _ _ 0 _ _ _).1 _
      (by simp [sideFace, isOut]) fun x => by
      have e₁ := hu 1 (by decide) x
      have e₂ := hu 2 (by decide) x
      simp only [sideModel, sideModel₂, Sum.elim_inl, Sum.elim_inr, orientedValue]
      erw [Function.update_self, e₁, e₂]
      exact rfl
  · exact exists_linearMap_slot_in (P := o.sign (τ.ordTetrahedronEquiv σ.1) = 1)
      (isLinearMap_modelTrace₂ B _ _ _ _ _ 0 _ _).2.1 _
      (by simp [sideFace, isOut]) fun x => by
      have e₁ := hu 0 (by decide) x
      have e₂ := hu 2 (by decide) x
      simp only [sideModel, sideModel₂, Sum.elim_inl, Sum.elim_inr, orientedValue]
      erw [Function.update_self, e₁, e₂]
      exact rfl
  · exact exists_linearMap_slot_out (P := o.sign (τ.ordTetrahedronEquiv σ.1) = 1)
      (isLinearMap_modelTrace₂ B _ _ _ _ _ _ 0 _).2.2 _
      (by simp [sideFace, isOut]) fun x => by
      have e₁ := hu 0 (by decide) x
      have e₂ := hu 1 (by decide) x
      simp only [sideModel, sideModel₂, Sum.elim_inl, Sum.elim_inr, orientedValue]
      erw [Function.update_self, e₁, e₂]
      exact rfl

open Classical in
/-- The linearity at a tetrahedron with highest vertex `v`. -/
private theorem exists_linearMap_sideModel₃ (h : AgreeOff v γ β)
    (σ : {σ : τ.complex.toPreAbstractSimplicialComplex.OrdTetrahedron // σ.1.2.2.2 = v})
    (s : Fin 3) (p : SidePairs γ β j) :
    (isOut (decide (o.sign (τ.ordTetrahedronEquiv σ.1) = 1))
        (sideFace (v := v) (.inr (.inr (.inr σ))) s).1 = false →
      ∃ f : _ →ₗ[ℂ] ℂ, ∀ x,
        sideModel B o h (.inr (.inr (.inr σ)))
          (Function.update p (sideFace (.inr (.inr (.inr σ))) s).2 x) = f x.1) ∧
    (isOut (decide (o.sign (τ.ordTetrahedronEquiv σ.1) = 1))
        (sideFace (v := v) (.inr (.inr (.inr σ))) s).1 = true →
      ∃ g : _ →ₗ[ℂ] ℂ, ∀ x,
        sideModel B o h (.inr (.inr (.inr σ)))
          (Function.update p (sideFace (.inr (.inr (.inr σ))) s).2 x) = g x.2) := by
  have hu : ∀ s', s' ≠ s → ∀ x, Function.update p (sideFace (.inr (.inr (.inr σ))) s).2 x
      (sideFace (.inr (.inr (.inr σ))) s').2 = p (sideFace (.inr (.inr (.inr σ))) s').2 :=
      fun s' hs x =>
    Function.update_of_ne (fun e => hs (sideFace_injective _ e)) x p
  fin_cases s
  · exact exists_linearMap_slot_in (P := o.sign (τ.ordTetrahedronEquiv σ.1) = 1)
      (isLinearMap_modelTrace₃ B _ _ _ _ 0 _ _ _).1 _
      (by simp [sideFace, isOut]) fun x => by
      have e₁ := hu 1 (by decide) x
      have e₂ := hu 2 (by decide) x
      simp only [sideModel, sideModel₃, Sum.elim_inr, orientedValue]
      erw [Function.update_self, e₁, e₂]
      exact rfl
  · exact exists_linearMap_slot_out (P := o.sign (τ.ordTetrahedronEquiv σ.1) = 1)
      (isLinearMap_modelTrace₃ B _ _ _ _ _ 0 _ _).2.1 _
      (by simp [sideFace, isOut]) fun x => by
      have e₁ := hu 0 (by decide) x
      have e₂ := hu 2 (by decide) x
      simp only [sideModel, sideModel₃, Sum.elim_inr, orientedValue]
      erw [Function.update_self, e₁, e₂]
      exact rfl
  · exact exists_linearMap_slot_out (P := o.sign (τ.ordTetrahedronEquiv σ.1) = 1)
      (isLinearMap_modelTrace₃ B _ _ _ _ _ _ 0 _).2.2 _
      (by simp [sideFace, isOut]) fun x => by
      have e₁ := hu 0 (by decide) x
      have e₂ := hu 1 (by decide) x
      simp only [sideModel, sideModel₃, Sum.elim_inr, orientedValue]
      erw [Function.update_self, e₁, e₂]
      exact rfl

open Classical in
/-- The model is linear in the inclusion at a side going in, in the projection at one going
out. -/
theorem exists_linearMap_sideModel (h : AgreeOff v γ β) (a : StarTetrahedron v) (s : Fin 3)
    (p : SidePairs γ β j) :
    (isOut (decide (o.sign (τ.ordTetrahedronEquiv a.tetrahedron) = 1)) (sideFace a s).1 = false →
      ∃ f : _ →ₗ[ℂ] ℂ, ∀ x,
        sideModel B o h a (Function.update p (sideFace a s).2 x) = f x.1) ∧
    (isOut (decide (o.sign (τ.ordTetrahedronEquiv a.tetrahedron) = 1)) (sideFace a s).1 = true →
      ∃ g : _ →ₗ[ℂ] ℂ, ∀ x,
        sideModel B o h a (Function.update p (sideFace a s).2 x) = g x.2) := by
  rcases a with σ | σ | σ | σ
  exacts [exists_linearMap_sideModel₀ B o h σ s p, exists_linearMap_sideModel₁ B o h σ s p,
    exists_linearMap_sideModel₂ B o h σ s p, exists_linearMap_sideModel₃ B o h σ s p]

variable (v) in
/-- The tetrahedra at the vertex by place. -/
def starTetrahedronEquiv : StarTetrahedron v ≃
    {σ : ULift.{u} τ.complex.toPreAbstractSimplicialComplex.OrdTetrahedron //
      HasVertex v σ.down} :=
  Equiv.ofBijective (fun a => ⟨⟨a.tetrahedron⟩, by
      rcases a with ⟨σ, h⟩ | ⟨σ, h⟩ | ⟨σ, h⟩ | ⟨σ, h⟩
      exacts [Or.inl h, Or.inr (Or.inl h), Or.inr (Or.inr (Or.inl h)),
        Or.inr (Or.inr (Or.inr h))]⟩)
    ⟨fun _ _ h => StarTetrahedron.tetrahedron_injective (congrArg (fun σ => σ.1.down) h),
      fun ⟨⟨σ⟩, hσ⟩ => by
      rcases hσ with h | h | h | h
      exacts [⟨.inl ⟨σ, h⟩, rfl⟩, ⟨.inr (.inl ⟨σ, h⟩), rfl⟩, ⟨.inr (.inr (.inl ⟨σ, h⟩)), rfl⟩,
        ⟨.inr (.inr (.inr ⟨σ, h⟩)), rfl⟩]⟩

/-- The inclusions and projections of junctions of the stage. -/
def junctionPairs (y : ∀ q, UprightJunction γ β j q) : SidePairs γ β j :=
  fun q => (component (y q), coordinate (y q))

omit [DecidableEq (UprightTriangle v)] in
/-- The models at the junctions of the stage. -/
theorem prod_sideModel_junctionPairs
    [Fintype τ.complex.toPreAbstractSimplicialComplex.OrdTetrahedron] (h : AgreeOff v γ β)
    (y : ∀ q, UprightJunction γ β j q) :
    ∏ a, sideModel B o h a (junctionPairs y) =
      stageModels B o h (uprightJunctionEquiv γ β j y) := by
  have hr : ∀ P (q : UprightTriangle v), readIn P (junctionPairs y q) = component (y q) :=
    fun P q => readIn_of_adjoint P (adjointHom_coordinate _)
  have hs : ∀ P (q : UprightTriangle v), readIn P (junctionPairs y q).swap = coordinate (y q) :=
    fun P q => readIn_of_adjoint P (adjointHom_component _)
  rw [stageModels, finprod_eq_prod_of_fintype, finprod_eq_prod_of_fintype,
    finprod_eq_prod_of_fintype, finprod_eq_prod_of_fintype, Fintype.prod_sum_type,
    Fintype.prod_sum_type, Fintype.prod_sum_type, ← mul_assoc, ← mul_assoc]
  refine congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ ?_) ?_) ?_ <;>
    refine Finset.prod_congr rfl fun σ _ => ?_
  · change sideModel₀ B o h (junctionPairs y) σ = _
    rw [sideModel₀]
    erw [hr, hr, hs]
    rfl
  · change sideModel₁ B o h (junctionPairs y) σ = _
    rw [sideModel₁]
    erw [hr, hs, hs]
    rfl
  · change sideModel₂ B o h (junctionPairs y) σ = _
    rw [sideModel₂]
    erw [hr, hr, hs]
    rfl
  · change sideModel₃ B o h (junctionPairs y) σ = _
    rw [sideModel₃]
    erw [hr, hs, hs]
    rfl

end Models

section Sum

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M} (B : T.Braiding)
  (o : τ.Orientation 3) {γ β : CraneYetter.State τ (splitIndex T)} {j : EdgeAt v → M}
  (G : Gluing (ULift.{u} τ.complex.toPreAbstractSimplicialComplex.OrdTetrahedron)
    τ.complex.toPreAbstractSimplicialComplex.OrdTriangle
    τ.complex.toPreAbstractSimplicialComplex.OrdEdge)
  [Fintype (ULift.{u} τ.complex.toPreAbstractSimplicialComplex.OrdTetrahedron)]
  [Fintype τ.complex.toPreAbstractSimplicialComplex.OrdTriangle]
  [DecidableEq τ.complex.toPreAbstractSimplicialComplex.OrdTriangle]
  (hG : ∀ σ, G.face σ = ![σ.down.face0, σ.down.face1, σ.down.face2, σ.down.face3])
  (hpos : ∀ σ, G.pos σ = true ↔ o.sign (τ.ordTetrahedronEquiv σ.down) = 1)

omit [Fintype (ULift.{u} τ.complex.toPreAbstractSimplicialComplex.OrdTetrahedron)] in
include hG hpos in
open Classical in
/-- Sums of the models on pairs do not change along isomorphisms of the bundles. -/
theorem sum_prod_sideModel_transport
    [Fintype τ.complex.toPreAbstractSimplicialComplex.OrdTetrahedron] (h : AgreeOff v γ β)
    {Z : UprightTriangle v → T.Obj}
    (e : ∀ q, Z q ≅ sideBundle j q ⊗ simpleObj T (γ.1 q.triangle)) :
    ∑ x : ∀ q, (Z q).carrier (β.1 q.triangle), ∏ a, sideModel B o h a
        (fun q => (component (x q) ≫ (e q).hom, (e q).inv ≫ coordinate (x q))) =
      ∑ y : ∀ q, UprightJunction γ β j q,
        ∏ a, sideModel B o h a (junctionPairs y) := by
  let ev := Equiv.ofBijective _ (sideFace_bijective (v := v) G hG)
  have bit : ∀ q b, (sideFace (ev.symm (q, b)).1 (ev.symm (q, b)).2).2 = q ∧
      isOut (decide
          (o.sign (τ.ordTetrahedronEquiv (StarTetrahedron.tetrahedron (ev.symm (q, b)).1)) = 1))
        (sideFace (ev.symm (q, b)).1 (ev.symm (q, b)).2).1 = b := fun q b => by
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj (ev.apply_symm_apply (q, b))
    refine ⟨h₁, Eq.trans ?_ h₂⟩
    congr 1
    exact (Bool.eq_iff_iff.2 (by simpa using hpos ⟨_⟩)).symm
  refine sum_prod_component_transport e (fun q => β.1 q.triangle) (sideModel B o h)
    (fun q => (ev.symm (q, false)).1) (fun q => (ev.symm (q, true)).1) (fun q e' => ?_)
    (fun q p => ?_) (fun q p => ?_) fun q a p x hs ht =>
      sideModel_update_of_ne B o h a p (fun s hq => ?_) x
  · obtain ⟨f₁, b₁⟩ := bit q false
    obtain ⟨f₂, b₂⟩ := bit q true
    rw [← e'] at f₂ b₂
    rw [sideFace_injective _ (f₂.trans f₁.symm), b₁] at b₂
    exact Bool.false_ne_true b₂
  · obtain ⟨f₁, b₁⟩ := bit q false
    generalize ev.symm (q, false) = w at f₁ b₁
    obtain ⟨a, s⟩ := w
    subst f₁
    exact (exists_linearMap_sideModel B o h a s p).1 b₁
  · obtain ⟨f₁, b₁⟩ := bit q true
    generalize ev.symm (q, true) = w at f₁ b₁
    obtain ⟨a, s⟩ := w
    subst f₁
    exact (exists_linearMap_sideModel B o h a s p).2 b₁
  · have hp : ev.symm (ev (a, s)) = (a, s) := ev.symm_apply_apply _
    change ev.symm ((sideFace a s).2, _) = (a, s) at hp
    rw [hq] at hp
    cases hb : isOut (G.pos ⟨a.tetrahedron⟩) (sideFace a s).1 <;> rw [hb] at hp
    exacts [hs (congrArg Prod.fst hp).symm, ht (congrArg Prod.fst hp).symm]

include hG hpos in
/-- **The junctions at a vertex as those of the stage**: when a product of factors at the
tetrahedra at `v` vanishes unless the junctions carry the labels of the two states, and at such
junctions each factor is the local model at their images under unitary isomorphisms of the
bundles onto those of the stage, the sum of the products is the sum of the models. -/
theorem sum_junctions_eq_finsum_stageModels (h : AgreeOff v γ β)
    (X : τ.complex.toPreAbstractSimplicialComplex.OrdTriangle → T.Obj)
    (e₀ : ∀ t : {t : τ.complex.toPreAbstractSimplicialComplex.OrdTriangle // t.1.1 = v},
      X t.1 ≅ simpleObj T (T.dual (j ⟨t.1.edge2, Or.inl t.2⟩)) ⊗
        simpleObj T (j ⟨t.1.edge1, Or.inl t.2⟩))
    (e₁ : ∀ t : {t : τ.complex.toPreAbstractSimplicialComplex.OrdTriangle // t.1.2.1 = v},
      X t.1 ≅ simpleObj T (j ⟨t.1.edge2, Or.inr t.2⟩) ⊗
        simpleObj T (T.dual (j ⟨t.1.edge0, Or.inl t.2⟩)))
    (e₂ : ∀ t : {t : τ.complex.toPreAbstractSimplicialComplex.OrdTriangle // t.1.2.2 = v},
      X t.1 ≅ simpleObj T (T.dual (j ⟨t.1.edge1, Or.inr t.2⟩)) ⊗
        simpleObj T (j ⟨t.1.edge0, Or.inr t.2⟩))
    (hu₀ : ∀ t, IsUnitaryIso (e₀ t)) (hu₁ : ∀ t, IsUnitaryIso (e₁ t))
    (hu₂ : ∀ t, IsUnitaryIso (e₂ t))
    (F : {σ : ULift.{u} τ.complex.toPreAbstractSimplicialComplex.OrdTetrahedron //
      HasVertex v σ.down} → (∀ t : {t // TriangleHasVertex v t}, Junction T (X t.1)) → ℂ)
    (hlab : ∀ J, ∏ σ, F σ J ≠ 0 → ∀ t : {t // TriangleHasVertex v t},
      (J t).1 = β.1 t.1 ∧ (J t).2.1 = γ.1 t.1)
    (hfirst : ∀ (x : ∀ t : {t // TriangleHasVertex v t},
          (X t.1 ⊗ simpleObj T (γ.1 t.1)).carrier (β.1 t.1))
        (σ : {σ : τ.complex.toPreAbstractSimplicialComplex.OrdTetrahedron // σ.1.1 = v}),
      F ⟨⟨σ.1⟩, Or.inl σ.2⟩ (fun t => ⟨_, _, x t⟩) = orientedValue o β σ.1
        (modelTrace₀ B (j ⟨σ.1.face3.edge2, Or.inl σ.2⟩) (j ⟨σ.1.face3.edge1, Or.inl σ.2⟩)
          (j ⟨σ.1.face1.edge1, Or.inl σ.2⟩) (theoryCoupon (γ.2 σ.1))
          (component (x ⟨σ.1.face3, Or.inl σ.2⟩) ≫ (e₀ ⟨σ.1.face3, σ.2⟩).hom ▷ _)
          (component (x ⟨σ.1.face1, Or.inl σ.2⟩) ≫ (e₀ ⟨σ.1.face1, σ.2⟩).hom ▷ _)
          ((e₀ ⟨σ.1.face2, σ.2⟩).inv ▷ _ ≫ coordinate (x ⟨σ.1.face2, Or.inl σ.2⟩))
          (theoryCouponDual (castIndex (ι := splitIndex T) rfl rfl rfl
            (h.label σ.1.face0 (σ.2.symm.trans_lt σ.1.2.1).ne'
              (σ.2.symm.trans_lt (σ.1.2.1.trans σ.1.2.2.1)).ne'
              (σ.2.symm.trans_lt (σ.1.2.1.trans (σ.1.2.2.1.trans σ.1.2.2.2.1))).ne').symm
            (β.2 σ.1)))))
    (hsecond : ∀ (x : ∀ t : {t // TriangleHasVertex v t},
          (X t.1 ⊗ simpleObj T (γ.1 t.1)).carrier (β.1 t.1))
        (σ : {σ : τ.complex.toPreAbstractSimplicialComplex.OrdTetrahedron // σ.1.2.1 = v}),
      F ⟨⟨σ.1⟩, Or.inr (Or.inl σ.2)⟩ (fun t => ⟨_, _, x t⟩) = orientedValue o β σ.1
        (modelTrace₁ B (j ⟨σ.1.face3.edge2, Or.inr σ.2⟩) (j ⟨σ.1.face3.edge0, Or.inl σ.2⟩)
          (j ⟨σ.1.face2.edge0, Or.inl σ.2⟩) (theoryCoupon (γ.2 σ.1))
          (component (x ⟨σ.1.face3, Or.inr (Or.inl σ.2)⟩) ≫ (e₁ ⟨σ.1.face3, σ.2⟩).hom ▷ _)
          ((e₁ ⟨σ.1.face2, σ.2⟩).inv ▷ _ ≫ coordinate (x ⟨σ.1.face2, Or.inr (Or.inl σ.2)⟩))
          ((e₀ ⟨σ.1.face0, σ.2⟩).inv ▷ _ ≫ coordinate (x ⟨σ.1.face0, Or.inl σ.2⟩))
          (theoryCouponDual (castIndex (ι := splitIndex T) rfl
            (h.label σ.1.face1 (σ.1.2.1.trans_eq σ.2).ne (σ.2.symm.trans_lt σ.1.2.2.1).ne'
              (σ.2.symm.trans_lt (σ.1.2.2.1.trans σ.1.2.2.2.1)).ne').symm rfl rfl
            (β.2 σ.1)))))
    (hthird : ∀ (x : ∀ t : {t // TriangleHasVertex v t},
          (X t.1 ⊗ simpleObj T (γ.1 t.1)).carrier (β.1 t.1))
        (σ : {σ : τ.complex.toPreAbstractSimplicialComplex.OrdTetrahedron // σ.1.2.2.1 = v}),
      F ⟨⟨σ.1⟩, Or.inr (Or.inr (Or.inl σ.2))⟩ (fun t => ⟨_, _, x t⟩) = orientedValue o β σ.1
        (modelTrace₂ B (j ⟨σ.1.face3.edge1, Or.inr σ.2⟩) (j ⟨σ.1.face3.edge0, Or.inr σ.2⟩)
          (j ⟨σ.1.face0.edge0, Or.inl σ.2⟩) (theoryCoupon (γ.2 σ.1))
          (component (x ⟨σ.1.face3, Or.inr (Or.inr σ.2)⟩) ≫ (e₂ ⟨σ.1.face3, σ.2⟩).hom ▷ _)
          (component (x ⟨σ.1.face1, Or.inr (Or.inl σ.2)⟩) ≫ (e₁ ⟨σ.1.face1, σ.2⟩).hom ▷ _)
          ((e₁ ⟨σ.1.face0, σ.2⟩).inv ▷ _ ≫ coordinate (x ⟨σ.1.face0, Or.inr (Or.inl σ.2)⟩))
          (theoryCouponDual (castIndex (ι := splitIndex T) rfl rfl
            (h.label σ.1.face2 ((σ.1.2.1.trans σ.1.2.2.1).trans_eq σ.2).ne
              (σ.1.2.2.1.trans_eq σ.2).ne (σ.2.symm.trans_lt σ.1.2.2.2.1).ne').symm rfl
            (β.2 σ.1)))))
    (hfourth : ∀ (x : ∀ t : {t // TriangleHasVertex v t},
          (X t.1 ⊗ simpleObj T (γ.1 t.1)).carrier (β.1 t.1))
        (σ : {σ : τ.complex.toPreAbstractSimplicialComplex.OrdTetrahedron // σ.1.2.2.2 = v}),
      F ⟨⟨σ.1⟩, Or.inr (Or.inr (Or.inr σ.2))⟩ (fun t => ⟨_, _, x t⟩) = orientedValue o β σ.1
        (modelTrace₃ B (j ⟨σ.1.face2.edge1, Or.inr σ.2⟩) (j ⟨σ.1.face2.edge0, Or.inr σ.2⟩)
          (j ⟨σ.1.face0.edge0, Or.inr σ.2⟩) (theoryCoupon (γ.2 σ.1))
          (component (x ⟨σ.1.face1, Or.inr (Or.inr σ.2)⟩) ≫ (e₂ ⟨σ.1.face1, σ.2⟩).hom ▷ _)
          ((e₂ ⟨σ.1.face2, σ.2⟩).inv ▷ _ ≫ coordinate (x ⟨σ.1.face2, Or.inr (Or.inr σ.2)⟩))
          ((e₂ ⟨σ.1.face0, σ.2⟩).inv ▷ _ ≫ coordinate (x ⟨σ.1.face0, Or.inr (Or.inr σ.2)⟩))
          (theoryCouponDual (castIndex (ι := splitIndex T)
            (h.label σ.1.face3 ((σ.1.2.1.trans (σ.1.2.2.1.trans σ.1.2.2.2.1)).trans_eq σ.2).ne
              ((σ.1.2.2.1.trans σ.1.2.2.2.1).trans_eq σ.2).ne
              (σ.1.2.2.2.1.trans_eq σ.2).ne).symm rfl rfl rfl (β.2 σ.1))))) :
    ∑ J : ∀ t : {t // TriangleHasVertex v t}, Junction T (X t.1), ∏ σ, F σ J =
      ∑ᶠ J : StageJunctions v γ β j, stageModels B o h J := by
  classical
  have : Fintype τ.complex.toPreAbstractSimplicialComplex.OrdTetrahedron :=
    Fintype.ofEquiv _ Equiv.ulift
  let Z : UprightTriangle v → T.Obj := fun q => X q.triangle ⊗ simpleObj T (γ.1 q.triangle)
  let iso : ∀ q, X q.triangle ≅ sideBundle j q
    | .inl t => e₀ t
    | .inr (.inl t) => e₁ t
    | .inr (.inr t) => e₂ t
  have hu : ∀ q, IsUnitaryIso (iso q)
    | .inl t => hu₀ t
    | .inr (.inl t) => hu₁ t
    | .inr (.inr t) => hu₂ t
  let e : ∀ q, Z q ≅ sideBundle j q ⊗ simpleObj T (γ.1 q.triangle) := fun q =>
    whiskerRightIso (iso q) _
  -- the junctions with the labels of the states
  trans ∑ x : ∀ t : {t // TriangleHasVertex v t},
      (X t.1 ⊗ simpleObj T (γ.1 t.1)).carrier (β.1 t.1), ∏ σ, F σ (fun t => ⟨_, _, x t⟩)
  · refine (Fintype.sum_of_injective
      (fun (x : ∀ t : {t // TriangleHasVertex v t},
          (X t.1 ⊗ simpleObj T (γ.1 t.1)).carrier (β.1 t.1))
        (t : {t // TriangleHasVertex v t}) => (⟨_, _, x t⟩ : Junction T (X t.1)))
      (fun x x' hx => funext fun t => ?_)
      _ _ (fun J hJ => by_contra fun h0 => hJ ?_) fun _ => rfl).symm
    · simpa using congrFun hx t
    · have hx : ∀ t, ∃ x, (⟨β.1 t.1, γ.1 t.1, x⟩ : Junction T (X t.1)) = J t := fun t => by
        obtain ⟨h₁, h₂⟩ := hlab J h0 t
        generalize J t = w at h₁ h₂
        obtain ⟨a', a, x⟩ := w
        subst h₁ h₂
        exact ⟨x, rfl⟩
      choose x hx using hx
      exact ⟨x, funext hx⟩
  let E := (Equiv.piCongrLeft (fun t : {t // TriangleHasVertex v t} =>
    (X t.1 ⊗ simpleObj T (γ.1 t.1)).carrier (β.1 t.1)) (uprightTriangleEquiv v)).symm
  refine Eq.trans (Fintype.sum_equiv E _
    (fun x => ∏ a, sideModel B o h a
      (fun q => (component (x q) ≫ (e q).hom, (e q).inv ≫ coordinate (x q)))) fun x => ?_) ?_
  · let p : SidePairs γ β j := fun q =>
      (component (X := Z q) (E x q) ≫ (e q).hom, (e q).inv ≫ coordinate (X := Z q) (E x q))
    have hr : ∀ P q, readIn P (p q) = component (X := Z q) (E x q) ≫ (e q).hom := fun P q =>
      (readIn_transport P _ (e q) ((hu q).whiskerRight _)).1
    have hs : ∀ P q, readIn P (p q).swap = (e q).inv ≫ coordinate (X := Z q) (E x q) :=
      fun P q => (readIn_transport P _ (e q) ((hu q).whiskerRight _)).2
    rw [← (starTetrahedronEquiv v).prod_comp]
    refine Finset.prod_congr rfl fun a _ => ?_
    rcases a with σ | σ | σ | σ
    · refine (hfirst x σ).trans ?_
      change _ = sideModel₀ B o h p σ
      rw [sideModel₀]
      erw [hr, hr, hs]
      rfl
    · refine (hsecond x σ).trans ?_
      change _ = sideModel₁ B o h p σ
      rw [sideModel₁]
      erw [hr, hs, hs]
      rfl
    · refine (hthird x σ).trans ?_
      change _ = sideModel₂ B o h p σ
      rw [sideModel₂]
      erw [hr, hr, hs]
      rfl
    · refine (hfourth x σ).trans ?_
      change _ = sideModel₃ B o h p σ
      rw [sideModel₃]
      erw [hr, hs, hs]
      rfl
  refine (sum_prod_sideModel_transport B o G hG hpos h e).trans ?_
  rw [finsum_eq_sum_of_fintype]
  refine Fintype.sum_equiv (uprightJunctionEquiv γ β j) _ _ fun y => ?_
  exact prod_sideModel_junctionPairs B o h y

end Sum

end

end LatticeConjectures.DualCellulation
