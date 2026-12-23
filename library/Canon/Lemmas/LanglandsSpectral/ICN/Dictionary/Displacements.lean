import Canon.Lemmas.LanglandsSpectral.ICN.Dictionary.TorsorDiagrams

/-!
# Displacements of torsors

For a torsor over `B` and two maps `σ, σ' : B → E` with a common retraction `π`, a displacement
identifies the pullbacks along `σ'` and `σ` compatibly with `π`: it is a map from the torsor to
its push along `σ`, over `σ'`, that the retraction sends to the identity.  A displacement has
exactly one image under a map of torsors.

## Main definitions

* `LanglandsSpectral.LocallyTrivialTorsor.pushLift`: the map out of a pushed torsor.
* `LanglandsSpectral.LocallyTrivialTorsor.Displacement`: displacements.
* `LanglandsSpectral.LocallyTrivialTorsor.Displacement.IsCarried`: images under maps of torsors.

## Main results

* `LanglandsSpectral.LocallyTrivialTorsor.Displacement.existsUnique_isCarried`
-/

noncomputable section

universe u

open CategoryTheory
open HopfAlgebra

open DerivedGeometry DerivedGeometry.LocallyTrivialTorsor

namespace LanglandsSpectral.LocallyTrivialTorsor

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]

section Lift

variable {a b c d : LocallyTrivialTorsor k H} {E E' E'' : CommAlgCat.{u} k} {σ : a.base ⟶ E}

/-- The map out of a pushed torsor with a given composite and base. -/
def pushLift (ψ : a ⟶ c) (χ : E ⟶ c.base) (h : σ ≫ χ = ψ.base) : pushObj a σ ⟶ c where
  base := χ
  map :=
    have hb := congrArg CommAlgCat.Hom.hom
      (exists_hom_comp_eq (pushHom a σ) ψ χ h).choose_spec.1
    ⟨(exists_hom_comp_eq (pushHom a σ) ψ χ h).choose.map.toAlgHom,
      (exists_hom_comp_eq (pushHom a σ) ψ χ h).choose.map.isEquivariant,
      fun x ↦ ((exists_hom_comp_eq (pushHom a σ) ψ χ h).choose.map.map_algebraMap x).trans
        (congrArg _ (DFunLike.congr_fun hb x))⟩

/-- Its composite with the map to the pushed torsor. -/
@[reassoc]
theorem pushHom_pushLift (ψ : a ⟶ c) (χ : E ⟶ c.base) (h : σ ≫ χ = ψ.base) :
    pushHom a σ ≫ pushLift ψ χ h = ψ := by
  have e : pushLift ψ χ h = (exists_hom_comp_eq (pushHom a σ) ψ χ h).choose :=
    Hom.ext (exists_hom_comp_eq (pushHom a σ) ψ χ h).choose_spec.1.symm rfl
  rw [e]
  exact (exists_hom_comp_eq (pushHom a σ) ψ χ h).choose_spec.2

/-- A map out of a pushed torsor is the lift of its composite. -/
theorem eq_pushLift {g : pushObj a σ ⟶ c} {ψ : a ⟶ c} {χ : E ⟶ c.base} (h : σ ≫ χ = ψ.base)
    (hb : g.base = χ) (hc : pushHom a σ ≫ g = ψ) : g = pushLift ψ χ h :=
  hom_ext_of_comp (pushHom a σ) hb (hc.trans (pushHom_pushLift ψ χ h).symm)

/-- The map of pushed torsors over a square of algebras. -/
def pushCarry (φ : a ⟶ b) {σ₂ : b.base ⟶ E'} (χ : E ⟶ E') (h : σ ≫ χ = φ.base ≫ σ₂) :
    pushObj a σ ⟶ pushObj b σ₂ :=
  pushLift (φ ≫ pushHom b σ₂) χ h

/-- Its composite with the map to the pushed torsor. -/
@[reassoc]
theorem pushHom_pushCarry (φ : a ⟶ b) {σ₂ : b.base ⟶ E'} (χ : E ⟶ E')
    (h : σ ≫ χ = φ.base ≫ σ₂) : pushHom a σ ≫ pushCarry φ χ h = φ ≫ pushHom b σ₂ :=
  pushHom_pushLift (φ ≫ pushHom b σ₂) χ h

/-- Over the identity it is the identity. -/
theorem pushCarry_id (h : σ ≫ 𝟙 E = (𝟙 a : a ⟶ a).base ≫ σ) :
    pushCarry (𝟙 a) (𝟙 E) h = 𝟙 _ :=
  (eq_pushLift h rfl ((Category.comp_id _).trans (Category.id_comp _).symm)).symm

/-- It composes. -/
theorem pushCarry_comp (φ : a ⟶ b) (φ' : b ⟶ d) {σ₂ : b.base ⟶ E'} {σ₃ : d.base ⟶ E''}
    (χ : E ⟶ E') (χ' : E' ⟶ E'') (h : σ ≫ χ = φ.base ≫ σ₂) (h' : σ₂ ≫ χ' = φ'.base ≫ σ₃)
    (h'' : σ ≫ χ ≫ χ' = (φ ≫ φ').base ≫ σ₃) :
    pushCarry (φ ≫ φ') (χ ≫ χ') h'' = pushCarry φ χ h ≫ pushCarry φ' χ' h' :=
  (eq_pushLift (ψ := (φ ≫ φ') ≫ pushHom d σ₃) (χ := χ ≫ χ') h'' rfl (by
    rw [pushHom_pushCarry_assoc φ χ h, pushHom_pushCarry φ' χ' h', Category.assoc])).symm

/-- The retraction of a pushed torsor over a retraction of the algebras. -/
def retraction (a : LocallyTrivialTorsor k H) {E : CommAlgCat.{u} k} (σ : a.base ⟶ E)
    (π : E ⟶ a.base) (h : σ ≫ π = 𝟙 a.base) : pushObj a σ ⟶ a :=
  pushLift (𝟙 a) π h

/-- It retracts the map to the pushed torsor. -/
@[reassoc (attr := simp)]
theorem pushHom_retraction (π : E ⟶ a.base) (h : σ ≫ π = 𝟙 a.base) :
    pushHom a σ ≫ retraction a σ π h = 𝟙 a :=
  pushHom_pushLift _ π h

/-- Retractions commute with the maps of pushed torsors. -/
theorem pushCarry_retraction (φ : a ⟶ b) {σ₂ : b.base ⟶ E'} (χ : E ⟶ E')
    (h : σ ≫ χ = φ.base ≫ σ₂) {π : E ⟶ a.base} (hπ : σ ≫ π = 𝟙 a.base) {π₂ : E' ⟶ b.base}
    (hπ₂ : σ₂ ≫ π₂ = 𝟙 b.base) (hχ : χ ≫ π₂ = π ≫ φ.base) :
    pushCarry φ χ h ≫ retraction b σ₂ π₂ hπ₂ = retraction a σ π hπ ≫ φ :=
  hom_ext_of_comp (pushHom a σ) hχ (by
    rw [pushHom_pushCarry_assoc φ χ h, pushHom_retraction, Category.comp_id,
      pushHom_retraction_assoc])

end Lift

/-- **A displacement** of a torsor from `σ` to `σ'`, relative to a common retraction `π`. -/
structure Displacement (a : LocallyTrivialTorsor k H) {E : CommAlgCat.{u} k}
    (σ σ' : a.base ⟶ E) (π : E ⟶ a.base) (hπ : σ ≫ π = 𝟙 a.base) where
  /-- The map. -/
  hom : a ⟶ pushObj a σ
  /-- It lies over the second map. -/
  base_eq : hom.base = σ'
  /-- It reduces to the identity. -/
  comp_retraction : hom ≫ retraction a σ π hπ = 𝟙 a

namespace Displacement

variable {a b : LocallyTrivialTorsor k H} {E E' : CommAlgCat.{u} k} {σ σ' : a.base ⟶ E}
  {π : E ⟶ a.base} {hπ : σ ≫ π = 𝟙 a.base} {σ₂ σ₂' : b.base ⟶ E'} {π₂ : E' ⟶ b.base}
  {hπ₂ : σ₂ ≫ π₂ = 𝟙 b.base}

/-- Displacements are determined by their maps. -/
@[ext]
theorem ext {m m' : Displacement a σ σ' π hπ} (h : m.hom = m'.hom) : m = m' := by
  obtain ⟨x, _, _⟩ := m
  obtain ⟨y, _, _⟩ := m'
  obtain rfl : x = y := h
  rfl

/-- The second displacement is the image of the first under a map of torsors over a map of
algebras. -/
def IsCarried (φ : a ⟶ b) (χ : E ⟶ E') (h : σ ≫ χ = φ.base ≫ σ₂)
    (m : Displacement a σ σ' π hπ) (m' : Displacement b σ₂ σ₂' π₂ hπ₂) : Prop :=
  φ ≫ m'.hom = m.hom ≫ pushCarry φ χ h

/-- Being an image depends only on the map of torsors and the map of algebras. -/
theorem IsCarried.of_eq {φ φ' : a ⟶ b} {χ χ' : E ⟶ E'} {h : σ ≫ χ = φ.base ≫ σ₂}
    {m : Displacement a σ σ' π hπ} {m' : Displacement b σ₂ σ₂' π₂ hπ₂}
    (i : IsCarried φ χ h m m') (e : φ = φ') (e' : χ = χ') {h' : σ ≫ χ' = φ'.base ≫ σ₂} :
    IsCarried φ' χ' h' m m' := by
  subst e e'
  exact i

/-- **A displacement has exactly one image** under a map of torsors. -/
theorem existsUnique_isCarried (φ : a ⟶ b) (χ : E ⟶ E') (h : σ ≫ χ = φ.base ≫ σ₂)
    (h' : σ' ≫ χ = φ.base ≫ σ₂') (hπ₂' : σ₂' ≫ π₂ = 𝟙 b.base) (hχ : χ ≫ π₂ = π ≫ φ.base)
    (m : Displacement a σ σ' π hπ) :
    ∃! m' : Displacement b σ₂ σ₂' π₂ hπ₂, IsCarried φ χ h m m' := by
  obtain ⟨g, hg, hφg⟩ := exists_hom_comp_eq φ (m.hom ≫ pushCarry φ χ h) σ₂'
    (h'.symm.trans (congrArg (· ≫ χ) m.base_eq.symm))
  refine ⟨⟨g, hg, hom_ext_of_comp φ ((congrArg (· ≫ π₂) hg).trans hπ₂') ?_⟩, hφg, fun m' hm' ↦ ?_⟩
  · rw [reassoc_of% hφg, pushCarry_retraction φ χ h hπ hπ₂ hχ,
      reassoc_of% m.comp_retraction, Category.comp_id]
  · exact Displacement.ext (hom_ext_of_comp φ (m'.base_eq.trans hg.symm) (hm'.trans hφg.symm))

/-- Images under composites. -/
theorem IsCarried.comp {c : LocallyTrivialTorsor k H} {E'' : CommAlgCat.{u} k}
    {σ₃ σ₃' : c.base ⟶ E''} {π₃ : E'' ⟶ c.base} {hπ₃ : σ₃ ≫ π₃ = 𝟙 c.base} {φ : a ⟶ b}
    {φ' : b ⟶ c} {χ : E ⟶ E'} {χ' : E' ⟶ E''} {h : σ ≫ χ = φ.base ≫ σ₂}
    {h' : σ₂ ≫ χ' = φ'.base ≫ σ₃} {m : Displacement a σ σ' π hπ}
    {m' : Displacement b σ₂ σ₂' π₂ hπ₂} {m'' : Displacement c σ₃ σ₃' π₃ hπ₃}
    (i : IsCarried φ χ h m m') (i' : IsCarried φ' χ' h' m' m'')
    (h'' : σ ≫ χ ≫ χ' = (φ ≫ φ').base ≫ σ₃) :
    IsCarried (φ ≫ φ') (χ ≫ χ') h'' m m'' := by
  unfold IsCarried at *
  rw [Category.assoc, i', reassoc_of% i, pushCarry_comp φ φ' χ χ' h h' h'']

/-- A displacement is its own image under the identity. -/
theorem isCarried_id (m : Displacement a σ σ' π hπ) (h : σ ≫ 𝟙 E = (𝟙 a : a ⟶ a).base ≫ σ) :
    IsCarried (𝟙 a) (𝟙 E) h m m := by
  rw [IsCarried, pushCarry_id, Category.id_comp]
  exact (Category.comp_id _).symm

end Displacement

end LanglandsSpectral.LocallyTrivialTorsor

end
