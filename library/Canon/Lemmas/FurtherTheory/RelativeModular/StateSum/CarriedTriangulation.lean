/-
A triangulation carried onto another tetrahedron by tetrahedron.
-/
import Canon.Lemmas.SpineCalculus.QuasiRegular.Corners
import Canon.Lemmas.TuraevViro.EdgeClasses
import Mathlib.Logic.Equiv.Prod
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# Triangulations carried tetrahedron by tetrahedron

Let a map carry every tetrahedron of a quasi-regular triangulation `T` affinely onto one of a
triangulation `T'`, for a bijection of the tetrahedra and renumberings of their vertices. A point
inside a side with four different coordinates shows that the gluings correspond, so the faces and
the edges do.

## Main results

* `SpineCalculus.otherSide_of_carried`: the gluings.
* `SpineCalculus.carriedFace`, `SpineCalculus.carriedEdge`: the faces and the edges.
-/

open TuraevViro TuraevViro.GluedTetrahedra
open Equiv (Perm)

noncomputable section

namespace SpineCalculus

/-- The corners of a renumbered edge. -/
@[simp] theorem tetEdgeMap_val (σ : Perm (Fin 4)) (s : TetEdge) :
    (TetEdge.map σ s).1 = s.1.image σ :=
  rfl

/-- The corners of an edge renumbered backwards. -/
@[simp] theorem tetEdgeMap_symm_val (σ : Perm (Fin 4)) (s : TetEdge) :
    ((TetEdge.map σ).symm s).1 = s.1.image σ.symm :=
  rfl

variable {M M' : Type*} [TopologicalSpace M] [TopologicalSpace M'] {T : GluedTetrahedra M}
  {T' : GluedTetrahedra M'}

/-- An edge on a side is the edge glued to it on the other side. -/
theorem edge_sideGluing (s : T.Tet × Fin 4) (x : TetEdge) (hx : s.2 ∉ x.1) :
    T.edge (otherSide T s).1 (TetEdge.map (sideGluing T s) x) = T.edge s.1 x := by
  obtain ⟨f, rfl | rfl⟩ := exists_eq_side T s
  · exact (Quot.sound ⟨f, rfl, hx, by simp, by simp⟩).symm
  · refine Quot.sound ⟨f, by simp, fun h => hx ?_, rfl, ?_⟩
    · simp only [tetEdgeMap_val, sideGluing_second, Finset.mem_image] at h
      obtain ⟨b, hb, hbf⟩ := h
      rw [Equiv.symm_apply_eq, T.perm_apex] at hbf
      rwa [← hbf]
    · simp [Finset.image_image]

/-- The two sides of a face name the same face. -/
theorem face_otherSide (s : T.Tet × Fin 4) :
    (T.side.symm (otherSide T s)).1 = (T.side.symm s).1 := by
  simp [otherSide]

variable (hT : T.IsQuasiRegular) (hT' : T'.IsQuasiRegular) {f : M → M'} (e : T.Tet ≃ T'.Tet)
  (ρ : T.Tet → Perm (Fin 4))
  (hmap : ∀ (t : T.Tet) (p : TuraevViro.truncatedTetrahedron (T.ideal t))
      (p' : TuraevViro.truncatedTetrahedron (T'.ideal (e t))),
    (∀ a, (p' : Fin 4 → ℝ) (ρ t a) = (p : Fin 4 → ℝ) a) →
      f (T.tetrahedronMap t p) = T'.tetrahedronMap (e t) p')
include hT hT' hmap

/-- Glued sides are carried to glued sides, with the renumbered gluing. -/
theorem carried_gluing (s : T.Tet × Fin 4) :
    otherSide T' (e s.1, ρ s.1 s.2) =
        (e (otherSide T s).1, ρ (otherSide T s).1 (otherSide T s).2) ∧
      sideGluing T' (e s.1, ρ s.1 s.2) =
        ρ (otherSide T s).1 * sideGluing T s * (ρ s.1)⁻¹ := by
  set u := (otherSide T s).1 with hu
  set g := sideGluing T s with hg
  set σ := Equiv.swap s.2 0
  let z : Fin 4 → ℝ := fun b => ((σ b : ℕ) : ℝ) / 6
  have hz : z ∈ stdSimplex ℝ (Fin 4) := ⟨fun b => by positivity, by
    rw [Equiv.sum_comp σ (fun b => ((b : ℕ) : ℝ) / 6)]
    norm_num [Fin.sum_univ_four]⟩
  have hinj : Function.Injective z := fun a b h => by
    simpa [z, Fin.val_inj] using h
  have h0 : ∀ b, z b = 0 ↔ b = s.2 := fun b => by
    simp [z, σ, Fin.val_eq_zero_iff, ← Equiv.eq_symm_apply]
  have hperm : ∀ π : Perm (Fin 4), z ∘ π ∈ stdSimplex ℝ (Fin 4) := fun π =>
    ⟨fun b => hz.1 _, (Equiv.sum_comp π z).trans hz.2⟩
  let x := simplexPoint hT s.1 ⟨z, hz⟩
  let y := simplexPoint hT u ⟨z ∘ g.symm, hperm _⟩
  let x' := simplexPoint hT' (e s.1) ⟨z ∘ (ρ s.1).symm, hperm _⟩
  let y' := simplexPoint hT' (e u) ⟨z ∘ ((ρ u).symm.trans g.symm), hperm _⟩
  have hxy : T'.tetrahedronMap (e s.1) x' = T'.tetrahedronMap (e u) y' := by
    rw [← hmap s.1 x x' fun a => show z ((ρ s.1).symm (ρ s.1 a)) = z a by simp,
      ← hmap u y y' fun a => show z (g.symm ((ρ u).symm (ρ u a))) = z (g.symm a) by simp,
      tetrahedronMap_sideGluing T s x y ((h0 _).2 rfl) rfl]
  have hx' : ∀ b, (x' : Fin 4 → ℝ) b = 0 ↔ b = ρ s.1 s.2 := fun b => by
    show z ((ρ s.1).symm b) = 0 ↔ _
    rw [h0, Equiv.symm_apply_eq]
  rcases eq_or_of_tetrahedronMap_eq_of_side T' (e s.1, ρ s.1 s.2) hx' hxy with ⟨h, -⟩ | ⟨h, h'⟩
  · exact absurd (e.injective h) (otherSide_fst_ne hT s)
  have hg' : sideGluing T' (e s.1, ρ s.1 s.2) = ρ u * g * (ρ s.1)⁻¹ := by
    refine Equiv.ext fun c => ?_
    have hc := hinj (congrFun h' (sideGluing T' (e s.1, ρ s.1 s.2) c))
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply] at hc
    rw [Equiv.symm_apply_eq, Equiv.symm_apply_eq] at hc
    simpa [Equiv.Perm.mul_def] using hc
  refine ⟨Prod.ext h.symm ?_, hg'⟩
  rw [← sideGluing_apex, hg']
  simp [Equiv.Perm.mul_def, hg, sideGluing_apex]

/-- Glued sides are carried to glued sides. -/
theorem otherSide_of_carried (s : T.Tet × Fin 4) :
    otherSide T' (Equiv.prodShear e ρ s) = Equiv.prodShear e ρ (otherSide T s) :=
  (carried_gluing hT hT' e ρ hmap s).1

/-- Glued edges are carried to equal edges. -/
theorem carried_edge_eq {p q : T.Tet × TetEdge} (h : T.EdgeStep p q) :
    T'.edge (e p.1) (TetEdge.map (ρ p.1) p.2) = T'.edge (e q.1) (TetEdge.map (ρ q.1) q.2) := by
  obtain ⟨f₀, h1, h2, h3, h4⟩ := h
  obtain ⟨t, s⟩ := p
  obtain ⟨u, s'⟩ := q
  dsimp only at h1 h2 h3 h4 ⊢
  subst h1 h3
  have key := carried_gluing hT hT' e ρ hmap (T.side (f₀, false))
  rw [otherSide_first, sideGluing_first] at key
  have := edge_sideGluing (T := T') (e (T.side (f₀, false)).1,
      ρ (T.side (f₀, false)).1 (T.side (f₀, false)).2)
    (TetEdge.map (ρ (T.side (f₀, false)).1) s) (by simpa using h2)
  rw [key.1, key.2] at this
  rw [← this]
  refine congrArg (T'.edge _) (Subtype.ext ?_)
  simp [h4, Finset.image_image, Function.comp_def, Equiv.Perm.mul_def]

/-- Edges carried to glued edges are equal. -/
theorem edge_eq_of_carried {p q : T'.Tet × TetEdge} (h : T'.EdgeStep p q) :
    T.edge (e.symm p.1) ((TetEdge.map (ρ (e.symm p.1))).symm p.2) =
      T.edge (e.symm q.1) ((TetEdge.map (ρ (e.symm q.1))).symm q.2) := by
  obtain ⟨f₀, h1, h2, h3, h4⟩ := h
  obtain ⟨⟨t, a⟩, hta⟩ := (Equiv.prodShear e ρ).surjective (T'.side (f₀, false))
  replace hta : T'.side (f₀, false) = (e t, ρ t a) := hta.symm
  have key := carried_gluing hT hT' e ρ hmap (t, a)
  rw [← hta, otherSide_first, sideGluing_first] at key
  obtain ⟨t', s⟩ := p
  obtain ⟨u', s'⟩ := q
  dsimp only at h1 h2 h3 h4 ⊢
  rw [hta] at h1 h2
  subst h1 h3
  rw [key.1]
  simp only [Equiv.symm_apply_apply]
  rw [← edge_sideGluing (T := T) (t, a) ((TetEdge.map (ρ t)).symm s) (by
    simp [Equiv.symm_apply_eq, h2])]
  refine congrArg (T.edge _) (Subtype.ext ?_)
  simp [h4, key.2, Finset.image_image, Function.comp_def, Equiv.Perm.mul_def]

/-- The edges of the two triangulations. -/
def carriedEdge : T.Edge ≃ T'.Edge where
  toFun := Quot.lift (fun p => T'.edge (e p.1) (TetEdge.map (ρ p.1) p.2))
    fun _ _ h => carried_edge_eq hT hT' e ρ hmap h
  invFun := Quot.lift
    (fun p => T.edge (e.symm p.1) ((TetEdge.map (ρ (e.symm p.1))).symm p.2))
    fun _ _ h => edge_eq_of_carried hT hT' e ρ hmap h
  left_inv := Quot.ind fun p => by simp [GluedTetrahedra.edge]; rfl
  right_inv := Quot.ind fun p => by simp [GluedTetrahedra.edge]; rfl

/-- The carried edge between two corners. -/
theorem carriedEdge_edgeOf (t : T.Tet) {a b : Fin 4} (h : a ≠ b) :
    carriedEdge hT hT' e ρ hmap (edgeOf T t a b) = edgeOf T' (e t) (ρ t a) (ρ t b) := by
  rw [edgeOf_eq h, edgeOf_eq ((ρ t).injective.ne h)]
  exact congrArg (T'.edge (e t)) (Subtype.ext (by simp [Finset.image_insert]))

/-- The face of a carried side depends only on the face of the side. -/
theorem carried_face_eq (s : T.Tet × Fin 4) :
    (T'.side.symm (Equiv.prodShear e ρ (T.side ((T.side.symm s).1, false)))).1 =
      (T'.side.symm (Equiv.prodShear e ρ s)).1 := by
  obtain ⟨f₀, rfl | rfl⟩ := exists_eq_side T s
  · simp
  · rw [← otherSide_first, ← face_otherSide (T := T') (Equiv.prodShear e ρ (T.side _)),
      otherSide_of_carried hT hT' e ρ hmap]
    simp

/-- The faces of the two triangulations. -/
def carriedFace : T.Face ≃ T'.Face where
  toFun f₀ := (T'.side.symm (Equiv.prodShear e ρ (T.side (f₀, false)))).1
  invFun f₁ := (T.side.symm ((Equiv.prodShear e ρ).symm (T'.side (f₁, false)))).1
  left_inv f₀ := by
    set s := T.side (f₀, false)
    show (T.side.symm ((Equiv.prodShear e ρ).symm
      (T'.side ((T'.side.symm (Equiv.prodShear e ρ s)).1, false)))).1 = f₀
    have hs : (T.side.symm s).1 = f₀ := by simp [s]
    obtain ⟨f₁, h | h⟩ := exists_eq_side T' (Equiv.prodShear e ρ s)
    · rw [h, Equiv.symm_apply_apply, ← h, Equiv.symm_apply_apply, hs]
    · have h' : Equiv.prodShear e ρ (otherSide T s) = T'.side (f₁, false) := by
        rw [← otherSide_of_carried hT hT' e ρ hmap, h, otherSide_second]
      rw [h, Equiv.symm_apply_apply, ← h', Equiv.symm_apply_apply, face_otherSide, hs]
  right_inv f₁ := by
    set s := (Equiv.prodShear e ρ).symm (T'.side (f₁, false))
    show (T'.side.symm (Equiv.prodShear e ρ (T.side ((T.side.symm s).1, false)))).1 = f₁
    rw [carried_face_eq hT hT' e ρ hmap]
    simp [s]

/-- The carried face of a side is the face of the carried side. -/
theorem carriedFace_side (s : T.Tet × Fin 4) :
    carriedFace hT hT' e ρ hmap (T.side.symm s).1 =
      (T'.side.symm (Equiv.prodShear e ρ s)).1 :=
  carried_face_eq hT hT' e ρ hmap s

end SpineCalculus

end
