/-
Dual bases at the faces of an H-triangulation exist.
-/
import Canon.Lemmas.FurtherTheory.RelativeModular.StateSum.Data
import Canon.Lemmas.FurtherTheory.RelativeModular.StateSum.GluedVertex
import Canon.Lemmas.FurtherTheory.RelativeModular.StateSum.ToTetComplex
import Canon.Lemmas.SpineCalculus.QuasiRegular.Numberings

/-!
# The data of the state sum exist: dual bases at the faces

The vectors on a side of a face are the families of its tetrahedron restricted to the vertex of
that side. Across a face the labelled graphs of the two tetrahedra have glued vertices, so in a
state of an admissible colouring the dual families there are bases for the face.

## Main definitions

* `SpineCalculus.gluedPositions`, `SpineCalculus.familyToSide`, `SpineCalculus.sideToFamily`.

## Main results

* `SpineCalculus.edgeEnd_gluedPositions`: glued edges are seen from opposite ends.
* `SpineCalculus.nonempty_faceBases`.
* `SpineCalculus.exists_stateSumData`: directions, representatives, positive numberings and dual
  bases exist.
-/

open CategoryTheory MonoidalCategory TuraevViro PivotalCategoryB TetrahedralLabelling
open scoped Manifold

universe w₁ w v u

namespace SpineCalculus

variable {M : Type*} [TopologicalSpace M] {L : Set M} {H : HTriangulation M L}
  {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The gluing of a face read in the positions of a numbering. -/
def gluedPositions (H : HTriangulation M L) (π : H.tri.Tet → Equiv.Perm (Fin 4))
    (f : H.tri.Face) : Equiv.Perm (Fin 4) :=
  (π (H.tri.side (f, true)).1).symm * H.tri.perm f * π (H.tri.side (f, false)).1

variable (c : H.tri.Edge → C) (ε : H.EdgeDirection) (π : H.tri.Tet → Equiv.Perm (Fin 4))

variable {c ε π}

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- Glued edges carry one colour and are seen from opposite ends of the graphs. -/
theorem edgeEnd_gluedPositions {f : H.tri.Face}
    (hρ : Equiv.Perm.sign (gluedPositions H π f) = -1) {a : Fin 4}
    (ha : π (H.tri.side (f, false)).1 a = (H.tri.side (f, false)).2) (b : Fin 4) (h : a ≠ b) :
    (H.labelling c ε (H.tri.side (f, true)).1 (π (H.tri.side (f, true)).1)).edgeEnd
        (gluedPositions H π f a) (gluedPositions H π f b)
        ((gluedPositions H π f).injective.ne h) =
      flipEnd ((H.labelling c ε (H.tri.side (f, false)).1
        (π (H.tri.side (f, false)).1)).edgeEnd a b h) := by
  have hopp := oppositeEdge_of_odd _ hρ a b h
  obtain ⟨hxa, hya, hxy⟩ := oppositeEdge_ne a b h
  set t := (H.tri.side (f, false)).1
  set t' := (H.tri.side (f, true)).1
  set x := (oppositeEdge a b).1
  set y := (oppositeEdge a b).2
  have h1 : π t' (oppositeEdge (gluedPositions H π f a) (gluedPositions H π f b)).1 =
      H.tri.perm f (π t y) := by
    rw [hopp]
    simp [gluedPositions, Equiv.Perm.mul_def, t, t']
  have h2 : π t' (oppositeEdge (gluedPositions H π f a) (gluedPositions H π f b)).2 =
      H.tri.perm f (π t x) := by
    rw [hopp]
    simp [gluedPositions, Equiv.Perm.mul_def, t, t']
  have hx : π t x ≠ (H.tri.side (f, false)).2 := ha ▸ (π t).injective.ne hxa
  have hy : π t y ≠ (H.tri.side (f, false)).2 := ha ▸ (π t).injective.ne hya
  refine Prod.ext ?_ ?_
  · refine congrArg c ?_
    change H.edgeBetween t' _ _ _ = H.edgeBetween t (π t x) (π t y) _
    simp only [HTriangulation.edgeBetween, h1, h2]
    have hyx := (π t).injective.ne hxy.symm
    rw [← edgeOf_eq ((H.tri.perm f).injective.ne hyx), ← edgeOf_eq hyx.symm]
    exact (edgeOf_perm f hyx hy hx).trans (edgeOf_swap _ _ _)
  · change ε.forward t' _ _ = !ε.forward t (π t x) (π t y)
    rw [h1, h2, ε.forward_perm f _ _ hy hx, ε.forward_swap t _ _ ((π t).injective.ne hxy)]

variable [PivotalCategoryB C]

/-- A family of a tetrahedron as vectors on one of its sides. -/
def familyToSide (f : H.tri.Face) (s : Bool)
    (z : ∀ τ,
      (H.labelling c ε (H.tri.side (f, s)).1 (π (H.tri.side (f, s)).1)).multiplicitySpace τ) :
    H.SideVectors c ε π f s :=
  fun t τ h => by
    have e : (H.tri.side (f, s)).1 = t := congrArg Prod.fst h
    subst e
    exact z τ

/-- A symmetrised family gives symmetrised vectors on a side. -/
theorem isSymmetrizedSide_familyToSide (f : H.tri.Face) (s : Bool) {z}
    (hz : (H.labelling c ε (H.tri.side (f, s)).1 (π (H.tri.side (f, s)).1)).IsSymmetrized z) :
    H.IsSymmetrizedSide c ε π (familyToSide f s z) := by
  intro t τ h
  obtain rfl : (H.tri.side (f, s)).1 = t := congrArg Prod.fst h
  exact hz τ

variable {k : Type w} [Field k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C]

/-- Vectors on a side extended by zero to a family of the tetrahedron. -/
noncomputable def sideToFamily {f : H.tri.Face} {s : Bool} (x : H.SideVectors c ε π f s)
    (τ : alternatingGroup (Fin 4)) :
    (H.labelling c ε (H.tri.side (f, s)).1 (π (H.tri.side (f, s)).1)).multiplicitySpace τ :=
  if h : π (H.tri.side (f, s)).1 (τ.1 0) = (H.tri.side (f, s)).2 then
    x _ τ (Prod.ext rfl h.symm) else 0

include k in
/-- Symmetrised vectors on a side extend to a symmetrised family. -/
theorem isSymmetrized_sideToFamily {f : H.tri.Face} {s : Bool} {x : H.SideVectors c ε π f s}
    (hx : H.IsSymmetrizedSide c ε π x) :
    (H.labelling c ε (H.tri.side (f, s)).1
      (π (H.tri.side (f, s)).1)).IsSymmetrized (sideToFamily x) := by
  intro τ
  unfold sideToFamily
  by_cases h : π (H.tri.side (f, s)).1 (τ.1 0) = (H.tri.side (f, s)).2
  · rw [dif_pos h, dif_pos (by rwa [turn_mul_apply_zero])]
    exact hx _ τ (Prod.ext rfl h.symm)
  · rw [dif_neg h, dif_neg (by rwa [turn_mul_apply_zero])]
    exact (map_zero ((H.labelling c ε (H.tri.side (f, s)).1
      (π (H.tri.side (f, s)).1)).cyclicLinearMap (k := k) τ)).symm

variable {G : Type w₁} [AddCommGroup G] {𝒞 : G → ObjectProperty C} {X : Set G} {d : C → k}

/-- The colours of a state of an admissible colouring are generic simple. -/
theorem isGenericSimple_of_mem_states {Φ : H.Colouring G} (hΦ : Φ.IsAdmissible X)
    {A : RelativeModular.RepresentativeSystem k 𝒞 X} (hc : c ∈ H.states Φ ε A)
    (e : H.tri.Edge) : RelativeModular.IsGenericSimple k 𝒞 X (c e) := by
  obtain ⟨t, a, b, hab, hf, rfl⟩ := exists_forward H ε e
  exact isGenericSimple_of_mem ((mem_states_iff_degreeLabels hΦ).1 hc t a b hab hf)

/-- In a state with generic simple colours and orientation reversing gluings there are dual
bases at the faces. -/
theorem nonempty_faceBases (hC : RelativeModular.IsAmbidextrousSpherical k 𝒞 X d)
    (hgen : ∀ e, RelativeModular.IsGenericSimple k 𝒞 X (c e))
    (hodd : ∀ f, Equiv.Perm.sign (gluedPositions H π f) = -1) :
    Nonempty (H.FaceBases k 𝒞 X d c ε π) := by
  classical
  let v : H.tri.Face → Fin 4 := fun f =>
    (π (H.tri.side (f, false)).1).symm (H.tri.side (f, false)).2
  have hv : ∀ f, π (H.tri.side (f, false)).1 (v f) = (H.tri.side (f, false)).2 := fun f =>
    Equiv.apply_symm_apply _ _
  have hv' : ∀ f, π (H.tri.side (f, true)).1 (gluedPositions H π f (v f)) =
      (H.tri.side (f, true)).2 := fun f => by
    simp [gluedPositions, v, Equiv.Perm.mul_def, H.tri.perm_apex]
  choose n x y hx hy hxs hys hxy using fun f => exists_vertexDualFamilies (hodd f)
    (fun b h => edgeEnd_gluedPositions (c := c) (ε := ε) (hodd f) (hv f) b h) hC
    fun b hb => hgen _
  refine ⟨⟨n, fun f s i => ?_, fun f s i => ?_, fun f s z hz => ?_, fun f i j t τ h => ?_⟩⟩
  · cases s
    · exact familyToSide f false (x f i)
    · exact familyToSide f true (y f i)
  · cases s
    · exact isSymmetrizedSide_familyToSide f false (hx f i)
    · exact isSymmetrizedSide_familyToSide f true (hy f i)
  · cases s
    · obtain ⟨a, ha⟩ := hxs f _ (isSymmetrized_sideToFamily (k := k) hz)
      refine ⟨a, fun t τ h => ?_⟩
      obtain rfl : (H.tri.side (f, false)).1 = t := congrArg Prod.fst h
      have h2 := (congrArg Prod.snd h).symm
      have := ha τ ((π _).injective (h2.trans (hv f).symm))
      rwa [show sideToFamily z τ = z _ τ h from dif_pos h2] at this
    · obtain ⟨a, ha⟩ := hys f _ (isSymmetrized_sideToFamily (k := k) hz)
      refine ⟨a, fun t τ h => ?_⟩
      obtain rfl : (H.tri.side (f, true)).1 = t := congrArg Prod.fst h
      have h2 := (congrArg Prod.snd h).symm
      have := ha τ ((π _).injective (h2.trans (hv' f).symm))
      rwa [show sideToFamily z τ = z _ τ h from dif_pos h2] at this
  · obtain rfl : (H.tri.side (f, false)).1 = t := congrArg Prod.fst h
    have hτ : τ.1 0 = v f :=
      (π _).injective ((congrArg Prod.snd h).symm.trans (hv f).symm)
    refine ⟨_, partnerFirstEdge (gluedPositions H π f) (hodd f) τ, Prod.ext rfl ?_, ?_, ?_,
      ends_partnerFirstEdge (hodd f)
        (fun b hb => edgeEnd_gluedPositions (c := c) (ε := ε) (hodd f) (hv f) b hb) τ hτ,
      hxy f i j τ hτ⟩
    · rw [← hv' f, ← hτ]
      simp +decide [partnerFirstEdge, Equiv.Perm.mul_def]
    · simp [partnerFirstEdge, gluedPositions, Equiv.Perm.mul_def]
    · simp [partnerFirstEdge, gluedPositions, Equiv.Perm.mul_def]

variable [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M]
  (o : Manifold.Orientation (𝓡 3) M)

/-- The data of the state sum of an admissible colouring exist: directions, representatives and
positive numberings, and with them finitely many states, each with dual bases at the faces. -/
theorem exists_stateSumData (hC : RelativeModular.IsAmbidextrousSpherical k 𝒞 X d)
    (Φ : H.Colouring G) (hΦ : Φ.IsAdmissible X) :
    Nonempty H.EdgeDirection ∧ Nonempty (RelativeModular.RepresentativeSystem k 𝒞 X) ∧
      (∃ π, H.tri.IsPositiveNumbering o π) ∧
      ∀ (ε : H.EdgeDirection) (π : H.tri.Tet → Equiv.Perm (Fin 4))
        (A : RelativeModular.RepresentativeSystem k 𝒞 X), H.tri.IsPositiveNumbering o π →
          (H.states Φ ε A).Finite ∧
            ∀ c ∈ H.states Φ ε A, Nonempty (H.FaceBases k 𝒞 X d c ε π) :=
  ⟨nonempty_edgeDirection H, hC.nonempty_representativeSystem,
    exists_isPositiveNumbering H.quasiRegular,
    fun ε _π A hπ => ⟨finite_states H hΦ ε A, fun _c hc => nonempty_faceBases hC
      (isGenericSimple_of_mem_states hΦ hc) fun f =>
        sign_perm_eq_neg_one H.quasiRegular hπ f⟩⟩

end SpineCalculus
