/-
Defect surfaces and cobordisms triangulated otherwise.
-/
import Canon.Lemmas.FurtherTheory.RTDefect.ChangeOfEnd
import Canon.Lemmas.FurtherTheory.RTDefect.LinearRealisation

/-!
# Retriangulated defect surfaces and cobordisms

A subdivision of the triangulation of a defect cobordism, with the ends subdivided along, is a
defect cobordism on the same manifold.  For the cylinder this gives the change of the triangulation
of a defect surface as a defect cobordism.

## Main results

* `FurtherTheory.RTDefect.IsRetriangulation.toHom_eq`: cobordisms that differ in the triangulation
  alone give one morphism.
* `FurtherTheory.RTDefect.exists_retriangulated`: subdivided defect cobordisms.
* `FurtherTheory.RTDefect.exists_changeCobordisms`: the cobordisms that change the triangulation of
  a surface, inverse to each other and natural.
-/

open scoped Manifold ContDiff
open Finset CategoryTheory
open DefectTQFT DefectTQFT.StratifiedComplex DefectTQFT.RTDefect AbstractSimplicialComplex
open FieldTheoryResults.RTDefect (realise realise_eq surfaceSpace bordismSpace inPoint outPoint
  bordismSpace_inPoint bordismSpace_outPoint)

noncomputable section

universe u

namespace FurtherTheory.RTDefect

section Compat

variable {n c c' d d' : ℕ} {L : Fin (n + 1) → Type u} {P : StratifiedComplex L c}
  {Q : StratifiedComplex L c'}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {X : Type} [TopologicalSpace X] [ChartedSpace H X]
  [IsManifold I 1 X] {T : TriangulationB X} {v : Fin T.numVertices → ℕ}
  {o : Manifold.Orientation I X}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {Y : Type} [TopologicalSpace Y] [ChartedSpace H' Y]
  [IsManifold I' 1 Y] {U : TriangulationB Y} {w : Fin U.numVertices → ℕ}
  {o' : Manifold.Orientation I' Y}

/-- If a map of manifolds is the marking of one complex in the other, read in their realisations,
then it carries the points of one triangulation to those of the other. -/
theorem toHomeomorph_eq_of_realise (h : IsRealisation P T v o d) (h' : IsRealisation Q U w o' d')
    {m : ℕ → ℕ} (hm : Marks P Q m) {ι : X → Y}
    (hι : ∀ (x : P.Space) (q : Q.Space), q.1 = markPoint m P.vertexFinset x.1 →
      realise h' q = ι (realise h x))
    (y : T.complex.stdRealization) (z : U.complex.stdRealization)
    (hyz : ∀ i j, w j = m (v i) → z.1 j = y.1 i) : U.toHomeomorph z = ι (T.toHomeomorph y) := by
  obtain ⟨x, hx⟩ := (realise h).surjective (T.toHomeomorph y)
  have hxy : ∀ i, y.1 i = x.1 (v i) := fun i => by
    rw [realise_eq h x ⟨_, FieldTheoryResults.RTDefect.mem_stdRealization_of_realisation h x⟩
      fun _ => rfl] at hx
    exact (congrFun (congrArg Subtype.val (T.toHomeomorph.injective hx)) i).symm
  obtain ⟨q, hq⟩ := hm.exists_point x
  rw [← hx, ← hι x q hq]
  refine (realise_eq h' q z ?_).symm
  have hv : ∀ i, v i ∈ P.vertexFinset := fun i => by
    have := (h.2.2.1 {i}).1 (T.singleton_mem i)
    rw [image_singleton] at this
    exact mem_vertexFinset.2 this
  have hv' : ∀ p ∈ P.vertexFinset, ∃ i, v i = p := fun p hp =>
    h.2.2.2.1 {p} (mem_vertexFinset.1 hp) (mem_singleton_self p)
  have hj : ∀ i, ∃ j, w j = m (v i) := fun i =>
    h'.2.2.2.1 _ (hm.image_mem {v i} (mem_vertexFinset.1 (hv i))) (by simp)
  choose j hj using hj
  have hji : Function.Injective j := fun a b hab => h.2.1 <|
    hm.injOn (mem_vertexFinset.1 (hv a)) (mem_vertexFinset.1 (hv b)) (by rw [← hj, ← hj, hab])
  have hz := realization_subset_stdSimplex _ z.2
  have hsum : ∑ l ∈ univ.image j, z.1 l = 1 := by
    rw [sum_image fun _ _ _ _ h => hji h, ← (realization_subset_stdSimplex _ y.2).2]
    exact sum_congr rfl fun i _ => hyz i _ (hj i)
  intro l
  by_cases hl : l ∈ univ.image j
  · obtain ⟨i, -, rfl⟩ := mem_image.1 hl
    rw [hyz i _ (hj i), hxy, hj, hq, markPoint_apply hm.injOn (hv i)]
  · have h0 : ∑ l ∈ (univ.image j)ᶜ, z.1 l = 0 := by
      have := sum_add_sum_compl (univ.image j) z.1
      rw [hsum, hz.2] at this
      linarith
    rw [(sum_eq_zero_iff_of_nonneg fun l _ => hz.1 l).1 h0 l (mem_compl.2 hl), hq,
      markPoint_eq_zero fun hl' => hl ?_]
    obtain ⟨p, hp, hpl⟩ := mem_image.1 hl'
    obtain ⟨i, rfl⟩ := hv' p hp
    exact h'.2.1 ((hj i).trans hpl) ▸ mem_image_of_mem j (mem_univ i)

end Compat

variable {D : DefectTQFT.DefectData.{u} 3}

/-- The extended surface of a defect surface with another decorated complex and triangulation. -/
def retriangulate (S : DefectSurface D) (N : DefectObj D) {T : TriangulationB S.surface.carrier}
    {v : Fin T.numVertices → ℕ} (h : IsRealisation N.complex T v S.surface.orientation 2) :
    DefectSurface D where
  toExtendedSurface := S.toExtendedSurface
  shape := N
  triangulation := T
  vertex := v
  isRealisation := h

variable {S K : DefectSurface D} {N' K' : DefectObj D} {T : TriangulationB S.surface.carrier}
  {v : Fin T.numVertices → ℕ} {T' : TriangulationB K.surface.carrier}
  {v' : Fin T'.numVertices → ℕ}

/-- The defect cobordism `M'` is `M` triangulated otherwise: a map of their manifolds, the identity
on the ends, is a piecewise linear isomorphism of their complexes. -/
def IsRetriangulation {h : IsRealisation N'.complex T v S.surface.orientation 2}
    {h' : IsRealisation K'.complex T' v' K.surface.orientation 2}
    (M' : DefectCobordism (retriangulate S N' h) (retriangulate K K' h'))
    (M : DefectCobordism S K) : Prop :=
  ∃ (φ : M'.toBordismB.carrier → M.toBordismB.carrier) (e : Iso M'.shape.complex M.shape.complex),
    (∀ y, φ (M'.toBordismB.inEnd y) = M.toBordismB.inEnd y) ∧
    (∀ y, φ (M'.toBordismB.outEnd y) = M.toBordismB.outEnd y) ∧
    ∀ x, φ (bordismSpace M' x) = bordismSpace M (e.toHomeomorph x)

/-- A retriangulation is an isomorphism along the changes of the triangulations of the ends. -/
theorem IsRetriangulation.isoAlong {h : IsRealisation N'.complex T v S.surface.orientation 2}
    {h' : IsRealisation K'.complex T' v' K.surface.orientation 2}
    {M' : DefectCobordism (retriangulate S N' h) (retriangulate K K' h')}
    {M : DefectCobordism S K} (hM : IsRetriangulation M' M)
    {f : N'.complex.Space → S.shape.complex.Space} (hf : ∀ x, realise h x = surfaceSpace S (f x))
    {f' : K'.complex.Space → K.shape.complex.Space}
    (hf' : ∀ x, realise h' x = surfaceSpace K (f' x)) :
    IsoAlong M'.shape.toPrebordism M.shape.toPrebordism f f' := by
  obtain ⟨φ, e, hin, hout, he⟩ := hM
  refine ⟨e, fun x y hy => ?_, fun x y hy => ?_⟩
  · obtain rfl : y = inPoint M' x := Subtype.ext hy
    exact congrArg Subtype.val ((bordismSpace M).injective (a₂ := inPoint M (f x)) <|
      (he _).symm.trans <| (congrArg φ (bordismSpace_inPoint M' x)).trans <| (hin _).trans <|
        (congrArg M.toBordismB.inEnd (hf x)).trans (bordismSpace_inPoint M (f x)).symm)
  · obtain rfl : y = outPoint M' x := Subtype.ext hy
    exact congrArg Subtype.val ((bordismSpace M).injective (a₂ := outPoint M (f' x)) <|
      (he _).symm.trans <| (congrArg φ (bordismSpace_outPoint M' x)).trans <| (hout _).trans <|
        (congrArg M.toBordismB.outEnd (hf' x)).trans (bordismSpace_outPoint M (f' x)).symm)

/-- **Cobordisms that differ in the triangulation alone give one morphism.** -/
theorem IsRetriangulation.toHom_eq {M' M : DefectCobordism S K}
    (h : IsRetriangulation (h := S.isRealisation) (h' := K.isRealisation) M' M) :
    M'.shape.toHom = M.shape.toHom :=
  (h.isoAlong (f := id) (fun _ => rfl) (f' := id) fun _ => rfl).toHom_eq

/-- **Subdivided defect cobordisms**: a subdivision of the complex of a defect cobordism is a
defect cobordism on the same manifold between the surfaces with their triangulations changed in the
same way. -/
theorem exists_retriangulated (M : DefectCobordism S K)
    (h : IsRealisation N'.complex T v S.surface.orientation 2)
    (h' : IsRealisation K'.complex T' v' K.surface.orientation 2)
    {f : N'.complex.Space → S.shape.complex.Space} (hf : ∀ x, realise h x = surfaceSpace S (f x))
    {f' : K'.complex.Space → K.shape.complex.Space}
    (hf' : ∀ x, realise h' x = surfaceSpace K (f' x)) (W : DefectBordism N' K')
    (e : Iso W.complex M.shape.complex) {g : ℕ → ℕ → ℝ}
    (he : ∀ x, (e.toHomeomorph x).1 = evalAt W.complex g x)
    (hi : IsAlong e W.inMap M.shape.inMap f) (ho : IsAlong e W.outMap M.shape.outMap f') :
    ∃ M' : DefectCobordism (retriangulate S N' h) (retriangulate K K' h'),
      M'.toExtendedBordismB = M.toExtendedBordismB ∧ M'.shape = W := by
  obtain ⟨U, w, hU, hUe⟩ := exists_isRealisation_of_linear M.isRealisation rfl e he
  have hin : ∀ (x : N'.complex.Space) (q : W.complex.Space),
      q.1 = markPoint W.inMap N'.complex.vertexFinset x.1 →
        realise hU q = M.toExtendedBordismB.toBordismB.inEnd (realise h x) := fun x q hq => by
    rw [hUe, hf]
    exact (congrArg (realise M.isRealisation) (Subtype.ext (hi x q hq))).trans
      (bordismSpace_inPoint M (f x))
  have hout : ∀ (x : K'.complex.Space) (q : W.complex.Space),
      q.1 = markPoint W.outMap K'.complex.vertexFinset x.1 →
        realise hU q = M.toExtendedBordismB.toBordismB.outEnd (realise h' x) := fun x q hq => by
    rw [hUe, hf']
    exact (congrArg (realise M.isRealisation) (Subtype.ext (ho x q hq))).trans
      (bordismSpace_outPoint M (f' x))
  exact ⟨{ toExtendedBordismB := M.toExtendedBordismB
           shape := W
           triangulation := U
           vertex := w
           isRealisation := hU
           in_compat := toHomeomorph_eq_of_realise h hU (marks_in W.hasEnds) hin
           out_compat := toHomeomorph_eq_of_realise h' hU (marks_out W.hasEnds) hout }, rfl, rfl⟩

/-- **Changes of triangulation are natural isomorphisms**: the cylinder on a defect surface `S`
carries defect cobordisms from a subdivision `S'` of `S` to `S` and back, inverse to each other,
which turn the defect cobordisms of `S` into the same ones triangulated from `S'`. -/
theorem exists_changeCobordisms (I : DefectCobordism S S)
    (hI : I.shape = DefectBordism.cylinder S.shape)
    (h : IsRealisation N'.complex T v S.surface.orientation 2)
    (e : Iso N'.complex S.shape.complex) {g : ℕ → ℕ → ℝ}
    (he : ∀ x, (e.toHomeomorph x).1 = evalAt N'.complex g x)
    (hS : ∀ x, realise h x = surfaceSpace S (e.toHomeomorph x)) :
    ∃ (U : DefectCobordism (retriangulate S N' h) S)
      (V : DefectCobordism S (retriangulate S N' h)),
      U.toExtendedBordismB = I.toExtendedBordismB ∧ V.toExtendedBordismB = I.toExtendedBordismB ∧
      U.shape.toHom ≫ V.shape.toHom = 𝟙 N' ∧ V.shape.toHom ≫ U.shape.toHom = 𝟙 S.shape ∧
      (∀ (K : DefectSurface D) (M : DefectCobordism S K)
        (M' : DefectCobordism (retriangulate S N' h) K),
        IsRetriangulation (h' := K.isRealisation) M' M →
          M'.shape.toHom = U.shape.toHom ≫ M.shape.toHom) ∧
      ∀ (K : DefectSurface D) (M : DefectCobordism K S)
        (M' : DefectCobordism K (retriangulate S N' h)),
        IsRetriangulation (h := K.isRealisation) M' M →
          M'.shape.toHom = M.shape.toHom ≫ V.shape.toHom := by
  obtain ⟨U₀, g₁, E₁, hE₁, hi₁, ho₁⟩ := exists_changeIn e he
  obtain ⟨V₀, g₂, E₂, hE₂, hi₂, ho₂⟩ := exists_changeOut e he
  obtain ⟨X, P, R, w, hR, hin, hout⟩ := I
  obtain rfl : P = DefectBordism.cylinder S.shape := hI
  obtain ⟨U, hU, rfl⟩ := exists_retriangulated (S := S) (K := S)
    ⟨X, DefectBordism.cylinder S.shape, R, w, hR, hin, hout⟩ h S.isRealisation hS (f' := id)
    (fun _ => rfl) U₀ E₁ hE₁ hi₁ ho₁
  obtain ⟨V, hV, rfl⟩ := exists_retriangulated (S := S) (K := S)
    ⟨X, DefectBordism.cylinder S.shape, R, w, hR, hin, hout⟩ S.isRealisation h (f := id)
    (fun _ => rfl) hS V₀ E₂ hE₂ hi₂ ho₂
  obtain ⟨h₁, h₂⟩ := toHom_change_comp e ⟨E₁, hi₁, ho₁⟩ ⟨E₂, hi₂, ho₂⟩
  have hc : ∀ K : DefectObj D, IsoAlong (DefectBordism.cylinder K).toPrebordism
      (Prebordism.cylinder K) id id := fun K =>
    .of_isoRelEnds (.refl (Prebordism.hasEnds_cylinder K))
  refine ⟨U, V, hU, hV, h₁, h₂, fun K M M' hM => ?_, fun K M M' hM => ?_⟩
  · have := toHom_comp_change e.toHomeomorph.toEquiv (.refl _)
      (hM.isoAlong hS (f' := id) fun _ => rfl) ⟨E₁, hi₁, ho₁⟩ (hc K.shape)
    exact (this.trans (Category.comp_id M'.shape.toHom)).symm
  · have := toHom_comp_change (.refl _) e
      (hM.isoAlong (f := id) (fun _ => rfl) hS) (hc K.shape) ⟨E₁, hi₁, ho₁⟩
    have h₃ : M'.shape.toHom ≫ 𝟙 N' = (M'.shape.toHom ≫ U.shape.toHom) ≫ V.shape.toHom :=
      (congrArg (M'.shape.toHom ≫ ·) h₁.symm).trans (Category.assoc _ _ _).symm
    exact (Category.comp_id M'.shape.toHom).symm.trans (h₃.trans (congrArg (· ≫ V.shape.toHom)
      (this.symm.trans (Category.id_comp M.shape.toHom))))

end FurtherTheory.RTDefect

end
