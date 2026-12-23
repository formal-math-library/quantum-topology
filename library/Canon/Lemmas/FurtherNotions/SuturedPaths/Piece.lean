/-
The systems of a balanced diagram and of a capping of it on the part of the surface inside the cap.
-/
import Canon.Lemmas.FloerApplications.Based.Sutured.Capping
import Canon.Lemmas.FloerApplications.Signs.Triangle.Matching
import Canon.Lemmas.FloerApplications.Sutured.EmbeddingPullback
import Canon.Lemmas.FloerApplications.Sutured.OpenPiece
import Canon.Lemmas.FloerApplications.Transfer.Capping
import Canon.Lemmas.Sutured.Orientations.JoiningPaths

/-!
# One symmetric product inside both

The part of the surface of a balanced diagram inside a capping has a symmetric product that is an
open piece both of that of the diagram and of that of the closed surface.  The paths of data that
are the complex structure outside, restricted to it, are tamed and joined.  So a system of the
diagram and one of the capped diagram restrict to it, where they differ by a character of the
classes (Juhász, *Holomorphic discs and sutured manifolds*, p.17).

## Main definitions and results

* `FurtherNotions.SuturedPaths.Piece.paths`: the paths of the data on the part.
* `FurtherNotions.SuturedPaths.Piece.ofDiagram`, `FurtherNotions.SuturedPaths.Piece.ofCapped`: the
  restricted systems.
* `FurtherNotions.SuturedPaths.Piece.exists_character`: their ratio.
-/

open scoped Manifold ContDiff Topology
open Set Function TopologicalSpace HeegaardFloer HeegaardFloer.ModuliTransport FloerAnalysis
  FloerAnalysis.Orientation Sutured SymmetricProductSpace
open FarFloer FarFloer.Based FarFloer.Sutured

noncomputable section

namespace FurtherNotions.SuturedPaths.Piece

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {D : BalancedDiagram γ} [Nonempty D.Surface] {K : Set D.Surface}
  (C : D.Capping K)

/-- The part of the surface inside the capping. -/
abbrev part : Opens D.Surface :=
  ⟨C.map.source, C.map.open_source⟩

omit [Nonempty D.Surface] in
/-- A diagram with circles has a point inside. -/
theorem nonempty_part (h : 0 < D.size) : Nonempty (part C) :=
  ⟨⟨D.lower ⟨0, h⟩ 1, C.lower_mem_source _ (mem_range_self _)⟩⟩

omit [Nonempty D.Surface] in
/-- The lower circles lie inside. -/
theorem lower_mem (k : Fin D.size) (z : Circle) : D.lower k z ∈ part C :=
  C.lower_mem_source k (mem_range_self z)

omit [Nonempty D.Surface] in
/-- The upper circles lie inside. -/
theorem upper_mem (k : Fin D.size) (z : Circle) : D.upper k z ∈ part C :=
  C.upper_mem_source k (mem_range_self z)

variable [Nonempty (part C)]

/-- The tuples of points of the part. -/
abbrev Space : Type :=
  SymmetricProductSpace (part C) D.size

/-- The lower torus in it. -/
abbrev lowerTorus : Set (Space C) :=
  torus (range ∘ pieceCurves (lower_mem C))

/-- The upper torus in it. -/
abbrev upperTorus : Set (Space C) :=
  torus (range ∘ pieceCurves (upper_mem C))

/-- Its tuples in the diagram. -/
abbrev toDiagram : OpenPartialHomeomorph (Space C) D.SymProduct :=
  piecePoints (part C) D.size

/-- Its tuples in the closed surface. -/
abbrev toCapped : OpenPartialHomeomorph (Space C) (SymmetricProductSpace C.Closed D.size) :=
  (toDiagram C).trans (Stab.mapPoints D.size C.map)

omit [Nonempty D.Surface] in
/-- The tuples are carried into the domain of the capping. -/
theorem toDiagram_mem_source (x : Space C) :
    toDiagram C x ∈ (Stab.mapPoints D.size C.map).source := fun a ha => by
  replace ha : a ∈ points (SymmetricProductSpace.map (Subtype.val : part C → D.Surface) x) := ha
  rw [points_map, Multiset.mem_map] at ha
  obtain ⟨p, -, rfl⟩ := ha
  exact p.2

omit [Nonempty D.Surface] in
/-- The map into the closed surface is defined everywhere. -/
theorem toCapped_source : (toCapped C).source = univ :=
  eq_univ_of_forall fun x => ⟨fun _ _ => mem_univ _, toDiagram_mem_source C x⟩

/-- Both maps are smooth both ways. -/
theorem toCapped_smooth :
    ContMDiffOn 𝓘(ℝ, Fin D.size → ℂ) 𝓘(ℝ, Fin D.size → ℂ) ∞ (toCapped C) (toCapped C).source ∧
      ContMDiffOn 𝓘(ℝ, Fin D.size → ℂ) 𝓘(ℝ, Fin D.size → ℂ) ∞ (toCapped C).symm
        (toCapped C).target := by
  obtain ⟨he, hes⟩ := C.contMDiffOn_omega
  obtain ⟨h₁, h₁', -, -⟩ := piecePoints_smooth (part C) (d := D.size)
  exact ⟨(Stab.contMDiffOn_mapPoints_real he hes).comp (h₁.mono inter_subset_left) fun x hx => hx.2,
    h₁'.comp ((Stab.contMDiffOn_mapPoints_symm_real he hes).mono inter_subset_left)
      fun x hx => hx.2⟩

/-- The diffeomorphism onto the piece of the diagram. -/
def diagramDiffeo :=
  targetDiffeo (toDiagram C) (piecePoints_source (part C)) (piecePoints_smooth (part C)).1
    (piecePoints_smooth (part C)).2.1

/-- The diffeomorphism onto the piece of the closed surface. -/
def cappedDiffeo :=
  targetDiffeo (toCapped C) (toCapped_source C) (toCapped_smooth C).1 (toCapped_smooth C).2

/-- The lower torus is the trace of that of the diagram. -/
theorem image_lowerTorus_diagram :
    diagramDiffeo C '' lowerTorus C = Subtype.val ⁻¹' torus (range ∘ D.lower) :=
  image_torus_piecePoints (lower_mem C) (diagramDiffeo C).toEquiv fun _ => rfl

/-- The upper torus is the trace of that of the diagram. -/
theorem image_upperTorus_diagram :
    diagramDiffeo C '' upperTorus C = Subtype.val ⁻¹' torus (range ∘ D.upper) :=
  image_torus_piecePoints (upper_mem C) (diagramDiffeo C).toEquiv fun _ => rfl

/-- The lower torus is the trace of that of the closed surface. -/
theorem image_lowerTorus_capped :
    cappedDiffeo C '' lowerTorus C = Subtype.val ⁻¹' torus (range ∘ C.lower) := by
  ext y
  obtain ⟨x, rfl⟩ := (cappedDiffeo C).surjective y
  refine Iff.trans ((cappedDiffeo C).toEquiv.injective.mem_set_image) ?_
  exact ((mem_torus_piecePoints_iff (lower_mem C) x).symm.trans
    (Transfer.mapPoints_mem_torus_iff C (toDiagram_mem_source C x)).1.symm)

/-- The upper torus is the trace of that of the closed surface. -/
theorem image_upperTorus_capped :
    cappedDiffeo C '' upperTorus C = Subtype.val ⁻¹' torus (range ∘ C.upper) := by
  ext y
  obtain ⟨x, rfl⟩ := (cappedDiffeo C).surjective y
  refine Iff.trans ((cappedDiffeo C).toEquiv.injective.mem_set_image) ?_
  exact ((mem_torus_piecePoints_iff (upper_mem C) x).symm.trans
    (Transfer.mapPoints_mem_torus_iff C (toDiagram_mem_source C x)).2.symm)

/-- A path of the diagram on the part. -/
def restrict (J : EndomorphismPath 𝓘(ℝ, Fin D.size → ℂ) D.SymProduct) :
    EndomorphismPath 𝓘(ℝ, Fin D.size → ℂ) (Space C) :=
  Stab.pushPath (toDiagram C).symm (complexStructurePath _) J

/-- A path on the part, continued by `i` to the diagram. -/
def extend (J₀ : EndomorphismPath 𝓘(ℝ, Fin D.size → ℂ) (Space C)) :
    EndomorphismPath 𝓘(ℝ, Fin D.size → ℂ) D.SymProduct :=
  Stab.pushPath (toDiagram C) (complexStructurePath _) J₀

/-- A path on the part, continued by `i` to the closed surface. -/
def extendCapped (J₀ : EndomorphismPath 𝓘(ℝ, Fin D.size → ℂ) (Space C)) :
    EndomorphismPath 𝓘(ℝ, Fin D.size → ℂ) (SymmetricProductSpace C.Closed D.size) :=
  C.pushPath (extend C J₀)

/-- The map into the diagram is differentiable both ways. -/
theorem toDiagram_mdifferentiable :
    (toDiagram C).MDifferentiable 𝓘(ℝ, Fin D.size → ℂ) 𝓘(ℝ, Fin D.size → ℂ) :=
  ⟨(piecePoints_smooth (part C)).1.mdifferentiableOn (by simp),
    (piecePoints_smooth (part C)).2.1.mdifferentiableOn (by simp)⟩

/-- A restricted path intertwines with the path. -/
theorem intertwinesOn_restrict (J : EndomorphismPath 𝓘(ℝ, Fin D.size → ℂ) D.SymProduct) :
    Transfer.IntertwinesOn (toDiagram C) (restrict C J) J :=
  (Transfer.intertwinesOn_pushPath (toDiagram_mdifferentiable C).symm _).symm
    (toDiagram_mdifferentiable C).symm

/-- The restricted paths are almost complex. -/
theorem isAlmostComplexPath_restrict {J : EndomorphismPath 𝓘(ℝ, Fin D.size → ℂ) D.SymProduct}
    (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin D.size → ℂ) J) :
    IsAlmostComplexPath 𝓘(ℝ, Fin D.size → ℂ) (restrict C J) :=
  Stab.isAlmostComplexPath_pushPath (Φ := (toDiagram C).symm) (piecePoints_smooth (part C)).2.1
    (piecePoints_smooth (part C)).1 ComplexStructurePath.isAlmostComplexPath_smul_I isOpen_empty
    (fun _ => .inl fun _ _ => mem_univ _) hJ
    fun _ _ _ h => h.elim

variable (T : SurfaceFloerData (range ∘ D.lower) (range ∘ D.upper))

/-- The paths of the data on the part. -/
def paths : Set (EndomorphismPath 𝓘(ℝ, Fin D.size → ℂ) (Space C)) :=
  restrict C '' T.paths

variable {T}

/-- Restricting is continuous on the paths of the data. -/
theorem continuousOn_restrict : ContinuousOn (restrict C) T.paths :=
  Sutured.continuousOn_pushPath (toDiagram C).symm isOpen_empty
    (fun _ => .inl fun _ _ => mem_univ _)
    (fun _ hJ => hJ.1.1.1) (fun _ _ _ _ _ h => h.elim)
    (piecePoints_smooth (part C)).2.1
    (piecePoints_smooth (part C)).1

/-- The restricted paths are tamed. -/
theorem isTamedPath_of_mem {J₀ : EndomorphismPath 𝓘(ℝ, Fin D.size → ℂ) (Space C)}
    (hJ₀ : J₀ ∈ paths C T) : IsTamedPath (lowerTorus C) (upperTorus C) J₀ := by
  obtain ⟨J, hJ, rfl⟩ := hJ₀
  obtain ⟨hd, hd', hc, -⟩ := piecePoints_smooth (part C) (d := D.size)
  exact Sutured.isTamedPath_of_intertwines (toDiagram C) hc
    (fun x hx => (mem_torus_piecePoints_iff (lower_mem C) x).2 hx)
    (fun x hx => (mem_torus_piecePoints_iff (upper_mem C) x).2 hx) (intertwinesOn_restrict C J)
    (isAlmostComplexPath_restrict C hJ.1.1.1) (SurfaceFloerData.isTamedPath hJ)
    (piecePoints_source (part C)) hd hd'

/-- Two restricted paths are joined. -/
theorem exists_joiningPath : ∀ J₀ ∈ paths C T, ∀ J₁ ∈ paths C T,
    ∃ L : ℝ → EndomorphismPath 𝓘(ℝ, Fin D.size → ℂ) (Space C),
      (∀ τ ∈ Icc (0 : ℝ) 1, L τ ∈ paths C T) ∧ ContinuousOn L (Icc 0 1) ∧ L 0 = J₀ ∧ L 1 = J₁ := by
  rintro _ ⟨J, hJ, rfl⟩ _ ⟨J', hJ', rfl⟩
  obtain ⟨L, hL, hLc, h0, h1⟩ := SurfaceFloerData.exists_joiningPath hJ hJ'
  exact ⟨fun τ => restrict C (L τ), fun τ hτ => mem_image_of_mem _ (hL τ hτ),
    (continuousOn_restrict C).comp hLc hL, congrArg _ h0, congrArg _ h1⟩

variable (T) in
/-- The complex structure is a restricted path. -/
theorem exists_path_eq_I : ∃ J₀ ∈ paths C T, ∀ (s : ℝ) (q : Space C) (v : Fin D.size → ℂ),
    J₀ s q v = (Complex.I • v : Fin D.size → ℂ) := by
  obtain ⟨J, hJ, hi⟩ := T.exists_path_eq_I
  exact ⟨_, mem_image_of_mem _ hJ, fun s q v => Stab.pushPath_apply_of_eq_I
    (Φ := (toDiagram C).symm) (piecePoints_smooth (part C)).2.2.2
    (toDiagram_mdifferentiable C).symm (fun _ w => hi s _ w) v⟩

section Outside

variable (hV : ∀ x : D.SymProduct, (∃ a ∈ points x, a ∉ K) → x ∈ T.nearDiagonal)

include hV

omit [Nonempty (part C)] in
/-- Where a tuple has a point outside the compact set, a path of the data is `i`. -/
theorem eq_I_of_notMem {J : EndomorphismPath 𝓘(ℝ, Fin D.size → ℂ) D.SymProduct}
    (hJ : J ∈ T.paths) {x : D.SymProduct} (hx : ∃ a ∈ points x, a ∉ K) (s : ℝ) :
    J s x = complexStructurePath D.SymProduct s x := by
  rw [hJ.2 s]
  refine ContinuousLinearMap.ext fun v => ?_
  exact hJ.1.1.2.1 _ (projIcc 0 1 zero_le_one s).2 x (hV x hx) v

/-- **A path of the data is the continuation of its restriction.** -/
theorem extend_restrict {J : EndomorphismPath 𝓘(ℝ, Fin D.size → ℂ) D.SymProduct}
    (hJ : J ∈ T.paths) : extend C (restrict C J) = J := by
  funext s y
  by_cases hy : y ∈ (toDiagram C).target
  · exact Stab.pushPath_symm_pushPath (Φ := (toDiagram C).symm)
      (toDiagram_mdifferentiable C).symm (complexStructurePath _) s hy
  · rw [extend, Stab.pushPath_of_notMem hy, eq_I_of_notMem hV hJ ?_ s]
    rw [piecePoints_target] at hy
    simp only [mem_ofPred_eq, not_forall] at hy
    obtain ⟨a, ha, hau⟩ := hy
    exact ⟨a, ha, fun h => hau (C.subset_source h)⟩

/-- The continuations are the paths of the data. -/
theorem mapsTo_extend : MapsTo (extend C) (paths C T) T.paths := by
  rintro _ ⟨J, hJ, rfl⟩
  rwa [extend_restrict C hV hJ]

/-- The continuation intertwines with the restricted path. -/
theorem intertwinesOn_extend {J₀ : EndomorphismPath 𝓘(ℝ, Fin D.size → ℂ) (Space C)}
    (hJ₀ : J₀ ∈ paths C T) : Transfer.IntertwinesOn (toDiagram C) J₀ (extend C J₀) := by
  obtain ⟨J, hJ, rfl⟩ := hJ₀
  rw [extend_restrict C hV hJ]
  exact intertwinesOn_restrict C J

/-- The continuation to the closed surface intertwines with the restricted path. -/
theorem intertwinesOn_extendCapped {J₀ : EndomorphismPath 𝓘(ℝ, Fin D.size → ℂ) (Space C)}
    (hJ₀ : J₀ ∈ paths C T) : Transfer.IntertwinesOn (toCapped C) J₀ (extendCapped C J₀) := by
  intro s x hx v
  have h₁ : MDifferentiableAt 𝓘(ℝ, Fin D.size → ℂ) 𝓘(ℝ, Fin D.size → ℂ) (toDiagram C) x :=
    (toDiagram_mdifferentiable C).mdifferentiableAt hx.1
  have h₂ : MDifferentiableAt 𝓘(ℝ, Fin D.size → ℂ) 𝓘(ℝ, Fin D.size → ℂ)
      (Stab.mapPoints D.size C.map) (toDiagram C x) :=
    C.mapPoints_smooth.1.mdifferentiableAt (toDiagram_mem_source C x)
  have hc : ∀ w : Fin D.size → ℂ,
      mfderiv 𝓘(ℝ, Fin D.size → ℂ) 𝓘(ℝ, Fin D.size → ℂ) (toCapped C) x w =
        mfderiv 𝓘(ℝ, Fin D.size → ℂ) 𝓘(ℝ, Fin D.size → ℂ) (Stab.mapPoints D.size C.map)
          (toDiagram C x)
        (mfderiv 𝓘(ℝ, Fin D.size → ℂ) 𝓘(ℝ, Fin D.size → ℂ) (toDiagram C) x w) := fun w =>
    DFunLike.congr_fun (mfderiv_comp x h₂ h₁) w
  refine (hc _).trans ((congrArg _ (intertwinesOn_extend C hV hJ₀ s x hx.1 v)).trans ?_)
  exact (Stab.mfderiv_apply_pushPath C.mapPoints_smooth.1 s (toDiagram_mem_source C x) _).trans
    (congrArg _ (hc v).symm)

/-- The continuations on the open piece of the diagram. -/
theorem intertwines_diagram : ∀ J₀ ∈ paths C T, Intertwines (diagramDiffeo C) J₀
    (restrictPath _ (extend C J₀)) := fun _ hJ₀ =>
  intertwines_targetDiffeo _ _ _ _ (intertwinesOn_extend C hV hJ₀)

/-- The continuations on the open piece of the closed surface. -/
theorem intertwines_capped : ∀ J₀ ∈ paths C T, Intertwines (cappedDiffeo C) J₀
    (restrictPath _ (extendCapped C J₀)) := fun _ hJ₀ =>
  intertwines_targetDiffeo _ _ _ _ (intertwinesOn_extendCapped C hV hJ₀)

variable (hK : IsCompact K)
include hK

/-- Continuing is continuous. -/
theorem continuousOn_extend : ContinuousOn (extend C) (paths C T) := by
  refine Sutured.continuousOn_pushPath (toDiagram C) (Stab.isOpen_setOf_exists_notMem hK)
    (fun y => or_iff_not_imp_left.2 fun hy => ?_)
    (by rintro _ ⟨J, hJ, rfl⟩
        exact isAlmostComplexPath_restrict C hJ.1.1.1) ?_
    (piecePoints_smooth (part C)).1 (piecePoints_smooth (part C)).2.1
  · rw [piecePoints_target] at hy
    simp only [mem_ofPred_eq, not_forall] at hy
    obtain ⟨a, ha, hau⟩ := hy
    exact ⟨a, ha, fun h => hau (C.subset_source h)⟩
  · rintro _ ⟨J, hJ, rfl⟩ s - y hy
    rw [show Stab.pushPath (toDiagram C) _ (restrict C J) = J from extend_restrict C hV hJ]
    exact eq_I_of_notMem hV hJ hy s

omit [Nonempty (part C)] in
/-- Carrying paths to the closed surface is continuous. -/
theorem continuousOn_pushPath_capping : ContinuousOn C.pushPath T.paths := by
  obtain ⟨he, hes⟩ := C.contMDiffOn_omega
  refine Sutured.continuousOn_pushPath (Stab.mapPoints D.size C.map)
    (c := complexStructurePath _)
    (Stab.isOpen_setOf_exists_notMem (hK.image_of_continuousOn
      (C.map.continuousOn.mono C.subset_source)))
    (fun y => or_iff_not_imp_right.2 fun hy a ha => ?_)
    (fun _ hJ => hJ.1.1.1)
    (fun J hJ s hs y hy => ?_) (Stab.contMDiffOn_mapPoints_real he hes)
    (Stab.contMDiffOn_mapPoints_symm_real he hes)
  · obtain ⟨b, hb, rfl⟩ : a ∈ C.map '' K := by
      by_contra h
      exact hy ⟨a, ha, h⟩
    exact C.map.map_source (C.subset_source hb)
  · refine ContinuousLinearMap.ext fun v => ?_
    obtain ⟨a, ha, haK⟩ := hy
    exact C.pushPath_of_mem hV (hJ.1.1.2.1 s hs) (Or.inr fun h => haK (h a ha)) v

/-- Continuing to the closed surface is continuous. -/
theorem continuousOn_extendCapped : ContinuousOn (extendCapped C) (paths C T) :=
  (continuousOn_pushPath_capping C hV hK).comp (continuousOn_extend C hV hK)
    (mapsTo_extend C hV)

/-- The continuations to the closed surface are almost complex. -/
theorem isAlmostComplexPath_extendCapped (h : 0 < D.size) :
    ∀ J₀ ∈ paths C T, IsAlmostComplexPath 𝓘(ℝ, Fin D.size → ℂ) (extendCapped C J₀) := by
  rintro _ ⟨J, hJ, rfl⟩
  rw [extendCapped, extend_restrict C hV hJ]
  obtain ⟨A, hA, -⟩ := exists_cappedData C hK hV h
  exact (hA ⟨J, hJ⟩).1

end Outside

variable (hV : ∀ x : D.SymProduct, (∃ a ∈ points x, a ∉ K) → x ∈ T.nearDiagonal)
  (hK : IsCompact K)
  {𝒥' : Set (EndomorphismPath 𝓘(ℝ, Fin D.size → ℂ) (SymmetricProductSpace C.Closed D.size))}
  (hcap : MapsTo C.pushPath T.paths 𝒥') (h : 0 < D.size)

/-- A system of the diagram on the part. -/
def ofDiagram (or : T.Orientations) :
    CoherentOrientation (paths C T) (lowerTorus C) (upperTorus C) :=
  embeddingOrientation (image_lowerTorus_diagram C) (image_upperTorus_diagram C)
    (mapsTo_extend C hV) (continuousOn_extend C hV hK)
    (fun _ hJ₀ => (mapsTo_extend C hV hJ₀).1.1.1)
    (intertwines_diagram C hV) or

/-- A system of the capped diagram on the part. -/
def ofCapped (o' : CoherentOrientation 𝒥' (torus (range ∘ C.lower)) (torus (range ∘ C.upper))) :
    CoherentOrientation (paths C T) (lowerTorus C) (upperTorus C) :=
  embeddingOrientation (image_lowerTorus_capped C) (image_upperTorus_capped C)
    (hcap.comp (mapsTo_extend C hV)) (continuousOn_extendCapped C hV hK)
    (isAlmostComplexPath_extendCapped C hV hK h) (intertwines_capped C hV) o'

/-- **The ratio character on the part**: a sign of the classes that multiplies under
juxtaposition and depends only on the domain, and is the ratio of the two systems. -/
theorem exists_character (or : T.Orientations)
    (o' : CoherentOrientation 𝒥' (torus (range ∘ C.lower)) (torus (range ∘ C.upper))) :
    ∃ χ : ∀ ⦃x y : ↥(lowerTorus C ∩ upperTorus C)⦄,
        WhitneyClass (lowerTorus C) (upperTorus C) (x : Space C) y → ℤˣ,
      (∀ ⦃x y : ↥(lowerTorus C ∩ upperTorus C)⦄
        (φ : WhitneyClass (lowerTorus C) (upperTorus C) (x : Space C) y),
        HasSignRatio (ofCapped C hV hK hcap h o') (ofDiagram C hV hK or) φ (χ φ)) ∧
      (∀ ⦃x y z : ↥(lowerTorus C ∩ upperTorus C)⦄
        (φ : WhitneyClass (lowerTorus C) (upperTorus C) (x : Space C) y)
        (φ' : WhitneyClass (lowerTorus C) (upperTorus C) (y : Space C) z),
        χ (x := x) (y := z) (juxtapose φ φ') = χ φ * χ φ') ∧
      ∀ ⦃x y : ↥(lowerTorus C ∩ upperTorus C)⦄
        (φ φ' : WhitneyClass (lowerTorus C) (upperTorus C) (x : Space C) y) (f f' : part C → ℤ),
        IsDomain (range ∘ pieceCurves (lower_mem C)) (range ∘ pieceCurves (upper_mem C)) φ f →
        IsDomain (range ∘ pieceCurves (lower_mem C)) (range ∘ pieceCurves (upper_mem C)) φ' f' →
        EqOn f f' (offCurves (range ∘ pieceCurves (lower_mem C))
          (range ∘ pieceCurves (upper_mem C))) → χ φ = χ φ' := by
  have : NeZero D.size := ⟨h.ne'⟩
  obtain ⟨Ji, hJi, hi⟩ := exists_path_eq_I C T
  obtain ⟨χ, hχ, hmul, hconst⟩ := Signs.exists_ratio_character
    (isCurveFamily_pieceCurves (lower_mem C) D.isCurveFamily_lower)
    (isCurveFamily_pieceCurves (upper_mem C) D.isCurveFamily_upper)
    (crosses_pieceCurves (lower_mem C) (upper_mem C) D.transverse)
    (contMDiff_pieceCurves (lower_mem C)
      fun k => (D.lower_isSmoothEmbedding k).contMDiff.comp contMDiff_circleExp)
    (contMDiff_pieceCurves (upper_mem C)
      fun k => (D.upper_isSmoothEmbedding k).contMDiff.comp contMDiff_circleExp)
    (fun _ hJ => isTamedPath_of_mem C hJ) (exists_joiningPath C) hJi hi
    (ofCapped C hV hK hcap h o') (ofDiagram C hV hK or)
  refine ⟨χ, hχ, hmul, fun x y φ φ' f f' hf hf' heq => ?_⟩
  obtain ⟨ψ, hψe, hψ⟩ := Signs.exists_inverse x.2 y.2 φ'
  have h1 : χ (x := x) (y := y) φ' * χ (x := y) (y := x) ψ = 1 := by
    rw [← hmul, hψe]
    exact Signs.character_refl hmul x
  have h2 : χ (x := x) (y := y) φ * χ (x := y) (y := x) ψ = 1 := by
    rw [← hmul]
    exact hconst x _ _ 0 (isDomain_juxtapose x.2 y.2 x.2 hf (hψ f' hf')) fun p hp => by
      simp [heq hp]
  exact mul_right_cancel (h2.trans h1.symm)

end FurtherNotions.SuturedPaths.Piece
