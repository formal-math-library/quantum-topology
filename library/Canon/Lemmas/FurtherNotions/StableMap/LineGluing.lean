import Canon.Lemmas.ClassicalLanglands.SixOperations.Proper.ProjectiveLinePoints
import Canon.Lemmas.FurtherNotions.StableMap.LineCharts

/-!
# Gluing a scheme over the projective line from its two charts

Two affine schemes over the affine line, with an identification of the parts where the coordinates
are invertible, are glued to a scheme over the projective line.

## Main definitions

* `FurtherNotions.StableMap.LineGluing`: the data.
* `FurtherNotions.StableMap.LineGluing.glued`: the glued scheme.
* `FurtherNotions.StableMap.LineGluing.toSpec`, `FurtherNotions.StableMap.LineGluing.toLine`: maps out of it
  to affine schemes and to the line.

## Main results

* `FurtherNotions.StableMap.LineGluing.isPullback_chart`: its charts are the parts over the charts of
  the line.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Limits MvPolynomial HomogeneousLocalization

attribute [local instance] MvPolynomial.gradedAlgebra

namespace FurtherNotions.StableMap

/-- Two algebras with a coordinate each and a common localization at them, where the coordinates are
inverse to each other. -/
structure LineGluing (k : Type u) [CommRing k] where
  /-- The functions on the two charts. -/
  A : Fin 2 → Type u
  /-- The functions on their common part. -/
  L : Type u
  [commRing : ∀ i, CommRing (A i)]
  [algebra : ∀ i, Algebra k (A i)]
  [commRingL : CommRing L]
  [algebraL : Algebra k L]
  /-- The restriction to the common part. -/
  res : ∀ i, A i →ₐ[k] L
  /-- The two coordinates. -/
  coord : ∀ i, A i
  isLocalization : ∀ i, letI := (res i).toAlgebra; IsLocalization.Away (coord i) L
  mul_eq_one : res 0 (coord 0) * res 1 (coord 1) = 1

namespace LineGluing

variable {k : Type u} [CommRing k] (D : LineGluing k)

instance (i : Fin 2) : CommRing (D.A i) := D.commRing i

instance (i : Fin 2) : Algebra k (D.A i) := D.algebra i

instance : CommRing D.L := D.commRingL

instance : Algebra k D.L := D.algebraL

/-- The inclusion of the common part in a chart. -/
abbrev incl (i : Fin 2) : Spec (.of D.L) ⟶ Spec (.of (D.A i)) :=
  Spec.map (CommRingCat.ofHom (D.res i).toRingHom)

instance (i : Fin 2) : IsOpenImmersion (D.incl i) :=
  letI := (D.res i).toRingHom.toAlgebra
  have := D.isLocalization i
  IsOpenImmersion.of_isLocalization (D.coord i)

/-- The common part is where the coordinate is invertible. -/
theorem mem_range_incl (i : Fin 2) (y : Spec (.of (D.A i))) :
    y ∈ Set.range (D.incl i) ↔ D.coord i ∉ y.asIdeal := by
  let := (D.res i).toRingHom.toAlgebra
  have := D.isLocalization i
  exact Set.ext_iff.1 (PrimeSpectrum.localization_away_comap_range D.L (D.coord i)) y

/-- The glued scheme. -/
def glued : Scheme.{u} := pushout (D.incl 0) (D.incl 1)

/-- The charts of the glued scheme. -/
def chart : ∀ i, Spec (.of (D.A i)) ⟶ D.glued
  | 0 => pushout.inl (D.incl 0) (D.incl 1)
  | 1 => pushout.inr (D.incl 0) (D.incl 1)

instance (i : Fin 2) : IsOpenImmersion (D.chart i) := by
  fin_cases i
  · exact inferInstanceAs (IsOpenImmersion (colimit.ι (span _ _) WalkingSpan.left))
  · exact inferInstanceAs (IsOpenImmersion (colimit.ι (span _ _) WalkingSpan.right))

/-- The charts agree on the common part. -/
theorem incl_chart (i j : Fin 2) : D.incl i ≫ D.chart i = D.incl j ≫ D.chart j := by
  have h : D.incl 0 ≫ D.chart 0 = D.incl 1 ≫ D.chart 1 := pushout.condition
  fin_cases i <;> fin_cases j
  exacts [rfl, h, h.symm, rfl]

/-- The charts cover the glued scheme. -/
theorem exists_chart_eq (x : D.glued) : ∃ i y, D.chart i y = x := by
  obtain ⟨i, y, rfl⟩ :=
    Scheme.IsLocallyDirected.ι_jointly_surjective (span (D.incl 0) (D.incl 1)) x
  rcases i with _ | _ | _
  · exact ⟨0, D.incl 0 y, congrArg (fun m : Spec (.of D.L) ⟶ pushout (D.incl 0) (D.incl 1) => m y)
      (colimit.w (span (D.incl 0) (D.incl 1)) WalkingSpan.Hom.fst)⟩
  · exact ⟨0, y, rfl⟩
  · exact ⟨1, y, rfl⟩

/-- Maps out of the glued scheme are determined by the charts. -/
theorem hom_ext {Y : Scheme.{u}} {f g : D.glued ⟶ Y} (h : ∀ i, D.chart i ≫ f = D.chart i ≫ g) :
    f = g :=
  pushout.hom_ext (h 0) (h 1)

/-- A chart is dense if no function vanishes on the common part. -/
theorem denseRange_chart (h : ∀ i, Function.Injective (D.res i)) (i : Fin 2) :
    DenseRange (D.chart i) := fun x => by
  obtain ⟨j, y, rfl⟩ := D.exists_chart_eq x
  have hy : y ∈ closure (Set.range (D.incl j)) :=
    (PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical _).2
      (((RingHom.injective_iff_ker_eq_bot _).1 (h j)).le.trans bot_le) y
  refine closure_mono ?_ (mem_closure_image (D.chart j).continuous.continuousAt hy)
  rintro _ ⟨_, ⟨z, rfl⟩, rfl⟩
  exact ⟨D.incl i z, congrArg (fun m : Spec (.of D.L) ⟶ D.glued => m z) (D.incl_chart i j)⟩

section Affine

variable {S : Type u} [CommRing S] [Algebra k S] (g : ∀ i, S →ₐ[k] D.A i)
  (h : (D.res 0).comp (g 0) = (D.res 1).comp (g 1))

/-- The map of the glued scheme to an affine one given by maps of the charts. -/
def toSpec : D.glued ⟶ Spec (.of S) :=
  pushout.desc (Spec.map (CommRingCat.ofHom (g 0).toRingHom))
    (Spec.map (CommRingCat.ofHom (g 1).toRingHom)) (by
      rw [← Spec.map_comp, ← Spec.map_comp]
      exact congrArg (fun f => Spec.map (CommRingCat.ofHom f.toRingHom)) h)

/-- The map to an affine scheme in a chart. -/
@[reassoc]
theorem chart_toSpec (i : Fin 2) :
    D.chart i ≫ D.toSpec g h = Spec.map (CommRingCat.ofHom (g i).toRingHom) := by
  fin_cases i
  · exact pushout.inl_desc _ _ _
  · exact pushout.inr_desc _ _ _

end Affine

/-- The map of the glued scheme to the projective line given by the coordinates. -/
def toLine : D.glued ⟶ (projectiveLine k).left :=
  pushout.desc (linePoint k (D.coord 0) ≫ projectiveLine.chart k 0)
    (linePoint k (D.coord 1) ≫ projectiveLine.chart k 1) (by
      rw [linePoint_comp_assoc, linePoint_comp_assoc]
      exact linePoint_chart_eq k D.mul_eq_one)

/-- The map to the line in a chart. -/
@[reassoc]
theorem chart_toLine (i : Fin 2) :
    D.chart i ≫ D.toLine = linePoint k (D.coord i) ≫ projectiveLine.chart k i := by
  fin_cases i
  · exact pushout.inl_desc _ _ _
  · exact pushout.inr_desc _ _ _

/-- A point of a chart of the glued scheme goes to the point of the line with the same coordinate in
the chart of the line. -/
theorem toLine_chart (i : Fin 2) (y : Spec (.of (D.A i))) : D.toLine (D.chart i y) =
    projectiveLine.chart k i (linePoint k (D.coord i) y) :=
  congrArg (fun m : Spec (.of (D.A i)) ⟶ _ => m y) (D.chart_toLine i)

/-- A point of a chart lies over the other chart of the line if its coordinate does not vanish. -/
theorem toLine_chart_mem_iff (i : Fin 2) (y : Spec (.of (D.A i))) :
    D.toLine (D.chart i y) ∈ (projectiveLine.chart k (i + 1)).opensRange ↔
      y ∈ Set.range (D.incl i) := by
  rw [toLine_chart, chart_mem_opensRange_iff, mem_range_incl]
  change aeval (R := k) (fun _ : Fin 1 => D.coord i) (X 0) ∉ y.asIdeal ↔ _
  rw [aeval_X]

/-- A chart of the glued scheme is the part over a chart of the line. -/
theorem preimage_opensRange (i : Fin 2) :
    D.toLine ⁻¹ᵁ (projectiveLine.chart k i).opensRange = (D.chart i).opensRange := by
  ext x
  refine ⟨fun hx => ?_, ?_⟩
  · obtain ⟨j, y, rfl⟩ := D.exists_chart_eq x
    obtain rfl | rfl : j = i ∨ i = j + 1 := by fin_cases i <;> fin_cases j <;> simp
    · exact ⟨y, rfl⟩
    · obtain ⟨z, rfl⟩ := (D.toLine_chart_mem_iff j y).1 hx
      exact ⟨D.incl (j + 1) z,
        congrArg (fun m : Spec (.of D.L) ⟶ D.glued => m z) (D.incl_chart (j + 1) j)⟩
  · rintro ⟨y, rfl⟩
    change D.toLine (D.chart i y) ∈ (projectiveLine.chart k i).opensRange
    rw [toLine_chart]
    exact ⟨_, rfl⟩

/-- **The charts of the glued scheme are the parts over the charts of the line.** -/
theorem isPullback_chart (i : Fin 2) :
    IsPullback (linePoint k (D.coord i)) (D.chart i) (projectiveLine.chart k i) D.toLine :=
  IsOpenImmersion.isPullback _ _ _ _ (D.chart_toLine i) (D.preimage_opensRange i)

section Map

variable {D} {D' : LineGluing k} (a : ∀ i, D.A i →ₐ[k] D'.A i) (l : D.L →ₐ[k] D'.L)
  (h : ∀ i, (D'.res i).comp (a i) = l.comp (D.res i))

include h in
/-- Maps of the charts that agree with a map of the overlaps give maps to the glued scheme which
agree there. -/
theorem incl_map_chart (i : Fin 2) :
    D'.incl i ≫ Spec.map (CommRingCat.ofHom (a i).toRingHom) ≫ D.chart i =
      Spec.map (CommRingCat.ofHom l.toRingHom) ≫ D.incl i ≫ D.chart i := by
  have key : D'.incl i ≫ Spec.map (CommRingCat.ofHom (a i).toRingHom) =
      Spec.map (CommRingCat.ofHom l.toRingHom) ≫ D.incl i := by
    rw [← Spec.map_comp, ← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (congrArg AlgHom.toRingHom (h i)))
  rw [← Category.assoc, key, Category.assoc]

/-- The map of glued schemes given by maps of the charts. -/
def chartMap : D'.glued ⟶ D.glued :=
  pushout.desc (Spec.map (CommRingCat.ofHom (a 0).toRingHom) ≫ D.chart 0)
    (Spec.map (CommRingCat.ofHom (a 1).toRingHom) ≫ D.chart 1)
    ((incl_map_chart a l h 0).trans ((congrArg _ (D.incl_chart 0 1)).trans
      (incl_map_chart a l h 1).symm))

/-- The map of glued schemes in a chart. -/
@[reassoc]
theorem chart_chartMap (i : Fin 2) :
    D'.chart i ≫ chartMap a l h = Spec.map (CommRingCat.ofHom (a i).toRingHom) ≫ D.chart i := by
  fin_cases i
  · exact pushout.inl_desc _ _ _
  · exact pushout.inr_desc _ _ _

/-- A map that respects the coordinates is a map over the line. -/
theorem chartMap_toLine (ha : ∀ i, a i (D.coord i) = D'.coord i) :
    chartMap a l h ≫ D.toLine = D'.toLine :=
  D'.hom_ext fun i => by
    rw [chart_chartMap_assoc, chart_toLine, chart_toLine, linePoint_comp_assoc, ha]

end Map

/-- A property that is local on the target holds for the map to the line if it holds in charts. -/
theorem toLine_of_linePoint (P : MorphismProperty Scheme.{u}) [IsZariskiLocalAtTarget P]
    (h : ∀ i, P (linePoint k (D.coord i))) : P D.toLine := by
  refine IsZariskiLocalAtTarget.of_iSup_eq_top _ (projectiveLine.iSup_opensRange_chart k)
    fun i => ?_
  let U := (projectiveLine.chart k i).opensRange
  have hU : (D.toLine ∣_ U ≫ (projectiveLine.chart k i).isoOpensRange.inv) ≫
      projectiveLine.chart k i = (D.toLine ⁻¹ᵁ U).ι ≫ D.toLine := by
    rw [Category.assoc, Scheme.Hom.isoOpensRange_inv_comp, morphismRestrict_ι]
  refine IsZariskiLocalAtTarget.of_isPullback (.of_right (h₁₁ := (D.isPullback_chart i).lift _ _ hU)
    ?_ (IsPullback.lift_fst ..) (D.isPullback_chart i).flip) (h i)
  rw [IsPullback.lift_snd, Scheme.Hom.isoOpensRange_inv_comp]
  exact (isPullback_morphismRestrict D.toLine U).flip

end LineGluing

end FurtherNotions.StableMap
