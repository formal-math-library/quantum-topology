import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Thom.Parts
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.DecompositionStack
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.Frames

/-!
# Decompositions into lines and frames

The quotient stack of a web where all strands have the colour one is locally the stack of the
decompositions of the strands of the original web into lines. If we add a vertex at every edge, we
get the pairs of two decompositions.

## Main definitions

* `WebsterWilliamson.Web.toDecompositions W k`: the decomposition.
* `WebsterWilliamson.Web.framedToDecompositions W k`: the second decomposition, over the first one.
* `WebsterWilliamson.Web.frameTranslation W k`: the maps agree with those of the second lines.

## Main results

* `WebsterWilliamson.Web.isLocalEquivalence_toDecompositions`,
  `WebsterWilliamson.Web.isLocalEquivalence_framedToDecompositions`
-/

open CategoryTheory Matrix

noncomputable section

namespace WebsterWilliamson

open QuotientStack

namespace Web

variable {N : ℕ} {W : Web N} {k : Type} [CommRing k]

/-- A map to the stack of the decompositions is a local equivalence, if it is fully faithful and its
image consists of the decompositions that are conjugate to that into the lines of the standard
basis. -/
theorem isLocalEquivalence_of_exists [Finite W.Edge] {T X : QuotientStack k}
    {ψ : QuotientStack.Map T (W.stack k)} {α : QuotientStack.Map X (W.decompositions ψ)}
    (h₁ : ∀ {A : Type} [CommRing A] [Algebra k A] (x y : X.Points A)
      (h : (W.decompositions ψ).Group A), h • α.onPoints x = α.onPoints y →
        ∃! g : X.Group A, g • x = y ∧ α.onGroup A g = h)
    (h₂ : ∀ {A : Type} [CommRing A] [Algebra k A] (x : X.Points A) (e : W.Edge),
      ∃ g : blockSubgroup (W.edge e) A, g • LineDecomposition.coordinate _ _ = (α.onPoints x).2 e)
    (h₃ : ∀ {A : Type} [CommRing A] [Algebra k A] (y : (W.decompositions ψ).Points A),
      (∀ e, ∃ g : blockSubgroup (W.edge e) A, g • LineDecomposition.coordinate _ _ = y.2 e) →
        ∃ (x : X.Points A) (h : (W.decompositions ψ).Group A), h • α.onPoints x = y) :
    α.IsLocalEquivalence where
  existsUnique := h₁
  exists_lift {A} _ _ I hI y x h hxy := h₃ y fun e ↦ by
    obtain ⟨g, hg⟩ := h₂ x e
    refine LineDecomposition.exists_smul_eq_of_map_eq hI (g := W.group _ (ψ.onGroup _ h) e * g) ?_
    rw [mul_smul, hg]
    exact congr(($hxy).2 e)
  exists_etale {A} _ _ y 𝔭 := by
    obtain ⟨y, d⟩ : T.Points A × ∀ e, LineDecomposition (W.edge e) A := y
    have := Fintype.ofFinite W.Edge
    choose w hw using fun e ↦ (d e).exists_det_frame_notMem 𝔭.asIdeal
    let a := ∏ e, ((d e).frame (w e)).det
    let B := Localization.Away a
    obtain ⟨x, h, hx⟩ := h₃ ((mapPoint (IsScalarTower.toAlgHom k A B) y,
      fun e ↦ (d e).map (algebraMap A B)) : T.Points B × _) fun e ↦
        LineDecomposition.exists_smul_eq (w := (w e).map (algebraMap A B)) (by
          rw [← LineDecomposition.map_frame, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
          exact isUnit_of_dvd_unit (map_dvd _ (Finset.dvd_prod_of_mem
            (fun e ↦ ((d e).frame (w e)).det) (Finset.mem_univ e)))
              (IsLocalization.Away.algebraMap_isUnit a))
    refine ⟨B, _, inferInstance, inferInstance, inferInstance, x, h, .of_isLocalizationAway a, ?_,
      hx⟩
    rw [PrimeSpectrum.localization_away_comap_range B a]
    exact fun h ↦ ((𝔭.2.prod_mem_iff).1 h).elim fun e he ↦ hw e he.2

theorem onGroup_fromFlags_smul_coordinate {A : Type} [CommRing A] [Algebra k A]
    (g : (W.flags.stack k).Group A) (e : W.Edge) :
    W.group A ((W.fromFlags.map k).onGroup A g) e • LineDecomposition.coordinate (W.edge e) A =
      .coordinate _ _ :=
  LineDecomposition.smul_coordinate_eq_iff.2 (W.flags.group A g e).2

/-- The matrices that preserve the lines of the standard basis have the colour one. -/
theorem exists_onGroup_fromFlags_eq {A : Type} [CommRing A] [Algebra k A] {g : (W.stack k).Group A}
    (hg : ∀ e, W.group A g e • LineDecomposition.coordinate (W.edge e) A = .coordinate _ _) :
    ∃ t, (W.fromFlags.map k).onGroup A t = g :=
  ⟨(W.flags.group A).symm fun e ↦
    ⟨(W.group A g e).1, LineDecomposition.smul_coordinate_eq_iff.1 (hg e)⟩, rfl⟩

variable (W k) in
theorem onGroup_fromFlags_injective {A : Type} [CommRing A] [Algebra k A] :
    Function.Injective ((W.fromFlags.map k).onGroup A) := fun _ _ h ↦
  (W.flags.group A).injective (funext fun e ↦ Subtype.ext congr((W.group A $h e).1))

variable (W k) in
/-- The decompositions into lines of a web where all strands have the colour one. -/
def toDecompositions :
    QuotientStack.Map (W.flags.stack k) (W.decompositions (.id (W.stack k))) where
  onGroup := (W.fromFlags.map k).onGroup
  onPoints x := ((W.fromFlags.map k).onPoints x, fun _ ↦ .coordinate _ _)
  onGroup_mapGroup _ _ := rfl
  onPoints_mapPoint f _ := Prod.ext rfl (funext fun _ ↦
    (LineDecomposition.map_coordinate f.toRingHom).symm)
  onPoints_smul g x := Prod.ext ((W.fromFlags.map k).onPoints_smul g x) (funext fun e ↦
    (onGroup_fromFlags_smul_coordinate g e).symm)

variable (W k) in
theorem isLocalEquivalence_toDecompositions [Finite W.Edge] :
    (W.toDecompositions k).IsLocalEquivalence := by
  refine isLocalEquivalence_of_exists (fun {A} _ _ x y h hxy ↦ ?_) (fun _ _ ↦ ⟨1, one_smul _ _⟩)
    fun {A} _ _ y h ↦ ?_
  · obtain ⟨g, rfl⟩ := exists_onGroup_fromFlags_eq (W := W) (g := h) fun e ↦ congr(($hxy).2 e)
    exact ⟨g, ⟨congr(($hxy).1), rfl⟩, fun g' hg' ↦ W.onGroup_fromFlags_injective k hg'.2⟩
  · obtain ⟨y, d⟩ : (W.stack k).Points A × ∀ e, LineDecomposition (W.edge e) A := y
    choose g hg using h
    let g' : (W.stack k).Group A := (W.group A).symm g
    exact ⟨W.toFlagsPoint k A (g'⁻¹ • y), g', Prod.ext (smul_inv_smul g' y) (funext hg)⟩

variable (W k) in
/-- The second decomposition into lines, over the first one. -/
def framedToDecompositions : QuotientStack.Map (W.framed.flags.stack k)
    (W.decompositions ((Map.id (W.stack k)).comp (W.fromFlags.map k))) where
  onGroup := (W.firstLines.map k).onGroup
  onPoints {A} _ _ z := ((W.firstLines.map k).onPoints z,
    fun e ↦ W.group A (frame z) e • LineDecomposition.coordinate (W.edge e) A)
  onGroup_mapGroup _ _ := rfl
  onPoints_mapPoint f _ := Prod.ext rfl (funext fun _ ↦
    ((LineDecomposition.map_smul f.toRingHom _ _).trans
      (congrArg (_ • ·) (LineDecomposition.map_coordinate f.toRingHom))).symm)
  onPoints_smul {A} _ _ t z := Prod.ext ((W.firstLines.map k).onPoints_smul t z) (funext fun e ↦ by
    let g := W.group A ((W.fromFlags.map k).onGroup A ((W.firstLines.map k).onGroup A t)) e
    let h := W.group A ((W.fromFlags.map k).onGroup A (W.secondGroup k A t)) e
    have hh : h • LineDecomposition.coordinate (W.edge e) A = .coordinate _ _ :=
      onGroup_fromFlags_smul_coordinate _ e
    change (g * W.group A (frame z) e * h⁻¹) • LineDecomposition.coordinate (W.edge e) A =
      g • W.group A (frame z) e • LineDecomposition.coordinate (W.edge e) A
    rw [mul_smul, mul_smul, inv_smul_eq_iff.2 hh.symm])

theorem onPoints_framedPoint {A : Type} [CommRing A] [Algebra k A] (x : (W.stack k).Points A)
    (g : (W.stack k).Group A) :
    (W.firstLines.map k).onPoints (framedPoint x g) = W.toFlagsPoint k A (g • x) := rfl

theorem framed_ext {A : Type} [CommRing A] [Algebra k A] {z z' : (W.framed.flags.stack k).Points A}
    (h : (W.firstLines.map k).onPoints z = (W.firstLines.map k).onPoints z')
    (h' : frame z = frame z') : z = z' := by
  rw [← W.framedPoint_secondPoint z, ← W.framedPoint_secondPoint z', secondPoint, h, h',
    ← secondPoint]

theorem framedGroup_ext {A : Type} [CommRing A] [Algebra k A]
    {t t' : (W.framed.flags.stack k).Group A}
    (h : (W.firstLines.map k).onGroup A t = (W.firstLines.map k).onGroup A t')
    (h' : W.secondGroup k A t = W.secondGroup k A t') : t = t' :=
  (W.framed.flags.group A).injective (funext (Sum.rec (congrFun (congrArg (W.flags.group A) h))
    (congrFun (congrArg (W.flags.group A) h'))))

variable (W k) in
theorem isLocalEquivalence_framedToDecompositions [Finite W.Edge] :
    (W.framedToDecompositions k).IsLocalEquivalence := by
  refine isLocalEquivalence_of_exists (fun {A} _ _ z z' h hz ↦ ?_)
    (fun {A} _ _ z e ↦ ⟨W.group A (frame z) e, rfl⟩) fun {A} _ _ y h ↦ ?_
  · let t : (W.flags.stack k).Group A := h
    obtain ⟨u, hu⟩ : ∃ u, (W.fromFlags.map k).onGroup A t = u := ⟨_, rfl⟩
    obtain ⟨s, hs⟩ := exists_onGroup_fromFlags_eq (W := W)
      (g := (frame z')⁻¹ * u * frame z) fun e ↦ by
        let c := LineDecomposition.coordinate (W.edge e) A
        have h₁ : W.group A u e • W.group A (frame z) e • c = W.group A (frame z') e • c := by
            rw [← hu]
            exact congr(($hz).2 e)
        change ((W.group A (frame z') e)⁻¹ * W.group A u e * W.group A (frame z) e) • _ = _
        rw [mul_smul, mul_smul, h₁, inv_smul_smul]
    let g : (W.framed.flags.stack k).Group A :=
      (W.framed.flags.group A).symm (Sum.rec (W.flags.group A t) (W.flags.group A s))
    have h₁ : (W.firstLines.map k).onGroup A g = t := rfl
    have h₂ : W.secondGroup k A g = s := rfl
    clear_value g
    refine ⟨g, ⟨framed_ext ?_ ?_, h₁⟩, fun g' hg' ↦ framedGroup_ext (hg'.2.trans h₁.symm) ?_⟩
    · rw [Map.onPoints_smul, h₁]
      exact congr(($hz).1)
    · rw [frame_smul, h₁, h₂, hs, hu, mul_inv_eq_iff_eq_mul, mul_assoc, mul_inv_cancel_left]
    · refine W.onGroup_fromFlags_injective k ?_
      have h₃ := W.frame_smul g' z
      rw [hg'.1, show (W.firstLines.map k).onGroup A g' = t from hg'.2, hu, eq_mul_inv_iff_mul_eq,
        ← eq_inv_mul_iff_mul_eq] at h₃
      rw [h₃, h₂, hs, mul_assoc]
  · obtain ⟨y, d⟩ : (W.flags.stack k).Points A × ∀ e, LineDecomposition (W.edge e) A := y
    choose g hg using h
    let g' : (W.stack k).Group A := (W.group A).symm g
    let y' := (W.fromFlags.map k).onPoints y
    refine ⟨framedPoint (g'⁻¹ • y') g', 1, (one_smul _ _).trans (Prod.ext ?_ (funext hg))⟩
    refine (onPoints_framedPoint _ _).trans ?_
    rw [smul_inv_smul]
    rfl

variable (W k) in
/-- The new matrices relate the second decomposition, as a point over the second lines and over the
first ones. -/
def frameTranslation : ((W.toDecompositions k).comp (W.secondLines k)).Translation
    ((W.decompositionsMap (.id (W.stack k)) (W.fromFlags.map k)).comp
      (W.framedToDecompositions k)) where
  elem z := frame z
  elem_mapPoint := W.frame_mapPoint
  elem_smul_onPoints z := Prod.ext (smul_inv_smul (frame z)
    ((W.fromFlags.map k).onPoints ((W.firstLines.map k).onPoints z))) rfl
  elem_smul {A} _ _ t z := by
    change frame (t • z) * (W.fromFlags.map k).onGroup A (W.secondGroup k A t) =
      (W.fromFlags.map k).onGroup A ((W.firstLines.map k).onGroup A t) * frame z
    rw [frame_smul, inv_mul_cancel_right]

end Web

end WebsterWilliamson
