/-
The curve of a nodal Riemann surface.
-/
import Canon.Lemmas.GromovWitten.PointSurface.AlgebraMaps
import Canon.Lemmas.GromovWitten.PointSurface.LineCoordinate
import Canon.Lemmas.GromovWitten.PointSurface.RegularValues
import Canon.Lemmas.FurtherNotions.StableMap.GluedCohomology
import Canon.Lemmas.FurtherNotions.WeightFiltration.ComplexVariety.Scheme.Morphisms
import Canon.Lemmas.StatementNotions.ChernForm.RegularFunctions
import Canon.Lemmas.StatementNotions.GromovWitten.EtaleCharts

/-!
# The curve of a nodal Riemann surface

A meromorphic function with zeros at the nodes gives a finite map of a nodal Riemann surface to the
projective line.  The regular functions over the two charts of the line are glued to a proper curve,
whose complex points are those of the surface.

## Main definitions

* `GromovWitten.LineCoordinate.curve`: the curve.
* `GromovWitten.LineCoordinate.point`: its complex points.

## Main results

* `GromovWitten.LineCoordinate.isPointSurface`: the surface is that of the complex points.
-/

open CategoryTheory AlgebraicGeometry Function Set StableMappingClass.Moduli FurtherNotions.StableMap
open AlgebraicGeometry.Scheme.ValuedPoints (evalOrZero)
open StatementNotions.SchemePoints
open scoped Manifold Topology

noncomputable section

namespace GromovWitten

variable {n : ℕ} {N : NodalCurve n}

namespace LineCoordinate

variable (c : LineCoordinate N)

/-- The curve that is glued from the two parts of a nodal Riemann surface. -/
def curve : Over (Spec (CommRingCat.of ℂ)) :=
  Over.mk (c.gluing.toLine ≫ (projectiveLine ℂ).hom)

/-- The curve is proper. -/
instance : IsProper c.curve.hom :=
  have := c.isFinite_toLine
  inferInstanceAs (IsProper (c.gluing.toLine ≫ (projectiveLine ℂ).hom))

/-- The charts of the curve. -/
abbrev chart (i : Fin 2) : Spec (.of (c.gluing.A i)) ⟶ c.curve.left :=
  c.gluing.chart i

instance (i : Fin 2) : IsOpenImmersion (c.chart i) :=
  inferInstanceAs (IsOpenImmersion (c.gluing.chart i))

/-- The curve is reduced: its regular functions are functions. -/
instance : IsReduced c.curve.left := by
  refine StatementNotions.GromovWitten.isReduced_of_forall_flat fun x => ?_
  obtain ⟨i, y, rfl⟩ := c.gluing.exists_chart_eq x
  have : _root_.IsReduced (c.gluing.A i) := isReduced_of_injective
    (regularFunctions N (c.part i)).val Subtype.val_injective
  exact ⟨_, c.chart i, inferInstance, inferInstance, y, rfl⟩

/-- The structure map of the curve in a chart. -/
@[reassoc]
theorem chart_hom (i : Fin 2) : c.chart i ≫ c.curve.hom =
    Spec.map (CommRingCat.ofHom (algebraMap ℂ (c.gluing.A i))) :=
  c.gluing.chart_toLine_hom i

/-- The value at a point of a part. -/
def evalPart {i : Fin 2} (x : c.part i) : c.gluing.A i →ₐ[ℂ] ℂ :=
  evalRegular x

/-- The point of the curve at a point of a part. -/
def partPoint {i : Fin 2} (x : c.part i) : analyticPoints c.curve :=
  ⟨Spec.map (CommRingCat.ofHom (c.evalPart x).toRingHom) ≫ c.chart i, by
    rw [Category.assoc, chart_hom, ← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (c.evalPart x).comp_algebraMap)⟩

/-- The point of the curve does not depend on the part. -/
theorem partPoint_eq {i j : Fin 2} {x : N.carrier} (hi : x ∈ c.part i) (hj : x ∈ c.part j) :
    c.partPoint ⟨x, hi⟩ = c.partPoint ⟨x, hj⟩ := by
  by_cases hij : i = j
  · subst hij
    rfl
  have hx : x ∈ ⋂ k, c.part k := mem_iInter.2 fun k => by
    obtain rfl | rfl : k = i ∨ k = j := by omega
    exacts [hi, hj]
  let e : c.gluing.L →ₐ[ℂ] ℂ := evalRegular ⟨x, hx⟩
  refine toHom_injective ?_
  have key {k} (hk : x ∈ c.part k) : toHom (c.partPoint ⟨x, hk⟩) =
      Spec.map (CommRingCat.ofHom e.toRingHom) ≫ c.gluing.incl k ≫ c.gluing.chart k := by
    rw [← Category.assoc, ← Spec.map_comp]
    rfl
  rw [key hi, key hj, c.gluing.incl_chart i j]

/-- Every point lies in a part. -/
theorem exists_mem_part (x : N.carrier) : ∃ i, x ∈ c.part i :=
  or_iff_not_imp_right.2 (fun h => (c.order_pos_iff (i := 0).2 h).le) |>.elim (⟨0, ·⟩) (⟨1, ·⟩)

/-- The points of the curve. -/
def point (x : N.carrier) : analyticPoints c.curve :=
  c.partPoint ⟨x, (c.exists_mem_part x).choose_spec⟩

/-- The point of the curve at a point of a given part. -/
theorem point_eq {i : Fin 2} {x : N.carrier} (h : x ∈ c.part i) :
    c.point x = c.partPoint ⟨x, h⟩ :=
  c.partPoint_eq _ _

/-- The charts are the points of the parts. -/
theorem point_mem_pointsIn_chart_iff {i : Fin 2} {x : N.carrier} :
    c.point x ∈ pointsIn (c.chart i ''ᵁ ⊤) ↔ x ∈ c.part i := by
  have key {j} (h : x ∈ c.part j) : basePoint (c.point x) =
      c.chart j (Spec.map (CommRingCat.ofHom (c.evalPart ⟨x, h⟩).toRingHom) default) := by
    rw [c.point_eq h]
    rfl
  rw [mem_pointsIn_iff, Scheme.Hom.image_top_eq_opensRange]
  refine ⟨fun h => ?_, fun h => ⟨_, (key h).symm⟩⟩
  obtain ⟨j, hj⟩ := c.exists_mem_part x
  obtain rfl | rfl : j = i ∨ i = j + 1 := by fin_cases i <;> fin_cases j <;> simp
  · exact hj
  rw [key hj] at h
  have h1 := (c.gluing.mem_range_incl j _).1 <| (c.gluing.toLine_chart_mem_iff j _).1 <|
    (c.gluing.preimage_opensRange (j + 1)).ge h
  exact mem_iInter.1 ((c.mem_iInter_part_iff hj).2 h1) _

/-- The regular functions on a part are those on the chart. -/
def chartSection (i : Fin 2) : c.gluing.A i ≃+* Γ(c.curve.left, c.chart i ''ᵁ ⊤) :=
  ((Scheme.ΓSpecIso (.of (c.gluing.A i))).symm ≪≫
    ((c.chart i).appIso ⊤).symm).commRingCatIsoToRingEquiv

/-- The value of a regular function at a point of the curve. -/
theorem evalHom_chartSection {i : Fin 2} (F : c.gluing.A i) (x : c.part i)
    (h : c.point x ∈ pointsIn (c.chart i ''ᵁ ⊤)) :
    evalHom (c.point x) h (c.chartSection i F) = c.evalPart x F := by
  have e : toHom (c.point x) =
      Spec.map (CommRingCat.ofHom (c.evalPart x).toRingHom) ≫ c.chart i := by
    rw [c.point_eq x.2]
    rfl
  have key : ((c.chart i).appIso ⊤).inv ≫ (toHom (c.point x)).appLE _ ⊤ (le_preimage h) =
      (Spec.map (CommRingCat.ofHom (c.evalPart x).toRingHom)).appTop := by
    simp only [e]
    rw [← Scheme.Hom.appLE_comp_appLE _ _ _ ⊤ _ (by simp) le_top, ← Category.assoc,
      Scheme.Hom.appIso_inv_appLE]
    exact (Scheme.Hom.map_appLE _ _ _).trans (Scheme.Hom.appLE_eq_app _)
  change ((((Scheme.ΓSpecIso _).inv ≫ ((c.chart i).appIso ⊤).inv) ≫
    (toHom (c.point x)).appLE _ ⊤ (le_preimage h) ≫ (Scheme.ΓSpecIso (.of ℂ)).hom).hom F) = _
  rw [Category.assoc, reassoc_of% key, Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc]
  rfl

/-- Every point of the curve comes from the surface. -/
theorem point_surjective : Surjective c.point := fun p => by
  obtain ⟨i, y, hy⟩ := c.gluing.exists_chart_eq (basePoint p)
  have hp : range (toHom p) ⊆ range (c.chart i) := by
    rintro _ ⟨z, rfl⟩
    rw [show z = default from @Subsingleton.elim (PrimeSpectrum ℂ) _ z _]
    exact ⟨y, hy⟩
  let φ := Spec.preimage (IsOpenImmersion.lift (c.chart i) (toHom p) hp)
  have hφ : Spec.map φ ≫ c.chart i = toHom p := by
    rw [Spec.map_preimage, IsOpenImmersion.lift_fac]
  have h : CommRingCat.ofHom (algebraMap ℂ (c.gluing.A i)) ≫ φ = 𝟙 _ := Spec.map_injective <| by
    rw [Spec.map_comp, ← chart_hom, ← Category.assoc, hφ, toHom_comp, Spec.map_id]
  obtain ⟨x, hx⟩ := c.exists_eq_evalRegular
    { φ.hom with commutes' := fun z => congrArg (fun m => m.hom z) h }
  refine ⟨x, toHom_injective ?_⟩
  rw [c.point_eq x.2, ← hφ]
  exact congrArg (fun f => Spec.map f ≫ c.chart i)
    (CommRingCat.hom_ext (congrArg AlgHom.toRingHom hx).symm)

/-- Two points of the surface are one point of the curve if they are the branches of a node. -/
theorem point_eq_iff {x y : N.carrier} :
    c.point x = c.point y ↔ x = y ∨ s(x, y) ∈ N.nodePairs := by
  have key {i} (hx : x ∈ c.part i) (hy : y ∈ c.part i) :
      c.point x = c.point y ↔ x = y ∨ s(x, y) ∈ N.nodePairs := by
    have h : c.evalPart ⟨x, hx⟩ = c.evalPart ⟨y, hy⟩ ↔ x = y ∨ s(x, y) ∈ N.nodePairs :=
      c.evalRegular_eq_iff.trans (or_congr_left Subtype.mk_eq_mk)
    rw [c.point_eq hx, c.point_eq hy, ← h]
    refine ⟨fun e => ?_, fun e => toHom_injective ?_⟩
    · have h1 := Spec.map_injective ((cancel_mono (c.chart i)).1 (congrArg toHom e))
      exact AlgHom.ext fun F =>
        congrArg (fun f : CommRingCat.of (c.gluing.A i) ⟶ .of ℂ => f.hom F) h1
    · exact congrArg (fun f : c.gluing.A i →ₐ[ℂ] ℂ =>
        Spec.map (CommRingCat.ofHom f.toRingHom) ≫ c.chart i) e
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨i, hx⟩ := c.exists_mem_part x
    exact (key hx (c.point_mem_pointsIn_chart_iff.1 (h ▸ c.point_mem_pointsIn_chart_iff.2 hx))).1 h
  · obtain rfl | h' := h
    · rfl
    · obtain ⟨hx, hy⟩ := mem_branchSet_of_mem_nodePairs h'
      exact (key (i := 0) (c.order_pos hx).le (c.order_pos hy).le).2 (.inr h')

/-- A regular function that does not vanish at a point has isolated zeros on its component. -/
theorem eventually_ne_zero {i : Fin 2} (b : regularFunctions N (c.part i)) {x : c.part i}
    (hb : b.1 x ≠ 0) {z : N.carrier} (hz : z ∈ connectedComponent x.1) :
    ∀ᶠ y in 𝓝 z, y ≠ z → ∃ h : y ∈ c.part i, b.1 ⟨y, h⟩ ≠ 0 := by
  obtain ⟨b, ⟨b', hb', hd⟩, _⟩ := b
  have h1 : RiemannSurface.order (c.coord i) z ≠ ⊤ := fun h => by
    have h1 := c.order_add z
    fin_cases i
    exacts [WithTop.top_ne_zero ((congrArg (· + _) h).symm.trans h1),
      WithTop.top_ne_zero ((add_top _).symm.trans ((congrArg (_ + ·) h).symm.trans h1))]
  have h2 : RiemannSurface.order b' z ≠ ⊤ := fun h => by
    have h3 := order_eq_top_of_mem_connectedComponent hb' h
      (y := x.1) (by rw [← connectedComponent_eq hz]; exact mem_connectedComponent)
    have h4 := (hb'.order_pos_iff (hd x).1).1 (h3 ▸ WithTop.coe_lt_top 0)
    exact hb ((hd x).2.symm.trans h4)
  filter_upwards [eventually_order_eq_zero (c.meromorphicOn i) h1,
    eventually_order_eq_zero hb' h2] with y hy hy' hyz
  refine ⟨(hy hyz).ge, fun h0 => ?_⟩
  have := (hb'.order_pos_iff (hd ⟨y, (hy hyz).ge⟩).1).2 ((hd _).2.trans h0)
  exact this.ne' (hy' hyz)

/-- Near a point a regular function on the curve is a fraction of regular functions on a part. -/
theorem exists_evalOrZero_eq_div {V : c.curve.left.Opens} (s : Γ(c.curve.left, V)) {x : N.carrier}
    (hx : c.point x ∈ pointsIn V) : ∃ (i : Fin 2) (h : x ∈ c.part i)
      (a b : regularFunctions N (c.part i)), b.1 ⟨x, h⟩ ≠ 0 ∧ ∀ y (hy : y ∈ c.part i),
        b.1 ⟨y, hy⟩ ≠ 0 → c.point y ∈ pointsIn V ∧
          evalOrZero s (c.point y) = a.1 ⟨y, hy⟩ / b.1 ⟨y, hy⟩ := by
  obtain ⟨i, h⟩ := c.exists_mem_part x
  have hU : IsAffineOpen (c.chart i ''ᵁ ⊤) := (isAffineOpen_top _).image_of_isOpenImmersion _
  obtain ⟨a, b, hb, hab⟩ := StatementNotions.exists_eq_div hU s
    (c.point_mem_pointsIn_chart_iff.2 h) hx
  obtain ⟨a, rfl⟩ := (c.chartSection i).surjective a
  obtain ⟨b, rfl⟩ := (c.chartSection i).surjective b
  have hv (F : c.gluing.A i) {y} (hy : y ∈ c.part i) := c.evalHom_chartSection F ⟨y, hy⟩
    (c.point_mem_pointsIn_chart_iff.2 hy)
  refine ⟨i, h, a, b, (hv b h).symm.trans_ne hb, fun y hy hyb => ?_⟩
  obtain ⟨h1, h2⟩ := hab (c.point y) (c.point_mem_pointsIn_chart_iff.2 hy) ((hv b hy).trans_ne hyb)
  exact ⟨h1, (StatementNotions.evalOrZero_of_mem _ h1).trans (h2.trans
    (congrArg₂ (· / ·) (hv a hy) (hv b hy)))⟩

/-- The regular functions on the curve are meromorphic functions on the surface. -/
theorem exists_function {V : c.curve.left.Opens} (s : Γ(c.curve.left, V)) : ∃ F : N.carrier → ℂ,
    RiemannSurface.MeromorphicOn F univ ∧ ∀ x, c.point x ∈ pointsIn V →
      MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) F x ∧ F x = evalOrZero s (c.point x) := by
  have key {x : N.carrier} (hx : c.point x ∈ pointsIn V) : ∃ G H : N.carrier → ℂ,
      RiemannSurface.MeromorphicOn G univ ∧ RiemannSurface.MeromorphicOn H univ ∧
      MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) G x ∧ MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) H x ∧ H x ≠ 0 ∧
      evalOrZero s (c.point x) = G x / H x ∧
      ∀ z ∈ connectedComponent x, ∀ᶠ y in 𝓝 z, y ≠ z → evalOrZero s (c.point y) = G y / H y := by
    obtain ⟨i, hi, ⟨a, ⟨a', ha', had⟩, _⟩, ⟨b, ⟨b', hb', hbd⟩, hbn⟩, hb, hab⟩ :=
      c.exists_evalOrZero_eq_div s hx
    have e {y} (hy : y ∈ c.part i) (h0 : b ⟨y, hy⟩ ≠ 0) :
        evalOrZero s (c.point y) = a' y / b' y := by
      rw [(hab y hy h0).2, (had ⟨y, hy⟩).2, (hbd ⟨y, hy⟩).2]
    refine ⟨a', b', ha', hb', (had ⟨x, hi⟩).1, (hbd ⟨x, hi⟩).1, (hbd ⟨x, hi⟩).2.trans_ne hb,
      e hi hb, fun z hz => ?_⟩
    filter_upwards [c.eventually_ne_zero ⟨b, ⟨b', hb', hbd⟩, hbn⟩ hb hz] with y hy hyz
    obtain ⟨hyi, h0⟩ := hy hyz
    exact e hyi h0
  refine ⟨fun x => evalOrZero s (c.point x), fun z _ => ?_, fun x hx => ⟨?_, rfl⟩⟩
  · by_cases h : ∃ x, z ∈ connectedComponent x ∧ c.point x ∈ pointsIn V
    · obtain ⟨x, hz, hx⟩ := h
      obtain ⟨G, H, hG, hH, -, -, -, -, h⟩ := key hx
      refine MeromorphicAt.congr ((hG z trivial).div (hH z trivial)) ?_
      filter_upwards [(tendsto_chartAt_symm_punctured z).eventually
        (eventually_nhdsWithin_iff.2 (h z hz))] with w hw using hw.symm
    · have := ChartedSpace.locallyConnectedSpace ℂ N.carrier
      refine MeromorphicAt.congr (MeromorphicAt.const 0 _) ?_
      filter_upwards [(tendsto_chartAt_symm_punctured z).eventually (mem_nhdsWithin_of_mem_nhds
        (isOpen_connectedComponent.mem_nhds (mem_connectedComponent (x := z))))] with w hw
      have : evalOrZero s (c.point ((chartAt ℂ z).symm w)) = 0 := dif_neg fun h' =>
        h ⟨_, connectedComponent_eq hw ▸ mem_connectedComponent, h'⟩
      exact this.symm
  · obtain ⟨G, H, hG, hH, hGd, hHd, hx0, hx, h⟩ := key hx
    refine (hGd.div hHd hx0).congr_of_eventuallyEq ?_
    filter_upwards [h x mem_connectedComponent] with y hy
    by_cases hyx : y = x
    exacts [hyx ▸ hx, hy hyx]

/-- A function on the surface that is holomorphic over an open set and agrees at the nodes is a
regular function on the curve. -/
theorem exists_section {V : c.curve.left.Opens} {F : N.carrier → ℂ}
    (hF : RiemannSurface.MeromorphicOn F univ)
    (hd : ∀ x, c.point x ∈ pointsIn V → MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) F x)
    (hn : ∀ x y, c.point x ∈ pointsIn V → c.point x = c.point y → F x = F y) :
    ∃ s : Γ(c.curve.left, V), ∀ x, c.point x ∈ pointsIn V → F x = evalOrZero s (c.point x) := by
  let z (p : analyticPoints c.curve) : ℂ := F (surjInv c.point_surjective p)
  have hz {x} (hx : c.point x ∈ pointsIn V) : z (c.point x) = F x :=
    (hn x _ hx (surjInv_eq c.point_surjective _).symm).symm
  obtain ⟨s, hs⟩ := FurtherNotions.ComplexVariety.exists_eq_evalHom (U := V) (z := z) fun p hp => by
    obtain ⟨x, rfl⟩ := c.point_surjective p
    obtain ⟨i, hx⟩ := c.exists_mem_part x
    have hU : IsAffineOpen (c.chart i ''ᵁ ⊤) := (isAffineOpen_top _).image_of_isOpenImmersion _
    have hxU := c.point_mem_pointsIn_chart_iff.2 hx
    obtain ⟨g, hgV, hg⟩ := hU.exists_basicOpen_le (V := V) ⟨basePoint (c.point x),
      mem_pointsIn_iff.1 hp⟩ (mem_pointsIn_iff.1 hxU)
    obtain ⟨f, rfl⟩ := (c.chartSection i).surjective g
    have hv (G : c.gluing.A i) {y} (hy : y ∈ c.part i) := c.evalHom_chartSection G ⟨y, hy⟩
      (c.point_mem_pointsIn_chart_iff.2 hy)
    have hf {y} (hy : y ∈ c.part i) :
        c.point y ∈ pointsIn (c.curve.left.basicOpen (c.chartSection i f)) ↔
          c.evalPart ⟨y, hy⟩ f ≠ 0 :=
      (mem_pointsIn_basicOpen hU _ _ (c.point_mem_pointsIn_chart_iff.2 hy)).trans
        (hv f hy).congr_left.not
    -- the function is a fraction of regular functions on the part
    let W := c.point ⁻¹' pointsIn (c.curve.left.basicOpen (c.chartSection i f))
    have hW : W ⊆ c.part i := fun y hy =>
      c.point_mem_pointsIn_chart_iff.1 (pointsIn_mono (c.curve.left.basicOpen_le _) hy)
    let F' : regularFunctions N W := ⟨fun y => F y, ⟨F, hF, fun y =>
      ⟨hd y (pointsIn_mono hgV y.2), rfl⟩⟩, fun x y h =>
        hn x y (pointsIn_mono hgV x.2) (c.point_eq_iff.2 (.inr h))⟩
    let := (restrictRegular hW).toAlgebra
    have := isLocalization_restrictRegular hW f fun y => hf y.2
    obtain ⟨k, a, hk⟩ : ∃ (k : ℕ) (a : c.gluing.A i), F' * restrictRegular hW f ^ k =
      restrictRegular hW a := IsLocalization.Away.surj (R := regularFunctions N (c.part i)) f F'
    have := hU.isLocalization_basicOpen (c.chartSection i f)
    let D := Γ(c.curve.left, c.curve.left.basicOpen (c.chartSection i f))
    obtain ⟨v, hv1⟩ := (IsLocalization.Away.algebraMap_isUnit (S := D)
      (c.chartSection i f)).exists_right_inv
    refine ⟨_, algebraMap _ D (c.chartSection i a) * v ^ k, mem_pointsIn_iff.2 hg, fun q hq => ?_⟩
    obtain ⟨y, rfl⟩ := c.point_surjective q
    have hres (G : c.gluing.A i) : evalHom _ hq (algebraMap _ D (c.chartSection i G)) =
        c.evalPart ⟨y, hW hq⟩ G :=
      (evalHom_res (c.curve.left.basicOpen_le _) _ hq _).trans (hv G (hW hq))
    have hk' : F y * c.evalPart ⟨y, hW hq⟩ f ^ k = c.evalPart ⟨y, hW hq⟩ a :=
      congrFun (congrArg Subtype.val hk) ⟨y, hq⟩
    have h1 := congrArg (evalHom _ hq) hv1
    rw [map_mul, map_one, hres] at h1
    rw [hz (pointsIn_mono hgV hq), map_mul, map_pow, hres, ← hk', mul_assoc, ← mul_pow, h1, one_pow,
      mul_one]
  exact ⟨s, fun x hx =>
    ((StatementNotions.evalOrZero_of_mem _ hx).trans ((hs _ hx).trans (hz hx))).symm⟩

/-- **The surface of the complex points of the glued curve.** -/
theorem isPointSurface : IsPointSurface N c.point where
  surjective := c.point_surjective
  apply_eq_iff := c.point_eq_iff
  exists_function := c.exists_function
  exists_section := c.exists_section

end LineCoordinate

end GromovWitten
