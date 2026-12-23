/-
Two circles in the solid torus and the disc with two holes times the circle.
-/
import Canon.Bordism.Ends
import Canon.Lemmas.Bordism.CircleChart
import Canon.Lemmas.Bordism.PlanarElementary
import Canon.Lemmas.FloerAnalysis.Stab.RegionCharts
import Canon.Lemmas.Manifold.SmoothDomain
import Canon.Published2.SolidTori.OpenFamily

/-!
# The exterior of two circles in the solid torus

In the solid torus `D² × S¹` lie the circles over the points `-1/4` and `1/4` of the disc.  Open
solid tori around them are parametrised so that their unit discs have radius `1/12`.  What is left
when these are removed is the disc with two holes times the circle.

## Main definitions and results

* `Published2.TubeExterior.HoledTorus.tubes`: the solid tori around the two circles.
* `Published2.TubeExterior.HoledTorus.inclusion`: the disc with two holes times the circle as a
  subset of the solid torus, the complement of the open tubes (`range_inclusion`).
* `Published2.TubeExterior.HoledTorus.tori`: its incoming end as two standard tori.
-/

open BordismB Metric Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Published2.TubeExterior.HoledTorus

/-- The solid torus `D² × S¹`, from the empty surface to the torus. -/
def solidTorus : BordismB (ClosedOrientedManifold.empty 2) flatTorus :=
  (CircleChart.empty.bordism CircleChart.flat planarDisc).toBordismB

/-- The solid torus as a product. -/
def solidProd : solidTorus.carrier ≃ₘ^∞⟮𝓡∂ 3, (𝓡∂ 2).prod (𝓡 1)⟯ planarDisc.carrier × Circle :=
  CircleBordism.toProd planarDisc

/-- The disc with two holes times the circle, from two tori to the torus. -/
def holedTorus : BordismB (flatTorus.sum flatTorus) flatTorus :=
  ((CircleChart.flat.sum CircleChart.flat).bordism CircleChart.flat planarPants).toBordismB

/-- The disc with two holes times the circle as a product. -/
def holedProd : holedTorus.carrier ≃ₘ^∞⟮𝓡∂ 3, (𝓡∂ 2).prod (𝓡 1)⟯ planarPants.carrier × Circle :=
  CircleBordism.toProd planarPants

/-- The disc is a smooth domain of the plane. -/
theorem isSmoothDomain_disc : Manifold.IsSmoothDomain (𝓡∂ 2) planarDiscVal :=
  ⟨injective_planarDiscVal, contMDiff_planarDiscVal, contMDiffAt_of_planarDiscVal_comp⟩

/-- The point of the disc at a complex number of norm at most one. -/
def point (w : ℂ) (hw : ‖w‖ ≤ 1) : planarDisc.carrier :=
  (range_planarDiscVal.superset (mem_closedBall_zero_iff.2 hw)).choose

theorem val_point (w : ℂ) (hw : ‖w‖ ≤ 1) : planarDiscVal (point w hw) = w :=
  (range_planarDiscVal.superset (mem_closedBall_zero_iff.2 hw)).choose_spec

/-- The centres of the two holes. -/
def centre (i : Fin 2) : ℂ := ![-1 / 4, 1 / 4] i

theorem norm_centre (i : Fin 2) : ‖centre i‖ = 1 / 4 := by
  fin_cases i <;> simp [centre]

theorem norm_centre_sub {i j : Fin 2} (hij : i ≠ j) : ‖centre i - centre j‖ = 1 / 2 := by
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | (simp [centre]; norm_num)

theorem sqrt_two_div_lt : √2 / 12 < 1 / 6 := by
  nlinarith [Real.sqrt_nonneg 2, Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]

theorem sqrt_two_div_pos : 0 < √2 / 12 := by positivity

/-- The plane as a disc round the centre of a hole. -/
def inflate (i : Fin 2) : OpenPartialHomeomorph ℂ ℂ :=
  OpenPartialHomeomorph.univBall (centre i) (√2 / 12)

theorem mem_source_inflate (i : Fin 2) (w : ℂ) : w ∈ (inflate i).source :=
  (OpenPartialHomeomorph.univBall_source _ _).superset (mem_univ w)

theorem target_inflate (i : Fin 2) : (inflate i).target = ball (centre i) (√2 / 12) :=
  OpenPartialHomeomorph.univBall_target _ sqrt_two_div_pos

theorem inflate_apply (i : Fin 2) (w : ℂ) :
    inflate i w = centre i + (√2 / 12) • ((√(1 + ‖w‖ ^ 2))⁻¹ • w) := by
  simp only [inflate, OpenPartialHomeomorph.univBall, dif_pos sqrt_two_div_pos]
  simp [OpenPartialHomeomorph.unitBallBall, OpenPartialHomeomorph.univUnitBall, add_comm]

theorem norm_inflate_sub_lt (i : Fin 2) (w : ℂ) : ‖inflate i w - centre i‖ < √2 / 12 := by
  have h := (inflate i).map_source (mem_source_inflate i w)
  rwa [target_inflate, mem_ball_iff_norm] at h

theorem norm_inflate_le (i : Fin 2) (w : ℂ) : ‖inflate i w‖ ≤ 1 := by
  have h1 := norm_add_le (inflate i w - centre i) (centre i)
  rw [sub_add_cancel, norm_centre] at h1
  linarith [norm_inflate_sub_lt i w, sqrt_two_div_lt]

/-- The unit circle goes to the boundary of the hole. -/
theorem inflate_coe (i : Fin 2) (u : Circle) : inflate i u = centre i + (1 / 12 : ℝ) • (u : ℂ) := by
  have h : √2 / 12 * (√2)⁻¹ = 1 / 12 := by field_simp
  rw [inflate_apply, Circle.norm_coe, smul_smul, one_pow, one_add_one_eq_two, h]

/-- The open unit disc goes to the hole. -/
theorem norm_inflate_sub_lt_iff (i : Fin 2) {w : ℂ} :
    ‖inflate i w - centre i‖ < 1 / 12 ↔ ‖w‖ < 1 := by
  have h0 : 0 < √(1 + ‖w‖ ^ 2) := by positivity
  have h1 : ‖inflate i w - centre i‖ = √2 * ‖w‖ / √(1 + ‖w‖ ^ 2) / 12 := by
    rw [inflate_apply, add_sub_cancel_left, norm_smul, norm_smul, norm_inv,
      Real.norm_of_nonneg sqrt_two_div_pos.le, Real.norm_of_nonneg h0.le]
    field_simp
  rw [h1, div_lt_div_iff_of_pos_right (by norm_num), div_lt_one h0, Real.lt_sqrt (by positivity),
    mul_pow, Real.sq_sqrt (by norm_num), ← sq_lt_one_iff₀ (norm_nonneg w)]
  constructor <;> intro h <;> linarith

theorem exists_inflate_eq (i : Fin 2) {w : ℂ} (hw : ‖w - centre i‖ < 1 / 12) :
    ∃ v, ‖v‖ < 1 ∧ inflate i v = w := by
  have h1 : (1 : ℝ) ≤ √2 := Real.one_le_sqrt.2 (by norm_num)
  have h : inflate i ((inflate i).symm w) = w := (inflate i).right_inv (by
    rw [target_inflate, mem_ball_iff_norm]
    linarith)
  exact ⟨_, (norm_inflate_sub_lt_iff i).1 (by rwa [h]), h⟩

/-- The plane as a disc inside the unit disc. -/
def discMap (i : Fin 2) (w : ℂ) : planarDisc.carrier := point (inflate i w) (norm_inflate_le i w)

theorem val_discMap (i : Fin 2) (w : ℂ) : planarDiscVal (discMap i w) = inflate i w :=
  val_point _ _

theorem isLocalDiffeomorph_discMap (i : Fin 2) :
    IsLocalDiffeomorph 𝓘(ℝ, ℂ) (𝓡∂ 2) ∞ (discMap i) := by
  intro w
  refine isSmoothDomain_disc.isLocalDiffeomorphAt (S := univ)
    (U := planarDiscVal ⁻¹' ball (centre i) (√2 / 12)) (γ := (inflate i).symm ∘ planarDiscVal)
    isOpen_univ (isOpen_ball.preimage contMDiff_planarDiscVal.continuous) (fun w _ => ?_)
    (fun _ _ => mem_univ _) (fun w _ => ?_) (fun x hx => injective_planarDiscVal ?_) ?_
    (OpenPartialHomeomorph.contDiffOn_univBall_symm.contMDiffOn.comp
      contMDiff_planarDiscVal.contMDiffOn fun x hx => hx) (mem_univ w)
  · rw [mem_preimage, val_discMap, mem_ball_iff_norm]
    exact norm_inflate_sub_lt i w
  · rw [comp_apply, val_discMap]
    exact (inflate i).left_inv (mem_source_inflate i w)
  · rw [val_discMap]
    exact (inflate i).right_inv (by rw [target_inflate]; exact hx)
  · rw [contMDiffOn_univ, show planarDiscVal ∘ discMap i = inflate i from funext (val_discMap i)]
    exact OpenPartialHomeomorph.contDiff_univBall.contMDiff

/-- The map of the plane onto a disc inside the unit disc preserves orientation. -/
theorem preserves_discMap (i : Fin 2) :
    PlanarDomain.planeOrientation.Preserves planarDisc.orientation (discMap i) := fun w => by
  refine Manifold.Orientation.PreservesAt.of_comp_left (preserves_planarDiscVal _) ?_
    (contMDiff_planarDiscVal.mdifferentiable (by simp) _)
    ((isLocalDiffeomorph_discMap i).contMDiff.mdifferentiable (by simp) _)
  rw [show planarDiscVal ∘ discMap i = inflate i from funext (val_discMap i)]
  exact Manifold.Orientation.preservesAt_ofModel_of_det_pos _
    (FloerAnalysis.Stab.det_fderiv_univBall_pos sqrt_two_div_pos w)

/-- The solid tori round the two framed circles. -/
def tubes (i : Fin 2) (p : Circle × ℂ) : solidTorus.carrier :=
  solidProd.symm (discMap i p.2, p.1)

theorem solidProd_tubes (i : Fin 2) (p : Circle × ℂ) :
    solidProd (tubes i p) = (discMap i p.2, p.1) :=
  solidProd.apply_symm_apply _

theorem isLocalDiffeomorph_tubes (i : Fin 2) :
    IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡∂ 3) ∞ (tubes i) := fun p =>
  (((Diffeomorph.prodComm (𝓡 1) 𝓘(ℝ, ℂ) Circle ℂ ∞).isLocalDiffeomorph p).comp _ _
    ((isLocalDiffeomorph_discMap i).prodMap
      (Diffeomorph.refl (𝓡 1) Circle ∞).isLocalDiffeomorph _)).comp _ _
    (solidProd.symm.isLocalDiffeomorph _)

/-- A smooth map of the plane into the disc that preserves orientation gives a map into the solid
torus that does. -/
theorem preserves_solidProd_symm {d : ℂ → planarDisc.carrier} (hd : ContMDiff 𝓘(ℝ, ℂ) (𝓡∂ 2) ∞ d)
    (ho : PlanarDomain.planeOrientation.Preserves planarDisc.orientation d) :
    (Surface.circleOrientation.prod PlanarDomain.planeOrientation).Preserves solidTorus.orientation
      fun p : Circle × ℂ => solidProd.symm (d p.2, p.1) := fun p => by
  have h1 : (PlanarDomain.planeOrientation.prod Surface.circleOrientation).PreservesAt
      (planarDisc.orientation.prod Surface.circleOrientation)
      (Prod.map d (id : Circle → Circle)) p.swap :=
    Manifold.Orientation.PreservesAt.prodMap (ho p.2)
      (Surface.circleOrientation.preservesAt_id p.1) (hd.mdifferentiable (by simp) _)
      mdifferentiableAt_id
  have h2 : (planarDisc.orientation.prod Surface.circleOrientation).Preserves
      solidTorus.orientation solidProd.symm :=
    (CircleBordism.preserves_toProd planarDisc).diffeomorph_symm
  have h3 : (Surface.circleOrientation.prod PlanarDomain.planeOrientation).Preserves
      (PlanarDomain.planeOrientation.prod Surface.circleOrientation) Prod.swap :=
    Manifold.Orientation.preserves_prod_swap_of_even _ _ (by simp)
  have hs : MDifferentiable ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℂ).prod (𝓡 1))
      (Prod.swap : Circle × ℂ → ℂ × Circle) :=
    (Diffeomorph.prodComm (𝓡 1) 𝓘(ℝ, ℂ) Circle ℂ ∞).mdifferentiable (by simp)
  have hm : MDifferentiable (𝓘(ℝ, ℂ).prod (𝓡 1)) ((𝓡∂ 2).prod (𝓡 1))
      (Prod.map d (id : Circle → Circle)) :=
    ((hd.comp contMDiff_fst).prodMk contMDiff_snd).mdifferentiable (by simp)
  exact Manifold.Orientation.PreservesAt.comp (x := p)
    (f := Prod.map d (id : Circle → Circle) ∘ Prod.swap) (g := solidProd.symm) (h2 _)
    (Manifold.Orientation.PreservesAt.comp (x := p) h1 (h3 p) (hm _) (hs _))
    (solidProd.symm.mdifferentiable (by simp) _) ((hm _).comp p (hs _))

/-- The solid tori round the two circles have the orientation of the big one. -/
theorem preserves_tubes (i : Fin 2) :
    (Surface.circleOrientation.prod PlanarDomain.planeOrientation).Preserves solidTorus.orientation
      (tubes i) :=
  preserves_solidProd_symm (isLocalDiffeomorph_discMap i).contMDiff (preserves_discMap i)

/-- The position in the disc of a point of the solid torus. -/
def place (x : solidTorus.carrier) : ℂ := planarDiscVal (solidProd x).1

theorem ext_place {x y : solidTorus.carrier} (h : place x = place y)
    (h' : (solidProd x).2 = (solidProd y).2) : x = y :=
  solidProd.injective (Prod.ext (injective_planarDiscVal h) h')

theorem place_tubes (i : Fin 2) (p : Circle × ℂ) : place (tubes i p) = inflate i p.2 := by
  rw [place, solidProd_tubes, val_discMap]

/-- The two solid tori are disjoint open solid tori. -/
theorem isOpenFamily_tubes : SolidTori.IsOpenFamily tubes where
  isOpenEmbedding i := by
    refine Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
      (isLocalDiffeomorph_tubes i).contMDiff.continuous (fun p q h => ?_)
      (isLocalDiffeomorph_tubes i).isOpenMap
    have h1 := congrArg place h
    have h2 := congrArg (fun x => (solidProd x).2) h
    rw [place_tubes, place_tubes] at h1
    simp only [solidProd_tubes] at h2
    exact Prod.ext h2 ((inflate i).injOn (mem_source_inflate i _) (mem_source_inflate i _) h1)
  disjoint i j hij := by
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
    have h1 := norm_inflate_sub_lt i p.2
    have h2 := norm_inflate_sub_lt j q.2
    rw [← place_tubes, hq, place_tubes] at h2
    have h3 := norm_sub_le (inflate i p.2 - centre j) (inflate i p.2 - centre i)
    rw [sub_sub_sub_cancel_left, norm_centre_sub hij] at h3
    linarith [sqrt_two_div_lt]

theorem norm_pantsVal_le (x : planarPants.carrier) : ‖planarPantsVal x‖ ≤ 1 :=
  (range_planarPantsVal.subset (mem_range_self x)).1

theorem le_norm_pantsVal (x : planarPants.carrier) (i : Fin 2) :
    1 / 12 ≤ ‖planarPantsVal x - centre i‖ := by
  have h := range_planarPantsVal.subset (mem_range_self x)
  fin_cases i
  · have h0 := h.2.1
    rwa [show planarPantsVal x + 1 / 4 = planarPantsVal x - centre 0 by simp [centre]; ring] at h0
  · exact h.2.2

theorem mem_range_pantsVal {w : ℂ} (hw : ‖w‖ ≤ 1) (h : ∀ i, 1 / 12 ≤ ‖w - centre i‖) :
    w ∈ range planarPantsVal := by
  rw [range_planarPantsVal]
  refine ⟨hw, ?_, h 1⟩
  rw [show w + 1 / 4 = w - centre 0 by simp [centre]; ring]
  exact h 0

/-- The disc with two holes inside the disc. -/
def fill (x : planarPants.carrier) : planarDisc.carrier :=
  point (planarPantsVal x) (norm_pantsVal_le x)

theorem val_fill (x : planarPants.carrier) : planarDiscVal (fill x) = planarPantsVal x :=
  val_point _ _

theorem contMDiff_fill : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ fill :=
  isSmoothDomain_disc.contMDiff_of_comp (by
    rw [show planarDiscVal ∘ fill = planarPantsVal from funext val_fill]
    exact contMDiff_planarPantsVal)

theorem preserves_fill : planarPants.orientation.Preserves planarDisc.orientation fill := by
  intro x
  have h := preserves_planarPantsVal x
  rw [← show planarDiscVal ∘ fill = planarPantsVal from funext val_fill] at h
  exact Manifold.Orientation.PreservesAt.of_comp_left (preserves_planarDiscVal _) h
    (contMDiff_planarDiscVal.mdifferentiable (by simp) _)
    (contMDiff_fill.mdifferentiable (by simp) _)

/-- The disc with two holes times the circle, inside the solid torus. -/
def inclusion (x : holedTorus.carrier) : solidTorus.carrier :=
  solidProd.symm (Prod.map fill id (holedProd x))

theorem solidProd_inclusion (x : holedTorus.carrier) :
    solidProd (inclusion x) = (fill (holedProd x).1, (holedProd x).2) :=
  solidProd.apply_symm_apply _

theorem place_inclusion (x : holedTorus.carrier) :
    place (inclusion x) = planarPantsVal (holedProd x).1 := by
  rw [place, solidProd_inclusion, val_fill]

theorem contMDiff_map_fill : ContMDiff ((𝓡∂ 2).prod (𝓡 1)) ((𝓡∂ 2).prod (𝓡 1)) ∞
    (Prod.map fill (id : Circle → Circle)) :=
  (contMDiff_fill.comp contMDiff_fst).prodMk contMDiff_snd

theorem preserves_inclusion :
    holedTorus.orientation.Preserves solidTorus.orientation inclusion := by
  have h1 : (planarPants.orientation.prod Surface.circleOrientation).Preserves
      (planarDisc.orientation.prod Surface.circleOrientation)
      (Prod.map fill (id : Circle → Circle)) := fun x =>
    Manifold.Orientation.PreservesAt.prodMap (preserves_fill x.1)
      (Surface.circleOrientation.preservesAt_id x.2)
      (contMDiff_fill.mdifferentiable (by simp) _) mdifferentiableAt_id
  have h2 : holedTorus.orientation.Preserves
      (planarPants.orientation.prod Surface.circleOrientation) holedProd :=
    CircleBordism.preserves_toProd planarPants
  have h3 : (planarDisc.orientation.prod Surface.circleOrientation).Preserves
      solidTorus.orientation solidProd.symm :=
    (CircleBordism.preserves_toProd planarDisc).diffeomorph_symm
  exact fun x => Manifold.Orientation.PreservesAt.comp (x := x)
    (f := Prod.map fill (id : Circle → Circle) ∘ holedProd) (g := solidProd.symm) (h3 _)
    (Manifold.Orientation.PreservesAt.comp (x := x) (h1 _) (h2 x)
      (contMDiff_map_fill.mdifferentiable (by simp) _) (holedProd.mdifferentiable (by simp) _))
    (solidProd.symm.mdifferentiable (by simp) _)
    ((contMDiff_map_fill.comp holedProd.contMDiff).mdifferentiable (by simp) _)

theorem contMDiff_inclusion : ContMDiff (𝓡∂ 3) (𝓡∂ 3) ∞ inclusion :=
  solidProd.symm.contMDiff.comp (contMDiff_map_fill.comp holedProd.contMDiff)

theorem injective_inclusion : Injective inclusion := by
  intro x y h
  have h1 := congrArg place h
  have h2 := congrArg (fun x => (solidProd x).2) h
  rw [place_inclusion, place_inclusion] at h1
  simp only [solidProd_inclusion] at h2
  exact holedProd.injective (Prod.ext (injective_planarPantsVal h1) h2)

/-- A map into the disc with two holes times the circle is smooth as soon as it is smooth as a map
into the solid torus. -/
theorem contMDiffAt_of_inclusion {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type}
    [TopologicalSpace H] (J : ModelWithCorners ℝ E H) {Z : Type} [TopologicalSpace Z]
    [ChartedSpace H Z] (f : Z → holedTorus.carrier) (z : Z)
    (hf : ContMDiffAt J (𝓡∂ 3) ∞ (inclusion ∘ f) z) : ContMDiffAt J (𝓡∂ 3) ∞ f z := by
  have h1 : ContMDiffAt J ((𝓡∂ 2).prod (𝓡 1)) ∞ (fun y => solidProd (inclusion (f y))) z :=
    solidProd.contMDiff.contMDiffAt.comp z hf
  simp only [solidProd_inclusion] at h1
  have h3 : ContMDiffAt J 𝓘(ℝ, ℂ) ∞ (planarPantsVal ∘ fun y => (holedProd (f y)).1) z := by
    rw [show (planarPantsVal ∘ fun y => (holedProd (f y)).1) =
      planarDiscVal ∘ fun y => fill (holedProd (f y)).1 from funext fun y => (val_fill _).symm]
    exact contMDiff_planarDiscVal.contMDiffAt.comp z h1.fst
  have h5 : ContMDiffAt J ((𝓡∂ 2).prod (𝓡 1)) ∞ (fun y => holedProd (f y)) z :=
    (contMDiffAt_of_planarPantsVal_comp J _ z h3).prodMk h1.snd
  rw [show f = fun y => holedProd.symm (holedProd (f y)) from
    funext fun y => (holedProd.symm_apply_apply (f y)).symm]
  exact holedProd.symm.contMDiff.contMDiffAt.comp z h5

/-- The disc with two holes times the circle is what is left of the solid torus when the open tubes
are removed. -/
theorem range_inclusion : range inclusion = (⋃ i, tubes i '' {p | ‖p.2‖ < 1})ᶜ := by
  ext x
  refine ⟨?_, fun hx => ?_⟩
  · rintro ⟨y, rfl⟩ hy
    obtain ⟨i, p, hp, hpy⟩ := mem_iUnion.1 hy
    have h1 := le_norm_pantsVal (holedProd y).1 i
    rw [← place_inclusion, ← hpy, place_tubes] at h1
    exact absurd ((norm_inflate_sub_lt_iff i).2 hp) (not_lt.2 h1)
  · have h1 : ‖place x‖ ≤ 1 :=
      mem_closedBall_zero_iff.1 (range_planarDiscVal.subset (mem_range_self (solidProd x).1))
    obtain ⟨y, hy⟩ := mem_range_pantsVal h1 fun i => not_lt.1 fun hi => hx (by
      obtain ⟨v, hv, hvx⟩ := exists_inflate_eq i hi
      exact mem_iUnion.2 ⟨i, ((solidProd x).2, v), hv, ext_place ((place_tubes _ _).trans hvx)
        (by rw [solidProd_tubes])⟩)
    refine ⟨holedProd.symm (y, (solidProd x).2), ext_place ?_ ?_⟩
    · rw [place_inclusion, holedProd.apply_symm_apply, hy]
    · rw [solidProd_inclusion, holedProd.apply_symm_apply]

/-- The two tori at which the exterior starts, as standard tori: the circle round a hole is the
first factor. -/
def split : (circle.sum circle).carrier × Circle ≃ Fin 2 × Circle × Circle where
  toFun q := (Sum.elim (fun _ => 0) (fun _ => 1) q.1, Sum.elim id id q.1, q.2)
  invFun r := (if r.1 = 0 then Sum.inl r.2.1 else Sum.inr r.2.1, r.2.2)
  left_inv := by
    rintro ⟨u | u, z⟩
    · rfl
    · rfl
  right_inv := by
    rintro ⟨i, u, z⟩
    fin_cases i <;> rfl

/-- The identification of the incoming end of the exterior with two standard tori. -/
def tori : (flatTorus.sum flatTorus).carrier ≃ Fin 2 × Circle × Circle :=
  (CircleChart.flat.sum CircleChart.flat).prod.toEquiv.trans split

theorem halfLineMk_zero_apply : (Manifold.halfLineMk 0).1 0 = 0 := by simp [Manifold.halfLineMk]

/-- The boundary of the first hole. -/
theorem pantsVal_inl (u : Circle) :
    planarPantsVal (planarPants.inCollar (Manifold.halfLineMk 0, Sum.inl u)) = inflate 0 u := by
  rw [planarPantsVal_inCollar_inl (Manifold.halfLineMk 0, u), inflate_coe, halfLineMk_zero_apply]
  simp [centre]

/-- The boundary of the second hole. -/
theorem pantsVal_inr (u : Circle) :
    planarPantsVal (planarPants.inCollar (Manifold.halfLineMk 0, Sum.inr u)) = inflate 1 u := by
  rw [planarPantsVal_inCollar_inr (Manifold.halfLineMk 0, u), inflate_coe, halfLineMk_zero_apply]
  simp [centre]

/-- The boundary circles of the holes. -/
theorem pantsVal_inCollar : ∀ q : (circle.sum circle).carrier × Circle,
    planarPantsVal (planarPants.inCollar (Manifold.halfLineMk 0, q.1)) =
      inflate (split q).1 (split q).2.1
  | (.inl u, _) => pantsVal_inl u
  | (.inr u, _) => pantsVal_inr u

/-- The incoming end is made of the boundary tori of the tubes. -/
theorem inclusion_inEnd (t : (flatTorus.sum flatTorus).carrier) :
    inclusion (holedTorus.inEnd t) = tubes (tori t).1 ((tori t).2.2, (tori t).2.1) := by
  have h : holedProd (holedTorus.inEnd t) = (planarPants.inCollar (Manifold.halfLineMk 0,
      ((CircleChart.flat.sum CircleChart.flat).prod t).1),
        ((CircleChart.flat.sum CircleChart.flat).prod t).2) :=
    CircleBordism.toProd_collar planarPants _ _ _
  refine ext_place ?_ ?_
  · rw [place_inclusion, place_tubes, h]
    exact pantsVal_inCollar _
  · rw [solidProd_inclusion, solidProd_tubes, h]
    rfl

/-- The outgoing end is the boundary of the solid torus. -/
theorem inclusion_outEnd (y : flatTorus.carrier) :
    inclusion (holedTorus.outEnd y) = solidTorus.outEnd y := by
  have h : holedProd (holedTorus.outEnd y) = (planarPants.outCollar (Manifold.halfLineMk 0,
      (CircleChart.flat.prod y).1), (CircleChart.flat.prod y).2) :=
    CircleBordism.toProd_collar planarPants.reverse _ _ _
  have h' : solidProd (solidTorus.outEnd y) = (planarDisc.outCollar (Manifold.halfLineMk 0,
      (CircleChart.flat.prod y).1), (CircleChart.flat.prod y).2) :=
    CircleBordism.toProd_collar planarDisc.reverse _ _ _
  refine ext_place ?_ ?_
  · rw [place_inclusion, place, h, h']
    exact (planarPantsVal_outCollar _).trans (planarDiscVal_outCollar _).symm
  · rw [solidProd_inclusion, h, h']

end Published2.TubeExterior.HoledTorus
