/-
The exterior of a cable, cut along the torus about the companion.
-/
import Canon.Lemmas.Manifold3.EmptyFamily
import Canon.Lemmas.Manifold3.SeifertFibred.RegimeModels
import Canon.Lemmas.Manifold3.StandardTorus
import Canon.Lemmas.FurtherTheorems.GraphKnot.FibredExterior
import Canon.Lemmas.FurtherProofs.GraphManifold.CableExterior

/-!
# The pieces of the exterior of a cable

Let `C` be a curve on the boundary torus of a tube `T` of a knot `K`.  The torus of radius `2` about
`K` cuts the exterior of `C` into two pieces.  The inner one is a solid torus without a
neighbourhood of `C`, and it is Seifert fibred by the curves parallel to `C`.  The outer one is the
exterior of `K`, which is Seifert fibred if the circles of the tube are fibres of a Seifert
fibration of the 3-sphere.

## Main definition and results

* `FurtherTheorems.GraphKnot.companionTorus`: the torus about the companion `K`.
* `FurtherTheorems.GraphKnot.exists_collar_companionTorus`
* `FurtherTheorems.GraphKnot.nonempty_seifertFibration_piece`
-/

open Set Topology Metric Manifold3
open FurtherProofs.GraphManifold
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheorems.GraphKnot

/-- A component of the union of two disjoint open sets is Seifert fibred if it meets one of them
that is Seifert fibred. -/
theorem nonempty_seifertFibration_connectedComponentIn {Y : Type*} [TopologicalSpace Y]
    [LocallyConnectedSpace Y] {A B : Set Y} (hA : IsOpen A) (hB : IsOpen B) (hAB : Disjoint A B)
    (hS : Nonempty (SeifertFibration A)) {x : Y} (hx : x ∈ A) :
    Nonempty (SeifertFibration (connectedComponentIn (A ∪ B) x)) := by
  have : LocallyConnectedSpace A := hA.isOpenEmbedding_subtypeVal.locallyConnectedSpace
  have h1 : connectedComponentIn (A ∪ B) x ⊆ A :=
    isPreconnected_connectedComponentIn.subset_left_of_subset_union hA hB hAB
      (connectedComponentIn_subset _ _) ⟨x, mem_connectedComponentIn (mem_union_left B hx), hx⟩
  have h2 : connectedComponentIn (A ∪ B) x = Subtype.val '' connectedComponent (⟨x, hx⟩ : A) := by
    rw [← connectedComponentIn_eq_image hx]
    exact (isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn (mem_union_left B hx)) h1).antisymm
        (connectedComponentIn_mono x subset_union_left)
  obtain ⟨S⟩ := nonempty_seifertFibration_connectedComponent hS ⟨x, hx⟩
  rw [h2]
  exact ⟨S.map (IsEmbedding.subtypeVal.homeomorphImage _)⟩

variable {K C : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Knot.Tube K}
  {p q u v : ℤ} {κ : ℝ}

/-- The open solid torus. -/
private def openTorus : Set (closedBall (0 : ℂ) 1 × Circle) := {x | ‖(x.1 : ℂ)‖ < 1}

private theorem isOpen_openTorus : IsOpen openTorus :=
  isOpen_lt (by fun_prop) continuous_const

/-- The open solid torus as the solid torus of radius `2` of a tube. -/
private def intoTube (T : Knot.Tube K) (x : openTorus) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  T.solidMap (x.1.2, 2 * (x.1.1 : ℂ))

private theorem range_intoTube (T : Knot.Tube K) :
    range (intoTube T) = T.solidMap '' {m | ‖m.2‖ < 2} := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    have hy : ‖(y.1.1 : ℂ)‖ < 1 := y.2
    refine ⟨_, ?_, rfl⟩
    show ‖2 * (y.1.1 : ℂ)‖ < 2
    rw [norm_mul, Complex.norm_ofNat]
    linarith
  · rintro ⟨⟨c, w⟩, hw, rfl⟩
    have hw' : ‖w / 2‖ < 1 := by
      rw [norm_div, Complex.norm_ofNat, div_lt_one two_pos]
      exact hw
    exact ⟨⟨(⟨w / 2, mem_closedBall_zero_iff.2 hw'.le⟩, c), hw'⟩,
      congrArg T.solidMap (Prod.ext rfl (mul_div_cancel₀ w two_ne_zero))⟩

private theorem isOpenEmbedding_intoTube (T : Knot.Tube K) : IsOpenEmbedding (intoTube T) := by
  refine ⟨?_, ?_⟩
  · have h : IsClosedEmbedding fun x : closedBall (0 : ℂ) 1 × Circle => (x.2, 2 * (x.1 : ℂ)) :=
      Continuous.isClosedEmbedding (by fun_prop) fun x y h =>
        Prod.ext (Subtype.ext (mul_left_cancel₀ two_ne_zero (congrArg Prod.snd h :)))
          (congrArg Prod.fst h :)
    exact T.isOpenEmbedding_solidMap.isEmbedding.comp (h.isEmbedding.comp IsEmbedding.subtypeVal)
  · rw [range_intoTube]
    exact T.isOpenEmbedding_solidMap.isOpenMap _ (isOpen_lt (by fun_prop) continuous_const)

/-- The open solid torus is Seifert fibred by the curves of type `(p, q)`. -/
private theorem exists_seifertFibration_openTorus (T : Knot.Tube K) (hpq : IsCoprime p q)
    (hq : q ≠ 0) : ∃ S : SeifertFibration openTorus,
      ∀ x y, S.fibres.r x y ↔ (fibredSolidTorus p q).r x.1 y.1 := by
  have hS := isOpenEmbedding_intoTube T
  refine ⟨.ofLocalModels ((isOrientableManifold_sphere.of_isOpen hS.isOpen_range).of_homeomorph
    hS.isEmbedding.toHomeomorph.symm) (Setoid.comap Subtype.val (fibredSolidTorus p q))
    (exists_nhds_restrict (fun x => ⟨univ, p, q, Homeomorph.Set.univ _, Filter.univ_mem,
      fun _ _ _ _ => mem_univ _, hpq, hq, fun _ _ => Iff.rfl⟩) _ isOpen_openTorus
      fun a ha b hab => ?_), fun x y => Iff.rfl⟩
  show ‖(b.1 : ℂ)‖ < 1
  rw [norm_fst_eq_of_rel hab]
  exact ha

/-- The circle moves the points over a point of the orbit plane. -/
private theorem orbitPoint_mul_snd (h : q * v - p * u = 1) (z : ℂ) (a b : Circle) :
    orbitPoint (cableGluing h) (z, a * b) =
      (a ^ q * (orbitPoint (cableGluing h) (z, b)).1,
        (a ^ p : Circle) * (orbitPoint (cableGluing h) (z, b)).2) := by
  have h1 : (cableGluing h).1 = !![u, q; v, p] := rfl
  refine Prod.ext ?_ ?_
  · simp only [orbitPoint, Gluing.homeo_apply, Torus.monomialMap_apply, h1]
    show _ ^ u * (a * b) ^ q = a ^ q * (_ ^ u * b ^ q)
    rw [mul_zpow, mul_left_comm]
  · simp only [orbitPoint, Gluing.homeo_apply, Torus.monomialMap_apply, h1]
    show (‖z‖ : ℂ) * ((_ ^ v * (a * b) ^ p : Circle) : ℂ) =
      ((a ^ p : Circle) : ℂ) * (‖z‖ * ((_ ^ v * b ^ p : Circle) : ℂ))
    rw [mul_zpow, mul_left_comm, Circle.coe_mul (a ^ p)]
    ring

/-- The points of the tube of a cable lie in the solid torus of radius `1 + κ`. -/
theorem norm_orbitPoint_lt (h : q * v - p * u = 1) (h0 : 0 < κ) (y : ℂ) (a : Circle) :
    ‖(orbitPoint (cableGluing h) (1 + κ * Knot.radialShrink 1 y, a)).2‖ < 1 + κ := by
  have h1 := Knot.mul_normSq_radialShrink_lt zero_le_one y
  rw [one_mul, Complex.normSq_eq_norm_sq] at h1
  have h2 : ‖Knot.radialShrink 1 y‖ < 1 := by nlinarith [norm_nonneg (Knot.radialShrink 1 y)]
  calc _ = ‖1 + κ * Knot.radialShrink 1 y‖ := norm_orbitPoint_snd ..
    _ ≤ ‖(1 : ℂ)‖ + ‖κ * Knot.radialShrink 1 y‖ := norm_add_le _ _
    _ < 1 + κ := by
      rw [norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg h0.le]
      linarith [mul_lt_of_lt_one_right h0 h2]

/-- The solid torus of the tube of a cable. -/
theorem solidMap_cableTube (hC : T.IsTorusCurve p q C) (h : q * v - p * u = 1) (h0 : 0 < κ)
    (h1 : κ < 1) (x : Circle × ℂ) : (cableTube hC h h0 h1).solidMap x =
      T.solidMap (orbitPoint (cableGluing h) (1 + κ * Knot.radialShrink 1 x.2, x.1)) := by
  conv_lhs => rw [← Prod.mk.eta (p := x), ← Circle.exp_arg x.1]
  rw [Knot.Tube.solidMap_exp, cableTube_apply, Circle.exp_arg]

/-- **The inner piece of the exterior of a cable**: the solid torus about the knot without that
about the cable is Seifert fibred by the curves parallel to the cable. -/
theorem nonempty_seifertFibration_inner (hC : T.IsTorusCurve p q C) (h : q * v - p * u = 1)
    (h0 : 0 < κ) (h1 : κ < 1) (hq : q ≠ 0) :
    Nonempty (SeifertFibration ↥{x : ↥(cableTube hC h h0 h1).exterior |
      (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈ T.solidMap '' {m | ‖m.2‖ < 2}}) := by
  obtain ⟨S, hS⟩ := exists_seifertFibration_openTorus T
    (⟨-u, v, by linarith⟩ : IsCoprime p q) hq
  have hψ := isOpenEmbedding_intoTube T
  have hex : ∀ x, ∃ y, intoTube T y = (cableTube hC h h0 h1).solidMap x := fun x => by
    show _ ∈ range (intoTube T)
    rw [range_intoTube, solidMap_cableTube]
    exact ⟨_, (norm_orbitPoint_lt h h0 _ _).trans (by linarith), rfl⟩
  choose φ hφ using hex
  have hφo : IsOpenEmbedding φ := .of_comp φ hψ (by
    rw [show intoTube T ∘ φ = _ from funext hφ]
    exact (cableTube hC h h0 h1).isOpenEmbedding_solidMap)
  -- the coordinates of the tube of the cable
  have hφ' : ∀ x, ((φ x).1.2, 2 * ((φ x).1.1 : ℂ)) =
      orbitPoint (cableGluing h) (1 + κ * Knot.radialShrink 1 x.2, x.1) := fun x =>
    T.solidMap_injective ((hφ x).trans (solidMap_cableTube hC h h0 h1 x))
  have hφS : ∀ x y, S.fibres.r (φ x) y ↔ ∃ a, φ (a, x.2) = y := fun x y => by
    have key : ∀ θ : Circle, φ (θ * x.1, x.2) = y ↔
        (y.1.1 : ℂ) = (θ ^ p : Circle) * ((φ x).1.1 : ℂ) ∧ y.1.2 = θ ^ q * (φ x).1.2 := fun θ => by
      have h2 := hφ' (θ * x.1, x.2)
      dsimp only at h2
      rw [orbitPoint_mul_snd, ← hφ' x] at h2
      obtain ⟨h3, h4⟩ := Prod.ext_iff.1 h2
      have h5 : ((φ (θ * x.1, x.2)).1.1 : ℂ) = (θ ^ p : Circle) * ((φ x).1.1 : ℂ) :=
        mul_left_cancel₀ two_ne_zero (h4.trans (mul_left_comm _ _ _))
      constructor
      · rintro rfl
        exact ⟨h5, h3⟩
      · rintro ⟨h6, h7⟩
        exact Subtype.ext (Prod.ext (Subtype.ext (h5.trans h6.symm)) (h3.trans h7.symm))
    rw [hS]
    constructor
    · rintro ⟨θ, hθ⟩
      exact ⟨_, (key θ).2 hθ⟩
    · rintro ⟨a, ha⟩
      exact ⟨a / x.1, (key _).1 (by rwa [div_mul_cancel])⟩
  have hexterior : ∀ x, x ∈ (cableTube hC h h0 h1).exterior ↔
      ∀ y, ‖y.2‖ < 1 → (cableTube hC h h0 h1).solidMap y ≠ x := fun x => by
    rw [Knot.Tube.exterior, ← Knot.Tube.image_apply_arg_unitTube]
    exact ⟨fun hx y hy hyx => hx ⟨y, hy, hyx⟩, fun hx ⟨y, hy, hyx⟩ => hx y hy hyx⟩
  -- the piece lies in the solid torus as the complement of the tube of the cable
  set I : Set ↥(cableTube hC h h0 h1).exterior := {x |
    (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈ T.solidMap '' {m | ‖m.2‖ < 2}}
  have hf : IsEmbedding fun x : ↥(φ '' {x | ‖x.2‖ < 1})ᶜ => intoTube T x :=
    hψ.isEmbedding.comp IsEmbedding.subtypeVal
  have hg : IsEmbedding fun x : I => (x.1 : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal
  have hfg : (range fun x : I => (x.1 : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) =
      range fun x : ↥(φ '' {x | ‖x.2‖ < 1})ᶜ => intoTube T x := by
    ext x
    constructor
    · rintro ⟨⟨⟨x, hx⟩, hxI⟩, rfl⟩
      have hxI' : x ∈ range (intoTube T) := range_intoTube T ▸ hxI
      obtain ⟨y, rfl⟩ := hxI'
      refine ⟨⟨y, ?_⟩, rfl⟩
      rintro ⟨z, hz, rfl⟩
      exact (hexterior _).1 hx z hz (hφ z).symm
    · rintro ⟨⟨y, hy⟩, rfl⟩
      refine ⟨⟨⟨intoTube T y, (hexterior _).2 fun z hz hzy => hy ⟨z, hz, ?_⟩⟩, ?_⟩, rfl⟩
      · exact hψ.injective ((hφ z).trans hzy)
      · show intoTube T y ∈ T.solidMap '' {m | ‖m.2‖ < 2}
        rw [← range_intoTube]
        exact mem_range_self y
  let e : I ≃ₜ ↥(φ '' {x | ‖x.2‖ < 1})ᶜ :=
    hg.toHomeomorph.trans ((Homeomorph.setCongr hfg).trans hf.toHomeomorph.symm)
  have hIo : IsOpen I := (T.isOpenEmbedding_solidMap.isOpenMap _
    (isOpen_lt (by fun_prop) continuous_const)).preimage continuous_subtype_val
  obtain ⟨S'⟩ := nonempty_seifertFibration_compl_image S hφo hφS
    (((isOrientableManifold_exterior _ (Manifold.sphereOrientation 3)).of_isOpen
      hIo).of_homeomorph e)
  exact ⟨S'.map e.symm⟩

/-- The solid torus of radius `1 + κ` of the tube contains the tube of the cable. -/
theorem mem_exterior_cableTube (hC : T.IsTorusCurve p q C) (h : q * v - p * u = 1)
    (h0 : 0 < κ) (h1 : κ < 1) {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hx : ∀ m, T.solidMap m = x → 1 + κ ≤ ‖m.2‖) : x ∈ (cableTube hC h h0 h1).exterior := by
  rw [Knot.Tube.exterior, ← Knot.Tube.image_apply_arg_unitTube]
  rintro ⟨y, -, rfl⟩
  exact (norm_orbitPoint_lt h h0 y.2 y.1).not_ge (hx _ (solidMap_cableTube hC h h0 h1 y).symm)

/-- **The outer piece of the exterior of a cable**: if the solid torus about the knot consists of
fibres of a Seifert fibration of the sphere, then the rest of the sphere is Seifert fibred. -/
theorem nonempty_seifertFibration_outer (hC : T.IsTorusCurve p q C) (h : q * v - p * u = 1)
    (h0 : 0 < κ) (h1 : κ < 1) (S : SeifertFibration (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (hS : ∀ x y, S.fibres.r (T.solidMap x) y ↔ ∃ a, T.solidMap (a, x.2) = y) :
    Nonempty (SeifertFibration ↥{x : ↥(cableTube hC h h0 h1).exterior |
      (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∉ T.solidMap '' {m | ‖m.2‖ ≤ 2}}) := by
  refine ⟨(S.restrictCompl _
    (isClosed_image_norm_snd_le T.isOpenEmbedding_solidMap.continuous 2) ?_).map
    { toFun := fun x => ⟨⟨x, mem_exterior_cableTube hC h h0 h1 fun m hm => ?_⟩, x.2⟩
      invFun := fun x => ⟨x.1, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }⟩
  · rintro _ ⟨m, hm, rfl⟩ y hy
    obtain ⟨a, rfl⟩ := (hS m y).1 hy
    exact ⟨(a, m.2), hm, rfl⟩
  · by_contra! hlt
    exact x.2 ⟨m, by show ‖m.2‖ ≤ 2; linarith, hm⟩

/-- The torus of radius `2` about a knot, in the exterior of a cable. -/
def companionTorus (hC : T.IsTorusCurve p q C) (h : q * v - p * u = 1) (h0 : 0 < κ) (h1 : κ < 1) :
    C(Circle × Circle, ↥(cableTube hC h h0 h1).exterior) where
  toFun x := ⟨T.solidMap (x.1, 2 * (x.2 : ℂ)), mem_exterior_cableTube hC h h0 h1 fun m hm => by
    rw [T.solidMap_injective hm, norm_mul, Complex.norm_ofNat, Circle.norm_coe]
    linarith⟩
  continuous_toFun := (T.isOpenEmbedding_solidMap.continuous.comp (by fun_prop)).subtype_mk _

/-- The torus about a knot is embedded. -/
theorem companionTorus_injective (hC : T.IsTorusCurve p q C) (h : q * v - p * u = 1) (h0 : 0 < κ)
    (h1 : κ < 1) : Function.Injective (companionTorus hC h h0 h1) := fun x y hxy => by
  have h2 := T.solidMap_injective (congrArg Subtype.val hxy)
  exact Prod.ext (congrArg Prod.fst h2 :)
    (Circle.ext (mul_left_cancel₀ two_ne_zero (congrArg Prod.snd h2 :)))

/-- The torus about a knot has a collar off the tube of the cable. -/
theorem exists_collar_companionTorus (hC : T.IsTorusCurve p q C) (h : q * v - p * u = 1)
    (h0 : 0 < κ) (h1 : κ < 1) : ∃ c : (Circle × Circle) × ℝ → ↥(cableTube hC h h0 h1).exterior,
      IsOpenEmbedding c ∧ ∀ x, c (x, 0) = companionTorus hC h h0 h1 x := by
  have h2 : 0 < Real.log (2 / (1 + κ)) := Real.log_pos (by rw [one_lt_div (by linarith)]; linarith)
  let f := OpenPartialHomeomorph.univBall (Real.log 2) (Real.log (2 / (1 + κ)))
  have hf : IsOpenEmbedding f := f.isOpenEmbedding (OpenPartialHomeomorph.univBall_source _ _)
  have hf' : ∀ s, 1 + κ < Real.exp (f s) := fun s => by
    have h3 : f s ∈ ball (Real.log 2) (Real.log (2 / (1 + κ))) := by
      rw [← OpenPartialHomeomorph.univBall_target _ h2]
      exact f.map_source (by rw [OpenPartialHomeomorph.univBall_source]; trivial)
    rw [Real.ball_eq_Ioo, Real.log_div two_ne_zero (by linarith), sub_sub_cancel] at h3
    exact (Real.log_lt_iff_lt_exp (by linarith)).1 h3.1
  let g : (Circle × Circle) × ℝ → Circle × ℂ := fun x => (x.1.1, (Real.exp (f x.2) : ℂ) * x.1.2)
  have hg : IsOpenEmbedding fun x => T.solidMap (g x) :=
    T.isOpenEmbedding_solidMap.comp ((IsOpenEmbedding.id.prodMap
      (StandardTorus.isOpenEmbedding_coe_polar.comp (IsOpenEmbedding.id.prodMap hf))).comp
        (Homeomorph.prodAssoc _ _ _).isOpenEmbedding)
  have hmem : ∀ x, T.solidMap (g x) ∈ (cableTube hC h h0 h1).exterior := fun x =>
    mem_exterior_cableTube hC h h0 h1 fun m hm => by
      rw [T.solidMap_injective hm, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le]
      exact (hf' _).le
  refine ⟨fun x => ⟨_, hmem x⟩, ⟨.of_comp (hg.continuous.subtype_mk _) continuous_subtype_val
    hg.isEmbedding, ?_⟩, fun x => Subtype.ext (congrArg T.solidMap (Prod.ext rfl ?_))⟩
  · convert hg.isOpen_range.preimage continuous_subtype_val using 1
    ext x
    exact ⟨fun ⟨y, hy⟩ => ⟨y, congrArg Subtype.val hy⟩, fun ⟨y, hy⟩ => ⟨y, Subtype.ext hy⟩⟩
  · show (Real.exp (f 0) : ℂ) * x.2 = 2 * x.2
    rw [OpenPartialHomeomorph.univBall_apply_zero, Real.exp_log two_pos, Complex.ofReal_ofNat]

/-- The torus about the knot cuts the exterior of the cable into Seifert fibred pieces, if the solid
torus of the tube consists of fibres of a Seifert fibration of the sphere. -/
theorem nonempty_seifertFibration_piece (hC : T.IsTorusCurve p q C) (h : q * v - p * u = 1)
    (h0 : 0 < κ) (h1 : κ < 1) (hq : q ≠ 0)
    (S : SeifertFibration (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (hS : ∀ x y, S.fibres.r (T.solidMap x) y ↔ ∃ a, T.solidMap (a, x.2) = y)
    {x : ↥(cableTube hC h h0 h1).exterior} (hx : x ∉ range (companionTorus hC h h0 h1)) :
    Nonempty (SeifertFibration
      ↥(connectedComponentIn (range (companionTorus hC h h0 h1))ᶜ x)) := by
  have := (cableTube hC h h0 h1).locallyPathConnectedSpace_exterior
  let A : Set ↥(cableTube hC h h0 h1).exterior :=
    {x | (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈ T.solidMap '' {m | ‖m.2‖ < 2}}
  let B : Set ↥(cableTube hC h h0 h1).exterior :=
    {x | (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∉ T.solidMap '' {m | ‖m.2‖ ≤ 2}}
  have hA : IsOpen A := (T.isOpenEmbedding_solidMap.isOpenMap _
    (isOpen_lt (by fun_prop) continuous_const)).preimage continuous_subtype_val
  have hB : IsOpen B := (isClosed_image_norm_snd_le T.isOpenEmbedding_solidMap.continuous
    2).isOpen_compl.preimage continuous_subtype_val
  have hAB : Disjoint A B := disjoint_left.2 fun y ⟨m, hm, hmy⟩ hy =>
    hy ⟨m, (show ‖m.2‖ < 2 from hm).le, hmy⟩
  have hc : (range (companionTorus hC h h0 h1))ᶜ = A ∪ B := by
    ext y
    constructor
    · intro hy
      by_contra hyAB
      obtain ⟨hyA, hyB⟩ := not_or.1 hyAB
      obtain ⟨⟨a, w⟩, hw, hwy⟩ := not_not.1 hyB
      have hw2 : ‖w‖ = 2 := (show ‖w‖ ≤ 2 from hw).antisymm
        (not_lt.1 fun hlt => hyA ⟨(a, w), hlt, hwy⟩)
      refine hy ⟨(a, Circle.ofNormOne (w / 2) (by simp [hw2])), Subtype.ext (Eq.trans ?_ hwy)⟩
      exact congrArg T.solidMap (Prod.ext rfl (mul_div_cancel₀ w two_ne_zero))
    · rintro hy ⟨z, rfl⟩
      have hz : ‖(2 * (z.2 : ℂ) : ℂ)‖ = 2 := by
        rw [norm_mul, Complex.norm_ofNat, Circle.norm_coe, mul_one]
      rcases hy with ⟨m, hm, hmz⟩ | hy
      · have hm' : ‖m.2‖ < 2 := hm
        rw [T.solidMap_injective hmz, hz] at hm'
        exact lt_irrefl _ hm'
      · exact hy ⟨_, hz.le, rfl⟩
  rw [hc]
  have hx' : x ∈ A ∪ B := hc ▸ hx
  rcases hx' with hx' | hx'
  · exact nonempty_seifertFibration_connectedComponentIn hA hB hAB
      (nonempty_seifertFibration_inner hC h h0 h1 hq) hx'
  · rw [union_comm]
    exact nonempty_seifertFibration_connectedComponentIn hB hA hAB.symm
      (nonempty_seifertFibration_outer hC h h0 h1 S hS) hx'

end FurtherTheorems.GraphKnot
