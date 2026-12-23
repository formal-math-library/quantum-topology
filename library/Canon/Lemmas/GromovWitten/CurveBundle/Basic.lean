/-
Vector bundles over the moduli spaces of stable curves.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Charts.Model.Final

/-!
# Curve bundles

A vector bundle over the moduli space `M̄_{g,n}` as an orbifold is given by the curves: a vector
space for every stable curve, a linear isomorphism for every isomorphism of curves, and frames over
the model families in which the isomorphisms have continuous matrices.  The vector spaces are
graded: a scalar `t` acts on the coordinate `i` of a frame by `t ^ w i`.

## Main definitions

* `GromovWitten.IsModelLimit`: curves of a model family tending to one of its members, by maps.
* `GromovWitten.TendsToIsoBy`: isomorphisms of converging curves tend to one of their limits.
* `GromovWitten.CurveBundle`: the bundles; `GromovWitten.CurveBundle.Total`: the total space.

## Main results

* `GromovWitten.CurveBundle.Total.mk_eq_mk_iff`, `GromovWitten.CurveBundle.Total.continuous_iff`.
-/

open Set Filter Topology StableMappingClass.Moduli

noncomputable section

namespace GromovWitten

variable {g n : ℕ}

/-- The curves of a model family at the parameters `p k` tend to the curve at `a` by the maps `h k`:
these are nearly conformal off smaller and smaller discs at the special points, and in the end the
identity at the test points and translations near the marks. -/
structure IsModelLimit {C : StableNodalCurve g n} (F : CoverDiscs C)
    (hN : ∃ f P r, F.Normalises f P r) (a : Fin F.paramDim → ℂ) (p : ℕ → Fin F.paramDim → ℂ)
    (h : ∀ k, (F.curveFamily hN a).carrier → (F.curveFamily hN (p k)).carrier) : Prop where
  tendsto : Tendsto p atTop (𝓝 a)
  isNearlyWithinBy : ∃ z, IsCoordinateSystem (specialPoint (F.curveFamily hN a)) z ∧
    ∀ r ∈ Ioc (0 : ℝ) 1, ∀ ε > (0 : ℝ), ∀ᶠ k in atTop,
      IsNearlyWithinBy z r ε (F.curveFamily hN (p k)) (h k)
  apply_corePoint : ∀ᶠ k in atTop, ∀ x ∈ F.testSet (3 / 2),
    h k (F.corePoint (F.familyParam a) (F.norm_familyParam_lt a) x) =
      F.corePoint (F.familyParam (p k)) (F.norm_familyParam_lt (p k)) x
  apply_mark : ∀ᶠ k in atTop, ∀ i, ∀ z : ℂ, ‖z‖ ≤ 1 / 4 →
    h k (F.corePoint (F.familyParam a) (F.norm_familyParam_lt a) ((F.coord (.inr i)).symm z)) =
      F.corePoint (F.familyParam (p k)) (F.norm_familyParam_lt (p k)) ((F.coord (.inr i)).symm
        (z + ((F.familyParam (p k)).2.2 i - (F.familyParam a).2.2 i)))

/-- The maps `e k`, read by the maps `h k` and `h' k`, tend to `γ` off the special points. -/
def TendsToIsoBy {C C' : StableNodalCurve g n} {D D' : ℕ → StableNodalCurve g n}
    (h : ∀ k, C.carrier → (D k).carrier) (h' : ∀ k, C'.carrier → (D' k).carrier)
    (e : ∀ k, (D k).carrier → (D' k).carrier) (γ : C.carrier → C'.carrier) : Prop :=
  ∀ x ∉ C.branchSet ∪ range C.mark, ∀ V ∈ 𝓝 (γ x), ∃ N ∈ 𝓝 x,
    ∀ᶠ k in atTop, MapsTo (fun y => e k (h k y)) N (h' k '' V)

/-- A graded vector bundle over the moduli space of stable curves, as an orbifold: a vector space
for every curve, functorial in isomorphisms, with frames over the model families near their centres
in which converging isomorphisms have converging matrices. -/
structure CurveBundle (g n : ℕ) {ι : Type} (w : ι → ℕ) where
  /-- The vector space of a curve. -/
  fibre : StableNodalCurve g n → Type
  [addCommGroup : ∀ C, AddCommGroup (fibre C)]
  [module : ∀ C, Module ℂ (fibre C)]
  /-- The action of the scalars given by the grading. -/
  dilate : ∀ C, ℂ → fibre C →ₗ[ℂ] fibre C
  /-- The linear isomorphism of an isomorphism of curves. -/
  map : ∀ {C C' : StableNodalCurve g n} (e : RiemannSurface.Biholomorph C.carrier C'.carrier),
    IsNodalIso C C' e → fibre C ≃ₗ[ℂ] fibre C'
  map_trans : ∀ {C C' C'' : StableNodalCurve g n}
    (e : RiemannSurface.Biholomorph C.carrier C'.carrier)
    (e' : RiemannSurface.Biholomorph C'.carrier C''.carrier) (he : IsNodalIso C C' e)
    (he' : IsNodalIso C' C'' e') (v : fibre C),
    map (biholTrans e e') (he.trans he') v = map e' he' (map e he v)
  map_dilate : ∀ {C C' : StableNodalCurve g n}
    (e : RiemannSurface.Biholomorph C.carrier C'.carrier) (he : IsNodalIso C C' e) (t : ℂ)
    (v : fibre C), map e he (dilate C t v) = dilate C' t (map e he v)
  /-- The parameters of a model family over which the frame is continuous. -/
  domain : ∀ {C : StableNodalCurve g n} (F : CoverDiscs C), (∃ f P r, F.Normalises f P r) →
    Set (Fin F.paramDim → ℂ)
  isOpen_domain : ∀ {C : StableNodalCurve g n} (F : CoverDiscs C) (hN), IsOpen (domain F hN)
  zero_mem_domain : ∀ {C : StableNodalCurve g n} (F : CoverDiscs C) (hN), 0 ∈ domain F hN
  /-- The coordinates of the fibres over a model family. -/
  frame : ∀ {C : StableNodalCurve g n} (F : CoverDiscs C) (hN) (a : Fin F.paramDim → ℂ),
    fibre (F.curveFamily hN a) ≃ₗ[ℂ] (ι → ℂ)
  frame_dilate : ∀ {C : StableNodalCurve g n} (F : CoverDiscs C) (hN) (a : Fin F.paramDim → ℂ)
    (t : ℂ) (v) (i : ι), frame F hN a (dilate _ t v) i = t ^ w i * frame F hN a v i
  tendsto_frame : ∀ {C C' : StableNodalCurve g n} (F : CoverDiscs C) (hN) (F' : CoverDiscs C')
    (hN'), ∀ a ∈ domain F hN, ∀ a' ∈ domain F' hN', ∀ p p' h h', IsModelLimit F hN a p h →
    IsModelLimit F' hN' a' p' h' → ∀ (e : ∀ k, RiemannSurface.Biholomorph
      (F.curveFamily hN (p k)).carrier (F'.curveFamily hN' (p' k)).carrier)
    (he : ∀ k, IsNodalIso _ _ (e k)) (γ : RiemannSurface.Biholomorph
      (F.curveFamily hN a).carrier (F'.curveFamily hN' a').carrier) (hγ : IsNodalIso _ _ γ),
    TendsToIsoBy h h' (fun k => ⇑(e k).toEquiv) ⇑γ.toEquiv → ∀ y : ι → ℂ,
      Tendsto (fun k => frame F' hN' (p' k) (map (e k) (he k) ((frame F hN (p k)).symm y))) atTop
        (𝓝 (frame F' hN' a' (map γ hγ ((frame F hN a).symm y))))

namespace CurveBundle

variable {ι : Type} {w : ι → ℕ} (V : CurveBundle g n w)

instance (C : StableNodalCurve g n) : AddCommGroup (V.fibre C) :=
  V.addCommGroup C

instance (C : StableNodalCurve g n) : Module ℂ (V.fibre C) :=
  V.module C

/-- The parameters of a model family over which there are curves and the frame is continuous. -/
def base {C : StableNodalCurve g n} (F : CoverDiscs C) (hN : ∃ f P r, F.Normalises f P r) :
    Set (Fin F.paramDim → ℂ) :=
  V.domain F hN ∩ {a | ‖F.paramEquiv a‖ < 1 / 8}

/-- The identity of a curve gives the identity. -/
@[simp]
theorem map_refl (C : StableNodalCurve g n) (v : V.fibre C) :
    V.map (biholRefl C.carrier) (isNodalIso_refl C) v = v :=
  (V.map _ (isNodalIso_refl C)).injective
    (V.map_trans _ _ (isNodalIso_refl C) (isNodalIso_refl C) v).symm

/-- The inverse of an isomorphism gives the inverse. -/
@[simp]
theorem map_symm_map {C C' : StableNodalCurve g n}
    {e : RiemannSurface.Biholomorph C.carrier C'.carrier} (he : IsNodalIso C C' e) (v : V.fibre C) :
    V.map (biholSymm e) he.symm (V.map e he v) = v := by
  rw [← V.map_trans]
  have h : biholTrans e (biholSymm e) = biholRefl C.carrier :=
    biholomorph_toEquiv_injective e.toEquiv.self_trans_symm
  simp only [h, map_refl]

/-- The inverse of an isomorphism gives the inverse. -/
@[simp]
theorem map_map_symm {C C' : StableNodalCurve g n}
    {e : RiemannSurface.Biholomorph C.carrier C'.carrier} (he : IsNodalIso C C' e)
    (v : V.fibre C') : V.map e he (V.map (biholSymm e) he.symm v) = v :=
  V.map_symm_map he.symm v

/-- Vectors of the fibres up to isomorphisms of curves. -/
instance setoid : Setoid (Σ C, V.fibre C) where
  r x y := ∃ e, ∃ he : IsNodalIso x.1 y.1 e, V.map e he x.2 = y.2
  iseqv := ⟨fun x => ⟨_, isNodalIso_refl x.1, V.map_refl x.1 x.2⟩,
    fun ⟨_, he, h⟩ => ⟨_, he.symm, by rw [← h, V.map_symm_map]⟩,
    fun ⟨_, he, h⟩ ⟨_, he', h'⟩ => ⟨_, he.trans he', by rw [V.map_trans _ _ he he', h, h']⟩⟩

/-- The total space of a curve bundle: curves with a vector of their fibre, up to isomorphism. -/
def Total : Type 1 :=
  Quotient V.setoid

namespace Total

variable {V}

/-- The class of a curve with a vector. -/
def mk {C : StableNodalCurve g n} (v : V.fibre C) : V.Total :=
  Quotient.mk _ ⟨C, v⟩

theorem mk_eq_mk_iff {C C' : StableNodalCurve g n} {v : V.fibre C} {v' : V.fibre C'} :
    mk v = mk v' ↔ ∃ e, ∃ he : IsNodalIso C C' e, V.map e he v = v' :=
  Quotient.eq

theorem exists_mk (x : V.Total) : ∃ C, ∃ v : V.fibre C, mk v = x :=
  Quotient.inductionOn x fun ⟨C, v⟩ => ⟨C, v, rfl⟩

/-- The curve of a point of the total space. -/
def proj (x : V.Total) : StableNodalCurve.Moduli g n :=
  Quotient.liftOn x (fun x => StableNodalCurve.Moduli.mk x.1)
    fun _ _ ⟨e, he, _⟩ => StableMappingClass.Moduli.mk_eq_mk_iff.2 ⟨e, he⟩

@[simp]
theorem proj_mk {C : StableNodalCurve g n} (v : V.fibre C) :
    proj (mk v) = StableNodalCurve.Moduli.mk C :=
  rfl

/-- The action of the scalars. -/
instance : SMul ℂ V.Total where
  smul t x := Quotient.liftOn x (fun x => mk (V.dilate x.1 t x.2)) fun _ _ ⟨e, he, h⟩ =>
    mk_eq_mk_iff.2 ⟨e, he, by rw [V.map_dilate, h]⟩

@[simp]
theorem smul_mk (t : ℂ) {C : StableNodalCurve g n} (v : V.fibre C) :
    t • mk v = mk (V.dilate C t v) :=
  rfl

variable (V) in
/-- The point of the total space over a parameter of a model family with given coordinates. -/
def ofFrame {C : StableNodalCurve g n} (F : CoverDiscs C) (hN : ∃ f P r, F.Normalises f P r)
    (q : (Fin F.paramDim → ℂ) × (ι → ℂ)) : V.Total :=
  mk ((V.frame F hN q.1).symm q.2)

/-- The finest topology for which the frames give continuous maps. -/
instance : TopologicalSpace V.Total :=
  ⨆ (C : StableNodalCurve g n) (F : CoverDiscs C) (hN : ∃ f P r, F.Normalises f P r),
    .coinduced (fun q : V.base F hN ×ˢ (univ : Set (ι → ℂ)) => ofFrame V F hN q) inferInstance

/-- A map out of the total space is continuous exactly when it is so in every frame. -/
theorem continuous_iff {Z : Type*} [TopologicalSpace Z] {f : V.Total → Z} :
    Continuous f ↔ ∀ (C : StableNodalCurve g n) (F : CoverDiscs C) (hN),
      ContinuousOn (fun q => f (ofFrame V F hN q)) (V.base F hN ×ˢ univ) := by
  simp only [continuous_iSup_dom, continuous_coinduced_dom, continuousOn_iff_continuous_domRestrict]
  rfl

end Total

end CurveBundle

end GromovWitten
