/-
The local system given by one group element for each side of an ideal triangulation.
-/
import Canon.Lemmas.FockGoncharov.ReducedRoute
import Canon.Lemmas.Topology.CechHolonomy
import Mathlib.CategoryTheory.SingleObj

/-!
# Local systems from crossings of edges

A gauge for crossings `A` of the sides of an ideal triangulation gives each point of each triangle
an element `η`, the transport to the centre of the triangle, with `η g y = A (f, k) η f x` where
the point `x` of the side `k` of `f` is glued to `y`.  The interiors of the faces and the
neighbourhoods of the edges then carry local primitives, and their holonomy is a local system
whose transport inside each triangle is given by `η`.

## Main definitions and statements

* `Surface.IdealTriangulation.IsGauge`, `Surface.IdealTriangulation.gaugeFunctor`.
* `Surface.IdealTriangulation.classTransport_gaugeFunctor`: the transport inside a face.
* `Surface.IdealTriangulation.exists_classTransport_eq_prod`,
  `Surface.IdealTriangulation.functor_ext`: a local system is determined by its transport inside
  the faces.
-/

open Set Topology CategoryTheory
open Surface.IdealRealization (faceNhd edgeNhd)

noncomputable section

namespace FockGoncharov

variable {S G : Type*} [TopologicalSpace S] [Group G]

/-- The transport of a local system along a class of paths. -/
def classTransport (ρ : FundamentalGroupoid S ⥤ SingleObj G) {p q : S}
    (φ : Path.Homotopic.Quotient p q) : G :=
  ρ.map (FundamentalGroupoid.fromPath φ)

/-- The transport of a product of classes. -/
theorem classTransport_trans (ρ : FundamentalGroupoid S ⥤ SingleObj G) {p q r : S}
    (φ : Path.Homotopic.Quotient p q) (ψ : Path.Homotopic.Quotient q r) :
    classTransport ρ (φ.trans ψ) = classTransport ρ ψ * classTransport ρ φ :=
  ρ.map_comp (FundamentalGroupoid.fromPath φ) (FundamentalGroupoid.fromPath ψ)

/-- The transport of a constant path. -/
theorem classTransport_refl (ρ : FundamentalGroupoid S ⥤ SingleObj G) (p : S) :
    classTransport ρ (Path.Homotopic.Quotient.refl p) = 1 :=
  ρ.map_id _

/-- The transport of a class with renamed ends. -/
theorem classTransport_cast (ρ : FundamentalGroupoid S ⥤ SingleObj G) {p q p' q' : S}
    (φ : Path.Homotopic.Quotient p q) (hp : p' = p) (hq : q' = q) :
    classTransport ρ (φ.cast hp hq) = classTransport ρ φ := by
  subst hp hq
  simp

end FockGoncharov

open FockGoncharov (classTransport classTransport_trans classTransport_refl)

namespace Surface.IdealTriangulation

universe w

variable {S : Type*} [TopologicalSpace S] {F E : Type*} (T : IdealTriangulation S F E)
  {G : Type*} [Group G]

/-- The elements `η` are a gauge for the crossings `A`. -/
def IsGauge (A : F × Fin 3 → G) (η : F → idealTriangle → G) : Prop :=
  ∀ {f g : F} {k l : Fin 3} {x y : idealTriangle}, T.IsMate (f, k) (g, l) →
    (x : Fin 3 → ℝ) (k + 2) = 0 → (y : Fin 3 → ℝ) (l + 2) = 0 →
    T.faceMap f x = T.faceMap g y → η g y = A (f, k) * η f x

/-- The factor from a side to the chosen side of its edge. -/
def sideFactor (A : F × Fin 3 → G) (σ : E → F × Fin 3) (s : F × Fin 3) : G :=
  open Classical in if s = σ (T.side s.1 s.2) then 1 else A s

variable (A : F × Fin 3 → G) (σ : E → F × Fin 3) (η : F → idealTriangle → G)

/-- The primitive on the interior of a face. -/
def facePrimitive (f : F) (z : S) : G :=
  open Classical in if h : ∃ x, T.faceMap f x = z then η f h.choose else 1

/-- The primitive near an edge. -/
def edgePrimitive (e : E) (z : S) : G :=
  open Classical in
  if h : ∃ (s : F × Fin 3) (x : idealTriangle),
      T.faceMap s.1 x = z ∧ NearSide (x : Fin 3 → ℝ) s.2 ∧ T.side s.1 s.2 = e then
    T.sideFactor A σ h.choose * η h.choose.1 h.choose_spec.choose else 1

/-- The interiors of faces and neighbourhoods of edges. -/
def gaugeRegion : F ⊕ E → Set S :=
  Sum.elim (fun f => T.toHomeomorph.symm ⁻¹' faceNhd T.side f)
    fun e => T.toHomeomorph.symm ⁻¹' edgeNhd T.side e

variable {T}

/-- The trace of the interior of a face. -/
theorem faceMap_mem_inl {f g : F} {x : idealTriangle} :
    T.faceMap g x ∈ T.gaugeRegion (.inl f) ↔ g = f ∧ ∀ i, 0 < (x : Fin 3 → ℝ) i := by
  simpa [gaugeRegion, faceMap] using IdealRealization.mk_mem_faceNhd_iff T.sideLeTwo

/-- The trace of the neighbourhood of an edge. -/
theorem faceMap_mem_inr {e : E} {g : F} {x : idealTriangle} :
    T.faceMap g x ∈ T.gaugeRegion (.inr e) ↔
      ∃ j, NearSide (x : Fin 3 → ℝ) j ∧ T.side g j = e := by
  simpa [gaugeRegion, faceMap] using IdealRealization.mk_mem_edgeNhd_iff T.sideLeTwo

variable {A σ η}

/-- The primitive of a face on its interior. -/
theorem facePrimitive_apply {f : F} {x : idealTriangle} (hx : ∀ i, 0 < (x : Fin 3 → ℝ) i) :
    T.facePrimitive η f (T.faceMap f x) = η f x := by
  have h : ∃ y, T.faceMap f y = T.faceMap f x := ⟨x, rfl⟩
  rw [facePrimitive, dif_pos h]
  rcases T.faceMap_eq_faceMap_iff.1 h.choose_spec.symm with ⟨-, e⟩ | hg
  · rw [← e]
  · exact absurd hg (IdealRealization.not_sideGlued_of_pos (p := ⟨f, x⟩) hx)

/-- The gauge condition in terms of the factors to the chosen side. -/
theorem IsGauge.sideFactor_mul (hη : T.IsGauge A η) (hσ : ∀ e, T.side (σ e).1 (σ e).2 = e)
    {f g : F} {k l : Fin 3} {x y : idealTriangle} (hm : T.IsMate (f, k) (g, l))
    (hx : (x : Fin 3 → ℝ) (k + 2) = 0) (hy : (y : Fin 3 → ℝ) (l + 2) = 0)
    (h : T.faceMap f x = T.faceMap g y) :
    T.sideFactor A σ (f, k) * η f x = T.sideFactor A σ (g, l) * η g y := by
  have hne : σ (T.side f k) = (f, k) ∨ σ (T.side f k) = (g, l) := by
    rcases T.side_le_two (σ (T.side f k)) (f, k) (g, l) (hσ _) hm.2 with h' | h' | h'
    exacts [Or.inl h', absurd h' hm.1, Or.inr h']
  have e : T.side g l = T.side f k := hm.2.symm
  rcases hne with h' | h'
  · rw [sideFactor, sideFactor, if_pos h'.symm, e, h', if_neg (Ne.symm hm.1), one_mul]
    rw [hη hm.symm hy hx h.symm]
  · rw [sideFactor, sideFactor, e, h', if_neg hm.1, if_pos rfl, one_mul]
    exact (hη hm hx hy h).symm

/-- The primitive of an edge near it. -/
theorem edgePrimitive_apply (hη : T.IsGauge A η) (hσ : ∀ e, T.side (σ e).1 (σ e).2 = e) {g : F}
    {j : Fin 3} {x : idealTriangle} (hj : NearSide (x : Fin 3 → ℝ) j) :
    T.edgePrimitive A σ η (T.side g j) (T.faceMap g x) = T.sideFactor A σ (g, j) * η g x := by
  have h : ∃ (s : F × Fin 3) (y : idealTriangle), T.faceMap s.1 y = T.faceMap g x ∧
      NearSide (y : Fin 3 → ℝ) s.2 ∧ T.side s.1 s.2 = T.side g j := ⟨(g, j), x, rfl, hj, rfl⟩
  rw [edgePrimitive, dif_pos h]
  obtain ⟨h1, h2, -⟩ := h.choose_spec.choose_spec
  generalize h.choose_spec.choose = y at h1 h2
  generalize h.choose = s at h1 h2 ⊢
  obtain ⟨f, k⟩ := s
  dsimp only at h1 h2 ⊢
  rcases T.faceMap_eq_faceMap_iff.1 h1 with ⟨rfl, rfl⟩ | ⟨a, b, hne, hab, ha, hb, -, -⟩
  · rw [h2.unique hj]
  · obtain rfl := (nearSide_of_side y.2 ha).unique h2
    obtain rfl := (nearSide_of_side x.2 hb).unique hj
    exact hη.sideFactor_mul hσ ⟨hne, hab⟩ ha hb h1

/-- The ratio of the primitives of a face and of an edge is locally constant. -/
theorem eventually_edgePrimitive_mul_inv (hη : T.IsGauge A η)
    (hσ : ∀ e, T.side (σ e).1 (σ e).2 = e) {f : F} {e : E} {z : S}
    (hf : z ∈ T.gaugeRegion (.inl f)) (he : z ∈ T.gaugeRegion (.inr e)) :
    ∀ᶠ y in 𝓝 z, T.edgePrimitive A σ η e y * (T.facePrimitive η f y)⁻¹ =
      T.edgePrimitive A σ η e z * (T.facePrimitive η f z)⁻¹ := by
  obtain ⟨g, x, rfl⟩ := T.exists_faceMap_eq z
  obtain ⟨rfl, hx⟩ := faceMap_mem_inl.1 hf
  obtain ⟨j, hj, rfl⟩ := faceMap_mem_inr.1 he
  set W : Set S := T.toHomeomorph '' ((IdealRealization.mk T.side g) ''
      {y | NearSide (y : Fin 3 → ℝ) j ∧ ∀ i, 0 < (y : Fin 3 → ℝ) i}) with hW
  refine Filter.mem_of_superset (IsOpen.mem_nhds (s := W)
    (T.toHomeomorph.isOpenMap _ ?_) ?_) fun y hy => ?_
  · rw [IdealRealization.isOpen_iff]
    intro f
    by_cases hf' : f = g
    · subst hf'
      convert (IdealRealization.isOpen_nearSide j).inter
        (isOpen_iInter_of_finite fun i : Fin 3 => isOpen_lt continuous_const
          ((continuous_apply i).comp continuous_subtype_val) (f := fun _ : idealTriangle =>
              (0 : ℝ)))
        using 1
      ext y
      simp only [mem_image, mem_ofPred_eq, mem_inter_iff, mem_iInter, Function.comp_apply]
      refine ⟨fun ⟨w, hw, e⟩ => ?_, fun hy => ⟨y, hy, rfl⟩⟩
      rcases (IdealRealization.mk_eq_mk_iff T.sideLeTwo).1 e with ⟨-, rfl⟩ | hg
      · exact hw
      · exact absurd hg (IdealRealization.not_sideGlued_of_pos hw.2)
    · convert isOpen_empty
      refine eq_empty_of_forall_notMem fun y ⟨w, hw, e⟩ => ?_
      rcases (IdealRealization.mk_eq_mk_iff T.sideLeTwo).1 e with ⟨e', -⟩ | hg
      · exact hf' e'.symm
      · exact IdealRealization.not_sideGlued_of_pos hw.2 hg
  · exact ⟨_, ⟨x, ⟨hj, hx⟩, rfl⟩, rfl⟩
  · obtain ⟨-, ⟨w, ⟨hwj, hwpos⟩, rfl⟩, rfl⟩ := hy
    show T.edgePrimitive A σ η _ (T.faceMap g w) * (T.facePrimitive η g (T.faceMap g w))⁻¹ = _
    rw [edgePrimitive_apply hη hσ hwj, edgePrimitive_apply hη hσ hj, facePrimitive_apply hwpos,
      facePrimitive_apply hx, mul_inv_cancel_right, mul_inv_cancel_right]

variable (T) in
/-- The local primitives of a gauge. -/
def localPrimitives (hη : T.IsGauge A η) (hσ : ∀ e, T.side (σ e).1 (σ e).2 = e) :
    LocalPrimitives (F ⊕ E) S G where
  U := T.gaugeRegion
  g := Sum.elim (T.facePrimitive η) (T.edgePrimitive A σ η)
  isOpen_U a := by
    rcases a with f | e
    · exact (IdealRealization.isOpen_faceNhd T.sideLeTwo f).preimage
        T.toHomeomorph.symm.continuous
    · exact (IdealRealization.isOpen_edgeNhd T.sideLeTwo e).preimage
        T.toHomeomorph.symm.continuous
  exists_mem_U z := by
    obtain ⟨g, x, rfl⟩ := T.exists_faceMap_eq z
    by_cases h : ∀ i, 0 < (x : Fin 3 → ℝ) i
    · exact ⟨.inl g, faceMap_mem_inl.2 ⟨rfl, h⟩⟩
    · push Not at h
      obtain ⟨i, hi⟩ := h
      obtain ⟨k, hk⟩ := exists_side_of_eq_zero (le_antisymm hi (idealTriangle_nonneg x.2 i))
      exact ⟨.inr (T.side g k), faceMap_mem_inr.2 ⟨k, nearSide_of_side x.2 hk, rfl⟩⟩
  eventually_eq a b z ha hb := by
    rcases a with f | e <;> rcases b with f' | e'
    · obtain ⟨g, x, rfl⟩ := T.exists_faceMap_eq z
      obtain rfl := (faceMap_mem_inl.1 ha).1
      obtain rfl := (faceMap_mem_inl.1 hb).1
      exact ⟨univ, Filter.univ_mem, fun _ _ _ _ => by simp⟩
    · exact ⟨_, eventually_edgePrimitive_mul_inv hη hσ ha hb, fun y hy _ _ => hy⟩
    · refine ⟨_, eventually_edgePrimitive_mul_inv hη hσ hb ha, fun y hy _ _ => ?_⟩
      simpa only [mul_inv_rev, inv_inv] using! congrArg (·⁻¹) hy
    · obtain ⟨g, x, rfl⟩ := T.exists_faceMap_eq z
      obtain ⟨j, hj, rfl⟩ := faceMap_mem_inr.1 ha
      obtain ⟨j', hj', rfl⟩ := faceMap_mem_inr.1 hb
      obtain rfl := hj.unique hj'
      exact ⟨univ, Filter.univ_mem, fun _ _ _ _ => by simp⟩

variable (T) in
/-- **The local system of a gauge.** -/
def gaugeFunctor (hη : T.IsGauge A η) (hσ : ∀ e, T.side (σ e).1 (σ e).2 = e) :
    FundamentalGroupoid S ⥤ SingleObj G where
  obj _ := SingleObj.star _
  map φ := ((T.localPrimitives hη hσ).holQuotient φ : G)⁻¹
  map_id x := by
    show ((T.localPrimitives hη hσ).holQuotient (Path.Homotopic.Quotient.refl x.as))⁻¹ = _
    rw [← Path.Homotopic.Quotient.mk_refl, LocalPrimitives.holQuotient_mk,
      LocalPrimitives.hol_refl, inv_one]
    rfl
  map_comp {x y z} φ ψ := by
    induction φ using Path.Homotopic.Quotient.ind with | mk φ => ?_
    induction ψ using Path.Homotopic.Quotient.ind with | mk ψ => ?_
    show ((T.localPrimitives hη hσ).hol (φ.trans ψ))⁻¹ =
      ((T.localPrimitives hη hσ).hol ψ)⁻¹ * ((T.localPrimitives hη hσ).hol φ)⁻¹
    rw [LocalPrimitives.hol_trans, mul_inv_rev]

/-- The transport of the local system of a gauge along a path. -/
theorem classTransport_gaugeFunctor_mk (hη : T.IsGauge A η)
    (hσ : ∀ e, T.side (σ e).1 (σ e).2 = e) {p q : S} (γ : Path p q) :
    classTransport (T.gaugeFunctor hη hσ) (Path.Homotopic.Quotient.mk γ) =
      ((T.localPrimitives hη hσ).hol γ)⁻¹ :=
  rfl

/-- **The transport inside a face.** -/
theorem classTransport_gaugeFunctor (hη : T.IsGauge A η)
    (hσ : ∀ e, T.side (σ e).1 (σ e).2 = e) (f : F) (x y : idealTriangle) :
    classTransport (T.gaugeFunctor hη hσ) (T.faceClass f x y) = (η f y)⁻¹ * η f x := by
  set ρ := T.gaugeFunctor hη hσ
  have trans' : ∀ a b c, classTransport ρ (T.faceClass f a c) =
      classTransport ρ (T.faceClass f b c) * classTransport ρ (T.faceClass f a b) :=
    fun a b c => by rw [← classTransport_trans, T.faceClass_trans]
  have interior : ∀ {a b : idealTriangle}, (∀ i, 0 < (a : Fin 3 → ℝ) i) →
      (∀ i, 0 < (b : Fin 3 → ℝ) i) →
      classTransport ρ (T.faceClass f a b) = (η f b)⁻¹ * η f a := fun {a b} ha hb => by
    refine (classTransport_gaugeFunctor_mk hη hσ _).trans ?_
    rw [LocalPrimitives.hol_eq_of_forall_mem _ (.inl f) _ fun t => ?_]
    · show ((T.facePrimitive η f (T.faceMap f a))⁻¹ * T.facePrimitive η f (T.faceMap f b))⁻¹ = _
      rw [facePrimitive_apply ha, facePrimitive_apply hb, mul_inv_rev, inv_inv]
    · refine faceMap_mem_inl.2 ⟨rfl, fun i => ?_⟩
      show 0 < ((1 - (t : ℝ)) • (a : Fin 3 → ℝ) + (t : ℝ) • (b : Fin 3 → ℝ)) i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rcases t.2.1.eq_or_lt with h | h
      · rw [← h]; linarith [ha i]
      · nlinarith [ha i, hb i, t.2.2]
  let c : idealTriangle := ⟨fun _ => 1 / 3, ⟨fun _ => by norm_num, by simp⟩, fun _ => by norm_num⟩
  have hc : ∀ i, 0 < (c : Fin 3 → ℝ) i := fun _ => by norm_num [c]
  have toCentre : ∀ a, classTransport ρ (T.faceClass f a c) = (η f c)⁻¹ * η f a ∧
      classTransport ρ (T.faceClass f c a) = (η f a)⁻¹ * η f c := fun a => by
    by_cases ha : ∀ i, 0 < (a : Fin 3 → ℝ) i
    · exact ⟨interior ha hc, interior hc ha⟩
    push Not at ha
    obtain ⟨i, hi⟩ := ha
    obtain ⟨k, hk⟩ := exists_side_of_eq_zero (le_antisymm hi (idealTriangle_nonneg a.2 i))
    obtain ⟨hka, hka'⟩ := idealTriangle_pos_of_side a.2 hk
    set b := trianglePath a c ⟨1 / 2, by norm_num, by norm_num⟩
    have hbv : ∀ i, (b : Fin 3 → ℝ) i = (a : Fin 3 → ℝ) i / 2 + 1 / 6 := fun i => by
      show ((1 - (1 / 2 : ℝ)) • (a : Fin 3 → ℝ) + (1 / 2 : ℝ) • (c : Fin 3 → ℝ)) i = _
      simp [c]
      ring
    have hb : ∀ i, 0 < (b : Fin 3 → ℝ) i := fun i => by
      rw [hbv]
      linarith [idealTriangle_nonneg a.2 i]
    have hbk : NearSide (b : Fin 3 → ℝ) k := ⟨by rw [hbv, hbv, hk]; linarith,
      by rw [hbv, hbv, hk]; linarith⟩
    have near : ∀ {p q : idealTriangle}, NearSide (p : Fin 3 → ℝ) k →
        NearSide (q : Fin 3 → ℝ) k →
        classTransport ρ (T.faceClass f p q) = (η f q)⁻¹ * η f p := fun {p q} hp hq => by
      refine (classTransport_gaugeFunctor_mk hη hσ _).trans ?_
      rw [LocalPrimitives.hol_eq_of_forall_mem _ (.inr (T.side f k)) _ fun t =>
        faceMap_mem_inr.2 ⟨k, nearSide_trianglePath hp hq t, rfl⟩]
      show ((T.edgePrimitive A σ η _ (T.faceMap f p))⁻¹ *
        T.edgePrimitive A σ η _ (T.faceMap f q))⁻¹ = _
      rw [edgePrimitive_apply hη hσ hp, edgePrimitive_apply hη hσ hq]
      group
    have hak := nearSide_of_side a.2 hk
    refine ⟨?_, ?_⟩
    · rw [trans' a b c, interior hb hc, near hak hbk]
      group
    · rw [trans' c b a, interior hc hb, near hbk hak]
      group
  rw [trans' x c y, (toCentre y).2, (toCentre x).1]
  group

/-- A class of paths has the transport of a product of segments inside faces, one product for
all local systems with all groups. -/
theorem exists_classTransport_eq_prod {p q : S} (φ : Path.Homotopic.Quotient p q) :
    ∃ l : List (F × idealTriangle × idealTriangle),
      ∀ (G : Type w) [Group G] (ρ : FundamentalGroupoid S ⥤ SingleObj G),
      classTransport ρ φ =
        (l.map fun s => classTransport ρ (T.faceClass s.1 s.2.1 s.2.2)).prod := by
  let W : ∀ {p q : S}, Path.Homotopic.Quotient p q → Prop := fun ψ =>
    ∃ l : List (F × idealTriangle × idealTriangle),
      ∀ (G : Type w) [Group G] (ρ : FundamentalGroupoid S ⥤ SingleObj G),
      classTransport ρ ψ = (l.map fun s => classTransport ρ (T.faceClass s.1 s.2.1 s.2.2)).prod
  have htrans : ∀ {p q r : S} {φ : Path.Homotopic.Quotient p q} {ψ : Path.Homotopic.Quotient q r},
      W φ → W ψ → W (φ.trans ψ) := fun ⟨l, hl⟩ ⟨l', hl'⟩ =>
    ⟨l' ++ l, fun G _ ρ => by rw [classTransport_trans, hl, hl', List.map_append, List.prod_append]⟩
  have hin : ∀ (f : F) (x y : idealTriangle) {p q : S} (hp : p = T.faceMap f x)
      (hq : q = T.faceMap f y), W (T.pathIn f x y hp hq) := by
    rintro f x y p q rfl rfl
    exact ⟨[(f, x, y)], fun G _ ρ => (mul_one _).symm⟩
  have hroute : ∀ {p q : S} {l} {φ : Path.Homotopic.Quotient p q}, T.IsRoute p q l φ → W φ := by
    intro p q l φ hφ
    induction hφ with
    | nil => exact ⟨[], fun G _ ρ => classTransport_refl ρ _⟩
    | cons f a b hl hφ ih => exact htrans (hin f (triangleMid a) (triangleMid b) rfl rfl) ih
  have htail : ∀ {p : S} {s : F × Fin 3} (φ : Path.Homotopic.Quotient p (T.sideMid s)), W φ := by
    intro p s φ
    induction φ using Path.Homotopic.Quotient.ind with | mk γ => ?_
    obtain ⟨f, x, hx⟩ := T.exists_faceMap_eq p
    obtain ⟨hp, ψ, ⟨l, hl, -⟩, e⟩ := exists_reducedRoute_from γ hx.symm 0
    rw [e]
    exact htrans (hin f x (triangleMid 0) hp rfl) (hroute hl)
  obtain ⟨g, y, rfl⟩ := T.exists_faceMap_eq q
  obtain ⟨l, hl⟩ := htail (s := (g, 0)) (φ.trans (T.faceClass g y (triangleMid 0)))
  refine ⟨(g, triangleMid 0, y) :: l, fun G _ ρ => ?_⟩
  rw [List.map_cons, List.prod_cons, ← hl]
  erw [classTransport_trans, ← mul_assoc, ← classTransport_trans, T.faceClass_trans,
    T.faceClass_self, classTransport_refl, one_mul]

/-- **A local system is determined by its transport inside the faces.** -/
theorem functor_ext {ρ ρ' : FundamentalGroupoid S ⥤ SingleObj G}
    (h : ∀ f x y, classTransport ρ (T.faceClass f x y) =
      classTransport ρ' (T.faceClass f x y)) {p q : S} (φ : Path.Homotopic.Quotient p q) :
    classTransport ρ φ = classTransport ρ' φ := by
  obtain ⟨l, hl⟩ := T.exists_classTransport_eq_prod φ
  rw [hl G ρ, hl G ρ']
  simp only [h]

end Surface.IdealTriangulation

end
