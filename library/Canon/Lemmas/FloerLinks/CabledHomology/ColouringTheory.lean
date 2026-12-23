/-
The lasagna algebra of colourings of components, a state sum of level one.
-/
import Canon.Lasagna.Theory
import Canon.Lemmas.Lasagna.ConstantTheory
import Canon.Lemmas.Lasagna.Decomposition.LinkEuler
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.LocallyConstant.Basic

/-!
# The lasagna algebra of colourings

Fix a finite set `C` of colours.  The module of a link consists, in bidegree `0`, of the functions
on the colourings of its components by `C`.  A diagram takes such functions on its inner links to
the function whose value at a colouring of the outer link is the sum, over the colourings of the
surface that extend it, of the products of the values on the inner links.  This is the
two-dimensional field theory of the commutative algebra `R^C`, for `N = 1`.  Unlike in the
rank-one theory, exchanging components moves classes.

## Main definitions

* `FloerLinks.ColouringTheory.stateSum`: the sum over the colourings of a surface.
* `FloerLinks.ColouringTheory.colouringTheory C R`: the lasagna algebra.
-/

open scoped Manifold ContDiff Topology DirectSum
open Metric Set

noncomputable section

namespace FloerLinks.ColouringTheory

open Lasagna

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The unit sphere of `ℝ⁴`. -/
private abbrev S3 : Set E4 := sphere 0 1


variable {C : Type} [Finite C] {R : Type} [CommRing R] {ι : Type}

/-- A compact locally connected space has finitely many colourings. -/
theorem finite_colouring (X : Type) [TopologicalSpace X] [CompactSpace X]
    [LocallyConnectedSpace X] : Finite (LocallyConstant X C) := by
  refine Finite.of_injective
    (fun (f : LocallyConstant X C) (q : ConnectedComponents X) => f q.out) fun f g h => ?_
  ext x
  have hx : ∀ k : LocallyConstant X C, k x = k (ConnectedComponents.mk x).out := fun k =>
    k.isLocallyConstant.apply_eq_of_isPreconnected isPreconnected_connectedComponent
      mem_connectedComponent (ConnectedComponents.coe_eq_coe'.1 (Quotient.out_eq _))
  rw [hx f, hx g]
  exact congrFun h _

/-- The points of a surface in `ℝ⁴` form a compact set with open components. -/
theorem compactSpace_carrier (S : Surface (𝓡 4) E4) :
    CompactSpace S.carrier ∧ LocallyConnectedSpace S.carrier := by
  obtain ⟨X, _, _, _, _, _, oX, i, ν, hi, hinj, -, -, -, -, hcar, -⟩ := S.exists_parametrization'
  have : LocallyConnectedSpace X := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) X
  let e : X ≃ₜ S.carrier :=
    ((hi.continuous.isClosedEmbedding hinj).isEmbedding.toHomeomorph).trans
      (Homeomorph.setCongr hcar.symm)
  exact ⟨e.compactSpace, e.symm.locallyConnectedSpace⟩

/-- A surface has finitely many colourings. -/
instance finite_surfaceColouring (S : Surface (𝓡 4) E4) :
    Finite (LocallyConstant S.carrier C) :=
  have := (compactSpace_carrier S).1
  have := (compactSpace_carrier S).2
  finite_colouring _

/-- The parametrisation of the boundary sphere of a ball is continuous. -/
theorem continuous_sphereMap (φ : Ball (Manifold.Orientation.euclidean 4)) :
    Continuous φ.sphereMap := by
  obtain ⟨U, -, hU, hc, -⟩ := φ.exists_open'
  exact hc.continuousOn.comp_continuous continuous_subtype_val fun p => hU (sphere_subset_closedBall p.2)

/-- A continuous map as a map between two sets. -/
def restriction {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {A : Set X} {B : Set Y}
    (j : X → Y) (hj : Continuous j) (h : MapsTo j A B) : C(A, B) :=
  ⟨h.restrict j A B, hj.restrict h⟩

variable {L : ι → SphereLink} {T : SphereLink}

section Boundary

variable [Finite ι] (D : Diagram L T)

/-- The output link lies on the surface. -/
theorem mapsTo_out : MapsTo (Subtype.val : S3 → E4) T.carrier D.surface.carrier := fun p hp =>
  (D.crosses_standard'.1.symm.subset ⟨p, hp, rfl⟩).1

/-- The input links lie on the surface. -/
theorem mapsTo_inp (i : ι) : MapsTo (D.ball i).sphereMap (L i).carrier D.surface.carrier :=
  fun p hp => ((D.inter_image' i).symm.subset ⟨p, hp, rfl⟩).1

/-- The colouring of the output link given by one of the surface. -/
def out (f : LocallyConstant D.surface.carrier C) : LocallyConstant T.carrier C :=
  f.comap (restriction _ continuous_subtype_val (mapsTo_out D))

/-- The colouring of an input link given by one of the surface. -/
def inp (i : ι) (f : LocallyConstant D.surface.carrier C) : LocallyConstant (L i).carrier C :=
  f.comap (restriction _ (continuous_sphereMap _) (mapsTo_inp D i))

omit [Finite C] in
theorem out_apply (f : LocallyConstant D.surface.carrier C) (p : T.carrier) :
    out D f p = f ⟨(p : S3), mapsTo_out D p.2⟩ := rfl

omit [Finite C] in
theorem inp_apply (i : ι) (f : LocallyConstant D.surface.carrier C) (p : (L i).carrier) :
    inp D i f p = f ⟨(D.ball i).sphereMap p, mapsTo_inp D i p.2⟩ := rfl

/-- The colourings of the surface that extend one of the output link. -/
def extensions (c : LocallyConstant T.carrier C) :
    Finset (LocallyConstant D.surface.carrier C) :=
  (Set.toFinite {f | out D f = c}).toFinset

theorem mem_extensions {c : LocallyConstant T.carrier C}
    {f : LocallyConstant D.surface.carrier C} : f ∈ extensions D c ↔ out D f = c :=
  Set.Finite.mem_toFinset _

end Boundary

variable [Fintype ι]

/-- **The sum over the colourings of a surface** that extend a colouring of the output link, of
the products of the values of functions on the colourings of the input links. -/
def stateSum (D : Diagram L T) (u : ∀ i, LocallyConstant (L i).carrier C → R)
    (c : LocallyConstant T.carrier C) : R :=
  ∑ f ∈ extensions D c, ∏ i, u i (inp D i f)

/-- A function that vanishes makes the sum vanish. -/
theorem stateSum_eq_zero (D : Diagram L T) {u : ∀ i, LocallyConstant (L i).carrier C → R} {i : ι}
    (hi : u i = 0) (c : LocallyConstant T.carrier C) : stateSum D u c = 0 :=
  Finset.sum_eq_zero fun f _ => Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

/-- **Surfaces homeomorphic along the boundary have the same sums.** -/
theorem stateSum_congr {ι' : Type} [Fintype ι'] {L' : ι' → SphereLink} {T' : SphereLink}
    (D : Diagram L T) (D' : Diagram L' T') (h : E4 → E4) (hh : Continuous h)
    (hinj : InjOn h D.surface.carrier) (hc : h '' D.surface.carrier = D'.surface.carrier)
    (e : ι ≃ ι') (g : ι → S3 → S3) (hg : ∀ i, Continuous (g i))
    (hgL : ∀ i, MapsTo (g i) (L i).carrier (L' (e i)).carrier)
    (hi : ∀ i, ∀ p ∈ (L i).carrier, h ((D.ball i).sphereMap p) = (D'.ball (e i)).sphereMap (g i p))
    (g₀ : S3 → S3) (hg₀ : Continuous g₀) (hg₀T : g₀ '' T.carrier = T'.carrier)
    (ho : ∀ p ∈ T.carrier, h p = g₀ p) (u : ∀ i, LocallyConstant (L i).carrier C → R)
    (u' : ∀ i, LocallyConstant (L' i).carrier C → R)
    (hu : ∀ i c, u' (e i) c = u i (c.comap (restriction _ (hg i) (hgL i))))
    (c' : LocallyConstant T'.carrier C) :
    stateSum D' u' c' =
      stateSum D u (c'.comap (restriction _ hg₀ fun p hp => hg₀T.subset ⟨p, hp, rfl⟩)) := by
  have := (compactSpace_carrier D.surface).1
  let j : C(D.surface.carrier, D'.surface.carrier) :=
    restriction h hh fun x hx => hc.subset ⟨x, hx, rfl⟩
  have jinj : Function.Injective j := fun x y he =>
    Subtype.ext (hinj x.2 y.2 (congrArg Subtype.val he))
  have jsurj : Function.Surjective j := fun y => by
    obtain ⟨x, hx, e⟩ := hc.symm.subset y.2
    exact ⟨⟨x, hx⟩, Subtype.ext e⟩
  let H : D.surface.carrier ≃ₜ D'.surface.carrier :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective j ⟨jinj, jsurj⟩) j.continuous
  have hHj : ∀ x, H x = j x := fun x => rfl
  have hout : ∀ (f : LocallyConstant D'.surface.carrier C) (p : T.carrier),
      out D (f.comap j) p = out D' f ⟨g₀ p, hg₀T.subset ⟨p, p.2, rfl⟩⟩ := fun f p =>
    congrArg f (Subtype.ext (ho p p.2))
  refine Finset.sum_bij' (fun f _ => f.comap j) (fun f _ => f.comap ⟨H.symm, H.symm.continuous⟩)
    (fun f hf => (mem_extensions D).2 ?_) (fun f hf => (mem_extensions D').2 ?_)
    (fun f _ => ?_) (fun f _ => ?_) fun f _ => ?_
  · ext p
    rw [hout, (mem_extensions D').1 hf]
    rfl
  · ext q
    obtain ⟨p, hp, hq⟩ := hg₀T.symm.subset q.2
    have h1 := congrArg (fun k : LocallyConstant T.carrier C => k ⟨p, hp⟩) ((mem_extensions D).1 hf)
    refine Eq.trans (congrArg f ?_) (h1.trans (congrArg c' (Subtype.ext hq)))
    refine H.injective ((H.apply_symm_apply _).trans ((hHj _).trans ?_).symm)
    exact Subtype.ext ((ho p hp).trans (congrArg Subtype.val hq))
  · ext y
    exact congrArg f ((hHj _).symm.trans (H.apply_symm_apply y))
  · ext x
    exact congrArg f ((congrArg H.symm (hHj x).symm).trans (H.symm_apply_apply x))
  · refine (e.prod_comp fun i => u' i (inp D' i f)).symm.trans
      (Finset.prod_congr rfl fun i _ => ?_)
    rw [hu]
    congr 1
    ext p
    exact congrArg f (Subtype.ext (hi i p p.2).symm)

/-- The bidegree-`p` part of the module of a link: functions on its colourings in bidegree `0`,
zero elsewhere. -/
abbrev Part (C R : Type) (K : SphereLink) (p : ℤ × ℤ) : Type :=
  LocallyConstant K.carrier C → ConstantTheory.Line R p

variable (C R) in
/-- The values of a class. -/
def values (K : SphereLink) (p : ℤ × ℤ) :
    Part C R K p →ₗ[R] (LocallyConstant K.carrier C → R) :=
  (ConstantTheory.coefficient R p).compLeft _

omit [Finite C] in
theorem values_apply {K : SphereLink} {p : ℤ × ℤ} (x : Part C R K p)
    (c : LocallyConstant K.carrier C) : values C R K p x c = ConstantTheory.coefficient R p (x c) :=
  rfl

omit [Finite C] in
theorem values_of_ne {K : SphereLink} {p : ℤ × ℤ} (hp : p ≠ 0) (x : Part C R K p) :
    values C R K p x = 0 := funext fun c => ConstantTheory.coefficient_of_ne R hp (x c)

omit [Finite C] in
theorem eq_of_values_eq {K : SphereLink} {p : ℤ × ℤ} {x y : Part C R K p}
    (h : values C R K p x = values C R K p y) : x = y := funext fun c => by
  rw [← ConstantTheory.scalar_coefficient R p (x c), ← ConstantTheory.scalar_coefficient R p (y c)]
  exact congrArg _ (congrFun h c)

omit [Finite C] in
/-- **Classes with the same values are equal in the sum of all bidegrees.** -/
theorem of_eq_of_values_eq {K : SphereLink} {a b : ℤ × ℤ} {x : Part C R K a} {y : Part C R K b}
    (h : values C R K a x = values C R K b y) :
    DirectSum.of (Part C R K) a x = DirectSum.of (Part C R K) b y := by
  rcases eq_or_ne a b with rfl | hab
  · rw [eq_of_values_eq h]
  · have h0 : values C R K a x = 0 ∧ values C R K b y = 0 := by
      rcases eq_or_ne a 0 with rfl | ha
      · exact ⟨h.trans (values_of_ne hab.symm y), values_of_ne hab.symm y⟩
      · exact ⟨values_of_ne ha x, h.symm.trans (values_of_ne ha x)⟩
    rw [eq_of_values_eq (x := x) (y := 0) (by simp [h0.1]),
      eq_of_values_eq (x := y) (y := 0) (by simp [h0.2]), map_zero, map_zero]

omit [Finite C] in
/-- Classes that are equal in the sum of all bidegrees have the same values. -/
theorem values_eq_of_of_eq {K : SphereLink} {a b : ℤ × ℤ} {x : Part C R K a} {y : Part C R K b}
    (h : DirectSum.of (Part C R K) a x = DirectSum.of (Part C R K) b y) :
    values C R K a x = values C R K b y := by
  have e := congrArg (DirectSum.toModule R (ℤ × ℤ) _ fun p => values C R K p) h
  rw [← DirectSum.lof_eq_of R, DirectSum.toModule_lof, ← DirectSum.lof_eq_of R,
    DirectSum.toModule_lof] at e
  exact e

/-- A diagram maps functions on the colourings of the inner links to their state sum. -/
def evaluation (D : Diagram L T) (d : ι → ℤ × ℤ) :
    MultilinearMap R (fun i => Part C R (L i) (d i)) (Part C R T (D.surface.degree 1 d)) :=
  MultilinearMap.pi fun c => (ConstantTheory.scalar R (D.surface.degree 1 d)).compMultilinearMap
    (∑ f ∈ extensions D c, (MultilinearMap.mkPiAlgebra R ι R).compLinearMap fun i =>
      (LinearMap.proj (inp D i f)).comp (values C R (L i) (d i)))

/-- The values of the result are the state sums. -/
theorem values_evaluation (D : Diagram L T) (d : ι → ℤ × ℤ) (v : ∀ i, Part C R (L i) (d i)) :
    values C R T (D.surface.degree 1 d) (evaluation D d v) =
      stateSum D (fun i => values C R (L i) (d i) (v i)) := by
  funext c
  have he : evaluation D d v c = ConstantTheory.scalar R (D.surface.degree 1 d)
      (stateSum D (fun i => values C R (L i) (d i) (v i)) c) := by
    simp [evaluation, stateSum]
  rw [values_apply, he]
  rcases eq_or_ne (D.surface.degree 1 d) 0 with h0 | h0
  · rw [h0, ConstantTheory.coefficient_scalar]
  · rw [ConstantTheory.coefficient_of_ne R h0]
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero
      ((ConstantTheory.degree_one D.surface d) ▸ h0)
    exact (stateSum_eq_zero D (u := fun i => values C R (L i) (d i) (v i))
      (values_of_ne hi (v i)) c).symm

/-- A radial diagram has one extension of each colouring, with the same colours inside. -/
theorem stateSum_radial {K : SphereLink} {D : Diagram (fun _ : Unit => K) K} (hD : D.IsRadial)
    (u : LocallyConstant K.carrier C → R) (c : LocallyConstant K.carrier C) :
    stateSum D (fun _ => u) c = u c := by
  obtain ⟨r, hr0, hr1, hb, hc, -⟩ := hD
  have hnorm : ∀ (p : S3) {t : ℝ}, 0 < t → ‖t • (p : E4)‖ = t := fun p t ht => by
    simp [norm_smul, abs_of_pos ht]
  have hX : ∀ x ∈ D.surface.carrier, ∃ p ∈ K.carrier, ∃ t ∈ Icc r 1,
      x = t • (p : E4) ∧ ‖x‖⁻¹ • x = (p : E4) := fun x hx => by
    obtain ⟨p, hp, t, ht, rfl⟩ := hc.subset hx
    have ht0 := hr0.trans_le ht.1
    exact ⟨p, hp, t, ht, rfl, by rw [hnorm p ht0, smul_smul, inv_mul_cancel₀ ht0.ne', one_smul]⟩
  have hS : ∀ x : D.surface.carrier, ‖(x : E4)‖⁻¹ • (x : E4) ∈ (S3 : Set E4) := fun x => by
    obtain ⟨p, -, t, -, -, e⟩ := hX x x.2
    rw [e]
    exact p.2
  have hK : ∀ x : D.surface.carrier, (⟨_, hS x⟩ : S3) ∈ K.carrier := fun x => by
    obtain ⟨p, hp, t, -, -, e⟩ := hX x x.2
    exact (Subtype.ext e : (⟨_, hS x⟩ : S3) = p) ▸ hp
  have hne : ∀ x : D.surface.carrier, ‖(x : E4)‖ ≠ 0 := fun x => by
    obtain ⟨p, -, t, ht, e, -⟩ := hX x x.2
    rw [e, hnorm p (hr0.trans_le ht.1)]
    exact (hr0.trans_le ht.1).ne'
  let proj : C(D.surface.carrier, K.carrier) := ⟨fun x => ⟨⟨_, hS x⟩, hK x⟩,
    ((((continuous_norm.comp continuous_subtype_val).inv₀ hne).smul
      continuous_subtype_val).subtype_mk hS).subtype_mk hK⟩
  have houtproj : out D (c.comap proj) = c := by
    ext p
    refine congrArg c (Subtype.ext (Subtype.ext ?_))
    show ‖((p : S3) : E4)‖⁻¹ • ((p : S3) : E4) = _
    simp
  have huniq : ∀ f ∈ extensions D c, f = c.comap proj := fun f hf => by
    ext x
    obtain ⟨p, hp, t, ht, hx, e⟩ := hX x x.2
    let l : Icc r 1 → D.surface.carrier := fun s =>
      ⟨(s : ℝ) • (p : E4), hc.symm.subset ⟨p, hp, s, s.2, rfl⟩⟩
    have : PreconnectedSpace (Icc r 1) := Subtype.preconnectedSpace isPreconnected_Icc
    have hl : Continuous l := (continuous_subtype_val.smul continuous_const).subtype_mk _
    have h1 := f.isLocallyConstant.apply_eq_of_isPreconnected (isPreconnected_range hl)
      (mem_range_self ⟨t, ht⟩) (mem_range_self ⟨1, hr1.le, le_rfl⟩)
    rw [show x = l ⟨t, ht⟩ from Subtype.ext hx]
    refine h1.trans ?_
    refine Eq.trans ?_ (Eq.trans (congrArg (fun k : LocallyConstant K.carrier C => k ⟨p, hp⟩)
      ((mem_extensions D).1 hf)) ?_)
    · exact congrArg f (Subtype.ext (one_smul ℝ (p : E4)))
    · refine congrArg c (Subtype.ext (Subtype.ext ?_))
      show (p : E4) = ‖(t • (p : E4))‖⁻¹ • (t • (p : E4))
      rw [← hx, e]
  rw [stateSum, Finset.eq_singleton_iff_unique_mem.2
    ⟨(mem_extensions D).2 houtproj, huniq⟩, Finset.sum_singleton, Fintype.prod_unique]
  congr 1
  ext p
  refine congrArg c (Subtype.ext (Subtype.ext ?_))
  show ‖(D.ball ()).toFun ((p : S3) : E4)‖⁻¹ • (D.ball ()).toFun ((p : S3) : E4) = _
  rw [hb _ (sphere_subset_closedBall (p : S3).2), hnorm _ hr0, smul_smul, inv_mul_cancel₀ hr0.ne',
    one_smul]

/-- **An insertion composes the sums**: a colouring of the union is a pair of colourings of the
two surfaces with the same colours on the common link. -/
theorem stateSum_insertion {ι₁ ι₂ : Type} [Fintype ι₁] [Fintype ι₂] {L₁ : ι₁ → SphereLink}
    {L₂ : ι₂ → SphereLink} {K : SphereLink} (D₁ : Diagram L₁ K)
    (D₂ : Diagram (fun i : Option ι₂ => i.elim K L₂) T) (D : Diagram (Sum.elim L₁ L₂) T)
    (hins : IsInsertion D₁ D₂.ball D₂.surface D.ball D.surface)
    (u₁ : ∀ i, LocallyConstant (L₁ i).carrier C → R)
    (u₂ : ∀ i, LocallyConstant (L₂ i).carrier C → R) (c : LocallyConstant T.carrier C) :
    stateSum D (fun i => match i with
      | .inl j => u₁ j
      | .inr j => u₂ j) c =
    stateSum D₂ (fun i => match i with
      | none => stateSum D₁ u₁
      | some j => u₂ j) c := by
  classical
  obtain ⟨hb1, hb2, hc, -⟩ := hins
  set φ := (D₂.ball none).toFun with hφ
  obtain ⟨U, -, hU, hcont, hinj, -⟩ := (D₂.ball none).exists_open'
  have hφc : ContinuousOn φ (closedBall 0 1) := hcont.continuousOn.mono hU
  have hφi : InjOn φ (closedBall 0 1) := hinj.mono hU
  have hs1 := D₁.carrier_subset'
  have := (compactSpace_carrier D₁.surface).1
  have := (compactSpace_carrier D₂.surface).1
  let a : C(D₁.surface.carrier, D.surface.carrier) :=
    ⟨fun x => ⟨φ x, hc.symm.subset (Or.inr ⟨x, x.2, rfl⟩)⟩,
      (hφc.comp_continuous continuous_subtype_val fun x => hs1 x.2).subtype_mk _⟩
  let b : C(D₂.surface.carrier, D.surface.carrier) :=
    ⟨fun x => ⟨x, hc.symm.subset (Or.inl x.2)⟩, continuous_subtype_val.subtype_mk _⟩
  have ha : Topology.IsClosedEmbedding a := a.continuous.isClosedEmbedding fun x y e =>
    Subtype.ext (hφi (hs1 x.2) (hs1 y.2) (congrArg Subtype.val e))
  have hbe : Topology.IsClosedEmbedding b := b.continuous.isClosedEmbedding fun x y e =>
    Subtype.ext (congrArg (fun z : D.surface.carrier => (z : E4)) e)
  have hcov : range a ∪ range b = univ := eq_univ_of_forall fun z => by
    rcases hc.subset z.2 with hz | ⟨x, hx, e⟩
    · exact Or.inr ⟨⟨z, hz⟩, rfl⟩
    · exact Or.inl ⟨⟨x, hx⟩, Subtype.ext e⟩
  have hmeet : ∀ x y, a x = b y →
      ∃ p : K.carrier, x = ⟨(p : S3), mapsTo_out D₁ p.2⟩ ∧
        y = ⟨(D₂.ball none).sphereMap p, mapsTo_inp D₂ none p.2⟩ := fun x y e => by
    have e' : φ x = y := congrArg Subtype.val e
    obtain ⟨p, hp, hpy⟩ := (D₂.inter_image' none).subset ⟨y.2, x, hs1 x.2, e'⟩
    exact ⟨⟨p, hp⟩, Subtype.ext (hφi (hs1 x.2) (sphere_subset_closedBall p.2)
      (e'.trans hpy.symm)), Subtype.ext hpy.symm⟩
  simp only [stateSum, Fintype.prod_option]
  simp_rw [Finset.sum_mul]
  refine Eq.trans ?_ (Finset.sum_sigma (extensions D₂ c)
    (fun f₂ => extensions D₁ (inp D₂ none f₂)) fun s =>
      (∏ i, u₁ i (inp D₁ i s.2)) * ∏ i, u₂ i (inp D₂ (some i) s.1))
  refine Finset.sum_bij (fun f _ => ⟨f.comap b, f.comap a⟩) (fun f hf => ?_) (fun f _ g _ e => ?_)
    (fun s hs => ?_) fun f _ => ?_
  · refine Finset.mem_sigma.2 ⟨(mem_extensions D₂).2 (LocallyConstant.ext fun p => ?_),
      (mem_extensions D₁).2 (LocallyConstant.ext fun p => ?_)⟩
    · exact (congrArg f (Subtype.ext rfl)).trans
        (congrArg (fun k : LocallyConstant T.carrier C => k p) ((mem_extensions D).1 hf))
    · exact congrArg f (Subtype.ext rfl)
  · obtain ⟨e₂, e₁⟩ := Sigma.mk.inj e
    ext z
    rcases hcov.symm.subset (mem_univ z) with ⟨x, rfl⟩ | ⟨x, rfl⟩
    · exact congrArg (fun k : LocallyConstant D₁.surface.carrier C => k x) (eq_of_heq e₁)
    · exact congrArg (fun k : LocallyConstant D₂.surface.carrier C => k x) e₂
  · obtain ⟨f₂, f₁⟩ := s
    obtain ⟨h₂, h₁⟩ := Finset.mem_sigma.1 hs
    replace h₂ : out D₂ f₂ = c := (mem_extensions D₂).1 h₂
    replace h₁ : out D₁ f₁ = inp D₂ none f₂ := (mem_extensions D₁).1 h₁
    let f : LocallyConstant D.surface.carrier C := LocallyConstant.piecewise ha.isClosed_range
      hbe.isClosed_range hcov (f₁.comap (ha.isEmbedding.toHomeomorph.symm : C(range a, _)))
      (f₂.comap (hbe.isEmbedding.toHomeomorph.symm : C(range b, _))) fun z hz => by
        obtain ⟨⟨x, rfl⟩, y, hy⟩ := hz
        obtain ⟨p, hx, hy'⟩ := hmeet x y hy.symm
        refine (congrArg f₁ (ha.isEmbedding.toHomeomorph_symm_apply x)).trans ?_
        refine Eq.trans ?_ (congrArg f₂ (hbe.isEmbedding.toHomeomorph.symm_apply_eq.2
          (Subtype.ext hy.symm : (⟨a x, _⟩ : range b) = _))).symm
        rw [hx, hy']
        exact congrArg (fun k : LocallyConstant K.carrier C => k p) h₁
    have fa : ∀ x, f (a x) = f₁ x := fun x =>
      (LocallyConstant.piecewise_apply_left _ _ _ _ _ _ (a x) (mem_range_self x)).trans
        (congrArg f₁ (ha.isEmbedding.toHomeomorph_symm_apply x))
    have fb : ∀ y, f (b y) = f₂ y := fun y =>
      (LocallyConstant.piecewise_apply_right _ _ _ _ _ _ (b y) (mem_range_self y)).trans
        (congrArg f₂ (hbe.isEmbedding.toHomeomorph_symm_apply y))
    refine ⟨f, (mem_extensions D).2 ?_, ?_⟩
    · rw [← h₂]
      ext p
      exact (congrArg f (Subtype.ext rfl)).trans (fb ⟨(p : S3), mapsTo_out D₂ p.2⟩)
    · exact Sigma.ext (LocallyConstant.ext fb) (heq_of_eq (LocallyConstant.ext fa))
  · rw [Fintype.prod_sum_type]
    congr 1 <;> refine Finset.prod_congr rfl fun j _ => congrArg _ (LocallyConstant.ext fun p => ?_)
    · exact congrArg f (Subtype.ext (hb1 j _ (sphere_subset_closedBall (p : S3).2)))
    · exact congrArg f (Subtype.ext (hb2 j _ (sphere_subset_closedBall (p : S3).2)))

omit [Finite C] in
/-- A diffeomorphism that carries a link to another carries its points to those of the other. -/
theorem image_carrier {g : S3 → S3} {K K' : SphereLink} (h : K.IsMappedTo g K') :
    g '' K.carrier = K'.carrier := by
  rw [OrientedFramedLink.carrier, OrientedFramedLink.carrier, ← h.1, Set.image_image,
    Set.image_image]
  rfl

variable (C) in
/-- The pullback of colourings along a carrying diffeomorphism, a bijection. -/
def pullback (g : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3) {K K' : SphereLink} (h : K.IsMappedTo g K') :
    LocallyConstant K'.carrier C ≃ LocallyConstant K.carrier C where
  toFun c := c.comap (restriction g g.continuous fun p hp => (image_carrier h).subset ⟨p, hp, rfl⟩)
  invFun c := c.comap (restriction g.symm g.symm.continuous fun q hq => by
    obtain ⟨p, hp, rfl⟩ := (image_carrier h).symm.subset hq
    simpa using hp)
  left_inv c := LocallyConstant.ext fun q => congrArg c (Subtype.ext (g.apply_symm_apply q.1))
  right_inv c := LocallyConstant.ext fun p => congrArg c (Subtype.ext (g.symm_apply_apply p.1))

variable (C R) in
/-- **The lasagna algebra of colourings by `C`**, for `N = 1`. -/
def colouringTheory : Theory.{0} R 1 where
  space K p := ModuleCat.of R (Part C R K p)
  transport g _ K K' hK p := LinearEquiv.funCongrLeft R (ConstantTheory.Line R p) (pullback C g hK)
  transport_refl' _ _ _ _ x := funext fun c => congrArg x (LocallyConstant.ext fun _ => rfl)
  transport_trans' _ _ _ _ _ _ _ _ _ _ _ _ x :=
    funext fun c => congrArg x (LocallyConstant.ext fun _ => rfl)
  evaluate D d := evaluation D d
  evaluate_isotopic' := by
    intro ι _ _ L T D D' h d v
    obtain ⟨hb, F, H, hF, hF0, hfix, hc, -⟩ := h
    refine of_eq_of_values_eq ?_
    erw [values_evaluation, values_evaluation]
    funext c
    refine (stateSum_congr D D' (F 1) (F 1).continuous (F 1).injective.injOn hc (Equiv.refl ι)
      (fun _ => id) (fun _ => continuous_id) (fun i => Set.mapsTo_id _) (fun i p _ => ?_) id
      continuous_id (Set.image_id _) (fun p _ => (hfix 1 p).1)
      (fun i => values C R (L i) (d i) (v i)) _ (fun i k => ?_) c).trans ?_
    · exact ((hfix 1 p).2 i).trans (hb i _ (sphere_subset_closedBall p.2))
    · exact congrArg _ (LocallyConstant.ext fun _ => rfl)
    · exact congrArg _ (LocallyConstant.ext fun _ => rfl)
  evaluate_natural' := by
    intro ι ι' _ _ _ _ L L' T T' D D' f e g g₀ hG _ _ hfg₀ hg₀ hT d d' v v' h
    have hv := fun i => values_eq_of_of_eq (h i)
    have key : values C R T' (D'.surface.degree 1 d') (evaluation D' d' v') =
        values C R T' (D.surface.degree 1 d)
          (LinearEquiv.funCongrLeft R _ (pullback C g₀ hT) (evaluation D d v)) := by
      funext c'
      rw [congrFun (values_evaluation D' d' v') c']
      refine (stateSum_congr D D' f f.continuous f.injective.injOn hG.1 e (fun i => g i)
        (fun i => (g i).continuous)
        (fun i p hp => (image_carrier (hG.2.2.2.2.2.2 i)).subset ⟨p, hp, rfl⟩)
        (fun i p _ => hG.2.2.2.2.1 i p) g₀ g₀.continuous (image_carrier hT) (fun p _ => hfg₀ p)
        (fun i => values C R (L i) (d i) (v i)) _
        (fun i k => congrFun (hv i) k) c').trans ?_
      exact (congrFun (values_evaluation D d v) (pullback C g₀ hT c')).symm
    by_cases hd : ∀ i, d i = 0
    · rw [koszulSign_eq_one fun i j _ _ => by simp [hd i], Units.val_one, one_smul]
      exact of_eq_of_values_eq key
    · obtain ⟨i, hi⟩ := not_forall.1 hd
      have hz : evaluation D d v = 0 := eq_of_values_eq (by
        rw [values_evaluation, map_zero]
        exact funext fun c => stateSum_eq_zero D
          (u := fun i => values C R (L i) (d i) (v i)) (values_of_ne hi (v i)) c)
      rw [hz, map_zero] at key
      show DirectSum.of (Part C R T') _ (evaluation D' d' v') =
        _ • DirectSum.of (Part C R T') _ (LinearEquiv.funCongrLeft R _ (pullback C g₀ hT)
          (evaluation D d v))
      rw [hz, map_zero, map_zero, smul_zero,
        eq_of_values_eq (x := evaluation D' d' v') (y := 0) (key.trans (by simp)), map_zero]
  evaluate_radial' := by
    intro K D hD p x
    refine of_eq_of_values_eq ?_
    erw [values_evaluation]
    exact funext fun c => stateSum_radial hD (values C R K p x) c
  evaluate_comp' := by
    intro ι₁ ι₂ _ _ _ _ L₁ L₂ K T D₁ D₂ D hins d₁ d₂ v₁ v₂
    refine of_eq_of_values_eq ?_
    erw [values_evaluation, values_evaluation]
    funext c
    refine Eq.trans ?_ ((stateSum_insertion D₁ D₂ D hins
      (fun i => values C R (L₁ i) (d₁ i) (v₁ i))
      (fun i => values C R (L₂ i) (d₂ i) (v₂ i)) c).trans ?_)
    · congr 1
      funext i
      rcases i with i | i <;> rfl
    · congr 1
      funext i
      rcases i with _ | i
      · exact (values_evaluation D₁ d₁ v₁).symm
      · rfl

end FloerLinks.ColouringTheory

end
