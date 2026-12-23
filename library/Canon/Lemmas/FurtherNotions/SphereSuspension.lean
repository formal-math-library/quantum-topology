import Canon.AlgebraicTopology.GeneralizedCohomology.Basic
import Canon.Lemmas.FoundationalLemmas.EilenbergSteenrod.Spheres
import Mathlib.Topology.Category.TopCat.Sphere

/-!
# The reduced cohomology of spheres

Let `T` be a cohomology theory on pairs, whose groups of a point are unrestricted.  The classes of
degree `n + k` of the `k`-sphere that vanish at a given point form a group isomorphic to the group
of degree `n` of the point.

## Main results

* `FurtherNotions.ReducedSphere.nonempty_bigSphere_addEquiv`: the suspension isomorphism.
* `FurtherNotions.ReducedSphere.nonempty_sphere_addEquiv`: the reduced cohomology of the `k`-sphere.
-/

universe u

open CategoryTheory Opposite TopPair
open FoundationalLemmas.EilenbergSteenrodValues (unitSphere bigSphere toPoint southCap cutCap capPair
  cutPair band bandToEquator equatorToBand exists_southCap_contraction
  exists_cutCap_compl_contraction exists_band_squash equatorToBand_bandToEquator)

noncomputable section

namespace FurtherNotions.ReducedSphere

variable (T : CohomologyTheory.{u})

/-- The homomorphism of absolute groups induced by a map of spaces. -/
abbrev pull (n : ℤ) {X Y : TopCat.{u}} (f : X ⟶ Y) :
    (incl.op ⋙ T.A n).obj (op Y) →+ (incl.op ⋙ T.A n).obj (op X) :=
  ((incl.op ⋙ T.A n).map f.op).hom

/-- The map of the one-point space onto a point. -/
abbrev pointAt {X : TopCat.{u}} (x : X) : TopCat.of PUnit.{u + 1} ⟶ X :=
  TopCat.ofHom (ContinuousMap.const PUnit x)

/-- The classes that vanish at a point. -/
abbrev reduced (n : ℤ) {X : TopCat.{u}} (x : X) : AddSubgroup ((incl.op ⋙ T.A n).obj (op X)) :=
  (pull T n (pointAt x)).ker

variable {T} {X Y Z : TopCat.{u}} {n : ℤ}

/-- The homomorphism of a composite. -/
theorem pull_comp_apply (f : X ⟶ Y) (g : Y ⟶ Z) (z : (incl.op ⋙ T.A n).obj (op Z)) :
    pull T n (f ≫ g) z = pull T n f (pull T n g z) := by
  rw [pull, op_comp, Functor.map_comp]
  rfl

/-- The homomorphism of the identity. -/
theorem pull_id_apply (z : (incl.op ⋙ T.A n).obj (op X)) : pull T n (𝟙 X) z = z := by
  rw [pull, op_id, CategoryTheory.Functor.map_id]
  rfl

/-- Homotopic maps of spaces induce the same homomorphism. -/
theorem pull_eq_of_homotopy {f g : X ⟶ Y} (F : TopCat.Homotopy f g) : pull T n f = pull T n g :=
  congrArg AddCommGrpCat.Hom.hom (T.homotopy n (g₀ := incl.map f) (g₁ := incl.map g)
    ⟨{ fst := F, snd := TopCat.Homotopy.refl _, w := by ext x; exact x.1.elim }⟩)

/-- A homotopy equivalence induces bijections. -/
theorem pull_bijective_of_homotopy {f : X ⟶ Y} {g : Y ⟶ X} (F : TopCat.Homotopy (f ≫ g) (𝟙 X))
    (G : TopCat.Homotopy (g ≫ f) (𝟙 Y)) : Function.Bijective (pull T n f) :=
  Function.bijective_iff_has_inverse.2 ⟨pull T n g,
    fun y => by rw [← pull_comp_apply, pull_eq_of_homotopy G, pull_id_apply],
    fun x => by rw [← pull_comp_apply, pull_eq_of_homotopy F, pull_id_apply]⟩

/-- The constant classes, restricted to a point. -/
theorem pull_pointAt_toPoint (x : X) (z : (incl.op ⋙ T.A n).obj (op (TopCat.of PUnit))) :
    pull T n (pointAt x) (pull T n (toPoint X) z) = z := by
  rw [← pull_comp_apply]
  exact pull_id_apply z

/-- Restriction to a point of a contractible space is bijective. -/
theorem pull_pointAt_bijective {x₀ : X}
    (F : ContinuousMap.Homotopy (ContinuousMap.id X) (ContinuousMap.const X x₀)) (x : X) :
    Function.Bijective (pull T n (pointAt x)) := by
  have h : Function.Bijective (pull T n (toPoint X)) :=
    pull_bijective_of_homotopy (g := pointAt x₀) F.symm (ContinuousMap.Homotopy.refl _)
  refine ⟨fun a b hab => ?_, fun z => ⟨_, pull_pointAt_toPoint x z⟩⟩
  obtain ⟨a, rfl⟩ := h.2 a
  obtain ⟨b, rfl⟩ := h.2 b
  rw [pull_pointAt_toPoint, pull_pointAt_toPoint] at hab
  rw [hab]

/-- A map that induces bijections carries the classes that vanish at the image of a point to those
that vanish at the point. -/
theorem nonempty_addEquiv_of_bijective {f : X ⟶ Y} (hf : Function.Bijective (pull T n f)) (x : X) :
    Nonempty (reduced T n (f x) ≃+ reduced T n x) := by
  have h : ∀ y, pull T n (pointAt x) (pull T n f y) = pull T n (pointAt (f x)) y := fun y =>
    (pull_comp_apply _ _ y).symm
  refine ⟨AddEquiv.ofBijective (((pull T n f).comp (reduced T n (f x)).subtype).codRestrict _
    fun y => (h y).trans y.2) ⟨fun a b hab => ?_, fun b => ?_⟩⟩
  · exact Subtype.ext (hf.1 (congrArg Subtype.val hab))
  · obtain ⟨a, ha⟩ := hf.2 b
    exact ⟨⟨a, (h a).symm.trans ((congrArg _ ha).trans b.2)⟩, Subtype.ext ha⟩

/-- The classes that vanish at a point do not depend on the point, up to isomorphism. -/
theorem nonempty_addEquiv_of_points (x y : X) :
    Nonempty (reduced T n x ≃+ reduced T n y) := by
  let φ : ∀ x y : X, reduced T n x →+ reduced T n y := fun x y =>
    ((AddMonoidHom.id _ - (pull T n (toPoint X)).comp (pull T n (pointAt y))).comp
      (reduced T n x).subtype).codRestrict _ fun z => by
        change pull T n (pointAt y) (z.1 - pull T n (toPoint X) (pull T n (pointAt y) z.1)) = 0
        rw [map_sub, pull_pointAt_toPoint, sub_self]
  have h : ∀ (x y : X) (z : reduced T n x), φ y x (φ x y z) = z := fun x y z => by
    apply Subtype.ext
    change (z.1 - pull T n (toPoint X) (pull T n (pointAt y) z.1)) -
      pull T n (toPoint X) (pull T n (pointAt x)
        (z.1 - pull T n (toPoint X) (pull T n (pointAt y) z.1))) = z.1
    rw [map_sub, pull_pointAt_toPoint, show pull T n (pointAt x) z.1 = 0 from z.2, zero_sub,
      map_neg]
    abel
  exact ⟨AddEquiv.mk' ⟨φ x y, φ y x, h x y, h y x⟩ (map_add (φ x y))⟩

/-- The homomorphism from the classes of a pair to those of its space. -/
abbrev jStar (n : ℤ) (P : TopPair.{u}) :
    (T.A n).obj (op P) →+ (incl.op ⋙ T.A n).obj (op P.fst) :=
  ((T.A n).map (j P).op).hom

/-- The connecting homomorphism of a pair. -/
abbrev delta (n : ℤ) (P : TopPair.{u}) :
    (incl.op ⋙ T.A n).obj (op P.snd) →+ (T.A (n + 1)).obj (op P) :=
  ((T.δ n).app (op P)).hom

/-- Exactness at the classes of the space. -/
theorem exact_jStar (P : TopPair.{u}) : Function.Exact (jStar (T := T) n P) (pull T n P.map) :=
  T.exact_left n P

/-- Exactness at the classes of the subspace. -/
theorem exact_pull (P : TopPair.{u}) : Function.Exact (pull T n P.map) (delta (T := T) n P) :=
  T.exact_mid n P

/-- Exactness at the classes of the pair. -/
theorem exact_delta (P : TopPair.{u}) :
    Function.Exact (delta (T := T) n P) (jStar (T := T) (n + 1) P) :=
  T.exact_right n P

/-- The classes of a pair with contractible subspace are those of the space that vanish at a point
of the subspace. -/
theorem nonempty_addEquiv_of_snd (P : TopPair.{u}) {a₀ : P.snd}
    (F : ContinuousMap.Homotopy (ContinuousMap.id P.snd) (ContinuousMap.const P.snd a₀)) :
    Nonempty ((T.A (n + 1)).obj (op P) ≃+ reduced T (n + 1) (P.map a₀)) := by
  have hb : ∀ m : ℤ, Function.Bijective (pull T m (pointAt a₀)) := fun _ =>
    pull_pointAt_bijective F a₀
  have hp : ∀ (m : ℤ) y, pull T m (pointAt (P.map a₀)) y =
      pull T m (pointAt a₀) (pull T m P.map y) := fun m y => pull_comp_apply (pointAt a₀) P.map y
  refine ⟨AddEquiv.ofBijective ((jStar (n + 1) P).codRestrict (reduced T (n + 1) (P.map a₀))
    fun y => (hp _ _).trans (by rw [(exact_jStar P).apply_apply_eq_zero, map_zero]))
    ⟨(injective_iff_map_eq_zero _).2 fun y hy => ?_, fun z => ?_⟩⟩
  · obtain ⟨c, rfl⟩ := (exact_delta P y).1 (congrArg Subtype.val hy)
    obtain ⟨d, rfl⟩ : ∃ d, pull T n P.map d = c := by
      refine ⟨pull T n (toPoint P.fst) (pull T n (pointAt a₀) c), (hb n).1 ?_⟩
      rw [← hp, pull_pointAt_toPoint]
    exact (exact_pull P).apply_apply_eq_zero d
  · obtain ⟨y, hy⟩ := (exact_jStar P z.1).1 ((hb (n + 1)).1 (by
      rw [map_zero, ← hp]
      exact z.2))
    exact ⟨y, Subtype.ext hy⟩

/-- The classes of a pair of a contractible space and a subspace are those of the subspace that
vanish at a point, one degree lower. -/
theorem nonempty_addEquiv_of_fst (P : TopPair.{u}) {a₀ : P.fst}
    (F : ContinuousMap.Homotopy (ContinuousMap.id P.fst) (ContinuousMap.const P.fst a₀))
    (b : P.snd) : Nonempty (reduced T n b ≃+ (T.A (n + 1)).obj (op P)) := by
  have hb : ∀ m : ℤ, Function.Bijective (pull T m (pointAt (P.map b))) := fun _ =>
    pull_pointAt_bijective F _
  have hp : ∀ (m : ℤ) y, pull T m (pointAt (P.map b)) y =
      pull T m (pointAt b) (pull T m P.map y) := fun m y => pull_comp_apply (pointAt b) P.map y
  refine ⟨AddEquiv.ofBijective ((delta n P).comp (reduced T n b).subtype)
    ⟨(injective_iff_map_eq_zero _).2 fun y hy => ?_, fun z => ?_⟩⟩
  · obtain ⟨c, hc⟩ := (exact_pull P y.1).1 hy
    have : c = 0 := (hb n).1 (by
      rw [map_zero, hp, hc]
      exact y.2)
    exact Subtype.ext (by rw [← hc, this, map_zero]; rfl)
  · obtain ⟨c, rfl⟩ := (exact_delta P z).1 ((hb (n + 1)).1 (by
      rw [map_zero, hp, (exact_jStar P).apply_apply_eq_zero, map_zero]))
    obtain ⟨d, hd⟩ := (hb n).2 (pull T n (pointAt b) c)
    refine ⟨⟨c - pull T n P.map d, ?_⟩, ?_⟩
    · change pull T n (pointAt b) _ = 0
      rw [map_sub, ← hp, hd, sub_self]
    · change delta n P (c - pull T n P.map d) = _
      rw [map_sub, (exact_pull P).apply_apply_eq_zero, sub_zero]

/-- **The suspension isomorphism for spheres**: the classes of the sphere of `ℝ × E` that vanish at
a point are those of the sphere of `E`, one degree lower. -/
theorem nonempty_bigSphere_addEquiv {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x : bigSphere E) (v : unitSphere E) : Nonempty (reduced T (n + 1) x ≃+ reduced T n v) := by
  obtain ⟨a, ⟨F⟩⟩ := exists_southCap_contraction E
  obtain ⟨b, ⟨G⟩⟩ := exists_cutCap_compl_contraction E
  obtain ⟨e₁⟩ := nonempty_addEquiv_of_points (T := T) (n := n + 1) x ((capPair E).map a)
  obtain ⟨e₂⟩ := nonempty_addEquiv_of_snd (T := T) (n := n) (capPair E) F
  obtain ⟨e₄⟩ := nonempty_addEquiv_of_fst (T := T) (n := n) (cutPair E) G (equatorToBand E v)
  obtain ⟨e₅⟩ := nonempty_addEquiv_of_bijective (T := T) (n := n) (f := equatorToBand E)
    (pull_bijective_of_homotopy (g := bandToEquator E)
      (by rw [equatorToBand_bandToEquator]; exact TopCat.Homotopy.refl _)
      (exists_band_squash E).some) v
  have := T.excision (n + 1) (bigSphere E) (southCap E) (cutCap E) (by
    have hc : Continuous fun x : bigSphere E => (x : WithLp 2 (ℝ × E)).fst := by fun_prop
    have hU : IsClosed (cutCap E) := isClosed_le hc continuous_const
    have hA : IsOpen (southCap E) := isOpen_lt hc continuous_const
    rw [hU.closure_eq, hA.interior_eq]
    exact fun x (hx : (x : WithLp 2 (ℝ × E)).fst ≤ -(1 / 2)) =>
      show (x : WithLp 2 (ℝ × E)).fst < 1 / 2 by linarith)
  let e₃ : (T.A (n + 1)).obj (op (capPair E)) ≃+ (T.A (n + 1)).obj (op (cutPair E)) :=
    (asIso ((T.A (n + 1)).map (GeneralizedCohomologyTheory.excisionMap (bigSphere E) (southCap E)
      (cutCap E)).op)).addCommGroupIsoToAddEquiv
  exact ⟨e₁.trans (e₂.symm.trans (e₃.trans (e₄.symm.trans e₅)))⟩

/-- The space with two points. -/
abbrev twoPoints : TopCat.{u} := TopCat.of (Σ _ : ULift.{u} Bool, TopCat.of PUnit.{u + 1})

/-- The classes of the space with two points that vanish at one are the classes of the other. -/
theorem nonempty_twoPoints_addEquiv : Nonempty (reduced T n (X := twoPoints.{u}) ⟨⟨true⟩, ⟨⟩⟩ ≃+
    (incl.op ⋙ T.A n).obj (op (TopCat.of PUnit))) := by
  have h := T.additive n (ULift.{u} Bool) fun _ => TopCat.of PUnit
  refine ⟨AddEquiv.ofBijective ((pull T n (pointAt (X := twoPoints.{u}) ⟨⟨false⟩, ⟨⟩⟩)).comp
    (reduced T n (X := twoPoints.{u}) ⟨⟨true⟩, ⟨⟩⟩).subtype)
    ⟨(injective_iff_map_eq_zero _).2 fun y hy => ?_, fun z => ?_⟩⟩
  · refine Subtype.ext (h.1 (funext fun i => ?_))
    obtain ⟨b⟩ := i
    cases b
    · exact hy.trans (map_zero _).symm
    · exact (show pull T n (pointAt _) y.1 = 0 from y.2).trans (map_zero _).symm
  · obtain ⟨a, ha⟩ := h.2 fun i => bif i.down then 0 else z
    exact ⟨⟨a, congrFun ha ⟨true⟩⟩, congrFun ha ⟨false⟩⟩

/-- The sphere of dimension `k`. -/
abbrev euclideanSphere (k : ℕ) : TopCat.{u} :=
  unitSphere (EuclideanSpace ℝ (ULift.{u} (Fin (k + 1))))

/-- The sphere of dimension zero has two points. -/
theorem nonempty_twoPoints_iso : Nonempty (twoPoints.{u} ≅ euclideanSphere.{u} 0) := by
  have : Subsingleton (ULift.{u} (Fin (0 + 1))) := inferInstanceAs (Subsingleton (ULift (Fin 1)))
  let f : twoPoints.{u} → euclideanSphere.{u} 0 := fun p =>
    ⟨EuclideanSpace.single ⟨0⟩ (bif p.1.down then 1 else -1), by
      obtain ⟨⟨b⟩, -⟩ := p
      cases b <;> simp⟩
  have h : ∀ p, (f p).1 ⟨0⟩ = bif p.1.down then 1 else -1 := fun p => by simp [f]
  have hf : Function.Bijective f := by
    refine ⟨fun p p' hp => ?_, fun v => ?_⟩
    · have hb := (h p).symm.trans ((congrArg (fun v => v.1 ⟨0⟩) hp).trans (h p'))
      obtain ⟨⟨b⟩, _⟩ := p
      obtain ⟨⟨b'⟩, _⟩ := p'
      cases b <;> cases b' <;> first | rfl | norm_num at hb
    · have hv := mem_sphere_zero_iff_norm.1 v.2
      rw [EuclideanSpace.norm_eq, Fintype.sum_subsingleton _ ⟨0⟩, Real.sqrt_sq (norm_nonneg _),
        Real.norm_eq_abs, abs_eq zero_le_one] at hv
      obtain ⟨b, hb⟩ : ∃ b : Bool, v.1 ⟨0⟩ = bif b then 1 else -1 :=
        hv.elim (fun h => ⟨true, h⟩) fun h => ⟨false, h⟩
      exact ⟨⟨⟨b⟩, ⟨⟩⟩, Subtype.ext (by ext i; rw [Subsingleton.elim i ⟨0⟩, h, hb])⟩
  exact ⟨TopCat.isoOfHomeo (Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hf)
    (continuous_sigma fun i => (continuous_const : Continuous fun _ : PUnit => f ⟨i, ⟨⟩⟩)))⟩

/-- The sphere of `ℝ × ℝ^{k+1}` is the sphere of dimension `k + 1`. -/
theorem nonempty_bigSphere_iso (k : ℕ) : Nonempty
    (euclideanSphere.{u} (k + 1) ≅ bigSphere (EuclideanSpace ℝ (ULift.{u} (Fin (k + 1))))) := by
  let V := WithLp 2 (ℝ × EuclideanSpace ℝ (ULift.{u} (Fin (k + 1))))
  let L : V ≃ₗᵢ[ℝ] EuclideanSpace ℝ (ULift.{u} (Fin (k + 2))) :=
    ((stdOrthonormalBasis ℝ V).reindex ((finCongr (by
      rw [show Module.finrank ℝ V = Module.finrank ℝ (ℝ × EuclideanSpace ℝ (ULift (Fin (k + 1))))
        from (WithLp.linearEquiv 2 ℝ _).finrank_eq]
      simp; omega)).trans Equiv.ulift.symm)).repr
  exact ⟨(TopCat.isoOfHomeo (L.toHomeomorph.subtype fun x => by simp)).symm⟩

/-- Mathlib's `k`-sphere. -/
theorem nonempty_sphere_iso (k : ℕ) : Nonempty (TopCat.sphere.{u} k ≅ euclideanSphere.{u} k) :=
  ⟨TopCat.isoOfHomeo (Homeomorph.ulift.trans
    ((LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
      (Equiv.ulift.{u}.symm : Fin (k + 1) ≃ _)).toHomeomorph.subtype fun x => by simp))⟩

/-- Isomorphic spaces have the same classes that vanish at a point. -/
theorem nonempty_addEquiv_of_iso (e : X ≅ Y) (x : X) (y : Y) :
    Nonempty (reduced T n x ≃+ reduced T n y) := by
  have h : Function.Bijective (pull T n e.hom) :=
    ConcreteCategory.bijective_of_isIso ((incl.op ⋙ T.A n).map e.hom.op)
  obtain ⟨e₁⟩ := nonempty_addEquiv_of_bijective h x
  obtain ⟨e₂⟩ := nonempty_addEquiv_of_points (T := T) (n := n) (e.hom x) y
  exact ⟨e₁.symm.trans e₂⟩

/-- The classes of degree `n + k` of the sphere of dimension `k` that vanish at a point. -/
theorem nonempty_euclideanSphere_addEquiv (k : ℕ) (v : euclideanSphere.{u} k) : Nonempty
    (reduced T (n + k) v ≃+ (incl.op ⋙ T.A n).obj (op (TopCat.of PUnit))) := by
  induction k with
  | zero =>
    obtain ⟨i⟩ := nonempty_twoPoints_iso.{u}
    obtain ⟨e₁⟩ := nonempty_addEquiv_of_iso (T := T) (n := n) i ⟨⟨true⟩, ⟨⟩⟩ v
    obtain ⟨e₂⟩ := nonempty_twoPoints_addEquiv (T := T) (n := n)
    rw [Nat.cast_zero, add_zero]
    exact ⟨e₁.symm.trans e₂⟩
  | succ k ih =>
    let w : euclideanSphere.{u} k := ⟨EuclideanSpace.single ⟨0⟩ 1, by simp⟩
    obtain ⟨i⟩ := nonempty_bigSphere_iso.{u} k
    obtain ⟨e₁⟩ := nonempty_addEquiv_of_iso (T := T) (n := n + k + 1) i v (i.hom v)
    obtain ⟨e₂⟩ := nonempty_bigSphere_addEquiv (T := T) (n := n + k) (i.hom v) w
    obtain ⟨e₃⟩ := ih w
    rw [Nat.cast_succ, ← add_assoc]
    exact ⟨e₁.trans (e₂.trans e₃)⟩

/-- **The reduced cohomology of spheres**, for every cohomology theory: the classes of degree
`n + k` of the `k`-sphere that vanish at a point are the classes of degree `n` of the point. -/
theorem nonempty_sphere_addEquiv (k : ℕ) (x : TopCat.sphere.{u} k) : Nonempty
    (((incl.op ⋙ T.A (n + k)).map (TopCat.ofHom (ContinuousMap.const PUnit x)).op).hom.ker ≃+
      (incl.op ⋙ T.A n).obj (op (TopCat.of PUnit))) := by
  obtain ⟨i⟩ := nonempty_sphere_iso.{u} k
  obtain ⟨e₁⟩ := nonempty_addEquiv_of_iso (T := T) (n := n + k) i x (i.hom x)
  obtain ⟨e₂⟩ := nonempty_euclideanSphere_addEquiv k (i.hom x)
  exact ⟨e₁.trans e₂⟩

end FurtherNotions.ReducedSphere
