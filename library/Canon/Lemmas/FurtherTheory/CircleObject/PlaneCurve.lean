import Canon.Bordism.Circle
import Canon.Bordism.Higher.Comparison
import Canon.Bordism.Unoriented.Forget
import Canon.Bordism.Unoriented.Monoidal
import Canon.Lemmas.Bordism.Higher.BoxVertex
import Canon.Lemmas.Bordism.Higher.Cup
import Canon.Lemmas.Bordism.Higher.EmbeddedImage
import Canon.Bordism.Higher.Structured
import Canon.Lemmas.Bordism.Higher.GaussStructure
import Canon.Lemmas.Manifold.CircleInclusion
import Canon.Lemmas.Manifold.Orientation.Sum

/-!
# Closed curves in the plane as objects of structured surfaces

A closed curve embedded in the plane, multiplied by the open segment spanned by an interval, is an
object of the surfaces with their Gauss map, and the curve is embedded as its fibre over the
midpoint of the interval.  The example of interest is a pair of concentric circles, a curve with
two components.

## Main results

* `FurtherTheory.CircleObject.exists_planeCurveObject`: the object of a plane curve.
* `FurtherTheory.CircleObject.exists_twinObject`: the object of two concentric circles.
* `FurtherTheory.CircleObject.not_connectedSpace_sum`: two curves together are not connected.
-/

open CategoryTheory Opposite Simplicial Bundle HigherCat HigherBord
open scoped Manifold ContDiff

namespace FurtherTheory.CircleObject

/-- The bundle of the planes of `ℝ^3`. -/
abbrev Planes : RealGrassmannian (1 + 1) (EuclideanSpace ℝ (Fin 2 ⊕ Fin (0 + 1))) → Type :=
  RealGrassmannian.Tautological (1 + 1) (EuclideanSpace ℝ (Fin 2 ⊕ Fin (0 + 1)))

/-- The objects of surfaces with a map to these planes. -/
abbrev Surface : Type :=
  ((((PBordStrGamma (EuclideanSpace ℝ (Fin (1 + 1))) Planes (1 + 1) (0 + 1)).obj (1 : ℕ)).obj
    (op (zeroIndex 1))) _⦋0⦌)

/-- The embedded surface under a structured one. -/
noncomputable abbrev underlying (p : Surface) :
    (((PBordGamma (1 + 1) (1 + 0)).obj (1 : ℕ)).obj (op fun _ => ⦋0⦌)) _⦋0⦌ :=
  (((PBordStrGamma.forget (F := EuclideanSpace ℝ (Fin (1 + 1))) (E := Planes) (1 + 1)
    (0 + 1)).app (1 : ℕ)).app _).app (op ⦋0⦌) p

/-- The product of a closed bounded curve in the plane with the open segment spanned by an
interval, as a simplex of the space of embedded surfaces. -/
theorem exists_segmentProduct (I : IntSimplex 0 0) {S : Set (Fin 2 → ℝ)}
    (hS : IsSubmanifold 1 S) (hc : IsClosed S) (hb : Bornology.IsBounded S) :
    ∃ σ : PBordSimplex 2 (1 + 1) (0 + 1) (fun _ => 0) 0, (σ.I = fun _ => I) ∧
      σ.M = {x | x.1 ∈ S ∧ x.2 ∈ boxFamily (k := fun _ => 0) fun _ => I} := by
  let L : (Fin 2 → ℝ) × (Fin (0 + 1) → ℝ) →L[ℝ] Fin 2 → ℝ := ContinuousLinearMap.fst ℝ _ _
  let W : Set ((Fin 2 → ℝ) × (Fin (0 + 1) → ℝ)) :=
    {y | ∀ i, I.a 0 (ExtSimplex.vertex 0) < y.2 i ∧ y.2 i < I.b 0 (ExtSimplex.vertex 0)}
  have hW : IsOpen W := by
    simp only [W, Set.ofPred_forall]
    refine isOpen_iInter_of_finite fun i => ?_
    exact (isOpen_lt continuous_const ((continuous_apply i).comp continuous_snd)).inter
      (isOpen_lt ((continuous_apply i).comp continuous_snd) continuous_const)
  have hloc : ∀ y ∈ L ⁻¹' S ∩ W, ∃ (c : ℕ) (F : (Fin 2 → ℝ) → Fin c → ℝ),
      c + (1 + 1) = Module.finrank ℝ ((Fin 2 → ℝ) × (Fin (0 + 1) → ℝ)) ∧ ContDiff ℝ ∞ F ∧
      IsLocalEquation (L ⁻¹' S ∩ W) y (F ∘ L) := fun y hy => by
    obtain ⟨c, F, hcm, hF⟩ := hS y.1 hy.1
    refine ⟨c, F, ?_, hF.1, (hF.comp_linear L fun z => ?_).inter_open hW hy.2⟩
    · rw [Module.finrank_fin_fun] at hcm
      rw [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_fin_fun]
      omega
    · exact (hF.2.1 z).imp' (fun e => (e, 0)) fun _ h => h
  obtain ⟨σ, hI, hM⟩ := PBordSimplex.exists_of_isSubmanifold (n := 1 + 1)
    (k := fun _ : Fin (0 + 1) => 0) (fun _ => I) (L ⁻¹' S ∩ W) (fun y hy => hy.2)
    (hb.subset (by rintro _ ⟨y, hy, rfl⟩; exact hy.1))
    (fun y hy hyW => ⟨(hc.preimage L.continuous).closure_subset
      (closure_mono Set.inter_subset_left hy), hyW⟩)
    (fun y hy => have ⟨c, F, hcm, _, hF⟩ := hloc y hy; ⟨c, F ∘ L, hcm, hF⟩)
    (fun i j y hy _ _ => by
      obtain ⟨c, F, hcm, hFs, hF⟩ := hloc y hy
      refine ⟨hy, c, F ∘ L, hcm, hF, fun _ _ => trivial, fun w _ =>
        ⟨(0, fun m => if h : i ≤ m then w ⟨m, h⟩ else 0), ?_, ?_⟩⟩
      · rw [fderiv_comp_linear hFs L y]
        exact (fderiv ℝ F (L y)).map_zero
      · funext m
        show (if h : i ≤ m.1 then w ⟨m.1, h⟩ else 0) = w m
        rw [dif_pos m.2])
  refine ⟨σ, hI, hM.trans ?_⟩
  ext x
  refine and_congr Iff.rfl (forall_congr' fun i => ?_)
  rw [ExtSimplex.eq_vertex_zero x.2.2]
  rfl

/-- A closed curve with an embedding `e` in the plane is the fibre of the product of its image
with the open segment of any interval `I`, seen with its Gauss map, over the midpoint of `I`. -/
theorem exists_planeCurveObject (M : Unoriented.BordismB.ClosedManifold 1)
    {e : M.carrier → Fin 2 → ℝ} (he : ContMDiff (𝓡 1) 𝓘(ℝ, Fin 2 → ℝ) ∞ e)
    (hi : Function.Injective e)
    (hd : ∀ x, Function.Injective (mfderiv (𝓡 1) 𝓘(ℝ, Fin 2 → ℝ) e x)) (I : IntSimplex 0 0) :
    ∃ (p : Surface) (j : M.carrier → TotalInf (1 + 0) 0),
      PBordGamma.intervals (underlying p) (Fin.addNat 0 0) = I ∧
      PBordGamma.IsEmbeddedClosedManifold (k := 1) (l := 0) (underlying p) M j ∧
      ∀ x, j x = Total.toInf (e x,
        fun _ => (I.a 0 (ExtSimplex.vertex 0) + I.b 0 (ExtSimplex.vertex 0)) / 2,
        ExtSimplex.vertex 0) := by
  set z : ExtSimplex 0 := ExtSimplex.vertex 0
  set t : ℝ := (I.a 0 z + I.b 0 z) / 2 with ht
  have hemb : Topology.IsClosedEmbedding e := he.continuous.isClosedEmbedding hi
  have hS : IsSubmanifold 1 (Set.range e) := by
    have h := isSubmanifold_range_of_isClosedEmbedding he hemb hd
    rwa [finrank_euclideanSpace_fin] at h
  obtain ⟨σ, hI, hM⟩ :=
    exists_segmentProduct I hS hemb.isClosed_range (isCompact_range hemb.continuous).isBounded
  let p : Surface := ⟨(fun _ => I, fun _ => σ.gaussStr.graphInf),
    ⟨2, fun _ => ⟨σ.gaussStr, hI, rfl⟩⟩, Subsingleton.pairwise⟩
  have hp : PBordGamma.total (underlying p) 0 =
      Total.toInf '' ({x | x.1 ∈ Set.range e ∧ x.2 ∈ boxFamily (k := fun _ => 0) fun _ => I} :
        Set (Total 2 (1 + 0) 0)) :=
    (StrSimplex.image_graphInf σ.gaussStr).trans (congrArg _ hM)
  have hmid : PBordGamma.midpoint (underlying p) (Fin.addNat 0 0) 0 = t := rfl
  have hj : ContMDiff (𝓡 1) 𝓘(ℝ, (Fin 2 → ℝ) × (Fin (1 + 0) → ℝ)) ∞
      fun x => (e x, fun _ : Fin (1 + 0) => t) := he.prodMk_space contMDiff_const
  refine ⟨p, fun x => Total.toInf (e x, fun _ => t, z), rfl,
    ⟨2, fun x => (e x, fun _ => t), hj, fun x y h => hi (congrArg Prod.fst h),
      fun x => ?_, fun x => rfl, ?_⟩, fun x => rfl⟩
  · let L : (Fin 2 → ℝ) × (Fin (1 + 0) → ℝ) →L[ℝ] Fin 2 → ℝ := ContinuousLinearMap.fst ℝ _ _
    have h1 : mfderiv (𝓡 1) 𝓘(ℝ, Fin 2 → ℝ) e x = L.comp
        (mfderiv (𝓡 1) 𝓘(ℝ, (Fin 2 → ℝ) × (Fin (1 + 0) → ℝ))
          (fun x => (e x, fun _ : Fin (1 + 0) => t)) x) :=
      (L.hasMFDerivAt.comp x ((hj x).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
    exact fun v w h => hd x (by rw [h1]; exact congrArg L h)
  · ext y
    rw [Set.mem_inter_iff, hp, Set.mem_ofPred_eq, hmid]
    constructor
    · rintro ⟨x, rfl⟩
      refine ⟨⟨(e x, fun _ => t, z), ⟨⟨x, rfl⟩, (mem_boxFamily_one I _).2 ⟨?_, ?_⟩⟩, rfl⟩, rfl⟩
      · change I.a 0 z < t
        linarith [I.lt 0 z, ht]
      · change t < I.b 0 z
        linarith [I.lt 0 z, ht]
    · rintro ⟨⟨u, ⟨⟨x, hx⟩, -⟩, rfl⟩, h0⟩
      refine ⟨x, ?_⟩
      have h1 : u.2.1 = fun _ => t := by
        funext i
        rw [Subsingleton.elim (α := Fin 1) i (Fin.addNat 0 0)]
        exact h0
      change Total.toInf (e x, fun _ => t, z) = Total.toInf u
      rw [hx, ← h1, show z = u.2.2 from (ExtSimplex.eq_vertex_zero u.2.2).symm]

/-- The map of the complex plane to the plane of coordinates. -/
noncomputable def coords : ℂ →L[ℝ] (Fin 2 → ℝ) :=
  ContinuousLinearMap.pi ![Complex.reCLM, Complex.imCLM]

/-- The map of the complex plane to the plane of coordinates is injective. -/
theorem injective_coords : Function.Injective coords := fun _ _ h =>
  Complex.ext (congrFun h 0) (congrFun h 1)

/-- The circle of radius `c` about the origin of the plane. -/
noncomputable def scaledCircle (c : ℝ) (z : Circle) : Fin 2 → ℝ :=
  (c • coords) (z : ℂ)

/-- A circle about the origin is smooth. -/
theorem contMDiff_scaledCircle (c : ℝ) :
    ContMDiff (𝓡 1) 𝓘(ℝ, Fin 2 → ℝ) ∞ (scaledCircle c) :=
  (c • coords).contDiff.contMDiff.comp Manifold.contMDiff_circle_coe

/-- A circle of radius other than zero is injective. -/
theorem injective_scaledCircle {c : ℝ} (hc : c ≠ 0) : Function.Injective (scaledCircle c) :=
  fun _ _ h => Subtype.ext (injective_coords (smul_right_injective _ hc h))

/-- A circle of radius other than zero has injective differentials. -/
theorem injective_mfderiv_scaledCircle {c : ℝ} (hc : c ≠ 0) (z : Circle) :
    Function.Injective (mfderiv (𝓡 1) 𝓘(ℝ, Fin 2 → ℝ) (scaledCircle c) z) := by
  have h1 : mfderiv (𝓡 1) 𝓘(ℝ, Fin 2 → ℝ) (scaledCircle c) z =
      (c • coords).comp (mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (fun z : Circle => (z : ℂ)) z) :=
    ((c • coords).hasMFDerivAt.comp z
      ((Manifold.contMDiff_circle_coe (n := 1)).mdifferentiableAt one_ne_zero).hasMFDerivAt).mfderiv
  rw [h1]
  have hl : Function.Injective (c • coords) :=
    fun _ _ h => injective_coords (smul_right_injective (Fin 2 → ℝ) hc h)
  exact hl.comp (injective_mfderiv_circle_coe z)

/-- The circle is the fibre of the tube of any radius `c ≠ 0` over the midpoint of any
interval. -/
theorem exists_scaledObject {c : ℝ} (hc : c ≠ 0) (I : IntSimplex 0 0) :
    ∃ (p : Surface) (j : Circle → TotalInf (1 + 0) 0),
      PBordGamma.intervals (underlying p) (Fin.addNat 0 0) = I ∧
      PBordGamma.IsEmbeddedClosedManifold (k := 1) (l := 0) (underlying p)
        BordismB.circle.forget j :=
  have ⟨p, j, h, h', _⟩ := exists_planeCurveObject BordismB.circle.forget
    (e := scaledCircle c) (contMDiff_scaledCircle c) (injective_scaledCircle hc)
    (injective_mfderiv_scaledCircle hc) I
  ⟨p, j, h, h'⟩

/-- The disjoint union of two circles. -/
noncomputable abbrev twoCircles : Unoriented.BordismB.ClosedManifold 1 :=
  BordismB.circle.forget.sum BordismB.circle.forget

/-- Two concentric circles: the first of radius one, the second of radius two. -/
noncomputable def twin : twoCircles.carrier → Fin 2 → ℝ :=
  Sum.elim (scaledCircle 1) (scaledCircle 2)

/-- The square of the radius of a point of a circle about the origin. -/
theorem sq_scaledCircle (c : ℝ) (z : Circle) :
    scaledCircle c z 0 ^ 2 + scaledCircle c z 1 ^ 2 = c ^ 2 := by
  have h := Circle.normSq_coe z
  rw [Complex.normSq_apply] at h
  have h0 : scaledCircle c z 0 = c * (z : ℂ).re := rfl
  have h1 : scaledCircle c z 1 = c * (z : ℂ).im := rfl
  rw [h0, h1]
  linear_combination c ^ 2 * h

/-- Two concentric circles of radii one and two are disjoint, so together they are injective. -/
theorem injective_twin : Function.Injective twin := by
  refine Function.Injective.sumElim (injective_scaledCircle one_ne_zero)
    (injective_scaledCircle two_ne_zero) fun z w h => ?_
  have h1 := sq_scaledCircle 1 z
  rw [h, sq_scaledCircle 2 w] at h1
  norm_num at h1

/-- A map out of a disjoint union of two curves has injective differentials when both its
restrictions have. -/
theorem injective_mfderiv_sumElim {A B : Type} [TopologicalSpace A]
    [ChartedSpace (EuclideanSpace ℝ (Fin 1)) A] [IsManifold (𝓡 1) ∞ A] [TopologicalSpace B]
    [ChartedSpace (EuclideanSpace ℝ (Fin 1)) B] [IsManifold (𝓡 1) ∞ B] {f : A → Fin 2 → ℝ}
    {g : B → Fin 2 → ℝ} (hf : ∀ a, Function.Injective (mfderiv (𝓡 1) 𝓘(ℝ, Fin 2 → ℝ) f a))
    (hg : ∀ b, Function.Injective (mfderiv (𝓡 1) 𝓘(ℝ, Fin 2 → ℝ) g b)) (x : A ⊕ B) :
    Function.Injective (mfderiv (𝓡 1) 𝓘(ℝ, Fin 2 → ℝ) (Sum.elim f g) x) := by
  rcases x with a | b
  · rw [← Manifold.mfderiv_comp_inl]
    exact hf a
  · rw [← Manifold.mfderiv_comp_inr]
    exact hg b

/-- Two circles are the fibre of an object, and one of them alone is the restriction of the
embedding to the first summand. -/
theorem exists_twinObject (I : IntSimplex 0 0) :
    ∃ (p : Surface) (j : twoCircles.carrier → TotalInf (1 + 0) 0) (i : Circle → TotalInf (1 + 0) 0),
      PBordGamma.IsEmbeddedClosedManifold (k := 1) (l := 0) (underlying p) twoCircles j ∧
        i = j ∘ Sum.inl :=
  have ⟨p, j, _, h, _⟩ := exists_planeCurveObject twoCircles (e := twin)
    (ContMDiff.sumElim (contMDiff_scaledCircle 1) (contMDiff_scaledCircle 2)) injective_twin
    (injective_mfderiv_sumElim (A := BordismB.circle.forget.carrier)
      (B := BordismB.circle.forget.carrier) (injective_mfderiv_scaledCircle one_ne_zero)
      (injective_mfderiv_scaledCircle two_ne_zero)) I
  ⟨p, j, j ∘ Sum.inl, h, rfl⟩

/-- The disjoint union of two curves with points is not connected. -/
theorem not_connectedSpace_sum {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (x : X)
    (y : Y) : ¬ ConnectedSpace (X ⊕ Y) := by
  intro h
  have hcl : IsClopen (Set.range (Sum.inl : X → X ⊕ Y)) := isClopen_range_inl
  rcases isClopen_iff.1 hcl with h0 | h1
  · exact Set.notMem_empty _ (h0 ▸ Set.mem_range_self x)
  · obtain ⟨_, hz⟩ := (h1 ▸ Set.mem_univ (Sum.inr y) :
      (Sum.inr y : X ⊕ Y) ∈ Set.range (Sum.inl : X → X ⊕ Y))
    exact Sum.inl_ne_inr hz

/-- Two circles are not a circle. -/
theorem isEmpty_twoCircles_diffeomorph_circle :
    IsEmpty (twoCircles.carrier ≃ₘ⟮𝓡 1, 𝓡 1⟯ Circle) :=
  ⟨fun e => not_connectedSpace_sum (1 : Circle) (1 : Circle) (show ConnectedSpace (Circle ⊕ Circle)
    from e.symm.surjective.connectedSpace e.symm.continuous)⟩

end FurtherTheory.CircleObject
