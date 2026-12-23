/-
Tori with a family of structures over points, as structured simplices.
-/
import Canon.Lemmas.Bordism.Torus.LieFraming

/-!
# Tori with a structure over one point

The torus `(S¹)^m ⊆ ℂ^m` times a line is placed in `ℝ^r × ℝ²` by a linear map of `ℂ^m` and by the
coordinate of the line. A continuous family of isomorphisms from its tangent spaces, given by the
speeds along the circles and the line, to the fibre over a point `x` is a structure on it. Here the
linear map, the point and the isomorphisms may move with a parameter in `[0, 1]`.

## Main definitions

* `FurtherTheorems.ToriDetect.realCoords`: the real and imaginary parts of a vector.
* `FurtherTheorems.ToriDetect.torusModel`: the torus times a line with such structures.

## Main results

* `FurtherTheorems.ToriDetect.fits_torusModel`: it lies between the intervals of a 1-morphism.
* `FurtherTheorems.ToriDetect.graph_torusModel`: its graph.
-/

noncomputable section

open Bundle Set Function CategoryTheory Simplicial Opposite HigherCat HigherCat.TwoFold
open HigherBord HigherBord.Torus
open scoped ContDiff

namespace FurtherTheorems.ToriDetect

variable {m r : ℕ}

/-- The real parts of the components of a vector, followed by the imaginary parts. -/
def realCoords (v : Fin m → ℂ) : Fin (m + m) → ℝ :=
  Fin.append (fun i => (v i).re) fun i => (v i).im

/-- The vector of the planes with the components of a complex vector. -/
def planeVector (v : Fin m → ℂ) (i : Fin m) : Fin 2 → ℝ := ![(v i).re, (v i).im]

/-- The coordinates in `ℝ^(2m)` of a vector of the planes. -/
def planeCoords : (Fin m → Fin 2 → ℝ) →L[ℝ] (Fin (m + m) → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => Fin.append (fun i => v i 0) fun i => v i 1
      map_add' := fun v w => funext fun j => by
        refine Fin.addCases (fun i => ?_) (fun i => ?_) j <;>
          simp only [Fin.append_left, Fin.append_right, Pi.add_apply]
      map_smul' := fun c v => funext fun j => by
        refine Fin.addCases (fun i => ?_) (fun i => ?_) j <;>
          simp only [Fin.append_left, Fin.append_right, Pi.smul_apply, RingHom.id_apply] }

/-- The coordinates determine the vector. -/
theorem planeCoords_injective : Injective (planeCoords (m := m)) := fun v w h => by
  funext i j
  have h0 := congrFun h (Fin.castAdd m i)
  have h1 := congrFun h (Fin.natAdd m i)
  simp only [planeCoords, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
    Fin.append_left, Fin.append_right] at h0 h1
  fin_cases j
  exacts [h0, h1]

/-- The placement of the planes and the line by a linear map `A` of the planes: the box coordinates
are `0` and the coordinate of the line. -/
def placement (A : (Fin m → Fin 2 → ℝ) →L[ℝ] (Fin r → ℝ)) :
    LineSpace (fun _ : Fin m => 1) →L[ℝ] (Fin r → ℝ) × (Fin (1 + 1) → ℝ) :=
  (A.comp (ContinuousLinearMap.fst ℝ _ ℝ)).prod
    (ContinuousLinearMap.pi ![0, ContinuousLinearMap.snd ℝ _ ℝ])

/-- The placement in coordinates. -/
theorem placement_apply (A : (Fin m → Fin 2 → ℝ) →L[ℝ] (Fin r → ℝ))
    (v : LineSpace fun _ : Fin m => 1) : placement A v = (A v.1, ![0, v.2]) :=
  Prod.ext rfl (funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩))

/-- The placement by an injective map is injective. -/
theorem placement_injective {A : (Fin m → Fin 2 → ℝ) →L[ℝ] (Fin r → ℝ)} (hA : Injective A) :
    Injective (placement A) := fun v w h => by
  rw [placement_apply, placement_apply] at h
  exact Prod.ext (hA (congrArg Prod.fst h)) (congrFun (congrArg Prod.snd h) 1)

/-- The point of the torus with given points of the circles in their planes. -/
def circlePoint (v : Fin m → Fin 2 → ℝ) (hv : v ∈ sphereProd fun _ : Fin m => 1) (i : Fin m) :
    Circle :=
  ⟨⟨v i 0, v i 1⟩, mem_sphere_zero_iff_norm.2 (by
    have h : ∑ l : Fin 2, v i l ^ 2 = 1 := hv i
    rw [Fin.sum_univ_two] at h
    rw [Complex.norm_eq_sqrt_sq_add_sq, h, Real.sqrt_one])⟩

/-- The vectors of the planes of a point of the torus lie on the product of the circles. -/
theorem planeVector_mem (z : Fin m → Circle) :
    planeVector (fun i => (z i : ℂ)) ∈ sphereProd fun _ : Fin m => 1 := fun i => by
  have h := Circle.normSq_coe (z i)
  rw [Complex.normSq_apply] at h
  rw [Fin.sum_univ_two]
  simpa [planeVector, sq] using h

/-- The vectors of the planes with given speeds. -/
theorem lieVector_eq {v : LineSpace fun _ : Fin m => 1}
    (hv : v.1 ∈ sphereProd fun _ : Fin m => 1) (w : (Fin m → ℝ) × ℝ) :
    lieVector v w =
      (planeVector fun i => w.1 i * Complex.I * circlePoint v.1 hv i, w.2) :=
  Prod.ext (by
    funext i j
    fin_cases j <;> simp [lieVector, planeVector, circlePoint]) rfl

variable {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)]

/-- The torus times a line, placed by linear maps `L p`, with structures over the points `γ p`. -/
def torusModel (L : ℝ → (Fin m → Fin 2 → ℝ) →L[ℝ] (Fin r → ℝ)) (hL : ContDiff ℝ ∞ L)
    (hinj : ∀ p, Injective (L p)) (γ : Icc (0 : ℝ) 1 → X) (hγ : Continuous γ)
    (g : ∀ p, (Fin m → Circle) → (((Fin m → ℝ) × ℝ) ≃ₗ[ℝ] E (γ p)))
    (hg : Continuous fun q : Icc (0 : ℝ) 1 × (Fin m → Circle) × ((Fin m → ℝ) × ℝ) =>
      TotalSpace.mk' F (γ q.1) (g q.1 q.2.1 q.2.2)) :
    Model F E (1 + m) r (1 + 1) (LineSpace fun _ : Fin m => 1) where
  M := sphereProd (fun _ : Fin m => 1) ×ˢ univ
  isSubmanifold := by
    have h := isSubmanifold_sphereProd (W := ℝ) (fun _ : Fin m => 1)
    simpa [add_comm] using h
  map z := placement (L z.2) z.1
  contDiff := ((hL.comp contDiff_snd).clm_apply contDiff_fst.fst).prodMk
    ((ContinuousLinearMap.contDiff _).comp contDiff_fst)
  immersive v _ p _ := by
    rw [show (fun w : LineSpace fun _ : Fin m => 1 => placement (L (w, p).2) (w, p).1) =
      placement (L p) from rfl, ContinuousLinearMap.fderiv]
    exact placement_injective (hinj p)
  injOn p _ := (placement_injective (hinj p)).injOn
  base z := γ z.2
  continuous_base := hγ.comp continuous_snd
  triv z := (lieTriv z.1.1 z.1.2.1).trans (g z.2 (circlePoint z.1.1.1 z.1.2.1))
  continuous_triv := by
    let T : Type := {w : (LineSpace fun _ : Fin m => 1) × (LineSpace fun _ : Fin m => 1) //
      w.1 ∈ sphereProd (fun _ : Fin m => 1) ×ˢ univ ∧
        w.2 ∈ tangentSpace (sphereProd (fun _ : Fin m => 1) ×ˢ univ) w.1} × Icc (0 : ℝ) 1
    let ψ : T → Icc (0 : ℝ) 1 × (Fin m → Circle) × ((Fin m → ℝ) × ℝ) := fun q =>
      (q.2, circlePoint q.1.1.1.1 q.1.2.1.1, lieSpeed q.1.1.1 q.1.1.2)
    have hψ : Continuous ψ := by
      have hv : Continuous fun q : T => q.1.1 := continuous_subtype_val.comp continuous_fst
      have h1 : ∀ (i : Fin m) (j : Fin 2), Continuous fun q : T => q.1.1.1.1 i j := fun i j =>
        (continuous_apply j).comp ((continuous_apply i).comp
          (continuous_fst.comp (continuous_fst.comp hv)))
      have h2 : ∀ (i : Fin m) (j : Fin 2), Continuous fun q : T => q.1.1.2.1 i j := fun i j =>
        (continuous_apply j).comp ((continuous_apply i).comp
          (continuous_fst.comp (continuous_snd.comp hv)))
      exact continuous_snd.prodMk ((continuous_pi fun i =>
          (Complex.equivRealProdCLM.symm.continuous.comp
            ((h1 i 0).prodMk (h1 i 1))).subtype_mk _).prodMk
        ((continuous_pi fun i => ((h1 i 0).mul (h2 i 1)).sub ((h1 i 1).mul (h2 i 0))).prodMk
          (continuous_snd.comp (continuous_snd.comp hv))))
    exact hg.comp hψ

variable {L : ℝ → (Fin m → Fin 2 → ℝ) →L[ℝ] (Fin r → ℝ)} {hL : ContDiff ℝ ∞ L}
  {hinj : ∀ p, Injective (L p)} {γ : Icc (0 : ℝ) 1 → X} {hγ : Continuous γ}
  {g : ∀ p, (Fin m → Circle) → (((Fin m → ℝ) × ℝ) ≃ₗ[ℝ] E (γ p))}
  {hg : Continuous fun q : Icc (0 : ℝ) 1 × (Fin m → Circle) × ((Fin m → ℝ) × ℝ) =>
    TotalSpace.mk' F (γ q.1) (g q.1 q.2.1 q.2.2)}

/-- The derivative of the maps of the model. -/
theorem fderiv_torusModel_map (v : LineSpace fun _ : Fin m => 1) (p : ℝ) :
    fderiv ℝ (fun w => (torusModel L hL hinj γ hγ g hg).map (w, p)) v = placement (L p) :=
  (placement (L p)).fderiv

/-- The model fits intervals of the first direction on the two sides of the value `0` and an interval
of the second direction between `-1` and `1`, moving or not. -/
theorem fits_torusModel {l : ℕ} {I : ∀ i : Fin (1 + 1), IntSimplex (index 1 0 i).len l}
    {μ : (Fin (l + 1) → ℝ) → ℝ}
    (h : ∀ s, (I 0).b (0 : Fin 2) s < 0 ∧ 0 < (I 0).a (1 : Fin 2) s)
    (h' : ∀ s, -1 ≤ (I 1).a 0 s ∧ (I 1).b 0 s ≤ 1) :
    (torusModel L hL hinj γ hγ g hg).Fits I μ := by
  have hmap : ∀ (v : LineSpace fun _ : Fin m => 1) (p : ℝ),
      (torusModel L hL hinj γ hγ g hg).map (v, p) = (L p v.1, ![0, v.2]) :=
    fun v p => placement_apply (L p) v
  refine ⟨⟨sphereProd (fun _ : Fin m => 1) ×ˢ Icc (-1) 1, fun v hv => ⟨hv.1, mem_univ _⟩,
    (isCompact_sphereProd _).prod isCompact_Icc, fun v hv s hs => ⟨hv.1, ?_⟩⟩,
    fun i j v hv s hs ha hb w => ?_⟩
  · have hs' := hs 1
    rw [hmap] at hs'
    exact ⟨(h' s).1.trans hs'.1.le, hs'.2.le.trans (h' s).2⟩
  · have htan : ((0, w 1) : LineSpace fun _ : Fin m => 1) ∈
        tangentSpace (sphereProd (fun _ : Fin m => 1) ×ˢ (univ : Set ℝ)) v :=
      (mem_tangentSpace_sphereProd hv.1).2 fun i => Finset.sum_eq_zero fun _ _ => mul_zero _
    rw [hmap] at ha hb
    obtain rfl | rfl : i = 0 ∨ i = 1 := by
      rcases i with ⟨_ | _ | i, hi⟩
      exacts [Or.inl rfl, Or.inr rfl, absurd hi (by omega)]
    · obtain rfl | rfl : j = (0 : Fin 2) ∨ j = (1 : Fin 2) := by
        rcases j with ⟨_ | _ | j, hj⟩
        exacts [Or.inl rfl, Or.inr rfl, absurd hj (show ¬ j + 2 < 2 by omega)]
      · exact absurd hb (not_le.2 (h s).1)
      · exact absurd ha (not_le.2 (h s).2)
    · refine ⟨(0, w 1), htan, fun i' hi' => ?_⟩
      obtain rfl : i' = 1 := le_antisymm (Fin.le_last i') hi'
      rw [fderiv_torusModel_map, placement_apply]
      rfl

/-- The model fits the intervals `[-2, -1]` and `[1, 2]` of the first direction and `[-1, 1]` of the
second. -/
theorem fits_torusModel_lieCuts (p : Icc (0 : ℝ) 1) :
    (torusModel L hL hinj γ hγ g hg).Fits lieCuts fun _ => p.1 :=
  fits_torusModel (fun _ => ⟨neg_one_lt_zero, one_pos⟩) fun _ => ⟨le_rfl, le_rfl⟩

/-- **The graph of the torus with the structure over `γ p`.** -/
theorem graph_torusModel (p : Icc (0 : ℝ) 1) :
    (torusModel L hL hinj γ hγ g hg).graph lieCuts (fun _ => p.1) (fun _ => p.2) =
      {q | ∃ (z : Fin m → Circle) (t : Ioo (-1 : ℝ) 1) (w : Fin m → ℝ) (s : ℝ),
        q = (((extendZero r (L p (planeVector fun i => z i)), ![0, (t : ℝ)], ExtSimplex.vertex 0),
          (extendZero r (L p (planeVector fun i => w i * Complex.I * z i)), ![0, s])),
          TotalSpace.mk' F (γ p) (g p z (w, s)))} := by
  ext q
  constructor
  · rintro ⟨⟨v, hv⟩, σ, u, hbox, rfl⟩
    have hu : lieVector v (lieTriv v hv.1 u) = u :=
      congrArg Subtype.val ((lieTriv v hv.1).symm_apply_apply u)
    have ht : v.2 ∈ Ioo (-1 : ℝ) 1 := hbox 1
    have hv' : v.1 = planeVector fun i => (circlePoint v.1 hv.1 i : ℂ) := by
      funext i j
      fin_cases j <;> rfl
    refine ⟨circlePoint v.1 hv.1, ⟨v.2, ht⟩, (lieTriv v hv.1 u).1, (lieTriv v hv.1 u).2,
      Prod.ext (Prod.ext (Prod.ext ?_ (Prod.ext ?_ (ExtSimplex.eq_vertex_zero σ)))
        (Prod.ext ?_ ?_)) rfl⟩
    · exact congrArg (fun x => extendZero r (L p x)) hv'
    · exact congrArg Prod.snd (placement_apply (L p) v)
    · rw [fderiv_torusModel_map, placement_apply]
      exact congrArg (fun x => extendZero r (L p x)) ((congrArg Prod.fst hu).symm.trans
        (congrArg Prod.fst (lieVector_eq hv.1 _)))
    · rw [fderiv_torusModel_map, placement_apply]
      rfl
  · rintro ⟨z, t, w, s, rfl⟩
    let v : LineSpace fun _ : Fin m => 1 := (planeVector fun i => (z i : ℂ), t)
    have hv : v.1 ∈ sphereProd fun _ : Fin m => 1 := planeVector_mem z
    refine ⟨⟨v, hv, mem_univ _⟩, ExtSimplex.vertex 0, (lieTriv v hv).symm (w, s), ?_, ?_⟩
    · refine (lieCuts.mem_boxFamily_iff _ _).2 (Fin.forall_fin_two.2 ⟨?_, t.2⟩)
      change (-2 : ℝ) < 0 ∧ (0 : ℝ) < 2
      norm_num
    · refine Prod.ext (Prod.ext (Prod.ext rfl (Prod.ext ?_ rfl)) (Prod.ext ?_ ?_)) ?_
      · exact (congrArg Prod.snd (placement_apply (L p) v)).symm
      · rw [fderiv_torusModel_map, placement_apply]
        exact congrArg (fun x => extendZero r (L p x)) (congrArg Prod.fst (lieVector_eq hv (w, s))).symm
      · rw [fderiv_torusModel_map, placement_apply]
        rfl
      · exact congrArg (fun c => TotalSpace.mk' F (γ p) (g p z c))
          ((lieTriv v hv).apply_symm_apply _).symm

end FurtherTheorems.ToriDetect
