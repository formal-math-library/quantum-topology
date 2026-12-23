/-
Structures on a torus given by families of frames.
-/
import Canon.Lemmas.Bordism.Torus.BaseCentre
import Canon.Lemmas.Bordism.Torus.LieFraming
import Canon.Lemmas.FurtherTheorems.TorusFrames.Framing

/-!
# Structures on a torus as families of frames

The angular speeds and the speed along the line trivialise the tangent spaces of a product of
circles times a line.  So a continuous family of frames of the bundle `E` over the product of the
circles gives a structure on the product with the line, constant along the line, and with it a
closed 1-morphism.  Homotopic families have values of a theory that are invertible together.

## Main definitions

* `FurtherTheorems.TorusFrames.Framing.str`: the structure on the product with the line.
* `FurtherTheorems.TorusFrames.Framing.IsInvertible`: the value at the closed 1-morphism is
  invertible.

## Main results

* `FurtherTheorems.TorusFrames.Framing.Homotopic.isInvertible_iff`: invariance under homotopies.
-/

noncomputable section

open Bundle Set Function CategoryTheory Simplicial Opposite HigherCat HigherCat.TwoFold
open HigherBord HigherBord.Torus FurtherTheorems.TorusCircles
open scoped ContDiff unitInterval

namespace FurtherTheorems.TorusFrames

/-- The speeds along the circles and along the line. -/
abbrev Speeds (κ : Type) : Type := (κ → ℝ) × ℝ

/-- The ambient space of the product of the circles and the line. -/
abbrev CircleLine (κ : Type) : Type := LineSpace fun _ : κ => 1

variable {κ : Type}

/-- The points of the circles with given coordinates. -/
def toCircles {z : κ → Fin 2 → ℝ} (hz : z ∈ sphereProd fun _ : κ => 1) (i : κ) : Circle :=
  ⟨⟨z i 0, z i 1⟩, mem_sphere_zero_iff_norm.2 <| by
    have h : ∑ j : Fin 2, z i j ^ 2 = 1 := hz i
    rw [Fin.sum_univ_two] at h
    rw [Complex.norm_eq_sqrt_sq_add_sq, h, Real.sqrt_one]⟩

/-- The coordinates of points of the circles. -/
def ofCircles (z : κ → Circle) (i : κ) : Fin 2 → ℝ := ![(z i : ℂ).re, (z i : ℂ).im]

theorem ofCircles_mem (z : κ → Circle) : ofCircles z ∈ sphereProd fun _ : κ => 1 := fun i => by
  have h := Circle.normSq_coe (z i)
  rw [Complex.normSq_apply] at h
  rw [Fin.sum_univ_two]
  simpa [ofCircles, sq] using h

theorem ofCircles_toCircles {z : κ → Fin 2 → ℝ} (hz : z ∈ sphereProd fun _ : κ => 1) :
    ofCircles (toCircles hz) = z :=
  funext fun _ => funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)

theorem continuous_ofCircles : Continuous (ofCircles (κ := κ)) := by
  refine continuous_pi fun i => continuous_pi (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
  · exact Complex.continuous_re.comp (continuous_subtype_val.comp (continuous_apply i))
  · exact Complex.continuous_im.comp (continuous_subtype_val.comp (continuous_apply i))

/-- The points depend continuously on their coordinates. -/
theorem continuous_toCircles {P : Type*} [TopologicalSpace P] {f : P → κ → Fin 2 → ℝ}
    (hf : Continuous f) (h : ∀ p, f p ∈ sphereProd fun _ : κ => 1) :
    Continuous fun p => toCircles (h p) :=
  continuous_pi fun i => Continuous.subtype_mk (Complex.equivRealProdCLM.symm.continuous.comp
    (((continuous_apply 0).comp ((continuous_apply i).comp hf)).prodMk
      ((continuous_apply 1).comp ((continuous_apply i).comp hf)))) _

/-- The speeds depend continuously on the point and the vector. -/
theorem continuous_lieSpeed {P : Type*} [TopologicalSpace P] {f g : P → LineSpace fun _ : κ => 1}
    (hf : Continuous f) (hg : Continuous g) : Continuous fun p => lieSpeed (f p) (g p) := by
  have h : ∀ {f : P → LineSpace fun _ : κ => 1}, Continuous f → ∀ (i : κ) (j : Fin 2),
      Continuous fun p => (f p).1 i j := fun hf i j =>
    (continuous_apply j).comp ((continuous_apply i).comp (continuous_fst.comp hf))
  exact (continuous_pi fun i => ((h hf i 0).mul (h hg i 1)).sub
    ((h hf i 1).mul (h hg i 0))).prodMk (continuous_snd.comp hg)

/-- The vectors depend continuously on the point and the speeds. -/
theorem continuous_lieVector {P : Type*} [TopologicalSpace P] {f : P → LineSpace fun _ : κ => 1}
    {g : P → (κ → ℝ) × ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun p => lieVector (f p) (g p) := by
  have h : ∀ (i : κ) (j : Fin 2), Continuous fun p => (f p).1 i j := fun i j =>
    (continuous_apply j).comp ((continuous_apply i).comp (continuous_fst.comp hf))
  have hw : ∀ i, Continuous fun p => (g p).1 i := fun i =>
    (continuous_apply i).comp (continuous_fst.comp hg)
  exact (continuous_pi fun i => continuous_pi (Fin.forall_fin_two.2
    ⟨((hw i).mul (h i 1)).neg, (hw i).mul (h i 0)⟩)).prodMk (continuous_snd.comp hg)

variable [Fintype κ] {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F]
  [NormedSpace ℝ F] {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] {n : ℕ}

theorem isSubmanifold_circles (hn : n = Fintype.card κ + 1) :
    IsSubmanifold n (sphereProd (fun _ : κ => 1) ×ˢ (univ : Set ℝ)) := by
  have h := isSubmanifold_sphereProd (W := ℝ) (fun _ : κ => 1)
  simpa [hn] using h

namespace Framing

/-- The family of structures on the product with the line given by frames over the product of
the circles and an interval. -/
def family (H : Framing F E ((κ → Circle) × I) (Speeds κ)) (hn : n = Fintype.card κ + 1) :
    StructuredFamily F E n (CircleLine κ) where
  carrier := sphereProd (fun _ : κ => 1) ×ˢ univ
  isSubmanifold := isSubmanifold_circles hn
  base v := H.base (toCircles v.1.2.1, v.2)
  continuous_base := H.continuous_base.comp ((continuous_toCircles
    (continuous_fst.comp (continuous_subtype_val.comp continuous_fst)) _).prodMk continuous_snd)
  triv v := (lieTriv v.1.1 v.1.2.1).trans (H.frame (toCircles v.1.2.1, v.2))
  continuous_triv :=
    have hv := continuous_fst.comp (continuous_subtype_val.comp continuous_fst)
    H.continuous_total ((continuous_toCircles (continuous_fst.comp hv) _).prodMk continuous_snd)
      (continuous_lieSpeed hv (continuous_snd.comp (continuous_subtype_val.comp continuous_fst)))

/-- The structure on the product with the line, constant along the line. -/
def str (ℓ : Framing F E (κ → Circle) (Speeds κ)) (hn : n = Fintype.card κ + 1) :
    StructuredSubset F E n (CircleLine κ) where
  carrier := sphereProd (fun _ : κ => 1) ×ˢ univ
  isSubmanifold := isSubmanifold_circles hn
  base v := ℓ.base (toCircles v.2.1)
  continuous_base := ℓ.continuous_base.comp (continuous_toCircles
    (continuous_fst.comp continuous_subtype_val) _)
  triv v := (lieTriv v.1 v.2.1).trans (ℓ.frame (toCircles v.2.1))
  continuous_triv :=
    have hv := continuous_fst.comp continuous_subtype_val
    ℓ.continuous_total (continuous_toCircles (continuous_fst.comp hv) _)
      (continuous_lieSpeed hv (continuous_snd.comp continuous_subtype_val))

variable [∀ x, TopologicalSpace (E x)] [FiberBundle F E] [VectorBundle ℝ F E]
  {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (1 + 1)}

/-- The closed 1-morphism of the structure has an invertible value, in both directions of the
line. -/
def IsInvertible (Z : (symmMonoidalFun (PBordStrGamma F E n (1 + 1)) C).Obj)
    (hn : n = Fintype.card κ + 1) (ℓ : Framing F E (κ → Circle) (Speeds κ)) : Prop :=
  AxisInvertible Z (ℓ.str hn)

variable {Z : (symmMonoidalFun (PBordStrGamma F E n (1 + 1)) C).Obj}
  {hn : n = Fintype.card κ + 1}

omit [∀ x, TopologicalSpace (E x)] [FiberBundle F E] [VectorBundle ℝ F E] in
/-- Fitting functions and cuts do not depend on the family. -/
theorem fits_str {ℓ : Framing F E (κ → Circle) (Speeds κ)}
    (ℓ' : Framing F E (κ → Circle) (Speeds κ)) {f : CircleLine κ → Fin (1 + 1) → ℝ} {J : Cuts 1 0}
    (h : (ℓ.str hn).Fits f J) : (ℓ'.str hn).Fits f J :=
  h.congr_carrier rfl

/-- **Homotopic families have cells in one path component.** -/
theorem Homotopic.piZero_mk_cell_eq {ℓ ℓ' : Framing F E (κ → Circle) (Speeds κ)}
    (h : ℓ.Homotopic ℓ') {f : CircleLine κ → Fin (1 + 1) → ℝ} (hf : ContDiff ℝ ∞ f) {J : Cuts 1 0}
    (hJ : (ℓ.str hn).Fits f J) : SSet.π₀.mk ((ℓ.str hn).cell f hf J hJ) =
      SSet.π₀.mk ((ℓ'.str hn).cell f hf J (fits_str ℓ' hJ)) := by
  obtain ⟨H, rfl, rfl⟩ := h
  have hJ' : ((H.family hn).at' 0).Fits f J := hJ
  exact (H.family hn).piZero_mk_cell_at_eq_of_homotopy (f := fun z => f z.1)
    (hf.comp contDiff_fst) hJ'.toHomotopy

/-- **Homotopic families have values that are invertible together.** -/
theorem Homotopic.isInvertible_iff (hC : IsSymmetricMonoidalComplete C)
    {ℓ ℓ' : Framing F E (κ → Circle) (Speeds κ)} (h : ℓ.Homotopic ℓ') :
    ℓ.IsInvertible Z hn ↔ ℓ'.IsInvertible Z hn :=
  ⟨fun hZ s hs m e _ hJ hm hs' => (invHor_congr hC (h.piZero_mk_cell_eq _ (fits_str ℓ hJ))).1
      (hZ s hs m e _ (fits_str ℓ hJ) hm hs'),
    fun hZ s hs m e _ hJ hm hs' => (invHor_congr hC (h.piZero_mk_cell_eq _ hJ)).2
      (hZ s hs m e _ (fits_str ℓ' hJ) hm hs')⟩

/-- **Every structure on the product with the line** has a value that is invertible together with
the one of some family of frames. -/
theorem exists_isInvertible_iff (hC : IsSymmetricMonoidalComplete C)
    (N : StructuredSubset F E n (CircleLine κ))
    (hN : N.carrier = sphereProd (fun _ : κ => 1) ×ˢ univ) :
    ∃ ℓ : Framing F E (κ → Circle) (Speeds κ), ℓ.IsInvertible Z hn ↔ AxisInvertible Z N := by
  have hmem : ∀ z : κ → Circle, ((ofCircles z, 0) : CircleLine κ) ∈ N.carrier := fun z =>
    hN ▸ ⟨ofCircles_mem z, mem_univ _⟩
  have hvec : ∀ (z : κ → Circle) (w : Speeds κ), lieVector ((ofCircles z, 0) : CircleLine κ) w ∈
      tangentSpace N.carrier ((ofCircles z, 0) : CircleLine κ) := fun z w =>
    hN ▸ lieVector_mem (ofCircles_mem z) w
  have hc : Continuous fun z : κ → Circle => ((ofCircles z, 0) : CircleLine κ) :=
    continuous_ofCircles.prodMk continuous_const
  have ht : ∀ v, tangentSpace (sphereProd (fun _ : κ => 1) ×ˢ (univ : Set ℝ)) v =
      tangentSpace N.carrier v := fun v => by rw [hN]
  let ℓ : Framing F E (κ → Circle) (Speeds κ) :=
    { base := fun z => N.base ⟨_, hmem z⟩
      continuous_base := N.continuous_base.comp (hc.subtype_mk _)
      frame := fun z => (lieTriv ((ofCircles z, 0) : CircleLine κ)
        (ofCircles_mem z)).symm.trans ((LinearEquiv.ofEq _ _ (ht _)).trans (N.triv ⟨_, hmem z⟩))
      continuous_frame := N.continuous_triv.comp (f := fun q : (κ → Circle) × Speeds κ =>
        (⟨(((ofCircles q.1, 0) : CircleLine κ), lieVector ((ofCircles q.1, 0) : CircleLine κ) q.2),
          hmem q.1, hvec q.1 q.2⟩ : {w : CircleLine κ × CircleLine κ //
            w.1 ∈ N.carrier ∧ w.2 ∈ tangentSpace N.carrier w.1}))
        (((hc.comp continuous_fst).prodMk
          (continuous_lieVector (hc.comp continuous_fst) continuous_snd)).subtype_mk _) }
  have h : IsCentrePath N (ℓ.str hn) N (fun _ x => (x, 0))
      fun _ _ => ContinuousLinearMap.id ℝ (CircleLine κ) := by
    refine ⟨rfl, hN, by fun_prop, continuous_const, fun _ _ x hx => hN ▸ ⟨hx, mem_univ _⟩,
      fun _ _ x _ u hu => hN ▸ hu, fun _ _ _ _ _ _ h => h, fun x u hv hu hv' hu' => ?_,
      fun x u hv hu hv' hu' => rfl⟩
    refine N.total_congr (Prod.ext (ofCircles_toCircles hv.1) rfl) ?_
    show lieVector (ofCircles (toCircles hv.1), 0) (lieSpeed (x, 0) u) = u
    rw [ofCircles_toCircles hv.1]
    exact congrArg Subtype.val ((lieTriv (x, 0) hv.1).symm_apply_apply ⟨u, hu⟩)
  exact ⟨ℓ, h.axisInvertible hC⟩

end Framing

end FurtherTheorems.TorusFrames
