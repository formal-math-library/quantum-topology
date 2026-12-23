import Canon.Lemmas.Bordism.Higher.FrameCovector
import Canon.Lemmas.Bordism.Higher.SignedCount
import Canon.Lemmas.Bordism.Higher.SimplexTangent

/-!
# The slices of a framed bordism of dimension three as oriented curves

In a framed bordism of dimension three the points at given heights in the last two directions form a
curve, when the first of these heights lies in an interval of the second direction.  The cross
product of the last two box coordinates, read in the frame, orients it.  Over an interval of the
first direction the curve is regular, and the sign of a point is that of the determinant of the
three box coordinates, read in the frame.  So the signed number of points at given heights is the
same over all intervals of the first direction.

## Main definitions

* `HigherBord.StrSimplex.boxDet`: the determinant of the box coordinates, read in the frame.
* `HigherBord.StrSimplex.detFibre`, `HigherBord.StrSimplex.detCount`: the points of a sign at given
  heights and their signed number.

## Main results

* `HigherBord.StrSimplex.detCount_eq_of_slice`: the signed number is the same over all intervals of
  the first direction.
* `HigherBord.StrSimplex.finite_detFibre`: there are finitely many points.
-/

open Bundle Filter Matrix Set Topology
open scoped ContDiff

noncomputable section

namespace HigherBord.StrSimplex

variable {r l : ℕ} {k : Fin 3 → ℕ}

section Vector

variable (σ : StrSimplex (EuclideanSpace ℝ (Fin 3)) (Trivial PUnit (EuclideanSpace ℝ (Fin 3)))
  r 3 3 k l)

/-- The vector field along the slices of a framed family of dimension three, the curves on which the
last two box coordinates are constant: the cross product of these coordinates, read in the frame. -/
def sliceVec (x : σ.M) : (Fin r → ℝ) × (Fin 3 → ℝ) :=
  ∑ j, (σ.frameCovec 1 x ⨯₃ σ.frameCovec 2 x) j • σ.frameVec j x

/-- The determinant of the box coordinates, read in the frame. -/
def boxDet (x : σ.M) : ℝ :=
  σ.frameCovec 0 x ⬝ᵥ σ.frameCovec 1 x ⨯₃ σ.frameCovec 2 x

variable {σ}

/-- The vector field along the slices is continuous. -/
theorem continuous_sliceVec : Continuous σ.sliceVec := by
  have h : ∀ i j, Continuous fun x => σ.frameCovec i x j := fun i j =>
    (continuous_apply j).comp (σ.continuous_frameCovec i)
  refine continuous_finsetSum _ fun j _ =>
    Continuous.smul (f := fun x => (σ.frameCovec 1 x ⨯₃ σ.frameCovec 2 x) j) ?_
      (σ.continuous_frameVec j)
  simp only [cross_apply]
  fin_cases j <;> simp <;> fun_prop

/-- The vector field is vertical. -/
theorem sliceVec_mem (x : σ.M) : σ.sliceVec x ∈ verticalSpace σ.M x :=
  Submodule.sum_mem _ fun _ _ => Submodule.smul_mem _ _ (Subtype.property _)

/-- The components of the vector field in the box. -/
theorem sliceVec_snd (x : σ.M) (i : Fin 3) : (σ.sliceVec x).2 i =
    σ.frameCovec i x ⬝ᵥ σ.frameCovec 1 x ⨯₃ σ.frameCovec 2 x := by
  simp [sliceVec, Prod.snd_sum, Finset.sum_apply, dotProduct, frameCovec, mul_comm]

/-- The determinant is continuous. -/
theorem continuous_boxDet : Continuous σ.boxDet :=
  ((continuous_apply 0).comp continuous_sliceVec.snd).congr fun x => sliceVec_snd x 0

/-- A vertical vector along a slice is a multiple of the vector field. -/
theorem exists_eq_smul_sliceVec {x : σ.M} (hx : σ.frameCovec 1 x ⨯₃ σ.frameCovec 2 x ≠ 0)
    {v : (Fin r → ℝ) × (Fin 3 → ℝ)} (hv : v ∈ verticalSpace σ.M x) (h1 : v.2 1 = 0)
    (h2 : v.2 2 = 0) : ∃ a : ℝ, v = a • σ.sliceVec x := by
  set w : Fin 3 → ℝ := (σ.triv x ⟨v, hv⟩ : EuclideanSpace ℝ (Fin 3)).ofLp with hw
  have h : (σ.frameCovec 1 x ⨯₃ σ.frameCovec 2 x) ⨯₃ w = 0 := by
    rw [cross_cross_eq_smul_sub_smul, hw, σ.frameCovec_dotProduct, σ.frameCovec_dotProduct]
    simp [h1, h2]
  have h' := mt crossProduct_ne_zero_iff_linearIndependent.2 (not_not.2 h)
  rw [LinearIndependent.pair_iff' hx] at h'
  push Not at h'
  obtain ⟨a, ha⟩ := h'
  refine ⟨a, ?_⟩
  rw [sliceVec, Finset.smul_sum]
  refine (σ.sum_smul_frameVec x ⟨v, hv⟩).symm.trans (Finset.sum_congr rfl fun j _ => ?_)
  rw [smul_smul]
  exact congrArg (· • σ.frameVec j x) (congrFun ha j).symm

/-- Where the last two coordinates are independent the vector field does not vanish. -/
theorem sliceVec_ne_zero {x : σ.M} (hx : σ.frameCovec 1 x ⨯₃ σ.frameCovec 2 x ≠ 0) :
    σ.sliceVec x ≠ 0 := by
  intro h
  let v : verticalSpace σ.M x := (σ.triv x).symm
    (WithLp.toLp 2 (σ.frameCovec 1 x ⨯₃ σ.frameCovec 2 x) : EuclideanSpace ℝ (Fin 3))
  have hv : v.1 = σ.sliceVec x := by
    rw [← σ.sum_smul_frameVec x v, (σ.triv x).apply_symm_apply]
    rfl
  have h0 : v = 0 := Subtype.ext (hv.trans h)
  have h1 := congrArg (σ.triv x) h0
  rw [(σ.triv x).apply_symm_apply, map_zero] at h1
  exact hx (congrArg (WithLp.ofLp (p := 2)) h1)

/-- Where the first coordinate lies in one of the intervals the determinant does not vanish. -/
theorem boxDet_ne_zero {m : Fin (k 0 + 1)} {x : σ.M} (h₁ : (σ.I 0).a m x.1.2.2 ≤ x.1.2.1 0)
    (h₂ : x.1.2.1 0 ≤ (σ.I 0).b m x.1.2.2) : σ.boxDet x ≠ 0 := by
  rw [boxDet, triple_product_eq_det]
  have h : ![σ.frameCovec 0 x, σ.frameCovec 1 x, σ.frameCovec 2 x] =
      (fun j : {j : Fin 3 // 0 ≤ j} => σ.frameCovec j x) ∘ fun i => ⟨i, Fin.zero_le i⟩ := by
    funext i
    fin_cases i <;> rfl
  have h' := (linearIndependent_frameCovec h₁ h₂).comp (fun i => ⟨i, Fin.zero_le i⟩)
    fun i i' hi => congrArg Subtype.val hi
  rw [← h] at h'
  exact ((isUnit_iff_isUnit_det _).1 (linearIndependent_rows_iff_isUnit.1 h')).ne_zero

variable (σ) in
/-- The points of a framed family at the heights `t` over the parameter `s` at which the
determinant has the sign `b`. -/
def detFibre (t : Fin 3 → ℝ) (s : ExtSimplex l) (b : Bool) : Set σ.M :=
  {x | x.1.2.1 = t ∧ x.1.2.2 = s ∧ HasSign b (σ.boxDet x)}

end Vector

section Curve

variable (σ : StrSimplex (EuclideanSpace ℝ (Fin 3)) (Trivial PUnit (EuclideanSpace ℝ (Fin 3)))
  r 3 3 k 0)

/-- The points of a framed bordism of dimension three at the heights `t₁` and `t₂` in the last two
directions. -/
def sliceCurve (t₁ t₂ : ℝ) : Set (Ambient r 3 0) :=
  {e | e ∈ Total.toAmbient '' σ.M ∧ e.2.1 1 = t₁ ∧ e.2.1 2 = t₂}

/-- The positive multiples of the vector field along the slices, in the ambient space. -/
def IsSliceVector (e u : Ambient r 3 0) : Prop :=
  ∃ x : σ.M, x.1.toAmbient = e ∧
    ∃ a : ℝ, 0 < a ∧ u = a • ((σ.sliceVec x).1, (σ.sliceVec x).2, (0 : Fin 1 → ℝ))

variable {σ}

/-- The positive multiples of a vector form a ray. -/
theorem isSliceVector_ray (e u u' : Ambient r 3 0) (h : σ.IsSliceVector e u)
    (h' : σ.IsSliceVector e u') : ∃ a : ℝ, 0 < a ∧ u' = a • u := by
  obtain ⟨x, rfl, a, ha, rfl⟩ := h
  obtain ⟨x', hx', a', ha', rfl⟩ := h'
  obtain rfl : x' = x := Subtype.ext (Total.toAmbient_injective hx')
  exact ⟨a' / a, div_pos ha' ha, by rw [smul_smul, div_mul_cancel₀ _ ha.ne']⟩

/-- At a height in an interval of the second direction the slice is a curve, with the vector field
as positive velocity. -/
theorem nonempty_sliceChart {t₁ t₂ : ℝ} {j : Fin (k 1 + 1)}
    (h₁ : (σ.I 1).a j (ExtSimplex.vertex 0) ≤ t₁) (h₂ : t₁ ≤ (σ.I 1).b j (ExtSimplex.vertex 0))
    (p : Ambient r 3 0) (hp : p ∈ σ.sliceCurve t₁ t₂) :
    Nonempty (OrientedArcChart (σ.sliceCurve t₁ t₂) σ.IsSliceVector p) := by
  have hs : ∀ s : ExtSimplex 0, s = ExtSimplex.vertex 0 := fun _ => Subsingleton.elim _ _
  obtain ⟨⟨x, hx, rfl⟩, hx1, hx2⟩ := hp
  have hcross : ∀ y : σ.M, y.1.2.1 1 = t₁ → σ.frameCovec 1 y ⨯₃ σ.frameCovec 2 y ≠ 0 := by
    intro y hy
    refine cross_frameCovec_ne_zero (m := j) ?_ ?_ <;> rwa [hs y.1.2.2, hy]
  have hzero : ∀ y : σ.M, ∀ e ∈ tangentSpace (Total.toAmbient '' σ.M) y.1.toAmbient,
      e.2.2 = 0 := by
    intro y e he
    obtain ⟨-, c, F, -, hF, -⟩ := σ.submersion y y.2
    have h := hF.simplexProj_mem y.2 (tangentSpace_le_ker hF he)
    refine funext fun i => ?_
    obtain rfl : i = 0 := Fin.fin_one_eq_zero i
    simpa [simplexDirection, simplexProj] using h
  obtain ⟨-, c, F, hc, hF, -, hT⟩ := σ.cut_submersive 1 j x hx
    (by rw [hs x.2.2]; exact h₁.trans_eq hx1.symm) (by rw [hs x.2.2]; exact hx1.trans_le h₂)
  let vec : σ.M → Ambient r 3 0 := fun y => ((σ.sliceVec y).1, (σ.sliceVec y).2, 0)
  have hvec : Continuous vec :=
    continuous_sliceVec.fst.prodMk (continuous_sliceVec.snd.prodMk continuous_const)
  have hw : fderiv ℝ F x.toAmbient (vec ⟨x, hx⟩) = 0 :=
    tangentSpace_le_ker hF (sliceVec_mem (⟨x, hx⟩ : σ.M))
  have hw0 : vec ⟨x, hx⟩ ≠ 0 := fun h => sliceVec_ne_zero (hcross ⟨x, hx⟩ hx1)
    (Prod.ext (congrArg Prod.fst h :) (congrArg (fun v : Ambient r 3 0 => v.2.1) h :))
  obtain ⟨L, hL⟩ := SeparatingDual.exists_eq_one (R := ℝ) hw0
  let P : Ambient r 3 0 →L[ℝ] ℝ × ℝ × ℝ := (coordT r 3 0 1).prod ((coordT r 3 0 2).prod L)
  have hvP : ∀ (y : σ.M) (i : Fin 3), i ≠ 0 → (vec y).2.1 i = 0 := by
    intro y i hi
    refine (sliceVec_snd y i).trans ?_
    fin_cases i
    · exact absurd rfl hi
    · exact dot_self_cross _ _
    · exact dot_cross_self _ _
  have hsurj : Function.Surjective ((fderiv ℝ F x.toAmbient).prod P) := by
    rintro ⟨y, a, b, τ⟩
    obtain ⟨e₁, rfl⟩ := hF.2.1 y
    obtain ⟨e₂, he₂, hpe₂⟩ := hT ((fun i => ![0, a, b] i.1 - e₁.2.1 i.1), 0)
      ⟨trivial, Submodule.zero_mem _⟩
    have h1 : e₂.2.1 1 = a - e₁.2.1 1 := congrFun (congrArg Prod.fst hpe₂) ⟨1, le_rfl⟩
    have h2 : e₂.2.1 2 = b - e₁.2.1 2 := congrFun (congrArg Prod.fst hpe₂) ⟨2, by decide⟩
    refine ⟨e₁ + e₂ + (τ - L (e₁ + e₂)) • vec ⟨x, hx⟩, Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))⟩
    · simp [he₂, hw]
    · simp [P, h1, hvP]
    · simp [P, h2, hvP]
    · simp [P, hL]
  have hbij : Function.Bijective ((fderiv ℝ F x.toAmbient).prod P) := by
    refine ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := ((fderiv ℝ F x.toAmbient).prod P).toLinearMap) ?_).2 hsurj, hsurj⟩
    rw [← hc]
    simp [Module.finrank_prod]
  obtain ⟨V, B, ψ, hV, hxV, hB, hPB, hψx, hcd, hmem, huniq, htan⟩ :=
    hF.exists_graph ⟨x, hx, rfl⟩ P hbij
  -- near the point the vector field has a positive coordinate
  obtain ⟨O, hO, hOL⟩ :=
    (Total.isInducing_toAmbient.comp Topology.IsInducing.subtypeVal).isOpen_iff.1
      (isOpen_lt continuous_const (L.continuous.comp hvec) : IsOpen {y : σ.M | 0 < L (vec y)})
  have hON : ∀ y : σ.M, y.1.toAmbient ∈ O ↔ 0 < L (vec y) := fun y => Set.ext_iff.1 hOL y
  let g : ℝ → ℝ × ℝ × ℝ := fun s => (t₁, t₂, L x.toAmbient + s)
  have hg0 : g 0 = P x.toAmbient :=
    Prod.ext hx1.symm (Prod.ext hx2.symm (add_zero _))
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1
    (((hcd.continuousOn.isOpen_inter_preimage hB hO).preimage
      (by fun_prop : Continuous g)).mem_nhds (show g 0 ∈ B ∩ ψ ⁻¹' O by
        rw [hg0]
        exact ⟨hPB, by rw [mem_preimage, hψx, hON ⟨x, hx⟩, hL]; exact one_pos⟩))
  have hin : ∀ s ∈ Ioo (-δ) δ, g s ∈ B ∧ ψ (g s) ∈ O := fun s hs' => hball <| by
    rwa [mem_ball_zero_iff, Real.norm_eq_abs, abs_lt]
  refine ⟨{
    δ := δ
    L := L
    α := fun s => ψ (g s)
    v := fun s => fderiv ℝ ψ (g s) (0, 0, 1)
    W := V ∩ (fun e => L e - L x.toAmbient) ⁻¹' Ioo (-δ) δ
    δ_pos := hδ
    isOpen_W := hV.inter (isOpen_Ioo.preimage (L.continuous.sub continuous_const))
    mem_W := ⟨hxV, by simpa using hδ⟩
    α_zero := by rw [hg0, hψx]
    hasDerivAt := fun s hs' => ?_
    pos := fun s hs' => ?_
    α_mem := fun s hs' => ?_
    coord_α := fun s hs' => congrArg (fun q => q.2.2) (hmem _ (hin s hs').1).2
    coord_mem := fun e he => he.2.2
    α_coord := fun e he => ?_ }⟩
  · have hd := (hcd.differentiableOn one_ne_zero).differentiableAt (hB.mem_nhds (hin s hs').1)
    refine hd.hasFDerivAt.comp_hasDerivAt s ?_
    exact (hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk
      ((hasDerivAt_id s).const_add _))
  · obtain ⟨hgB, hgO⟩ := hin s hs'
    obtain ⟨⟨⟨y, hy, hyψ⟩, -⟩, hPψ⟩ := hmem _ hgB
    obtain ⟨ht, hPt⟩ := htan _ hgB (0, 0, 1)
    rw [← hyψ] at ht hgO hPψ ⊢
    have h0 := hzero ⟨y, hy⟩ _ ht
    set u := fderiv ℝ ψ (g s) (0, 0, 1)
    have hu : u = (u.1, u.2.1, 0) := Prod.ext rfl (Prod.ext rfl h0)
    have huv : (u.1, u.2.1) ∈ verticalSpace σ.M y := by
      show (u.1, u.2.1, (0 : Fin 1 → ℝ)) ∈ tangentSpace (Total.toAmbient '' σ.M) y.toAmbient
      rwa [← hu]
    obtain ⟨a, ha⟩ := exists_eq_smul_sliceVec (hcross ⟨y, hy⟩ (congrArg Prod.fst hPψ)) huv
      (congrArg Prod.fst hPt) (congrArg (fun q => q.2.1) hPt)
    have hua : u = a • vec ⟨y, hy⟩ := by
      rw [hu]
      exact Prod.ext (congrArg Prod.fst ha :) (Prod.ext (congrArg Prod.snd ha :) (smul_zero _).symm)
    refine ⟨⟨y, hy⟩, rfl, a, ?_, hua⟩
    have h1 : L u = 1 := congrArg (fun q => q.2.2) hPt
    rw [hua, map_smul, smul_eq_mul] at h1
    exact pos_of_mul_pos_left (h1 ▸ one_pos) ((hON ⟨y, hy⟩).1 hgO).le
  · obtain ⟨hm, hP'⟩ := hmem _ (hin s hs').1
    refine ⟨⟨hm.1, congrArg Prod.fst hP', congrArg (fun q => q.2.1) hP'⟩, hm.2, ?_⟩
    show L (ψ (g s)) - L x.toAmbient ∈ Ioo (-δ) δ
    rw [show L (ψ (g s)) = L x.toAmbient + s from congrArg (fun q => q.2.2) hP',
      add_sub_cancel_left]
    exact hs'
  · obtain ⟨⟨heM, he1, he2⟩, heV, -⟩ := he
    have h := (huniq e ⟨heM, heV⟩).2
    rw [show P e = g (L e - L x.toAmbient) from
      Prod.ext he1 (Prod.ext he2 (add_sub_cancel _ _).symm)] at h
    exact h

variable {t t' : Fin 3 → ℝ} {j j' : Fin (k 0 + 1)} {j₁ : Fin (k 1 + 1)}

/-- The points of a sign at given heights are those of the oriented slice. -/
theorem image_detFibre (b : Bool) : (fun x : σ.M => x.1.toAmbient) ''
    σ.detFibre t (ExtSimplex.vertex 0) b =
      orientedFibre (σ.sliceCurve (t 1) (t 2)) (coordT r 3 0 0) σ.IsSliceVector (t 0) b := by
  have hsign : ∀ (x : σ.M) (a : ℝ), 0 < a → ((if b then 0 < a * (σ.sliceVec x).2 0 else
      a * (σ.sliceVec x).2 0 < 0) ↔ HasSign b (σ.boxDet x)) := fun x a ha => by
    rw [sliceVec_snd]
    cases b
    · exact smul_neg_iff_of_pos_left ha
    · exact mul_pos_iff_of_pos_left ha
  ext e
  constructor
  · rintro ⟨x, ⟨hxt, -, hx⟩, rfl⟩
    exact ⟨⟨⟨x.1, x.2, rfl⟩, congrFun hxt 1, congrFun hxt 2⟩, congrFun hxt 0, _,
      ⟨x, rfl, 1, one_pos, rfl⟩, (hsign x 1 one_pos).2 hx⟩
  · rintro ⟨⟨-, h1, h2⟩, h0, u, ⟨x, rfl, a, ha, rfl⟩, hu⟩
    exact ⟨x, ⟨funext (Fin.forall_fin_succ.2 ⟨h0, Fin.forall_fin_two.2 ⟨h1, h2⟩⟩),
      Subsingleton.elim _ _, (hsign x a ha).1 hu⟩, rfl⟩

/-- The part of a slice between two heights in the first direction is compact. -/
theorem isCompact_sliceCurve (h : ∀ u ∈ uIcc (t 0) (t' 0),
      ((![u, t 1, t 2], ExtSimplex.vertex 0) : (Fin 3 → ℝ) × ExtSimplex 0) ∈ boxFamily σ.I) :
    IsCompact {e | e ∈ σ.sliceCurve (t 1) (t 2) ∧ coordT r 3 0 0 e ∈ uIcc (t 0) (t' 0)} := by
  have hK : IsCompact ((fun u : ℝ => ((![u, t 1, t 2], ExtSimplex.vertex 0) :
      (Fin 3 → ℝ) × ExtSimplex 0)) '' uIcc (t 0) (t' 0)) := by
    refine isCompact_uIcc.image (Continuous.prodMk (continuous_pi fun i => ?_) continuous_const)
    fin_cases i <;> simp <;> fun_prop
  have h := (σ.proper _ (by rintro _ ⟨u, hu, rfl⟩; exact h u hu) hK).image
    Total.continuous_toAmbient
  convert h using 1
  ext e
  constructor
  · rintro ⟨⟨⟨y, hy, rfl⟩, h1, h2⟩, h0⟩
    refine ⟨y, ⟨hy, _, h0, Prod.ext (funext fun i => ?_) (Subsingleton.elim _ _)⟩, rfl⟩
    fin_cases i
    exacts [rfl, h1.symm, h2.symm]
  · rintro ⟨y, ⟨hy, u, hu, hyu⟩, rfl⟩
    have h1 : ![u, t 1, t 2] = y.2.1 := congrArg Prod.fst hyu
    exact ⟨⟨⟨y, hy, rfl⟩, (congrFun h1 1).symm, (congrFun h1 2).symm⟩,
      show y.2.1 0 ∈ _ from congrFun h1 0 ▸ hu⟩

/-- The slice is regular at its points in the intervals of the first direction. -/
theorem exists_isSliceVector {e : Ambient r 3 0} {t₁ t₂ : ℝ} (he : e ∈ σ.sliceCurve t₁ t₂)
    (h : e.2.1 0 ∈ Ioo ((σ.I 0).a j (ExtSimplex.vertex 0)) ((σ.I 0).b j (ExtSimplex.vertex 0))) :
    ∃ u, σ.IsSliceVector e u ∧ coordT r 3 0 0 u ≠ 0 := by
  obtain ⟨⟨x, hx, rfl⟩, -⟩ := he
  have hs : x.2.2 = ExtSimplex.vertex 0 := Subsingleton.elim _ _
  refine ⟨_, ⟨⟨x, hx⟩, rfl, 1, one_pos, rfl⟩, ?_⟩
  rw [one_smul]
  exact (sliceVec_snd _ 0).trans_ne
    (boxDet_ne_zero (m := j) (x := ⟨x, hx⟩) (hs ▸ h.1.le) (hs ▸ h.2.le))

variable (σ) in
/-- The signed number of points of a framed bordism at given heights. -/
def detCount (t : Fin 3 → ℝ) : ℤ :=
  (σ.detFibre t (ExtSimplex.vertex 0) true).ncard - (σ.detFibre t (ExtSimplex.vertex 0) false).ncard

/-- **Changing the height in the first direction.** The signed number of points is the same over all
intervals of the first direction, when the second height is in an interval too. -/
theorem detCount_eq_of_slice (h : ∀ i, t i ∈ Ioo ((σ.I i).a 0 (ExtSimplex.vertex 0))
      ((σ.I i).b (Fin.last _) (ExtSimplex.vertex 0)))
    (h₀ : t 0 ∈ Ioo ((σ.I 0).a j (ExtSimplex.vertex 0)) ((σ.I 0).b j (ExtSimplex.vertex 0)))
    (h₀' : t' 0 ∈ Ioo ((σ.I 0).a j' (ExtSimplex.vertex 0)) ((σ.I 0).b j' (ExtSimplex.vertex 0)))
    (h₁ : t 1 ∈ Ioo ((σ.I 1).a j₁ (ExtSimplex.vertex 0)) ((σ.I 1).b j₁ (ExtSimplex.vertex 0)))
    (h1 : t' 1 = t 1) (h2 : t' 2 = t 2) : σ.detCount t = σ.detCount t' := by
  have hcard : ∀ (t : Fin 3 → ℝ) b, (σ.detFibre t (ExtSimplex.vertex 0) b).ncard =
      (orientedFibre (σ.sliceCurve (t 1) (t 2)) (coordT r 3 0 0) σ.IsSliceVector (t 0) b).ncard :=
    fun t b => by
      rw [← image_detFibre, ncard_image_of_injective _ fun x y h =>
        Subtype.ext (Total.toAmbient_injective h)]
  have hends : t' 0 ∈ Ioo ((σ.I 0).a 0 (ExtSimplex.vertex 0))
      ((σ.I 0).b (Fin.last _) (ExtSimplex.vertex 0)) :=
    ⟨((σ.I 0).a_mono 0 _ (Fin.zero_le _) _).trans_lt h₀'.1,
      h₀'.2.trans_le ((σ.I 0).b_mono _ _ (Fin.le_last _) _)⟩
  simp only [detCount, hcard, h1, h2]
  refine orientedFibreCount_eq isSliceVector_ray (nonempty_sliceChart h₁.1.le h₁.2.le)
    (isCompact_sliceCurve fun u hu i => ?_) fun e he he0 => ?_
  · fin_cases i
    exacts [ordConnected_Ioo.uIcc_subset (h 0) hends hu, h 1, h 2]
  · obtain h0 | h0 := he0
    · exact exists_isSliceVector he (j := j) ((show e.2.1 0 = t 0 from h0) ▸ h₀)
    · exact exists_isSliceVector he (j := j') ((show e.2.1 0 = t' 0 from h0) ▸ h₀')

/-- There are finitely many points at given heights. -/
theorem finite_detFibre (h : ∀ i, t i ∈ Ioo ((σ.I i).a 0 (ExtSimplex.vertex 0))
      ((σ.I i).b (Fin.last _) (ExtSimplex.vertex 0)))
    (h₀ : t 0 ∈ Ioo ((σ.I 0).a j (ExtSimplex.vertex 0)) ((σ.I 0).b j (ExtSimplex.vertex 0)))
    (h₁ : t 1 ∈ Ioo ((σ.I 1).a j₁ (ExtSimplex.vertex 0)) ((σ.I 1).b j₁ (ExtSimplex.vertex 0)))
    (b : Bool) : (σ.detFibre t (ExtSimplex.vertex 0) b).Finite := by
  have hK := isCompact_sliceCurve (t := t) (t' := t) (σ := σ) fun u hu i => by
    rw [uIcc_self, mem_singleton_iff] at hu
    subst hu
    fin_cases i
    exacts [h 0, h 1, h 2]
  simp only [uIcc_self, mem_singleton_iff] at hK
  have hfin := finite_orientedFibre isSliceVector_ray (nonempty_sliceChart h₁.1.le h₁.2.le) hK
    fun e he he0 => exists_isSliceVector he (j := j) ((show e.2.1 0 = t 0 from he0) ▸ h₀)
  refine Finite.of_finite_image (f := fun x : σ.M => x.1.toAmbient) ?_ fun x _ y _ h =>
    Subtype.ext (Total.toAmbient_injective h)
  rw [image_detFibre]
  exact hfin.subset fun e he => ⟨he.1, he.2.1⟩

end Curve

end HigherBord.StrSimplex
