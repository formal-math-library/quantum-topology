/-
The signed ends of the lifts of the moved frames of a developing pair.
-/
import Canon.Lemmas.Hyperbolic.SpinLift.LoopSign
import Canon.Lemmas.Hyperbolic.SpinLift.Transport

/-!
# Signed ends of moved frames

A path of transporters at `q₀` moves a frame along a path of frames. Turning the isometries at
`q₀` once around an axis moves the frame along a rotation loop, on which every spin structure is
`-1`; hence the product of the value of the spin structure on the moved frames with the last
matrix depends only on the covering transformation, and it is multiplicative in it.

* `Hyperbolic.DevelopingPair.exists_moebius_eq_hol`: the holonomy of an oriented immersed
  developing pair consists of Möbius transformations.
* `Hyperbolic.DevelopingPair.loopSign_flipLoop`: turning once around reverses the sign.
* `Hyperbolic.DevelopingPair.signedEnd_eq`, `signedEnd_mul`: the signed ends depend only on the
  covering transformation and are multiplicative in it.
-/

open Filter Topology
open scoped Manifold MatrixGroups
open Module Manifold Matrix

noncomputable section

namespace Hyperbolic

open UpperHalfSpace OrientedFrameBundle

/-- The diagonal matrix of `exp (i θ)` and `exp (-i θ)`. -/
def circleMatrix (θ : ℝ) : SL(2, ℂ) :=
  ⟨!![Complex.exp (θ * Complex.I), 0; 0, Complex.exp (-(θ * Complex.I))], by
    rw [det_fin_two_of, mul_zero, sub_zero, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]⟩

/-- The diagonal matrix depends continuously on the angle. -/
theorem continuous_circleMatrix : Continuous circleMatrix := by
  have h : Continuous fun θ : ℝ => (θ : ℂ) * Complex.I :=
    Complex.continuous_ofReal.mul continuous_const
  refine Continuous.subtype_mk (continuous_matrix fun i j => ?_) _
  fin_cases i <;> fin_cases j
  · exact Complex.continuous_exp.comp h
  · exact continuous_const
  · exact continuous_const
  · exact Complex.continuous_exp.comp h.neg

/-- The diagonal matrix fixes the base point. -/
theorem moebius_circleMatrix_basePoint (θ : ℝ) :
    moebius (circleMatrix θ) basePoint = basePoint := by
  have hn : Complex.normSq (Complex.exp (-((θ : ℂ) * Complex.I))) = 1 := by
    rw [Complex.normSq_eq_norm_sq, ← neg_mul, ← Complex.ofReal_neg,
      Complex.norm_exp_ofReal_mul_I, one_pow]
  show circleMatrix θ • basePoint = basePoint
  refine UpperHalfSpace.ext ?_ ?_
  · rw [smul_z]
    simp [circleMatrix, basePoint_z]
  · rw [smul_t]
    simp [circleMatrix, denom, basePoint_z, basePoint_t, hn]

/-- The differential at the base point of the diagonal matrix turns the horizontal plane by twice
the angle. -/
theorem fderiv_circleMatrix (θ : ℝ) (v : ℂ × ℝ) :
    fderiv ℝ (coordinateMap (moebius (circleMatrix θ))) (coords basePoint) v =
      (Complex.exp ((2 * θ : ℝ) * Complex.I) * v.1, v.2) := by
  let L : ℂ × ℝ →L[ℝ] ℂ × ℝ :=
    ((ContinuousLinearMap.mul ℝ ℂ) (Complex.exp ((2 * θ : ℝ) * Complex.I))).prodMap
      (ContinuousLinearMap.id ℝ ℝ)
  have hn : Complex.normSq (Complex.exp (-((θ : ℂ) * Complex.I))) = 1 := by
    rw [Complex.normSq_eq_norm_sq, ← neg_mul, ← Complex.ofReal_neg,
      Complex.norm_exp_ofReal_mul_I, one_pow]
  have h1 : coordinateMap (moebius (circleMatrix θ)) =ᶠ[𝓝 (coords basePoint)] L := by
    filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds
      (show (0 : ℝ) < (coords basePoint).2 from basePoint.t_pos)] with y hy
    rw [coordinateMap, dif_pos hy]
    refine Prod.ext ?_ ?_
    · show (circleMatrix θ • UpperHalfSpace.mk y.1 y.2 hy).z = _
      rw [smul_z]
      simp [circleMatrix, denom, hn, L]
      rw [← Complex.exp_conj]
      simp
      rw [mul_right_comm, ← Complex.exp_add]
      congr 2
      ring
    · show (circleMatrix θ • UpperHalfSpace.mk y.1 y.2 hy).t = _
      rw [smul_t]
      simp [circleMatrix, denom, hn, L]
  rw [h1.fderiv_eq, L.fderiv]
  rfl

/-- A linear map on the turned horizontal unit vectors, in terms of its values on the unit
vectors. -/
theorem apply_turned (D : ℂ × ℝ →L[ℝ] ℂ × ℝ) (w : ℂ) :
    D (w * 1, 0) = w.re • D (1, 0) + w.im • D (Complex.I, 0) ∧
      D (w * Complex.I, 0) = -w.im • D (1, 0) + w.re • D (Complex.I, 0) := by
  simp only [← map_smul, ← map_add]
  constructor <;> congr 1 <;> refine Prod.ext ?_ (by simp)
  · simp [Complex.re_add_im]
  · apply Complex.ext <;> simp

/-- An isometry carries orthonormal tuples to orthonormal tuples. -/
theorem isHyperbolicOrthonormal_fderiv_iso (f : UpperHalfSpace ≃ᵢ UpperHalfSpace)
    {z : UpperHalfSpace} {n : ℕ} {w : Fin n → ℂ × ℝ} (hw : IsHyperbolicOrthonormal z w) :
    IsHyperbolicOrthonormal (f z) fun i => fderiv ℝ (coordinateMap f) (coords z) (w i) := by
  intro i j
  have h := inner_fderiv_coordinateMap f z (w i) (w j)
  rw [hw i j] at h
  have ht : z.t ^ 2 ≠ 0 := pow_ne_zero _ z.t_pos.ne'
  refine mul_right_cancel₀ ht ?_
  rw [h]
  split_ifs <;> ring

namespace DevelopingPair

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ V H}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I 1 X]
  {E : Type*} [TopologicalSpace E] {Γ : Type*} [Group Γ] [MulAction Γ E]
  {e : X ≃ₜ MulAction.orbitRel.Quotient Γ E} {o : Manifold.Orientation I X}
  {P : DevelopingPair e} {q₀ : E}

/-- The identity transporter. -/
def baseTransporter (P : DevelopingPair e) (q₀ : E) : transporters P q₀ :=
  ⟨(q₀, 1), by show moebius 1 _ = _; rw [map_one]; rfl⟩

/-- The identity transporter fixes every frame. -/
theorem transportFrame_baseTransporter (hP : P.IsImmersion I) (p : OrientedFrameBundle o)
    (hp : p.1.1 = e.symm (Quotient.mk _ q₀)) :
    transportFrame hP p hp (baseTransporter P q₀) = p :=
  transportFrame_eq hP p hp _ hp fun i => by
    show fderiv ℝ (coordinateMap (moebius 1)) (coords (P.dev q₀)) _ = _
    rw [map_one, fderiv_coordinateMap_one]
    rfl

/-- A transporter `(γ • q₀, M)` over the holonomy of `γ` fixes every frame at the projection of
`q₀`. -/
theorem transportFrame_eq_self (hP : P.IsImmersion I) (p : OrientedFrameBundle o)
    (hp : p.1.1 = e.symm (Quotient.mk _ q₀)) {γ : Γ} (x : transporters P q₀)
    (hx : x.1.1 = γ • q₀) (hM : moebius x.1.2 = P.hol γ) : transportFrame hP p hp x = p :=
  transportFrame_eq hP p hp x (by rw [hx, P.proj_smul_eq]; exact hp) fun i => by
    rw [hx, hM, developedFrame_smul hP γ q₀ p hp]

/-- The holonomy of an oriented developing pair with immersed developing map consists of Möbius
transformations. -/
theorem exists_moebius_eq_hol (hP : P.IsImmersion I) (o : Manifold.Orientation I X) (q₀ : E)
    (γ : Γ) : ∃ M : SL(2, ℂ), moebius M = P.hol γ := by
  obtain ⟨p, hp⟩ := exists_proj_eq o (by rw [hP.finrank_eq q₀]; norm_num)
    (e.symm (Quotient.mk _ q₀))
  let A := toPointMatrix (P.dev (γ • q₀)) * (toPointMatrix (P.dev q₀))⁻¹
  let x : transporters P q₀ := ⟨(γ • q₀, A), by
    show moebius A _ = _
    rw [map_mul, IsometryEquiv.mul_apply, moebius_toPointMatrix_inv, moebius_toPointMatrix]⟩
  obtain ⟨p', hp', -, hdev⟩ := exists_transported hP p hp x
  have hp2 : p.1.1 = e.symm (Quotient.mk _ x.1.1) := by
    show p.1.1 = e.symm (Quotient.mk _ (γ • q₀))
    rw [P.proj_smul_eq]
    exact hp
  obtain ⟨b, L, -, -, -, hLb⟩ := exists_equiv_developedFrame hP q₀ p hp
  have h := det_developedFrame_mul_pos hP x.1.1 hp' hp2 (b.map L)
  have h1 : P.developedFrame x.1.1 p =
      (fderiv ℝ (coordinateMap (P.hol γ)) (coords (P.dev q₀))).toLinearMap ∘ b.map L :=
    funext fun i => by rw [hLb]; exact developedFrame_smul hP γ q₀ p hp i
  have h2 : transportVectors P q₀ p x.1.2 =
      (fderiv ℝ (coordinateMap (moebius A)) (coords (P.dev q₀))).toLinearMap ∘ b.map L :=
    funext fun i => by rw [hLb]; rfl
  rw [hdev, h1, h2, Basis.det_comp, Basis.det_comp, Basis.det_self, mul_one, mul_one] at h
  exact (mem_range_moebius_iff_det_fderiv_pos (P.hol γ) (P.dev q₀)).2
    ((mul_pos_iff_of_pos_left (det_fderiv_moebius_pos A (P.dev q₀))).1 h)

/-- The tuple `(1, 0)`, `(i, 0)`, `(0, s)` of `ℂ × ℝ`, the last vector for the indices beyond
the second. -/
def standardTuple (n : ℕ) (s : ℝ) (k : Fin n) : ℂ × ℝ :=
  if k.1 = 0 then (1, 0) else if k.1 = 1 then (Complex.I, 0) else (0, s)

/-- At the projection of every point there is a frame whose developed frame is the image of a
standard orthonormal tuple at the base point. -/
theorem exists_standardFrame (hP : P.IsImmersion I) (o : Manifold.Orientation I X) (q : E) :
    ∃ (p : OrientedFrameBundle o) (s : ℝ), p.1.1 = e.symm (Quotient.mk _ q) ∧ s ^ 2 = 1 ∧
      ∀ k, P.developedFrame q p k =
        fderiv ℝ (coordinateMap (moebius (toPointMatrix (P.dev q)))) (coords basePoint)
          (standardTuple (finrank ℝ V) s k) := by
  have h3 := hP.finrank_eq q
  obtain ⟨p₁, hp₁⟩ := exists_proj_eq o (by rw [h3]; norm_num) (e.symm (Quotient.mk _ q))
  obtain ⟨b, L, -, -, -, hLb⟩ := exists_equiv_developedFrame hP q p₁ hp₁
  let D := fderiv ℝ (coordinateMap (moebius (toPointMatrix (P.dev q)))) (coords basePoint)
  let S : Basis (Fin (finrank ℝ V)) ℝ (ℂ × ℝ) :=
    ((Complex.basisOneI.prod (Basis.singleton (Fin 1) ℝ)).reindex finSumFinEquiv).reindex
      (finCongr h3.symm)
  have hS : ⇑S = standardTuple (finrank ℝ V) 1 := by
    funext k
    obtain ⟨j, rfl⟩ : ∃ j : Fin 3, k = finCongr h3.symm j :=
      ⟨finCongr h3 k, Fin.ext (by simp)⟩
    simp only [S, Basis.reindex_apply, Equiv.symm_apply_apply]
    fin_cases j
    · show (Complex.basisOneI.prod (Basis.singleton (Fin 1) ℝ)) (Sum.inl 0) = _
      simp [standardTuple]
    · show (Complex.basisOneI.prod (Basis.singleton (Fin 1) ℝ)) (Sum.inl 1) = _
      simp [standardTuple]
    · show (Complex.basisOneI.prod (Basis.singleton (Fin 1) ℝ)) (Sum.inr 0) = _
      simp [standardTuple]
  set B := b.map L with hB
  have hne : B.det (D.toLinearMap ∘ S) ≠ 0 := by
    rw [Basis.det_comp]
    exact mul_ne_zero (det_fderiv_coordinateMap_ne_zero _ _) (B.isUnit_det S).ne_zero
  have hflip : B.det (D.toLinearMap ∘ standardTuple (finrank ℝ V) (-1)) =
      -B.det (D.toLinearMap ∘ S) := by
    let i₂ : Fin (finrank ℝ V) := finCongr h3.symm 2
    have hupd : standardTuple (finrank ℝ V) (-1) =
        Function.update (⇑S) i₂ ((-1 : ℝ) • S i₂) := by
      funext k
      rw [hS]
      obtain ⟨j, rfl⟩ : ∃ j : Fin 3, k = finCongr h3.symm j :=
        ⟨finCongr h3 k, Fin.ext (by simp)⟩
      fin_cases j <;> simp [standardTuple, Function.update, i₂, Fin.ext_iff]
    rw [Basis.det_comp, Basis.det_comp, hupd, AlternatingMap.map_update_smul,
      Function.update_eq_self, smul_eq_mul]
    ring
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨p, hp, -, hd⟩ := exists_developedFrame_eq hP q p₁ hp₁ B
      (w := D.toLinearMap ∘ standardTuple (finrank ℝ V) (-1))
      (by rw [← hLb, Basis.det_self, one_mul, hflip]; linarith)
    exact ⟨p, -1, hp, by norm_num, congrFun hd⟩
  · obtain ⟨p, hp, -, hd⟩ := exists_developedFrame_eq hP q p₁ hp₁ B
      (w := D.toLinearMap ∘ standardTuple (finrank ℝ V) 1)
      (by rw [← hLb, Basis.det_self, one_mul, ← hS]; exact hgt)
    exact ⟨p, 1, hp, by norm_num, congrFun hd⟩

/-- A frame with standard developed frame is orthonormal. -/
theorem isHyperbolicOrthonormal_standardTuple (hP : P.IsImmersion I) {q : E}
    {p : OrientedFrameBundle o} {s : ℝ} (hs : s ^ 2 = 1)
    (hd : ∀ k, P.developedFrame q p k =
      fderiv ℝ (coordinateMap (moebius (toPointMatrix (P.dev q)))) (coords basePoint)
        (standardTuple (finrank ℝ V) s k)) :
    IsHyperbolicOrthonormal (P.dev q) (P.developedFrame q p) := by
  intro i j
  have h := inner_fderiv_coordinateMap (moebius (toPointMatrix (P.dev q))) basePoint
    (standardTuple (finrank ℝ V) s i) (standardTuple (finrank ℝ V) s j)
  rw [moebius_toPointMatrix, basePoint_t, one_pow, mul_one, ← hd, ← hd] at h
  rw [h]
  have hi : i.1 < 3 := hP.finrank_eq q ▸ i.2
  have hj : j.1 < 3 := hP.finrank_eq q ▸ j.2
  have hone : ((standardTuple (finrank ℝ V) s i).1 *
      (starRingEnd ℂ) (standardTuple (finrank ℝ V) s j).1).re +
      (standardTuple (finrank ℝ V) s i).2 * (standardTuple (finrank ℝ V) s j).2 =
        if i = j then 1 else 0 := by
    unfold standardTuple
    rcases i with ⟨i, hi'⟩
    rcases j with ⟨j, hj'⟩
    interval_cases i <;> interval_cases j <;> simp [← sq, hs]
  rw [hone]
  split_ifs <;> simp

variable [ConnectedSpace X] {p₀ : OrientedFrameBundle o}

/-- The closed path of frames along which a path of transporters moves the frame `p`. -/
def movedLoop (hP : P.IsImmersion I) (p : OrientedFrameBundle o)
    (hp : p.1.1 = e.symm (Quotient.mk _ q₀)) {x : transporters P q₀}
    (c : Path (baseTransporter P q₀) x) (hx : transportFrame hP p hp x = p) : Path p p :=
  (c.map (Continuous.comp (continuous_transportFrame (o := o) hP)
    ((continuous_const (y := (⟨p, hp⟩ : {p : OrientedFrameBundle o //
      p.1.1 = e.symm (Quotient.mk _ q₀)}))).prodMk continuous_id))).cast
        (transportFrame_baseTransporter hP p hp).symm hx.symm

omit [ConnectedSpace X] in
/-- The frames of the moved loop. -/
theorem movedLoop_apply (hP : P.IsImmersion I) (p : OrientedFrameBundle o)
    (hp : p.1.1 = e.symm (Quotient.mk _ q₀)) {x : transporters P q₀}
    (c : Path (baseTransporter P q₀) x) (hx : transportFrame hP p hp x = p) (t : unitInterval) :
    movedLoop hP p hp c hx t = transportFrame hP p hp (c t) :=
  rfl

/-- Paths of transporters with the same end move a frame along loops of the same value. -/
theorem loopSign_movedLoop_eq (hP : P.IsImmersion I) (σ : SpinStructureB o p₀)
    (p : OrientedFrameBundle o) (hp : p.1.1 = e.symm (Quotient.mk _ q₀)) {x : transporters P q₀}
    (c c' : Path (baseTransporter P q₀) x) (hx : transportFrame hP p hp x = p) :
    SpinStructureB.loopSign σ (movedLoop hP p hp c hx) =
      SpinStructureB.loopSign σ (movedLoop hP p hp c' hx) := by
  have := simplyConnectedSpace_transporters P q₀
  refine SpinStructureB.loopSign_congr σ ?_
  obtain ⟨F⟩ := SimplyConnectedSpace.paths_homotopic c c'
  let g : C(transporters P q₀, OrientedFrameBundle o) :=
    ⟨_, Continuous.comp (continuous_transportFrame (o := o) hP)
      ((continuous_const (y := (⟨p, hp⟩ : {p : OrientedFrameBundle o //
        p.1.1 = e.symm (Quotient.mk _ q₀)}))).prodMk continuous_id)⟩
  have aux : ∀ {a b a' b' : OrientedFrameBundle o} (f f' : Path a b) (ha : a' = a) (hb : b' = b),
      f.Homotopic f' → (f.cast ha hb).Homotopic (f'.cast ha hb) := by
    rintro a b a' b' f f' rfl rfl h
    exact h
  exact aux _ _ _ _ ⟨F.map g⟩

/-- The value on a moved loop does not depend on the frame that is moved. -/
theorem loopSign_movedLoop_frame (hP : P.IsImmersion I) (σ : SpinStructureB o p₀)
    {p p' : OrientedFrameBundle o} (hp : p.1.1 = e.symm (Quotient.mk _ q₀))
    (hp' : p'.1.1 = e.symm (Quotient.mk _ q₀)) {x : transporters P q₀}
    (c : Path (baseTransporter P q₀) x)
    (hx : ∀ (p : OrientedFrameBundle o) (hp : p.1.1 = e.symm (Quotient.mk _ q₀)),
      transportFrame hP p hp x = p) :
    SpinStructureB.loopSign σ (movedLoop hP p hp c (hx p hp)) =
      SpinStructureB.loopSign σ (movedLoop hP p' hp' c (hx p' hp')) := by
  obtain ⟨r, hr⟩ := exists_path_forall_proj_eq p p' (hp.trans hp'.symm)
  have hrp : ∀ s, (r s).1.1 = e.symm (Quotient.mk _ q₀) := fun s => (hr s).trans hp
  have hcont : Continuous fun y : unitInterval × unitInterval =>
      transportFrame hP (r y.1) (hrp y.1) (c y.2) := by
    have h1 : Continuous fun y : unitInterval × unitInterval =>
        ((⟨r y.1, hrp y.1⟩ : {p : OrientedFrameBundle o //
          p.1.1 = e.symm (Quotient.mk _ q₀)}), c y.2) :=
      (Continuous.subtype_mk (r.continuous.comp continuous_fst) _).prodMk
        (c.continuous.comp continuous_snd)
    have h2 := Continuous.comp (continuous_transportFrame (o := o) hP) h1
    simpa only [Function.comp_def] using h2
  refine SpinStructureB.loopSign_eq_of_square σ _ _ r ⟨_, hcont⟩ (fun t => ?_) (fun t => ?_)
    (fun s => ?_) (fun s => ?_)
  · show transportFrame hP (r 0) (hrp 0) (c t) = _
    rw [movedLoop_apply]
    congr 1
    exact r.source
  · show transportFrame hP (r 1) (hrp 1) (c t) = _
    rw [movedLoop_apply]
    congr 1
    exact r.target
  · show transportFrame hP (r s) (hrp s) (c 0) = _
    rw [c.source]
    exact transportFrame_baseTransporter hP (r s) (hrp s)
  · show transportFrame hP (r s) (hrp s) (c 1) = _
    rw [c.target]
    exact hx _ _

/-- The transporter that turns around the developed point of `q₀` by twice the angle. -/
def turn (P : DevelopingPair e) (q₀ : E) (θ : ℝ) : transporters P q₀ :=
  ⟨(q₀, toPointMatrix (P.dev q₀) * circleMatrix θ * (toPointMatrix (P.dev q₀))⁻¹), by
    show moebius _ (P.dev q₀) = P.dev q₀
    rw [map_mul, map_mul, IsometryEquiv.mul_apply, IsometryEquiv.mul_apply,
      moebius_toPointMatrix_inv, moebius_circleMatrix_basePoint, moebius_toPointMatrix]⟩

/-- The transporter `(q₀, -1)`. -/
def oppositeTransporter (P : DevelopingPair e) (q₀ : E) : transporters P q₀ :=
  ⟨(q₀, -1), by show moebius (-1) _ = _; rw [moebius_neg, map_one]; rfl⟩

/-- The path of transporters that turns once around, from `(q₀, 1)` to `(q₀, -1)`. -/
def flipPath (P : DevelopingPair e) (q₀ : E) :
    Path (baseTransporter P q₀) (oppositeTransporter P q₀) where
  toFun t := turn P q₀ (Real.pi * t)
  continuous_toFun := Continuous.subtype_mk (continuous_const.prodMk ((continuous_const.mul
    (continuous_circleMatrix.comp (continuous_const.mul continuous_subtype_val))).mul
      continuous_const)) _
  source' := by
    refine Subtype.ext (Prod.ext rfl ?_)
    have h : circleMatrix (Real.pi * ((0 : unitInterval) : ℝ)) = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [circleMatrix]
    show toPointMatrix _ * circleMatrix _ * _ = (1 : SL(2, ℂ))
    rw [h, mul_one, mul_inv_cancel]
  target' := by
    refine Subtype.ext (Prod.ext rfl ?_)
    have h : circleMatrix (Real.pi * ((1 : unitInterval) : ℝ)) = -1 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [circleMatrix, Complex.exp_pi_mul_I, Complex.exp_neg]
    show toPointMatrix _ * circleMatrix _ * _ = (-1 : SL(2, ℂ))
    rw [h, mul_neg, mul_one, neg_mul, mul_inv_cancel]

omit [ConnectedSpace X] in
/-- The transporter `(q₀, -1)` fixes every frame. -/
theorem transportFrame_oppositeTransporter (hP : P.IsImmersion I) (p : OrientedFrameBundle o)
    (hp : p.1.1 = e.symm (Quotient.mk _ q₀)) :
    transportFrame hP p hp (oppositeTransporter P q₀) = p :=
  transportFrame_eq hP p hp _ hp fun i => by
    show fderiv ℝ (coordinateMap (moebius (-1))) (coords (P.dev q₀)) _ = _
    rw [moebius_neg, map_one, fderiv_coordinateMap_one]
    rfl

/-- Turning once around moves every frame along a loop of value `-1`. -/
theorem loopSign_flipLoop (hP : P.IsImmersion I) (σ : SpinStructureB o p₀)
    (p : OrientedFrameBundle o) (hp : p.1.1 = e.symm (Quotient.mk _ q₀)) :
    SpinStructureB.loopSign σ (movedLoop hP p hp (flipPath P q₀)
      (transportFrame_oppositeTransporter hP p hp)) = -1 := by
  obtain ⟨p', s, hp', -, hd⟩ := exists_standardFrame hP o q₀
  rw [loopSign_movedLoop_frame hP σ hp hp' (flipPath P q₀)
    (transportFrame_oppositeTransporter hP)]
  have h3 := hP.finrank_eq q₀
  let i₀ : Fin (finrank ℝ V) := ⟨0, by omega⟩
  let i₁ : Fin (finrank ℝ V) := ⟨1, by omega⟩
  have h01 : i₀ ≠ i₁ := fun h => by simpa [i₀, i₁] using congrArg Fin.val h
  set ℓ := OrientedFrameBundle.rotationLoop p' i₀ i₁ h01
  have hone : p' = ℓ 1 := (OrientedFrameBundle.rotationLoop_one p' i₀ i₁ h01).symm
  rw [← SpinStructureB.loopSign_circleLoop_rotationLoop σ p' i₀ i₁ h01,
    ← SpinStructureB.loopSign_cast σ (FundamentalGroup.circleLoop ℓ) hone]
  congr 1
  refine Path.ext (funext fun t => ?_)
  rw [movedLoop_apply, Path.cast_coe]
  show transportFrame hP p' hp' (turn P q₀ (Real.pi * t)) = ℓ (Circle.exp (2 * Real.pi * t))
  refine transportFrame_eq hP p' hp' _ hp' fun k => ?_
  set z := Circle.exp (2 * Real.pi * t)
  set T := toPointMatrix (P.dev q₀)
  have hz : (z : ℂ) = Complex.exp ((2 * (Real.pi * t) : ℝ) * Complex.I) := by
    rw [Circle.coe_exp, mul_assoc]
  have hturn : ∀ v, fderiv ℝ (coordinateMap (moebius (turn P q₀ (Real.pi * t)).1.2))
      (coords (P.dev q₀)) (fderiv ℝ (coordinateMap (moebius T)) (coords basePoint) v) =
      fderiv ℝ (coordinateMap (moebius T)) (coords basePoint) ((z : ℂ) * v.1, v.2) := by
    intro v
    show fderiv ℝ (coordinateMap (moebius (T * circleMatrix _ * T⁻¹))) (coords (P.dev q₀)) _ = _
    have hT : moebius T basePoint = P.dev q₀ := moebius_toPointMatrix _
    rw [← hT, ← ContinuousLinearMap.comp_apply, ← fderiv_coordinateMap_mul, ← map_mul,
      inv_mul_cancel_right, map_mul, fderiv_coordinateMap_mul, moebius_circleMatrix_basePoint,
      ContinuousLinearMap.comp_apply, fderiv_circleMatrix, hz]
  have hvec : ∀ l, mfderiv I 𝓘(ℝ, ℂ × ℝ) (P.developedMap q₀) p'.1.1 (vec p' l) =
      fderiv ℝ (coordinateMap (moebius T)) (coords basePoint)
        (standardTuple (finrank ℝ V) s l) :=
    fun l => (developedFrame_eq P q₀ p' l).symm.trans (hd l)
  rw [hd, hturn, developedFrame_eq]
  show _ = mfderiv I 𝓘(ℝ, ℂ × ℝ) (P.developedMap q₀) p'.1.1 (rotatedVec p' i₀ i₁ z k)
  have hk : k.1 < 3 := h3 ▸ k.2
  rcases k with ⟨k, hk'⟩
  interval_cases k <;>
    simp only [rotatedVec, i₀, i₁, standardTuple, Fin.mk.injEq, zero_ne_one, one_ne_zero,
      OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, if_true, if_false, map_add, map_smul, hvec]
  · exact (apply_turned _ _).1
  · exact (apply_turned _ _).2
  · congr 1
    simp

/-- The product of the value of a spin structure on a moved loop with the last matrix. -/
def signedEnd (hP : P.IsImmersion I) (σ : SpinStructureB o p₀) (p : OrientedFrameBundle o)
    (hp : p.1.1 = e.symm (Quotient.mk _ q₀)) {x : transporters P q₀}
    (c : Path (baseTransporter P q₀) x) (hx : transportFrame hP p hp x = p) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  (SpinStructureB.loopSign σ (movedLoop hP p hp c hx) : ℤ) •
    (x.1.2 : Matrix (Fin 2) (Fin 2) ℂ)

/-- The signed end depends only on the covering transformation. -/
theorem signedEnd_eq (hP : P.IsImmersion I) (σ : SpinStructureB o p₀) {γ : Γ}
    {p p' : OrientedFrameBundle o} (hp : p.1.1 = e.symm (Quotient.mk _ q₀))
    (hp' : p'.1.1 = e.symm (Quotient.mk _ q₀)) {x x' : transporters P q₀}
    (c : Path (baseTransporter P q₀) x) (c' : Path (baseTransporter P q₀) x')
    (hq : x.1.1 = γ • q₀) (hq' : x'.1.1 = γ • q₀) (hM : moebius x.1.2 = P.hol γ)
    (hM' : moebius x'.1.2 = P.hol γ) :
    signedEnd hP σ p hp c (transportFrame_eq_self hP p hp x hq hM) =
      signedEnd hP σ p' hp' c' (transportFrame_eq_self hP p' hp' x' hq' hM') := by
  have hfix : ∀ (p : OrientedFrameBundle o) (hp : p.1.1 = e.symm (Quotient.mk _ q₀)),
      transportFrame hP p hp x' = p := fun p hp => transportFrame_eq_self hP p hp x' hq' hM'
  unfold signedEnd
  rw [← loopSign_movedLoop_frame hP σ hp hp' c' hfix]
  rcases eq_or_eq_neg_of_moebius_eq (hM'.trans hM.symm) with h | h
  · have hxx : x' = x := Subtype.ext (Prod.ext (hq'.trans hq.symm) h)
    subst hxx
    rw [loopSign_movedLoop_eq hP σ p hp c c']
  · let neg : transporters P q₀ → transporters P q₀ := fun y =>
      ⟨(y.1.1, -y.1.2), by show moebius (-y.1.2) _ = _; rw [moebius_neg]; exact y.2⟩
    have hneg : Continuous neg := Continuous.subtype_mk
      ((continuous_fst.comp continuous_subtype_val).prodMk (continuous_specialLinearGroup_neg.comp
        (continuous_snd.comp continuous_subtype_val))) _
    have e0 : neg (baseTransporter P q₀) = oppositeTransporter P q₀ := rfl
    have e1 : neg x = x' := Subtype.ext (Prod.ext (hq.trans hq'.symm) h.symm)
    have hframe : ∀ y, transportFrame hP p hp (neg y) = transportFrame hP p hp y := fun y =>
      transportFrame_eq hP p hp _ (proj_transportFrame hP p hp y) fun i => by
        show fderiv ℝ (coordinateMap (moebius (-y.1.2))) _ _ = P.developedFrame y.1.1 _ i
        rw [moebius_neg, developedFrame_transportFrame]
        rfl
    rw [loopSign_movedLoop_eq hP σ p hp c'
      ((flipPath P q₀).trans ((c.map hneg).cast e0.symm e1.symm)) (hfix p hp)]
    have hsplit : movedLoop hP p hp ((flipPath P q₀).trans ((c.map hneg).cast e0.symm e1.symm))
        (hfix p hp) = (movedLoop hP p hp (flipPath P q₀)
          (transportFrame_oppositeTransporter hP p hp)).trans
            (movedLoop hP p hp c (transportFrame_eq_self hP p hp x hq hM)) := by
      refine Path.ext (funext fun t => ?_)
      rw [movedLoop_apply, Path.trans_apply, Path.trans_apply]
      split_ifs with ht
      · rfl
      · exact hframe _
    rw [hsplit, SpinStructureB.loopSign_trans, loopSign_flipLoop, h, SpecialLinearGroup.coe_neg]
    simp

omit [ConnectedSpace X] in
/-- For every covering transformation there is a path of transporters to a matrix over its
holonomy. -/
theorem exists_holPath (hP : P.IsImmersion I) (o : Manifold.Orientation I X) (q₀ : E) (γ : Γ) :
    ∃ x : transporters P q₀, x.1.1 = γ • q₀ ∧ moebius x.1.2 = P.hol γ ∧
      Nonempty (Path (baseTransporter P q₀) x) := by
  obtain ⟨M, hM⟩ := exists_moebius_eq_hol hP o q₀ γ
  have := simplyConnectedSpace_transporters P q₀
  exact ⟨⟨(γ • q₀, M), by show moebius M _ = _; rw [hM]; exact (P.dev_apply γ q₀).symm⟩,
    rfl, hM, PathConnectedSpace.joined _ _⟩

omit [ConnectedSpace X] in
/-- A closed path of frames over a lifted loop, moved by a path of matrices, is the loop along
which the transporters of these matrices move its first frame. -/
theorem eq_movedLoop (hP : P.IsImmersion I) {γ : Γ} (q : Path q₀ (γ • q₀))
    {p : OrientedFrameBundle o} (F : Path p p) {M : SL(2, ℂ)} (A : Path 1 M)
    (hproj : ∀ t, OrientedFrameBundle.proj (F t) = e.symm (Quotient.mk _ (q t)))
    (hA : ∀ t, MapsFrame (A t) (P.dev q₀) (P.developedFrame q₀ p) (P.dev (q t))
      (P.developedFrame (q t) (F t))) :
    ∃ (hp : p.1.1 = e.symm (Quotient.mk _ q₀)) (x : transporters P q₀)
      (c : Path (baseTransporter P q₀) x) (hx : transportFrame hP p hp x = p),
      x.1.1 = γ • q₀ ∧ moebius x.1.2 = P.hol γ ∧ x.1.2 = M ∧ F = movedLoop hP p hp c hx := by
  have hp : p.1.1 = e.symm (Quotient.mk _ q₀) := by
    have h := hproj 0
    rwa [F.source, q.source] at h
  obtain ⟨hM1, hM2⟩ := hA 1
  rw [A.target, q.target] at hM1
  rw [A.target, q.target, F.target] at hM2
  obtain ⟨M₀, hM₀⟩ := exists_moebius_eq_hol hP o q₀ γ
  obtain ⟨b, L, -, -, -, hLb⟩ := exists_equiv_developedFrame hP q₀ p hp
  have hD : fderiv ℝ (coordinateMap (moebius M)) (coords (P.dev q₀)) =
      fderiv ℝ (coordinateMap (moebius M₀)) (coords (P.dev q₀)) := by
    refine ContinuousLinearMap.coe_injective ((b.map L).ext fun i => ?_)
    show fderiv ℝ _ _ ((b.map L) i) = fderiv ℝ _ _ ((b.map L) i)
    rw [hLb, hM2 i, hM₀, developedFrame_smul hP γ q₀ p hp]
  have hMhol : moebius M = P.hol γ := by
    rcases eq_or_eq_neg_of_fderiv_moebius_eq (by rw [hM1, hM₀, P.dev_apply]) hD with h | h
    · rw [h, hM₀]
    · rw [h, moebius_neg, hM₀]
  let x : transporters P q₀ := ⟨(γ • q₀, M), hM1⟩
  let c : Path (baseTransporter P q₀) x :=
    ⟨⟨fun t => ⟨(q t, A t), (hA t).1⟩,
      Continuous.subtype_mk (q.continuous.prodMk A.continuous) _⟩,
      Subtype.ext (Prod.ext q.source A.source), Subtype.ext (Prod.ext q.target A.target)⟩
  refine ⟨hp, x, c, transportFrame_eq_self hP p hp x rfl hMhol, rfl, hMhol, rfl,
    Path.ext (funext fun t => ?_)⟩
  rw [movedLoop_apply]
  exact (transportFrame_eq hP p hp (c t) (hproj t) (hA t).2).symm

omit [ConnectedSpace X] in
/-- The translate of a transporter by a covering transformation with a matrix over its holonomy
moves frames in the same way. -/
theorem transportFrame_translate (hP : P.IsImmersion I) (p : OrientedFrameBundle o)
    (hp : p.1.1 = e.symm (Quotient.mk _ q₀)) {γ : Γ} {M : SL(2, ℂ)} (hM : moebius M = P.hol γ)
    (y y' : transporters P q₀) (hy : y'.1 = (γ • y.1.1, M * y.1.2)) :
    transportFrame hP p hp y' = transportFrame hP p hp y := by
  have h1 : y'.1.1 = γ • y.1.1 := congrArg Prod.fst hy
  have h2 : y'.1.2 = M * y.1.2 := congrArg Prod.snd hy
  refine transportFrame_eq hP p hp y' ?_ fun i => ?_
  · rw [h1, P.proj_smul_eq]
    exact proj_transportFrame hP p hp y
  · rw [h1, developedFrame_smul hP γ y.1.1 _ (proj_transportFrame hP p hp y),
      developedFrame_transportFrame, h2, map_mul, fderiv_coordinateMap_mul,
      show moebius y.1.2 (P.dev q₀) = P.dev y.1.1 from y.2, hM]
    rfl

/-- The signed end of a product of covering transformations is the product of the signed
ends. -/
theorem signedEnd_mul (hP : P.IsImmersion I) (σ : SpinStructureB o p₀)
    (p : OrientedFrameBundle o) (hp : p.1.1 = e.symm (Quotient.mk _ q₀)) {γ δ : Γ}
    {x y : transporters P q₀} (c : Path (baseTransporter P q₀) x)
    (d : Path (baseTransporter P q₀) y) (hx : x.1.1 = γ • q₀) (hy : y.1.1 = δ • q₀)
    (hMx : moebius x.1.2 = P.hol γ) (hMy : moebius y.1.2 = P.hol δ) :
    ∃ (z : transporters P q₀) (f : Path (baseTransporter P q₀) z) (hz : z.1.1 = (γ * δ) • q₀)
      (hMz : moebius z.1.2 = P.hol (γ * δ)),
      signedEnd hP σ p hp f (transportFrame_eq_self hP p hp z hz hMz) =
        signedEnd hP σ p hp c (transportFrame_eq_self hP p hp x hx hMx) *
          signedEnd hP σ p hp d (transportFrame_eq_self hP p hp y hy hMy) := by
  let tr : transporters P q₀ → transporters P q₀ := fun w =>
    ⟨(γ • w.1.1, x.1.2 * w.1.2), by
      show moebius (x.1.2 * w.1.2) _ = _
      rw [map_mul, IsometryEquiv.mul_apply, show moebius w.1.2 (P.dev q₀) = P.dev w.1.1 from w.2,
        hMx, P.dev_apply]⟩
  have htr : Continuous tr := Continuous.subtype_mk
    (((P.isQuotientCoveringMap.toContinuousConstSMul.continuous_const_smul γ).comp
      (continuous_fst.comp continuous_subtype_val)).prodMk (continuous_const.mul
        (continuous_snd.comp continuous_subtype_val))) _
  have e0 : tr (baseTransporter P q₀) = x :=
    Subtype.ext (Prod.ext hx.symm (mul_one x.1.2))
  have hz : (tr y).1.1 = (γ * δ) • q₀ := by
    show γ • y.1.1 = (γ * δ) • q₀
    rw [hy, mul_smul]
  have hMz : moebius (tr y).1.2 = P.hol (γ * δ) := by
    show moebius (x.1.2 * y.1.2) = _
    rw [map_mul, hMx, hMy, map_mul]
  refine ⟨tr y, c.trans ((d.map htr).cast e0.symm rfl), hz, hMz, ?_⟩
  have hsplit : movedLoop hP p hp (c.trans ((d.map htr).cast e0.symm rfl))
      (transportFrame_eq_self hP p hp (tr y) hz hMz) =
        (movedLoop hP p hp c (transportFrame_eq_self hP p hp x hx hMx)).trans
          (movedLoop hP p hp d (transportFrame_eq_self hP p hp y hy hMy)) := by
    refine Path.ext (funext fun t => ?_)
    rw [movedLoop_apply, Path.trans_apply, Path.trans_apply]
    split_ifs with ht
    · rfl
    · exact transportFrame_translate hP p hp hMx _ _ rfl
  unfold signedEnd
  rw [hsplit, SpinStructureB.loopSign_trans, Units.val_mul, smul_mul_smul_comm]
  rfl

/-- Turning a frame once around at `q₀` is a closed path of orthonormal frames with sign `-1`
whose lift ends at `-1`. -/
theorem exists_turnLoop (hP : P.IsImmersion I) (σ : SpinStructureB o p₀) (q₀ : E) :
    ∃ (p : OrientedFrameBundle o) (F : Path p p)
      (A : Path (1 : SL(2, ℂ)) (-1)),
      (∀ t, OrientedFrameBundle.proj (F t) = e.symm (Quotient.mk _ q₀)) ∧
      (∀ t, IsHyperbolicOrthonormal (P.dev q₀) (P.developedFrame q₀ (F t))) ∧
      (∀ t, MapsFrame (A t) (P.dev q₀) (P.developedFrame q₀ p) (P.dev q₀)
        (P.developedFrame q₀ (F t))) ∧
      SpinStructureB.loopSign σ F = -1 := by
  obtain ⟨p, s, hp, hs, hd⟩ := exists_standardFrame hP o q₀
  have hc : Continuous fun t => (flipPath P q₀ t).1.2 :=
    continuous_snd.comp (continuous_subtype_val.comp (flipPath P q₀).continuous)
  refine ⟨p, movedLoop hP p hp (flipPath P q₀) (transportFrame_oppositeTransporter hP p hp),
    ⟨⟨_, hc⟩, by show (flipPath P q₀ 0).1.2 = 1; rw [(flipPath P q₀).source]; rfl,
      by show (flipPath P q₀ 1).1.2 = -1; rw [(flipPath P q₀).target]; rfl⟩,
    fun t => rfl, fun t => ?_, fun t => ⟨(flipPath P q₀ t).2, fun i => ?_⟩,
    loopSign_flipLoop hP σ p hp⟩
  · have h := isHyperbolicOrthonormal_fderiv_iso (moebius (flipPath P q₀ t).1.2)
      (isHyperbolicOrthonormal_standardTuple hP hs hd)
    rw [show moebius (flipPath P q₀ t).1.2 (P.dev q₀) = P.dev q₀ from (flipPath P q₀ t).2] at h
    show IsHyperbolicOrthonormal _ (P.developedFrame q₀
      (transportFrame hP p hp (flipPath P q₀ t)))
    rw [show P.developedFrame q₀ (transportFrame hP p hp (flipPath P q₀ t)) = _ from
      developedFrame_transportFrame hP p hp (flipPath P q₀ t)]
    exact h
  · exact (congrFun (developedFrame_transportFrame hP p hp (flipPath P q₀ t)) i).symm

end DevelopingPair

end Hyperbolic
