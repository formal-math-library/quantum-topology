/-
A decorated complex drawn in the coordinates of its vertices.
-/
import Canon.Lemmas.DefectTQFT.Gray.Engine.Drawn
import Canon.Lemmas.DefectTQFT.Gray.Engine.Glue

/-!
# A complex drawn in its own coordinates

Every decorated complex has a chart in a drawing: its realisation in the coordinates of its
vertices, with the signs of its simplices as orientation tests.  With a height as further
coordinate the cylinder on an object is drawn, so isomorphic objects have isomorphic cylinders.

## Main results

* `FurtherTheory.RTDefect.exists_selfDrawing`: the drawing of a complex.
* `FurtherTheory.RTDefect.exists_iso_prism`: isomorphisms of cylinders.
-/

open Set DefectTQFT DefectTQFT.StratifiedComplex

noncomputable section

universe u

namespace FurtherTheory.RTDefect

variable {n c : ℕ} {L : Fin (n + 1) → Type u} (P : StratifiedComplex L c)

/-- The point with given coordinates at the vertices and none elsewhere. -/
def extendCoords : (P.vertexFinset → ℝ) →ₗ[ℝ] ℕ → ℝ :=
  LinearMap.pi fun v => if h : v ∈ P.vertexFinset then LinearMap.proj ⟨v, h⟩ else 0

/-- The vertices at which one of the points has a coordinate. -/
def jointSupport {k : ℕ} (q : Fin k → P.vertexFinset → ℝ) : Finset ℕ :=
  open Classical in P.vertexFinset.filter fun v => ∃ a, extendCoords P (q a) v ≠ 0

/-- The determinant of as many points as they have common vertices, with the sign of the simplex of
these. -/
def selfVol (k : ℕ) (q : Fin k → P.vertexFinset → ℝ) : ℝ :=
  if h : (jointSupport P q).card = k then
    ((P.orient (jointSupport P q) : ℤ) : ℝ) *
      frameDet (jointSupport P q) h fun a => extendCoords P (q a) else 0

/-- The points of the realisation of a complex in the coordinates of the vertices. -/
def selfSet : Set (P.vertexFinset → ℝ) := range fun (x : P.Space) (v : P.vertexFinset) => x.1 v

/-- The label of the stratum of a point given by its coordinates. -/
def selfLabel (y : P.vertexFinset → ℝ) : Option (Σ i, L i) :=
  P.label (P.support (extendCoords P y))

variable {P}

theorem extendCoords_apply (y : P.vertexFinset → ℝ) (v : P.vertexFinset) :
    extendCoords P y v = y v := by
  simp [extendCoords]

theorem extendCoords_of_notMem (y : P.vertexFinset → ℝ) {v : ℕ} (hv : v ∉ P.vertexFinset) :
    extendCoords P y v = 0 := by
  simp [extendCoords, hv]

/-- A point of the realisation is recovered from its coordinates at the vertices. -/
theorem extendCoords_point (x : P.Space) : extendCoords P (fun v => x.1 v) = x.1 := by
  funext v
  by_cases hv : v ∈ P.vertexFinset
  · exact extendCoords_apply (fun v => x.1 v) ⟨v, hv⟩
  · rw [extendCoords_of_notMem _ hv, x.2.2.1 v hv]

/-- Means with an invertible matrix of weights have the same common vertices. -/
theorem jointSupport_sum_smul {k : ℕ} (q : Fin k → P.vertexFinset → ℝ)
    {W : Matrix (Fin k) (Fin k) ℝ} (hW : W.det ≠ 0) :
    jointSupport P (fun i => ∑ j, W i j • q j) = jointSupport P q := by
  refine Finset.filter_congr fun v _ => ?_
  simp only [map_sum, map_smul]
  constructor
  · rintro ⟨i, hi⟩
    by_contra! h
    exact hi (by simp [Finset.sum_apply, h])
  · rintro ⟨a, ha⟩
    by_contra! h
    have h' : W.mulVec (fun j => extendCoords P (q j) v) = 0 := funext fun i => by
      simpa [Finset.sum_apply, Matrix.mulVec, dotProduct] using h i
    exact ha (congrFun (Matrix.eq_zero_of_mulVec_eq_zero hW h') a)

/-- The orientation test of a complex is multiplied by the determinant of the weights. -/
theorem selfVol_sum_smul {k : ℕ} (q : Fin k → P.vertexFinset → ℝ)
    (W : Matrix (Fin k) (Fin k) ℝ) :
    selfVol P k (fun i => ∑ j, W i j • q j) = W.det * selfVol P k q := by
  have hq : ∀ (s : Finset ℕ) (hs : s.card = k),
      frameDet s hs (fun i => extendCoords P (∑ j, W i j • q j)) =
        W.det * frameDet s hs fun i => extendCoords P (q i) := fun s hs => by
    simp only [map_sum, map_smul]
    exact frameDet_sum_smul s hs (fun j => extendCoords P (q j)) fun i j => W i j
  by_cases hW : W.det = 0
  · rw [hW, zero_mul, selfVol]
    split_ifs with h
    · rw [hq, hW, zero_mul, mul_zero]
    · rfl
  · simp only [selfVol, jointSupport_sum_smul q hW]
    split_ifs with h
    · rw [hq]
      ring
    · rw [mul_zero]

variable (P)

/-- **Every complex is drawn in the coordinates of its vertices.** -/
theorem exists_selfDrawing : ∃ C : SpaceChart P (selfSet P) (selfLabel P) (selfVol P),
    ∀ x v, (C.toHomeomorph x).1 v = x.1 v := by
  classical
  let read : P.Space → P.vertexFinset → ℝ := fun x v => x.1 v
  have hread : Continuous read :=
    continuous_pi fun v => (continuous_apply v.1).comp continuous_subtype_val
  have hinj : Function.Injective read := fun x y h => Subtype.ext <| by
    rw [← extendCoords_point x, ← extendCoords_point y]
    exact congrArg _ h
  let f : P.Space ≃ₜ selfSet P :=
    (hread.subtype_mk mem_range_self).homeoOfEquivCompactToT2 (f := Equiv.ofInjective read hinj)
  have hf : ∀ x, (f x).1 = read x := fun x => rfl
  have hsymm : ∀ y : selfSet P, (f.symm y).1 = extendCoords P y.1 := fun y => by
    rw [← extendCoords_point (f.symm y)]
    exact congrArg (fun z : selfSet P => extendCoords P z.1) (f.apply_symm_apply y)
  refine ⟨{
    toHomeomorph := f
    isPL := fun x => PL.isAffineSelectionAt_of_eventually_eq_affine
      (LinearMap.pi fun v : P.vertexFinset => LinearMap.proj v.1).toAffineMap
      (Filter.Eventually.of_forall fun _ => rfl)
    isPL_symm := fun y => PL.isAffineSelectionAt_of_eventually_eq_affine
      (extendCoords P).toAffineMap (Filter.Eventually.of_forall hsymm)
    labelAt_eq := fun x => by rw [hf, selfLabel, extendCoords_point]; rfl
    pos := ?_ }, fun _ _ => rfl⟩
  intro s σ k hs p hsT _ hps _ h0
  have hk : 0 < k := hs ▸ Finset.card_pos.2 (nonempty_of_mem_faces hsT.mem_faces)
  have hsupp : jointSupport P (fun a => (f (p a)).1) = s := by
    rw [← hps ⟨0, hk⟩]
    refine Finset.filter_congr fun v hv => ?_
    simp only [hf, read, extendCoords_point]
    refine ⟨fun ⟨a, ha⟩ => ?_, fun h => ⟨_, h⟩⟩
    rw [ne_zero_iff_mem_support, hps a, ← hps ⟨0, hk⟩, ← ne_zero_iff_mem_support] at ha
    exact ha
  have hvol : selfVol P k (fun a => (f (p a)).1) =
      ((P.orient s : ℤ) : ℝ) * frameDet s hs fun a => (p a).1 := by
    simp only [selfVol, hsupp, hs, dif_pos]
    simp only [hf, read, extendCoords_point]
  rw [hvol]
  exact mul_self_pos.2 (mul_ne_zero (Int.cast_ne_zero.2 (Units.ne_zero _)) h0)

/-- The coordinates and the height of points over as many common vertices as all but one of them,
listed in this order. -/
def slabVol : ∀ k, (Fin k → P.vertexFinset ⊕ Unit → ℝ) → ℝ
  | 0, _ => 0
  | m + 1, q =>
    if h : (jointSupport P fun a v => q a (.inl v)).card = m then
      ((P.orient (jointSupport P fun a v => q a (.inl v)) : ℤ) : ℝ) *
        (Matrix.of fun a : Fin (m + 1) => (Fin.snoc (fun l : Fin m =>
          extendCoords P (fun v => q a (.inl v))
            ((jointSupport P fun a v => q a (.inl v)).orderEmbOfFin h l))
          (q a (.inr ())) : Fin (m + 1) → ℝ)).det else 0

variable {P}

/-- The orientation test of the product is multiplied by the determinant of the weights. -/
theorem slabVol_sum_smul {k : ℕ} (q : Fin k → P.vertexFinset ⊕ Unit → ℝ)
    (W : Matrix (Fin k) (Fin k) ℝ) :
    slabVol P k (fun i => ∑ j, W i j • q j) = W.det * slabVol P k q := by
  rcases k with _ | m
  · simp [slabVol]
  have hleft : (fun (i : Fin (m + 1)) (v : P.vertexFinset) => (∑ j, W i j • q j) (.inl v)) =
      fun i => ∑ j, W i j • fun v : P.vertexFinset => q j (.inl v) := by
    funext i v
    simp [Finset.sum_apply]
  have hmat : ∀ (s : Finset ℕ) (hs : s.card = m),
      (Matrix.of fun a : Fin (m + 1) => (Fin.snoc (fun l : Fin m =>
          extendCoords P (fun v => (∑ j, W a j • q j) (.inl v)) (s.orderEmbOfFin hs l))
          ((∑ j, W a j • q j) (.inr ())) : Fin (m + 1) → ℝ)) =
        W * Matrix.of fun a : Fin (m + 1) => (Fin.snoc (fun l : Fin m =>
          extendCoords P (fun v => q a (.inl v)) (s.orderEmbOfFin hs l))
          (q a (.inr ())) : Fin (m + 1) → ℝ) := fun s hs => by
    ext a j
    rw [Matrix.mul_apply]
    refine Fin.lastCases ?_ (fun l => ?_) j
    · simp [Finset.sum_apply]
    · have h := congrFun (congrArg (extendCoords P) (congrFun hleft a)) (s.orderEmbOfFin hs l)
      simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h
      simpa [Finset.sum_apply] using h
  by_cases hW : W.det = 0
  · rw [hW, zero_mul, slabVol]
    split_ifs with h
    · rw [hmat, Matrix.det_mul, hW, zero_mul, mul_zero]
    · rfl
  · have hs : jointSupport P (fun i v => (∑ j, W i j • q j) (.inl v)) =
        jointSupport P fun i v => q i (.inl v) := by
      rw [hleft, jointSupport_sum_smul _ hW]
    simp only [slabVol, hs]
    split_ifs with h
    · rw [hmat, Matrix.det_mul]
      ring
    · rw [mul_zero]

/-- A point of the plane of the complex at a height. -/
def slabPoint (P : StratifiedComplex L c) (z : (P.vertexFinset → ℝ) × ℝ) :
    P.vertexFinset ⊕ Unit → ℝ :=
  Sum.elim z.1 fun _ => z.2

/-- The orientation test in the product of points at one height and of the first of them
raised. -/
theorem slabVol_snoc {k : ℕ} (y : Fin (k + 1) → P.vertexFinset → ℝ) (t t' : ℝ) :
    slabVol P (k + 2) (fun l => slabPoint P
      ((Fin.snoc (fun l => (y l, t)) (y 0, t') : Fin (k + 2) → (P.vertexFinset → ℝ) × ℝ) l)) =
      (t' - t) * selfVol P (k + 1) y := by
  set q : Fin (k + 2) → P.vertexFinset ⊕ Unit → ℝ := fun l => slabPoint P
    ((Fin.snoc (fun l => (y l, t)) (y 0, t') : Fin (k + 2) → (P.vertexFinset → ℝ) × ℝ) l)
  have hq : ∀ l : Fin (k + 1), (fun v => q l.castSucc (.inl v)) = y l ∧
      q l.castSucc (.inr ()) = t := fun l => by
    simp [q, slabPoint]
  have hlast : (fun v => q (Fin.last (k + 1)) (.inl v)) = y 0 ∧
      q (Fin.last (k + 1)) (.inr ()) = t' := by
    simp [q, slabPoint]
  have hs : jointSupport P (fun a v => q a (.inl v)) = jointSupport P y := by
    refine Finset.filter_congr fun v _ => ?_
    rw [Fin.exists_fin_succ']
    simp only [hq, hlast]
    exact ⟨fun h => h.elim id fun h => ⟨0, h⟩, Or.inl⟩
  simp only [slabVol, selfVol, hs]
  split_ifs with h
  · set e := (jointSupport P y).orderEmbOfFin h
    set A : Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ := Matrix.of fun a => (Fin.snoc (fun l =>
      extendCoords P (fun v => q a (.inl v)) (e l)) (q a (.inr ())) : Fin (k + 2) → ℝ)
    have hrow : ∀ (l : Fin (k + 1)) (j : Fin (k + 1)),
        A l.castSucc j.castSucc = extendCoords P (y l) (e j) := fun l j => by
      simp [A, hq]
    -- the last row less the first is a height
    have hA : A.det =
        (A.updateRow (Fin.last (k + 1)) (Pi.single (Fin.last (k + 1)) (t' - t))).det := by
      refine Matrix.det_eq_of_forall_row_eq_smul_add_const
        (fun i => if i = Fin.last (k + 1) then 1 else 0) 0 (if_neg Fin.last_pos.ne) fun i j => ?_
      by_cases hi : i = Fin.last (k + 1)
      · subst hi
        rw [if_pos rfl, one_mul, Matrix.updateRow_self, Matrix.updateRow_ne Fin.last_pos.ne]
        rw [show (0 : Fin (k + 2)) = Fin.castSucc 0 from rfl]
        refine Fin.lastCases ?_ (fun l => ?_) j
        · simp [A, hlast, show q 0 (.inr ()) = t from (hq 0).2]
        · rw [hrow, Pi.single_eq_of_ne (Fin.castSucc_lt_last l).ne, zero_add]
          simp [A, hlast]
      · rw [if_neg hi, zero_mul, add_zero, Matrix.updateRow_ne hi]
    rw [hA, Matrix.det_succ_row _ (Fin.last (k + 1)), Finset.sum_eq_single (Fin.last (k + 1))]
    · rw [Matrix.updateRow_self, Pi.single_eq_same, Even.neg_one_pow ⟨_, rfl⟩, one_mul,
        show ((A.updateRow (Fin.last (k + 1)) (Pi.single (Fin.last (k + 1)) (t' - t))).submatrix
          (Fin.last (k + 1)).succAbove (Fin.last (k + 1)).succAbove) =
            Matrix.of fun a b => extendCoords P (y a) (e b) from ?_]
      · rw [frameDet]
        ring
      · ext a b
        rw [Matrix.submatrix_apply, Fin.succAbove_last, Matrix.updateRow_ne
          (Fin.castSucc_lt_last a).ne]
        exact hrow a b
    · intro j _ hj
      rw [Matrix.updateRow_self, Pi.single_eq_of_ne hj, mul_zero, zero_mul]
    · exact fun h => absurd (Finset.mem_univ _) h
  · rw [mul_zero]

variable {D : DefectData.{u} n} {M N : DefectObj D}

open Prebordism in
/-- **Isomorphic objects have isomorphic cylinders**, the ends going to the ends by the given
isomorphism. -/
theorem exists_iso_prism (e : Iso N.complex M.complex) :
    ∃ Φ : Iso (prism N.complex) (prism M.complex), ∀ j ≤ 2, ∀ (x : N.complex.Space)
      (y : (prism N.complex).Space) (z : (prism M.complex).Space),
      y.1 = markPoint (3 * · + j) N.complex.vertexFinset x.1 →
      z.1 = markPoint (3 * · + j) M.complex.vertexFinset (e.toHomeomorph x).1 →
        Φ.toHomeomorph y = z := by
  obtain ⟨C, -⟩ := exists_selfDrawing M.complex
  have hvolY : IsVolume (selfSet M.complex) (selfLabel M.complex) (selfVol M.complex) :=
    fun _ _ q W _ _ _ => selfVol_sum_smul q W
  obtain ⟨C', hC'⟩ := C.exists_comp_iso e hvolY
  let lab : (M.complex.vertexFinset ⊕ Unit → ℝ) → Option (Σ i, D.Label i) :=
    fun y => selfLabel M.complex fun v => y (.inl v)
  let back : (M.complex.vertexFinset ⊕ Unit → ℝ) → (M.complex.vertexFinset → ℝ) × ℝ :=
    fun y => (fun v => y (.inl v), y (.inr ()))
  have hG : IsPiecewiseAffine (slabPoint M.complex) := .pi fun i => by
    rcases i with v | -
    exacts [IsPiecewiseAffine.fst.apply v, .snd]
  have hG' : IsPiecewiseAffine back :=
    .prodMk (.pi fun v => .apply .id (Sum.inl v)) (.apply .id (Sum.inr ()))
  have key : ∀ {K : DefectObj D} (C : SpaceChart K.complex (selfSet M.complex)
      (selfLabel M.complex) (selfVol M.complex)), _ := fun {K} C =>
    exists_cylinder_chart C (zero_lt_one (α := ℝ)) (slabPoint M.complex) back hG hG'
      (lab := lab) (vol := slabVol M.complex) (fun _ _ => rfl) (fun _ _ => rfl)
      (fun _ _ q W _ _ _ => slabVol_sum_smul q W)
      fun σ k y t t' _ ht _ _ _ h0 => by
        rw [slabVol_snoc]
        have := mul_self_pos.2 h0
        nlinarith [mul_pos (sub_pos.2 ht) this]
  obtain ⟨A, hA⟩ := key C
  obtain ⟨B, hB⟩ := key C'
  obtain ⟨Φ, hΦ⟩ := B.exists_iso A
  refine ⟨Φ, fun j hj x y z hy hz => A.toHomeomorph.injective (Subtype.ext ?_)⟩
  rw [hΦ, hB j hj x y hy, hA j hj _ z hz, hC']

end FurtherTheory.RTDefect

end
