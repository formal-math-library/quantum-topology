/-
The framed local systems of the chart depend rationally on the coordinates.
-/
import Canon.Lemmas.FockGoncharov.Atlas.Reconstruction
import Canon.Lemmas.FockGoncharov.Atlas.RegularFunction

/-!
# The inverse of the chart is regular on the torus

The normal forms of the triples and the gluing elements of a point of the torus are given by
matrices whose entries are quotients of integer polynomials in the coordinates with denominators
that vanish nowhere on the tori, one expression for all fields.  So is the transport of the framed
local system along every class of paths.

## Main definitions and statements

* `FockGoncharov.IsRegularClass`: classes in `PGL_m` given by a regular matrix.
* `FockGoncharov.exists_regular_system`: the transports and flags of the systems of the chart.
-/

open Surface Matrix Topology
open scoped MatrixGroups

noncomputable section

namespace FockGoncharov

universe u v

variable {m : ℕ} {M : Type u} [TopologicalSpace M] {P : Finset M}
  {F E : Type*} {T : Surface.IdealTriangulation ↥((P : Set M)ᶜ) F E} {σ : E → F × Fin 3}

/-- Classes in `PGL_m` given on the tori over all fields by one regular matrix. -/
def IsRegularClass {I : Type*}
    (A : ∀ (K : Type v) [Field K] (x : I → K), (∀ i, x i ≠ 0) → PGL(m, K)) : Prop :=
  ∃ B : ∀ (K : Type v) [Field K], (I → K) → Matrix (Fin m) (Fin m) K, IsRegularMatrix B ∧
    ∀ (K : Type v) [Field K] (x : I → K) (hx : ∀ i, x i ≠ 0),
      ∃ h : (B K x).det ≠ 0, A K x hx = matrixClass (B K x) h

section Closure

variable {I : Type*} {A A' : ∀ (K : Type v) [Field K] (x : I → K), (∀ i, x i ≠ 0) → PGL(m, K)}

theorem isRegularClass_one :
    IsRegularClass.{v} fun K _ (_ : I → K) _ => (1 : PGL(m, K)) :=
  ⟨_, isRegularMatrix_one, fun K _ x _ => ⟨by simp, by
    show (1 : PGL(m, K)) = _
    rw [matrixClass, ← map_one ProjGenLinGroup.mk]
    congr 1
    ext i j
    simp⟩⟩

theorem IsRegularClass.mul (h : IsRegularClass A) (h' : IsRegularClass A') :
    IsRegularClass fun K _ x hx => A K x hx * A' K x hx := by
  obtain ⟨B, hB, h⟩ := h
  obtain ⟨B', hB', h'⟩ := h'
  refine ⟨_, hB.mul hB', fun K _ x hx => ?_⟩
  obtain ⟨hd, e⟩ := h K x hx
  obtain ⟨hd', e'⟩ := h' K x hx
  refine ⟨by rw [det_mul]; exact mul_ne_zero hd hd', ?_⟩
  simp only [e, e', matrixClass, ← map_mul]
  congr 1
  exact Units.ext rfl

theorem IsRegularClass.inv (h : IsRegularClass A) :
    IsRegularClass fun K _ x hx => (A K x hx)⁻¹ := by
  obtain ⟨B, hB, h⟩ := h
  refine ⟨_, hB.inverse fun K _ x hx => (h K x hx).1, fun K _ x hx => ?_⟩
  obtain ⟨hd, e⟩ := h K x hx
  refine ⟨by rw [det_nonsing_inv, Ring.inverse_eq_inv']; exact inv_ne_zero hd, ?_⟩
  simp only [e, matrixClass, ← map_inv]
  congr 1
  exact Units.ext (coe_units_inv _)

theorem isRegularClass_prod {ι : Type*} (l : List ι)
    {A : ι → ∀ (K : Type v) [Field K] (x : I → K), (∀ i, x i ≠ 0) → PGL(m, K)}
    (h : ∀ j ∈ l, IsRegularClass (A j)) :
    IsRegularClass fun K _ x hx => (l.map fun j => A j K x hx).prod := by
  induction l with
  | nil => exact isRegularClass_one
  | cons j l ih =>
    exact (h j List.mem_cons_self).mul (ih fun k hk => h k (List.mem_cons_of_mem j hk))

end Closure

/-! ### The matrices of the normal forms -/

section Frames

variable {I : Type*}

theorem isRegular_tableRow {ρ : ∀ (K : Type v) [Field K], (I → K) → ℕ → ℕ → K}
    (hρ : ∀ a c, IsRegular fun K _ x => ρ K x a c) (c a : ℕ) (j : Fin m) :
    IsRegular fun K _ x => tableRow (ρ K x) c a j := by
  induction c generalizing a with
  | zero =>
    by_cases h : (j : ℕ) = a
    · exact (isRegular_intCast 1).congr fun K _ x _ => by simp [tableRow, h]
    · exact (isRegular_intCast 0).congr fun K _ x _ => by simp [tableRow, h]
  | succ c ih =>
    exact ((hρ a c).mul ((ih a).add (ih (a + 1)))).congr fun K _ x _ => by simp [tableRow]

theorem isRegular_rowsMatrix_append {l l' : ∀ (K : Type v) [Field K], (I → K) → List (Fin m → K)}
    {n : ℕ} (hn : ∀ (K : Type v) [Field K] (x : I → K), (l K x).length = n)
    (hl : ∀ (i : ℕ) (j : Fin m), IsRegular fun K _ x => (l K x).getD i 0 j)
    (hl' : ∀ (i : ℕ) (j : Fin m), IsRegular fun K _ x => (l' K x).getD i 0 j)
    (i : ℕ) (j : Fin m) : IsRegular fun K _ x => (l K x ++ l' K x).getD i 0 j := by
  rcases lt_or_ge i n with h | h
  · exact (hl i j).congr fun K _ x _ => by rw [List.getD_append _ _ _ _ (by rwa [hn])]
  · exact (hl' (i - n) j).congr fun K _ x _ => by
      rw [List.getD_append_right _ _ _ _ (by rwa [hn]), hn]

theorem isRegular_prefixCols {g : ∀ (K : Type v) [Field K], (I → K) → Matrix (Fin m) (Fin m) K}
    (hg : IsRegularMatrix g) (a i : ℕ) (j : Fin m) :
    IsRegular fun K _ x => (prefixCols (g K x) a).getD i 0 j := by
  by_cases hi : i < a
  · by_cases him : i < m
    · exact (hg j ⟨i, him⟩).congr fun K _ x _ => by
        rw [prefixCols_getD _ hi, colVec, dif_pos him]
        rfl
    · exact (isRegular_intCast 0).congr fun K _ x _ => by
        rw [prefixCols_getD _ hi, colVec, dif_neg him]
        simp
  · exact (isRegular_intCast 0).congr fun K _ x _ => by
      simp [prefixCols, List.getD_eq_getElem?_getD, hi]

variable {g : Fin 3 → ∀ (K : Type v) [Field K], (I → K) → Matrix (Fin m) (Fin m) K}

theorem isRegular_frameMinor (hg : ∀ i, IsRegularMatrix (g i)) (a b c : ℕ) :
    IsRegular fun K _ x => frameMinor (fun i => g i K x) a b c :=
  IsRegularMatrix.det fun i j => isRegular_rowsMatrix_append (fun _ _ _ => length_prefixCols _ a)
    (isRegular_prefixCols (hg 0) a)
    (isRegular_rowsMatrix_append (fun _ _ _ => length_prefixCols _ b)
      (isRegular_prefixCols (hg 1) b) (isRegular_prefixCols (hg 2) c)) (i : ℕ) j

theorem isRegular_frameCovector (hg : ∀ i, IsRegularMatrix (g i)) (a b c : ℕ) (j : Fin m) :
    IsRegular fun K _ x => frameCovector (fun i => g i K x) a b c j := by
  refine IsRegularMatrix.det fun r s => isRegular_rowsMatrix_append
    (fun K _ x => length_prefixCols _ a) (isRegular_prefixCols (hg 0) a)
    (isRegular_rowsMatrix_append (fun K _ x => length_prefixCols _ b)
      (isRegular_prefixCols (hg 1) b) (isRegular_rowsMatrix_append
        (fun K _ x => length_prefixCols _ c) (isRegular_prefixCols (hg 2) c)
        fun i k => ?_)) (r : ℕ) s
  rcases i with _ | i
  · exact (isRegularMatrix_one j k).congr fun K _ x _ => by
      simp [Pi.single_apply, Matrix.one_apply, eq_comm]
  · exact (isRegular_intCast 0).congr fun K _ x _ => by simp

theorem isRegularMatrix_frameMatrix (hg : ∀ i, IsRegularMatrix (g i))
    (h0 : ∀ (K : Type v) [Field K] (x : I → K), (∀ i, x i ≠ 0) →
      IsGenericFrames fun i => g i K x) :
    IsRegularMatrix fun K _ x => frameMatrix fun i => g i K x := fun i j => by
  refine ((((isRegular_intCast ((-1) ^ (i : ℕ))).div
    (isRegular_frameMinor hg i (m - 1 - i) (0 + 1))
    fun K _ x hx => h0 K x hx _ _ _ (by omega))).mul
    (isRegular_frameCovector hg i (m - 1 - i) 0 j)).congr fun K _ x _ => ?_
  simp [frameMatrix, frameRow]

theorem isRegularMatrix_crossMatrix {ξ : ∀ (K : Type v) [Field K], (I → K) → ℕ → K}
    (hξ : ∀ a, IsRegular fun K _ x => ξ K x a) :
    IsRegularMatrix fun K _ x => (crossMatrix (ξ K x) : Matrix (Fin m) (Fin m) K) := fun i j => by
  by_cases h : j = i.rev
  · exact ((isRegular_intCast ((-1) ^ (i : ℕ))).mul (isRegular_prod (Finset.range (i.rev : ℕ))
      fun k _ => hξ (k + 1))).congr fun K _ x _ => by simp [crossMatrix, h]
  · exact (isRegular_intCast 0).congr fun K _ x _ => by simp [crossMatrix, h]

end Frames

/-! ### The normal forms of a point of the torus -/

/-- The frames of the normal form of a face at a point of the torus. -/
def standardFrames {K : Type*} [Field K] {x : ChartIndex F E m → K} (hx : ∀ i, x i ≠ 0) (f : F) :
    Fin 3 → GL (Fin m) K :=
  tableFrames (isFullTable_extendTriples (r := fun a => x (.inl (f, a))) fun _ => hx _)

/-- The standard frames as matrices of all points, the unit matrix off the torus. -/
def standardMatrix (f : F) (i : Fin 3) (K : Type v) [Field K] (x : ChartIndex F E m → K) :
    Matrix (Fin m) (Fin m) K :=
  open Classical in if hx : ∀ i, x i ≠ 0 then standardFrames hx f i else 1

theorem isRegularMatrix_standardMatrix (f : F) (i : Fin 3) :
    IsRegularMatrix (standardMatrix.{v} (E := E) (m := m) f i) := by
  classical
  set ρ : ∀ (K : Type v) [Field K], (ChartIndex F E m → K) → ℕ → ℕ → K := fun K _ x =>
    tableFactor m (extendTriples fun a => x (.inl (f, a))) with hρdef
  have hext : ∀ a b c : ℕ, IsRegular.{v} fun K _ (x : ChartIndex F E m → K) =>
      extendTriples (fun t => x (.inl (f, t))) a b c := fun a b c => by
    by_cases h : ![a, b, c] ∈ (Finset.Nat.antidiagonalTuple 3 m).filter fun a => ∀ i, a i ≠ 0
    · exact (isRegular_coord (.inl (f, ⟨_, h⟩))).congr fun K _ x _ => by
        rw [extendTriples, dif_pos h]
    · exact (isRegular_intCast 1).congr fun K _ x _ => by
        rw [extendTriples, dif_neg h, Int.cast_one]
  have hρ : ∀ a c, IsRegular fun K _ x => ρ K x a c := fun a c =>
    (isRegular_prod (Finset.range a) fun k _ => hext (k + 1) (m - 2 - c - k) (c + 1)).inv
      fun K _ x hx => Finset.prod_ne_zero_iff.2 fun k _ => extendTriples_ne_zero (fun _ => hx _) _ _ _
  intro r s
  fin_cases i
  · exact (isRegularMatrix_one r s).congr fun K _ x hx => by
      simp [standardMatrix, hx, standardFrames, tableFrames]
  · by_cases h : s = r.rev
    · exact (isRegular_intCast 1).congr fun K _ x hx => by
        simp [standardMatrix, hx, standardFrames, tableFrames, revFrame, h]
    · exact (isRegular_intCast 0).congr fun K _ x hx => by
        simp [standardMatrix, hx, standardFrames, tableFrames, revFrame, h]
  · refine (IsRegularMatrix.inverse (A := fun K _ x => (edgeMatrix (ρ K x) :
      Matrix (Fin m) (Fin m) K)) (fun a b => isRegular_tableRow hρ a 0 b)
      (fun K _ x hx => det_edgeMatrix_ne_zero (isFullTable_extendTriples fun _ => hx _)) r s).congr
        fun K _ x hx => ?_
    simp only [standardMatrix, dif_pos hx, standardFrames]
    exact congrFun (congrFun (tableFrames_two _) r) s

theorem isGenericFrames_standardMatrix (f : F) (k : Fin 3) {K : Type v} [Field K]
    {x : ChartIndex F E m → K} (hx : ∀ i, x i ≠ 0) :
    IsGenericFrames fun i => standardMatrix f (k + i) K x := by
  have h := ((isGenericFrames_iff _).1 (isGenericFrames_tableFrames
    (isFullTable_extendTriples (r := fun a => x (.inl (f, a))) fun _ => hx _))).rotate k
  simpa [standardMatrix, hx] using (isGenericFrames_iff fun i => standardFrames hx f (k + i)).2 h

/-- The frame of a rotated normal form is regular. -/
theorem isRegularClass_projFrame (hm : 0 < m) (q : F × Fin 3) :
    IsRegularClass.{v} fun K _ (_ : ChartIndex F E m → K) hx =>
      projFrame fun i => (standardFrames hx q.1 (q.2 + i) : Flag K m) := by
  refine ⟨fun K _ x => frameMatrix fun i => standardMatrix q.1 (q.2 + i) K x,
    isRegularMatrix_frameMatrix (fun i => isRegularMatrix_standardMatrix q.1 (q.2 + i))
      fun K _ x hx => isGenericFrames_standardMatrix q.1 q.2 hx, fun K _ x hx =>
      ⟨det_frameMatrix_ne_zero (isGenericFrames_standardMatrix q.1 q.2 hx), ?_⟩⟩
  have hgen := isGenericFrames_standardMatrix q.1 q.2 hx
  simp only [standardMatrix, dif_pos hx] at hgen
  show projFrame (fun i => (standardFrames hx q.1 (q.2 + i) : Flag K m)) = _
  rw [projFrame_mk _ hm hgen, projFrameOf, dif_pos (det_frameMatrix_ne_zero hgen)]
  simp only [matrixClass, standardMatrix, dif_pos hx]

/-- **The gluing elements are regular.** -/
theorem isRegularClass_crossingElement (hm : 0 < m) (e : E) (q q' : F × Fin 3) :
    IsRegularClass.{v} fun K _ (x : ChartIndex F E m → K) hx =>
      crossingElement (fun i => (standardFrames hx q.1 (q.2 + i) : Flag K m))
        (fun i => (standardFrames hx q'.1 (q'.2 + i) : Flag K m)) (edgeValues x e) := by
  classical
  have hc : IsRegularClass.{v} fun K _ (x : ChartIndex F E m → K) _ =>
      (crossClass (edgeValues x e) : PGL(m, K)) := by
    refine ⟨_, isRegularMatrix_crossMatrix (ξ := fun K _ x => edgeValues x e) fun a => ?_,
      fun K _ x hx => ⟨det_crossMatrix_ne_zero fun a _ _ => edgeValues_ne_zero hx e a, ?_⟩⟩
    · by_cases ha : a ∈ Finset.Ioo 0 m
      · exact (isRegular_coord (.inr (e, ⟨a, ha⟩))).congr fun K _ x _ => by
          rw [edgeValues, dif_pos ha]
      · exact (isRegular_intCast 1).congr fun K _ x _ => by
          rw [edgeValues, dif_neg ha, Int.cast_one]
    · exact dif_pos (det_crossMatrix_ne_zero fun a _ _ => edgeValues_ne_zero hx e a)
  exact ((isRegularClass_projFrame hm q').inv.mul hc).mul (isRegularClass_projFrame hm q)

/-- The gauge of the gluing elements of the standard frames is regular. -/
theorem isRegularClass_edgeGauge (hm : 0 < m) (mate : F × Fin 3 → F × Fin 3) (f : F)
    (y : idealTriangle) :
    IsRegularClass.{v} fun K _ (x : ChartIndex F E m → K) hx =>
      T.edgeGauge σ (fun e => crossingElement
        (sideTriple (fun f i => (standardFrames hx f i : Flag K m)) (σ e))
        (sideTriple (fun f i => (standardFrames hx f i : Flag K m)) (mate (σ e)))
        (edgeValues x e)) 1 (fun _ _ => 1) f y := by
  classical
  by_cases h : ∃ k, (y : Fin 3 → ℝ) (k + 2) = 0 ∧ (f, k) ≠ σ (T.side f k)
  · obtain ⟨B, hB, e⟩ := isRegularClass_crossingElement.{v} (m := m) hm
      (T.side f h.choose) (σ (T.side f h.choose)) (mate (σ (T.side f h.choose)))
    refine ⟨B, hB, fun K _ x hx => ?_⟩
    obtain ⟨hd, e⟩ := e K x hx
    refine ⟨hd, Eq.trans ?_ e⟩
    simp only [IdealTriangulation.edgeGauge, dif_pos h, Pi.one_apply, inv_one, mul_one]
  · obtain ⟨B, hB, e⟩ := isRegularClass_one.{v} (I := ChartIndex F E m) (m := m)
    refine ⟨B, hB, fun K _ x hx => ?_⟩
    obtain ⟨hd, e⟩ := e K x hx
    exact ⟨hd, Eq.trans (by simp only [IdealTriangulation.edgeGauge, dif_neg h]) e⟩

/-- A flag given by a regular matrix is a standard flag moved by a regular class. -/
theorem flag_eq_mk_smul {K : Type*} [Field K] (u : GL (Fin m) K) :
    (u : Flag K m) = ProjGenLinGroup.mk u • ((1 : GL (Fin m) K) : Flag K m) := by
  show (u : Flag K m) = ((u * 1 : GL (Fin m) K) : Flag K m)
  rw [mul_one]

/-- **The framed local systems of the chart have regular transport and flags**: for a point of
the torus over any field there is one with these coordinates whose transport along each class of
paths, and whose flag at each point, is given by one matrix of regular functions.  All their
framings are flat on one neighbourhood of each puncture. -/
theorem exists_regular_system_of_flat [CompactSpace M] [T2Space M] (hm : 0 < m)
    (hσ : ∀ e, T.side (σ e).1 (σ e).2 = e) (hmate : ∀ q, ∃ q', T.IsMate q q') :
    ∃ L : ∀ (K : Type v) [Field K] (x : ChartIndex F E m → K), (∀ i, x i ≠ 0) →
        FramedLocalSystem K m P,
      (∀ (K : Type v) [Field K] (x : ChartIndex F E m → K) (hx : ∀ i, x i ≠ 0),
        HasCoordinates T σ (L K x hx) x) ∧
      (∀ {p q : ↥((P : Set M)ᶜ)} (φ : Path.Homotopic.Quotient p q),
        IsRegularClass fun K _ x hx => classTransport (L K x hx).localSystem φ) ∧
      (∀ (p : P) (z : ↥((P : Set M)ᶜ)),
        ∃ A : ∀ (K : Type v) [Field K] (x : ChartIndex F E m → K), (∀ i, x i ≠ 0) → PGL(m, K),
          IsRegularClass A ∧
          ∀ (K : Type v) [Field K] (x : ChartIndex F E m → K) (hx : ∀ i, x i ≠ 0),
            (L K x hx).flag p z = A K x hx • ((1 : GL (Fin m) K) : Flag K m)) ∧
      ∀ p : P, ∃ U ∈ 𝓝 (p : M), ∀ (K : Type v) [Field K] (x : ChartIndex F E m → K)
        (hx : ∀ i, x i ≠ 0) (a b : ↥((P : Set M)ᶜ)) (γ : Path a b), (∀ t, (γ t : M) ∈ U) →
          (L K x hx).flag p b = transport (L K x hx).localSystem γ • (L K x hx).flag p a := by
  classical
  choose mate hmate using hmate
  choose L hL hface hflag hflat using fun (K : Type v) [Field K] (x : ChartIndex F E m → K)
      (hx : ∀ i, x i ≠ 0) => exists_hasCoordinates_of_flags hm hσ hmate hx
    (G := fun f i => (standardFrames hx f i : Flag K m))
    (fun f => (isGenericFrames_iff _).1 (isGenericFrames_tableFrames _))
    (fun f a => vertexCoordinate_tableFrames (r := fun a => x (.inl (f, a))) (fun _ => hx _) a)
  refine ⟨L, hL, fun {p q} φ => ?_, fun p z => ?_, fun p => ?_⟩
  rotate_left 2
  · obtain ⟨U, hU, hUV⟩ := exists_nhds_subset_cornerRegion (T := T) p
    exact ⟨U, hU, fun K _ x hx a b γ hγ => hflat K x hx p a b γ fun t => hUV _ (hγ t)⟩
  · obtain ⟨l, hl⟩ := T.exists_classTransport_eq_prod φ
    obtain ⟨B, hB, e⟩ := isRegularClass_prod l fun s _ =>
      (isRegularClass_edgeGauge.{u, v} (T := T) (σ := σ) (E := E) (m := m) hm mate s.1 s.2.2).inv.mul
        (isRegularClass_edgeGauge.{u, v} (T := T) (σ := σ) (E := E) (m := m) hm mate s.1 s.2.1)
    refine ⟨B, hB, fun K _ x hx => ?_⟩
    obtain ⟨hd, e⟩ := e K x hx
    refine ⟨hd, (hl PGL(m, K) _).trans (Eq.trans ?_ e)⟩
    exact congrArg List.prod (List.map_congr_left fun s _ => hface K x hx s.1 s.2.1 s.2.2)
  by_cases h : ∃ (f : F) (i : Fin 3) (y : idealTriangle),
      T.faceMap f y = z ∧ 1 / 2 < (y : Fin 3 → ℝ) i
  · set f := h.choose
    set i := h.choose_spec.choose
    set y := h.choose_spec.choose_spec.choose
    have hG : IsRegularClass.{v} fun K _ (x : ChartIndex F E m → K) hx =>
        ProjGenLinGroup.mk (standardFrames hx f i) := by
      refine ⟨_, isRegularMatrix_standardMatrix f i, fun K _ x hx => ⟨?_, ?_⟩⟩
      · simp only [standardMatrix, dif_pos hx]
        exact ((isUnit_iff_isUnit_det _).1 (standardFrames hx f i).isUnit).ne_zero
      · show ProjGenLinGroup.mk _ = _
        congr 1
        exact Units.ext (by simp [standardMatrix, hx])
    refine ⟨_, (isRegularClass_edgeGauge.{u, v} (T := T) (σ := σ) (E := E) (m := m) hm mate f y).inv.mul
      hG, fun K _ x hx => ?_⟩
    rw [hflag K x hx p z, vertexFlag, dif_pos h, mul_smul, ← flag_eq_mk_smul]
  · refine ⟨_, isRegularClass_one, fun K _ x hx => ?_⟩
    rw [hflag K x hx p z, vertexFlag, dif_neg h, one_smul]

/-- The framed local systems of the chart have regular transport and flags. -/
theorem exists_regular_system [CompactSpace M] [T2Space M] (hm : 0 < m)
    (hσ : ∀ e, T.side (σ e).1 (σ e).2 = e) (hmate : ∀ q, ∃ q', T.IsMate q q') :
    ∃ L : ∀ (K : Type v) [Field K] (x : ChartIndex F E m → K), (∀ i, x i ≠ 0) →
        FramedLocalSystem K m P,
      (∀ (K : Type v) [Field K] (x : ChartIndex F E m → K) (hx : ∀ i, x i ≠ 0),
        HasCoordinates T σ (L K x hx) x) ∧
      (∀ {p q : ↥((P : Set M)ᶜ)} (φ : Path.Homotopic.Quotient p q),
        IsRegularClass fun K _ x hx => classTransport (L K x hx).localSystem φ) ∧
      ∀ (p : P) (z : ↥((P : Set M)ᶜ)),
        ∃ A : ∀ (K : Type v) [Field K] (x : ChartIndex F E m → K), (∀ i, x i ≠ 0) → PGL(m, K),
          IsRegularClass A ∧
          ∀ (K : Type v) [Field K] (x : ChartIndex F E m → K) (hx : ∀ i, x i ≠ 0),
            (L K x hx).flag p z = A K x hx • ((1 : GL (Fin m) K) : Flag K m) :=
  let ⟨L, h, ht, hf, _⟩ := exists_regular_system_of_flat hm hσ hmate
  ⟨L, h, ht, hf⟩

/-- A regular class is given by matrices of rational polynomials. -/
theorem IsRegularClass.exists_polynomial {I : Type*} (hm : 0 < m)
    {A : ∀ (K : Type v) [Field K] (x : I → K), (∀ i, x i ≠ 0) → PGL(m, K)} (h : IsRegularClass A) :
    ∃ N : Matrix (Fin m) (Fin m) (MvPolynomial I ℚ), ∀ (K : Type v) [Field K] [CharZero K]
      (x : I → K) (hx : ∀ i, x i ≠ 0), ∃ u : GL (Fin m) K,
        (u : Matrix (Fin m) (Fin m) K) = N.map (MvPolynomial.aeval x) ∧
          A K x hx = ProjGenLinGroup.mk u := by
  obtain ⟨B, hB, h⟩ := h
  obtain ⟨N, hN⟩ := hB.exists_polynomial
  refine ⟨N, fun K _ _ x hx => ?_⟩
  obtain ⟨κ, hκ, e⟩ := hN K x hx
  obtain ⟨hd, eA⟩ := h K x hx
  have hdN : (N.map (MvPolynomial.aeval x)).det ≠ 0 := by
    rw [e, det_smul]
    exact mul_ne_zero (pow_ne_zero _ hκ) hd
  exact ⟨GeneralLinearGroup.mkOfDetNeZero _ hdN, rfl,
    eA.trans (frameMatrix_eq_smul (κ := κ) e hm).symm⟩

end FockGoncharov

end
