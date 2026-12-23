import Canon.Lemmas.DefectTQFT.Bord.CylinderValid
import Canon.Lemmas.DefectTQFT.Bord.Refinement
import Canon.Lemmas.DefectTQFT.Bord.SmallSpheres
import Canon.Lemmas.DefectTQFT.Bord.SupportPoints
import Canon.Lemmas.DefectTQFT.Gray.Realise.ChartTransition
import Canon.Lemmas.FurtherTheory.RTDefect.SelfDrawing

/-!
# Models along rays

Near a point inside the ray from a vertex `a` towards a point of the link of `a` a complex is the
product of the link with an interval.  So it is modelled on defect data there when every
triangulation of the link is.

## Main results

* `FurtherTheory.PointDefects.exists_vertex_at`: a triangulation with a given point as vertex.
* `FurtherTheory.PointDefects.isModelledAt_of_ray`: the models inside the rays.
-/

open Set Filter Topology DefectTQFT DefectTQFT.StratifiedComplex DefectTQFT.Prebordism
open FurtherTheory.RTDefect

noncomputable section

universe u

namespace FurtherTheory.PointDefects

section General

variable {n c : ℕ} {L : Fin (n + 1) → Type u} (P : StratifiedComplex L c)

open Classical in
/-- The orientation test of a complex drawn in its own coordinates, on the simplices that are top
in their stratum alone. -/
def topVol (k : ℕ) (q : Fin k → P.vertexFinset → ℝ) : ℝ :=
  if P.IsTop (jointSupport P q) then selfVol P k q else 0

variable {P}

theorem topVol_sum_smul {k : ℕ} (q : Fin k → P.vertexFinset → ℝ) (W : Matrix (Fin k) (Fin k) ℝ) :
    topVol P k (fun i => ∑ j, W i j • q j) = W.det * topVol P k q := by
  by_cases hW : W.det = 0
  · simp [topVol, selfVol_sum_smul, hW]
  · rw [topVol, topVol, jointSupport_sum_smul q hW, selfVol_sum_smul]
    split_ifs <;> simp

variable (P) in
/-- Every complex is drawn in the coordinates of its vertices, with the signs of the top simplices
as orientation tests. -/
theorem exists_topDrawing : ∃ C : SpaceChart P (selfSet P) (selfLabel P) (topVol P),
    ∀ x v, (C.toHomeomorph x).1 v = x.1 v := by
  obtain ⟨C, hC⟩ := exists_selfDrawing P
  refine ⟨{ C with pos := fun s σ k hs p hsT hσ hps haff h0 => ?_ }, hC⟩
  have h := C.pos s σ k hs p hsT hσ hps haff h0
  rwa [topVol, if_pos]
  have hk : 0 < k := hs ▸ Finset.card_pos.2 (nonempty_of_mem_faces hsT.mem_faces)
  suffices jointSupport P (fun a => (C.toHomeomorph (p a)).1) = s by rwa [this]
  rw [← hps ⟨0, hk⟩]
  refine Finset.filter_congr fun v hv => ?_
  have he : ∀ a, extendCoords P (C.toHomeomorph (p a)).1 v = (p a).1 v := fun a =>
    (extendCoords_apply _ ⟨v, hv⟩).trans (hC _ _)
  simp only [he, ne_zero_iff_mem_support, hps, exists_const_iff]
  exact and_iff_right ⟨⟨0, hk⟩⟩

/-- Every point is a vertex of a triangulation. -/
theorem exists_vertex_at (y : P.Space) : ∃ (R : StratifiedComplex L c) (E : Iso R P) (m : ℕ)
    (x : R.Space), m ∈ R.vertices ∧ x.1 = Pi.single m 1 ∧ E.toHomeomorph x = y := by
  classical
  let ℓ : ℕ → (ℕ → ℝ) →ᵃ[ℝ] ℝ := fun v =>
    (LinearMap.proj v : (ℕ → ℝ) →ₗ[ℝ] ℝ).toAffineMap - AffineMap.const ℝ _ (y.1 v)
  obtain ⟨K, hK, hsp, -, hsign⟩ := P.realisation.exists_subdivision_sign_of_finite
    (finite_faces_realisation P) (P.vertexFinset.finite_toSet.image ℓ)
  have hKP : K.space = P.points := hsp.trans (space_realisation P)
  obtain ⟨R, g, E, hg, hgK, -, hE⟩ := exists_iso_of_triangulation P K hK hKP
  obtain ⟨x, rfl⟩ := E.toHomeomorph.surjective y
  have hs := x.2.2.2.1
  set s := R.support x.1 with hsx
  have hpos : ∀ i ∈ s, 0 < x.1 i := fun i hi =>
    (x.2.1 i).lt_of_ne' ((ne_zero_iff_mem_support x i).2 hi)
  have hmem : ∀ i ∈ s, g i ∈ convexHull ℝ (s.image g : Set (ℕ → ℝ)) := fun i hi =>
    subset_convexHull ℝ _ (Finset.mem_coe.2 (Finset.mem_image_of_mem g hi))
  have hsum : ∀ v, ∑ i ∈ s, x.1 i * ℓ v (g i) = 0 := fun v => by
    have h := congrFun ((hE x).trans (evalAt_eq_sum R g x (subset_vertexFinset hs) subset_rfl)) v
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h
    simp [ℓ, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
      sum_eq_one R x (subset_vertexFinset hs) subset_rfl, h]
  have hgy : ∀ i ∈ s, g i = (E.toHomeomorph x).1 := fun i hi => funext fun v => by
    by_cases hv : v ∈ P.vertexFinset
    · have h0 : x.1 i * ℓ v (g i) = 0 := by
        rcases hsign _ (hgK s hs) _ (mem_image_of_mem ℓ hv) with h | h
        · exact (Finset.sum_eq_zero_iff_of_nonneg fun j hj =>
            mul_nonneg (hpos j hj).le (h _ (hmem j hj))).1 (hsum v) i hi
        · exact (Finset.sum_eq_zero_iff_of_nonpos fun j hj =>
            mul_nonpos_of_nonneg_of_nonpos (hpos j hj).le (h _ (hmem j hj))).1 (hsum v) i hi
      simpa [ℓ, (hpos i hi).ne', sub_eq_zero] using h0
    · have h := K.convexHull_subset_space (hgK s hs) (hmem i hi)
      rw [hKP] at h
      rw [h.2.1 v hv, (E.toHomeomorph x).2.2.1 v hv]
  obtain ⟨m, hm⟩ := nonempty_of_mem_faces hs
  have hsm : s ⊆ {m} := fun i hi => Finset.mem_singleton.2
    (hg (mem_vertices_of_mem hs hi) (mem_vertices_of_mem hs hm) ((hgy i hi).trans (hgy m hm).symm))
  exact ⟨R, E, m, x, mem_vertices_of_mem hs hm, eq_single_of_support_subset_singleton x hsm, rfl⟩

theorem extendCoords_restrict {f : ℕ → ℝ} (hf : ∀ v ∉ P.vertexFinset, f v = 0) :
    extendCoords P (fun v => f v) = f := funext fun v => by
  by_cases hv : v ∈ P.vertexFinset
  · exact extendCoords_apply (fun v => f v) ⟨v, hv⟩
  · rw [extendCoords_of_notMem _ hv, hf v hv]

variable {a : ℕ}

/-- The frame of a simplex and of a further vertex `a` in points at one height over the simplex and
in the first of them raised. -/
theorem frameDet_snoc {k : ℕ} {J : Finset ℕ} (haJ : a ∉ J) (hJ : J.card = k + 1)
    (hJa : (insert a J).card = k + 2) (y : Fin (k + 1) → ℕ → ℝ) (t t' : ℝ) :
    frameDet (insert a J) hJa (Fin.snoc (fun l => y l + t • (Pi.single a 1 : ℕ → ℝ))
        (y 0 + t' • (Pi.single a 1 : ℕ → ℝ)) : Fin (k + 2) → ℕ → ℝ) =
      ((shuffleSign J {a} : ℤ) : ℝ) * ((t' - t) * frameDet J hJ y) := by
  set p : Fin (k + 2) → ℕ → ℝ := Fin.snoc (fun l => y l + t • (Pi.single a 1 : ℕ → ℝ))
    ((t' - t) • (Pi.single a 1 : ℕ → ℝ)) with hp
  have hJe : (insert a J).erase a = J := Finset.erase_insert haJ
  have hlast : p (Fin.last (k + 1)) = (t' - t) • (Pi.single a 1 : ℕ → ℝ) := Fin.snoc_last _ _
  have hcast : ∀ l : Fin (k + 1), p l.castSucc = y l + t • (Pi.single a 1 : ℕ → ℝ) := fun l =>
    Fin.snoc_castSucc _ _ _
  -- the last point less the first is a height
  have h1 : frameDet (insert a J) hJa (Fin.snoc (fun l => y l + t • (Pi.single a 1 : ℕ → ℝ))
      (y 0 + t' • (Pi.single a 1 : ℕ → ℝ)) : Fin (k + 2) → ℕ → ℝ) =
        frameDet (insert a J) hJa p := by
    refine Matrix.det_eq_of_forall_row_eq_smul_add_const
      (fun i => if i = Fin.last (k + 1) then 1 else 0) 0 (if_neg Fin.last_pos.ne) fun i j => ?_
    refine Fin.lastCases ?_ (fun l => ?_) i
    · rw [if_pos rfl, one_mul, show (0 : Fin (k + 2)) = Fin.castSucc 0 from rfl, Matrix.of_apply,
        Matrix.of_apply, Matrix.of_apply, hlast, hcast, Fin.snoc_last]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    · rw [if_neg (Fin.castSucc_lt_last l).ne, zero_mul, add_zero, Matrix.of_apply, Matrix.of_apply,
        hcast, Fin.snoc_castSucc]
  have h0 : ((insert a J).erase a).card = k + 1 := by rw [hJe, hJ]
  rw [h1, frameDet_expand hJa (Finset.mem_insert_self a J) h0,
    Finset.sum_eq_single_of_mem (Fin.last (k + 1)) (Finset.mem_univ _)]
  · have hJ' : ∀ {J' : Finset ℕ} (hJ' : J'.card = k + 1), J' = J →
        frameDet J' hJ' (fun j => p ((Fin.last (k + 1)).succAbove j)) = frameDet J hJ y := by
      rintro J hJ' rfl
      simp only [Fin.succAbove_last, hcast, frameDet]
      congr 1
      ext i j
      have : J.orderEmbOfFin hJ' j ≠ a := fun h => haJ (h ▸ Finset.orderEmbOfFin_mem J hJ' j)
      simp [this]
    rw [hJ' h0 hJe, hJe, hlast]
    simp only [Fin.val_last, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
    rw [mul_assoc ((-1 : ℝ) ^ (k + 1)), ← mul_assoc ((-1 : ℝ) ^ (k + 1)), ← pow_add,
      Even.neg_one_pow ⟨_, rfl⟩, one_mul]
  · intro i _ hi
    obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq (Ne.symm hi)
    rw [frameDet, Matrix.det_eq_zero_of_row_eq_zero j fun l => ?_, mul_zero]
    have : ((insert a J).erase a).orderEmbOfFin h0 l ≠ a :=
      (Finset.mem_erase.1 (Finset.orderEmbOfFin_mem _ h0 l)).1
    rw [Matrix.of_apply, hj, hlast, Pi.smul_apply, Pi.single_eq_of_ne this, smul_zero]

theorem topVol_eq {k : ℕ} {q : Fin k → P.vertexFinset → ℝ} {U : Finset ℕ}
    (hU : jointSupport P q = U) (hk : U.card = k) (hT : P.IsTop U) :
    topVol P k q =
      ((P.orient U : ℤ) : ℝ) * frameDet U hk fun a => extendCoords P (q a) := by
  subst hU
  rw [topVol, if_pos hT, selfVol, dif_pos hk]

variable (P) in
theorem isPiecewiseAffine_extendCoords (v : ℕ) :
    IsPiecewiseAffine fun y : P.vertexFinset → ℝ => extendCoords P y v :=
  .of_affine ((LinearMap.proj v).comp (extendCoords P)).toAffineMap
    (LinearMap.continuous_of_finiteDimensional _)

theorem support_add_single (z : (P.link a).Space) {h : ℝ} (hh : h ≠ 0) :
    P.support (z.1 + h • (Pi.single a 1 : ℕ → ℝ)) = insert a ((P.link a).support z.1) := by
  have hz := (mem_faces_link.1 z.2.2.2.1).2.2
  ext v
  rw [mem_support, Finset.mem_insert, ← ne_zero_iff_mem_support]
  rcases eq_or_ne v a with rfl | hv
  · simp [apply_eq_zero_of_link, hh, subset_vertexFinset hz (Finset.mem_insert_self v _)]
  · simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_of_ne hv, smul_zero, add_zero, hv,
      false_or, and_iff_right_iff_imp]
    exact fun h => subset_vertexFinset hz (Finset.mem_insert_of_mem
      ((ne_zero_iff_mem_support z v).1 h))

end General

variable {n : ℕ} {D : DefectData.{u} n} {P : StratifiedComplex D.Label 0} {a : ℕ}

/-- The coordinates of the product of the link of `a` with an interval, the height being that of
`a` and the direction from `y` to `a`. -/
def rayPoint (y : (P.link a).Space) (z : ((P.link a).vertexFinset → ℝ) × ℝ) (v : P.vertexFinset) :
    ℝ :=
  extendCoords (P.link a) z.1 v + z.2 * ((Pi.single a 1 : ℕ → ℝ) v - y.1 v)

/-- The linear map that carries the direction from `y` to `a` to that of `a`. -/
def rayShear (ha : a ∈ P.vertices) (y : (P.link a).Space) (w : P.vertexFinset → ℝ)
    (v : P.vertexFinset) : ℝ :=
  w v + w ⟨a, mem_vertexFinset.2 ha⟩ * y.1 v

theorem rayShear_sum_smul (ha : a ∈ P.vertices) (y : (P.link a).Space) {k : ℕ} (w : Fin k → ℝ)
    (q : Fin k → P.vertexFinset → ℝ) :
    rayShear ha y (∑ j, w j • q j) = ∑ j, w j • rayShear ha y (q j) := by
  funext v
  simp only [rayShear, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul,
    ← Finset.sum_add_distrib, mul_add, mul_assoc]

theorem extendCoords_rayShear_rayPoint (ha : a ∈ P.vertices) (y : (P.link a).Space)
    (z : ((P.link a).vertexFinset → ℝ) × ℝ) :
    extendCoords P (rayShear ha y (rayPoint y z)) =
      extendCoords (P.link a) z.1 + z.2 • (Pi.single a 1 : ℕ → ℝ) := by
  have h0 : extendCoords (P.link a) z.1 a = 0 := extendCoords_of_notMem _ fun h =>
    (mem_faces_link.1 (mem_vertexFinset.1 h)).1 (Finset.mem_singleton_self a)
  rw [← extendCoords_restrict (P := P) (f := extendCoords (P.link a) z.1 + _) fun v hv => ?_]
  · congr 1
    funext v
    simp only [rayShear, rayPoint, h0, Pi.single_eq_same, apply_eq_zero_of_link, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    ring
  · rw [Pi.add_apply, extendCoords_of_notMem _ fun h => hv (mem_vertexFinset.2
      (vertices_link_subset (mem_vertexFinset.1 h))), Pi.smul_apply,
      Pi.single_eq_of_ne fun h : v = a => hv (mem_vertexFinset.2 (h ▸ ha)), smul_zero, add_zero]

/-- The product of the link of `a` with an interval has a chart in the coordinates of the
complex. -/
theorem exists_rayChart (ha : a ∈ P.vertices) (y : (P.link a).Space) {N : DefectObj D}
    (C : SpaceChart N.complex (selfSet (P.link a)) (selfLabel (P.link a)) (topVol (P.link a)))
    {s t : ℝ} (hs : 0 < s) (hst : s < t) :
    ∃ C' : SpaceChart (prism N.complex) (rayPoint y '' (selfSet (P.link a) ×ˢ Icc s t))
        (fun w => selfLabel P (rayShear ha y w))
        (fun k q => topVol P k fun i => rayShear ha y (q i)),
      ∀ j ≤ 2, ∀ (x : N.complex.Space) (z : (prism N.complex).Space),
        z.1 = markPoint (3 * · + j) N.complex.vertexFinset x.1 →
          (C'.toHomeomorph z).1 =
            rayPoint y ((C.toHomeomorph x).1, s + (j : ℕ) * ((t - s) / 2)) := by
  have hsub : ∀ u : (P.link a).vertexFinset, (u : ℕ) ∈ P.vertexFinset := fun u =>
    mem_vertexFinset.2 (vertices_link_subset (mem_vertexFinset.1 u.2))
  have hua : ∀ u : (P.link a).vertexFinset, (u : ℕ) ≠ a := fun u h =>
    (mem_faces_link.1 (mem_vertexFinset.1 u.2)).1 (Finset.mem_singleton.2 h.symm)
  have h0 : ∀ z, extendCoords (P.link a) z a = 0 := fun z => extendCoords_of_notMem _ fun h =>
    (mem_faces_link.1 (mem_vertexFinset.1 h)).1 (Finset.mem_singleton_self a)
  refine exists_cylinder_chart C hst (rayPoint y)
    (fun w => (fun u => rayShear ha y w ⟨u, hsub u⟩, w ⟨a, mem_vertexFinset.2 ha⟩))
    ?_ ?_ ?_ ?_ ?_ ?_
  · exact .pi fun v => ((isPiecewiseAffine_extendCoords _ v).comp .fst).add
      (.mul_const .snd _)
  · exact .prodMk (.pi fun u => .add (.apply .id _) (.mul_const (.apply .id _) _)) (.apply .id _)
  · rintro z -
    have hz := extendCoords_rayShear_rayPoint ha y z
    refine Prod.ext (funext fun u => ?_) ?_
    · have h := congrFun hz u
      rw [extendCoords_apply _ (⟨u, hsub u⟩ : P.vertexFinset), Pi.add_apply, extendCoords_apply,
        Pi.smul_apply, Pi.single_eq_of_ne (hua u), smul_zero, add_zero] at h
      exact h
    · simp [rayPoint, apply_eq_zero_of_link, h0]
  · rintro ⟨_, h⟩ ⟨⟨z, rfl⟩, hh⟩
    have hh0 : h ≠ 0 := (hs.trans_le hh.1).ne'
    simp only [selfLabel, extendCoords_rayShear_rayPoint]
    rw [extendCoords_point, support_add_single z hh0, label_link_of_mem z.2.2.2.1]
  · exact fun x k q W _ _ _ => by
      simp only [rayShear_sum_smul]
      exact topVol_sum_smul _ W
  · intro σ k q h h' hh hhh' _ _ _ hq0
    have hT : (P.link a).IsTop (jointSupport (P.link a) q) := by
      by_contra hn
      exact hq0 (if_neg hn)
    have hk : (jointSupport (P.link a) q).card = k + 1 := by
      by_contra hn
      rw [topVol, if_pos hT, selfVol, dif_neg hn] at hq0
      exact hq0 rfl
    set J := jointSupport (P.link a) q with hJ
    obtain ⟨haJ, -, hJf⟩ := mem_faces_link.1 hT.mem_faces
    have hk' : (insert a J).card = k + 2 := by rw [Finset.card_insert_of_notMem haJ, hk]
    set Z : Fin (k + 2) → ((P.link a).vertexFinset → ℝ) × ℝ :=
      Fin.snoc (fun l => (q l, h)) (q 0, h')
    have hZ : (fun l => extendCoords P (rayShear ha y (rayPoint y (Z l)))) =
        (Fin.snoc (fun l => extendCoords (P.link a) (q l) + h • (Pi.single a 1 : ℕ → ℝ))
          (extendCoords (P.link a) (q 0) + h' • (Pi.single a 1 : ℕ → ℝ)) :
            Fin (k + 2) → ℕ → ℝ) := by
      funext l
      rw [extendCoords_rayShear_rayPoint]
      refine Fin.lastCases ?_ (fun l => ?_) l <;> simp [Z]
    have hU : jointSupport P (fun l => rayShear ha y (rayPoint y (Z l))) = insert a J := by
      ext v
      simp only [jointSupport, Finset.mem_filter, Finset.mem_insert, congrFun hZ, hJ]
      rw [Fin.exists_fin_succ']
      simp only [Fin.snoc_castSucc, Fin.snoc_last, Pi.add_apply, Pi.smul_apply]
      rcases eq_or_ne v a with rfl | hv
      · simp [h0, (hs.trans_le hh).ne', mem_vertexFinset.2 ha]
      · simp only [Pi.single_eq_of_ne hv, smul_zero, add_zero, hv, false_or]
        have : ∀ l, extendCoords (P.link a) (q l) v ≠ 0 → v ∈ (P.link a).vertexFinset := fun l hl =>
          by_contra fun h => hl (extendCoords_of_notMem _ h)
        constructor
        · rintro ⟨-, ⟨l, hl⟩ | hl⟩
          exacts [⟨this l hl, l, hl⟩, ⟨this 0 hl, 0, hl⟩]
        · exact fun ⟨hv, hl⟩ => ⟨hsub ⟨v, hv⟩, .inl hl⟩
    rw [topVol_eq hU hk' ((isTop_link hT.mem_faces).1 hT), hZ, frameDet_snoc haJ hk hk',
      topVol_eq hJ.symm hk hT, orient_link hT]
    rw [topVol_eq hJ.symm hk hT, orient_link hT] at hq0
    refine lt_of_lt_of_eq (mul_pos (sub_pos.2 hhh') (mul_self_pos.2 hq0)) ?_
    push_cast
    ring

/-- The coordinates near the points of a ray. -/
def rayNhd (ha : a ∈ P.vertices) (y : (P.link a).Space) (s t : ℝ) : Set (P.vertexFinset → ℝ) :=
  {w | w ⟨a, mem_vertexFinset.2 ha⟩ ∈ Ioo s t ∧ ∀ v : P.vertexFinset, y.1 v ≠ 0 → 0 < w v}

variable {ha : a ∈ P.vertices} {y : (P.link a).Space} {s t : ℝ}

theorem rayNhd_mem_nhds {p : P.vertexFinset → ℝ} (hp : p ∈ rayNhd ha y s t) :
    rayNhd ha y s t ∈ 𝓝 p := by
  refine inter_mem ((continuous_apply _).continuousAt (isOpen_Ioo.mem_nhds hp.1))
    (eventually_all.2 fun v => ?_)
  by_cases hv : y.1 v = 0
  · exact .of_forall fun _ h => absurd hv h
  · filter_upwards [(continuous_apply v).continuousAt.eventually (lt_mem_nhds (hp.2 v hv))]
      with w hw _ using hw

theorem rayShear_ne_zero_iff (hs : 0 < s) {w : P.vertexFinset → ℝ} (hw : w ∈ rayNhd ha y s t)
    (v : P.vertexFinset) : rayShear ha y w v ≠ 0 ↔ w v ≠ 0 := by
  by_cases hv : y.1 v = 0
  · simp [rayShear, hv]
  · have h1 := hw.2 v hv
    have h2 := (y.2.1 v).lt_of_ne' hv
    have h3 := hs.trans hw.1.1
    exact iff_of_true (by unfold rayShear; positivity) h1.ne'

/-- Near a point of a ray the two drawings have the same labels and orientation tests. -/
theorem agreeAt_rayShear (hs : 0 < s) {p : P.vertexFinset → ℝ} (hp : p ∈ rayNhd ha y s t) :
    SpaceChart.AgreeAt (selfLabel P) (topVol P) (fun w => selfLabel P (rayShear ha y w))
      (fun k q => topVol P k fun i => rayShear ha y (q i)) p := by
  have hne : ∀ w ∈ rayNhd ha y s t, ∀ v, extendCoords P (rayShear ha y w) v ≠ 0 ↔
      extendCoords P w v ≠ 0 := fun w hw v => by
    by_cases hv : v ∈ P.vertexFinset
    · rw [extendCoords_apply _ (⟨v, hv⟩ : P.vertexFinset),
        extendCoords_apply _ (⟨v, hv⟩ : P.vertexFinset), rayShear_ne_zero_iff hs hw]
    · rw [extendCoords_of_notMem _ hv, extendCoords_of_notMem _ hv]
  refine ⟨rayNhd ha y s t, rayNhd_mem_nhds hp, fun w hw => ?_, fun k q hq => ?_⟩
  · refine congrArg P.label (Finset.ext fun v => ?_)
    rw [mem_support, mem_support, hne w hw]
  · have hq' : ∀ l, q l ∈ rayNhd ha y s t := fun l => by
      simpa [Pi.single_apply] using hq _ (single_mem_stdSimplex ℝ l)
    have hU : jointSupport P (fun l => rayShear ha y (q l)) = jointSupport P q :=
      Finset.filter_congr fun v _ => exists_congr fun l => hne _ (hq' l) v
    beta_reduce
    rw [topVol, topVol, hU]
    split_ifs with hT
    swap
    · rfl
    rw [selfVol, selfVol]
    simp only [hU]
    split_ifs with hk
    swap
    · rfl
    congr 1
    have hk0 : 0 < k := hk ▸ Finset.card_pos.2 (nonempty_of_mem_faces hT.mem_faces)
    have haU : a ∈ jointSupport P q := Finset.mem_filter.2 ⟨mem_vertexFinset.2 ha, ⟨0, hk0⟩, by
      rw [extendCoords_apply _ (⟨a, mem_vertexFinset.2 ha⟩ : P.vertexFinset)]
      exact (hs.trans (hq' _).1.1).ne'⟩
    obtain ⟨j₀, hj₀⟩ : ∃ j, (jointSupport P q).orderEmbOfFin hk j = a :=
      Set.mem_range.1 (by rw [Finset.range_orderEmbOfFin]; exact haU)
    rw [frameDet, frameDet, ← Matrix.det_transpose, ← Matrix.det_transpose (Matrix.of _)]
    refine Matrix.det_eq_of_forall_row_eq_smul_add_const
      (fun j => y.1 ((jointSupport P q).orderEmbOfFin hk j)) j₀
      (by rw [hj₀, apply_eq_zero_of_link]) fun j l => ?_
    have hj := (Finset.mem_filter.1 ((jointSupport P q).orderEmbOfFin_mem hk j)).1
    simp only [Matrix.transpose_apply, Matrix.of_apply, hj₀]
    rw [extendCoords_apply _ (⟨_, hj⟩ : P.vertexFinset),
      extendCoords_apply _ (⟨_, hj⟩ : P.vertexFinset),
      extendCoords_apply _ (⟨a, mem_vertexFinset.2 ha⟩ : P.vertexFinset), rayShear]
    ring

/-- Near a point of a ray the complex is the product of the link with an interval. -/
theorem eventually_mem_iff (hs : 0 < s) {p : P.vertexFinset → ℝ} (hp : p ∈ rayNhd ha y s t) :
    ∀ᶠ w in 𝓝 p, w ∈ selfSet P ↔ w ∈ rayPoint y '' (selfSet (P.link a) ×ˢ Icc s t) := by
  obtain ⟨hay, hyne, hyf⟩ := mem_faces_link.1 y.2.2.2.1
  have hyV : ∀ v, y.1 v ≠ 0 → v ∈ P.vertexFinset := fun v hv =>
    subset_vertexFinset hyf (Finset.mem_insert_of_mem ((ne_zero_iff_mem_support y v).1 hv))
  filter_upwards [rayNhd_mem_nhds hp] with w hw
  constructor
  · rintro ⟨X, rfl⟩
    have hXa : 0 < X.1 a := hs.trans hw.1.1
    have hyX : ∀ v, y.1 v ≠ 0 → v ∈ (P.support X.1).erase a := fun v hv =>
      Finset.mem_erase.2 ⟨fun h => hv (h ▸ apply_eq_zero_of_link y),
        (ne_zero_iff_mem_support X v).1 (hw.2 ⟨v, hyV v hv⟩ hv).ne'⟩
    have haX := (ne_zero_iff_mem_support X a).1 hXa.ne'
    let f : ℕ → ℝ := fun v => X.1 v + X.1 a * (y.1 v - (Pi.single a 1 : ℕ → ℝ) v)
    have hfa : f a = 0 := by simp [f, apply_eq_zero_of_link]
    have hfv : ∀ v ≠ a, f v = X.1 v + X.1 a * y.1 v := fun v hv => by simp [f, hv]
    have hface : (P.support X.1).erase a ∈ (P.link a).faces := by
      obtain ⟨v, hv⟩ := hyne
      exact mem_faces_link.2 ⟨Finset.notMem_erase a _,
        ⟨v, hyX v ((ne_zero_iff_mem_support y v).2 hv)⟩,
        by rw [Finset.insert_erase haX]; exact X.2.2.2.1⟩
    have hf : f ∈ (P.link a).points := by
      refine mem_points_of_mem_faces hface (fun v => ?_) (fun v hv => ?_) ?_
      · rcases eq_or_ne v a with rfl | hv
        · exact hfa.ge
        · rw [hfv v hv]
          exact add_nonneg (X.2.1 v) (mul_nonneg hXa.le (y.2.1 v))
      · rcases eq_or_ne v a with rfl | hva
        · exact hfa
        · rw [hfv v hva, eq_zero_of_support_subset X subset_rfl fun h =>
            hv (Finset.mem_erase.2 ⟨hva, h⟩), not_not.1 (mt (hyX v) hv), mul_zero, add_zero]
      · rw [Finset.sum_congr rfl fun v hv => hfv v (Finset.ne_of_mem_erase hv),
          Finset.sum_add_distrib, ← Finset.mul_sum, sum_eq_one _ y (subset_vertexFinset hface)
            fun v hv => hyX v ((ne_zero_iff_mem_support y v).2 hv), mul_one, add_comm,
          Finset.add_sum_erase _ _ haX]
        exact sum_eq_one P X (subset_vertexFinset X.2.2.2.1) subset_rfl
    refine ⟨(fun v => f v, X.1 a), ⟨⟨⟨f, hf⟩, rfl⟩, Ioo_subset_Icc_self hw.1⟩, funext fun v => ?_⟩
    rw [rayPoint, extendCoords_point ⟨f, hf⟩]
    simp only [f]
    ring
  · rintro ⟨⟨_, h⟩, ⟨⟨Z, rfl⟩, hh⟩, rfl⟩
    let g : ℕ → ℝ := fun v => Z.1 v + h * ((Pi.single a 1 : ℕ → ℝ) v - y.1 v)
    have hgw : ∀ v, rayPoint y (fun v => Z.1 v, h) v = g v := fun v => by
      rw [rayPoint, extendCoords_point]
    have hg0 : ∀ v, y.1 v ≠ 0 → 0 < g v := fun v hv => by
      rw [← hgw ⟨v, hyV v hv⟩]
      exact hw.2 ⟨v, hyV v hv⟩ hv
    have hh0 : 0 < h := hs.trans_le hh.1
    obtain ⟨haZ, -, hZ⟩ := mem_faces_link.1 Z.2.2.2.1
    have hgv : ∀ v ≠ a, g v = Z.1 v - h * y.1 v := fun v hv => by
      simp only [g, Pi.single_eq_of_ne hv]
      ring
    have hyZ : ∀ v, y.1 v ≠ 0 → v ∈ (P.link a).support Z.1 := fun v hv => by
      by_contra hvZ
      have h1 := hg0 v hv
      rw [hgv v fun h => hv (h ▸ apply_eq_zero_of_link y),
        eq_zero_of_support_subset Z subset_rfl hvZ, zero_sub, neg_pos] at h1
      exact h1.not_ge (mul_nonneg hh0.le (y.2.1 v))
    have hg : g ∈ P.points := by
      refine mem_points_of_mem_faces hZ (fun v => ?_) (fun v hv => ?_) ?_
      · by_cases hv : y.1 v = 0
        · simp only [g, hv, sub_zero]
          exact add_nonneg (Z.2.1 v) (mul_nonneg hh0.le (by
            by_cases h : v = a <;> simp [h]))
        · exact (hg0 v hv).le
      · obtain ⟨hva, hvZ⟩ := not_or.1 (mt Finset.mem_insert.2 hv)
        rw [hgv v hva, eq_zero_of_support_subset Z subset_rfl hvZ, not_not.1 (mt (hyZ v) hvZ),
          mul_zero, sub_zero]
      · rw [Finset.sum_insert haZ, Finset.sum_congr rfl fun v hv =>
            hgv v (ne_of_mem_of_not_mem hv haZ), Finset.sum_sub_distrib, ← Finset.mul_sum,
          sum_eq_one _ Z (subset_vertexFinset Z.2.2.2.1) subset_rfl,
          sum_eq_one _ y (subset_vertexFinset Z.2.2.2.1)
            fun v hv => hyZ v ((ne_zero_iff_mem_support y v).2 hv)]
        simp [g, apply_eq_zero_of_link]
    exact ⟨⟨g, hg⟩, funext fun v => (hgw v).symm⟩

/-- **A complex is modelled inside the rays from a vertex** when every triangulation of the link of
that vertex is modelled at its vertices. -/
theorem isModelledAt_of_ray {Q : StratifiedComplex D.Label 0} (e : Iso Q P) {v : ℕ}
    (hL : ∀ M : StratifiedComplex D.Label 1, Equivalent M (P.link a) →
      ∀ m ∈ M.vertices, IsModelledAt D.adjacency M m) (x : Q.Space) (hx : x.1 = Pi.single v 1)
    (hxa : 0 < (e.toHomeomorph x).1 a) (hne : (e.toHomeomorph x).1 ≠ Pi.single a 1) :
    IsModelledAt D.adjacency Q v := by
  have ha : a ∈ P.vertices := mem_vertices_of_mem (e.toHomeomorph x).2.2.2.1
    ((ne_zero_iff_mem_support _ a).1 hxa.ne')
  obtain ⟨y, r, hr0, hr1, -, hxr⟩ := exists_eq_ray (e.toHomeomorph x) hxa hne
  obtain ⟨M, E, m, z, hm, hz, rfl⟩ := exists_vertex_at y
  set y := E.toHomeomorph z
  let N : DefectObj D := ⟨M, hL M ⟨E⟩⟩
  have hvol : ∀ {c : ℕ} (K : StratifiedComplex D.Label c),
      IsVolume (selfSet K) (selfLabel K) (topVol K) := fun K _ _ q W _ _ _ => topVol_sum_smul q W
  obtain ⟨CP, hCP⟩ := exists_topDrawing P
  obtain ⟨CQ, hCQ⟩ := CP.exists_comp_iso e (hvol P)
  obtain ⟨CL, hCL⟩ := exists_topDrawing (P.link a)
  obtain ⟨CM, hCM⟩ := CL.exists_comp_iso E (hvol _)
  have hs : 0 < (1 - r) / 2 := by linarith
  have hst : (1 - r) / 2 < 3 * (1 - r) / 2 := by linarith
  obtain ⟨C', hC'⟩ := exists_rayChart ha y (N := N) CM hs hst
  have hy : (CL.toHomeomorph y).1 = fun v : (P.link a).vertexFinset => y.1 v := funext (hCL y)
  have hq : ∀ v, (CQ.toHomeomorph x).1 v = ray a r y.1 v := fun v => by
    rw [hCQ, hCP, hxr]
  have hm' : 3 * m + 1 ∈ (prism M).vertices :=
    mem_vertices_prism.2 (by rwa [show (3 * m + 1) / 3 = m by omega])
  have hw : (Pi.single (3 * m + 1) 1 : ℕ → ℝ) = markPoint (3 * · + 1) M.vertexFinset z.1 := by
    funext j
    rw [markPoint, Finset.sum_filter, Finset.sum_eq_single_of_mem m (mem_vertexFinset.2 hm)
      fun u _ hu => by simp [hz, hu]]
    simp [hz, Pi.single_apply, eq_comm]
  have hp : (CQ.toHomeomorph x).1 ∈ rayNhd ha y ((1 - r) / 2) (3 * (1 - r) / 2) := by
    refine ⟨?_, fun v hv => ?_⟩
    · rw [hq, ray_self (apply_eq_zero_of_link y)]
      constructor <;> linarith
    · rw [hq, ray_of_ne fun h => hv ((congrArg y.1 h).trans (apply_eq_zero_of_link y))]
      exact mul_pos hr0 ((y.2.1 v).lt_of_ne' hv)
  refine CQ.isModelledAt_of_chart C' x hx ⟨_, single_mem_points hm'⟩ rfl ?_
    (eventually_mem_iff hs hp) (agreeAt_rayShear hs hp) (isModelledAt_cylinder N hm)
  rw [hC' 1 one_le_two z _ hw, hCM, hy]
  funext v
  rw [hq, rayPoint, extendCoords_point]
  simp only [ray, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Nat.cast_one]
  ring

end FurtherTheory.PointDefects

end
