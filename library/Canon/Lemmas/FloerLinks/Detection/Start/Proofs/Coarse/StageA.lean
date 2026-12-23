/-
Lemmas only: a generic cut goes over to the interface of a sampled set of cubes.
-/
import Canon.Lemmas.FloerLinks.Detection.EdgeCrossings
import Canon.Lemmas.FloerLinks.Detection.Start.Proofs.Coarse.Bounds
import Canon.Lemmas.FloerLinks.Detection.Start.Proofs.Coarse.SideSlope
import Canon.Lemmas.FloerLinks.Detection.Start.Proofs.SignedInterface

/-!
# The coarse interface of a generic cut

Sampled finely, the height of a generic cut gives a two-sided set of cubes.  A small shift of the
sign cuts its interface along every stratum, and for every width of overlap the straight line of
functions from the cut to the rounding of the interface with the shifted sign is a family of cuts:
the normal of the rounding lies in the cone of axes signed like the gradient of the height, which
misses the gradient of the sign.

## Main results

* `FloerLinks.Lattice.exists_coarse_interface`
-/

noncomputable section

open Set Function Metric Filter Topology Grid.Cubical
open FloerLinks.Detection (outerFaces IsCutFamily IsGenericCut)
open scoped ContDiff

namespace FloerLinks.Lattice

/-- A functional that vanishes along the axes is zero. -/
theorem eq_zero_of_forall_single {A : Space →L[ℝ] ℝ}
    (h : ∀ i, A (EuclideanSpace.single i 1) = 0) : A = 0 :=
  ContinuousLinearMap.ext fun v => by
    rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr v, map_sum]
    simp [EuclideanSpace.basisFun_apply, h]

/-- Two functionals are independent when the first is no multiple of the second. -/
theorem surjective_prod_of_forall_ne {A B : Space →L[ℝ] ℝ} (hB : B ≠ 0)
    (h : ∀ lam : ℝ, A ≠ lam • B) : Surjective (A.prod B) := by
  obtain ⟨x, hx⟩ := DFunLike.ne_iff.1 hB
  set u := (B x)⁻¹ • x
  have hu : B u = 1 := by simp [u, inv_mul_cancel₀ hx]
  obtain ⟨z, hz⟩ := DFunLike.ne_iff.1 (h (A u))
  set w := z - B z • u
  have hBw : B w = 0 := by simp [w, hu]
  have hAw : A w ≠ 0 := fun h0 => hz <| by
    simp only [w, map_sub, map_smul, smul_eq_mul, sub_eq_zero] at h0
    rw [h0, smul_apply, smul_eq_mul, mul_comm]
  rintro ⟨a, b⟩
  refine ⟨((a - b * A u) / A w) • w + b • u, Prod.ext ?_ ?_⟩
  · simp [div_mul_cancel₀ _ hAw]
  · simp [hBw, hu]

variable {N : ℕ} {P : Finset Vertex}

/-- The coordinates of a lattice point in space. -/
theorem vertexPoint_apply (v : Vertex) (q : Plane) :
    vertexPoint N v (axisIndex q) = (normalCoord q v : ℝ) / N := by
  cases q <;> simp [vertexPoint, latticePoint, axisIndex, normalCoord, div_eq_inv_mul]

/-- The vertices within two of the cubes of a set. -/
private def nearVertices (P : Finset Vertex) : Finset Vertex :=
  P.biUnion fun c => (Finset.univ : Finset (Fin 3 × Fin 3 × Fin 3)).image fun i =>
    ⟨c.x + (i.1 : ℤ) - 1, c.y + (i.2.1 : ℤ) - 1, c.z + (i.2.2 : ℤ) - 1⟩

/-- A vertex within reach of a cube of the set is among them. -/
private theorem mem_nearVertices {c v : Vertex} (hc : c ∈ P)
    (h : ∀ q, |normalCoord q v - normalCoord q c| ≤ 1) : v ∈ nearVertices P := by
  have h₁ := abs_le.1 (h .yz)
  have h₂ := abs_le.1 (h .xz)
  have h₃ := abs_le.1 (h .xy)
  simp only [normalCoord] at h₁ h₂ h₃
  simp only [nearVertices, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and]
  refine ⟨c, hc, (⟨(v.x - c.x + 1).toNat, by omega⟩, ⟨(v.y - c.y + 1).toNat, by omega⟩,
    ⟨(v.z - c.z + 1).toNat, by omega⟩), ?_⟩
  ext <;> simp <;> omega

variable {f s : Space → ℝ} {ρ η θ κ : ℝ}

/-- A point has mesh coordinates within one of its nearest vertex. -/
theorem abs_sub_vertexNear_le (y : Space) (q : Plane) :
    |y (axisIndex q) * (N : ℝ) - normalCoord q (vertexNear N y)| ≤ 1 :=
  (pointCoord_latticeCoords q y ▸ abs_sub_nearestVertex (latticeCoords N y) q).trans (by norm_num)

/-- The bounds near a sampled set. -/
private abbrev HasMargins (N : ℕ) (P : Finset Vertex) (f : Space → ℝ) (ρ η : ℝ) : Prop :=
  ∀ y v, (∀ q, |y (axisIndex q) * (N : ℝ) - normalCoord q v| ≤ 1) →
    (∀ o, octantCube v o ∈ P → f y ≤ η ∧ ‖y‖ ≤ ρ) ∧
    (∀ o, octantCube v o ∉ P → -η ≤ f y) ∧
    ∀ o q, octantCube v o ∈ P → IsExposed (↑(outerFaces P) : Set Square) v o q →
      sideSgn (o.side q) * fderiv ℝ f y (EuclideanSpace.single (axisIndex q) 1) ≤ η

/-- Next to an exposed face the height is small. -/
private theorem abs_le_of_mem_faceBox (hP' : HasMargins N P f ρ η) {v : Vertex} {o : Octant}
    {p : Plane} (he : IsExposed (↑(outerFaces P) : Set Square) v o p) {y : Space}
    (hy : y ∈ faceBox N v o p) :
    |f y| ≤ η ∧ y ∈ closedBall (0 : Space) ρ ∧ ∃ o', octantCube v o' ∈ P := by
  have hv : ∀ q, |y (axisIndex q) * (N : ℝ) - normalCoord q v| ≤ 1 := fun q => by
    have := hy.1 q
    rw [abs_le]
    dsimp only at this
    split_ifs at this <;> constructor <;> linarith [this.1, this.2]
  obtain ⟨hin, hout, -⟩ := hP' y v hv
  have hm := mem_iff_of_isExposed he
  by_cases ho : octantCube v o ∈ P
  · exact ⟨abs_le.2 ⟨hout (o.flip p) (by tauto), (hin o ho).1⟩,
      mem_closedBall_zero_iff.2 (hin o ho).2, o, ho⟩
  · have ho' : octantCube v (o.flip p) ∈ P := hm.2 ho
    exact ⟨abs_le.2 ⟨hout o ho, (hin _ ho').1⟩, mem_closedBall_zero_iff.2 (hin _ ho').2, _, ho'⟩

/-- A sampled set and a shifted sign with good crossings make a signed interface. -/
private theorem isSignedInterface_shift (hN : 0 < N) (hP : IsTwoSided P) (hs : ContDiff ℝ ∞ s)
    (hP' : HasMargins N P f ρ η) (hθ : |θ| ≤ η)
    (hmargin : ∀ y ∈ closedBall (0 : Space) ρ, |f y| ≤ η → |s y| ≤ η →
      ∀ p, ∃ q, q ≠ p ∧ axisGradient s y q ≠ 0)
    (hseg : ∀ i : nearVertices P × Plane, s (vertexPoint N i.1.1) ≠ θ ∧
      ∀ τ ∈ Icc (0 : ℝ) 1,
        s (vertexPoint N i.1.1 + τ • EuclideanSpace.single (axisIndex i.2) (N : ℝ)⁻¹) = θ →
          fderiv ℝ s (vertexPoint N i.1.1 + τ • EuclideanSpace.single (axisIndex i.2) (N : ℝ)⁻¹)
            (EuclideanSpace.single (axisIndex i.2) (N : ℝ)⁻¹) ≠ 0) :
    IsSignedInterface N P fun y => s y - θ := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  refine ⟨hN, hP, hs.sub contDiff_const, fun v o p he => ?_,
    fun v o p r he hrp y hy hline hzero => ?_, fun v o p he y hy hzero => ?_⟩
  · -- vertices
    have hy : vertexPoint N v ∈ faceBox N v o p := by
      refine ⟨fun q => ?_, by rw [vertexPoint_apply, div_mul_cancel₀ _ hN'.ne']⟩
      rw [vertexPoint_apply, div_mul_cancel₀ _ hN'.ne', sub_self]
      cases o.side q <;> simp
    obtain ⟨-, -, o', ho'⟩ := abs_le_of_mem_faceBox hP' he hy
    have hmem : v ∈ nearVertices P := mem_nearVertices ho' fun q => by
      rw [normalCoord_octantCube]
      cases o'.side q <;> simp
    exact sub_ne_zero.2 (hseg (⟨v, hmem⟩, .xy)).1
  · -- edges
    obtain ⟨-, -, o', ho'⟩ := abs_le_of_mem_faceBox hP' he hy
    set a : ℤ := if o.side r then 0 else 1
    set w : Vertex := ⟨v.x - a * r.normal.x, v.y - a * r.normal.y, v.z - a * r.normal.z⟩
    have hw : ∀ q, normalCoord q w = normalCoord q v - if q = r then a else 0 := fun q => by
      cases q <;> cases r <;> simp [w, normalCoord, Plane.normal]
    have hmem : w ∈ nearVertices P := mem_nearVertices ho' fun q => by
      rw [normalCoord_octantCube, hw, abs_le]
      cases o'.side q <;> cases ho : o.side r <;> by_cases hq : q = r <;> simp [a, ho, hq]
    set τ : ℝ := y (axisIndex r) * N - normalCoord r v + a
    have hτ : τ ∈ Icc (0 : ℝ) 1 := by
      have := hy.1 r
      dsimp only at this
      cases ho : o.side r <;> simp [ho, τ, a] at this ⊢ <;> constructor <;> linarith
          [this.1, this.2]
    have hpoint : vertexPoint N w + τ • EuclideanSpace.single (axisIndex r) (N : ℝ)⁻¹ = y := by
      ext i
      obtain ⟨q, rfl⟩ : ∃ q, axisIndex q = i := by
        fin_cases i
        exacts [⟨.xz, rfl⟩, ⟨.yz, rfl⟩, ⟨.xy, rfl⟩]
      rw [PiLp.add_apply, PiLp.smul_apply, vertexPoint_apply, hw]
      by_cases hq : q = r
      · subst hq
        simp only [PiLp.single_apply, if_true, smul_eq_mul, τ]
        push_cast
        field_simp
        ring
      · have hne : axisIndex q ≠ axisIndex r := fun h' => hq (by
          cases q <;> cases r <;> simp_all [axisIndex])
        simp only [PiLp.single_apply, if_neg hne, if_neg hq, smul_zero, add_zero, sub_zero]
        rw [← hline q hq]
        field_simp
    have hne := (hseg (⟨w, hmem⟩, r)).2 τ hτ (by rw [hpoint]; exact sub_eq_zero.1 hzero)
    rw [hpoint] at hne
    rw [fderiv_sub_const]
    intro h0
    refine hne ?_
    rw [show EuclideanSpace.single (axisIndex r) (N : ℝ)⁻¹ =
      (N : ℝ)⁻¹ • EuclideanSpace.single (axisIndex r) (1 : ℝ) by ext i; simp, map_smul, h0,
          smul_zero]
  · -- faces
    obtain ⟨hf, hyρ, -⟩ := abs_le_of_mem_faceBox hP' he hy
    have hsy : |s y| ≤ η := by rw [show s y = θ from sub_eq_zero.1 hzero]; exact hθ
    obtain ⟨j, hj, hne⟩ := hmargin y hyρ hf hsy (axisIndex p)
    obtain ⟨r, rfl⟩ : ∃ r, axisIndex r = j := by
      fin_cases j
      exacts [⟨.xz, rfl⟩, ⟨.yz, rfl⟩, ⟨.xy, rfl⟩]
    exact ⟨r, fun h' => hj (h' ▸ rfl), by rwa [fderiv_sub_const]⟩

/-- The cut goes over to every rounding of a sampled set with the shifted sign. -/
private theorem isCutFamily_coarse (hN : 0 < N) (hP : IsTwoSided P) (hκ : 0 < κ) (hκ₁ : κ ≤ 1)
    (hfs : ContDiff ℝ ∞ f) (hss : ContDiff ℝ ∞ s) (hP' : HasMargins N P f ρ η) (hη : 0 < η)
    (hθ : |θ| ≤ η) (hlow : ∀ y, f y ≤ 0 → y ∈ closedBall (0 : Space) ρ)
    (hmargin : ∀ y ∈ closedBall (0 : Space) ρ, |f y| ≤ η →
      (∃ q, η < |axisGradient f y q|) ∧ (|s y| ≤ η →
        (∀ p, ∃ q, q ≠ p ∧ axisGradient s y q ≠ 0) ∧
        ∀ V : Fin 3 → ℝ, ∀ b lam : ℝ, 0 ≤ b → (∀ q, -η * |V q| ≤ V q * axisGradient f y q) →
          (∀ q, V q + b * axisGradient f y q = lam * axisGradient s y q) → V = 0 ∧ b = 0 ∧
              lam = 0)) :
    IsCutFamily (fun t y => (1 - t) * f y + t * (1 / 16 - sideValue N κ P y))
      (fun t y => s y - t * θ) := by
  set U := sideValue N κ P
  have hU : ContDiff ℝ ∞ U := contDiff_sideValue hκ hκ₁
  have hnear := abs_sub_vertexNear_le (N := N)
  have hUpos : ∀ y, 0 < U y → f y ≤ η ∧ y ∈ closedBall (0 : Space) ρ := fun y hy => by
    obtain ⟨o, ho⟩ : ∃ o, octantCube (vertexNear N y) o ∈ P := by
      by_contra! hn
      exact hy.ne' (sideValue_eq_zero hκ hκ₁ hn)
    exact ⟨((hP' y _ (hnear y)).1 o ho).1,
      mem_closedBall_zero_iff.2 ((hP' y _ (hnear y)).1 o ho).2⟩
  have hUlt : ∀ y, U y < 1 → -η ≤ f y := fun y hy => by
    obtain ⟨o, ho⟩ : ∃ o, octantCube (vertexNear N y) o ∉ P := by
      by_contra! hn
      exact hy.ne (sideValue_eq_one hκ hκ₁ hn)
    exact (hP' y _ (hnear y)).2.1 o ho
  have hslope : ∀ y i, fderiv ℝ U y (EuclideanSpace.single i 1) * axisGradient f y i ≤
      η * |fderiv ℝ U y (EuclideanSpace.single i 1)| := fun y i => by
    obtain ⟨q, rfl⟩ : ∃ q, axisIndex q = i := by
      fin_cases i
      exacts [⟨.xz, rfl⟩, ⟨.yz, rfl⟩, ⟨.xy, rfl⟩]
    rcases eq_or_ne (fderiv ℝ U y (EuclideanSpace.single (axisIndex q) 1)) 0 with h0 | h0
    · simp [h0]
    obtain ⟨o, ho, he, hu⟩ := hP.exists_exposed_of_fderiv_sideValue_ne_zero hκ hκ₁
      (isNear_nearestVertex _) h0
    have hup := (hP' y _ (hnear y)).2.2 o q ho he
    change sideSgn (o.side q) * axisGradient f y (axisIndex q) ≤ η at hup
    cases hs : o.side q <;> simp [sideSgn, hs] at hu hup
    · rw [abs_of_neg hu]; nlinarith
    · rw [abs_of_pos hu]; nlinarith
  set H : ℝ → Space → ℝ := fun t y => (1 - t) * f y + t * (1 / 16 - U y)
  set S : ℝ → Space → ℝ := fun t y => s y - t * θ
  have hzero : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y, H t y ≤ 0 → y ∈ closedBall (0 : Space) ρ ∧
      (H t y = 0 → |f y| ≤ η) := fun t ⟨ht₀, ht₁⟩ y hy => by
    have hU0 : 0 ≤ U y := (sideValue_mem_Icc hκ hκ₁ y).1
    simp only [H] at hy ⊢
    rcases hU0.eq_or_lt with h0 | h0
    · -- away from the set
      rw [← h0] at hy ⊢
      rcases ht₁.eq_or_lt with rfl | ht
      · norm_num at hy
      have hf0 : f y ≤ 0 := by nlinarith
      exact ⟨hlow y hf0, fun _ => abs_le.2 ⟨hUlt y (h0 ▸ zero_lt_one), hf0.trans hη.le⟩⟩
    · refine ⟨(hUpos y h0).2, fun hy0 => abs_le.2 ⟨?_, (hUpos y h0).1⟩⟩
      rcases (sideValue_mem_Icc hκ hκ₁ y).2.eq_or_lt with h1 | h1
      · rcases ht₁.eq_or_lt with rfl | ht
        · simp [show U y = 1 from h1] at hy0; norm_num at hy0
        · rw [show U y = 1 from h1] at hy0; nlinarith
      · exact hUlt y h1
  have hd : ∀ t y, HasFDerivAt (H t) ((1 - t) • fderiv ℝ f y - t • fderiv ℝ U y) y := fun t y => by
    have h₁ := ((hfs.differentiable (by simp)) y).hasFDerivAt.const_mul (1 - t)
    have h₂ := (((hU.differentiable (by simp)) y).hasFDerivAt.const_sub (1 / 16)).const_mul t
    exact (h₁.add h₂).congr_fderiv (by rw [smul_neg, ← sub_eq_add_neg])
  have hreg : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y, H t y = 0 → fderiv ℝ (H t) y ≠ 0 := fun t ht y hy h0 => by
    rw [(hd t y).fderiv] at h0
    obtain ⟨hyρ, hfy⟩ := hzero t ht y hy.le
    have hi : ∀ i, (1 - t) * axisGradient f y i = t * fderiv ℝ U y (EuclideanSpace.single i 1) :=
      fun i => sub_eq_zero.1 (by
        simpa [axisGradient] using DFunLike.congr_fun h0 (EuclideanSpace.single i (1 : ℝ)))
    rcases ht.2.eq_or_lt with rfl | ht'
    · have hy' : U y = 1 / 16 := by simp [H] at hy; linarith
      have h₀ : (0 : ℝ) < U y := by rw [hy']; norm_num
      have h₁ : U y < 1 := by rw [hy']; norm_num
      exact hP.fderiv_sideValue_ne_zero hN hκ hκ₁ h₀ h₁
        (eq_zero_of_forall_single fun i => by linarith [hi i])
    obtain ⟨q, hq⟩ := (hmargin y hyρ (hfy hy)).1
    have h1 := mul_le_mul_of_nonneg_left (hslope y q) ht.1
    have e : t * |fderiv ℝ U y (EuclideanSpace.single q 1)| = (1 - t) * |axisGradient f y q| := by
      rw [← abs_of_pos (sub_pos.2 ht'), ← abs_mul, hi q, abs_mul, abs_of_nonneg ht.1]
    rw [← mul_assoc, ← hi q, mul_left_comm t η, e] at h1
    nlinarith [abs_mul_abs_self (axisGradient f y q), mul_pos (mul_pos (sub_pos.2 ht')
      (hη.trans hq)) (sub_pos.2 hq)]
  refine ⟨?_, ?_, ⟨closedBall 0 ρ, isCompact_closedBall _ _, fun t ht y hy => ?_⟩, hreg,
    fun t ht y hy hSy => ?_⟩
  · exact ((contDiff_const.sub contDiff_fst).mul (hfs.comp contDiff_snd)).add
      (contDiff_fst.mul (contDiff_const.sub (hU.comp contDiff_snd)))
  · exact (hss.comp contDiff_snd).sub (contDiff_fst.mul contDiff_const)
  · exact not_le.1 fun h' => hy (hzero t ht y h').1
  · obtain ⟨hyρ, hfy⟩ := hzero t ht y hy.le
    have hs : |s y| ≤ η := by
      rw [show s y = t * θ from sub_eq_zero.1 hSy, abs_mul, abs_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) ht.2).trans hθ
    obtain ⟨haxes, hcone⟩ := (hmargin y hyρ (hfy hy)).2 hs
    have hpair : HasFDerivAt (fun z => (H t z, S t z))
        (((1 - t) • fderiv ℝ f y - t • fderiv ℝ U y).prod (fderiv ℝ s y)) y :=
      (hd t y).prodMk (((hss.differentiable (by simp)) y).hasFDerivAt.sub_const _)
    rw [hpair.fderiv]
    refine surjective_prod_of_forall_ne (fun h0 => ?_) fun lam hlam => ?_
    · obtain ⟨q, -, hq⟩ := haxes 0
      exact hq (by simp [axisGradient, h0])
    set V : Fin 3 → ℝ := fun i => -(t * fderiv ℝ U y (EuclideanSpace.single i 1))
    obtain ⟨hV, hb, -⟩ := hcone V (1 - t) lam (by linarith [ht.2])
      (fun i => by
        simp only [V, abs_neg, abs_mul, abs_of_nonneg ht.1]
        nlinarith [mul_le_mul_of_nonneg_left (hslope y i) ht.1])
      (fun i => by
        have := DFunLike.congr_fun hlam (EuclideanSpace.single i (1 : ℝ))
        simp [axisGradient] at this ⊢
        linarith)
    refine hreg t ht y hy ?_
    rw [(hd t y).fderiv]
    refine eq_zero_of_forall_single fun i => ?_
    have := congrFun hV i
    simp [V, hb] at this ⊢
    rcases this with h' | h' <;> simp [h']

/-- **The coarse interface of a generic cut.**  A set of cubes and a shifted sign that cuts its
interface, to whose roundings of all widths the cut goes over along families of cuts. -/
theorem exists_coarse_interface (h : IsGenericCut f s) :
    ∃ N P g, IsSignedInterface N P g ∧ ∀ κ : ℝ, 0 < κ → κ ≤ 1 →
      ∃ H S, IsCutFamily H S ∧ H 0 = f ∧ S 0 = s ∧
        (H 1 = fun y => 1 / 16 - sideValue N κ P y) ∧ S 1 = g := by
  classical
  obtain ⟨C, hC, hCpos⟩ := h.exists_compact
  obtain ⟨R₀, hR₀⟩ := hC.isBounded.subset_closedBall (0 : Space)
  set R := |R₀| + 1
  have hpos : ∀ y, R ≤ ‖y‖ → 0 < f y := fun y hy => hCpos y fun hyC => by
    have := mem_closedBall_zero_iff.1 (hR₀ hyC)
    linarith [le_abs_self R₀]
  set ρ := 3 * (|R| + 1) + 5
  obtain ⟨η, hmargin, hη⟩ :=
    (((h.eventually_margin ρ).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  have hη : 0 < η := hη
  obtain ⟨N₀, hN₀⟩ := exists_sampled_margins h.contDiff_height hpos hη
  obtain ⟨hN, P, hP, hP'⟩ := hN₀ N₀ le_rfl
  set N := N₀
  have : Finite Plane := Finite.of_injective axisIndex fun a b h' => by
    cases a <;> cases b <;> first | rfl | simp [axisIndex] at h'
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  -- a threshold for the sign
  obtain ⟨θ, hθ, hseg⟩ := Detection.exists_threshold (ι := nearVertices P × Plane)
    isOpen_univ h.contDiff_sign.contDiffOn (fun i => vertexPoint N i.1.1)
    (fun i => EuclideanSpace.single (axisIndex i.2) (N : ℝ)⁻¹) (fun _ _ _ => mem_univ _) hη
  refine ⟨N, P, fun y => s y - θ, isSignedInterface_shift hN hP h.contDiff_sign hP' hθ.le
    (fun y hy hfy hsy => ((hmargin y hy hfy).2 hsy).1) fun i => ⟨(hseg i).1, (hseg i).2.2.2⟩,
    fun κ hκ hκ₁ => ⟨_, _, isCutFamily_coarse hN hP hκ hκ₁ h.contDiff_height h.contDiff_sign hP'
      hη hθ.le (fun y hy => mem_closedBall_zero_iff.2 ?_) hmargin,
      by simp, by simp, by simp, by simp⟩⟩
  have : ‖y‖ < R := not_le.1 fun h' => (hpos y h').not_ge hy
  linarith [le_abs_self R, abs_nonneg R]

end FloerLinks.Lattice

end
