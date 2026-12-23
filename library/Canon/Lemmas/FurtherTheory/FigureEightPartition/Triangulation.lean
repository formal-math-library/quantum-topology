import Canon.Lemmas.FurtherTheory.FigureEightPartition.HTriangulation
import Canon.Lemmas.QuantisationTheory.FiveTwoPartition.Partition

/-!
# The H-triangulation of the figure-eight knot

The H-triangulation has two positive tetrahedra and a negative one, six faces and four edges, one
of which, that of the knot, is formed by a single edge of the first tetrahedron.  Its partition
value exists for every shape.  Renormalised and up to the exponential of one quadratic polynomial
of the angles over `ℏ = (b + b⁻¹) ^ (-2)`, it tends to the state integral of the figure-eight knot
as the weight of the knot tends to `0` and the others to `2π`.

## Main results

* `FurtherTheory.FigureEight.IsHTriangulation.exists_partitionValue`
* `FurtherTheory.FigureEight.IsHTriangulation.neBot_comap_weight`
-/

noncomputable section

open MeasureTheory Complex StateIntegral QuantumTeichmuller TuraevViro Filter
open QuantisationTheory.FiveTwo (halfWidth dilogAt isParameter_ofReal tetEdge pairNumber TableStep
  exists_faceEquiv exists_edgeEquiv weight_eq_sum HasPolynomialDegree hasPolynomialDegree_const
  hasPolynomialDegree_apply inv_sq_eq)
open scoped Real Topology

namespace FurtherTheory.FigureEight

/-- The gluings of the sides in the H-triangulation. -/
def hPartner : Fin 3 → Fin 4 → Fin 3 × Fin 4 :=
  ![![(0, 1), (0, 0), (1, 1), (2, 3)], ![(2, 2), (0, 2), (2, 0), (2, 1)],
    ![(1, 2), (1, 3), (1, 0), (0, 3)]]

/-- The edges of the tetrahedra of the H-triangulation, `0` being that of the knot. -/
def hEdges : Fin 3 → Fin 6 → Fin 4 :=
  ![![1, 3, 2, 3, 2, 0], ![3, 1, 2, 1, 1, 2], ![1, 3, 1, 3, 2, 1]]

/-- `τ` numbers the tetrahedra of a copy of the H-triangulation, the first two positive and the
last negative. -/
structure IsHTriangulation (X : OrderedTriangulation) (τ : Fin 3 ≃ X.Tet) : Prop where
  /-- The sign of the first tetrahedron. -/
  sign_zero : X.sign (τ 0) = 1
  /-- The sign of the second tetrahedron. -/
  sign_one : X.sign (τ 1) = 1
  /-- The sign of the third tetrahedron. -/
  sign_two : X.sign (τ 2) = -1
  /-- The gluings. -/
  partner_eq : ∀ k i, X.partner (τ k, i) = (τ (hPartner k i).1, (hPartner k i).2)

namespace IsHTriangulation

variable {X : OrderedTriangulation} {τ : Fin 3 ≃ X.Tet}

/-- The faces. -/
theorem exists_faces (h : IsHTriangulation X τ) :
    ∃ e : Fin 6 ≃ X.Face, ∀ k i, X.face (τ k) i = e (hFaces k i) :=
  exists_faceEquiv τ h.partner_eq hFaces (by decide) (by decide) (by decide)

/-- The edges. -/
theorem exists_edges (h : IsHTriangulation X τ) :
    ∃ E : Fin 4 ≃ X.Edge, ∀ k q, X.edge (τ k) (tetEdge q) = E (hEdges k q) :=
  exists_edgeEquiv τ h.partner_eq (by decide) hEdges (by decide)
    ![(0, 5), (0, 0), (0, 2), (0, 1)]
    (fun x => (![![(0, 0), (0, 1), (0, 2), (0, 1), (0, 2), (0, 5)],
      ![(2, 1), (0, 0), (0, 2), (2, 0), (2, 2), (0, 4)],
      ![(0, 0), (0, 1), (1, 1), (0, 3), (1, 2), (1, 3)]] : Fin 3 → Fin 6 → Fin 3 × Fin 6) x.1 x.2)
    (fun x => (![![0, 0, 0, 1, 1, 0], ![2, 1, 1, 2, 3, 2], ![1, 1, 2, 2, 2, 3]] :
      Fin 3 → Fin 6 → ℕ) x.1 x.2)
    (by decide) (by unfold TableStep; decide)

/-- The weights of the edges, that of the knot being an angle of the first tetrahedron. -/
theorem exists_weight_eq (h : IsHTriangulation X τ) :
    ∃ E : Fin 4 ≃ X.Edge, E 0 = X.edge (τ 0) (tetEdge 5) ∧ ∀ α : X.Shape,
      α.weight (E 0) = α.angle (τ 0) 0 ∧
      α.weight (E 1) = α.angle (τ 0) 0 + 2 * α.angle (τ 1) 1 + α.angle (τ 1) 2 +
        2 * α.angle (τ 2) 0 + α.angle (τ 2) 2 ∧
      α.weight (E 2) = 2 * π + α.angle (τ 2) 1 - α.angle (τ 1) 1 - α.angle (τ 0) 0 ∧
      α.weight (E 3) = 2 * π + α.angle (τ 1) 0 - α.angle (τ 2) 0 - α.angle (τ 0) 0 := by
  obtain ⟨E, hE⟩ := h.exists_edges
  refine ⟨E, (hE 0 5).symm, fun α => ?_⟩
  have hs : ∀ k, α.angle (τ k) 0 + α.angle (τ k) 1 + α.angle (τ k) 2 = π := fun k => by
    rw [← α.sum_angle (τ k), Fin.sum_univ_three]
  have h0 := hs 0
  have h1 := hs 1
  have h2 := hs 2
  simp only [weight_eq_sum τ hE]
  simp [Fin.sum_univ_succ, hEdges, pairNumber]
  refine ⟨?_, ?_, ?_⟩ <;> linarith

/-- The weight of the edge of the knot. -/
theorem weight_knot (h : IsHTriangulation X τ) (α : X.Shape) :
    α.weight (X.edge (τ 0) (tetEdge 5)) = α.angle (τ 0) 0 := by
  obtain ⟨E, hE, hw⟩ := h.exists_weight_eq
  rw [← hE, (hw α).1]

open Classical in
/-- As the weight of the knot tends to `0` and the others to `2π`, the differences of the angles of
the other two tetrahedra tend to `0`. -/
theorem tendsto_deformation (h : IsHTriangulation X τ) {L : Filter X.Shape}
    (hL : ∀ d, Tendsto (fun α : X.Shape => α.weight d) L
      (𝓝 (Function.update (fun _ : X.Edge => 2 * π) (X.edge (τ 0) (tetEdge 5)) 0 d))) :
    Tendsto (fun α : X.Shape => α.angle (τ 1) 0 / π - α.angle (τ 2) 0 / π) L (𝓝 0) ∧
    Tendsto (fun α : X.Shape => α.angle (τ 1) 2 / π - α.angle (τ 2) 2 / π) L (𝓝 0) := by
  obtain ⟨E, hE, hw⟩ := h.exists_weight_eq
  have t0 := hL (E 0)
  have t2 := hL (E 2)
  have t3 := hL (E 3)
  rw [← hE, Function.update_self] at t0
  rw [← hE, Function.update_of_ne (E.injective.ne (by decide))] at t2 t3
  have hs : ∀ (α : X.Shape) k, α.angle (τ k) 0 + α.angle (τ k) 1 + α.angle (τ k) 2 = π :=
    fun α k => by rw [← α.sum_angle (τ k), Fin.sum_univ_three]
  refine ⟨?_, ?_⟩
  · have := ((t3.sub (tendsto_const_nhds (x := 2 * π))).add t0).div_const π
    rw [sub_self, add_zero, zero_div] at this
    refine this.congr fun α => ?_
    rw [(hw α).1, (hw α).2.2.2]
    ring
  · have := (t2.sub t3).div_const π
    rw [sub_self, zero_div] at this
    refine this.congr fun α => ?_
    rw [(hw α).2.2.1, (hw α).2.2.2, ← sub_div]
    congr 1
    linarith [hs α 1, hs α 2]

open Classical in
/-- **The H-triangulation of the figure-eight knot.** -/
theorem exists_partitionValue (h : IsHTriangulation X τ) :
    ∃ p : MvPolynomial (X.Tet × Fin 3) ℝ, p.totalDegree ≤ 2 ∧
      ∀ b ε : ℝ, 0 < b → 0 < ε → ε < (b + b⁻¹) / 2 →
        let ħ : ℝ := ((b + b⁻¹) ^ 2)⁻¹
        let d : X.Edge := X.edge (τ 0) (tetEdge 5)
        let L : Filter X.Shape := comap OrderedTriangulation.Shape.weight
          (𝓝 (Function.update (fun _ : X.Edge => 2 * π) d 0))
        ∃ Z : X.Shape → ℂ, (∀ α : X.Shape, α.HasPartitionValue (b : ℂ) (Z α)) ∧
          Tendsto (fun α => Complex.faddeevPhiC (b : ℂ)
                (((π - α.weight d : ℝ) : ℂ) / (2 * π * Complex.I * Real.sqrt ħ)) * Z α *
              Complex.exp (-(Complex.I *
                (MvPolynomial.eval (fun q => α.angle q.1 q.2) p : ℝ)) / ħ))
            L (𝓝 (Complex.exp (-(π * Complex.I) / 12) * dilogRatioIntegral b ε)) := by
  have hA : ∀ k j, HasPolynomialDegree 1 fun x : X.Tet × Fin 3 → ℝ => π⁻¹ * x (τ k, j) := fun k j =>
    (hasPolynomialDegree_apply (τ k, j)).const_mul _
  have hP : HasPolynomialDegree 2 fun x : X.Tet × Fin 3 → ℝ =>
      hPolynomial (π⁻¹ * x (τ 0, 0)) (π⁻¹ * x (τ 0, 2)) (π⁻¹ * x (τ 1, 0)) (π⁻¹ * x (τ 1, 2))
        (π⁻¹ * x (τ 2, 0)) (π⁻¹ * x (τ 2, 2)) := by
    have one := hasPolynomialDegree_const (σ := X.Tet × Fin 3) 1 1
    have hq : ∀ k, HasPolynomialDegree 2 fun x : X.Tet × Fin 3 → ℝ =>
        π⁻¹ * x (τ k, 0) * (π⁻¹ * x (τ k, 2)) + 3⁻¹ * (π⁻¹ * x (τ k, 0) - π⁻¹ * x (τ k, 2)) :=
      fun k => ((hA k 0).mul (hA k 2)).add ((((hA k 0).sub (hA k 2)).const_mul _).mono one_le_two)
    simp only [hPolynomial, div_eq_inv_mul, mul_assoc (2 : ℝ)]
    exact ((((hq 0).sub (hasPolynomialDegree_const 2 _)).add (hq 1)).sub (hq 2)).add
      ((((hA 1 2).sub (hA 2 2)).mul (one.sub (hA 1 0))).const_mul _)
  obtain ⟨p, hp, hpe⟩ := hP.const_mul (π / 4)
  refine ⟨p, hp, fun b ε hb hε hε' => ?_⟩
  intro ħ d L
  obtain ⟨e, he⟩ := h.exists_faces
  have : L.IsCountablyGenerated := Filter.comap.isCountablyGenerated _ _
  have hπ := Real.pi_pos
  have hb' := isParameter_ofReal hb
  have hlt : ∀ (α : X.Shape) t, α.angle t 0 / π + α.angle t 2 / π < 1 := fun α t => by
    have := α.sum_angle t
    rw [Fin.sum_univ_three] at this
    rw [← add_div, div_lt_one hπ]
    linarith [α.angle_pos t 1]
  have hpos : ∀ (α : X.Shape) t i, 0 < α.angle t i / π := fun α t i =>
    div_pos (α.angle_pos _ _) hπ
  have hL : ∀ q, Tendsto (fun α : X.Shape => α.weight q) L
      (𝓝 (Function.update (fun _ : X.Edge => 2 * π) d 0 q)) := fun q =>
    Tendsto.comp (g := fun w : X.Edge → ℝ => w q)
      ((continuous_apply q).tendsto (Function.update (fun _ : X.Edge => 2 * π) d 0)) tendsto_comap
  obtain ⟨t1, t2⟩ := h.tendsto_deformation hL
  have key := tendsto_renormalised_hValue (L := L) hb hε hε'
    (a := fun α : X.Shape => α.angle (τ 0) 0 / π) (c := fun α => α.angle (τ 0) 2 / π)
    (fun α => ⟨hpos α _ _, by linarith [hlt α (τ 0), hpos α (τ 0) 2]⟩)
    (fun α => ⟨hpos α _ _, hpos α _ _, hlt α (τ 1)⟩)
    (fun α => ⟨hpos α _ _, hpos α _ _, hlt α (τ 2)⟩) t1 t2
  have hre : ((b : ℂ) + (b : ℂ)⁻¹).re = b + b⁻¹ := by simp [← ofReal_inv]
  obtain ⟨hħ, hsq⟩ := inv_sq_eq hb'
  rw [hre] at hħ hsq
  refine ⟨fun α => hValue (b : ℂ) (α.angle (τ 0) 0 / π) (α.angle (τ 0) 2 / π)
    (α.angle (τ 1) 0 / π) (α.angle (τ 1) 2 / π) (α.angle (τ 2) 0 / π) (α.angle (τ 2) 2 / π),
    fun α => hasPartitionValue_hTriangulation τ e h.sign_zero h.sign_one h.sign_two he α hb', ?_⟩
  rw [neg_div]
  refine key.congr fun α => ?_
  have hren : Complex.faddeevPhiC (b : ℂ)
      (((π - α.weight d : ℝ) : ℂ) / (2 * π * Complex.I * Real.sqrt ħ)) =
        dilogAt (b : ℂ) 0 (α.angle (τ 0) 0 / π - 1) := by
    rw [h.weight_knot, hsq, dilogAt]
    congr 1
    have hne : (halfWidth (b : ℂ) : ℂ) ≠ 0 := ofReal_ne_zero.2 hb'.halfWidth_pos.ne'
    have hπ' : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 hπ.ne'
    push_cast
    field_simp
    linear_combination ((π : ℂ) - α.angle (τ 0) 0) * halfWidth (b : ℂ) * I_sq
  rw [hren, hpe]
  congr 2
  rw [show (ħ : ℂ) = ((4 * halfWidth (b : ℂ) ^ 2)⁻¹ : ℝ) by rw [← hħ]]
  simp only [div_eq_inv_mul]
  push_cast
  rw [inv_inv]
  ring

open Classical in
/-- **There are shapes whose weights are near those of the limit**, `0` on the knot and `2π` on the
other edges. -/
theorem neBot_comap_weight (h : IsHTriangulation X τ) :
    (comap (OrderedTriangulation.Shape.weight (X := X))
      (𝓝 (Function.update (fun _ : X.Edge => 2 * π) (X.edge (τ 0) (tetEdge 5)) 0))).NeBot := by
  obtain ⟨E, hE, hw⟩ := h.exists_weight_eq
  have hπ := Real.pi_pos
  have hshape : ∀ s : ℝ, 0 < s → s < 1 → ∃ α : X.Shape, ∀ k i, α.angle (τ k) i =
      (![![s, (π - s) / 2, (π - s) / 2], ![1 + s, 1 - s, π - 2], ![1, 1, π - 2]] :
        Fin 3 → Fin 3 → ℝ) k i := fun s hs hs' => by
    have h3 := Real.pi_gt_three
    refine ⟨⟨fun t => (![![s, (π - s) / 2, (π - s) / 2], ![1 + s, 1 - s, π - 2],
      ![1, 1, π - 2]] : Fin 3 → Fin 3 → ℝ) (τ.symm t), fun t i => ?_, fun t => ?_⟩, fun k i => by
        simp⟩
    · generalize τ.symm t = k
      fin_cases k <;> fin_cases i <;> simp <;> linarith
    · generalize τ.symm t = k
      fin_cases k <;> simp [Fin.sum_univ_three] <;> ring
  have : Nonempty X.Shape := ⟨(hshape (1 / 2) (by norm_num) (by norm_num)).choose⟩
  choose! α hα using hshape
  have hlim : Tendsto (fun s : ℝ => (α s).weight) (𝓝[>] 0)
      (𝓝 (Function.update (fun _ : X.Edge => 2 * π) (X.edge (τ 0) (tetEdge 5)) 0)) := by
    refine tendsto_pi_nhds.2 fun q => ?_
    obtain ⟨c, rfl⟩ := E.surjective q
    have hw' : ∀ᶠ s : ℝ in 𝓝[>] 0,
        (![s, 2 * π - s, 2 * π, 2 * π] : Fin 4 → ℝ) c = (α s).weight (E c) := by
      filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with s hs
      obtain ⟨w0, w1, w2, w3⟩ := hw (α s)
      simp only [hα s hs.1 hs.2] at w0 w1 w2 w3
      fin_cases c
      · exact w0.symm
      · exact Eq.trans (by simp; ring) w1.symm
      · exact Eq.trans (by simp; ring) w2.symm
      · exact Eq.trans (by simp; ring) w3.symm
    refine Tendsto.congr' hw' (Tendsto.mono_left ?_ nhdsWithin_le_nhds)
    have h2 : Function.update (fun _ : X.Edge => 2 * π) (X.edge (τ 0) (tetEdge 5)) 0 (E c) =
        (![(0 : ℝ), 2 * π - 0, 2 * π, 2 * π] : Fin 4 → ℝ) c := by
      rw [← hE]
      rcases eq_or_ne c 0 with rfl | hc
      · simp
      · rw [Function.update_of_ne (E.injective.ne hc)]
        fin_cases c <;> simp at hc ⊢
    rw [h2]
    refine Continuous.tendsto (f := fun s : ℝ => (![s, 2 * π - s, 2 * π, 2 * π] : Fin 4 → ℝ) c) ?_ 0
    fin_cases c <;> simp <;> fun_prop
  exact (tendsto_comap_iff.2 hlim).neBot

end IsHTriangulation

end FurtherTheory.FigureEight

end
